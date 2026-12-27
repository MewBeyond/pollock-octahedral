module

public meta import Lean
public import Pollock.Strict

/-! Proof construction for the optional large positive-index certificate.
    Each tile of a source layer is used only through its proved support.
    Intermediate proposals are checked by kernel reduction of shifts and OR.
    A final tile is checked against the all-ones mask. -/
public meta section
namespace Pollock.StrictBuilder

open Lean Strict

structure Fragment where
  term : Expr
  proof : Expr
  deriving Inhabited

structure Tile extends Fragment where
  origin : Nat
  value : Nat
  deriving Inhabited

private def decl (name : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.thmDecl { name, type, value, levelParams := [] })

private def app (op : Name) (args : Array Nat) : Expr :=
  mkAppN (mkConst op) (args.map mkRawNatLit)

private def refl (kind : Name) (x : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst kind) x

private def initial : Tile :=
  ⟨⟨mkNatLit 1,mkConst ``Strict.root⟩,0,1⟩

private def combine (k origin : Nat) (u v : Fragment) : Fragment :=
  ⟨mkApp2 (mkConst ``Nat.lor) u.term v.term,
    mkAppN (app ``Strict.union #[k,origin]) #[u.term,v.term,u.proof,v.proof]⟩

private partial def tree (k origin : Nat) (arr : Array Fragment) (lo hi : Nat) : Fragment :=
  if hi ≤ lo then ⟨mkNatLit 0,app ``Strict.empty #[k,origin]⟩
  else if hi == lo+1 then arr[lo]!
  else
    let mid := (lo+hi)/2
    combine k origin (tree k origin arr lo mid) (tree k origin arr mid hi)

private def number (i : Nat) := (2*i^3+i)/3

/-- The first index for which the octahedral number reaches endExclusive. -/
private partial def upper (endExclusive : Nat) : Nat := Id.run do
  let mut i := 1
  while number i < endExclusive do
    i := i+1
  return i

private def tileProof (k width origin stop : Nat) (tiles : Array Tile) (early : Bool) :
    CoreM (Nat × Fragment) := do
  let cap := (1 <<< (stop-origin))-1
  let mut v := 0
  let mut terms : Array Fragment := #[]
  let top := upper stop
  for m in [1:top] do
    let i := top-m
    let d := number i
    let first := (origin-d)/width
    if first >= tiles.size then break
    let last := min tiles.size ((stop-d+width-1)/width)
    for j in [first:last] do
      let t := tiles[j]!
      let x := t.origin+d
      let w := if x >= origin then t.value <<< (x-origin) else t.value >>> (origin-x)
      if w != 0 then
        let a := app ``Strict.move #[t.origin,origin,i-1]
        let f := app ``Strict.slide #[k,t.origin,origin,i-1]
        terms := terms.push ⟨mkApp a t.term,mkApp2 f t.term t.proof⟩
        v := v ||| w
    if early && v &&& cap == cap then break
  return (v &&& cap,tree (k+1) origin terms 0 terms.size)

private def saveTile (label : Name) (k origin stop value : Nat) (q : Fragment) :
    CoreM Tile := do
  -- Keep a single copy of each bit mask in its defining module.
  -- Later layers refer to the definition by name.
  let n := label.str "mask"
  addDecl (.defnDecl {
    name := n
    type := mkConst ``Nat
    value := mkNatLit value
    levelParams := []
    hints := .abbrev
    safety := .safe })
    (forceExpose := true)
  let x := mkConst n
  let pf := mkAppN (app ``Strict.trim #[k,origin])
    #[q.term,x,mkNatLit (stop-origin),q.proof,refl ``Nat x]
  decl label (mkApp (app ``Bits #[k,origin]) x) pf
  return ⟨⟨x,mkConst label⟩,origin,value⟩

private def level (stem : Name) (k width size : Nat) (tiles : Array Tile) :
    CoreM (Array Tile) := do
  let mut out := #[]
  for j in [:(size+width-1)/width] do
    let a := j*width
    let b := min size (a+width)
    let (v,f) ← tileProof k width a b tiles false
    out := out.push (← saveTile (stem.num (k+1) |>.num j) (k+1) a b v f)
  return out

private def closeRange (stem name : Name) (width lo hi : Nat) (w : Array Tile) : CoreM Unit := do
  let mut previous := mkConst ``Strict.root
  for j in [:(hi+1-lo+width-1)/width] do
    let a := lo+j*width
    let b := min (hi+1) (a+width)
    let (r,t) ← tileProof 3 width a b w true
    if r != (1 <<< (b-a))-1 then throwError "incomplete final tile at {a}"
    let q := mkAppN (app ``Strict.close #[4,a,b-1])
      #[t.term,t.proof,refl ``Bool (mkConst ``Bool.true)]
    let pf := if j == 0 then q else mkApp2 (app ``Strict.join #[4,lo,a-1,b-1]) previous q
    let label := if b == hi+1 then name else (stem.num 4).num j
    decl label (app ``Strict.Range #[4,lo,b-1]) pf
    previous := mkConst label

def certify (stem name : Name) (width x y z lo hi : Nat) : CoreM Unit := do
  if width == 0 || lo > hi then throwError "invalid tile parameters"
  let u ← level stem 0 width x #[initial]
  let v ← level stem 1 width y u
  let w ← level stem 2 width z v
  closeRange stem name width lo hi w

/-- A separate build can store public support lemmas between adjacent layers.
    A named natural number is used again as a proposed operand. The kernel checks referenced proofs at each use. -/
private def restore (stem : Name) (k width size : Nat) : CoreM (Array Tile) := do
  let mut out := #[]
  for j in [:(size+width-1)/width] do
    let label := (stem.num k).num j
    let n := label.str "mask"
    let .defnInfo d ← getConstInfo n | throwError "missing tile definition"
    let some v := d.value.nat? | throwError "expected a literal tile definition"
    let x := mkConst n
    out := out.push ({ term := x, proof := mkConst label, origin := j*width, value := v } : Tile)
  return out

def makePair (stem : Name) (width x y : Nat) : CoreM Unit := do
  if width == 0 then throwError "zero width"
  let u ← level stem 0 width x #[initial]
  let _ ← level stem 1 width y u

def makeTriples (stem : Name) (width y z first last : Nat) : CoreM Unit := do
  let v ← restore stem 2 width y
  for j in [first:last] do
    let a := j*width
    let b := min z (a+width)
    if b <= a then throwError "invalid layer endpoint"
    let (r,t) ← tileProof 2 width a b v false
    let _ ← saveTile ((stem.num 3).num j) 3 a b r t

def makeInterval (stem name : Name) (width z lo hi : Nat) : CoreM Unit := do
  if width == 0 || lo > hi then throwError "invalid segment"
  let w ← restore stem 3 width z
  closeRange (stem.num lo) name width lo hi w

end Pollock.StrictBuilder
