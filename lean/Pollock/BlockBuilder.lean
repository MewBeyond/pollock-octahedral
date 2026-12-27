module

public meta import Lean
public import Pollock.Blocks

/-! Generate normal theorem declarations. All proposed bit vectors, counts,
    endpoints and bounds are checked by kernel conversion against reflexivity. -/
public meta section
namespace Pollock.BlockBuilder
open Lean

private def prove (name : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.thmDecl { name, type, value, levelParams := [] })

private def reflNat (n : Nat) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit n)

private def reflTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def appN (op : Name) (args : Array Nat) : Expr :=
  mkAppN (mkConst op) (args.map mkNatLit)

private def checkRow (name : Name) (k b hi last size : Nat) (hb : Expr) : CoreM Unit := do
  let n := (hi+32)/32
  let ty := appN ``Blocks.Row #[k,hi,last,size]
  let pf := mkAppN (appN ``Blocks.row #[k,b,hi,last,size,n])
    #[hb,reflTrue,reflTrue,reflTrue,reflNat size,reflNat 0,reflNat ((1 <<< (hi-last))-1)]
  prove name ty pf

/-- The input rows have the format (name, number of summands, last gap, number of gaps).
    No file access or dynamic library is used. -/
def certify (stem : Name) (k maxIndex blockSize hi : Nat)
    (rows : Array (Name × Nat × Nat × Nat)) : CoreM Unit := do
  if blockSize == 0 then throwError "empty block"
  let top := hi+1
  let cutoff := (1 <<< top) - 1
  let mut b := 1
  let mut hb := appN ``Blocks.root #[top]
  for level in [:k] do
    let mut acc := 0
    let mut ha := appN ``Blocks.empty #[level,top]
    for z in [:(maxIndex+blockSize)/blockSize] do
      let start := z*blockSize
      let stop := min (start+blockSize) (maxIndex+1)
      let mut result := acc
      for j in [start:stop] do
        result := result ||| (b <<< ((2*j^3+j)/3))
      result := result &&& cutoff
      let label := (stem.str "stage").num level |>.num start
      let pf := mkAppN (appN ``Blocks.step #[level,top,b,acc,start,stop-start,result])
        #[hb,ha,reflNat result]
      prove label (appN ``Blocks.Stage #[level,top,result,stop]) pf
      acc := result
      ha := mkConst label
    b := acc
    let label := (stem.str "complete").num (level+1)
    let pf := mkAppN (appN ``Blocks.close #[level,top,b,maxIndex+1]) #[ha,reflTrue]
    prove label (appN ``Blocks.Exact #[level+1,top,b]) pf
    hb := mkConst label
    for (name,t,last,size) in rows do
      if level+1 == t then checkRow name t b hi last size hb

end Pollock.BlockBuilder
