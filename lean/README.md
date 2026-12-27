# Lean proofs

[Paper](../paper/octahedral.pdf) · [Verification boundaries](../paper/audit.tex) · [Statements in full](AuditStatements.lean) · [Computations](../verification/README.md)

## Rebuild

Use Git, Python 3.10 or later, and Lean with Lake. The [toolchain file](lean-toolchain) selects Lean 4.37.1. Use the checked-in [manifest](lake-manifest.json). The only direct library dependency is [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The [three-square criterion](Pollock/Gram/Squares.lean) follows from the determinant-one case of the lattice construction inside this project. See also [Traverso Gianini's formalization](https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5) for the related auxiliary-prime construction.

From the **repository root**, these are separate verification options.

```sh
python -B verification/kernel.py --source-only
python -B verification/kernel.py --eight --cache --jobs 2
python -B verification/kernel.py --cache --jobs 1
```

1. The offline source scan checks for prohibited constructs and compares all nine revisions in the manifest with the expected ones. It does not run Lean.
2. The short build verifies the unconditional eight-term result, including its sharp positive version. [AuditEight](AuditEight.lean) checks the types directly and prints the axioms of fourteen declarations.
3. The full build also runs the large finite proofs, estimates and separate regular-form argument. It needs several gigabytes of space for generated objects. Use one job on memory-constrained machines. The wrapper sets `LEAN_NUM_THREADS` and limits CPU affinity on Windows and on systems supporting `sched_setaffinity`. The pinned Lake version does not accept the build flag `-j`.

The first build needs access to the Git dependencies. The optional `--cache` retrieves the mathlib inputs imported across the project. Omit it to build missing dependencies from source or to reuse a prepared checkout. There are no precompiled project proofs in this repository. A warning in the build or a diagnostic in any audit fails the check.

For a direct check from **this directory**, after preparing the dependencies, run

```sh
lake build Pollock.PositiveEight
lake env lean AuditEight.lean
```

The corresponding full set of build targets is `Pollock Pollock.Conditional Pollock.Moment.Result Pollock.Companion Pollock.Gram.Result Pollock.Switch.Result Pollock.Table.Individual`. [AuditAll](AuditAll.lean) collects the axiom dependencies of every visible declaration from the project modules. The wrapper compares this module list with all source paths, checks statement tests, and reads the individual reports from the other `Audit*.lean` files. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. An ordinary mathematical premise is a parameter of a theorem. Printing the axioms does not discharge such a premise.

### Checks on this revision

A clean build with one job, the pinned dependencies and the mathlib cache passed without warnings. No compiled project files were present at the start. There are 36 audit files. `AuditStatements` checked 163 restatements, and 34 files supplied 2,721 individual axiom reports. `AuditAll` checked 79,050 visible declarations across 587 modules, including 66,815 theorem declarations. These counts include generated auxiliary declarations and individual finite checks.

We also compiled the short proof in a separate directory containing just its 28 project modules, `AuditEight.lean` and the three configuration files. Its 14 axiom reports used only the standard axioms listed above. The [source import check](../verification/claims.py) computes the module sets for both audits.

For an additional kernel replay after the full build, run the following in this directory.

```sh
export LEAN_NUM_THREADS=1
lake env lean -o .lake/build/lib/lean/AuditEight.olean AuditEight.lean
lake env leanchecker -v --fresh AuditEight
lake env lean -o .lake/build/lib/lean/AuditStatements.olean AuditStatements.lean
lake env leanchecker -v --fresh AuditStatements
```

Both replays passed. The checker bundled with Lean uses the same kernel as the build. It starts with an empty environment and replays imported declarations as well, skipping unsafe and partial declarations. All theorem hypotheses still apply.

Lean also checked 320 generated example declarations. The [one-form tests](../verification/README.md) generate 64 of them and the [regular-form tests](../companion/README.md) generate 242. The other 14 were produced by the two command-line tools. Some targets repeat. These examples check individual certificates and do not establish a universal bound or a finite cover.

## Results without external premises

All declaration names below are relative to `Pollock`. We permit index zero for an upper bound on the number of terms. A positive representation uses strictly positive indices throughout.

| Result | Statement | Source |
| --- | --- | --- |
| `Gram.three_squares`, `gauss` | Gauss–Legendre criterion, including zero, and the triangular-number theorem | [Squares](Pollock/Gram/Squares.lean), [Eight](Pollock/Eight.lean) |
| `theorem1` | At most eight terms for every positive integer | [Eight](Pollock/Eight.lean) |
| `theorem1_positive`, `theorem1_exact`, `sharp_eight` | Exactly eight positive terms from 221, with 68 exceptions below it, last 220 | [PositiveEight](Pollock/PositiveEight.lean) |
| `four_hundred`, `seven_kernel` | Four terms from 65,285,684 through $10^8$ and greedy extensions | [Hundred](Pollock/Hundred.lean) |
| `row3`, `row4`, `row5`, `exactly_six`, `exactly_seven` | Exact omission statistics, including the twelve numbers that need seven | [Statistics](Pollock/Statistics.lean) |
| `theorem3_kernel`, `kernel_positive` | Seven terms through 5743135375240498142992904298156, all positive from 251 | [StrictKernel](Pollock/StrictKernel.lean) |
| `theorem3_batch`, `batch_positive` | Seven terms through 13892691895960432335033106033033339, all positive from 251 | [Batch.Result](Pollock/Batch/Result.lean) |

The short proof uses [asymmetric pairs](Pollock/Eight.lean), [lifting](Pollock/Lift.lean), [bounds](Pollock/Box.lean) and small exact computations. The [prime-modulus proofs](Pollock/Projective/Result.lean) take explicit projective Hasse and Bombieri estimates and a short-prime theorem. The [geometric irreducibility](Pollock/Plane.lean), [zero fibre](Pollock/Conic.lean) and [nodal count](Pollock/Nodal.lean) are proved algebraically. The [affine corrections](Pollock/Projective/Normal.lean) lead to a uniform coefficient of six. [Parseval](Pollock/Projective/Parseval.lean), a [twenty-column support](Pollock/Projective/Stairs.lean) and the [297-prime check](Pollock/Projective/Bridge.lean) bring the large-range cutoff to $10^{13}$.

The finite interval proofs use integer masks evaluated by kernel reduction. In the largest of these proofs [Pair](Pollock/Batch/Pair.lean) feeds 14 triple modules and 44 final blocks. The [greedy extension](Pollock/Strict.lean) only needs interval coverage at its input.

### Proper spinor genus

[One proper spinor genus](Pollock/Spin/Genus.lean) is an unconditional theorem about families of local lattices. The proof starts with [reflection words](Pollock/Spin/Decomposition.lean), identifies their norm with [quaternion norm](Pollock/Spin/Norm.lean), and checks the [similarity to the diagonal form](Pollock/Spin/Diagonal.lean). [Local stabilizers](Pollock/Spin/Local.lean), [a rational rotation](Pollock/GlobalNorm.lean) and [integrality outside finitely many primes](Pollock/Spin/Restricted.lean) realize the factorization. See [AuditSpinor](AuditSpinor.lean).

### Independent norm calculation

[Waibel.petersson_bound](Pollock/Cusp/Petersson.lean) bounds the unnormalized Petersson integral by 1,890,000,000 for **every** finite convex genus average. The kernel proves the [determinant and dual frequencies](Pollock/Cusp/Dual.lean), [three-dimensional Poisson identity](Pollock/Cusp/Three.lean), [theta transformation](Pollock/Cusp/Automorphy.lean), [right coset enumeration](Pollock/Cusp/Cosets.lean), [integrability](Pollock/Cusp/Domain.lean) and numerical bound. [AuditCusp](AuditCusp.lean) checks the dependencies.

### Regularity for the 95 forms and for all of Table I

[`Switch.jonesPall`](Pollock/Switch/Verified.lean) proves the local-to-integral implication for every entry in the [list of 95 forms](Pollock/Companion/Forms.lean). No regularity classification is assumed. [The elementary formulation](Pollock/Switch/Natural.lean) allows zero and concludes with nonnegative integral coordinates. It suffices to have solutions at all powers of 2, 3 and 5. For positive targets, [`Switch.single`](Pollock/Switch/Criterion.lean) reduces this to the single modulus $120n$. By [`Switch.optimal`](Pollock/Switch/Optimal.lean), a fixed positive multiplier $C$ works for every target and every form in the list exactly when $120$ divides $C$. The list comes from Jones and Pall. See the [companion note](../companion/checking.pdf) for the mathematical proof and references.

- The 81 forms in [the reduced list](Pollock/Gram/Verified.lean) follow from [four small determinants](Pollock/Gram/Base.lean), [finite transfers](Pollock/Gram/Transfer.lean) and [diagonal specialization](Pollock/Gram/Verified.lean). See [AuditGram](AuditGram.lean).
- The additional 14 use [nine more transfers](Pollock/Switch/Branch.lean), [local division](Pollock/Switch/Divide.lean), [unbounded divisibility](Pollock/Switch/Infinite.lean) and [prime rotations](Pollock/Switch/Obtain.lean). For the rotations, Lean checks [the auxiliary prime](Pollock/Switch/Auxiliary.lean), [two linear conditions](Pollock/Switch/Box.lean), [norm reduction](Pollock/Switch/Eigen.lean), [integrality](Pollock/Switch/Rotation.lean) and [coordinate congruences](Pollock/Switch/Toggle.lean). See [AuditSwitch](AuditSwitch.lean) and the independent [arithmetic replay](../companion/regularity.py).

[Table.regular](Pollock/Table/Entries.lean) extends this to the **102** distinct entries of Jones and Pall's Table I. The additional forms are $(1,12,36)$ and [six forms](Pollock/Table/Six.lean) obtained from the determinant 21 construction. Powers of 2, 3, 5 and 7 suffice for this larger list. [Table.single and Table.optimal](Pollock/Table/Criterion.lean) give the sharp uniform modulus $840n$. [AuditTable](AuditTable.lean) checks the new proofs. This verifies the listed entries without asserting a classification of other forms. The seven-term covers use only the two smaller lists.

[`Table.bounded`](Pollock/Table/Digits.lean) decides representation for all 102 entries by at most 432 residue triples. This bound counts trials independently of the valuations of the target. The proof uses a [window of possible valuations](Pollock/Table/Window.lean) and [one unit square correction](Pollock/Table/Adjust.lean). [`Table.profile_iff`](Pollock/Table/Profiles.lean) also applies the test to every lift in a partial local profile. The [independent program](../companion/digits.py) checks that the two methods agree.

[`Table.seven`](Pollock/Table/Individual.lean) turns a verified `Table.Certificate` into seven positive terms with no board input. The same module checks the individual targets $B_7+1$, $N_0^{(7)}$ and $N_0^{(7)}+1$. To generate more examples, see [the commands](../companion/README.md). The separate theorem `Table.from_board` proves existence of certificates from either finite cover for $n\ge2^{100}$.

The two board implications below have different [finite tree inputs](Pollock/Companion/Board.lean). The project does not import the C++ output as proof terms.

## Results with visible inputs

| Declaration | Inputs beyond the integer and range | Consequence |
| --- | --- | --- |
| [`theorem2_positive`](Pollock/Periods.lean) | `PeriodInput F`, `GRH F` | Seven positive terms for $n\ge46900\cdot 2^{189}$ |
| [`theorem3`](Pollock/Range.lean) | `Words.PositivePassed 65285684 B₄` | At most seven terms through $B_7$ |
| [`Sharp.positive`](Pollock/Sharp/Result.lean) | `Sharp.Input F`, `Sharp.GrenieMolteni`, `GRH F` | Seven positive terms from $10^{44}$ |
| [`Sharp.sieved_seven`, `Sharp.sieved_positive`](Pollock/Sharp/Overlap.lean) | `Words.PositivePassed 65285684 B₄`, `Sharp.Input F`, `Sharp.GrenieMolteni`, `GRH F` | All positive targets, seven positive terms from 251 |
| [`Even.positive`](Pollock/Even/Result.lean) | `Even.Input F`, `Even.PrimeIdeal`, `SquarefreeGRH F` | Seven positive terms from $135\cdot10^{32}$ |
| [`Moment.large`](Pollock/Moment/Result.lean) | `Moment.Input F`, `SquarefreeGRH F` | Seven positive terms from $56\cdot10^{29}$ |
| [`Switch.board_seven`](Pollock/Switch/Result.lean) | `Companion.Board` | Seven terms for all positive integers via the [95-form cover](../companion/README.md) |
| [`Gram.board_seven`](Pollock/Gram/Result.lean) | `Gram.Board` | Same conclusion via the 81-form cover |

The [formal GRH restriction](Pollock/Even/Hypothesis.lean) keeps even levels dividing 7410 in the last two analytic estimates. [`conditional_seven`](Pollock/Conditional.lean) and [`Moment.seven`](Pollock/Moment/Result.lean) combine those estimates with the large and small kernel intervals respectively. Each implication covers all positive integers without a C++ premise.

The family `F` is a parameter. The paper supplies the mathematical interpretation of its [period data](Pollock/Periods.lean), [functional equations](Pollock/Jensen/Automorphic.lean) and [Euler products](Pollock/Jensen/Data.lean), [local models](Pollock/Torus/Inertia.lean) and [Hecke equations](Pollock/Canonical/Periods.lean) at $p$. The code constructs the [primitive quadratic characters](Pollock/Quadratic/Primitive.lean), computes [conductor exponents](Pollock/Euler/Exponents.lean) from the local Artin formulas and verifies [compatibility of the traces](Pollock/Euler/Data.lean) from the local parameters. It derives the numerical inequalities and additive conclusions from these inputs. There is no construction of the full theory of automorphic forms in this development.

[Right ideal principality](Pollock/Hurwitz/Division.lean) and [simultaneous lifting](Pollock/Hurwitz/Motion.lean) give class number one. With the [column-lattice action](Pollock/Hurwitz/Action.lean), Lean proves that the base has exactly 24 rotations. [Transport of orientations](Pollock/Hurwitz/Incidence.lean) derives the counting bijection from the equivariant projections. See [AuditHurwitz](AuditHurwitz.lean).

Lean constructs the [restricted product](Pollock/Canonical/Adeles.lean), the [diagonal action](Pollock/Canonical/Embedding.lean) and the [local groups](Pollock/Canonical/Catalogue.lean). The [two projections](Pollock/Canonical/Incidence.lean) have fibers indexed by [directions](Pollock/Canonical/Direct.lean) and [orientations](Pollock/Canonical/Reverse.lean). The [finite list of classes](Pollock/Canonical/Classes.lean) exists, with the identity as the first representative. The [stabilizer tests](Pollock/Canonical/Scenes.lean) and [atom weights](Pollock/Canonical/Measures.lean) are derived on that list. See [AuditCanonical](AuditCanonical.lean).

For the mass estimates, [the rotation action](Pollock/Weights/Images.lean) descends to the rational projective group. Lean checks the [dyadic displacement](Pollock/Weights/Movement.lean), [norm parity](Pollock/Weights/Parity.lean) and [trace exclusions](Pollock/Weights/Traces.lean). [Orthogonality](Pollock/Weights/Partition.lean) bounds each part by four. The [marked and unmarked estimates](Pollock/Weights/Based.lean) thus use the same objects as the mass formula. See [AuditWeights](AuditWeights.lean). The alternative congruence argument has its own [local representation hypotheses](Pollock/Stabilizer/Finite.lean).

The exact dimensions in the even case are derived from [column lattice tests](Pollock/Edges/Endpoints.lean). The kernel proves [trace divisibility](Pollock/Edges/Tuple.lean), [nonscalarity](Pollock/Edges/Scalar.lean), [the eigenline parametrization](Pollock/Edges/Fiber.lean), [the trace slices](Pollock/Edges/Coordinates.lean) and [the labeling of the stabilizers](Pollock/Edges/Loops.lean). See [AuditEdges](AuditEdges.lean).

The [return counts](Pollock/Moment/Analytic.lean) use the same spectral input as the even-residual bound. `Moment.Input` abbreviates `Even.Input`. Lean identifies the [target axes](Pollock/Canonical/Start.lean) and proves the [test for a return](Pollock/Canonical/Visits.lean) for arbitrary rational rotations. See [AuditVisit](AuditVisit.lean). Lean constructs the [neighbor matrices](Pollock/Canonical/Positions.lean), proves their [row sums](Pollock/Canonical/Rows.lean) and obtains the [counting rule](Pollock/Canonical/Projection.lean) at every nonsingular integral matrix. It derives the [divisibility conditions](Pollock/Circuit/Divisors.lean), treats [both directions of homothety](Pollock/Circuit/Homothety.lean), constructs the [signed row bijection](Pollock/Circuit/Window.lean) and [stabilizer fibers](Pollock/Circuit/Returns.lean) and proves the [two-step trace formula](Pollock/Circuit/Table.lean). See [AuditCircuit](AuditCircuit.lean).

The torus classes are taken [before forgetting the axis](Pollock/Canonical/Sites.lean). An [integral vector](Pollock/Canonical/Vectors.lean) and the directions give [finiteness](Pollock/Canonical/Finite.lean). The [normalized integral](Pollock/Canonical/Mean.lean) gives equal weights before any repeated class labels are combined. Lean constructs [finite-support torus representatives](Pollock/Canonical/Atoms.lean) and computes the [initial periods](Pollock/Canonical/Periods.lean). See [AuditPeriods](AuditPeriods.lean).

The translation uses a choice of [class list](Pollock/Orbit/Atlas.lean) and the Hecke equations at $p$ on that list. The equations use the [parameters of the standard Euler factors](Pollock/Orbit/Coefficients.lean). The [permutation of neighbors](Pollock/Orbit/Reindex.lean) extends the equations to [matrix tuples](Pollock/Orbit/Evaluation.lean). See [AuditNeighbors](AuditNeighbors.lean). Lean also verifies [existence and uniqueness of the local representatives](Pollock/Orbit/Unique.lean), [the Hecke recurrence](Pollock/Orbit/Powers.lean), [the product of local sums](Pollock/Orbit/Tensor.lean), [the local denominators](Pollock/Orbit/Transport.lean) and [recovery from a double coset equality](Pollock/Orbit/Classes.lean). See [AuditOrbit](AuditOrbit.lean) for the individual declarations.

Lean proves the partial fractions directly from [Poisson–Jensen](Pollock/Jensen/Poisson.lean). It checks the [positive difference limit](Pollock/Jensen/Limit.lean), [termwise differentiation](Pollock/Jensen/Derivative.lean) and [enumeration with multiplicity](Pollock/Jensen/List.lean). The automorphic data give the centered gamma completion and its analytic properties, together with the Euler derivative on the half-plane of absolute convergence. The [character proof](Pollock/Jensen/Order.lean) derives the growth bound from two Mellin integrals and the gamma integral. It includes conductor one and uses the [two pole corrections](Pollock/Jensen/Pole.lean). See [AuditJensen](AuditJensen.lean).

The explicit formulas are proved in [AuditExplicit](AuditExplicit.lean)'s dependencies. Lean proves the [Dirichlet expansion](Pollock/Explicit/Dirichlet.lean) from mathlib and recovers the [adjoint expansion at six fifths](Pollock/Explicit/Integration.lean) by integration.

[Uniqueness of the Laplace transform](Pollock/Explicit/Unique.lean), [Fubini](Pollock/Explicit/Fubini.lean) and [decay at every frequency](Pollock/Explicit/Oscillation.lean) give a [common formula for compact tests](Pollock/Explicit/Identity.lean). The special cases are [two Poisson comparators](Pollock/Explicit/Poisson.lean), the [four-ramp decomposition of the tent](Pollock/Explicit/PrimeTest.lean) and the [smoothed residue identity](Pollock/Explicit/Contour.lean). The last uses [termwise differentiation](Pollock/Explicit/Derivative.lean) and the same primitive for zeros and trivial poles. The hypothesis `Sharp.Input F` is definitionally `PeriodInput F`.

The [pointwise residue identity](Pollock/Contour/Smoothed.lean) is used before any inequalities. Lean proves [the shift](Pollock/Contour/Interval.lean), [absolute bounds for both series](Pollock/Contour/Residues.lean), [finite support and the integrated prime sum](Pollock/Contour/Cut.lean) and [the central estimates](Pollock/Contour/Result.lean). The Hadamard and Guinand–Weil formulas use the same zero lists. See [AuditContour](AuditContour.lean).

The [adjoint calculation](Pollock/Euler/Central.lean) computes the trace-zero commutant in each local model. The [Artin formulas](Pollock/Euler/Artin.lean) give exponent two at every bad prime, in particular at two. The conductor equals the square of the product of the distinct primes in the newform level and divides $7410^2$.

The proof of `theorem2_positive` uses [Euler omissions](Pollock/Euler/Omissions.lean) at all discriminants and the [second square-factor table](Pollock/Sharp/Imprimitive.lean). Its log ratio is at most $-0.73818$ in `direct_margin`. A second estimate of $-1.67947$ in `spectral_margin` takes the extra premise `LLS.Bound` from Lamzouri–Li–Soundararajan.

The [alignment](Pollock/Orbit/Align.lean) uses a single seed before class labels are chosen. [Edge reversal](Pollock/Orbit/Edge.lean) and [dyadic parity](Pollock/Torus/Model.lean) give the integral action of the compact subgroups. The [completed formula](Pollock/Torus/IntegralFormula.lean) uses the global identity, Haar data, representation laws and coordinates for the tori. Away from the discriminant, Lean derives [the radial recurrence](Pollock/Torus/Distance.lean), proves [absolute convergence](Pollock/Torus/Radial.lean) and evaluates [both unramified integrals](Pollock/Torus/Unramified.lean). At every prime of the discriminant Lean calculates [the volume](Pollock/Torus/Measure.lean) and integrates the normalized matrix coefficient. At the spherical primes it uses the [degree-p equation](Pollock/Torus/Neighbor.lean) on [two cosets](Pollock/Torus/Unmarked.lean). At the other primes it uses [torus membership](Pollock/Orbit/Centralizer.lean), including the factor at two. The [radial Gaussian integrals](Pollock/Torus/Infinite.lean) give the quotient volume at infinity. See [AuditCST](AuditCST.lean).

For the longer computation the implication from word tests to representations is in [Words](Pollock/Words.lean) and [Tiles](Pollock/Tiles.lean). The actual evaluation beyond the kernel intervals is external. The [replay instructions](../verification/README.md) distinguish checking the recorded rows from executing the search.
