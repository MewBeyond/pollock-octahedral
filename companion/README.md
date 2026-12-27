# Checking a seven-term cover

[Read the note](checking.pdf) · [LaTeX](checking.tex) · [95-form theorem](../lean/Pollock/Switch/Result.lean) · [81-form theorem](../lean/Pollock/Gram/Result.lean) · [Main results](../README.md)

[Chen Yanxi, version 1.1.0](https://github.com/yxchen-leo/pollock-octahedral-conjecture/releases/tag/v1.1.0) gives a computer-assisted solution of Pollock's octahedral problem. We rederive the reduction, prove regularity for all 95 forms in Lean, and recompute the cover with two programs. We also check a second cover using just 81 forms.

The computer-assisted conclusion is that **every positive integer is a sum of at most seven octahedral numbers**. From 251 onwards all seven terms can be positive. There are exactly 85 positive integers without a representation by seven positive terms, the last being 250. This argument uses no GRH. The three main theorems in the parent directory do not depend on these computations.

## The mathematical part

The forms come from [Jones and Pall, Table I, page 190](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/5599-11511_2006_Article_BF02547347.pdf#page=26). [The 81 forms in the reduced list](regularity.tex) follow from four small determinants and 79 finite transfer certificates. [The other 14](switches.tex) use nine more transfers, local division, two rotations with denominator three and a quaternion construction. The [Lean proof of regularity](../lean/Pollock/Switch/Verified.lean) has no classification premise. [The elementary formulation](../lean/Pollock/Switch/Natural.lean) includes zero and requires only solvability modulo all powers of 2, 3 and 5.

For a positive target $n$ a [single congruence](../lean/Pollock/Switch/Criterion.lean) modulo $120n$ is equivalent to representation. This multiplier is [optimal](../lean/Pollock/Switch/Optimal.lean) for the list of 95. A fixed positive $C$ gives such a criterion modulo $Cn$ for every target and every form if and only if $120$ divides $C$.

The [full Table I](table.tex) has **102 entries**. The same construction handles determinant 21. Together with $(1,12,36)$, six forms involving the prime 7 complete the [proof for all 102](../lean/Pollock/Table/Entries.lean). On this larger list the [least uniform multiplier](../lean/Pollock/Table/Criterion.lean) is $840$. Neither cover uses the seven extra forms. We make no classification claim about other forms.

For all 102 entries, [a second test](../lean/Pollock/Table/Digits.lean) takes at most **432 residue triples** per target, independent of the size of the target. The count refers to trials, not bit complexity. Run `python -B companion/digits.py 1 21 21 0 1 241` to see the obstruction at 7 for 241. With no arguments the [program](digits.py) checks all 417,894 cases for targets from 0 through 4096 against integer sums. It also checks all 15,390 local profiles used or considered by the larger search against the convolution algorithm.

The kernel checks each matrix identity and the complete residue tests. [regularity.py](regularity.py) tests 152,622 local vectors at the five determinants and separately recomputes all 88 transfers with 379 return matrices and 38,982 vectors. It checks the 47 right multipliers against all 5,750 quaternion residue tuples before filtering, of which 868 meet the norm tests.

## The external part

Each traversal uses integer acceptance tests and covers the same real domain. The implementations differ in table generation, window search, evaluation at three and five, branch order and cutoffs. A cutoff leaves states unresolved. Every failed square must be subdivided or the run fails. Both programs check the final area separately for each of the 44 fine derivative residues.

| Forms | Traversal | Strips | Boxes with derivative class | Root prefixes | Local test visits | Unresolved |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 95 | [Taylor](roots.csv) | 128 | 4,997,772 | 1,025,767,616 | 13,187,111,531 | 0 |
| 95 | [Product](products.csv) | 128 | 3,475,300 | 1,457,483,770 | 8,125,520,559 | 0 |
| 81 | [Taylor](roots81.csv) | 128 | 6,032,660 | 1,527,660,386 | 19,138,730,732 | 0 |
| 81 | [Product](products81.csv) | 128 | 4,109,464 | 2,143,888,792 | 11,170,160,539 | 0 |

[roots.cpp](roots.cpp) builds local tables with cyclic shifts. [products.cpp](products.cpp) reads the results of [integer convolution](profiles.py). The CSV files record counts for each strip and level and serve as replay targets. They contain no proof terms.

## Reproduce from the repository root

Use Python 3.10 or later and a C++20 compiler supporting signed 128-bit integers and `-ftrapv`. To change the default compiler, append `--cxx clang++` or `--cxx zig c++` to a command that compiles code. The checks use no downloaded data.

```sh
python -B companion/regularity.py
python -B companion/digits.py
python -B companion/review.py
python -B companion/review.py --reduced
python -B companion/compare.py
python -B companion/compare.py --reduced
python -B companion/review.py --replay both --strips 0 1
python -B companion/review.py --reduced --replay both --strips 0 1
```

- [review.py](review.py) without `--replay` checks the two logs, validates the literal form lists, regenerates the Python tables and checks the partition accounting.
- [compare.py](compare.py) compiles [probe.in](probe.in) together with the Taylor code. For the 95 forms it compares 1,140,204,520 local Boolean entries and samples 132,408 candidates by direct integer evaluation. With `--reduced` the counts are 1,074,173,100 and 124,740. Both comparisons also verify 64,000 five-adic masks of 50 states.
- Strip intervals are half-open. Omit `--strips 0 1` to run the entire search. To select just one traversal use `--replay roots` or `--replay products`. Neither overwrites the archived logs.

## A certificate for one integer

The [generator](certificate.py) emits a proof of a seven-term representation. It gives a proof of existence, without computing all seven indices. To get explicit indices instead see [the witness tools](../verification/README.md). The generated source takes no GRH or cover premise. From 251 on the proof uses seven positive indices. For smaller inputs it allows zero slots.

```sh
python -B companion/certificate.py 17 251 185663897915887419770187330982843479761424499
python -B companion/certificate.py --lean Seven.lean 17 251 185663897915887419770187330982843479761424499
cd lean
lake build Pollock.Table.Individual
lake env lean ../Seven.lean
```

Use a new output file and prepare the [Lean dependencies](../lean/README.md) first. For targets below $2^{100}$ the program cites the kernel interval. At and above it the program enumerates the compatible rescalings before filtering. It shifts the three roots of $2x^3+x=3n$ modulo $12T$ by $-2T\sum f_i$. Section 11 of the [note](checking.pdf) derives this shift. A residual $M=hb$ with $b$ represented by the regular form gives the certificate. The [Lean checker](../lean/Pollock/Table/Individual.lean) uses only the arithmetic tests on the submitted numbers. The search algorithm itself runs outside the kernel. A new certificate can differ from one of the fixed examples.

For a wider regression test, run the following from the repository root.

```sh
python -B companion/certificate_tests.py --lean Examples.lean
cd lean
lake build Pollock.Table.Individual
lake env lean ../Examples.lean
```

[The test](certificate_tests.py) rejects malformed certificates and an obstruction at two. It enumerates 126 small sets of shifts directly, checks 94,384 rescalings of 1,255 shapes and recovers the two filtered lists of 1,226 and 1,155 shapes by the bounded local test. The generated file contains 242 examples. One set starts with explicit indices for each of the 102 forms. The remaining 140 use the generator at boundary and sample inputs. Omit `--lean Examples.lean` for the Python tests alone.

The three built-in examples use $(1,16,16)$ for $B_7+1$, $(1,8,64)$ for $N_0^{(7)}$ and $(1,3,36)$ for $N_0^{(7)}+1$. These are individual unconditional checks at the boundaries of the main results.

## Scope of the Lean proof

[Board](../lean/Pollock/Companion/Board.lean) implies [Search](../lean/Pollock/Companion/Digits.lean), which implies [Cover](../lean/Pollock/Companion/Cover.lean). The [tree](../lean/Pollock/Companion/Tree.lean) and [mask](../lean/Pollock/Companion/Masks.lean) lemmas verify the pruning and subdivision rules. The [worked example](../lean/Pollock/Companion/Example.lean) checks one leaf, including all local lifts and an explicit seven-term sum for $2^{100}+2$.

The results `board_seven`, `board_positive` and `board_exceptions` in `Pollock.Switch` take only `Companion.Board`. The matching statements in `Pollock.Gram` take only `Gram.Board`. For either list the remaining external input is finite coverage, including correctness of the programs, table generation and machine arithmetic. See [AuditStatements](../lean/AuditStatements.lean) for the exact hypotheses.

由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成
