# Numerical verification

[Paper](../paper/octahedral.pdf) · [Finite argument](../paper/finite.tex) · [Lean checks](../lean/README.md) · [Current integer endpoints](../lean/Pollock/Range.lean)

Use Python 3.10 or later with the standard library and a C++20 compiler on a 64-bit machine. Run the commands from the repository root. Files with a `strict` prefix use positive indices. Files with a `range` prefix allow a zero index. The two series have independent endpoints. The separate [PDF build](../paper/README.md) also uses pypdf.

## Check the records

```sh
python -B verification/claims.py
python -B verification/audit.py
python -B verification/crosscheck.py
python -B verification/positives.py
```

- [claims.py](claims.py) compares the theorem statements, parameters and computational totals with the paper and guides. It also reads the source import lines. Both full audits reach all 587 project modules. The short proof reaches 28. The three main results are separate from the companion cover, and the regularity proofs do not import the board. These source checks complement the [kernel checks](../lean/README.md).
- [audit.py](audit.py) verifies the partition, hit counts, probe bounds and final marker for every run. It extracts $B_4$ from the Lean source and recomputes all three maximal greedy steps. It checks the inclusive integer endpoints against the paper and Lean. This command alone does **not** execute the large bit tests.
- [crosscheck.py](crosscheck.py) builds the full table through $10^8$ from the empty sum by Boolean polynomial multiplication, generating the terms as sums of consecutive square pyramids. It compares the counts, last gaps, fingerprints and lists with [small.txt](small.txt). In this range 168 integers need six terms and 12 need seven.
- [positives.py](positives.py) computes the small positive-index exception sets and checks the parameters of the two kernel-only interval proofs. Run the [Lean audit](../lean/README.md) to verify those proofs.

The positive series consists of 93,143 segments. It records 99,999,934,714,316 word hits and one extra point, covering $65285684$ through $10^{14}$ inclusive. For example, $10^{14}$ has indices $302,981,7184,53089$. Appending $7071066,10855924171,653039685519817$ gives the seven-term endpoint. Both sums are checked in [AuditStatements](../lean/AuditStatements.lean).

## Execute the bit tests

```sh
c++ -O3 -std=c++20 verification/sieve.cpp -o sieve
c++ -O3 -std=c++20 -pthread verification/dense.cpp -o dense
python -B verification/replay.py ./sieve ./dense
python -B verification/replay.py ./sieve ./dense --all
python -B verification/replay.py ./sieve ./dense --controls --all
```

Use the actual executable names, for example `sieve.exe` and `dense.exe` on Windows. The default [replay](replay.py) checks the small table, selected segments, unaligned ranges, thread agreement and two negative controls. Use `--all` for every positive interval. Add `--controls` to select the zero-padded series instead. Use `--run 2` in place of `--all` to repeat just file 02 of the selected series. Use `--threads 1` to restrict the high-interval verifier to one worker. Replays compare the complete output line by line without overwriting the transcripts.

The [smaller verifier](sieve.cpp) accepts `small B`, `positive A B` and `range A B`. The [bucket verifier](dense.cpp) accepts `A B threads [positive]` for $10^8\le A\le B\le10^{14}$ and one or two workers. Both use inclusive endpoints. The bucket verifier's upper limit is a capacity bound. The claimed endpoint is the one in [Range.lean](../lean/Pollock/Range.lean) checked by the transcripts.

| Series | First file | Subsequent files |
| --- | --- | --- |
| Positive | `strict01.csv` uses `sieve positive` on $[65285684,10^{10}]$ | `dense A B threads positive`, starting at $10^{10}+1$, then split at multiples of $10^{13}$ |
| Zero allowed | `range01.csv` uses `sieve range` on $[10^8+1,10^{12}]$ | `range02.csv` uses the same verifier through $10^{13}$. Files 03 and 04 use `dense A B threads` through $3\cdot10^{13}$ |

## Check selected segments by a second method

```sh
c++ -O3 -std=c++20 verification/sweep.cpp -o sweep
python -B verification/edges.py ./sweep
```

The optional [sweep](sweep.cpp) uses unsigned 128-bit integers. It generates the sequence by first differences. For each last term $z$ it scans the middle term $y$ in ascending order. The admissible first terms have values between $L-y$ and $H-y$, also bounded above by $y$. Both insertion points for the first two bounds move only to the left. This reconstructs the triple bits without storing pair sums. To shift a word, concatenate its two source words, shift right and take the low 64 bits.

[edges.py](edges.py) compares every field of the first, middle and last records in each transcript. It also checks failure at $65285683$ for both index conventions. This compares 45 segments containing 33,050,595,533 positions counted with multiplicity. These samples supplement the full runs above.

## What a row certifies

Each file starts with a header, contains inclusive segments split at multiples of $2^{30}$ and ends in `PASS`. Within a segment, bit $j$ of word $i$ refers to $64i+j$ before any change of origin.

1. In a tile $[l,r)$, choose a single term $c\ge\lceil l/2\rceil$. Use sorted pair sums $P$ with $\max(0,l-c)\le P\lt\min(c+1,r-c)$. Mark the position $P+c-l$. Thus every marked triple has $P\le c$. The dense program needs only pairs up to half the run endpoint and stores them by a bucket number and a 27-bit offset.
2. Combine shifts of that triple array by one more term. Positive shifts use indices 1 through 369. The control also uses 0. Since $O_{369}\le 2^{25}\lt O_{370}$, retaining $2^{25}$ preceding positions is sufficient. Tiles contain at most $2^{24}$ positions. Shifting by a multiple of 64 requires only one source word. For the other shifts, two adjacent words suffice.
3. Mask the first and last words. Stop early only when every requested bit is present. `word_hits` counts covered positions, `probes` counts word shifts, and `point_hits` counts the extra individual checks. The dense code uses an initial group of 26 shifts and fails on any uncovered position. The smaller code can fall back to an exact pair search.
4. In each complete series precisely one position requires that last search. It is $172398398=O_{14}+O_{379}+O_{428}+O_{501}$. [audit.py](audit.py) both checks this equality and verifies that the restricted triple test misses this integer even when zeros are allowed. Thus a single reported residual in its segment determines the position uniquely.
5. The 64-bit fingerprint mixes the underlying **triple** words in order, starting at 14695981039346656037, applying XOR with each word and multiplying by 1099511628211 modulo $2^{64}$. It is for comparison. The coverage test is the bit inclusion in step 3 together with the separate equality in step 4.

For the negative controls, the general search must reject $65285683$ and the restricted word-only verifier must reject $172398398$. The distinction is intentional. The first integer is missing from the full four-sum table. The second has the displayed four-term representation.

[Words.lean](../lean/Pollock/Words.lean) and [Tiles.lean](../lean/Pollock/Tiles.lean) prove the mathematical sufficiency of these tests. The C++ execution remains external. [Range.lean](../lean/Pollock/Range.lean) applies three positive extensions, raising the lower endpoint by one each time. Small tables cover the initial portion.

## Independent constant checks

```sh
python -B verification/constants.py
python -B verification/poisson.py
python -B verification/even.py
python -B verification/moments.py
```

These scripts check the finite sums and numerical inequalities for the main analytic threshold, the joint explicit formula, the even residuals and the weighted moments. They use integers and rational enclosures. They do not assert GRH or verify the underlying automorphic theorems. See the [hypothesis list](../paper/audit.tex).

## Two checks of the period normalization

Run `python -B verification/normalization.py`. This [diagnostic](normalization.py) compares two low levels. Neither the coefficient samples nor the floating-point calculations enter the theorems. The proof of the constant is in the [period calculation](../paper/periods.tex).

| Local type at 2 | Level | $A$ | Seed norm $w$ | Discriminant $-\Delta$ | Mass $\mu$ | Period square |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Tame supercuspidal | 20 | 5 | 10 | $-40$ | $1/3$ | $2$ |
| Steinberg | 26 | 13 | 13 | $-52$ | $3/7$ | $4/3$ |

For the first row, take the three parity lines and six isotropic lines modulo 5. Under signed permutations the zero coordinates either agree or differ. The first case has probability $1/3$. For the second row, omit the parity marking. Of the 14 isotropic lines modulo 13, six have a zero coordinate. The other eight form the orbit of $(1,3,4)$. In each row these are two classes even after forgetting the orientation of the odd edge. Pure quaternions representing the lines, with norms 5 in the first case and 13 or 26 in the second, reverse the edge. In the first case representatives of norm 5 have integer coordinates and preserve the parity marking.

In both rows all three-square vectors of norm $w$ give the first class. Its normalized, centered indicator therefore has period square $(1-\mu)/\mu$. The check also rotates one such vector by the integral quaternions of 17 odd norms $k$ prime to the level, including prime powers and mixed products. After division by the norm is cleared, the indicator tests for a coordinate divisible by 10 or by 13, respectively. The relative change of the centered indicator matches $a_k/\sigma_1(k)$ by exact rational arithmetic.

The level 20 coefficients use [the eta product](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/20/2/a/a/). For [level 26](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/26/2/a/b/) use point counts on [the curve 26b1](https://www.lmfdb.org/EllipticCurve/Q/26b/) and the Hecke recurrence. With sign $+1$, splitting the Mellin integral at $y$ gives the central value as

$$
\sum_{n\ge1}\frac{a_n}{n}\left(e^{-2\pi ny/\sqrt{N}}+e^{-2\pi n/(y\sqrt{N})}\right).
$$

For the twist multiply $a_n$ by the quadratic character and take $N=\Delta^2$. For the adjoint let $b_n$ denote the unitary coefficients and $c=2\pi^{3/2}/\operatorname{rad}(N_f)$. The gamma product, up to a constant, gives $c^{-s}\Gamma((s+1)/2)\Gamma(s+1)$. Its inverse Mellin kernel at $x=cnt$ is $x\int_0^\infty e^{-u-x/\sqrt{u}}\thinspace du/u$. Splitting at $t=1$, using the functional equation, integrating in $t$ and setting $u=z^2$ gives

$$
L(1,\operatorname{Ad} f)=c\sum_{n\ge1}b_n\int_0^\infty e^{-z^2-cn/z}\left(4+\frac{2z}{cn}\right)\thinspace dz.
$$

The script tries two truncations, two quadrature meshes and two splits for the central values. It checks agreement of the resulting period squares with the geometric values to $10^{-11}$. This tolerance is a regression test, with no certified bound on the numerical integration error.

## Obtain explicit examples

```sh
python -B verification/witness.py 17 251 172398398
python -B verification/witness.py --eight 1000000000000000000000000000000
python -B verification/witness.py --try-seven 1000000000000000000000000000000000000000000000
python -B verification/witness_tests.py
```

Each JSON line gives the input, slot count, indices and terms. [witness.py](witness.py) recovers seven slots up to $B_7$ and uses the unconditional eight-slot construction above it. `--eight` applies the latter directly. `--try-seven` first tries a bounded additional search above $B_7$. A fallback to eight conveys no obstruction to seven. The program checks each decomposition independently using the square-pyramid identity. Its exhaustive fallback searches need not be fast on very large inputs.

## A certificate from the single quadratic form

Run [form.py](form.py) without an argument for the first integer in Theorem 2. It also takes any list of integers in that theorem's range. No third-party library is needed.

```sh
python -B verification/form.py
python -B verification/form_tests.py --lean Forms.lean
python -B verification/form.py --lean > FormExample.lean
cd lean
lake build Pollock.Certificates
lake env lean ../FormExample.lean
lake env lean ../Forms.lean
```

The program finds a smooth scale, lifts all three possible initial residues at three and tests the odd residual for $15x^2+19y^2+26z^2$. It checks all three coordinate axes first. For a fixed even $x$ it then tries a short Euclidean descent for $19y^2+26z^2=m-15x^2$. The search filters are heuristics. Every emitted solution is checked by the form equation and by adding the seven numbers. The result `inconclusive` only means the search bound was exhausted. Increase `--limit` to try more values of $x$. With `--lean` an inconclusive search exits with a nonzero status and writes no source.

The [test suite](form_tests.py) includes 64 distinct targets with odd residuals $m=gts^2$ and $s\gt10^{15}$. It covers every divisor $g$ of $3705$ as $\gcd(m,3705)$ and both ends of the shift range, $u=1$ and $u=24T$. It includes examples in which $g$, $t$ and $s$ share prime factors. The file `Forms.lean` checks the resulting representations directly. Omit `--lean Forms.lean` for the Python tests alone.

The four [fixed examples](../lean/Pollock/Certificates.lean) and any successful generated example are unconditional checks on individual integers. They do not imply the full analytic theorem.
