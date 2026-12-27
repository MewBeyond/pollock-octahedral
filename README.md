# 八个八面体数足够 | Eight octahedral numbers suffice

[论文 PDF](paper/octahedral.pdf) · [论文导读与编译](paper/README.md) · [Lean 证明索引](lean/README.md) · [复算说明](verification/README.md) · [独立复核](companion/README.md)

**每个正整数都能写成至多八个八面体数之和。** 这是无条件结论。最短的 Lean 证明没有 GRH、点数估计或外部数表前提。七项问题的有限验证、条件解析证明与另一条正则三元型路线分别列出。

对非负整数 $j$ 定义 $O_j=(2j^3+j)/3$。允许重复。用 $O_0=0$ 补位时，“至多七项”与“恰好七个正项”含义不同。例如 $17=6+6+1+1+1+1+1$ 需要七项，而 $250$ 不能写成恰好七个正项。

## 三个主定理

| 定理 | 范围与结论 | 证明边界 |
| --- | --- | --- |
| [1 · 八项](lean/Pollock/Eight.lean) | 每个 $n\ge 1$ 至多八项。从 $221$ 起恰好八个正项，正项版共有 68 个例外，最大是 $220$。 | 无条件，Lean 内核闭合 |
| [2 · 七项大数端](lean/Pollock/Periods.lean) | 若 $n\gt N_0^{(7)}$，则恰好七个正项。只用一个三元型 $15x^2+19y^2+26z^2$。 | 条件为 G。Lean 还显式列出经典与解析输入 |
| [3 · 七项有限端](lean/Pollock/Range.lean) | 当 $1\le n\le B_7$ 时至多七项，当 $251\le n\le B_7$ 时可取恰好七个正项。该范围内正项版有 85 个例外，最大是 $250$。 | 无条件计算证明。大区间位检验在 C++ 中执行，Lean 证明其蕴含的结论 |

$$
N_0^{(7)}=46900\cdot 2^{189}-1<3.68\cdot10^{61}.
$$

$$
B_4=10^{14},\qquad B_7=185663897915887419770187330982843479761424498.
$$

四项端点满足 $B_4=O_{302}+O_{981}+O_{7184}+O_{53089}$，再加 $O_{7071066}+O_{10855924171}+O_{653039685519817}$ 即得 $B_7$。两条等式均在 [Lean](lean/AuditStatements.lean) 中单独验算。

**只用这三个主定理，七项问题仍有有限缺口 $(B_7,N_0^{(7)}]$。** 其中大数端需要 GRH。这一范围说明仅限上述三个定理。下面的加强结果和文献复核各有自己的证明和输入。

**假设 G** 包括狄利克雷 $L$ 函数的 GRH，以及权 2、平凡特征、层数整除 $14820$ 的所有归一化全纯新形式的标准 $L$ 函数、所有二次扭曲和对称平方的 GRH。采用酉归一化，保留坏素数处的本原因子。较弱的假设 $G_{\mathrm{sf}}$ 保留相同的狄利克雷假设，把新形式限制在整除 $7410$ 的偶数层。G 蕴含 $G_{\mathrm{sf}}$。

[Brady 的定理 3](https://doi.org/10.1112/jlms/jdv061) 无条件给出 $n\gt\exp(10^7)$ 时的七个正项。两个阈值的自然对数之比满足 $10^7/\log(46900\cdot2^{189})\gt70500$。这里较小的阈值依赖 G。

## 证明方法

- **八项的初等证明**。三对不对称下标把问题转成高斯三三角数定理。我们从行列式 1 的格构造推出[完整三平方判据](lean/Pollock/Gram/Squares.lean)，再取三个奇数的平方。Lean 项目只直接依赖 mathlib。取奇合数模数 $p=27D$，一起提升两个自由下标。末端的模 $324$ 问题归结到 $i+205j$ 的短区间覆盖。[提升](lean/Pollock/Lift.lean)、[尺寸估计](lean/Pollock/Box.lean)和小表都由内核检查。
- **八项的曲线证明**。沿用 [Basak 等人第 9 节](https://arxiv.org/abs/2608.08019) 的思路。对 $p\ge 5$，非零纤维绝对不可约，有节点和光滑两种情形。零纤维只取不可约圆锥曲线。明确引用 Hasse–Weil、Bombieri 和 Dusart。原区间计数处理 $n\ge10^{31}$。[从一亿开始的四步延拓](paper/finite.tex)到达 $1188910550135063535623538391963875$，足以衔接。
- **八项的加权证明**。把模 $4$ 的限制施加在两下标之和上。[二维卷积与 Parseval 等式](lean/Pollock/Projective/Weight.lean) 去掉两次对数，由 [20 列的支持集](lean/Pollock/Projective/Stairs.lean) 和 [297 个素数](lean/Pollock/Projective/Bridge.lean) 把同一条曲线路线降至 $n\ge10^{13}$，且八个下标均为正。
- **七项的解析证明**。用 [Cai–Shu–Tian 的周期公式](https://arxiv.org/abs/1408.1733v2) 与 Hamilton 四元数格。Lean 从反射分解证明该格[只有一个自旋亏格](lean/Pollock/Spin/Genus.lean)。再用[欧几里得除法](lean/Pollock/Hurwitz/Division.lean)证明右理想主化，从[各奇素数处的格](lean/Pollock/Hurwitz/Motion.lean)和[基点的 24 个旋转](lean/Pollock/Hurwitz/Action.lean)出发，构造[有限类代表表](lean/Pollock/Canonical/Classes.lean)，推出[质量公式](lean/Pollock/Canonical/Measures.lean)，并用[同一群作用](lean/Pollock/Weights/Bound.lean)控制稳定子的阶。从[商测度](lean/Pollock/Torus/Measure.lean)和[局部积分](lean/Pollock/Torus/IntegralFormula.lean)算出 Steinberg 和温和分歧超尖点两种情形的 $b_2=1$，另计判别式在 $2$ 处的因子。把奇数余项写成 $m=gts^2$，其中 $g=\gcd(m,3705)$ 且 $t$ 无平方因子。Lean 从[标准欧拉因子](lean/Pollock/Orbit/Coefficients.lean)读出特征值，在有限个类代表上使用一次特征值等式。它验证[更换代表引起的置换](lean/Pollock/Orbit/Reindex.lean)、[素数幂递推](lean/Pollock/Orbit/Powers.lean)、[乘子积](lean/Pollock/Orbit/Tensor.lean)和[局部分母](lean/Pollock/Orbit/Transport.lean)。[环面类的有限性](lean/Pollock/Canonical/Finite.lean)与[各类等权](lean/Pollock/Canonical/Mean.lean)也已证明。解析阈值直接由周期公式推出。
- **独立的范数估计**。Lean 从一维高斯公式推出[三维 Poisson 变换](lean/Pollock/Cusp/Three.lean)，证明实际[陪集数](lean/Pollock/Cusp/Cosets.lean)是 $80640$，并给出[未归一化 Petersson 平方范数](lean/Pollock/Cusp/Petersson.lean)小于 $1890000000$ 的无条件证明。
- **七项的显式公式**。Lean 从 [Poisson–Jensen 公式](lean/Pollock/Jensen/Poisson.lean)对称取平均，证明[极限交换](lean/Pollock/Jensen/Limit.lean)和[按重数列出零点](lean/Pollock/Jensen/List.lean)，结合相应 GRH 和[自守函数的解析性质](lean/Pollock/Jensen/Automorphic.lean)推出实部部分分式。再用实轴上绝对收敛的欧拉展开，通过[宽度变量上的拉普拉斯变换](lean/Pollock/Explicit/Identity.lean)统一推出 [Chandee 平滑恒等式](lean/Pollock/Explicit/Contour.lean)、[泊松核的两个比较公式](lean/Pollock/Explicit/Poisson.lean)和[三角形检验公式](lean/Pollock/Explicit/PrimeTest.lean)。核验包括零频率、ζ 的两个极点、伽马项和无穷级数逐项求导。
- **七项加强版的素数估计**。用[雅可比符号](lean/Pollock/Quadratic/Symbol.lean)构造本原奇二次特征，从 mathlib 推出[狄利克雷欧拉展开](lean/Pollock/Explicit/Dirichlet.lean)。Lean 从 Mellin 积分与伽马积分推出[整函数的增长界](lean/Pollock/Jensen/Order.lean)，在狄利克雷 GRH 下同时处理本原实特征与 ζ 函数，证明所需的零点和非负，再与伽马项和素数幂求和结合。
- **七项的有限证明**。正下标四项筛覆盖 $[65285684,B_4]$。三步正项延拓的下标依次为 $7071066$、 $10855924171$ 和 $653039685519817$。小整数逐一衔接。另有两段完全由 Lean 内核验证的七项区间，端点为 $5743135375240498142992904298156$ 和 $13892691895960432335033106033033339$。

## 七项的补充结果

同一个三元型给出三个更小的条件阈值。表内下界都取等号。

| 依据 | 首个保证可写成七个正项的整数 | Lean 入口 |
| --- | ---: | --- |
| 联合显式公式，G | $10^{44}$ | [`Sharp.positive`](lean/Pollock/Sharp/Result.lean) |
| 偶数余项，假设 $G_{\mathrm{sf}}$ | $135\cdot10^{32}$ | [`Even.positive`](lean/Pollock/Even/Result.lean) |
| 素数短区间与二阶矩，假设 $G_{\mathrm{sf}}$ | $56\cdot10^{29}$ | [`Moment.large`](lean/Pollock/Moment/Result.lean) |

第一条从 $10^{44}$ 起，已与定理 3 [重叠](lean/Pollock/Sharp/Overlap.lean)，衔接时仍需 G 和 C++ 检验。后两条分别与相应的内核有限区间重叠。因此在 $G_{\mathrm{sf}}$ 下，**所有正整数至多七项，所有 $n\ge251$ 恰好七个正项**。这两个推论都不依赖大型 C++ 筛。Lean 中 [`Moment.Input`](lean/Pollock/Moment/Analytic.lean) 与 [`Even.Input`](lean/Pollock/Even/Packet.lean) 是同一组解析输入。二阶矩所用的[局部位置及返回判据](lean/Pollock/Canonical/Visits.lean)已从相同的类代表推出，详见[审计索引](lean/README.md)。最后一条的对数阈值比值超过 $141000$。

**文献复核单列。** [Chen Yanxi 的预印本 v1.1.0](https://github.com/yxchen-leo/pollock-octahedral-conjecture/releases/tag/v1.1.0) 给出了另一条不使用 GRH 的七项构造。我们已在 Lean 中为这条路线[证明全部 95 个 Jones–Pall 型的正则性](lean/Pollock/Switch/Verified.lean)，其中 [81 个型](lean/Pollock/Gram/Verified.lean)的证明不需要余数类四元数旋转。对[这 95 个型](lean/Pollock/Switch/Criterion.lean)，能否表示正整数 $n$ 只需检验模 $120n$ 的可解性。形如 $Cn$ 的[统一判据](lean/Pollock/Switch/Optimal.lean)中，最小正乘数恰为 $120$。[95 型](lean/Pollock/Switch/Result.lean)和 [81 型](lean/Pollock/Gram/Result.lean)的七项结论分别仅保留相应的有限覆盖前提。两个独立 C++ 程序都完成了 95 型和 81 型各 128 个分区，给出了不依赖 GRH 的计算复核。有限覆盖的执行仍在 Lean 内核之外。详见[复核短文](companion/checking.pdf)和[复算记录](companion/README.md)。主文三个定理均不使用该构造。

**原表的其余七型。** 我们另行[证明 Jones–Pall 表 I 全部 102 型的正则性](lean/Pollock/Table/Entries.lean)。其中六型可从行列式 21 的格构造得到。对整张表，[统一的单模判据](lean/Pollock/Table/Criterion.lean)改为模 $840n$，最小正乘数是 $840$。另一个[等价判据](lean/Pollock/Table/Digits.lean)对任意输入只需检查至多 432 组三元余数。[独立复算](companion/digits.py)覆盖 15,390 份局部表。新增七型没有用于七项覆盖。这里不对表外的型作分类断言。

## 试算与复核

在仓库根目录运行。第一条命令返回每个输入的下标和各项数值。程序用相邻两座正方锥的点数之和逐项复核输出。

```sh
python -B verification/witness.py 17 251 1000000000000000000000000000000
python -B companion/digits.py 1 21 21 0 1 241
python -B companion/certificate.py 17 251 185663897915887419770187330982843479761424499
python -B verification/form.py
python -B verification/audit.py
python -B verification/claims.py
python -B verification/kernel.py --eight --cache --jobs 2
```

- [`certificate.py`](companion/certificate.py) 生成指定整数的七项存在性证书。加 `--lean Seven.lean` 写出可由 Lean 内核单独核验的证明，无需 GRH 或外部覆盖前提。区别于输出具体下标的 `witness.py`，证书只验证所需的三元型确实有解。[三个内置实例](lean/Pollock/Table/Individual.lean)分别验证 $B_7+1$、 $N_0^{(7)}$ 和 $N_0^{(7)}+1$。这些实例不覆盖整个区间。
- [`form.py`](verification/form.py) 默认输出定理 2 首个整数的单二次型证书。加 `--lean` 可为命中的输入生成可独立核验的 Lean 证明。仓库内的[四个实例](lean/Pollock/Certificates.lean)不含 GRH 前提。
- `audit.py` 检查区段连续性、计数和端点。要重新执行位检验，请按[数值复算说明](verification/README.md)运行 `replay.py`。
- `kernel.py --eight` 只构建八项短证明。完整检查去掉 `--eight`。[定理类型检查](lean/AuditStatements.lean)重新写出求和定义，分别核对允许零下标和只用正下标的陈述。
- 大于 $B_7$ 的输入默认走无条件八项构造。`--try-seven` 先尝试有限搜索，未找到时回退到八项。回退不构成七项的反例。

## English overview

Every positive integer is a sum of at most eight octahedral numbers, unconditionally. The Lean kernel also verifies the sharp cutoff $221$ for exactly eight positive summands. For seven terms, Theorem 2 uses the explicit GRH family G above $N_0^{(7)}$, and Theorem 3 uses the external positive four-sum checks through $B_4$ and three interval extensions through $B_7$. The three main theorems leave the finite interval $(B_7,N_0^{(7)}]$ open.

A refinement under $G_{\mathrm{sf}}$ reaches $56\cdot10^{29}$, below the first kernel-only positive seven-term endpoint. It gives all positive integers under that hypothesis, with seven positive indices from $251$. The paper spells out the analytic and geometric inputs to the formal proofs. A [separate note](companion/checking.pdf) checks Chen's regular-form construction. All 95 regularity statements are proved in Lean. Two C++ traversals each verify the external finite cover with 95 forms and again with just 81. For all [102 entries of Table I](lean/Pollock/Table/Entries.lean) the corresponding optimal multiplier is $840$. [A bounded test](lean/Pollock/Table/Digits.lean) uses at most 432 residue triples per input. The seven extra entries do not enter either cover. No claim of priority is made.

由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成
