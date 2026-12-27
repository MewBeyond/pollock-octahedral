# Eight octahedral numbers suffice

[Read the paper](octahedral.pdf) · [LaTeX source](octahedral.tex) · [Main statements](introduction.tex) · [Verification boundaries](audit.tex)

The paper uses TeX Gyre Pagella, its math font, and Fandol Song for the acknowledgement. With Python 3.10 or later and Tectonic 0.17, run the following from the repository root. Only the PDF build needs pypdf.

```sh
python -m pip install pypdf==6.21.4
python -B verification/typeset.py
```

The script builds both papers in empty directories and checks the final logs and console output. It supplies the six Unicode mappings for the Chinese credit if the PDF uses Adobe GB1 without an explicit map. It then verifies the extracted credit and equality of all page content streams. To keep both PDFs, append `--output rebuilt` with a new destination directory. The first run may need network access to Tectonic's TeX bundle.

## Guide to the argument

| Question | Sections |
| --- | --- |
| Why are eight terms enough? | [Elementary proof](elementary.tex), [alternative via curves](curves.tex), [finite table](finite.tex) |
| Which hypotheses enter the seven-term analytic threshold? | [Reduction](reduction.tex), [lattices](lattice.tex), [periods](periods.tex), [Poisson–Jensen](jensen.tex), [the three compact tests](laplace.tex), [explicit estimates](boundsL.tex) |
| Where does the norm estimate enter? | [Independent Petersson calculation](waibel.tex), separate from the threshold |
| How do the conditional refinements work? | [Poisson comparison](poisson.tex), [joint estimates](joint.tex), [prime scale](inert.tex), [even residuals](even.tex), [class counts](classes.tex), [coupled estimates](coupling.tex) |
| How does the shortest finite proof overlap the analytic range? | [Prime interval](tent.tex), [closed walks](walks.tex), [second moments](moments.tex) |
| Which statements are checked in Lean? | [Audit](audit.tex), [Lean index](../lean/README.md), [literal type tests](../lean/AuditStatements.lean) |

The [companion note](../companion/checking.pdf) treats an independent approach from Chen's preprint.

## Source checks

- The comparison in Section 1 uses [Brady, Theorem 3](https://arxiv.org/abs/1509.04316). It concerns seven **positive** terms. Our comparison uses the ratio of the natural logarithms of the thresholds.
- For the prime-modulus proof, see [Basak, Dong, Saettone and Zaharescu, Section 9](https://arxiv.org/abs/2608.08019). The [zero fibre](curves.tex) here uses just the conic.
- [Voight's book and errata](https://jvoight.github.io/quat.html) give background for the quaternionic lattices. The global period identity and measure conventions come from [Cai, Shu and Tian, equation (2.1) and pages 13–14](https://arxiv.org/pdf/1408.1733v2#page=13). The [local factors](periods.tex) are evaluated separately.
- The auxiliary [norm estimate](waibel.tex) follows the method of [Waibel, Lemma 12 and equation (22)](https://arxiv.org/abs/2012.04311v2). The bound on the seven-term threshold uses the period identity above.
