# Research supplements

17 December 2026 · Mack Grenfell, contributor

These notes develop the [joint-growth paper](https://hexagonmath.org/2612.03154v1) and build on [Jandhyala’s fixed-polygon results](https://hexagonmath.org/2612.02586v1). The original paper and its figures are unchanged.

* [A uniform bound for the polygon transition](uniform.pdf) · [TeX](uniform.tex). The error in replacing the finite probability by $P(2\pi^2n/q^2)$ is $O(1/n+1/q)$, including samples with multiple optima. The proof gives no numerical value for the absolute constant.
* [The shape of the polygon transition](curve.pdf) · [TeX](curve.tex). Theorem 1 obtains the second correction at infinity, including derivative estimates. Theorem 2 proves strict decrease through $a=5.7$, two global bounds and an explicit quadratic error at zero. The curve is eventually strictly decreasing and convex. Global monotonicity remains open.
* [One chord and the polygon limit](chord.pdf) · [TeX](chord.tex). Replacing a block of edges by one chord gives an explicit correction with additive error $O(\gamma^2/q+1/n)$, where the chord spans $\gamma$ of the original angular steps. For fine inscribed polygons with $N$ sides the smallest possible fixed-polygon limit has order $N^{-1/2}$. The leading constant at the end of the note is specific to the family obtained by a single deletion of consecutive vertices.

These are AI-generated research notes with independent AI checks. They have no external peer review. The [Lean supplement](../lean/README.md) checks the perturbation estimates for the uniform bound, the minimisation over rotational branches and the exponential margin in the tail argument. The probabilistic results remain written proofs.

## Reproduce

From the repository root use Python 3 with NumPy, SciPy and mpmath, and pdfLaTeX with the packages listed in the sources. The builds here used TeX Live 2026. Different tool versions can change the PDF bytes. These commands leave the archived PDFs untouched.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B checks/verify_small.py
python3 -B checks/variation.py
python3 -B checks/coefficient.py
python3 -B checks/check_cut.py
sh notes/build.sh
~~~

The first check verifies the rational bounds for the derivative test. The second exhausts the 1,088 possible strict rankings of four alternating peaks and minima. The third compares two quadratures for the second correction. The fourth compares chord supports with direct vertex maximisation and checks the gamma transform and volume ratio. The last two use numerical integration.
