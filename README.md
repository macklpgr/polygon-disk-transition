# When does a regular polygon behave like a disk?

Mack Grenfell · 16 December 2026

[Preprint](paper/main.pdf) · [LaTeX](paper/main.tex) · [Simulation](checks/crossover.cpp) · [Numerical results](checks/estimates.txt) · [Citation](#citation)

Choose points uniformly in a regular polygon. Translate, rotate and scale another copy of that polygon until it just encloses the points. What is the chance that a smallest copy fits inside the original polygon?

For a disk, the answer approaches one half. For a polygon with many sides and a much larger sample, it approaches about 0.1463. The difference persists because a small rotation can change which face touches a point. The scale of that change is the square of the angle between consecutive faces.

## New notes · 17 December 2026

* [Uniform error bound](notes/uniform.pdf). For $a=2\pi^2n/q^2$ the difference between the finite probability and $P(a)$ is $O(1/n+1/q)$.
* [Shape of the curve](notes/curve.pdf). The curve decreases strictly for $0<a\le5.7$ and for all sufficiently large $a$. It stays below $1/2$ for every positive $a$. The coefficient of $a^{-2}$ at infinity is approximately $-2.041054$. Whether it decreases throughout is open.
* [One chord](notes/chord.pdf). Delete just one vertex of each regular polygon. Taking the sample limit first and then increasing the number of sides gives $L(1-3^{-3/2})$ instead of $L$. By deleting a growing block one can drive the limit to zero.

These are separate AI-generated supplements. [Proofs, checks and scope](notes/README.md) · [Ellipses and other convex bodies](https://github.com/macklpgr/enclosing-polygons/tree/main/notes)

## Result in the original paper

Suppose both the sample size $n$ and the number of sides $q$ tend to infinity. With $a=2\pi^2n/q^2$, the probability equals $P(a)+o(1)$. One marked Poisson process describes the whole function. It is real analytic at every positive finite argument. Its endpoint expansions are

$$
P(a)=\frac12-\frac{45\log 2-28}{36}a+o(a)\quad(a\downarrow0),
$$

$$
P(a)=L+\frac{L}{a}+o(a^{-1})\quad(a\to\infty),
\qquad L=\frac{17}{192}+\frac{\log2}{12}.
$$

The expansions describe the limiting curve. The paper does not give a uniform rate for finite polygons or prove monotonicity of the whole curve. On a successful fit, the limiting translation, rotation and spare space are independent. The mean distance translated, in units of the inradius divided by $n$, is one.

[Vamshi Jandhyala](https://hexagonmath.org/2612.02586v1) studied fixed polygons. The [earlier paper](https://github.com/macklpgr/enclosing-polygons/releases/tag/v1) calculated the two iterated limits and the regime $n=o(q^2)$. This paper treats simultaneous growth, including the intermediate and large sample regimes. Section 10 recovers the endpoint constants directly from the new limit model.

## Reproduce the calculations

From the repository root, run the following with a C++17 compiler and Python with NumPy and SciPy. The recorded run used Apple Clang 17, Python 3.10.9, NumPy 1.26.4 and SciPy 1.10.0.

```sh
cd checks
c++ -std=c++17 -O3 -ffp-contract=off crossover.cpp -o crossover
python3 -B verify.py ./crossover
python3 -B slope.py
./crossover 2000000 20261216 > reproduced.txt
diff -u estimates.txt reproduced.txt
```

The simulation solves a piecewise linear optimisation after subtracting a common quadratic. It stops adding points once later arrivals cannot change the answer. It averages the conditional probability from integrating out the first arrival time.

* [verify.py](checks/verify.py) compares the solver with exhaustive vertex enumeration at finite positive parameters and SciPy's linear programming solver at the endpoints. Of 360 small problems, 344 were bounded. All 273 finite positive vertex comparisons passed. Adding 48 arrivals left all 1,740 tested stopping decisions unchanged.
* [slope.py](checks/slope.py) independently evaluates the angular integral and samples five million contact triples. The quadrature and the formula agreed to 13 decimal places.
* [estimates.txt](checks/estimates.txt) records two million clouds shared by nine parameter choices. The columns give the parameter, estimated mean, standard error, simultaneous interval, direct fit rate, difference from the preceding mean and its paired standard error, uncertain count, mean and maximum numbers of points used, largest residual, failure count, mean fitted radius of translation and mean fitted slack. The first difference column starts at zero. The intervals allow for flagged cases. There were 13 near ties in 18 million evaluations and no solver failures. Small floating-point differences across machines are possible.

For the manuscript run pdfLaTeX three times on `paper/main.tex` from inside `paper`, with shell escape disabled. All manuscript inputs are in that file. Check the original downloads from the repository root with `shasum -a 256 -c SHA256SUMS`.

## Provenance

This preprint is primarily AI-generated. OpenAI Codex developed the arguments, manuscript and software. Separate Codex sessions reviewed the proofs and checked the calculations. These are written proofs supported by numerical tests. The paper has no formal proof certificate and has not undergone external peer review.

## Citation

[Mack Grenfell](https://orcid.org/0009-0009-6690-5121) (contributor). *When does a regular polygon behave like a disk?* Preprint, 2026. [hexagon:2612.03154v1](https://hexagonmath.org/2612.03154v1).

The text is primarily AI-generated. The [citation file](CITATION.cff) lists names for contributor credit only.

[GitHub v1](https://github.com/macklpgr/polygon-disk-transition/releases/tag/v1) · [Source and checks at `16398899880e`](https://github.com/macklpgr/polygon-disk-transition/tree/16398899880e17709140b532d7a563b114a791cf) · [Original release PDF](https://github.com/macklpgr/polygon-disk-transition/releases/download/v1/polygon-disk-transition.pdf)

SHA-256 of the release PDF

`3dd2e63c2105a8c17c9d314a48c33a6353caeb94fbcd0bfe15d0eb9ea75a76da`
