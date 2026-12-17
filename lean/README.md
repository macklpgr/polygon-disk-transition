# Stability of the redistributed mass in Lean

[Uniform.lean](Uniform.lean) checks the perturbation estimate used in the uniform polygon bound. Its domain can be any set of poses. No uniqueness or separation of maximisers is assumed.

Write $\psi(x)=\min(1,\max(0,x))$. For a score $f$ put

$$
\phi_f(p)=\psi(1+f(p)),\qquad
D_f=\int\phi_f,\qquad
W_f(p)=\frac{\sup_x\psi(f(x))\,\phi_f(p)}{D_f}.
$$

Use zero when $D_f=0$. The lemma `peak_eq_at_max` identifies the numerator's first factor with $\psi(\max f)$ when a maximum exists. The theorem `conservation` proves $\int W_f=\sup_x\psi(f(x))$ if a positive score anywhere implies $D_f>0$. The lemma `mass_lower` bounds $D_f$ below by half the volume of any region where $f\ge-1/2$.

Suppose $|f-g|\le\delta$ on $S$ and both scores are at most $-1$ off $S$. Fix $d>0$. Each score that is positive somewhere must have window integral at least $d$. Then `perturbation` proves, at every pose $p$,

$$
d\,|W_f(p)-W_g(p)|\le 2\delta+\delta\,|S|/d.
$$

The theorem `averaged_perturbation` also handles random scores and regions. Keep the lower bounds on the integrals. Outside an exceptional event $B$, take $\delta=\varepsilon a$ and $|S|\le dm$, with $a,m$ nonnegative random factors. Then

$$
d\,|\mathbb E W_f(p)-\mathbb E W_g(p)|
\le \varepsilon\,\mathbb E[a(2+m)]+\Pr(B).
$$

In the polygon proof one takes $d=c_0\min(1,A)$, $\varepsilon=h+1/n$, and $a,m$ bounded by constant multiples of $R^2,R^3$ respectively. Here $R$ is the random localisation index. Its exponential tail controls the moment and the exceptional event $R>cn$.

Both integrals in the Lean file are abstract monotone linear functionals on vector spaces of real functions. The statements assume membership of the relevant functions in those spaces. The interpretation by integration over poses and probability, the invariant-measure argument for the density of optima, the geometric and probabilistic estimates, and the treatment of exact ties remain written proofs.

## Replay

Use Lean 4.24.0 with a compiled checkout of [Mathlib v4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). From the directory containing the source, with `MATHLIB_ROOT` pointing to that checkout, run

~~~sh
source_file="$PWD/Uniform.lean"
(cd "$MATHLIB_ROOT" && lake env lean -DwarningAsError=true "$source_file")
~~~

The file prints the statements and axiom dependencies of the five results described above. Each uses only `propext`, `Classical.choice` and `Quot.sound`.

## Two further geometric and analytic checks

[Chord.lean](Chord.lean) checks the minimisation over all integer rotations of a single phase, including the two representatives of a half-turn. The theorem *Chord.aligned_min* starts from the endpoint and unchanged-support formulas in [the chord note](../notes/chord.pdf) and the comparison furnished by inclusion in the parent polygon. It proves that the aligned branch is a minimiser. Deriving those support formulas from the polygon is part of the written proof.

[Tail.lean](Tail.lean) checks the bounds used for uniform integrability in [the curve note](../notes/curve.pdf). Given the geometric bounds on the smaller peak and the two lower estimates for the Poisson void exponent, it derives the exponential margin, the extra moment with exponent $1+1/1000$ and the bound after rounding into unit boxes. Deriving the hypotheses, taking the sum over boxes and the subsequent asymptotics remain written proofs.

Run the same replay command with *Chord.lean* and *Tail.lean* in place of *Uniform.lean*. Both print statements and axiom reports. The reported dependencies are again limited to the three standard axioms above.
