# Tight deterministic query bounds for packing and covering linear programs

Shuming Chang · changsm@buaa.edu.cn

[Paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Main Lean theorem](lean/src/QueryEnvelope.lean) · [Proof guide](lean/README.md)

The algorithm accesses a nonnegative matrix with no zero row or column through products with the matrix and its transpose. Its output consists of probability vectors $u,v$ with $\max_j(A^\top u)_j\le(1+\epsilon)\min_i(Av)_i$.

For every fixed $c>2$, the worst-case deterministic query complexity over $m,n\le(2/\epsilon)^c$ is

$$
\Theta_c\left(\frac{\log^2(1/\epsilon)}{\epsilon(\log\log(1/\epsilon))^2}\right).
$$

The upper bound extends to every fixed $c>0$. The lower bound permits both products in a single adaptive round and holds on strictly positive square matrices. The problem and the preceding bounds appear in [Diakonikolas and Kornowski, 2026](https://arxiv.org/abs/2611.30805v1).

## Proof and reproducibility

The [formal development](lean/README.md) contains the full local import closure for the polynomial-dimension theorem. It uses Lean 4.19.0 and Mathlib v4.19.0. The two audited entry declarations are listed in [the axiom report](lean/audit.txt).

The paper can be compiled in the paper directory with Tectonic. The vector figure is included. Regenerating it with profiles.py requires NumPy and Matplotlib.

The example scripts use only the Python standard library. From the repository root run

~~~sh
python examples/demo.py
python examples/check_repair.py
python examples/check_matching.py
python examples/check_pulse_chain.py
~~~

The demo drives the floating-point solver with explicit matrices, then independently recomputes both payoffs and the product count. The solver can stop early when it has a certificate. The proof uses exact real arithmetic. The other three scripts perform finite rational checks of the repair step, clipping thresholds, parameter budgets, column profiles, adaptive transcripts and payoffs. The lower-bound example stores equal coordinates together.

## Files

| Path | Contents |
|---|---|
| [paper/main.pdf](paper/main.pdf) | Manuscript with the finite construction, algorithm and dimension bounds |
| [paper/profiles.py](paper/profiles.py) | Source of Figure 1 |
| [lean/src/PolynomialRegime.lean](lean/src/PolynomialRegime.lean) | Common accuracy threshold and matching asymptotic bounds |
| [lean/src/QueryFrontier.lean](lean/src/QueryFrontier.lean) | Lower bounds for shorter protocols and the upper decision tree |
| [examples/power_repair.py](examples/power_repair.py) | Matrix-free generator with an explicit product interface |
