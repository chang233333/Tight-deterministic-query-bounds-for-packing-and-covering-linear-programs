# Deterministic matrix–vector queries in polynomial dimensions

Shuming Chang · changsm@buaa.edu.cn

[Main theorem](src/QueryEnvelope.lean) · [Quantifiers](src/PolynomialRegime.lean) · [Upper algorithm](src/MirrorProtocol.lean) · [Lower protocol](src/PulseGame.lean)

## Statement

Access a nonnegative real matrix $A$ by products $Ay$ and $A^\top x$. Return probability vectors $u,v$ such that

$$
\max_j(A^\top u)_j \le (1+\epsilon)\min_i(Av)_i.
$$

Write $R(\epsilon)=\epsilon^{-1}(\log(1/\epsilon)/\log\log(1/\epsilon))^2$. For each fixed real $c>0$, all sufficiently small positive $\epsilon$ and all $m,n\le(2/\epsilon)^c$, a deterministic tree uses at most $U_c R(\epsilon)$ individual products. The upper bound assumes nonnegative entries and positive row sums.

For each fixed real $d>2$ and every sufficiently small positive $\epsilon$, there is a square size at most $(2/\epsilon)^d$ such that any deterministic protocol using fewer than $L_d R(\epsilon)$ rounds fails on a strictly positive matrix. The constants are positive. Each lower-bound round may ask for a pair of simultaneous products with arbitrary real vectors. The witness matrix can depend on the protocol. Taking $c=d>2$ gives the matching worst-case rate over that dimension envelope.

**H6.Bounds.polynomial_envelope** states both bounds with constants chosen before the accuracy. **H6.Bounds.polynomial_queries** uses the equivalent envelope $(1/\epsilon)^c$. The statements measure oracle access. Local arithmetic, precision and space have separate costs. There is no lower bound here for each fixed small matrix size.

## Lower bound

The proof uses a sequence of blocks. In the Lean sources $K$ is the last block index, so there are $M=K+1$ blocks. Set $d_0=2^b$, $W=d_0 b^2$ and $\ell=d_0^2 b^2$. Each block has $\ell+1$ slots. Put $p=d_0/(d_0+1)$. Column group $k$ reaches its peak $H_k$ at slot $k$ and contributes zero later. Before its peak the upper endpoint is $p^{k-t}H_k$ at slot $t$. For $k<\ell$ take $H_k=\min(p^{-k},d_0^2)$ and weight $(1-p)/H_k$. The last group has peak and weight one. At each slot the weighted sum is

$$
(1-p)\sum_{r=0}^{\ell-t-1}p^r+p^{\ell-t}=1.
$$

[PulseProfile](src/PulseProfile.lean) verifies the identity and controls the normalizing mass. [PulseVertex](src/PulseVertex.lean) and [PulsePath](src/PulsePath.lean) select directions orthogonal to the previous queries, keeping enough endpoint coordinates to realize these weights. [PulseBlock](src/PulseBlock.lean) bounds the negative entries arising from successive differences. [PulseHidden](src/PulseHidden.lean) produces one strictly positive matrix consistent with all the answers. This last step makes the adaptive construction a lower bound for a fixed input.

[PulseWitness](src/PulseWitness.lean) relates the two certificate distributions to the actual output of the protocol. The final unused direction is orthogonal to its column output. The resulting payoff ratio is at least $1+1/(36M)$. The protocol can use all prior answers. [QueryFrontier](src/QueryFrontier.lean) pads shorter protocols after their output time and proves the same failure for every shorter budget.

## Upper bound

[MirrorProtocol](src/MirrorProtocol.lean) represents the algorithm as a tree whose continuations receive only the returned vector. One product initializes row sums. A regular step predicts row weights, updates column weights, advances the rows and checks the new column loads. This costs three products. The energy inequality in [MirrorEnergy](src/MirrorEnergy.lean) controls accumulated row and column mass.

When a load is too large, the repair distribution assigns mass proportional to a power of the loads. For $z=Av$, the clipping level $1/\alpha$ satisfies $\sum_i x_i\min(z_i,1/\alpha)=2$. [MirrorRoot](src/MirrorRoot.lean) proves the finite subset formula for this level. Replacing $x_i$ by $x_i/(1+\alpha z_i)$ lowers the mass and contracts the load moment. [MirrorMoment](src/MirrorMoment.lean) accounts for its increase between repairs. A repair costs two products. [MirrorEnd](src/MirrorEnd.lean) normalizes the accumulated vectors and proves all pairwise payoff inequalities. The total budget includes initialization, regular steps and repairs.

## Matching the parameters

[PowerWindow](src/PowerWindow.lean) separates the dimension scale from the accuracy parameter. Choose $M$ with $36M\le1/\epsilon\le144M$ and strict slack on the lower-bound comparison. For the lower exponent $d>2$, choose $r\ge1$ with $1\le(d-2)r$. The choice $2^{48rW}\le M\le 2^{480rW}$ ensures that the required square side $s$ satisfies $s^r\le M^{2r+1}$. For the upper bound an auxiliary dimension scale grows as a fixed power of $M$, while the time budgets still use $M$.

[LogRates](src/LogRates.lean) proves the change of variables in both directions. On these scales $W$ is comparable with $\log(1/\epsilon)$, and $b$ is comparable with $\log\log(1/\epsilon)$. The exact identity $W^2=\ell b^2$ gives $M\ell=\Theta(R(\epsilon))$. [QueryEnvelope](src/QueryEnvelope.lean) handles the factor two in the envelope without changing the rate.

## Rebuilding the proof

The archive contains 29 project modules in `src/`, a list of entry theorems in `roots.txt`, and the result of their axiom audit in `audit.txt`. It uses Lean 4.19.0 and Mathlib v4.19.0. Use Python 3.10 or later with the standard library. With the Lean toolchain and Mathlib available in the environment, run

```sh
python verify.py
```

For a fresh Lake workspace, the dependency file pins Mathlib. The following commands prepare the external library and run the same check.

```sh
lake update
lake exe cache get
lake env python verify.py
```

The script compiles the entire local import closure, one module at a time. It writes object files and logs under `build/`. It then imports only the external libraries into a fresh environment and replays the safe project declarations through the kernel. Compiler-generated unsafe and partial declarations are excluded by Lean's replay mechanism. The checker rejects project axioms in the safe declarations and audits the dependencies of each named entry theorem. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

After a successful build, `python verify.py --replay` repeats the kernel check on existing objects. Rebuild after editing sources. The archive contains no precompiled objects.
