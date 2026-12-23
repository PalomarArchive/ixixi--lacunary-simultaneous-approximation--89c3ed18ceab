# Return times for lacunary sequences of rational powers

[Preprint (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)

This Lean 4 project computes two simultaneous approximation exponents for **every rational base greater than one**. The general proof uses a formalized finite-place subspace theorem. There is also an elementary proof for integer bases.

Write $x=a/b$ with coprime positive integers $a>b$. Let $\|y\|$ be the distance to the nearest integer. For positive integers $q$ and real $t>0$ define

$$
E_x(q)=\sup_{i\ge 0}\|q/x^{3^i}\|,\qquad
R_x(t)=\min\{q\ge 1:E_x(q)\le e^{-t}\}.
$$

The first exponent is $3^0=1$. Put $\sigma=\log(x)/\log(a)$ and $s_j=(2j+3)/3^{j+1}$. Choose $L\ge0$ with $s_{L+1}\le\sigma\le s_L$ and set

$$
\kappa=L+\frac{L+1}{3^{L+1}\sigma-1}.
$$

The set of limit points of $\log R_x(t)/t$ as $t\to\infty$ is **the entire interval** $[\kappa,\kappa+1]$. At a shared endpoint either choice of $L$ gives the same answer. The ordinary and uniform exponents are

$$
\limsup_{q\to\infty}\frac{-\log E_x(q)}{\log q}=\frac1\kappa,\qquad
\liminf_{Q\to\infty}\frac{-\log\min_{1\le q\le Q} E_x(q)}{\log Q}=\frac1{\kappa+1}.
$$

The ordinary exponent $\omega$ and the uniform exponent $\widehat\omega$ satisfy $\widehat\omega=\omega/(1+\omega)$. More precisely, set $v_*=(3^{L+1}\sigma-1)/(L+1)$ and fix $2/3<v\le2$. Along $t_j=v3^j\log a$ one has

$$
\lim_{j\to\infty}\frac{\log R_x(t_j)}{t_j}
=\begin{cases}
 L+1/v & v\le v_* ,\\
 L+1+1/v & v>v_* .
\end{cases}
$$

Equality belongs to the lower branch. The phase $2/3$ is represented by $2$ on the preceding scale.

For example, at $x=2$ the return at $t=2\log 2$ is $2$. On $2\log 2<t\le6\log 2$ it is $8$. At $x=3/2$ one uses $L=1$.

## Statements and proof

[ReturnReview/Solution.lean](ReturnReview/Solution.lean) spells out the minimum, both slopes and both exponents directly in terms of $a,b$. The only input assumptions are positivity, order and coprimality. The table uses the namespace `LacunaryReturn` unless otherwise indicated.

| Declaration | Result |
| --- | --- |
| [ReturnCertificate.rational_powers](ReturnReview/Solution.lean) | Least return, existence of a band and all four formulas for every valid band |
| [exactExponents and gap_one](LacunaryReturn/Main.lean) | Both pairs of limits and a difference of one for any reduced base |
| [fixedPhase](LacunaryReturn/Phase.lean) | Geometric subsequence limits, including the switching phase |
| [simultaneous_real and Base.upper_exact](LacunaryReturn/Upper.lean) | A finite grid packing argument gives an upper bound without rounding the precision |
| [clusterInterval](LacunaryReturn/Cluster.lean) | Exact set of limit points, via monotonicity of the return time |
| [integerReturnTime](LacunaryReturn/Divisor.lean) | Exact return $a^M$ for $M=3^j$ and $t>\log a$ with $2M\log a/3<t\le2M\log a$ |
| [integerLimits](LacunaryReturn/Limits.lean) and [integerExponents](LacunaryReturn/Exponents.lean) | Slopes $1/2,3/2$ and exponents $2,2/3$ |
| [Base.prefixBound](LacunaryReturn/Main.lean) | Lower bound for each fixed number of positive nearest integers |
| [Base.coordinateSubspace](LacunaryReturn/Adelic.lean) | Discharges the subspace theorem input used by [Base.finiteEstimate](LacunaryReturn/Subspace.lean) |

Divisibility forces an initial sequence of exact coordinates. A finite pigeonhole argument handles the next few coordinates, and a size bound controls the infinite tail. For the reverse inequality the proof selects independent coordinates in order. At primes dividing $a$, exchanging one of them for the largest omitted coordinate recovers all losses caused by dependent forms. See [Selection](LacunaryReturn/Selection.lean) and [Product](LacunaryReturn/Product.lean). The proof of the limits uses two slightly different real precisions to include all endpoints.

## Reproduction

Use Git and elan with the committed toolchain and Lake manifest. This project uses Lean **4.35.0-rc3**, mathlib [5e0c4e5](https://github.com/leanprover-community/mathlib4/tree/5e0c4e5239cb0a2d86d68a884bf52cfd963fce22) and Ralf Stephan's [Subspace Theorems, e345643](https://github.com/rwst/Subspace-Theorems/tree/e345643c2531c6902c38d316c3490f5b55b182cc). The mathlib cache step is optional. The initial build also compiles the subspace theorem dependency.

```bash
lake resolve-deps
lake exe cache get
lake build
lake build ReturnReview.Solution
lake env lean checks/Boundary.lean
lake env lean checks/Verify.lean
```

The last command prints the definitions, theorem types and axioms. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The main library and solution contain no proof placeholders. The optional comparison uses the separate [Challenge](ReturnReview/Challenge.lean), which imports only mathlib and intentionally leaves its proof blank with one `sorry`. The solution is independent of this file.

```bash
lake build ReturnReview.Challenge
lake comparator
```

The comparison uses bubblewrap on Linux. Its target is `ReturnCertificate.rational_powers`. The interval and fixed-phase assertions have separate theorems and axiom checks.

## Sources

The mathematical argument uses Schlickewei's theorem in the form of [Bilu, Theorem 2.3′](https://arxiv.org/pdf/0907.2098v1#page=5). The Lean proof applies [the affine theorem for S-integral points](https://github.com/rwst/Subspace-Theorems/blob/e345643c2531c6902c38d316c3490f5b55b182cc/DiophantineApproximation/SubspaceAffine.lean) over the rationals. That library also supplies the rational place, height and linear form lemmas. For the infinite-dimensional lattice setting see [Fishman, Simmons and Urbański, Example 1.11](https://arxiv.org/pdf/1302.2275v5#page=4).

OpenAI Codex developed the Lean proofs from a supplied research proposal. No claim of priority or independent human peer review is made.
