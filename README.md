# Universal 36-Term Palindromic Identity for $D_4$ (`Palindromic-36`)
[![DOI](https://zenodo.org/badge/github/1493632051.svg)](https://doi.org/10.5281/zenodo.25123018)

A self-contained **Lean 4.35.0 / Mathlib** formalization (26 public theorems, zero `sorry`, zero external CAS plugins, standard axioms `propext`, `Classical.choice`, `Quot.sound` only) and **zero-floating-point Python 3 standard-library** verification suite for an explicit division-free second-order border decomposition of the order-4 equality tensor $D_4$ at inner rank budget $(3, 3)$ over every commutative ring.

---

## Main Theorem

Let $R$ be any commutative ring with unity, and let $D_4 \in R^{4 \times 4 \times 4 \times 4}$ be the four-index equality tensor

```math
D_4[a,b,c,d] = \delta_{a,b}\delta_{c,d} \qquad (a,b,c,d \in \lbrace 0,1,2,3\rbrace).
```

Under the two $16 \times 16$ matrix flattenings

```math
\mathrm{cut}_0(T)_{(a,c),(b,d)} = T[a,b,c,d], \qquad \mathrm{cut}_1(T)_{(a,d),(b,c)} = T[a,b,c,d],
```

identifying $`M = \mathrm{cut}_1(T)`$ as an endomorphism of $V \otimes W$ ($\dim V = \dim W = 4$) turns partial transposition $`(\tau M)_{(a,c),(b,d)} = M_{(a,d),(b,c)}`$ into $`\tau(\mathrm{cut}_1(T)) = \mathrm{cut}_0(T)`$ with $\tau \circ \tau = \mathrm{id}$, and both flattenings of $D_4$ equal the $16 \times 16$ identity matrix $I_{16}$.

There exist explicit quadratic matrix polynomials $P(t), Q(t) \in R[t]^{4 \times 4 \times 4 \times 4}$ factored through inner dimension $3$ on $`\mathrm{cut}_0`$ and $`\mathrm{cut}_1`$ respectively—using **576** integer coefficient slots of which exactly **36** are nonzero signed units in $\lbrace -1, +1\rbrace$ (preserving all 36 nonzero slots in every nontrivial ring $R$, and degenerating to $0$ in the zero ring)—satisfying the **untruncated** polynomial identity in $R[t]$:

```math
P(t) + Q(t) = t^2 D_4 + t^3 R_3.
```

### Five Exact Algebraic & Geometric Properties

1. **Division-free primitive scaling ($c = 1$).** All factor entries lie in $\lbrace -1, 0, +1\rbrace \subset \mathbb{Z}$. The identity holds in $\mathbb{Z}[t]$ without denominators and specializes via the canonical homomorphism $\mathbb{Z} \to R$ to every commutative ring $R$ (including characteristic $2$ and characteristic $3$). The minimal positive integer scaling constant is $c = 1$.
2. **Nonzero unit centers.** At $t = 0$, $P(0) = -Q(0) = e_0 \otimes e_1 \otimes e_0 \otimes e_1$, supported at the single coordinate $(0,1,0,1)$ with entry $+1$ (resp. $-1$). In every nontrivial ring $R$ both centers are nonzero; in characteristic $2$, $P(0) = Q(0) \neq 0$ coincide.
3. **Vanishing quartic term ($R_4 \equiv 0$), nilpotent 8-entry cubic tail ($R_3$), and universal unipotent determinant.**
   - The degree-4 term cancels identically across all 256 coordinates ($R_4 = 0$).
   - The cubic remainder $R_3$ has exactly **8** signed unit entries in $\lbrace -1, +1\rbrace$:

     $$(1,2,1,2): +1,\quad (1,2,3,0): +1,\quad (1,3,1,3): +1,\quad (1,3,2,0): -1,$$

     $$(2,0,1,3): +1,\quad (2,0,2,0): -1,\quad (3,0,1,2): -1,\quad (3,0,3,0): -1.$$

   - On both cuts, $R_3$ is nilpotent of cube zero over every commutative ring $R$: $`(\mathrm{cut}_0\, R_3)^3 = (\mathrm{cut}_1\, R_3)^3 = 0`$. Its square has a single nonzero entry: $-2$ at $((1,1),(0,0))$ on $`\mathrm{cut}_0`$ and $+2$ at $((1,0),(0,1))$ on $`\mathrm{cut}_1`$. Consequently, in characteristic $2$ the nilpotency index drops strictly to $2$: $`(\mathrm{cut}_0\, R_3)^2 = (\mathrm{cut}_1\, R_3)^2 = 0`$.
   - Explicit 3-level directed acyclic gradings make $I_{16} + t R_3$ strictly block upper unitriangular on both cuts, yielding $`\det(\mathrm{cut}_b(D_4 + t R_3)) = 1`$ over **every** commutative ring $R$ (including non-reduced rings where nilpotency alone does not imply determinant $1$).
4. **Exact bivariate pencil determinants and small-characteristic specialization.** Over every commutative ring $R$, for all $t, X, Y \in R$:

   $$\det\bigl(\mathrm{cut}_0(X P(t) + Y Q(t))\bigr) = t^{32} Y^{13} (2X - Y)^3, \qquad \det\bigl(\mathrm{cut}_1(X P(t) + Y Q(t))\bigr) = -t^{32} X^{13} (X - 2Y)^3.$$

   - For every field $K$ with $`\mathrm{char}\, K \neq 2`$ and every $t \neq 0$, the extra projective roots $(X:Y) = (1:2)$ (on $`\mathrm{cut}_0`$) and $(2:1)$ (on $`\mathrm{cut}_1`$) have exact matrix rank $13$ (modulo the unipotent shear $I_{16} + t R_3$, the pencil reduces to a nonzero scalar multiple of $I_{16} - E$ for a rank-3 idempotent $E$).
   - When $`\mathrm{char}\, K = 2`$, the determinants specialize to $t^{32} Y^{16}$ and $t^{32} X^{16}$: the extra roots coalesce into the coordinate axes $(1:0)$ and $(0:1)$, where explicit $3 \times 3$ pivot minors equal $-t^2$ (certifying rank $3$ whenever $t \neq 0$).
   - When $`\mathrm{char}\, K = 3`$, $(1:2) = (2:1)$ coincide in $\mathbb{P}^1$, so both flattenings drop simultaneously to rank $13$ at the same projective point for every $t \neq 0$.
5. **Vanishing-ideal Zariski closure bridge.** Over any infinite field $K$ (including the algebraic closure $\overline{F}$ of any finite field $F$), every multivariate polynomial $F \in K[x_{a,b,c,d}]$ vanishing on all tensor sums $A + B$ with $`\mathrm{rank}(\mathrm{cut}_0\, A) \le 3`$ and $`\mathrm{rank}(\mathrm{cut}_1\, B) \le 3`$ also vanishes at $D_4$.

---

## Explicit 6-Line Closed-Form Formula

Let $E_{i,j} \in \mathbb{Z}^{4 \times 4}$ denote the standard matrix unit (vectorized in row-major order as $e_{4i+j} \in \mathbb{Z}^{16}$). Define the eight sparse $\lbrace -1,0,+1\rbrace$ support vectors:

```math
\begin{gathered}
A = E_{0,2}, \qquad B = E_{2,3} + E_{3,1}, \qquad C = E_{2,0} + E_{3,2}, \qquad D = E_{1,3}, \cr
F = E_{3,3} - E_{2,1}, \qquad G = E_{1,2}, \qquad H = E_{0,3}, \qquad K = E_{3,0} - E_{2,2}.
\end{gathered}
```

The inner-dimension-3 factorizations $`P(t) = \sum_{k=0}^{2} U^{(k)}(t) \otimes_{\mathrm{cut}_0} V^{(k)}(t)`$ and $`Q(t) = \sum_{k=0}^{2} W^{(k)}(t) \otimes_{\mathrm{cut}_1} Z^{(k)}(t)`$ are given by six explicit outer products:

| Cut | Index $k$ | Left Factor | Right Factor |
|---|---|---|---|
| $`\mathrm{cut}_0\ (ac \mid bd)`$ | $k = 0$ | $U^{(0)}(t) = E_{0,0} - t E_{2,2} + t^2 E_{1,1}$ | $V^{(0)}(t) = E_{1,1} + t E_{3,3} + t^2 E_{0,0}$ |
| $`\mathrm{cut}_0\ (ac \mid bd)`$ | $k = 1$ | $U^{(1)}(t) = t A - t^2 B$ | $V^{(1)}(t) = -B + t A$ |
| $`\mathrm{cut}_0\ (ac \mid bd)`$ | $k = 2$ | $U^{(2)}(t) = t C + t^2 D$ | $V^{(2)}(t) = D + t C$ |
| $`\mathrm{cut}_1\ (ad \mid bc)`$ | $k = 0$ | $W^{(0)}(t) = E_{0,1} + t E_{2,3} - t^2 E_{1,0}$ | $Z^{(0)}(t) = -E_{1,0} + t E_{3,2} + t^2 E_{0,1}$ |
| $`\mathrm{cut}_1\ (ad \mid bc)`$ | $k = 1$ | $W^{(1)}(t) = t F - t^2 G$ | $Z^{(1)}(t) = -G + t F$ |
| $`\mathrm{cut}_1\ (ad \mid bc)`$ | $k = 2$ | $W^{(2)}(t) = -t H + t^2 K$ | $Z^{(2)}(t) = K - t H$ |

Four of the six pairs ($k=1,2$ on each cut) are exact degree-reversed palindromes ($V^{(k)}(t) = t^2 U^{(k)}(t^{-1})$ up to shift), while the two $k=0$ pairs reverse their degree-0 and degree-2 endpoints so that their degree-4 terms cancel when summed across the two cuts ($R_4 = 0$). Counting all nonzero entries across $U, V, W, Z$ yields exactly $9 + 9 + 9 + 9 = 36$ signed unit entries out of $4 \times 3 \times 3 \times 16 = 576$ coefficient slots.

---

## Relation to Bulgaru (2026) & Minimal Separation Order

In Cristian Bulgaru, *Rank Costs of the Tensor Swap and Its Secant Loci* ([hexagon:2612.00814v1](https://hexagonmath.org/2612.00814v1), Dec 8, 2026; companion verification archive [doi:10.5281/zenodo.24976757](https://doi.org/10.5281/zenodo.24976757)), the exact and geometric border swap residual ranks over a field $K$ are defined as

```math
f_N^{(K)}(p) = \min_{\mathrm{rank}(\tau X) \le p} \mathrm{rank}(I_{N^2} - X), \qquad \underline{f}_N^{(K)}(p) = \min\bigl\lbrace q : I_{N^2} \in \overline{\lbrace X + Y : \mathrm{rank}(\tau X) \le p,\ \mathrm{rank}(Y) \le q\rbrace}^{\mathrm{Zar}/\overline{K}}\bigr\rbrace.
```

This order-4 $(3,3)$ border construction does not appear in Bulgaru's v1 preprint or its accompanying Zenodo verification archive (checking a single neighboring source does not establish global literature priority). Bulgaru establishes exact-vs-border separation at order $N = 5$ ($f_5^{(K)}(4) = 7$ vs $\underline{f}_5^{(K)}(4) = 5$ and $\underline{f}_5^{(K)}(6) = 3$, Proposition 6.2).

Combining two external lower bounds from Bulgaru (2026) with the two machine-checked constructions in this repository settles the **minimal separation order** within Bulgaru's swap residual rank family:

- **External lower bounds (cited from Bulgaru 2026):**
  - *Proposition 3.4* (integer Chow-ring obstruction): every exact or geometric border pair $(p,q)$ satisfies $(x+y)^p(x-y)^q = 0$ in $\mathbb{Z}[x,y]/(x^N, y^N)$ in every characteristic, implying $p + q \ge 2N - 2$ (hence $\underline{f}_4^{(K)}(3) \ge 3$) and excluding $(2,2)$ at $N = 3$ via $`[x^2y^2](x+y)^2(x-y)^2 = -2 \neq 0 \in \mathbb{Z}`$ even in characteristic $2$.
  - *Lemma 4.4*: over every field $K$ (including $`\mathrm{char}\, K = 2`$), exact $f_4^{(K)}(3) \ge 5$.
- **Machine-verified upper bounds (proved in this repository):**
  - *Border upper bound*: $\underline{f}_4^{(K)}(3) \le 3$ over every field $K$ (`Palindromic36.geometric_border`, applied to $\overline{K}$).
  - *Exact $`(3,5)`$ decomposition certificate*: $f_4^{(K)}(3) \le 5$ over every field $K$ (`Palindromic36.exact_three_five`), together with an explicit integer $16 \times 5$ by $5 \times 16$ factorization and $5 \times 5$ unit minor (rows and columns `0, 3, 7, 11, 14`) of integer determinant $+1$ certifying exact residual rank $5$ in every characteristic.

| Order $N$ | Exact vs. Geometric Border Swap Residual Ranks (all characteristics) |
|---|---|
| $N = 1$ | $f_1^{(K)}(p) = \underline{f}_1^{(K)}(p)$ for all $p \ge 0$ ($1$ at $p=0$; $0$ for $p \ge 1$) |
| $N = 2$ | $f_2^{(K)}(p) = \underline{f}_2^{(K)}(p)$ for all $p \ge 0$ ($4$ at $p=0$; $1$ for $1 \le p \le 3$; $0$ for $p \ge 4$) |
| $N = 3$ | $f_3^{(K)}(p) = \underline{f}_3^{(K)}(p)$ for all $p \ge 0$ ($9$ at $p=0$; $3$ at $p=1,2$; $1$ for $3 \le p \le 8$; $0$ for $p \ge 9$) |
| **$N = 4$** | **First separation at $p = 3$: $\underline{f}_4^{(K)}(3) = 3 \lt 5 = f_4^{(K)}(3)$ in every characteristic.** (At $N = 4, p = 2$, $\underline{f}_4^{(K)}(2) \in \lbrace 5, 6\rbrace$ remains open.) |

---

## Repository Structure

```text
palindromic-36-d4/
├── .gitignore
├── CITATION.cff
├── LICENSE
├── README.md
├── lean/
│   ├── Palindromic36.lean       # 26 public theorems over [CommRing R] / [Field K] (pure Mathlib)
│   ├── VerifyAxioms.lean        # Independent axiom audit for all 26 public theorems
│   ├── lake-manifest.json       # Pinned Mathlib commit (56a005855ea17e0b0958f73ec801ae140b0a1679)
│   ├── lakefile.toml            # Standalone Lake project configuration
│   └── lean-toolchain           # leanprover/lean4:v4.35.0
└── python/
    ├── exact_certificates.json  # Sparse & dense integer certificates for (3,3) border and (3,5) exact
    └── verify_palindromic36.py  # Pure Python 3 stdlib zero-floating-point verification suite
```

---

## Verification & Reproducibility

### 1. Lean 4.35.0 / Mathlib Formal Verification

Prerequisites: [`elan`](https://github.com/leanprover/elan) (which installs Lean `v4.35.0` automatically from `lean/lean-toolchain`).

```bash
cd lean
lake exe cache get
lake build
lake env lean -j1 -DwarningAsError=true VerifyAxioms.lean
```

- `lake build` compiles `Palindromic36.lean` with `set_option warningAsError true` (0 errors, 0 warnings, 0 `sorry`, no external CAS plugins).
- `VerifyAxioms.lean` prints the exact axiom dependencies of all **26** public theorems in a separate Lean process; every theorem depends only on a subset of the three standard axioms `[propext, Classical.choice, Quot.sound]`.

<details>
<summary>Complete List of 26 Public Lean 4 Theorems in <code>Palindromic36</code></summary>

1. `index_bridge` — explicit bijection between $`\mathrm{cut}_0`$, $`\mathrm{cut}_1`$, and partial transposition $\tau$ ($\tau^2 = \mathrm{id}$)
2. `gate_identity` — both flattenings of $D_4$ equal $I_{16}$ over every `CommRing R`
3. `integer_table` — 576 coefficient slots, 36 nonzero entries in $\lbrace -1,+1\rbrace$, 8 nonzero tail entries in $\lbrace -1,+1\rbrace$
4. `support_after_base_change` — support counts $(36, 8)$ persist over every nontrivial `CommRing R`
5. `coefficient_certificate` — exact convolution across all $5 \times 256 = 1{,}280$ integer coordinates
6. `parametric_identity` — $P(t) + Q(t) = t^2 D_4 + t^3 R_3$ at every $t \in R$
7. `polynomial_identity` — untruncated identity in `Polynomial R`
8. `all_coefficients` — exact coefficient extraction for every $n : \mathbb{N}$
9. `centers` — $P(0)$ and $Q(0)$ across all 256 coordinates
10. `map_construction` — base-change compatibility under any ring homomorphism $f : R \to+* S$
11. `polynomial_centers` — degree-0 coefficients of $P(X)$ and $Q(X)$
12. `nonzero_unit_center` — $P(0)_{(0,1,0,1)} = 1 \neq 0$ in every nontrivial ring
13. `primitive_scale` — minimal positive integer scaling constant $c = 1$
14. `factorizations` — explicit $16 \times 3$ by $3 \times 16$ factorizations on $`\mathrm{cut}_0`$ and $`\mathrm{cut}_1`$
15. `pivot_minors` — explicit $3 \times 3$ minors equal to $-t^2$ on both cuts
16. `specialized_ranks` — $`\mathrm{rank}(\mathrm{cut}_0(z P(t))) \le 3`$ and $`\mathrm{rank}(\mathrm{cut}_1(z Q(t))) \le 3`$ over every field $K$
17. `tail_square` — exact matrix entries of $`(\mathrm{flat}_b\, R_3)^2`$ over every `CommRing R`
18. `nilpotent_cuts` — $`(\mathrm{flat}_b\, R_3)^3 = 0`$ on both cuts over every `CommRing R`
19. `unipotent_determinants` — $`\det(\mathrm{flat}_b(D_4 + t R_3)) = 1`$ over every `CommRing R`
20. `characteristic_two_square` — $`(\mathrm{flat}_b\, R_3)^2 = 0`$ over `ZMod 2`
21. `characteristic_two` — polynomial identity and nonzero center over `ZMod 2`
22. `characteristic_three` — polynomial identity and nonzero center over `ZMod 3`
23. `geometric_border` — vanishing-ideal Zariski closure bridge over every infinite field $K$
24. `exact_sum` — universal `CommRing R` exact $(3,5)$ decomposition sum $A + B = D_4$
25. `exact_three_five` — exact $(3,5)$ rank bounds over every field $K$
26. `pencil_determinants` — exact bivariate pencil determinants $t^{32} y^{13} (2x-y)^3$ and $-t^{32} x^{13} (x-2y)^3$ over every `CommRing R`

</details>

### 2. Zero-Floating-Point Python Verification (Standard Library Only)

Prerequisites: Python 3.9+ (no third-party packages required).

```bash
python python/verify_palindromic36.py --verify
```

This standalone script uses **strictly exact integer and `fractions.Fraction` arithmetic** (zero floats) to independently verify:
- Consistency of `python/exact_certificates.json` (576 slots, 36 signed unit entries, 8-entry cubic tail);
- Complete $5 \times 256 = 1{,}280$-coordinate expansion ($P_0+Q_0=0$, $P_1+Q_1=0$, $P_2+Q_2=D_4$, $R_4 \equiv 0$) in both `int` and `Fraction`;
- Exact coefficient-matrix ranks $[1, 4, 7]$ and tail rank $6$ over $\mathbb{Q}$, $\mathbb{F}_2$, and $\mathbb{F}_3$;
- Exact nilpotency ($R_3^2$ single entry $\mp 2$, $R_3^3 = 0$, 3-level strict DAG gradings certifying $\det(I_{16}+tR_3)=1$);
- Exact $3 \times 3$ pivot minors equal to $-t^2$ across 13 distinct integers;
- **2,210 exact division-free Bareiss $16 \times 16$ integer determinants** ($65$ values of $t \times 17$ values of $X$ at $Y=1$ on both cuts), uniquely certifying both pencil determinants in $\mathbb{Z}[t, X, Y]$ by univariate interpolation and homogeneity;
- Exact specialized pencil ranks at $t=1$ for $(X,Y) \in \lbrace (1,0),(0,1),(1,2),(2,1)\rbrace$ over $\mathbb{Q}$, $\mathbb{F}_2$, and $\mathbb{F}_3$;
- Complete $L = 2$ tensor-power coefficient extraction across all $256^2 = 65{,}536$ coordinates in $\mathbb{Z}[t]/(t^5)$ and $\mathbb{F}_2[t]/(t^5)$;
- Exact integer $(3,5)$ decomposition certificate with $16 \times 5 / 5 \times 16$ factorization and $5 \times 5$ unit minor of determinant $+1$;
- Exact integer Chow-ring obstruction coefficients for $(2,2), (2,4), (3,3), (4,4), (2,6)$.

---

## License

Released under the [MIT License](LICENSE).
