<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_energy-of-doped-holes-hubbard-model/
<!-- LIVE-LINKS-END -->

# Strong Repulsion Gives the Holes in the Hubbard Model the Energy of a Liquid Drop at Every Light Doping

Theorem numbers as in version 1 of the paper.

All six main statements have direct proofs. They assume no outside results or computational checks. The comparison of the thermodynamic derivative jump with the one-hole gap is outside the formalization. The library proves the related finite-volume inequality.

[Source paper](https://doi.org/10.5281/zenodo.25587402)

## Energy conventions

The square and simple cubic lattices have $d=2$ and $d=3$, respectively. The torus has even side $L\ge4$ and $N=L^d$ sites. The hopping amplitude is one. The centered Hubbard Hamiltonian is $H=V_{\rm hop}+(U/2)\sum_x(n_x-1)^2$ with $U>0$. Projecting out double occupancy gives the state space for $H_{tJ}=\Pi V_{\rm hop}\Pi-J\sum_{\langle x,y\rangle}P_{xy}$, where $J=4/U$ and each nearest-neighbor bond occurs once.

For $0\le h\le N$, $E_h$ and $E_{-h}$ are total Hubbard ground energies with $N-h$ and $N+h$ electrons. The projected ground energy with $h$ holes is $F_h$. Write $R=(U/4)^{1/(d+2)}$, $X_h=E_h-E_0-h(U/2-2d)$ and $Y_h=F_h-F_0+2dh$. The one-hole gap is $E_1+E_{-1}-2E_0$.

The spin on a singly occupied site is $\mathbf S_x=\boldsymbol\sigma/2$ in units $\hbar=1$. On two such sites the singlet projection is $P_{xy}=1/4-\mathbf S_x\cdot\mathbf S_y$. It vanishes otherwise. The positive constant $a$ is the even-torus limit of the maximum expected sum of these projections per site at one electron per site, with the exchange coupling factored out. Equivalently $a=\lim_{L\to\infty}(-F_0)/(JN)$. With $\tau_2=\pi$, $\tau_3=4\pi/3$ and $L_{1,d}=\tau_d/((1+d/2)(2\pi)^d)$, the constants in (1.1) are $\kappa_d=(a/L_{1,d})^{2/(d+2)}$ and $\rho_{\ast}=\tau_d\kappa_d^{d/2}/(2\pi)^d$. The lattice density cutoff is $\rho_{\ast} R^{-d}$.

## The window in Theorem 1.5

The kernel of the projection $\mathbf 1(-\Delta<\kappa_d)$ is $F_\infty(y,y')=\int_{|p|^2<\kappa_d}e^{ip\cdot(y-y')}\,dp/(2\pi)^d$, with $F_\infty(0,0)=\rho_{\ast}$. The reduced Palm kernel (1.5) is $F_\infty(y,y')-\rho_{\ast}^{-1}F_\infty(y,0)F_\infty(0,y')$. Each other hole at $y$ in the marked window contributes the point $(y-x_0)/R$ in centered torus coordinates. The window spin is $\mathbf S_W=\sum_{x\in W}\mathbf S_x$. Its squared magnitude is conditioned on the hole set $X$, then averaged over $X$ and a uniform $x_0\in X$. Here $|W|$ counts sites.

## Main results

`HubbardSurface.Sec1.joint_energy_bounds` proves that Theorem 1.1 and Corollaries 1.2, 1.3 and 1.6 hold with a common choice of surface constants and repulsion threshold. The four separate statements below follow from that theorem.

- **Theorem 1.1 (`HubbardSurface.theorem_1_1`).** There exist $0 < c_0 < C_0$ depending only on $d$ such that for every $\zeta > 0$ there exist $U_\zeta, C_\zeta > 0$ such that for all $U \ge U_\zeta$ and even $L \ge \max(4, C_\zeta R)$: $R^2 Z_h \ge \kappa_d h + c_0 h^{1 - 1/d} - \zeta h$ for all $1 \le h \le N$ and $Z_h \in \{X_h, Y_h\}$; and $R^2 X_h \le \kappa_d h + C_0 h^{1 - 1/d} + \zeta h$, $R^2 Y_h \le \kappa_d h + C_0 h^{1 - 1/d}$ for all $1 \le h < \rho_{\ast} R^{-d} N$.
- **Corollary 1.2 (`HubbardSurface.corollary_1_2`).** For every $\zeta > 0$ there exists $U_\zeta > 0$ such that for fixed $U \ge U_\zeta$ and any sequence of even tori $L \ge 4$ with $L \to \infty$, $1 \le h_L < \rho_{\ast} R^{-d} N$ and $h_L \to \infty$, $R^2 X_{h_L} / h_L$ and $R^2 Y_{h_L} / h_L$ are bounded and have lower and upper limits in $[\kappa_d - \zeta, \kappa_d + \zeta]$. For each such $U$, every density in $[0,\rho_{\ast}R^{-d}]$ arises as a limit of $h_L/N$ along such a sequence.
- **Corollary 1.3 (`HubbardSurface.corollary_1_3`).** There exist $0 < c_0 < C_0$ depending only on $d$ such that for every fixed $j \ge 1$ on even tori $L \ge 4$ with $U>0$, as $R \to \infty$ and $L/R \to \infty$, $R^2 X_j$ and $R^2 Y_j$ are bounded and have lower and upper limits in $[\kappa_d j + c_0 j^{1 - 1/d}, \kappa_d j + C_0 j^{1 - 1/d}]$.
- **Corollary 1.4 (`HubbardSurface.corollary_1_4`).** On even tori $L\ge 4$ with $U>0$, both bounds hold in pure and mixed ground states of $H_{tJ}$. Use the maximum norm and count each hole itself. (a) For every integer $H\ge1$ and $\zeta>0$ there exist $R_0,M>0$ and a natural number $h_0$ with the following property. When $R\ge R_0$, $L\ge MR$, $h_0\le h\le N$, and $h<\rho_{\ast}R^{-d}N$, the expected number of holes in an $h$-hole state with fewer than $H$ holes within $MR$ is at most $\zeta h$. (b) There is a constant $C>0$ depending only on $d$. Each integer $j\ge1$ has a threshold $R_j>0$. When $R\ge R_j$, $L\ge R_jR$ and $j\le N$, the expected number of holes in a $j$-hole state with fewer than $\varepsilon j$ holes within $Cj^{1/d}R$ is at most $C\varepsilon^{1/d}j$ for every $\varepsilon>0$.
- **Theorem 1.5 (`HubbardSurface.theorem_1_5`).** Parts (i) and (ii): along sequences of pure or mixed ground states of $H_{tJ}$ on even tori $L \ge 4$ with $U>0$, $R \to \infty$, $L/R \to \infty$, $h \to \infty$, $1 \le h \le N$, and $h < \rho_{\ast} R^{-d} N$, for every $\ell > 0$ there is a unique reduced Palm determinantal point process $\mu_{\mathrm{palm}}$ on $[-\ell/2, \ell/2]^d$ with kernel (1.5) to which the rescaled other-hole positions in $W = x_0 + (R [-\ell/2, \ell/2)^d \cap \mathbb{Z}^d)$ around a uniformly chosen hole $x_0$ converge in law, and $(\frac{1}{2}|W|)^{-2} \mathbb{E}\langle \mathbf{S}_W^2 \rangle_X \to 1$.
- **Corollary 1.6 (`HubbardSurface.corollary_1_6`).** For every $\zeta > 0$ there exists $U_\zeta > 0$ such that for fixed $U \ge U_\zeta$ on even tori $L\ge4$ with $L\to\infty$, $h_L \to \infty$ and $h_L/N \to 0$, eventually $|(E_h + E_{-h} - 2E_0)/h - (U - 4d + 2\kappa_d R^{-2})| \le 3\zeta R^{-2}$.

## Supporting results

The library includes the following results. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.

- In Section 2, `Utility.lemma_2_1_uniform` gives the lattice surface inequality with a common constant for all component counts. `Sec2.proposition_2_2` proves the trace inequality with a surface remainder. `Sec2.theorem_2_3_proved` gives a lower bound for the sum of the projected hole kinetic energy and a penalty proportional to the expected number of holes outside the chosen region.
- In Section 3, `CellMeas.lean` treats commuting cell measurements. For each fixed positive hole count and tolerance in $(0,1)$, `Sec3.proposition_3_1` gives a projected lower bound on tori of side $2\lceil BR\rceil$ for sufficiently large $R$, with $B$ chosen above any prescribed lower bound.
- In Section 4, `Sec4.lemma_4_1` and `Sec4.lemma_4_1_state` insert pairwise disjoint translates of a box into an even torus. `Sec4Boxes.lean` derives the box lower bound from Proposition 3.1. `Sec5Main.proposition_4_2` supplies the proof of that input.
- In Section 5, `Sec5Main.proposition_5_1_core` uses $1\le w\le t\le q$ and supplies the energy and isolation estimates for Theorem 1.1 and Corollary 1.4. `Sec5Main.proposition_5_1` sets $t=w+\lceil\ell R\rceil$ for Theorem 1.5. Neither statement includes disjointness, torus coverage or the paper’s random set $S$. `Sec5Localize.lean` proves disjointness internally.
- Section 6 (`Utility.lean`, `Sec6Upper.lean`): Dirichlet cube Weyl remainder (Lemma 6.1 in `Utility.lean`) and ferromagnetic trial-state upper bound (`Sec6.energy_upper_bound`).
- Section 7 covers the reduced Palm process (`Sec7Palm.palm_dpp_exists_unique`), the density-uniform decomposition (`Sec7Lem.lem71Inputs`), near-minimal states (`Sec7Assembly.proposition_7_2_proved`) and the typical-hole theorem (`Sec7Assembly.theorem_1_5_proved`). In the form of Lemma 7.1 used here the threshold may depend on the window length and two auxiliary bounds, independently of density, volume and state. The [guide](WHAT_TO_READ.md) lists the modules for each step.

`Sec1.one_hole_gap_separation` proves a further finite-volume comparison. At each sufficiently large fixed $U$ along the sequences of Corollary 1.6, the one-hole gap eventually exceeds the many-hole quotient $(E_h+E_{-h}-2E_0)/h$ by at least $c R^{-2}$ for some $c>0$ depending only on $d$.

## What is not formalized

The formalization does not include the thermodynamic energy density or its derivatives, the numerical approximations in (1.6), the greedy ball covering after Corollary 1.4 or the discussion of prior work.

Theorem 1.5 describes the neighborhood of a typical hole in the stated joint limit as $U$ tends to infinity. At large fixed $U$ this description is an approximation. The results leave open whether the holes form one connected region and do not determine a surface tension coefficient.

The included `HubbardCoexistence` library defines $C_1$ variationally as `oneHoleConst` and proves one-hole energy and charge-gap asymptotics as $R,L/R\to\infty$, including estimates with the large-torus limit taken first.

## How to check it

The one file with open proofs is `RegistryChallenge.lean`. It states the six compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv`.


Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the libraries and `RegistrySolution`, and verifies via `#print axioms` that every declaration in `CLAIM_MAP.tsv` uses only Lean's three standard axioms. The expected last line is `PASS Build, source scan and mapped declaration audit.` Run `lake comparator` separately to compare the proofs with the six statements in `RegistryChallenge`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
