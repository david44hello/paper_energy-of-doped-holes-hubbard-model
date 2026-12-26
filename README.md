# Strong Repulsion Gives the Holes in the Hubbard Model the Energy of a Liquid Drop at Every Light Doping

Lean 4 formalization of the theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25587402](https://doi.org/10.5281/zenodo.25587402)).

The Hubbard model describes electrons hopping between nearest neighbors on a lattice with on-site repulsion $`U > 0`$. The theorems treat the square lattice ($`d = 2`$) and the simple cubic lattice ($`d = 3`$) on even tori $`\Lambda = (\mathbb{Z}/L\mathbb{Z})^d`$ ($`L \ge 4`$, $`N = L^d`$) in the strong-repulsion regime. The lower energy bound applies to all hole counts from one to full depletion. The upper bounds hold below the stated density cutoff. The proofs work directly on the fermionic Fock space for the Hubbard Hamiltonian $`H`$ and the projected $`t`$–$`J`$ Hamiltonian $`H_{tJ}`$ with $`J = 4/U`$.

The six main statements use only the three standard axioms of Lean. The library includes the reduced Palm process for the Fermi kernel in dimensions two and three and treats both pure and mixed projected ground states. The four energy statements follow from a single theorem with shared constants in `lean/HubbardSurface/Sec1Joint.lean`.

## What is compared

`lean/RegistryChallenge.lean` contains the definitions and six compared theorems. It imports Mathlib only. The library in `lean/HubbardSurface/` (building on `lean/HubbardFerro/`, `lean/HubbardPlane/`, `lean/HubbardTexture/`, `lean/HubbardDoping/`, and `lean/HubbardCoexistence/`) contains their proofs, and `lean/RegistrySolution.lean` collects them.

### Energy conventions

The square and simple cubic lattices have $`d=2`$ and $`d=3`$, respectively. The torus has even side $`L\ge4`$ and $`N=L^d`$ sites. The hopping amplitude is one. The centered Hubbard Hamiltonian is $`H=V_{\rm hop}+(U/2)\sum_x(n_x-1)^2`$ with $`U>0`$. Projecting out double occupancy gives the state space for $`H_{tJ}=\Pi V_{\rm hop}\Pi-J\sum_{\langle x,y\rangle}P_{xy}`$, where $`J=4/U`$ and each nearest-neighbor bond occurs once.

For $`0\le h\le N`$, $`E_h`$ and $`E_{-h}`$ are total Hubbard ground energies with $`N-h`$ and $`N+h`$ electrons. The projected ground energy with $`h`$ holes is $`F_h`$. Write $`R=(U/4)^{1/(d+2)}`$, $`X_h=E_h-E_0-h(U/2-2d)`$ and $`Y_h=F_h-F_0+2dh`$. The one-hole gap is $`E_1+E_{-1}-2E_0`$.

The spin on a singly occupied site is $`\mathbf S_x=\boldsymbol\sigma/2`$ in units $`\hbar=1`$. On two such sites the singlet projection is $`P_{xy}=1/4-\mathbf S_x\cdot\mathbf S_y`$. It vanishes otherwise. The positive constant $`a`$ is the even-torus limit of the maximum expected sum of these projections per site at one electron per site, with the exchange coupling factored out. Equivalently $`a=\lim_{L\to\infty}(-F_0)/(JN)`$. With $`\tau_2=\pi`$, $`\tau_3=4\pi/3`$ and $`L_{1,d}=\tau_d/((1+d/2)(2\pi)^d)`$, the constants in (1.1) are $`\kappa_d=(a/L_{1,d})^{2/(d+2)}`$ and $`\rho_*=\tau_d\kappa_d^{d/2}/(2\pi)^d`$. The lattice density cutoff is $`\rho_* R^{-d}`$.

### The window in Theorem 1.5

The kernel of the projection $`\mathbf 1(-\Delta<\kappa_d)`$ is $`F_\infty(y,y')=\int_{|p|^2<\kappa_d}e^{ip\cdot(y-y')}\,dp/(2\pi)^d`$, with $`F_\infty(0,0)=\rho_*`$. The reduced Palm kernel (1.5) is $`F_\infty(y,y')-\rho_*^{-1}F_\infty(y,0)F_\infty(0,y')`$. Each other hole at $`y`$ in the marked window contributes the point $`(y-x_0)/R`$ in centered torus coordinates. The window spin is $`\mathbf S_W=\sum_{x\in W}\mathbf S_x`$. Its squared magnitude is conditioned on the hole set $`X`$, then averaged over $`X`$ and a uniform $`x_0\in X`$. Here $`|W|`$ counts sites.

### The six results

1. **Volume and surface energy bounds** (Theorem 1.1): `theorem_1_1`. There exist $`0 < c_0 < C_0`$ depending only on $`d`$ such that for every $`\zeta > 0`$ there exist $`U_\zeta, C_\zeta > 0`$ such that for all $`U \ge U_\zeta`$ and even $`L \ge \max(4, C_\zeta R)`$:
   - $`R^2 Z_h \ge \kappa_d h + c_0 h^{1 - 1/d} - \zeta h`$ for $`1 \le h \le N`$ and $`Z_h \in \{X_h, Y_h\}`$;
   - $`R^2 X_h \le \kappa_d h + C_0 h^{1 - 1/d} + \zeta h`$ and $`R^2 Y_h \le \kappa_d h + C_0 h^{1 - 1/d}`$ for $`1 \le h < \rho_* R^{-d} N`$.
2. **Every low doping at fixed repulsion** (Corollary 1.2): `corollary_1_2`. For every $`\zeta > 0`$ there exists $`U_\zeta > 0`$ such that for fixed $`U \ge U_\zeta`$ and any sequence of even tori $`L \ge 4`$ with $`L \to \infty`$, $`1 \le h_L < \rho_* R^{-d} N`$ and $`h_L \to \infty`$, $`R^2 X_{h_L} / h_L`$ and $`R^2 Y_{h_L} / h_L`$ are bounded and have lower and upper limits in $`[\kappa_d - \zeta, \kappa_d + \zeta]`$. For each such $`U`$, every density in $`[0,\rho_*R^{-d}]`$ arises as a limit of $`h_L/N`$ along such a sequence.
3. **A fixed number of holes** (Corollary 1.3): `corollary_1_3`. There exist $`0 < c_0 < C_0`$ depending only on $`d`$ such that for every fixed $`j \ge 1`$ on even tori $`L \ge 4`$ with $`U>0`$, as $`R \to \infty`$ and $`L/R \to \infty`$, $`R^2 X_j`$ and $`R^2 Y_j`$ are bounded and have lower and upper limits in $`[\kappa_d j + c_0 j^{1 - 1/d}, \kappa_d j + C_0 j^{1 - 1/d}]`$.
4. **Clusters in $`H_{tJ}`$ ground states** (Corollary 1.4): `corollary_1_4`. On even tori $`L\ge 4`$ with $`U>0`$, both bounds hold in pure and mixed ground states of $`H_{tJ}`$. Use the maximum norm and count each hole itself. (a) For every integer $`H\ge1`$ and $`\zeta>0`$ there exist $`R_0,M>0`$ and a natural number $`h_0`$ with the following property. When $`R\ge R_0`$, $`L\ge MR`$, $`h_0\le h\le N`$, and $`h<\rho_*R^{-d}N`$, the expected number of holes in an $`h`$-hole state with fewer than $`H`$ holes within $`MR`$ is at most $`\zeta h`$. (b) There is a constant $`C>0`$ depending only on $`d`$. Each integer $`j\ge1`$ has a threshold $`R_j>0`$. When $`R\ge R_j`$, $`L\ge R_jR`$ and $`j\le N`$, the expected number of holes in a $`j`$-hole state with fewer than $`\varepsilon j`$ holes within $`Cj^{1/d}R`$ is at most $`C\varepsilon^{1/d}j`$ for every $`\varepsilon>0`$.
5. **The neighborhood of a typical hole in $`H_{tJ}`$** (Theorem 1.5): `theorem_1_5`. Parts (i) and (ii): along sequences of pure or mixed ground states of $`H_{tJ}`$ on even tori $`L \ge 4`$ with $`U>0`$, $`R \to \infty`$, $`L/R \to \infty`$, $`h \to \infty`$, $`1 \le h \le N`$, and $`h < \rho_* R^{-d} N`$, for every $`\ell > 0`$ there is a unique reduced Palm determinantal point process $`\mu_{\mathrm{palm}}`$ on $`[-\ell/2, \ell/2]^d`$ with kernel (1.5) to which the rescaled other-hole positions in $`W = x_0 + (R [-\ell/2, \ell/2)^d \cap \mathbb{Z}^d)`$ around a uniformly chosen hole $`x_0`$ converge in law, and $`(\frac{1}{2}|W|)^{-2} \mathbb{E}\langle \mathbf{S}_W^2 \rangle_X \to 1`$.
6. **The jump of the chemical potential at half filling** (Corollary 1.6): `corollary_1_6`. For every $`\zeta > 0`$ there exists $`U_\zeta > 0`$ such that for fixed $`U \ge U_\zeta`$ on even tori $`L\ge4`$ with $`L\to\infty`$, $`h_L \to \infty`$ and $`h_L/N \to 0`$, eventually $`|(E_h + E_{-h} - 2E_0)/h - (U - 4d + 2\kappa_d R^{-2})| \le 3\zeta R^{-2}`$.

Along the sequences of Corollary 1.6 for sufficiently large fixed $`U`$, the library also proves that the one-hole gap eventually exceeds the displayed quotient by a positive dimension-dependent multiple of $`R^{-2}`$. The derivative of the limiting energy density, the numerical values of $`C_1`$ and $`\kappa_d`$, and the comparison of the thermodynamic derivative jump with the one-hole gap $`E_1 + E_{-1} - 2 E_0`$ are not formalized as separate Lean theorems.

Theorem 1.5 describes the neighborhood of a typical hole in the stated joint limit as $`U`$ tends to infinity. At large fixed $`U`$ this description is an approximation. The results leave open whether the holes form one connected region and do not determine a surface tension coefficient.

The guide in the [`lean` folder](lean/README.md) explains the definitions, the structure of the proofs, and where they differ from the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
