# What to read

This guide explains what the Lean files prove about *Strong Repulsion Gives the Holes in the Hubbard Model the Energy of a Liquid Drop at Every Light Doping* and where to look.

Use the [model conventions in the Lean README](README.md#energy-conventions). Hopping has unit amplitude, $R=(U/4)^{1/(d+2)}$ and $\rho_*R^{-d}$ is the density cutoff in holes per site. The constant $a$ is the positive maximum singlet-projection density per site in the even-torus limit at one electron per site and unit exchange. Each bond is counted once and spins are half the Pauli matrices on singly occupied sites. For the centered Hubbard Hamiltonian, $E_{\pm h}$ are total ground energies at $N\mp h$ electrons. The many-hole quotient is $(E_h+E_{-h}-2E_0)/h$. Setting $h=1$ gives the one-hole gap. The lower surface coefficient $c_0$ refers to energies scaled by $R^2$.

## The short version

1. The six statements in `RegistryChallenge.lean` cover every main theorem and corollary of Section 1: Theorem 1.1, Corollaries 1.2, 1.3, 1.4, Theorem 1.5, and Corollary 1.6.
2. The proofs use only `propext`, `Classical.choice` and `Quot.sound`. The library constructs the reduced Palm process for this kernel, and the imported libraries include the rational interval certificates needed for the energy bounds.
3. To trust the result you need to read the statements in `RegistryChallenge.lean`, with the definitions at its beginning. The shared definitions are in `HubbardFerro/Model.lean` and `HubbardSurface/Model.lean`. Lean checks the rest.

The comments above the compared theorems summarize the hypotheses explained below. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment. In the imported libraries `HubbardCoexistence/`, `HubbardDoping/`, `HubbardTexture/`, `HubbardPlane/`, and `HubbardFerro/`, theorem and section numbers refer to the five earlier papers in the series. The reference to `section_1_3_minimal_energy` in `HubbardPlane/Defs.lean` names a theorem in the original `HubbardDoping/Paper/Reference.lean`. That theorem is outside the dependencies of this proof.

## The compared statements

`RegistryChallenge.lean` has the definitions and six theorems with open proofs. It imports Mathlib only. `RegistrySolution.lean` imports `HubbardSurface` and proves the six statements under the same names.

| Paper | Lean |
| --- | --- |
| Theorem 1.1 (volume and surface bounds for $X_h$ and $Y_h$) | `HubbardSurface.theorem_1_1` |
| Corollary 1.2 (every low doping at fixed repulsion) | `HubbardSurface.corollary_1_2` |
| Corollary 1.3 (a fixed number of holes) | `HubbardSurface.corollary_1_3` |
| Corollary 1.4 (clusters in $H_{tJ}$ ground states, parts (a) and (b)) | `HubbardSurface.corollary_1_4` |
| Theorem 1.5 (the neighborhood of a typical hole in $H_{tJ}$, parts (i) and (ii)) | `HubbardSurface.theorem_1_5` |
| Corollary 1.6 (the jump of the chemical potential at half filling) | `HubbardSurface.corollary_1_6` |

Here is how the six statements fit together.

- **Constants.** `HubbardSurface.Sec1Constants` proves that the definitions `kappaConst d` and `rhoStarConst d` from `HubbardFerro` (via `fermiL1`) agree with equation (1.1) of the paper via `kinConstK d = (d / (d + 2)) (2\pi)^2 |B_1|^{-2/d}`, and proves $\rho_* < 1$. It gives the density and exchange identities of (1.8). The remaining equality follows by multiplying the formula for $\kappa_d$ by $\rho_*$. The definition of `exchangeDensity` uses a limit superior; `HubbardCoexistence.Phys.exchange_density_tendsto` proves convergence along even tori and positivity.
- **Theorem 1.1 and Corollaries 1.2, 1.3, 1.6.** `Sec5Main.theorem_1_1_proved` combines the lower bound (`Sec5Main.energy_lower_bound`, via Theorem 2.3, Proposition 3.1, Lemma 4.1, Proposition 4.2, Proposition 5.1, and Schrieffer–Wolff transfer from `HubbardCoexistence`) with the Dirichlet cube upper bound (`Sec6.energy_upper_bound`). The limit bounds in Corollaries 1.2, 1.3 and 1.6 follow in `Sec1Constants.lean`. The four declarations in `RegistrySolution.lean` project from `Sec1.joint_energy_bounds` in `Sec1Joint.lean`. It chooses common surface constants first and then, for each tolerance, one threshold for Theorem 1.1 and Corollaries 1.2 and 1.6. The separate statements bind those constants individually. For Corollary 1.2, `corollary_1_2_densities` realizes each limiting density $\delta$ by taking $h=\lfloor\max(L,\delta N-1)\rfloor$. This keeps $h$ divergent at zero density and below the strict cutoff even at the upper endpoint. Corollary 1.6 uses particle-hole symmetry for $0\le h\le N$ on even tori. `Sec1.one_hole_gap_separation` combines it with Theorem 1.1 at one hole and tolerance $c_0/5$. At sufficiently large fixed $U$, along the sequences in Corollary 1.6 the one-hole gap eventually exceeds the many-hole quotient by at least $c_0 R^{-2}$.
- **Corollary 1.4.** `Sec5Main.corollary_1_4_proved` covers pure and mixed ground states of $H_{tJ}$ using the maximum norm `torusMaxDist`, with every hole counting itself (`nearbyHoleCount`, `isolatedHoleCount`, `expectedIsolatedHoles`). The explicit bounds $h \le N$ (part (a)) and $j \le N$ (part (b)) enforce the physical hole count. The predicate `IsTJGround` alone allows larger counts because natural subtraction truncates at zero.
- **Theorem 1.5.** `Sec7Assembly.theorem_1_5_proved` covers pure and mixed ground states of $H_{tJ}$ for fixed $\ell>0$ on even tori $L\ge4$ with $U>0$, $R,L/R,h\to\infty$, $1 \le h \le N$ and $h < \rho_* R^{-d} N$. The window `typicalWindowBox` is half-open on the torus and contains the center $x_0$ for all positive $\ell, R$; `otherWindowHoleConfig` removes $x_0$ only from the point configuration, while `typicalHoleSpinNorm` uses the same box `typicalWindowBox` with zero-probability events weighted zero. In the compared statement, exactly one probability law on `PointConfig d.toNat ℓ` has the reduced Palm determinantal correlations of kernel (1.5) and satisfies the stated limits. To see that the reduced Palm correlations alone determine the law, read `HubbardSurface.Sec7Palm.palm_dpp_exists_unique` in `HubbardSurface/Sec7Palm.lean`, which proves existence and uniqueness for every $\ell > 0$ independently of any convergent sequence.

**Domains and initial terms.** The torus size gives $N>0$, and positive $U$ gives $R>0$. The proof chooses a common repulsion threshold of at least 4, so `density_cutoff_le_one` puts the low-density sector in the physical range. In Corollary 1.3, $j\le N$ holds eventually. In Corollary 1.6, $1\le h\le N$ holds eventually. Earlier indices may involve truncated subtraction, division by zero or an empty electron sector whose energy Lean assigns zero. These indices do not affect the limits or the eventual bound. Corollaries 1.2 and 1.3 explicitly prove upper and lower boundedness and the order of the limits, avoiding conventional values that real liminf or limsup can take when a needed bound fails. In Theorem 1.5 every window contains its center and null conditioning events have weight zero.

## How the proofs are organized

`HubbardCoexistence`, `HubbardDoping`, `HubbardTexture`, `HubbardPlane`, and `HubbardFerro` are the libraries of the five earlier papers on the same model. The table lists the contributions of `HubbardSurface`.

| Paper section | Files in `HubbardSurface/` |
| --- | --- |
| Model, cluster, window, and Palm definitions | `Model.lean`, `Defs.lean`, `Witness.lean` |
| Section 1 constants and Corollaries 1.2, 1.3, 1.6 derivations | `Sec1Constants.lean`, `Sec1Joint.lean` |
| Lemma 2.1 (surface counting) and Lemma 6.1 (Weyl cube sum) | `Utility.lean` |
| Section 2: Proposition 2.2 and Theorem 2.3 (surface term) | `Sec2Surface.lean` |
| Section 3: commuting cell measurements and Proposition 3.1 | `CellMeas.lean`, `Sec3Few.lean` |
| Section 4, box exchange bounds, Lemma 4.1 and Proposition 4.2 | `Sec4Boxes.lean` derives Proposition 4.2 from Proposition 3.1. `Sec5Main.lean` supplies Proposition 3.1. |
| Section 5: smooth IMS hole localization (Proposition 5.1) and Theorem 1.1 / Corollary 1.4 | `Sec5Localize.lean`, `Sec5Main.lean` |
| Section 6: Dirichlet cube upper bound | `Sec6Upper.lean` |
| Section 7: Shirai–Takahashi reduced Palm DPP for $\mathbf{1}(-\Delta < \kappa_d)$ on $[-\ell/2, \ell/2]^d$ | `Sec7Palm.lean` |
| Section 7.2: uniform-in-density excess inequality (Lemma 7.1) | `Sec7Caratheodory.lean`, `Sec7Lem71Base.lean`, `Sec7Lem71.lean` |
| Section 7.3, scales and individual window estimates | `Sec7TypicalBase.lean`, `Sec7TypicalWin.lean` |
| Section 7.3, comparison with the finite quasi-free state and count-weighted observables | `Sec7WindowComparison.lean` |
| Section 7.3, conditioning on a marked site and convergence of the reduced Palm grid law | `Sec7WindowPalm.lean`, `Sec7GridLimit.lean`, `Sec7TorusGrid.lean` |
| Section 7.3, site-to-hole counting and a uniform lower bound in windows with small local errors | `Sec7SiteToHole.lean` |
| Section 7.3, convergence from the good-window volume criterion | `Sec7GoodWindows.lean` |
| Section 7.3, retained volume, averaged errors and the choice of scales | `Sec7Ensemble.lean`, `Sec7Volume.lean`, `Sec7Selection.lean` |
| Section 7.3, volume of the good windows and Proposition 7.2(i) | `Sec7Plateau.lean`, `Sec7LocalRows.lean`, `Sec7Turning.lean`, `Sec7VolumeConclusion.lean` |
| Section 7.3, flipped sites, inner cells and conditional spin expectations | `Sec7Flip.lean`, `Sec7SpinCells.lean`, `Sec7SpinTransfer.lean` |
| Section 7.3, alignment and Proposition 7.2(ii) | `Sec7Alignment.lean`, `Sec7SpinAverage.lean`, `Sec7SpinLimit.lean` |
| Sections 7.3–7.4, Proposition 7.2 and Theorem 1.5 | `Sec7Typical.lean`, `Sec7Assembly.lean` |

## Proof differences from the paper

**Trace form in Proposition 2.2.** `HubbardFerro.formQ` uses the position-space expression for the form of Section 4 in references [II] and [III]. `multiW` uses the same average over dyadic blocks. In dimension three, `turnW` uses the neighboring rank-one projections with coefficient $1/2$. In dimension two it uses $2P-\mathrm{tr}(P)I$ with coefficient $1/4$. Both matrices vanish off the chosen set. The multipliers $\theta$ are $0.347$ and $0.534$, respectively.

1. **Shirai–Takahashi reduced Palm kernel.** Instead of citing Shirai and Takahashi (2003), `Sec7Palm.lean` proves the case needed here—for the Fermi projection $\mathbf{1}(-\Delta < \kappa_d)$ restricted to $[-\ell/2, \ell/2]^d$ in $d \in \{2, 3\}$—using Mathlib and the ordinary Fermi process from `HubbardFerro.Hooks.hook_D7_dpp_exists_unique`, constructing the reduced Palm measure via the Campbell–Mecke formula, proving the Schur-complement determinant identity for kernel (1.5), and proving moment uniqueness and weak convergence from factorial moments with uniform growth bounds.
2. **Pure and mixed ground states.** Corollary 1.4 and Theorem 1.5 are proved directly for density operators `ρ` (pure or mixed ground states of $H_{tJ}$), using spectral decomposition and Carathéodory-style finite-dimensional reductions. The paper also allows purification.
3. **Supporting statement forms.** `Utility.lemma_2_1_uniform` supplies a dimension-only constant for all component counts. `Sec5Main.proposition_5_1_core` supplies the isolation and energy estimates. `Sec5Main.proposition_5_1` sets $t=w+\lceil\ell R\rceil$ for the window estimates. Neither includes disjointness, torus coverage or the paper’s random set $S$. The proof uses `shiftedBox_pairwise_disjoint` in `Sec5Localize.lean`. In the form of Lemma 7.1 used by `Sec7Lem.lem71Inputs`, the threshold can depend on the window length and the auxiliary bounds `η_bound` and `μ_bound`.

4. **From sites to holes.** For a nonnegative test, the proof keeps only centers with small local errors. A complementary test gives the other inequality. Clipping the sum over marks requires a second moment only for the finite quasi-free comparison law. The proof uses the exact conditional determinant at each mark and bounds the sites omitted by the half-open sampling grid. For the spin estimate a bounded continuous count cutoff excludes crowded windows. The cutoff is removed using the limiting Palm probability.

## How to check the scope

Run `./scripts/check.sh` in this folder to build the proofs and check the kernel axioms of the six mapped results. Run `lake env lean PrintAxioms.lean` to see the same information for the supporting declarations listed there. The comparison command `lake comparator` checks the six proved statements against the independent statement file. The second kernel, nanoda, checks the exported proof terms.

## What is not formalized

- The limiting energy density $\mathcal{E}(\delta)$, its convexity and symmetry, and its one-sided derivatives at $\delta = 0$.
- The numerical approximations in equation (1.6) for $C_1$ and $\kappa_d$, and the comparison of the thermodynamic derivative jump with the one-hole gap $E_1 + E_{-1} - 2 E_0$ (including the corresponding sentence in the abstract).
- The greedy ball-covering remark following Corollary 1.4(b).
- The discussion of related literature in Section 1.4.
- Theorem 1.5 describes the neighborhood of a typical hole in the stated joint limit as $U$ tends to infinity. At large fixed $U$ this description is an approximation. The results leave open whether the holes form one connected region and do not determine a surface tension coefficient. Theorem 1.5 concerns only the projected $t$–$J$ model.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
