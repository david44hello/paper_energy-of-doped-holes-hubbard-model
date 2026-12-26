-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface

/-!
# RegistrySolution — Proved Statements Matching `RegistryChallenge.lean`

Exports the six compared main statements of `RegistryChallenge.lean` (Theorem 1.1, Corollaries 1.2,
1.3, 1.4, Theorem 1.5, and Corollary 1.6) in `namespace HubbardSurface` with identical
fully-qualified names and definitionally equal types, proved from Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

noncomputable section

namespace HubbardSurface

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

theorem theorem_1_1 (d : Dim) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ < C₀ ∧
      ∀ ζ : ℝ, 0 < ζ → ∃ U_ζ C_ζ : ℝ, 0 < U_ζ ∧ 0 < C_ζ ∧
        ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → U_ζ ≤ U →
          C_ζ * polaronR d U ≤ (L : ℝ) →
          (∀ h : ℕ, 1 ≤ h → h ≤ torusSites d L →
            ∀ Z : ℝ, Z = torusX d L U h ∨ Z = torusY d L U h →
              kappaConst d * (h : ℝ) + c₀ * (h : ℝ) ^ (1 - 1 / d.toReal) - ζ * (h : ℝ) ≤
                polaronR d U ^ 2 * Z) ∧
          (∀ h : ℕ, 1 ≤ h →
            (h : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d L : ℝ) →
              polaronR d U ^ 2 * torusX d L U h ≤
                kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal) + ζ * (h : ℝ) ∧
              polaronR d U ^ 2 * torusY d L U h ≤
                kappaConst d * (h : ℝ) + C₀ * (h : ℝ) ^ (1 - 1 / d.toReal)) := by
  obtain ⟨c, C, hc, hcC, _, hall⟩ := Sec1.joint_energy_bounds d
  refine ⟨c, C, hc, hcC, fun ζ hζ => ?_⟩
  obtain ⟨u, M, hu, hM, bound, _⟩ := hall ζ hζ
  exact ⟨u, M, hu, hM, bound⟩

theorem corollary_1_2 (d : Dim) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ U_ζ : ℝ, 0 < U_ζ ∧ ∀ U : ℝ, U_ζ ≤ U →
      (∀ (L h : ℕ → ℕ) [∀ n, NeZero (L n)],
        (∀ n, IsEvenTorusSize (L n)) →
        Tendsto L atTop atTop →
        Tendsto h atTop atTop →
        (∀ n, 1 ≤ h n ∧
          (h n : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d (L n) : ℝ)) →
        let fX := fun n => polaronR d U ^ 2 * torusX d (L n) U (h n) / (h n : ℝ)
        let fY := fun n => polaronR d U ^ 2 * torusY d (L n) U (h n) / (h n : ℝ)
        (Filter.IsBoundedUnder (· ≤ ·) atTop fX ∧ Filter.IsBoundedUnder (· ≥ ·) atTop fX ∧
          kappaConst d - ζ ≤ Filter.liminf fX atTop ∧
          Filter.liminf fX atTop ≤ Filter.limsup fX atTop ∧
          Filter.limsup fX atTop ≤ kappaConst d + ζ) ∧
        (Filter.IsBoundedUnder (· ≤ ·) atTop fY ∧ Filter.IsBoundedUnder (· ≥ ·) atTop fY ∧
          kappaConst d - ζ ≤ Filter.liminf fY atTop ∧
          Filter.liminf fY atTop ≤ Filter.limsup fY atTop ∧
          Filter.limsup fY atTop ≤ kappaConst d + ζ)) ∧
      (∀ δ : ℝ, 0 ≤ δ → δ ≤ rhoStarConst d * polaronR d U ^ (-d.toReal) →
        ∃ L h : ℕ → ℕ, Tendsto L atTop atTop ∧ Tendsto h atTop atTop ∧
          (∀ n, IsEvenTorusSize (L n) ∧ 1 ≤ h n ∧ h n ≤ torusSites d (L n) ∧
            (h n : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d (L n) : ℝ)) ∧
          Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 δ)) := by
  obtain ⟨_, _, _, _, _, hall⟩ := Sec1.joint_energy_bounds d
  obtain ⟨u, _, hu, _, _, hU⟩ := hall ζ hζ
  exact ⟨u, hu, fun U hu' => ⟨(hU U hu').1, (hU U hu').2.1⟩⟩

theorem corollary_1_3 (d : Dim) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ < C₀ ∧
      ∀ (j : ℕ), 1 ≤ j →
        ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)] (U : ℕ → ℝ),
          (∀ n, IsEvenTorusSize (L n)) →
          (∀ n, 0 < U n) →
          Tendsto (fun n => polaronR d (U n)) atTop atTop →
          Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop →
          let fX := fun n => polaronR d (U n) ^ 2 * torusX d (L n) (U n) j
          let fY := fun n => polaronR d (U n) ^ 2 * torusY d (L n) (U n) j
          (Filter.IsBoundedUnder (· ≤ ·) atTop fX ∧ Filter.IsBoundedUnder (· ≥ ·) atTop fX ∧
            kappaConst d * (j : ℝ) + c₀ * (j : ℝ) ^ (1 - 1 / d.toReal) ≤ Filter.liminf fX atTop ∧
            Filter.liminf fX atTop ≤ Filter.limsup fX atTop ∧
            Filter.limsup fX atTop ≤ kappaConst d * (j : ℝ) + C₀ * (j : ℝ) ^ (1 - 1 / d.toReal)) ∧
          (Filter.IsBoundedUnder (· ≤ ·) atTop fY ∧ Filter.IsBoundedUnder (· ≥ ·) atTop fY ∧
            kappaConst d * (j : ℝ) + c₀ * (j : ℝ) ^ (1 - 1 / d.toReal) ≤ Filter.liminf fY atTop ∧
            Filter.liminf fY atTop ≤ Filter.limsup fY atTop ∧
            Filter.limsup fY atTop ≤ kappaConst d * (j : ℝ) + C₀ * (j : ℝ) ^ (1 - 1 / d.toReal)) := by
  obtain ⟨c, C, hc, hcC, fixed, _⟩ := Sec1.joint_energy_bounds d
  exact ⟨c, C, hc, hcC, fixed⟩

theorem corollary_1_4 (d : Dim) :
    (∀ (H : ℕ), 1 ≤ H → ∀ ζ : ℝ, 0 < ζ →
      ∃ (R₀ M : ℝ) (h₀ : ℕ), 0 < R₀ ∧ 0 < M ∧
        ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
          (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
          IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M * polaronR d U ≤ (L : ℝ) →
          h₀ ≤ h → h ≤ torusSites d L →
          (h : ℝ) < rhoStarConst d * polaronR d U ^ (-d.toReal) * (torusSites d L : ℝ) →
          IsTJGround d L U h ρ →
          expectedIsolatedHoles (M * polaronR d U) (H : ℝ) ρ ≤ ζ * (h : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ), 1 ≤ j → ∃ R_j : ℝ, 0 < R_j ∧
      ∀ (L : ℕ) [NeZero L] (U : ℝ)
        (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
        IsEvenTorusSize L → 0 < U → R_j ≤ polaronR d U → R_j * polaronR d U ≤ (L : ℝ) →
        j ≤ torusSites d L → IsTJGround d L U j ρ →
        ∀ ε : ℝ, 0 < ε →
          expectedIsolatedHoles (C * (j : ℝ) ^ (1 / d.toReal) * polaronR d U) (ε * (j : ℝ)) ρ ≤
            C * ε ^ (1 / d.toReal) * (j : ℝ)) :=
  HubbardSurface.Sec5Main.corollary_1_4_proved d

theorem theorem_1_5 (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n)
    (h : ℕ → ℕ)
    (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n) ∧
      (h n : ℝ) < rhoStarConst d * polaronR d (U n) ^ (-d.toReal) * (torusSites d (L n) : ℝ))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hground : ∀ n, IsTJGround d (L n) (U n) (h n) (ρ n))
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop)
    (hh_top : Tendsto h atTop atTop) :
    ∃! μ_palm : ProbabilityMeasure (PointConfig d.toNat ℓ),
      IsPalmDeterminantalProcess d ℓ μ_palm ∧
      Tendsto (fun n =>
          typicalHoleProcessLaw d (L n) (polaronR d (U n)) ℓ (polaronR_pos d (hU n))
            (h n) (hh n).1 (hh n).2.1 (ρ n) (hground n).1 (hground n).2.1 (hground n).2.2.1)
        atTop (𝓝 μ_palm) ∧
      Tendsto (fun n =>
          typicalHoleSpinNorm d (L n) (polaronR d (U n)) ℓ (h n) (ρ n))
        atTop (𝓝 1) :=
  HubbardSurface.Sec7Assembly.theorem_1_5_proved d ℓ hℓ L hL U hU h hh ρ hground hR hLR hh_top

theorem corollary_1_6 (d : Dim) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ U_ζ : ℝ, 0 < U_ζ ∧ ∀ U : ℝ, U_ζ ≤ U →
      ∀ (L h : ℕ → ℕ) [∀ n, NeZero (L n)],
        (∀ n, IsEvenTorusSize (L n)) →
        Tendsto L atTop atTop →
        Tendsto h atTop atTop →
        Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0) →
        ∀ᶠ n : ℕ in atTop,
          |(torusE d (L n) U (h n) + torusEMinus d (L n) U (h n) - 2 * torusE d (L n) U 0) /
              (h n : ℝ) -
            (U - 4 * d.toReal + 2 * kappaConst d * polaronR d U ^ (-2 : ℤ))| ≤
            3 * ζ * polaronR d U ^ (-2 : ℤ) := by
  obtain ⟨_, _, _, _, _, hall⟩ := Sec1.joint_energy_bounds d
  obtain ⟨u, _, hu, _, _, hU⟩ := hall ζ hζ
  exact ⟨u, hu, fun U hu' => (hU U hu').2.2⟩

end HubbardSurface
