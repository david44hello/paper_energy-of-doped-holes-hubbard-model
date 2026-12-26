-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7Typical
public import HubbardSurface.Sec7Palm
public import HubbardSurface.Sec7Lem71
public import HubbardSurface.Sec5Main

/-!
# Section 7 Assembly: Proposition 7.2 and Theorem 1.5

Connects the proved inputs from `Sec7Palm` (Shirai–Takahashi reduced Palm DPP existence,
uniqueness, Campbell–Mecke identity, and factorial-moment convergence), `Sec7Lem71`
(Lemma 7.1 uniform-in-density measurement and retained-excess decomposition), and `Sec5Main`
(Proposition 4.2, Lemma 4.1 state version, Proposition 5.1, and Section 6 upper bound)
into `Sec7Typical` to export unconditional proofs of `proposition_7_2_proved` and
`theorem_1_5_proved`.
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Sec7Assembly

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardSurface.Sec7
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

private lemma shiftedSubConfig_eq {d k : ℕ} (ℓ : ℝ) (x : Fin k → Cube d (ℓ + 2)) (i₀ : Fin k) :
    HubbardSurface.Sec7.shiftedSubConfig ℓ x i₀ =
      HubbardSurface.Sec7Palm.shiftedSubConfig ℓ x i₀ := by
  unfold HubbardSurface.Sec7.shiftedSubConfig HubbardSurface.Sec7Palm.shiftedSubConfig
  have hS :
      ((Finset.univ : Finset (Fin k)).filter fun i =>
          i ≠ i₀ ∧ HubbardSurface.Sec7.inShiftedHalfOpen ℓ (x i₀).1 (x i).1) =
        ((Finset.univ : Finset (Fin k)).filter fun i =>
          i ≠ i₀ ∧ HubbardSurface.Sec7Palm.inShiftedHalfOpen ℓ (x i₀).1 (x i).1) := by
    ext i
    simp [HubbardSurface.Sec7.inShiftedHalfOpen, HubbardSurface.Sec7Palm.inShiftedHalfOpen]
  refine Sigma.ext (congrArg Finset.card hS) ?_
  cases hS
  rfl

private lemma campbellMeckeSumC_eq {d : ℕ} (ℓ : ℝ) (Φ : PointConfig d ℓ → ℂ) :
    HubbardSurface.Sec7.campbellMeckeSumC ℓ Φ =
      HubbardSurface.Sec7Palm.campbellMeckeSumC ℓ Φ := by
  funext ξ
  rcases ξ with ⟨k, q⟩
  induction q using Quotient.ind with
  | _ x =>
    change (∑ i₀ : Fin k, if HubbardSurface.Sec7.inUnitHalfOpen (x i₀).1
        then Φ (HubbardSurface.Sec7.shiftedSubConfig ℓ x i₀) else 0) =
      (∑ i₀ : Fin k, if HubbardSurface.Sec7Palm.inUnitHalfOpen (x i₀).1
        then Φ (HubbardSurface.Sec7Palm.shiftedSubConfig ℓ x i₀) else 0)
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    have hu : HubbardSurface.Sec7.inUnitHalfOpen (x i₀).1 ↔
        HubbardSurface.Sec7Palm.inUnitHalfOpen (x i₀).1 := Iff.rfl
    by_cases h : HubbardSurface.Sec7.inUnitHalfOpen (x i₀).1
    · rw [if_pos h, if_pos (hu.mp h), shiftedSubConfig_eq]
    · rw [if_neg h, if_neg (mt hu.mpr h)]

/-- Unconditional `Sec7.PalmInputs d ℓ` instance from `Sec7Palm`. -/
def palmInputs (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) : Sec7.PalmInputs d ℓ where
  μ_palm := Sec7Palm.reducedPalmMeasure d ℓ hℓ
  is_palm := Sec7Palm.reducedPalmMeasure_isPalm d ℓ hℓ
  unique := fun ν hν =>
    Sec7Palm.palm_dpp_unique d ℓ hℓ ν (Sec7Palm.reducedPalmMeasure d ℓ hℓ)
      hν (Sec7Palm.reducedPalmMeasure_isPalm d ℓ hℓ)
  reducedPalmMeasure_campbell_mecke := fun μ_Xi hXi n hn φ hφ => by
    rw [campbellMeckeSumC_eq]
    exact Sec7Palm.reducedPalmMeasure_campbell_mecke d ℓ hℓ μ_Xi hXi n hn φ hφ
  tendsto_palm_of_factorialMoments := fun μs hbd hmom =>
    Sec7Palm.tendsto_palm_of_factorialMoments d ℓ hℓ μs (Sec7Palm.reducedPalmMeasure d ℓ hℓ)
      (Sec7Palm.reducedPalmMeasure_isPalm d ℓ hℓ) hbd hmom

/-- **Proposition 7.2 (Near-minimal energy states, unconditional).** -/
theorem proposition_7_2_proved (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∃ R₀ : ℝ → ℝ → ℝ, (∀ ε c, 0 < R₀ ε c) ∧
      ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)] (_hL : ∀ n, IsEvenTorusSize (L n))
        (U : ℕ → ℝ) (hU : ∀ n, 0 < U n)
        (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
        (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
        (hpos : ∀ n, (ρ n).IsPositive)
        (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
        (hsupp : ∀ n, LinearMap.range (ρ n) ≤ projectedSpace (Site d.toNat (L n)) ⊓
          electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n))
        (ε c : ℕ → ℝ)
        (hε_pos : ∀ n, 0 < ε n ∧ ε n < 1)
        (hε_lim : Tendsto ε atTop (𝓝 0))
        (hc : ∀ n, 0 < c n ∧ c n ≤ rhoStarConst d / 2)
        (hR : ∀ n, R₀ (ε n) (c n) ≤ polaronR d (U n))
        (hLR : ∀ n, R₀ (ε n) (c n) * polaronR d (U n) ≤ (L n : ℝ))
        (hdens : ∀ n, |((h n : ℝ) * polaronR d (U n) ^ d.toReal) /
            (torusSites d (L n) : ℝ) - c n| ≤ ε n * c n)
        (henergy : ∀ n, stateDopingY d (L n) (U n) (h n) (ρ n) ≤
            (kappaConst d + ε n) * (h n : ℝ) * polaronR d (U n) ^ (-2 : ℤ)),
        Tendsto (fun n =>
            typicalHoleProcessLaw d (L n) (polaronR d (U n)) ℓ (polaronR_pos d (hU n))
              (h n) (hh n).1 (hh n).2 (ρ n) (hpos n) (htr n) (hsupp n))
          atTop (𝓝 (Sec7Palm.reducedPalmMeasure d ℓ hℓ)) ∧
        Tendsto (fun n =>
            typicalHoleSpinNorm d (L n) (polaronR d (U n)) ℓ (h n) (ρ n))
          atTop (𝓝 1) :=
  Sec7.proposition_7_2_of_inputs d ℓ hℓ (Sec7Lem.lem71Inputs d) (palmInputs d ℓ hℓ)

/-- **Theorem 1.5 (The neighborhood of a typical hole in `H_{tJ}`, parts (i) and (ii)).** -/
theorem theorem_1_5_proved (d : Dim) (ℓ : ℝ) (hℓ : 0 < ℓ)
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
  Sec7.theorem_1_5_of_inputs d ℓ hℓ (Sec7Lem.lem71Inputs d) (palmInputs d ℓ hℓ)
    (Sec5Main.boxLocInputs d) L hL U hU h hh ρ hground hR hLR hh_top

end HubbardSurface.Sec7Assembly
