-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Defs

/-!
# Consistency Witness for Main Statements

Exhibits concrete, non-vacuous witnesses satisfying the core hypotheses of the main theorems
(even torus `L = 4`, `d = 2`, `h = 1` hole, concrete projected density operator `ρ` of trace 1
supported in `projectedSpace ⊓ electronSector (N - 1)`).
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Witness

open HubbardCoexistence HubbardFerro HubbardSurface
open scoped BigOperators InnerProductSpace ComplexOrder

/-- Occupation configuration on `(ℤ / 4ℤ)^2` with one hole at `0` and spin-up electrons elsewhere. -/
def oneHoleCfg : Finset (Site 2 4 × Fin 2) :=
  (Finset.univ.erase (0 : Site 2 4)).image fun x => (x, (0 : Fin 2))

lemma oneHoleCfg_noDouble : NoDouble oneHoleCfg := by
  intro x ⟨_, h1⟩
  rcases Finset.mem_image.mp h1 with ⟨y, _, hy⟩
  have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd hy
  exact absurd h01 (by decide)

lemma oneHoleCfg_card : oneHoleCfg.card = torusSites .d2 4 - 1 := by
  unfold oneHoleCfg torusSites Dim.toNat
  rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hcard : Fintype.card (Site 2 4) = 16 := by
    unfold Site; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  rw [hcard]; rfl

/-- Pure-state rank-one projection `|S⟩⟨S|` onto `oneHoleCfg`. -/
def oneHoleState : Module.End ℂ (Fock (Site 2 4 × Fin 2)) where
  toFun ψ := (ψ oneHoleCfg) • EuclideanSpace.single oneHoleCfg (1 : ℂ)
  map_add' ψ χ := by simp [add_smul]
  map_smul' z ψ := by simp [mul_smul]

/-- Concrete witness showing all state/sector hypotheses of `theorem_2_3_proved` and
`typicalHoleProcessLaw` are jointly satisfiable. -/
theorem witness_one_hole_satisfiable :
    IsEvenTorusSize 4 ∧
    1 ≤ 1 ∧ 1 ≤ torusSites .d2 4 ∧
    oneHoleState.IsPositive ∧
    LinearMap.trace ℂ _ oneHoleState = 1 ∧
    LinearMap.range oneHoleState ≤ projectedSpace (Site 2 4) ⊓
      electronSector (Site 2 4 × Fin 2) (torusSites .d2 4 - 1) := by
  refine ⟨⟨le_rfl, ⟨2, rfl⟩⟩, le_rfl, by unfold torusSites Dim.toNat; norm_num, ?_, ?_, ?_⟩
  · constructor
    · intro ψ χ
      simp only [oneHoleState, LinearMap.coe_mk, AddHom.coe_mk,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
        inner_smul_left, inner_smul_right, map_one, one_mul, mul_one]
      ring
    · intro ψ
      simp only [oneHoleState, LinearMap.coe_mk, AddHom.coe_mk,
        inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul, RCLike.re_to_complex]
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_nonneg _
  · let b := (EuclideanSpace.basisFun (Finset (Site 2 4 × Fin 2)) ℂ).toBasis
    rw [LinearMap.trace_eq_matrix_trace ℂ b oneHoleState, Matrix.trace]
    have hdiag : ∀ S : Finset (Site 2 4 × Fin 2),
        Matrix.diag (LinearMap.toMatrix b b oneHoleState) S =
          if S = oneHoleCfg then (1 : ℂ) else 0 := fun S => by
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply, oneHoleState, LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
      by_cases h : S = oneHoleCfg
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hdiag]
    simp
  · rintro _ ⟨ψ, rfl⟩
    refine ⟨fun S hS => ?_, fun S hS => ?_⟩
    · simp only [oneHoleState, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply,
        smul_eq_mul, EuclideanSpace.single]
      have hne : S ≠ oneHoleCfg := fun h => hS (h ▸ oneHoleCfg_noDouble)
      simp [hne]
    · simp only [oneHoleState, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply,
        smul_eq_mul, EuclideanSpace.single]
      have hne : S ≠ oneHoleCfg := fun h => hS (h ▸ oneHoleCfg_card)
      simp [hne]

end HubbardSurface.Witness
