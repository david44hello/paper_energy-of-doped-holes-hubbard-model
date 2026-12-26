-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Defs
public import HubbardSurface.Sec1Constants
public import HubbardSurface.CellMeas
public import HubbardSurface.Sec3Few
public import HubbardSurface.Sec7Typical
public import HubbardSurface.Sec7Caratheodory
public import HubbardSurface.Sec7Lem71Base
public import HubbardFerro.Spins.Section43

/-!
# Section 7 Lemma 7.1 Rich Bundle (`Sec7.Lem71Inputs`)

Constructs `HubbardSurface.Sec7Lem.lem71Inputs (d : Dim) : HubbardSurface.Sec7.Lem71Inputs d`,
delivering the full uniform-in-density measurement + coherent-state retained-excess decomposition
with:
- Conditional-on-hole-set spin-dot stability from `CellMeas.tJ_doping_lower_of_cell_meas_cond`;
- Exact finite-dimensional Carathéodory realization (`fin_dim_realize_density`) matching excess,
  hole-set distribution `basisProb (ρ_hole s ω) X`, and the spin-square moment bound
  (`HubbardFerro.Spins.cell_sum_spinSq_lower` + `boxSpinSq_holeSetProj_eq_quad_spinA`);
- Exact `VanishesOn` on flipped sites `B_flip s ω`, exact `Γ = η χ Tr(c† c ρ_hole) η conj χ`
  factorization (`trace_create_annihilate_pureOp`), and cell-diameter bound `≤ ξ R`.
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Sec7Lem

open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardDoping
  HubbardDoping.Body HubbardDoping.Spin HubbardFerro HubbardSurface
  HubbardSurface.Sec1 HubbardSurface.CellMeas HubbardSurface.Sec3
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate

/-! ## Section 1: Dimension-generic finite-dimensional Carathéodory extraction -/

private lemma torusCoord_cast_self {L : ℕ} [NeZero L] (a : ZMod L) :
    ((torusCoord a : ℤ) : ZMod L) = a := by
  unfold torusCoord
  split_ifs <;> simp

private lemma extract_discrete_rich (d : Dim)
    (L h s₀ nW n₀ l : ℕ) [NeZero L] (ε μ ξ_diam : ℝ)
    (hε : 0 < ε) (hξd : 0 < ξ_diam) (hl1 : 1 ≤ l) (hlL : l ≤ L) (h2l : 2 * (l : ℝ) ≤ ξ_diam / ε)
    (ψ : Fock (Site d.toNat L × Fin 2))
    (Ω : Finset (Site d.toNat L))
    (center : Fin nW → Site d.toNat L) (side : Fin nW → ℝ) (η : Fin nW → Site d.toNat L → ℝ)
    (hside : ∀ i, 0 < side i ∧ side i < (L : ℝ) / 2)
    (hη01 : ∀ i x, 0 ≤ η i x ∧ η i x ≤ 1)
    (hηsupp : ∀ i x, η i x ≠ 0 → x ∈ windowBox d L (1 / ε) (side i * ε) (center i))
    (v : Site d.toNat L)
    (f : Finset (Site d.toNat L) → Cfg (Site d.toNat L) → ℂ)
    (hf_dummy : ∀ X, Dummy X (f X))
    (hsqn_hole : ∀ X : Finset (Site d.toNat L),
      sqn (f X) = holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X)
    (hspinSq : ∀ (X : Finset (Site d.toNat L)) (I_W : Finset (Site d.toNat L)),
      let D (i : Site d.toNat L) := Finset.univ.filter fun x : Site d.toNat L => cellIdx l v x = i ∧ x ∉ X
      let Dc (i : Site d.toNat L) := Finset.univ.filter fun x : Site d.toNat L => cellIdx l v x = i
      let W_inner := I_W.biUnion Dc
      let S'_op (a : Fin 3) : Op (Site d.toNat L) := ∑ i ∈ I_W, spinA (D i) a
      ∑ a : Fin 3, quad (S'_op a * S'_op a) (f X) =
        stateExpect (holeSetProj X * boxSpinSq W_inner * holeSetProj X)
          (HubbardCoexistence.Phys.pureOp ψ))
    (hF_supp : ∀ (ω : Site d.toNat L → Label (Site d.toNat L)) (X : Finset (Site d.toNat L)),
      X.card ≠ h → ampl (cellIdx l v) X ω (f X) = 0)
    (hS_int : Integrable (fun ω : Site d.toNat L → Label (Site d.toNat L) =>
        ∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2)
      (allMeasure (Site d.toNat L) (Site d.toNat L)) ∧
      (∫ ω : Site d.toNat L → Label (Site d.toNat L),
        (∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2)
        ∂allMeasure (Site d.toNat L) (Site d.toNat L)) = 1)
    (χ_tor_of : (Site d.toNat L → Label (Site d.toNat L)) → Site d.toNat L → Fin 2 → ℂ)
    (hχ_def : ∀ ω x a, χ_tor_of ω x a = conj (dirVec (ω (cellIdx l v x)).1 a))
    (hSex_int : Integrable (fun ω : Site d.toNat L → Label (Site d.toNat L) =>
        (∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2) *
          ∑ i : Fin nW, HubbardFerro.excessX d n₀ s₀ μ
            (liftTorusBox d L (center i) (Ω ∩ windowBox d L (1 / ε) (side i * ε) (center i)))
            (fun z => χ_tor_of ω (fun j => center i j + (z j : ZMod L)))
            (windowGamma d (stdSign (Site d.toNat L)).sgn (fun X => ampl (cellIdx l v) X ω (f X))
              (χ_tor_of ω) (center i) (η i)
              (liftTorusBox d L (center i) (Ω ∩ windowBox d L (1 / ε) (side i * ε) (center i)))))
      (allMeasure (Site d.toNat L) (Site d.toNat L))) :
    ∃ (mL : ℕ) (pw : Fin mL → ℝ)
      (χ_tor : Fin mL → Site d.toNat L → Fin 2 → ℂ)
      (Γ : Fin mL → (i : Fin nW) →
        let Qi := windowBox d L (1 / ε) (side i * ε) (center i)
        let Ωzi := liftTorusBox d L (center i) (Ω ∩ Qi)
        Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ)
      (B_flip : Fin mL → Finset (Site d.toNat L))
      (ρ_hole : Fin mL → Module.End ℂ (Fock (Site d.toNat L)))
      (nCell : ℕ)
      (cellOf : Site d.toNat L → Fin nCell)
      (cellDir : Fin mL → Fin nCell → Fin 3 → ℝ),
      let Qi := fun i => windowBox d L (1 / ε) (side i * ε) (center i)
      let Ωzi := fun i => liftTorusBox d L (center i) (Ω ∩ Qi i)
      let χ := fun ω i (z : Fin d.toNat → ℤ) => χ_tor ω (fun j => center i j + (z j : ZMod L))
      (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
      (∀ ω x, ∑ a : Fin 2, ‖χ_tor ω x a‖ ^ 2 = 1) ∧
      (∀ ω i, IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
      (∀ ω i, VanishesOn (liftTorusBox d L (center i) (B_flip ω ∩ Ω ∩ Qi i)) (Γ ω i)) ∧
      (∀ ω, (ρ_hole ω).IsPositive ∧ LinearMap.trace ℂ _ (ρ_hole ω) = 1 ∧
        LinearMap.range (ρ_hole ω) ≤ electronSector (Site d.toNat L) h) ∧
      (∀ X : Finset (Site d.toNat L),
        holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X =
          ∑ ω, pw ω * basisProb (ρ_hole ω) X) ∧
      (∀ ω (i : Fin nW) (p q : ↥(Ωzi i) × Fin 2),
        let xp : Site d.toNat L := fun j => center i j + (p.1.1 j : ZMod L)
        let xq : Site d.toNat L := fun j => center i j + (q.1.1 j : ZMod L)
        Γ ω i p q =
          (η i xp : ℂ) * χ_tor ω xp p.2 *
            LinearMap.trace ℂ (Fock (Site d.toNat L))
              (create xq * annihilate xp * ρ_hole ω) *
            (η i xq : ℂ) * conj (χ_tor ω xq q.2)) ∧
      (∀ ω c, ∑ a : Fin 3, (cellDir ω c a) ^ 2 = 1) ∧
      (∀ ω x, cellDir ω (cellOf x) = blochVec (χ_tor ω x)) ∧
      (∀ c (x y : Site d.toNat L), cellOf x = c → cellOf y = c →
        (torusMaxDist x y : ℝ) ≤ ξ_diam / ε) ∧
      (∀ ω (X : Finset (Site d.toNat L)), basisProb (ρ_hole ω) X ≠ 0 →
        ∀ c : Fin nCell,
          2 * ((Finset.univ.filter fun x => cellOf x = c ∧ x ∈ B_flip ω).card) ≤
            (Finset.univ.filter fun x => cellOf x = c ∧ x ∉ X).card) ∧
      (∀ (X : Finset (Site d.toNat L)) (I_W : Finset (Fin nCell)),
        let Dc := fun c => Finset.univ.filter fun x : Site d.toNat L => cellOf x = c
        let W_inner := I_W.biUnion Dc
        (∑ ω, pw ω * basisProb (ρ_hole ω) X *
          (∑ a : Fin 3,
            (∑ c ∈ I_W,
              ((((Dc c \ X).card : ℝ) / 2 -
                ((Dc c ∩ B_flip ω).card : ℝ) + 1) *
                cellDir ω c a)) ^ 2)) -
          (∑ c ∈ I_W, (((Dc c \ X).card : ℝ) / 2 + 1) ^ 2) *
            holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X ≤
        stateExpect (holeSetProj X * boxSpinSq W_inner * holeSetProj X)
          (HubbardCoexistence.Phys.pureOp ψ)) ∧
      ∑ ω, pw ω * ∑ i, HubbardFerro.excessX d n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) =
        ∫ ω : Site d.toNat L → Label (Site d.toNat L),
          (∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2) *
            ∑ i : Fin nW, HubbardFerro.excessX d n₀ s₀ μ (Ωzi i)
              (fun z => χ_tor_of ω (fun j => center i j + (z j : ZMod L)))
              (windowGamma d (stdSign (Site d.toNat L)).sgn (fun X => ampl (cellIdx l v) X ω (f X))
                (χ_tor_of ω) (center i) (η i) (Ωzi i))
          ∂allMeasure (Site d.toNat L) (Site d.toNat L) := by
  classical
  let V := Site d.toNat L
  let sg := (stdSign V).sgn
  have hsg : IsSignRule sg := signRule_isSignRule _
  let cell : V → V := cellIdx l v
  let Qi := fun i => windowBox d L (1 / ε) (side i * ε) (center i)
  let Ωzi := fun i => liftTorusBox d L (center i) (Ω ∩ Qi i)
  let F_of (ω : V → Label V) (X : Finset V) : ℂ := ampl cell X ω (f X)
  let S_of (ω : V → Label V) : ℝ := ∑ X : Finset V, ‖F_of ω X‖ ^ 2
  let χ_of (ω : V → Label V) (i : Fin nW) (z : Fin d.toNat → ℤ) : Fin 2 → ℂ :=
    χ_tor_of ω (fun j => center i j + (z j : ZMod L))
  let Γ_of (ω : V → Label V) (i : Fin nW) :=
    windowGamma d sg (F_of ω) (χ_tor_of ω) (center i) (η i) (Ωzi i)
  let B_flip_of (ω : V → Label V) : Finset V := Finset.univ.filter fun x : V => x ∈ (ω (cell x)).2
  let Dc_site (c : V) : Finset V := Finset.univ.filter fun x : V => cell x = c
  have hS0 : ∀ ω, 0 ≤ S_of ω := fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_meas : Measurable S_of := Finset.measurable_sum _ fun X _ =>
    ((measurable_ampl_and_bound cell X (f X)).1.norm).pow_const 2
  have hS_zero_F : ∀ ω X, S_of ω = 0 → F_of ω X = 0 := fun ω X h0 => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun Y _ => sq_nonneg ‖F_of ω Y‖).mp h0 X (Finset.mem_univ X)
    simpa using this
  let I := Unit ⊕ Finset V ⊕ (Finset V × Finset V)
  let g : I → (V → Label V) → ℝ := fun j ω =>
    match j with
    | Sum.inl () => ∑ i : Fin nW, HubbardFerro.excessX d n₀ s₀ μ (Ωzi i) (χ_of ω i) (Γ_of ω i)
    | Sum.inr (Sum.inl X) => if S_of ω = 0 then 0 else ‖F_of ω X‖ ^ 2 / S_of ω
    | Sum.inr (Sum.inr (X, I_site)) =>
        if S_of ω = 0 then 0 else
          (‖F_of ω X‖ ^ 2 / S_of ω) *
            (∑ a : Fin 3,
              (∑ c ∈ I_site,
                ((((Dc_site c \ X).card : ℝ) / 2 - ((Dc_site c ∩ B_flip_of ω).card : ℝ) + 1) *
                  nvec (dirVec (ω c).1) a)) ^ 2)
  have hSg_prob : ∀ X ω, S_of ω * g (Sum.inr (Sum.inl X)) ω = ‖F_of ω X‖ ^ 2 := fun X ω => by
    dsimp only [g]
    by_cases h0 : S_of ω = 0
    · rw [ite_eq_left h0, mul_zero, hS_zero_F ω X h0, norm_zero, zero_pow two_ne_zero]
    · rw [ite_eq_right h0, mul_div_cancel₀ _ h0]
  have hSg_spin : ∀ X I_site ω,
      S_of ω * g (Sum.inr (Sum.inr (X, I_site))) ω =
        ‖F_of ω X‖ ^ 2 *
          (∑ a : Fin 3,
            (∑ c ∈ I_site,
              ((((Dc_site c \ X).card : ℝ) / 2 - ((Dc_site c ∩ B_flip_of ω).card : ℝ) + 1) *
                nvec (dirVec (ω c).1) a)) ^ 2) := fun X I_site ω => by
    dsimp only [g]
    by_cases h0 : S_of ω = 0
    · rw [ite_eq_left h0, mul_zero, hS_zero_F ω X h0, norm_zero, zero_pow two_ne_zero, zero_mul]
    · rw [ite_eq_right h0, ← mul_assoc, mul_div_cancel₀ _ h0]
  have hg_int : ∀ j : I, Integrable (fun ω => S_of ω * g j ω) (allMeasure V V) := by
    rintro (⟨⟩ | X | ⟨X, I_site⟩)
    · exact hSex_int
    · simp_rw [hSg_prob X]
      exact (integral_ampl cell X (f X) (hf_dummy X)).1
    · simp_rw [hSg_spin X I_site]
      exact cell_spinSq_integrand_integrable cell X I_site (f X)
  obtain ⟨mL, pw, ωs, hpw0, hpw1, hSpos, hmatch⟩ :=
    fin_dim_realize_density (allMeasure V V) hS0 hS_meas hS_int.1 hS_int.2 g hg_int
  let nCell : ℕ := Fintype.card V
  let eCell : V ≃ Fin nCell := Fintype.equivFin V
  let cellOf : V → Fin nCell := fun x => eCell (cell x)
  let χ_tor : Fin mL → V → Fin 2 → ℂ := fun r => χ_tor_of (ωs r)
  let Γ : Fin mL → (i : Fin nW) → Matrix (↥(Ωzi i) × Fin 2) (↥(Ωzi i) × Fin 2) ℂ :=
    fun r i => Γ_of (ωs r) i
  let B_flip : Fin mL → Finset V := fun r => B_flip_of (ωs r)
  let φ_hole : Fin mL → Fock V := fun r =>
    WithLp.toLp 2 (fun X : Finset V => ((Real.sqrt (S_of (ωs r)))⁻¹ : ℂ) * F_of (ωs r) X)
  let ρ_hole : Fin mL → Module.End ℂ (Fock V) := fun r =>
    HubbardCoexistence.Phys.pureOp (φ_hole r)
  let cellDir : Fin mL → Fin nCell → Fin 3 → ℝ := fun r c =>
    blochVec (fun a => conj (dirVec (ωs r (eCell.symm c)).1 a))
  have hχ_norm : ∀ r x, ∑ a : Fin 2, ‖χ_tor r x a‖ ^ 2 = 1 := fun r x => by
    have h1 := dirVec_norm_sq_sum (ωs r (cell x)).1
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [χ_tor]; rw [hχ_def, Complex.norm_conj]
  have hφ_norm1 : ∀ r, ‖φ_hole r‖ = 1 := fun r => by
    have hsq : ‖φ_hole r‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ X : Finset V, ‖φ_hole r X‖ ^ 2 = (S_of (ωs r))⁻¹ * ‖F_of (ωs r) X‖ ^ 2 := fun X => by
        change ‖((Real.sqrt (S_of (ωs r)))⁻¹ : ℂ) * F_of (ωs r) X‖ ^ 2 = _
        rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
          Real.sq_sqrt (hSpos r).le]
      simp_rw [hterm, ← Finset.mul_sum]
      exact inv_mul_cancel₀ (hSpos r).ne'
    nlinarith [norm_nonneg (φ_hole r)]
  have hbp_eq : ∀ r X, basisProb (ρ_hole r) X = ‖F_of (ωs r) X‖ ^ 2 / S_of (ωs r) := fun r X => by
    dsimp only [ρ_hole]
    rw [basisProb_pureOp]
    change ‖((Real.sqrt (S_of (ωs r)))⁻¹ : ℂ) * F_of (ωs r) X‖ ^ 2 = _
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt (hSpos r).le, div_eq_inv_mul]
  refine ⟨mL, pw, χ_tor, Γ, B_flip, ρ_hole, nCell, cellOf, cellDir,
    hpw0, hpw1, hχ_norm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsAdmissibleGamma`
    intro r i
    exact (windowGamma_props d hε (hside i).1 (hside i).2 sg hsg (F_of (ωs r))
      (χ_tor r) (hχ_norm r) Ω (center i) (η i) (hη01 i) (hηsupp i)).1
  · -- `VanishesOn` on `liftTorusBox (B_flip r ∩ Ω ∩ Qi i)`
    intro r i p hp q a b
    rcases Finset.mem_image.mp hp with ⟨y, hy, hp_eq⟩
    have hyB : y ∈ B_flip r := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1
    have hxp : (fun j => center i j + (p.1 j : ZMod L)) = y := by
      funext j
      have hj := congrFun hp_eq j
      rw [← hj, torusCoord_cast_self]
      ring
    have hxp_mem : (fun j => center i j + (p.1 j : ZMod L)) ∈ (ωs r (cell (fun j => center i j + (p.1 j : ZMod L)))).2 := by
      rw [hxp]
      exact (Finset.mem_filter.mp hyB).2
    have hamp0 : ∀ Y : Finset V, amp sg (F_of (ωs r)) Y (fun j => center i j + (p.1 j : ZMod L)) = 0 := fun Y => by
      set xp : V := fun j => center i j + (p.1 j : ZMod L)
      unfold amp
      by_cases hxpY : xp ∈ Y
      · exact ite_eq_left hxpY
      · rw [ite_eq_right hxpY]
        have hF0 : F_of (ωs r) (insert xp Y) = 0 := by
          dsimp only [F_of, ampl]
          refine Finset.sum_eq_zero fun σ _ => ?_
          have hbad : ¬(ωs r (cell xp)).2 ⊆ cellSites cell (insert xp Y) (cell xp) := by
            intro hsub
            exact (Finset.mem_filter.mp (hsub hxp_mem)).2.2 (Finset.mem_insert_self xp Y)
          have hprod0 : (∏ k : V, cellVec (cellSites cell (insert xp Y) k) (ωs r k) σ) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (cell xp)) (by simp [cellVec, hbad])
          rw [hprod0, map_zero, zero_mul]
        rw [hF0, smul_zero]
    have hraw0 : windowGammaRaw d sg (F_of (ωs r)) (χ_tor r) (center i) (η i) (Ωzi i) (p, a) (q, b) = 0 := by
      unfold windowGammaRaw
      simp only [Matrix.of_apply]
      exact Finset.sum_eq_zero fun Y _ => by rw [hamp0 Y]; simp
    change windowGamma d sg (F_of (ωs r)) (χ_tor r) (center i) (η i) (Ωzi i) (p, a) (q, b) = 0
    unfold windowGamma
    rw [ite_eq_right (hSpos r).ne', Matrix.smul_apply, hraw0, smul_zero]
  · -- `ρ_hole r` is a valid `h`-hole state
    intro r
    refine ⟨pureOp_isPositive (φ_hole r), pureOp_trace (hφ_norm1 r), pureOp_range_le ?_⟩
    intro X hX
    change ((Real.sqrt (S_of (ωs r)))⁻¹ : ℂ) * ampl (cellIdx l v) X (ωs r) (f X) = 0
    rw [hF_supp (ωs r) X hX, mul_zero]
  · -- `holeSetProb (pureOp ψ) X = ∑ r, pw r * basisProb (ρ_hole r) X`
    intro X
    have h1 := hmatch (Sum.inr (Sum.inl X))
    have hlhs : ∑ r : Fin mL, pw r * g (Sum.inr (Sum.inl X)) (ωs r) =
        ∑ r : Fin mL, pw r * basisProb (ρ_hole r) X := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [g]
      rw [ite_eq_right (hSpos r).ne', hbp_eq r X]
    rw [hlhs] at h1
    simp_rw [hSg_prob X] at h1
    rw [h1, (integral_ampl cell X (f X) (hf_dummy X)).2, hsqn_hole X]
  · -- Exact `Γ r i p q` formula via `trace_create_annihilate_pureOp`
    intro r i p q
    set xp : V := fun j => center i j + (p.1.1 j : ZMod L)
    set xq : V := fun j => center i j + (q.1.1 j : ZMod L)
    dsimp only [ρ_hole]
    rw [trace_create_annihilate_pureOp (φ_hole r) xp xq]
    have hamp_scale : ∀ (Y : Finset V) (x : V),
        amp sg (fun X => φ_hole r X) Y x =
          ((Real.sqrt (S_of (ωs r)))⁻¹ : ℂ) * amp sg (F_of (ωs r)) Y x := fun Y x => by
      unfold amp
      split_ifs with hx
      · simp
      · change ((∏ z ∈ Y, sg z x : ℝ) : ℂ) * (((Real.sqrt (S_of (ωs r)))⁻¹ : ℂ) * F_of (ωs r) (insert x Y)) =
          ((Real.sqrt (S_of (ωs r)))⁻¹ : ℂ) * (((∏ z ∈ Y, sg z x : ℝ) : ℂ) * F_of (ωs r) (insert x Y))
        ring
    change windowGamma d sg (F_of (ωs r)) (χ_tor r) (center i) (η i) (Ωzi i) p q = _
    unfold windowGamma windowGammaRaw
    rw [ite_eq_right (hSpos r).ne']
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    have hinv_eq : (((S_of (ωs r))⁻¹ : ℝ) : ℂ) =
        ((Real.sqrt (S_of (ωs r)))⁻¹ : ℂ) * star ((Real.sqrt (S_of (ωs r)))⁻¹ : ℂ) := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hSpos r).le, Complex.ofReal_inv]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [hamp_scale Y xp, hamp_scale Y xq, star_mul', star_mul', star_mul',
      Complex.star_def, Complex.conj_ofReal, hinv_eq]
    simp only [Complex.star_def]
    ring
  · -- `∑ a, (cellDir r c a)^2 = 1`
    intro r c
    exact blochVec_conj_norm_sq (ωs r (eCell.symm c)).1
  · -- `cellDir r (cellOf x) = blochVec (χ_tor r x)`
    intro r x
    have hfun : χ_tor r x = fun a => conj (dirVec (ωs r (cell x)).1 a) := funext fun a => hχ_def (ωs r) x a
    rw [hfun]
    simp [cellDir, cellOf]
  · -- Cell diameter `torusMaxDist x y ≤ ξ_diam / ε`
    intro c x y hx hy
    have hcell_eq : cell x = cell y := eCell.injective (hx.trans hy.symm)
    have hnat : torusMaxDist x y ≤ 2 * l := torusMaxDist_le_of_cellIdx_eq hl1 hlL v x y hcell_eq
    have hreal : (torusMaxDist x y : ℝ) ≤ 2 * (l : ℝ) := by exact_mod_cast hnat
    exact hreal.trans h2l
  · -- Flipped-site count `2 * |cell c ∩ B_flip| ≤ |cell c \ X|` when `basisProb ≠ 0`
    intro r X hne c
    have hFne : F_of (ωs r) X ≠ 0 := by
      intro h0
      apply hne
      rw [hbp_eq r X, h0, norm_zero, zero_pow two_ne_zero, zero_div]
    obtain ⟨_, h2card, hDc_inter⟩ := ampl_ne_zero_cell_props cell X (ωs r) (f X) hFne (eCell.symm c)
    have hset1 : (Finset.univ.filter fun x : V => cellOf x = c ∧ x ∈ B_flip r) =
        Dc_site (eCell.symm c) ∩ B_flip r := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and, Dc_site, cellOf,
        Equiv.apply_eq_iff_eq_symm_apply]
    have hset2 : (Finset.univ.filter fun x : V => cellOf x = c ∧ x ∉ X) =
        Dc_site (eCell.symm c) \ X := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Dc_site, cellOf,
        Equiv.apply_eq_iff_eq_symm_apply]
    rw [hset1, hset2, hDc_inter]
    exact h2card
  · -- Spin-square lower bound for every `(X, I_W)`!
    intro X I_W
    dsimp only
    let Dc := fun c : Fin nCell => Finset.univ.filter fun x : V => cellOf x = c
    let W_inner := I_W.biUnion Dc
    let I_site : Finset V := I_W.map eCell.symm.toEmbedding
    change (∑ r : Fin mL, pw r * basisProb (ρ_hole r) X *
          (∑ a : Fin 3,
            (∑ c ∈ I_W,
              ((((Dc c \ X).card : ℝ) / 2 - ((Dc c ∩ B_flip r).card : ℝ) + 1) *
                cellDir r c a)) ^ 2)) -
        (∑ c ∈ I_W, (((Dc c \ X).card : ℝ) / 2 + 1) ^ 2) *
          holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X ≤
      stateExpect (holeSetProj X * boxSpinSq W_inner * holeSetProj X)
        (HubbardCoexistence.Phys.pureOp ψ)
    have hDc_eq : ∀ c : Fin nCell, Dc c = Dc_site (eCell.symm c) := fun c => by
      ext x
      simp only [Dc, Dc_site, Finset.mem_filter, Finset.mem_univ, true_and, cellOf,
        Equiv.apply_eq_iff_eq_symm_apply]
    have hW_eq : W_inner = I_site.biUnion Dc_site := by
      ext x
      simp only [W_inner, I_site, Finset.mem_biUnion, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨c, hc, hx⟩
        exact ⟨eCell.symm c, ⟨c, hc, rfl⟩, hDc_eq c ▸ hx⟩
      · rintro ⟨c', ⟨c, hc, rfl⟩, hx⟩
        exact ⟨c, hc, (hDc_eq c).symm ▸ hx⟩
    have hsum_spin_eq :
        (∑ r : Fin mL, pw r * basisProb (ρ_hole r) X *
          (∑ a : Fin 3,
            (∑ c ∈ I_W,
              ((((Dc c \ X).card : ℝ) / 2 - ((Dc c ∩ B_flip r).card : ℝ) + 1) *
                cellDir r c a)) ^ 2)) =
        ∑ r : Fin mL, pw r * g (Sum.inr (Sum.inr (X, I_site))) (ωs r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [g]
      rw [ite_eq_right (hSpos r).ne', hbp_eq r X, mul_assoc]
      congr 1; congr 1
      rw [sum_blochVec_conj_sq_eq I_W
        (fun c => ((Dc c \ X).card : ℝ) / 2 - ((Dc c ∩ B_flip r).card : ℝ) + 1)
        (fun c => dirVec (ωs r (eCell.symm c)).1)]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hDc_eq c]; rfl
    have hsum_diag_eq :
        ∑ c ∈ I_W, (((Dc c \ X).card : ℝ) / 2 + 1) ^ 2 =
        ∑ c' ∈ I_site, (((Finset.univ.filter fun x : V => cell x = c' ∧ x ∉ X).card : ℝ) / 2 + 1) ^ 2 := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hcard : Dc c \ X = Finset.univ.filter fun x : V => cell x = eCell.symm c ∧ x ∉ X := by
        rw [hDc_eq c]; ext x; simp [Dc_site]
      rw [hcard]; rfl
    rw [hsum_spin_eq, hmatch (Sum.inr (Sum.inr (X, I_site)))]
    simp_rw [hSg_spin X I_site]
    let D_cell (c : V) : Finset V := Finset.univ.filter fun x : V => cell x = c ∧ x ∉ X
    have hD_eq : ∀ c, D_cell c = Dc_site c \ X := fun c => by ext x; simp [D_cell, Dc_site]
    have hint_pt : ∀ ω : V → Label V,
        ‖F_of ω X‖ ^ 2 *
          (∑ a : Fin 3,
            (∑ c ∈ I_site,
              ((((Dc_site c \ X).card : ℝ) / 2 - ((Dc_site c ∩ B_flip_of ω).card : ℝ) + 1) *
                nvec (dirVec (ω c).1) a)) ^ 2) =
        ‖∑ σ : Cfg V, (∏ k : V, conj (cellVec (D_cell k) (ω k) σ)) * f X σ‖ ^ 2 *
          (∑ a : Fin 3,
            (∑ c ∈ I_site,
              ((((D_cell c).card - 2 * (ω c).2.card : ℕ) : ℝ) / 2 + 1) *
                nvec (dirVec (ω c).1) a) ^ 2) := fun ω => by
      have hF_eq : F_of ω X = ∑ σ : Cfg V, (∏ k : V, conj (cellVec (D_cell k) (ω k) σ)) * f X σ := by
        have hcs : ∀ k : V, HubbardDoping.Body.cellSites cell X k = D_cell k := fun k => by
          ext x; simp [HubbardDoping.Body.cellSites, D_cell, and_comm]
        dsimp only [F_of, ampl]
        simp_rw [map_prod, hcs]
      rw [← hF_eq]
      by_cases hF0 : F_of ω X = 0
      · simp [hF0]
      · congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        obtain ⟨_, h2card, hDc_inter⟩ := ampl_ne_zero_cell_props cell X ω (f X) hF0 c
        rw [hD_eq c, hDc_inter, Nat.cast_sub h2card, Nat.cast_mul, Nat.cast_ofNat]
        ring
    simp_rw [hint_pt]
    rw [hsum_diag_eq, ← hsqn_hole X, hW_eq, ← hspinSq X I_site]
    exact HubbardFerro.Spins.cell_sum_spinSq_lower cell X I_site (f X) (hf_dummy X)
  · -- Exact match of excess integral
    exact hmatch (Sum.inl ())

/-! ## Section 2: Rich pure-state retained-excess bounds in 2D and 3D -/

set_option maxHeartbeats 1200000 in
/-- Pure-state retained-excess lower bound for `d = 2`, given a fixed window cover. -/
private lemma retained_excess_pure_2d_rich
    (ζ c_min c_max ξ_diam : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hcmin : 0 < c_min) (hcmax : c_min ≤ c_max) (hξd : 0 < ξ_diam) :
    ∃ (n₀ : ℕ) (δ_win : ℝ), 1 ≤ n₀ ∧ 0 < δ_win ∧ δ_win ≤ ζ ∧
      ∀ (η_max C_box : ℝ) (μ_max : ℝ → ℝ),
        0 < η_max → 0 < C_box → (∀ r, 0 < r → 0 < μ_max r) →
        ∃ η_scale ε₀ C₁ Q₀ : ℝ,
          0 < η_scale ∧ η_scale ≤ η_max ∧
          0 < ε₀ ∧ c_max * ε₀ ^ 2 ≤ μ_max η_scale ∧
          0 < C₁ ∧ 0 < Q₀ ∧
          ∀ (ε μ : ℝ) (L h s₀ nW : ℕ) [NeZero L]
            (ψ : Fock (Site 2 L × Fin 2))
            (Ω : Finset (Site 2 L))
            (center : Fin nW → Site 2 L) (side : Fin nW → ℝ) (η : Fin nW → Site 2 L → ℝ)
            (Q_of : Fin nW → Finset (Site 2 L)),
            (∀ i, Q_of i = windowBox .d2 L (1 / ε) (side i * ε) (center i)) →
            0 < ε → ε ≤ ε₀ → C₁ / ε ≤ (L : ℝ) →
            c_min * ε ^ 2 ≤ μ → μ ≤ c_max * ε ^ 2 →
            1 ≤ s₀ → η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) →
            Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale →
            1 ≤ h → h ≤ torusSites .d2 L →
            ψ ∈ projectedSpace (Site 2 L) →
            ψ ∈ electronSector (Site 2 L × Fin 2) (torusSites .d2 L - h) →
            ‖ψ‖ = 1 →
            (∀ i, 0 < side i ∧ side i ≤ C_box / ε ∧ side i < (L : ℝ) / 2) →
            (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) →
            (∀ x, ∑ i, (η i x) ^ 2 = 1) →
            (∀ i x, η i x ≠ 0 → x ∈ Q_of i) →
            (∀ x y, (torusGraph 2 L).Adj x y → ∑ i, (η i x - η i y) ^ 2 ≤ δ_win * ε ^ 2) →
            (∑ i, ((Ω ∩ Q_of i).card : ℝ)) ≤ (1 + δ_win) * (Ω.card : ℝ) →
            ∃ (mL : ℕ) (pw : Fin mL → ℝ)
              (χ_tor : Fin mL → Site 2 L → Fin 2 → ℂ)
              (Γ : Fin mL → (i : Fin nW) →
                let Ωzi := liftTorusBox .d2 L (center i) (Ω ∩ Q_of i)
                Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ)
              (B_flip : Fin mL → Finset (Site 2 L))
              (ρ_hole : Fin mL → Module.End ℂ (Fock (Site 2 L)))
              (nCell : ℕ)
              (cellOf : Site 2 L → Fin nCell)
              (cellDir : Fin mL → Fin nCell → Fin 3 → ℝ),
              let Ωzi := fun i => liftTorusBox .d2 L (center i) (Ω ∩ Q_of i)
              let χ := fun ω i (z : Fin 2 → ℤ) => χ_tor ω (fun j => center i j + (z j : ZMod L))
              (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
              (∀ ω x, ∑ a : Fin 2, ‖χ_tor ω x a‖ ^ 2 = 1) ∧
              (∀ ω i, IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
              (∀ ω i, VanishesOn (liftTorusBox .d2 L (center i) (B_flip ω ∩ Ω ∩ Q_of i)) (Γ ω i)) ∧
              (∀ ω, (ρ_hole ω).IsPositive ∧ LinearMap.trace ℂ _ (ρ_hole ω) = 1 ∧
                LinearMap.range (ρ_hole ω) ≤ electronSector (Site 2 L) h) ∧
              (∀ X : Finset (Site 2 L),
                holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X =
                  ∑ ω, pw ω * basisProb (ρ_hole ω) X) ∧
              (∀ ω (i : Fin nW) (p q : ↥(Ωzi i) × Fin 2),
                let xp : Site 2 L := fun j => center i j + (p.1.1 j : ZMod L)
                let xq : Site 2 L := fun j => center i j + (q.1.1 j : ZMod L)
                Γ ω i p q =
                  (η i xp : ℂ) * χ_tor ω xp p.2 *
                    LinearMap.trace ℂ (Fock (Site 2 L))
                      (create xq * annihilate xp * ρ_hole ω) *
                    (η i xq : ℂ) * conj (χ_tor ω xq q.2)) ∧
              (∀ ω c, ∑ a : Fin 3, (cellDir ω c a) ^ 2 = 1) ∧
              (∀ ω x, cellDir ω (cellOf x) = blochVec (χ_tor ω x)) ∧
              (∀ c (x y : Site 2 L), cellOf x = c → cellOf y = c →
                (torusMaxDist x y : ℝ) ≤ ξ_diam / ε) ∧
              (∀ ω (X : Finset (Site 2 L)), basisProb (ρ_hole ω) X ≠ 0 →
                ∀ c : Fin nCell,
                  2 * ((Finset.univ.filter fun x => cellOf x = c ∧ x ∈ B_flip ω).card) ≤
                    (Finset.univ.filter fun x => cellOf x = c ∧ x ∉ X).card) ∧
              (∀ (X : Finset (Site 2 L)) (I_W : Finset (Fin nCell)),
                let Dc := fun c => Finset.univ.filter fun x : Site 2 L => cellOf x = c
                let W_inner := I_W.biUnion Dc
                (∑ ω, pw ω * basisProb (ρ_hole ω) X *
                  (∑ a : Fin 3,
                    (∑ c ∈ I_W,
                      ((((Dc c \ X).card : ℝ) / 2 -
                        ((Dc c ∩ B_flip ω).card : ℝ) + 1) *
                        cellDir ω c a)) ^ 2)) -
                  (∑ c ∈ I_W, (((Dc c \ X).card : ℝ) / 2 + 1) ^ 2) *
                    holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X ≤
                stateExpect (holeSetProj X * boxSpinSq W_inner * holeSetProj X)
                  (HubbardCoexistence.Phys.pureOp ψ)) ∧
              let K_op := projectionOp (Site 2 L) * hoppingOp (torusGraph 2 L) *
                projectionOp (Site 2 L) + ((2 * Dim.d2.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
              μ * (h : ℝ) - (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) -
                ζ * ε ^ 2 * (h : ℝ) +
                ∑ ω, pw ω * ∑ i, HubbardFerro.excessX .d2 n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) ≤
              (1 + ζ) * (⟪ψ, K_op ψ⟫_ℂ).re + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
  classical
  obtain ⟨K, hK, hone⟩ := HubbardPlane.one_body
  obtain ⟨C₂, hC₂, hbrack⟩ := HubbardPlane.bracket_average
    (HubbardDoping.loopBound 2 (by norm_num)) (HubbardDoping.twoHoleBound 2 (by norm_num))
  let M₀ : ℝ := max 1 c_max
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hC₂0 : 0 < C₂ := by linarith
  let C_tot : ℝ := 100 * (K + 1) * (C₂ + 1)
  have hC_tot : 1 ≤ C_tot := by dsimp only [C_tot]; nlinarith
  let δ : ℝ := min (ζ / (4 * C_tot)) (min (1 / (10 * K)) (min (1 / (10 * C₂)) (min (1 / 16) c_min)))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδK : δ < 1 / K := by
    have h1 : δ ≤ 1 / (10 * K) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 1 / (10 * K) < 1 / K := by
      rw [div_lt_div_iff₀ (by positivity) hK0]; linarith
    linarith
  have hδC₂ : δ < 1 / C₂ := by
    have h1 : δ ≤ 1 / (10 * C₂) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : 1 / (10 * C₂) < 1 / C₂ := by
      rw [div_lt_div_iff₀ (by positivity) hC₂0]; linarith
    linarith
  have hδ8 : δ < 1 / 8 := by
    have h1 : δ ≤ 1 / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hδ_cmin : δ ≤ c_min :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCtot_δ : C_tot * δ ≤ ζ / 4 := by
    have h1 : δ ≤ ζ / (4 * C_tot) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hδζ : δ ≤ ζ := by
    have : δ ≤ C_tot * δ := le_mul_of_one_le_left hδ.le hC_tot
    linarith
  obtain ⟨n₀, hn₀, hone⟩ := hone δ hδ hδK
  refine ⟨n₀, δ, hn₀, hδ, hδζ, fun η_max C_box μ_max hηmax hCbox hμmax => ?_⟩
  obtain ⟨η_F, hηF, hF⟩ := HubbardFerro.Excess.fermi_rho_and_negE_asymp .d2 n₀ hn₀ hδ
  let η_scale : ℝ := min η_max (min η_F (min 1 (ξ_diam * Real.sqrt c_min / 2)))
  have hηs : 0 < η_scale := lt_min hηmax (lt_min hηF (lt_min one_pos (by positivity)))
  have hηs_max : η_scale ≤ η_max := min_le_left _ _
  have hηs_F : η_scale ≤ η_F := (min_le_right _ _).trans (min_le_left _ _)
  have hηs_1 : η_scale ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηs_diam : η_scale ≤ ξ_diam * Real.sqrt c_min / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hμmax_s : 0 < μ_max η_scale := hμmax η_scale hηs
  obtain ⟨μ_F, hμF, hF⟩ := hF η_scale hηs hηs_F
  let A : ℝ := 4 * ((2 : ℝ) ^ n₀) ^ 2 * M₀ / η_scale ^ 2
  have hA1 : 1 ≤ A := by
    dsimp only [A]
    have h2 : (1 : ℝ) ≤ ((2 : ℝ) ^ n₀) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hη2 : η_scale ^ 2 ≤ 1 := pow_le_one₀ hηs.le hηs_1
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨b, D₁, hb, hD₁, hone⟩ := hone A hA1
  have hD₁0 : 0 < D₁ := by linarith
  let c_s0 : ℝ := η_scale / (2 * Real.sqrt M₀ * (2 : ℝ) ^ n₀)
  have hc_s0 : 0 < c_s0 := by dsimp only [c_s0]; positivity
  let D_br : ℝ := max (2 * D₁) 1
  have hD_br : 1 ≤ D_br := le_max_right _ _
  obtain ⟨κ, ε_br, C_br, hκ, hκδ, hε_br, hC_br, hbrack⟩ :=
    hbrack δ hδ hδC₂ b D_br c_s0 hb hD_br hc_s0
  let t_odd : ℝ := ζ / 4
  have ht_odd : 0 < t_odd := by dsimp only [t_odd]; positivity
  let C_odd : ℝ := Real.sqrt ((1 + 1 / t_odd) * (2 * Real.pi ^ 2) / (ζ / 8)) + 1
  have hC_odd : 0 < C_odd := by dsimp only [C_odd]; positivity
  let Q₀ : ℝ := 8 * (1 + 1 / δ) * A + M₀
  have hQ₀ : 0 < Q₀ := by dsimp only [Q₀]; positivity
  let ε₀ : ℝ := min 1 (min ε_br (min (1 / D₁) (Real.sqrt (min (μ_max η_scale) μ_F / c_max))))
  have hε₀ : 0 < ε₀ := by
    have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
    dsimp only [ε₀]; positivity
  have hε₀_μ : c_max * ε₀ ^ 2 ≤ μ_max η_scale := by
    have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
    have h1 : ε₀ ≤ Real.sqrt (min (μ_max η_scale) μ_F / c_max) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ε₀ ^ 2 ≤ min (μ_max η_scale) μ_F / c_max := by
      have := pow_le_pow_left₀ hε₀.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc c_max * ε₀ ^ 2 ≤ c_max * (min (μ_max η_scale) μ_F / c_max) := mul_le_mul_of_nonneg_left h2 hcmax0.le
      _ = min (μ_max η_scale) μ_F := mul_div_cancel₀ _ hcmax0.ne'
      _ ≤ μ_max η_scale := min_le_left _ _
  let C₁ : ℝ := max (max C_br (D_br + 4)) (max (2 * C_box + 8 + 8 * η_scale / Real.sqrt c_min) C_odd)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hC_br ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨η_scale, ε₀, C₁, Q₀, hηs, hηs_max, hε₀, hε₀_μ, hC₁, hQ₀, ?_⟩
  intro ε μ L h s₀ nW _ ψ Ω center side η Q_of hQ_eq hε hεle hL hμlo hμhi hs₀ hs1 hs2 hh1 hhN hψP hψE hψ1
    hside hη01 hηsq hηsupp hηgrad hΩcov
  have hQ_fun : Q_of = fun i => windowBox .d2 L (1 / ε) (side i * ε) (center i) := funext hQ_eq
  subst hQ_fun
  have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
  have hε_br' : ε ≤ ε_br := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεD₁ : ε ≤ 1 / D₁ := hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμlo
  have hμM : μ ≤ M₀ * ε ^ 2 := hμhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hμ_F' : μ ≤ μ_F := by
    have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
    have h1 : ε ≤ Real.sqrt (min (μ_max η_scale) μ_F / c_max) :=
      hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : ε ^ 2 ≤ min (μ_max η_scale) μ_F / c_max := by
      have := pow_le_pow_left₀ hε.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc μ ≤ c_max * ε ^ 2 := hμhi
      _ ≤ c_max * (min (μ_max η_scale) μ_F / c_max) := mul_le_mul_of_nonneg_left h2 hcmax0.le
      _ = min (μ_max η_scale) μ_F := mul_div_cancel₀ _ hcmax0.ne'
      _ ≤ μ_F := min_le_right _ _
  have hL3 : 3 ≤ L := by
    have h1 : (3 : ℝ) ≤ C₁ := by
      have : D_br + 4 ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    have h2 : (3 : ℝ) ≤ (L : ℝ) := by
      calc (3 : ℝ) ≤ C₁ := h1
        _ ≤ C₁ / ε := le_div_self hC₁.le hε hε1
        _ ≤ (L : ℝ) := hL
    exact_mod_cast h2
  -- Gauge bridge from Fock vector ψ to TJConf amplitude φ and holeVec f
  obtain ⟨φ, hφ_supp, hφ_nsq, hφ_vac, hφ_sqn, hφ_spinSq, hKop_nn, hφ_kin⟩ :=
    gauge_kin_le .d2 L h hL3 hhN ψ hψP hψE hψ1 ht_odd
  let sg := (stdSign (Site 2 L)).sgn
  have hsg : IsSignRule sg := signRule_isSignRule _
  let f : Finset (Site 2 L) → Cfg (Site 2 L) → ℂ := holeVec φ
  have hf_dummy : ∀ X, Dummy X (f X) := holeVec_dummy φ
  have hhole_eq : holeSum sg f = (h : ℝ) := by
    have h1 := sum_vacProb_eq (stdSign (Site 2 L)) φ fun _ => 1
    have h2 := Split.sum_vacProb h hφ_supp
    simp only [one_mul, hφ_nsq, mul_one] at h1 h2
    exact h1.trans h2
  have hkin_eq : kinSum sg f = kin (stdSign (Site 2 L)) (torusGraph 2 L) φ :=
    (kin_eq_kinSum hL3 (stdSign (Site 2 L)) φ).symm
  have hS_int_eq : ∑ X : Finset (Site 2 L), sqn (f X) = 1 :=
    (sum_sqn_holeVec φ).trans hφ_nsq
  have hΩ_vac : ∑ Y : Finset (Site 2 L), ∑ x ∈ Ω, sqn (amp sg f Y x) =
      ∑ x ∈ Ω, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have h1 := sum_vacProb_eq (stdSign (Site 2 L)) φ fun x => if x ∈ Ω then 1 else 0
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun x _ => hφ_vac x
  have hΩc_vac : ∑ Y : Finset (Site 2 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x) =
      ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have h1 := sum_vacProb_eq (stdSign (Site 2 L)) φ fun x => if x ∈ Ωᶜ then 1 else 0
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun x _ => hφ_vac x
  -- Check scale bounds for one_body & bracket_average
  have hD₁ε2 : D₁ * ε ^ 2 ≤ 1 := by
    have h1 : D₁ * ε ≤ 1 := by
      have := (le_div_iff₀ hD₁0).1 hεD₁; linarith
    have h2 : D₁ * ε ^ 2 = (D₁ * ε) * ε := by ring
    nlinarith [mul_le_mul h1 hε1 hε.le zero_le_one]
  have hsA : 1 / (s₀ : ℝ) ^ 2 ≤ A * ε ^ 2 := by
    have h1 : (η_scale / 2) ^ 2 ≤ (Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs1 2
    have h2 : (Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ))) ^ 2 = μ * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hμ0.le, mul_pow]
    have h3 : μ * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) ≤ M₀ * ε ^ 2 * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hμM (by positivity)
    rw [div_le_iff₀ (by positivity)]
    dsimp only [A]
    have h4 : 4 * ((2 : ℝ) ^ n₀) ^ 2 * M₀ / η_scale ^ 2 * ε ^ 2 * (s₀ : ℝ) ^ 2 =
        4 * (M₀ * ε ^ 2 * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2)) / η_scale ^ 2 := by ring
    rw [h4, le_div_iff₀ (by positivity)]
    linarith
  have hc_s0_le : c_s0 / ε ≤ (s₀ : ℝ) := by
    have hsμ : Real.sqrt μ ≤ Real.sqrt M₀ * ε := by
      refine (Real.sqrt_le_sqrt hμM).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hε.le]
    have h1 : η_scale / 2 ≤ Real.sqrt M₀ * ε * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) :=
      hs1.trans (mul_le_mul_of_nonneg_right hsμ (by positivity))
    dsimp only [c_s0]; rw [div_div, div_le_iff₀ (by positivity)]
    linarith [show (s₀ : ℝ) * (2 * Real.sqrt M₀ * (2 : ℝ) ^ n₀ * ε) =
      2 * (Real.sqrt M₀ * ε * ((2 : ℝ) ^ n₀ * (s₀ : ℝ))) by ring]
  have h2n3s0 : ((2 ^ (n₀ + 3) * s₀ : ℕ) : ℝ) ≤ 8 * η_scale / (Real.sqrt c_min * ε) := by
    have hsμ2 : Real.sqrt c_min * ε ≤ Real.sqrt μ := by
      refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt hμlo)
      rw [Real.sqrt_mul hcmin.le, Real.sqrt_sq hε.le]
    rw [le_div_iff₀ (by positivity)]
    have h1 : Real.sqrt c_min * ε * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) ≤ Real.sqrt μ * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) :=
      mul_le_mul_of_nonneg_right hsμ2 (by positivity)
    push_cast
    rw [pow_add]; norm_num
    linarith
  have hL3s0 : 2 ^ (n₀ + 3) * s₀ ≤ L := by
    have h1 : 8 * η_scale / (Real.sqrt c_min * ε) ≤ (L : ℝ) := by
      rw [← div_div]
      have h2 : 8 * η_scale / Real.sqrt c_min ≤ C₁ := by
        have : 2 * C_box + 8 + 8 * η_scale / Real.sqrt c_min ≤ C₁ :=
          (le_max_left _ _).trans (le_max_right _ _)
        linarith
      exact (div_le_div_of_nonneg_right h2 hε.le).trans hL
    exact_mod_cast h2n3s0.trans h1
  have hML_win : ∀ i : Fin nW, 2 * (⌊side i / 2⌋₊ + 1) + 2 ^ n₀ * s₀ ≤ L := by
    intro i
    have hfl : (⌊side i / 2⌋₊ : ℝ) ≤ side i / 2 := Nat.floor_le (by linarith [(hside i).1])
    have h1 : (2 * (⌊side i / 2⌋₊ + 1) : ℝ) ≤ C_box / ε + 2 := by
      have := (hside i).2.1; linarith
    have h2 : (2 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε]; linarith
    have h3 : ((2 ^ n₀ * s₀ : ℕ) : ℝ) ≤ 8 * η_scale / (Real.sqrt c_min * ε) := by
      have : 2 ^ n₀ * s₀ ≤ 2 ^ (n₀ + 3) * s₀ :=
        Nat.mul_le_mul_right s₀ (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact (Nat.cast_le.mpr this).trans h2n3s0
    have h4 : (2 * (⌊side i / 2⌋₊ + 1) + 2 ^ n₀ * s₀ : ℝ) ≤ C₁ / ε := by
      have h5 : 2 * C_box + 8 + 8 * η_scale / Real.sqrt c_min ≤ C₁ :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h6 := div_le_div_of_nonneg_right h5 hε.le
      rw [add_div, add_div, div_div] at h6
      have : C_box / ε ≤ 2 * C_box / ε := by gcongr; linarith
      push_cast at h3 ⊢; linarith
    exact_mod_cast h4.trans hL
  have hLC_br : C_br / ε ≤ (L : ℝ) :=
    (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hε.le).trans hL
  obtain ⟨l, v, w_b, β₁, hlD, hlL, hls₀, hwl, hw_b, hβ₁, hβ₁s, hIA, hIB, hIC, hEA, hEB, hEC⟩ :=
    hbrack ε L sg f s₀ hε hε_br' hLC_br hc_s0_le hsg hf_dummy
  have hlD₁ : D₁ ≤ (l : ℝ) := (le_trans (by linarith) (le_max_left (2 * D₁) 1)).trans hlD
  have hlL₁ : D₁ * (l : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left (2 * D₁) 1)) (Nat.cast_nonneg l)).trans hlL
  -- Define label-dependent objects on the label space Ξ = T2 L → Label (T2 L)
  let F_of (ω : HubbardPlane.T2 L → Label (HubbardPlane.T2 L)) (X : Finset (HubbardPlane.T2 L)) : ℂ :=
    ampl (cellIdx l v) X ω (f X)
  let S_of (ω : HubbardPlane.T2 L → Label (HubbardPlane.T2 L)) : ℝ :=
    ∑ X : Finset (HubbardPlane.T2 L), ‖F_of ω X‖ ^ 2
  let χ_of (ω : HubbardPlane.T2 L → Label (HubbardPlane.T2 L)) (i : Fin nW) (z : Fin Dim.d2.toNat → ℤ) : Fin 2 → ℂ :=
    HubbardPlane.cbar l v ω (fun j => center i j + (z j : ZMod L))
  let Γ_of (ω : HubbardPlane.T2 L → Label (HubbardPlane.T2 L)) (i : Fin nW) :=
    windowGamma .d2 sg (F_of ω) (HubbardPlane.cbar l v ω) (center i) (η i)
      (liftTorusBox .d2 L (center i) (Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)))
  let Γ_raw (ω : HubbardPlane.T2 L → Label (HubbardPlane.T2 L)) (i : Fin nW) :=
    windowGammaRaw .d2 sg (F_of ω) (HubbardPlane.cbar l v ω) (center i) (η i)
      (liftTorusBox .d2 L (center i) (Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)))
  have hnegE_le : (∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p) ≤
      (1 + δ) * (fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2)) := by
    have h1 := (abs_le.mp (hF μ s₀ hμ0 hμ_F' hs₀ hs1 hs2).2).2
    linarith
  have hnegE_nn : 0 ≤ ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p :=
    integral_nonneg fun _ => le_max_left _ _
  -- Per-label pointwise properties & inequality
  have hF_supp : ∀ ω X, X.card ≠ h → F_of ω X = 0 := by
    intro ω X hX
    have hset_all : ∀ η : TJConf _, (∀ y, η y = none ↔ y ∈ X) → (holes η).card = X.card :=
      fun η hη => congrArg Finset.card (by ext x; simp [holes, hη])
    have hf0 : f X = 0 := by
      funext σ
      change holeVec φ X σ = 0
      unfold holeVec
      split_ifs with hd
      · refine hφ_supp _ ?_
        dsimp only
        intro hEq
        exact hX ((hset_all _ (fun y => by split_ifs with hy <;> [exact iff_of_true rfl hy; exact iff_of_false (by simp) hy])).symm.trans hEq)
      · rfl
    dsimp only [F_of, ampl]
    simp [hf0]
  have hΓ_all : ∀ ω i,
      (∀ x ∈ liftTorusBox .d2 L (center i) (Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)),
        ∑ a : Fin 2, ‖χ_of ω i x a‖ ^ 2 = 1) ∧
      IsAdmissibleGamma _ (χ_of ω i) (Γ_of ω i) ∧
      ((S_of ω : ℂ) • Γ_of ω i = Γ_raw ω i) ∧
      (S_of ω * (Γ_of ω i).trace.re =
        ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) := by
    intro ω i
    have hp := windowGamma_props .d2 hε (hside i).1 (hside i).2.2 sg hsg (F_of ω)
      (HubbardPlane.cbar l v ω) (cbar_norm_sq_sum_2d l v ω) Ω (center i) (η i)
      (hη01 i) (hηsupp i)
    exact ⟨fun _ _ => cbar_norm_sq_sum_2d l v ω _, hp.1, hp.2.1, hp.2.2.2⟩
  have htr_le_h : ∀ ω, ∑ i : Fin nW, (Γ_of ω i).trace.re ≤ (h : ℝ) := by
    intro ω
    by_cases hS0 : S_of ω = 0
    · have hz : ∀ i : Fin nW, (Γ_of ω i).trace.re = 0 := fun i => by
        change (windowGamma .d2 sg (F_of ω) (HubbardPlane.cbar l v ω) (center i) (η i) _).trace.re = 0
        unfold windowGamma
        have hS0' : (∑ X : Finset (Site Dim.d2.toNat L), ‖F_of ω X‖ ^ 2) = 0 := hS0
        simp only [hS0', ↓reduceIte, Matrix.trace_zero, Complex.zero_re]
      simp [hz]
    · have hSpos : 0 < S_of ω := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS0)
      have hmul : S_of ω * ∑ i : Fin nW, (Γ_of ω i).trace.re =
          ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [Finset.mul_sum]
        simp_rw [fun i => (hΓ_all ω i).2.2.2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, hηsq x, one_mul]
      have hle : S_of ω * ∑ i : Fin nW, (Γ_of ω i).trace.re ≤ S_of ω * (h : ℝ) := by
        rw [hmul, mul_comm (S_of ω) (h : ℝ), ← sum_amp_sq_eq_h_mul sg hsg.1 h (F_of ω) (hF_supp ω)]
        exact Finset.sum_le_sum fun Y _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ω) fun _ _ _ => sq_nonneg _
      exact le_of_mul_le_mul_left hle hSpos
  -- Per-label retained excess inequality
  have hpoint : ∀ ω : HubbardPlane.T2 L → Label (HubbardPlane.T2 L),
      μ * (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) -
        (1 + 3 * δ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * S_of ω +
        S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ≤
      (1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
        (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
        (1 + δ) * D₁ * HubbardPlane.energyC l s₀ v κ sg f ω +
        ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        Q₀ * ε ^ 2 * (∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by
    intro ω
    have hS_ex : ∀ i : Fin nW,
        S_of ω * HubbardFerro.excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
        formQ .d2 (thetaVal .d2) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i) -
          μ * (∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
          S_of ω * (((Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)).card : ℝ) *
            ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p) := by
      intro i
      have hcard_i : ((liftTorusBox .d2 L (center i) (Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i))).card : ℝ) =
          ((Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)).card : ℝ) :=
        Nat.cast_inj.mpr (liftTorusBox_props .d2 hε (hside i).1 (hside i).2.2 (center i) Ω).2.2.2.2.2
      unfold HubbardFerro.excessX
      rw [mul_add, mul_sub, ← formQ_smul_real, (hΓ_all ω i).2.2.1, mul_left_comm (S_of ω) μ,
        (hΓ_all ω i).2.2.2, hcard_i]
    have hsum_ex :
        μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) -
          (1 + 3 * δ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * S_of ω +
          S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ≤
        ∑ i : Fin nW, ∑ Y : Finset (HubbardPlane.T2 L),
          HubbardPlane.torQbar δ n₀ s₀ (HubbardPlane.cbar l v ω)
            (fun x => (η i x : ℂ) • if x ∈ Ω then fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x else 0) := by
      have hS_sum : S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
          (∑ i : Fin nW, formQ .d2 (thetaVal .d2) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i)) -
          μ * (∑ i : Fin nW, ∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
          S_of ω * ((∑ i : Fin nW, ((Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)).card : ℝ)) *
            ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p) := by
        rw [Finset.mul_sum]
        simp_rw [hS_ex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hS_sum]
      have htr_tot : ∑ i : Fin nW, ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω,
          η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2 =
          ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, hηsq x, one_mul]
      rw [htr_tot]
      have hvol_le : S_of ω * ((∑ i : Fin nW,
            ((Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)).card : ℝ)) *
            ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p) ≤
          (1 + 3 * δ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * S_of ω := by
        have hSnn : 0 ≤ S_of ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hL1nn : 0 ≤ fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) := by
          unfold fermiL1 unitBallVol Dim.toReal; positivity
        have h1 : (∑ i : Fin nW, ((Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)).card : ℝ)) *
            ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p ≤
            ((1 + δ) * (Ω.card : ℝ)) * ((1 + δ) * (fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2))) :=
          mul_le_mul hΩcov hnegE_le hnegE_nn (by positivity)
        have h2 : (1 + δ) * (1 + δ) ≤ 1 + 3 * δ := by nlinarith only [hδ, hδ1]
        have h3 := mul_le_mul_of_nonneg_left h1 hSnn
        have h4 : S_of ω * (((1 + δ) * (Ω.card : ℝ)) *
            ((1 + δ) * (fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2)))) ≤
            (1 + 3 * δ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * S_of ω := by
          have : S_of ω * (((1 + δ) * (Ω.card : ℝ)) *
              ((1 + δ) * (fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2)))) =
              (1 + δ) * (1 + δ) * (fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * S_of ω) := by
            ring
          rw [this]
          have hnn_rhs : 0 ≤ fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * S_of ω :=
            mul_nonneg (mul_nonneg hL1nn (Nat.cast_nonneg _)) hSnn
          have := mul_le_mul_of_nonneg_right h2 hnn_rhs
          linarith only [this]
        exact h3.trans h4
      have hform_le : ∑ i : Fin nW, formQ .d2 (thetaVal .d2) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i) ≤
          ∑ i : Fin nW, ∑ Y : Finset (HubbardPlane.T2 L),
            HubbardPlane.torQbar δ n₀ s₀ (HubbardPlane.cbar l v ω)
              (fun x => (η i x : ℂ) • if x ∈ Ω then fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x else 0) :=
        Finset.sum_le_sum fun i _ => formQ_windowGammaRaw_le_d2 hδ hδ8 hε (hside i).1 (hside i).2.2
          n₀ s₀ sg (F_of ω) (HubbardPlane.cbar l v ω) (cbar_norm_sq_sum_2d l v ω) Ω (center i)
          (η i) (hηsupp i) (hML_win i)
      linarith
    -- IMS bound over windows
    have hIMS : ∑ i : Fin nW, ∑ Y : Finset (HubbardPlane.T2 L),
          HubbardPlane.torQbar δ n₀ s₀ (HubbardPlane.cbar l v ω)
            (fun x => (η i x : ℂ) • if x ∈ Ω then fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x else 0) ≤
        (∑ Y : Finset (HubbardPlane.T2 L), HubbardPlane.torQbar δ n₀ s₀ (HubbardPlane.cbar l v ω)
          (fun x => if x ∈ Ω then fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x else 0)) +
        2 * δ * ε ^ 2 * ∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun Y _ => ?_
      let GY : HubbardPlane.T2 L → Fin 2 → ℂ := fun x =>
        if x ∈ Ω then fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x else 0
      have hsqGY : ∑ x, HubbardTexture.sq2 (GY x) ≤ ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        dsimp only [GY]; split_ifs
        · simp only [HubbardTexture.sq2, norm_mul, mul_pow, ← Finset.sum_mul,
            cbar_norm_sq_sum_2d, one_mul, le_rfl]
        · simp [HubbardTexture.sq2]
      have hstep_adj : ∀ (x : HubbardPlane.T2 L) (a : Fin 2),
          ∑ i : Fin nW, (η i (x + Pi.single a (1 : ZMod L)) - η i x) ^ 2 ≤ δ * ε ^ 2 := by
        intro x a
        have h1ne0 : (1 : ZMod L) ≠ 0 := by
          intro h1
          have := (ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h1)
          have := Nat.le_of_dvd one_pos this; omega
        have hadj : (torusGraph 2 L).Adj x (x + Pi.single a (1 : ZMod L)) := by
          refine ⟨?_, a, Or.inl rfl⟩
          intro heq
          have := congrFun heq a
          simp [Pi.add_apply, Pi.single_eq_same] at this
          exact h1ne0 this
        simpa only [sub_sq_comm] using hηgrad x _ hadj
      unfold HubbardPlane.torQbar
      rw [Finset.sum_comm]
      have ha_le : ∀ a : Fin 2,
          ∑ i : Fin nW, HubbardPlane.scaleAvg n₀ s₀
            (HubbardPlane.torQ δ (HubbardPlane.cbar l v ω) (fun x => (η i x : ℂ) • GY x) a) ≤
          HubbardPlane.scaleAvg n₀ s₀ (HubbardPlane.torQ δ (HubbardPlane.cbar l v ω) GY a) +
            δ * ε ^ 2 * ∑ x, HubbardTexture.sq2 (GY x) := by
        intro a
        have haff := HubbardPlane.scaleAvg_affine n₀ s₀ hn₀ hs₀
          (HubbardPlane.torQ δ (HubbardPlane.cbar l v ω) GY a) 1 (δ * ε ^ 2 * ∑ x, HubbardTexture.sq2 (GY x))
        rw [one_mul] at haff
        rw [← haff, ← HubbardPlane.scaleAvg_sum]
        refine HubbardPlane.scaleAvg_mono n₀ s₀ fun s hs _ => ?_
        rw [one_mul]
        exact window_ims_2d δ (HubbardPlane.cbar l v ω) GY
          (fun x => unit_ip_of_sum_norm_sq (cbar_norm_sq_sum_2d l v ω x))
          η hηsq hstep_adj a s (hs₀.trans hs)
      refine (Finset.sum_le_sum fun a _ => ha_le a).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have := mul_le_mul_of_nonneg_left hsqGY (by positivity : 0 ≤ 2 * δ * ε ^ 2)
      linarith
    -- Cutoff 1_Ω → all of Λ via torQbar_add_le
    have hcut : ∑ Y : Finset (HubbardPlane.T2 L),
          HubbardPlane.torQbar δ n₀ s₀ (HubbardPlane.cbar l v ω)
            (fun x => if x ∈ Ω then fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x else 0) ≤
        (1 + δ) * (∑ Y : Finset (HubbardPlane.T2 L), HubbardPlane.torQbar δ n₀ s₀ (HubbardPlane.cbar l v ω)
            (fun x a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x)) +
        8 * (1 + 1 / δ) * A * ε ^ 2 * ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun Y _ => ?_
      have h1 := HubbardPlane.torQbar_add_le δ n₀ s₀ hn₀ hs₀ (HubbardPlane.cbar l v ω)
        (fun x a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x)
        (fun x => if x ∈ Ω then 0 else fun a => HubbardPlane.cbar l v ω x a * (-amp sg (F_of ω) Y x))
        (fun x => unit_ip_of_sum_norm_sq (cbar_norm_sq_sum_2d l v ω x)) hδ
      have h2 : (fun x => (fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x) +
          (if x ∈ Ω then 0 else fun a => HubbardPlane.cbar l v ω x a * (-amp sg (F_of ω) Y x))) =
          fun x => if x ∈ Ω then fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x else 0 := by
        funext x a; by_cases hx : x ∈ Ω <;> simp [hx]
      have h3 : ∑ x, HubbardPlane.sq2 (if x ∈ Ω then 0 else fun a => HubbardPlane.cbar l v ω x a * (-amp sg (F_of ω) Y x)) =
          ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ Ω)]
        have e1 : ∑ x ∈ Finset.univ.filter (fun x => x ∈ Ω),
            HubbardPlane.sq2 (if x ∈ Ω then 0 else fun a => HubbardPlane.cbar l v ω x a * (-amp sg (F_of ω) Y x)) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2, HubbardPlane.sq2]
        rw [e1, zero_add]
        refine Finset.sum_congr (by ext x; simp) fun x hx => ?_
        have hx' : x ∉ Ω := by simpa using hx
        rw [ite_eq_right hx']
        simp only [HubbardPlane.sq2, norm_mul, norm_neg, mul_pow, ← Finset.sum_mul,
          cbar_norm_sq_sum_2d, one_mul]
      rw [h2, h3] at h1
      have hDT : (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) ≤ 8 * (1 + 1 / δ) * A * ε ^ 2 := by
        have : 8 / (s₀ : ℝ) ^ 2 = 8 * (1 / (s₀ : ℝ) ^ 2) := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_left hsA (by positivity : 0 ≤ 8 * (1 + 1 / δ))
        linarith
      have htc_nn : 0 ≤ ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have := mul_le_mul_of_nonneg_right hDT htc_nn
      linarith
    -- One-body bound via HubbardPlane.one_body
    have hamp_eq : ∀ Y : Finset (HubbardPlane.T2 L),
        amp sg (F_of ω) Y = amplAt l v Y (amp sg f Y) ω := by
      intro Y; funext x
      unfold amplAt amp
      by_cases hx : x ∈ Y
      · simp [hx, ampl]
      · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
    have hflip_zero : ∀ Y x, HubbardPlane.Flipped l v ω x → amp sg (F_of ω) Y x = 0 := by
      intro Y x hx
      rw [hamp_eq Y]
      unfold amplAt ampl
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hbad : ¬(ω (cellIdx l v x)).2 ⊆
          cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) := by
        intro hsub
        exact (Finset.mem_filter.mp (hsub hx)).2.2 (Finset.mem_insert_self x Y)
      have hz : (∏ i, cellVec (cellSites (cellIdx l v) (insert x Y) i) (ω i) σ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (cellIdx l v x)) (by simp [cellVec, hbad])
      simp [hz]
    have hOB : ∑ Y : Finset (HubbardPlane.T2 L),
          HubbardPlane.torQbar δ n₀ s₀ (HubbardPlane.cbar l v ω)
            (fun x a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x) ≤
        (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
          K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
          K * δ * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
          D₁ * HubbardPlane.energyC l s₀ v κ sg f ω := by
      have hY := fun Y : Finset (HubbardPlane.T2 L) =>
        (hone ε κ w_b β₁ s₀ l L v Y ω (amp sg (F_of ω) Y) (HubbardPlane.nAmp l v Y (amp sg f Y) ω)
          hε hD₁ε2 hs₀ hsA hL3s0 hκ hκδ hlD₁ hlL₁ hls₀ hwl hw_b hβ₁ hβ₁s
          (hflip_zero Y) (HubbardPlane.nAmp_flipped l v Y (amp sg f Y) ω)).2
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun Y _ => hY Y
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      have hA_eq : ∑ Y, (HubbardPlane.freeE l v ω (amp sg (F_of ω) Y) -
          (1 - δ) * HubbardPlane.kap0 * HubbardPlane.dipE b l v Y ω (amp sg (F_of ω) Y) +
          HubbardPlane.alpha0 * HubbardPlane.jumpSum κ l v Y ω (amp sg (F_of ω) Y)
            (HubbardPlane.nAmp l v Y (amp sg f Y) ω)) = HubbardPlane.energyA b l v δ κ sg f ω := by
        unfold HubbardPlane.energyA; exact Finset.sum_congr rfl fun Y _ => by rw [hamp_eq Y]
      have hB_eq : ∑ Y, (w_b * HubbardPlane.weakSum κ l v Y ω (amp sg (F_of ω) Y) +
          β₁ * HubbardPlane.markSum b κ l v Y ω (amp sg (F_of ω) Y)) =
          HubbardPlane.energyB b l v κ w_b β₁ sg f ω := by
        unfold HubbardPlane.energyB; exact Finset.sum_congr rfl fun Y _ => by rw [hamp_eq Y]
      rw [hA_eq] at hsum
      have hsplitB : ∑ Y, (w_b * HubbardPlane.weakSum κ l v Y ω (amp sg (F_of ω) Y) +
          β₁ * HubbardPlane.markSum b κ l v Y ω (amp sg (F_of ω) Y) +
          ε ^ 2 * ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) =
          HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
          ε ^ 2 * ∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hB_eq]
      rw [hsplitB] at hsum
      have hC_eq : ∑ Y, (HubbardPlane.rawSize l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) / ((s₀ : ℝ) * l) +
          HubbardPlane.rawFree l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) +
          HubbardPlane.rawWeak κ l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) / l) =
          HubbardPlane.energyC l s₀ v κ sg f ω := rfl
      rw [hC_eq] at hsum
      linarith
    have hsplitH : ∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 =
        (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun Y _ => (Finset.sum_add_sum_compl Ω _).symm
    have hμTc : μ * ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 ≤
        M₀ * ε ^ 2 * ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hμM (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1δ_OB := mul_le_mul_of_nonneg_left hOB (by positivity : 0 ≤ 1 + δ)
    have h1δ_exp : (1 + δ) * ((1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
          K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
          K * δ * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
          D₁ * HubbardPlane.energyC l s₀ v κ sg f ω) +
        2 * δ * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) =
        (1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
        (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
        (1 + δ) * D₁ * HubbardPlane.energyC l s₀ v κ sg f ω +
        ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) := by ring
    have hQ₀_T : Q₀ * ε ^ 2 * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) =
        8 * (1 + 1 / δ) * A * ε ^ 2 * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        M₀ * ε ^ 2 * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by dsimp only [Q₀]; ring
    have hμ_split : μ * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) =
        μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        μ * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by rw [hsplitH, mul_add]
    linarith only [hsum_ex, hIMS, hcut, h1δ_OB, h1δ_exp, hQ₀_T, hμ_split, hμTc]
  -- Integrate hpoint over ω w.r.t. allMeasure
  have hmass_int : Integrable (fun ω => ∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)
      (allMeasure (HubbardPlane.T2 L) (HubbardPlane.T2 L)) ∧
      (∫ ω, (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) ∂allMeasure _ _) = (h : ℝ) := by
    rw [← hhole_eq]
    unfold holeSum
    have h1 : ∀ Y x, Integrable (fun ω => ‖amp sg (F_of ω) Y x‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖amp sg (F_of ω) Y x‖ ^ 2 ∂allMeasure _ _) = sqn (amp sg f Y x) := by
      intro Y x
      have heq : ∀ ω, amp sg (F_of ω) Y x = ampl (cellIdx l v) (insert x Y) ω (amp sg f Y x) := by
        intro ω; unfold amp
        by_cases hx : x ∈ Y
        · simp [hx, ampl]
        · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [heq]
      refine integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) ?_
      intro σ hσ; unfold amp; by_cases hx : x ∈ Y
      · simp [hx]
      · simp only [ite_eq_right hx, Pi.smul_apply, hf_dummy (insert x Y) σ hσ, smul_zero]
    refine ⟨integrable_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1, ?_⟩
    rw [integral_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finsetSum _ fun x _ => (h1 Y x).1]
    exact Finset.sum_congr rfl fun x _ => (h1 Y x).2
  have hS_int : Integrable S_of (allMeasure (HubbardPlane.T2 L) (HubbardPlane.T2 L)) ∧
      (∫ ω, S_of ω ∂allMeasure _ _) = 1 := by
    rw [← hS_int_eq]
    have h1 : ∀ X, Integrable (fun ω => ‖F_of ω X‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖F_of ω X‖ ^ 2 ∂allMeasure _ _) = sqn (f X) :=
      fun X => integral_ampl (cellIdx l v) X (f X) (hf_dummy X)
    refine ⟨integrable_finsetSum _ fun X _ => (h1 X).1, ?_⟩
    rw [integral_finsetSum _ fun X _ => (h1 X).1]
    exact Finset.sum_congr rfl fun X _ => (h1 X).2
  have hΩ_int : Integrable (fun ω => ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2)
      (allMeasure (HubbardPlane.T2 L) (HubbardPlane.T2 L)) ∧
      (∫ ω, (∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) ∂allMeasure _ _) =
        ∑ x ∈ Ω, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    rw [← hΩ_vac]
    have h1 : ∀ Y x, Integrable (fun ω => ‖amp sg (F_of ω) Y x‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖amp sg (F_of ω) Y x‖ ^ 2 ∂allMeasure _ _) = sqn (amp sg f Y x) := by
      intro Y x
      have heq : ∀ ω, amp sg (F_of ω) Y x = ampl (cellIdx l v) (insert x Y) ω (amp sg f Y x) := by
        intro ω; unfold amp
        by_cases hx : x ∈ Y
        · simp [hx, ampl]
        · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [heq]
      refine integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) ?_
      intro σ hσ; unfold amp; by_cases hx : x ∈ Y
      · simp [hx]
      · simp only [ite_eq_right hx, Pi.smul_apply, hf_dummy (insert x Y) σ hσ, smul_zero]
    refine ⟨integrable_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1, ?_⟩
    rw [integral_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finsetSum _ fun x _ => (h1 Y x).1]
    exact Finset.sum_congr rfl fun x _ => (h1 Y x).2
  have hΩc_int : Integrable (fun ω => ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2)
      (allMeasure (HubbardPlane.T2 L) (HubbardPlane.T2 L)) ∧
      (∫ ω, (∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) ∂allMeasure _ _) =
        ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    rw [← hΩc_vac]
    have h1 : ∀ Y x, Integrable (fun ω => ‖amp sg (F_of ω) Y x‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖amp sg (F_of ω) Y x‖ ^ 2 ∂allMeasure _ _) = sqn (amp sg f Y x) := by
      intro Y x
      have heq : ∀ ω, amp sg (F_of ω) Y x = ampl (cellIdx l v) (insert x Y) ω (amp sg f Y x) := by
        intro ω; unfold amp
        by_cases hx : x ∈ Y
        · simp [hx, ampl]
        · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [heq]
      refine integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) ?_
      intro σ hσ; unfold amp; by_cases hx : x ∈ Y
      · simp [hx]
      · simp only [ite_eq_right hx, Pi.smul_apply, hf_dummy (insert x Y) σ hσ, smul_zero]
    refine ⟨integrable_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1, ?_⟩
    rw [integral_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finsetSum _ fun x _ => (h1 Y x).1]
    exact Finset.sum_congr rfl fun x _ => (h1 Y x).2
  have hSex_int : Integrable (fun ω => S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i))
      (allMeasure (HubbardPlane.T2 L) (HubbardPlane.T2 L)) := by
    have heq : (fun ω => S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i)) =
        fun ω => (∑ i : Fin nW, formQ .d2 (thetaVal .d2) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i)) -
          μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) +
          ((∑ i : Fin nW, ((liftTorusBox .d2 L (center i) (Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i))).card : ℝ)) *
            ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p) * S_of ω := by
      funext ω
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin nW,
          S_of ω * HubbardFerro.excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
          formQ .d2 (thetaVal .d2) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i) -
            μ * (∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
            S_of ω * (((liftTorusBox .d2 L (center i) (Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i))).card : ℝ) *
              ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p) := fun i => by
        unfold HubbardFerro.excessX
        rw [mul_add, mul_sub, ← formQ_smul_real, (hΓ_all ω i).2.2.1, mul_left_comm (S_of ω) μ,
          (hΓ_all ω i).2.2.2]
      have hS_sum : ∑ i : Fin nW, S_of ω * HubbardFerro.excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
          (∑ i : Fin nW, formQ .d2 (thetaVal .d2) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i)) -
          μ * (∑ i : Fin nW, ∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
          S_of ω * ((∑ i : Fin nW, ((liftTorusBox .d2 L (center i) (Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i))).card : ℝ)) *
            ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p) := by
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hS_sum]
      have htr : ∑ i : Fin nW, ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω,
          η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2 =
          ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, hηsq x, one_mul]
      rw [htr]; ring
    rw [heq]
    refine ((integrable_finsetSum _ fun i _ =>
      measurable_formQ_windowGammaRaw .d2 n₀ s₀ (cellIdx l v) sg f (center i) (η i) _).sub
      (hΩ_int.1.const_mul μ)).add (hS_int.1.const_mul _)
  let cV : ℝ := (1 + 3 * δ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ)
  have hI_lhs : (∫ ω, (μ * (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) -
        cV * S_of ω +
        S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i)) ∂allMeasure _ _) =
      μ * (h : ℝ) - cV +
        ∫ ω, S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ∂allMeasure _ _ := by
    have h1 : Integrable (fun ω => μ * ∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)
        (allMeasure _ _) := hmass_int.1.const_mul μ
    have h2 : Integrable (fun ω => cV * S_of ω) (allMeasure _ _) := hS_int.1.const_mul cV
    have h12 : Integrable (fun ω => μ * ∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 - cV * S_of ω)
        (allMeasure _ _) := h1.sub h2
    rw [integral_add h12 hSex_int, integral_sub h1 h2, integral_const_mul, integral_const_mul,
      hmass_int.2, hS_int.2, mul_one]
  have hI_rhs : (∫ ω, ((1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
        (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
        (1 + δ) * D₁ * HubbardPlane.energyC l s₀ v κ sg f ω +
        ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        Q₀ * ε ^ 2 * (∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2)) ∂allMeasure _ _) =
      (1 + δ) * (1 + K * δ) * (∫ ω, HubbardPlane.energyA b l v δ κ sg f ω ∂allMeasure _ _) +
        (1 + δ) * K * δ * (∫ ω, HubbardPlane.energyB b l v κ w_b β₁ sg f ω ∂allMeasure _ _) +
        (1 + δ) * D₁ * (∫ ω, HubbardPlane.energyC l s₀ v κ sg f ω ∂allMeasure _ _) +
        ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 * (h : ℝ) +
        Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have ha : Integrable (fun ω => (1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω) (allMeasure _ _) :=
      hIA.const_mul _
    have hb' : Integrable (fun ω => (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω) (allMeasure _ _) :=
      hIB.const_mul _
    have hc' : Integrable (fun ω => (1 + δ) * D₁ * HubbardPlane.energyC l s₀ v κ sg f ω) (allMeasure _ _) :=
      hIC.const_mul _
    have hd' : Integrable (fun ω => ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 *
        (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)) (allMeasure _ _) :=
      hmass_int.1.const_mul _
    have he' : Integrable (fun ω => Q₀ * ε ^ 2 *
        (∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2)) (allMeasure _ _) :=
      hΩc_int.1.const_mul _
    have hab : Integrable (fun ω => (1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
        (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω) (allMeasure _ _) := ha.add hb'
    have habc : Integrable (fun ω => (1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
        (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
        (1 + δ) * D₁ * HubbardPlane.energyC l s₀ v κ sg f ω) (allMeasure _ _) := hab.add hc'
    have habcd : Integrable (fun ω => (1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
        (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
        (1 + δ) * D₁ * HubbardPlane.energyC l s₀ v κ sg f ω +
        ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)) (allMeasure _ _) := habc.add hd'
    rw [integral_add habcd he', integral_add habc hd', integral_add hab hc', integral_add ha hb',
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hmass_int.2, hΩc_int.2]
  have hint_lhs : Integrable (fun ω =>
      μ * (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) -
        cV * S_of ω +
        S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i))
      (allMeasure (HubbardPlane.T2 L) (HubbardPlane.T2 L)) :=
    ((hmass_int.1.const_mul μ).sub (hS_int.1.const_mul cV)).add hSex_int
  have hint_rhs : Integrable (fun ω =>
      (1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
        (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
        (1 + δ) * D₁ * HubbardPlane.energyC l s₀ v κ sg f ω +
        ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        Q₀ * ε ^ 2 * (∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2))
      (allMeasure (HubbardPlane.T2 L) (HubbardPlane.T2 L)) :=
    ((((hIA.const_mul _).add (hIB.const_mul _)).add (hIC.const_mul _)).add
      (hmass_int.1.const_mul _)).add (hΩc_int.1.const_mul _)
  have hI := integral_mono hint_lhs hint_rhs hpoint
  rw [hI_lhs, hI_rhs] at hI
  -- Apply bracket_average bounds hEA, hEB, hEC
  rw [hkin_eq, hhole_eq] at hEA hEB hEC
  have hK_nn : 0 ≤ kin (stdSign (Site 2 L)) (torusGraph 2 L) φ := by
    rw [← hkin_eq]; unfold kinSum sqn
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR1 : (1 + δ) * (1 + K * δ) * ∫ ω, HubbardPlane.energyA b l v δ κ sg f ω ∂allMeasure _ _ ≤
      (1 + δ) * (1 + K * δ) * ((1 + C₂ * δ) * kin (stdSign (Site 2 L)) (torusGraph 2 L) φ +
        C₂ * δ * ε ^ 2 * (h : ℝ)) :=
    mul_le_mul_of_nonneg_left hEA (by positivity)
  have hR2 : (1 + δ) * K * δ * ∫ ω, HubbardPlane.energyB b l v κ w_b β₁ sg f ω ∂allMeasure _ _ ≤
      (1 + δ) * K * (C₂ * δ * (kin (stdSign (Site 2 L)) (torusGraph 2 L) φ + ε ^ 2 * (h : ℝ))) := by
    have : (1 + δ) * K * δ * ∫ ω, HubbardPlane.energyB b l v κ w_b β₁ sg f ω ∂allMeasure _ _ =
        (1 + δ) * K * (δ * ∫ ω, HubbardPlane.energyB b l v κ w_b β₁ sg f ω ∂allMeasure _ _) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hEB (by positivity)
  have hR3 : (1 + δ) * D₁ * ∫ ω, HubbardPlane.energyC l s₀ v κ sg f ω ∂allMeasure _ _ ≤
      (1 + δ) * (C₂ * δ * (kin (stdSign (Site 2 L)) (torusGraph 2 L) φ + ε ^ 2 * (h : ℝ))) := by
    have hIC_nn : 0 ≤ ∫ ω, HubbardPlane.energyC l s₀ v κ sg f ω ∂allMeasure _ _ := by
      refine integral_nonneg fun ω => Finset.sum_nonneg fun Y _ => ?_
      have h1 : 0 ≤ HubbardPlane.rawSize l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have h2 : 0 ≤ HubbardPlane.rawFree l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs <;> positivity
      have h3 : 0 ≤ HubbardPlane.rawWeak κ l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs <;> positivity
      exact add_nonneg (add_nonneg (div_nonneg h1 (by positivity)) h2) (div_nonneg h3 (by positivity))
    have hD1_le : D₁ ≤ D_br := le_trans (by linarith) (le_max_left _ _)
    calc (1 + δ) * D₁ * ∫ ω, HubbardPlane.energyC l s₀ v κ sg f ω ∂allMeasure _ _
        ≤ (1 + δ) * (D_br * ∫ ω, HubbardPlane.energyC l s₀ v κ sg f ω ∂allMeasure _ _) := by
          have := mul_le_mul_of_nonneg_right hD1_le hIC_nn
          have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1 + δ)
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hEC (by positivity)
  -- Combine kinetic and error coefficients
  have hcK : (1 + δ) * (1 + K * δ) * (1 + C₂ * δ) + (1 + δ) * K * C₂ * δ + (1 + δ) * C₂ * δ ≤
      1 + C_tot * δ := by
    have hKδ1 : K * δ ≤ 1 := by have := (lt_div_iff₀ hK0).1 hδK; linarith
    have hC₂δ1 : C₂ * δ ≤ 1 := by have := (lt_div_iff₀ hC₂0).1 hδC₂; linarith
    have h12 : (1 + δ) * (1 + K * δ) ≤ 1 + (K + 3) * δ := by nlinarith only [hδ, hδ1, hK, hKδ1]
    have h123 : (1 + δ) * (1 + K * δ) * (1 + C₂ * δ) ≤ (1 + (K + 3) * δ) * (1 + C₂ * δ) :=
      mul_le_mul_of_nonneg_right h12 (by positivity)
    have h4 : (1 + δ) * K * C₂ * δ ≤ 2 * K * C₂ * δ := by
      have : 0 ≤ K * C₂ * δ := by positivity
      nlinarith only [hδ1, this]
    have h5 : (1 + δ) * C₂ * δ ≤ 2 * C₂ * δ := by
      have : 0 ≤ C₂ * δ := by positivity
      nlinarith only [hδ1, this]
    have h6 : (K + 3) * δ * (C₂ * δ) ≤ (K + 3) * C₂ * δ := by
      have : 0 ≤ (K + 3) * C₂ * δ := by positivity
      nlinarith only [hδ1, this]
    have h7 : (K + 3 + C₂ + (K + 3) * C₂ + 2 * K * C₂ + 2 * C₂) * δ ≤ C_tot * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ.le
      dsimp only [C_tot]; nlinarith only [hK, hC₂]
    linarith only [h123, h4, h5, h6, h7]
  have hcE : (1 + δ) * (1 + K * δ) * (C₂ * δ) + (1 + δ) * K * C₂ * δ + (1 + δ) * C₂ * δ +
      ((1 + δ) * K * δ + 2 * δ) ≤ C_tot * δ := by
    have hKδ1 : K * δ ≤ 1 := by have := (lt_div_iff₀ hK0).1 hδK; linarith
    have h12 : (1 + δ) * (1 + K * δ) ≤ 4 := by nlinarith only [hδ, hδ1, hK, hKδ1]
    have h1 : (1 + δ) * (1 + K * δ) * (C₂ * δ) ≤ 4 * C₂ * δ := by
      have : 0 ≤ C₂ * δ := by positivity
      nlinarith only [h12, this]
    have h2 : (1 + δ) * K * C₂ * δ ≤ 2 * K * C₂ * δ := by
      have : 0 ≤ K * C₂ * δ := by positivity
      nlinarith only [hδ1, this]
    have h3 : (1 + δ) * C₂ * δ ≤ 2 * C₂ * δ := by
      have : 0 ≤ C₂ * δ := by positivity
      nlinarith only [hδ1, this]
    have h4 : (1 + δ) * K * δ ≤ 2 * K * δ := by
      have : 0 ≤ K * δ := by positivity
      nlinarith only [hδ1, this]
    have h5 : (4 * C₂ + 2 * K * C₂ + 2 * C₂ + 2 * K + 2) * δ ≤ C_tot * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ.le
      dsimp only [C_tot]; nlinarith only [hK, hC₂]
    linarith only [h1, h2, h3, h4, h5]
  -- Apply odd-L gauge bound hφ_kin
  have hodd_err : (1 + 1 / t_odd) * (Dim.d2.toReal * (Real.pi / (L : ℝ)) ^ 2) ≤ (ζ / 8) * ε ^ 2 := by
    have hCodd_le : C_odd ≤ C₁ := (le_max_right _ _).trans (le_max_right _ _)
    have hL_ge : C_odd / ε ≤ (L : ℝ) := (div_le_div_of_nonneg_right hCodd_le hε.le).trans hL
    have hCodd_gt : Real.sqrt ((1 + 1 / t_odd) * (2 * Real.pi ^ 2) / (ζ / 8)) ≤ C_odd := by
      dsimp only [C_odd]; linarith
    have hCsq : (1 + 1 / t_odd) * (2 * Real.pi ^ 2) / (ζ / 8) ≤ C_odd ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hCodd_gt 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    have h1 : (C_odd / ε) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge 2
    rw [div_pow] at h1
    have h2 : (1 + 1 / t_odd) * (2 * Real.pi ^ 2) ≤ (ζ / 8) * C_odd ^ 2 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ζ / 8)).mp hCsq; linarith
    have h3 : (1 + 1 / t_odd) * (Dim.d2.toReal * (Real.pi / (L : ℝ)) ^ 2) =
        ((1 + 1 / t_odd) * (2 * Real.pi ^ 2)) / (L : ℝ) ^ 2 := by
      norm_num [Dim.toReal]; ring
    rw [h3, div_le_iff₀ (by positivity)]
    have h4 : (ζ / 8) * ε ^ 2 * (L : ℝ) ^ 2 ≥ (ζ / 8) * C_odd ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ζ / 8)
      have heq : ζ / 8 * (C_odd ^ 2 / ε ^ 2) * ε ^ 2 = ζ / 8 * C_odd ^ 2 := by field_simp
      have heq2 : ζ / 8 * ((L : ℝ) ^ 2) * ε ^ 2 = ζ / 8 * ε ^ 2 * (L : ℝ) ^ 2 := by ring
      have := mul_le_mul_of_nonneg_right this (sq_nonneg ε)
      linarith
    linarith
  let K_op := projectionOp (Site 2 L) * hoppingOp (torusGraph 2 L) *
    projectionOp (Site 2 L) + ((2 * Dim.d2.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
  have hKop_nn' : 0 ≤ (⟪ψ, K_op ψ⟫_ℂ).re := hKop_nn
  have hInt_final :
      μ * (h : ℝ) - (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) -
        ζ * ε ^ 2 * (h : ℝ) +
        ∫ ω, S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ∂allMeasure _ _ ≤
      (1 + ζ) * (⟪ψ, K_op ψ⟫_ℂ).re + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have h3δ : cV ≤
        (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) := by
      have : 3 * δ ≤ ζ := by
        have : 3 * δ ≤ C_tot * δ := by
          have : (3 : ℝ) ≤ C_tot := by dsimp only [C_tot]; nlinarith only [hK, hC₂]
          exact mul_le_mul_of_nonneg_right this hδ.le
        linarith
      have hL1 : 0 ≤ fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) := by
        unfold fermiL1 unitBallVol Dim.toReal; positivity
      have := mul_le_mul_of_nonneg_right (show 1 + 3 * δ ≤ 1 + ζ by linarith) hL1
      dsimp only [cV]; linarith
    have hprod_le : (1 + C_tot * δ) * (1 + t_odd) ≤ 1 + ζ := by
      dsimp only [t_odd]; nlinarith only [hCtot_δ, hζ, hζ1, hC_tot, hδ]
    have herr_le : C_tot * δ + (1 + C_tot * δ) * (ζ / 8) ≤ ζ := by
      nlinarith only [hCtot_δ, hζ, hζ1, hC_tot, hδ]
    have hRHS_kin : (1 + C_tot * δ) * kin (stdSign (Site 2 L)) (torusGraph 2 L) φ +
        C_tot * δ * ε ^ 2 * (h : ℝ) ≤
        (1 + ζ) * (⟪ψ, K_op ψ⟫_ℂ).re + ζ * ε ^ 2 * (h : ℝ) := by
      have h1 : (1 + C_tot * δ) * kin (stdSign (Site 2 L)) (torusGraph 2 L) φ ≤
          (1 + C_tot * δ) * (1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re +
          (1 + C_tot * δ) * (ζ / 8) * (ε ^ 2 * (h : ℝ)) := by
        have h1a : (1 + C_tot * δ) * kin (stdSign (Site 2 L)) (torusGraph 2 L) φ ≤
            (1 + C_tot * δ) * ((1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re + (ζ / 8) * ε ^ 2 * (h : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h2 := mul_le_mul_of_nonneg_right hodd_err (Nat.cast_nonneg h)
          have hφ_kin' : kin (stdSign (Site 2 L)) (torusGraph 2 L) φ ≤
              (1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re +
              (1 + 1 / t_odd) * (Dim.d2.toReal * (Real.pi / (L : ℝ)) ^ 2) * (h : ℝ) := hφ_kin
          linarith only [hφ_kin', h2]
        have h1b : (1 + C_tot * δ) * ((1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re + (ζ / 8) * ε ^ 2 * (h : ℝ)) =
            (1 + C_tot * δ) * (1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re +
            (1 + C_tot * δ) * (ζ / 8) * (ε ^ 2 * (h : ℝ)) := by ring
        linarith only [h1a, h1b]
      have h3 := mul_le_mul_of_nonneg_right hprod_le hKop_nn'
      have h4 := mul_le_mul_of_nonneg_right herr_le (show 0 ≤ ε ^ 2 * (h : ℝ) by positivity)
      have h5 : (C_tot * δ + (1 + C_tot * δ) * (ζ / 8)) * (ε ^ 2 * (h : ℝ)) =
          C_tot * δ * ε ^ 2 * (h : ℝ) + (1 + C_tot * δ) * (ζ / 8) * (ε ^ 2 * (h : ℝ)) := by ring
      have h6 : ζ * (ε ^ 2 * (h : ℝ)) = ζ * ε ^ 2 * (h : ℝ) := by ring
      linarith only [h1, h3, h4, h5, h6]
    have hK_step : (1 + δ) * (1 + K * δ) * ((1 + C₂ * δ) * kin (stdSign (Site 2 L)) (torusGraph 2 L) φ +
          C₂ * δ * ε ^ 2 * (h : ℝ)) +
        (1 + δ) * K * (C₂ * δ * (kin (stdSign (Site 2 L)) (torusGraph 2 L) φ + ε ^ 2 * (h : ℝ))) +
        (1 + δ) * (C₂ * δ * (kin (stdSign (Site 2 L)) (torusGraph 2 L) φ + ε ^ 2 * (h : ℝ))) +
        ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 * (h : ℝ) ≤
        (1 + C_tot * δ) * kin (stdSign (Site 2 L)) (torusGraph 2 L) φ + C_tot * δ * ε ^ 2 * (h : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hcK hK_nn
      have h2 := mul_le_mul_of_nonneg_right hcE (show 0 ≤ ε ^ 2 * (h : ℝ) by positivity)
      linarith only [h1, h2]
    linarith only [hI, hR1, hR2, hR3, hK_step, hRHS_kin, h3δ]
  have hl1 : 1 ≤ l := by
    have h1 : (1 : ℝ) ≤ (l : ℝ) := hD_br.trans hlD
    exact_mod_cast h1
  have hlL_nat : l ≤ L := by
    have h1 : (l : ℝ) ≤ (L : ℝ) := by
      calc (l : ℝ) = 1 * (l : ℝ) := (one_mul _).symm
        _ ≤ D_br * (l : ℝ) := mul_le_mul_of_nonneg_right hD_br (Nat.cast_nonneg l)
        _ ≤ (L : ℝ) := hlL
    exact_mod_cast h1
  have h2l : 2 * (l : ℝ) ≤ ξ_diam / ε := by
    have hδ4_le1 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ.le hδ1
    have hl_le_s0 : (l : ℝ) ≤ (s₀ : ℝ) := by
      have h1 : (l : ℝ) ≤ (s₀ : ℝ) * δ ^ 4 := (div_le_iff₀ (by positivity : 0 < δ ^ 4)).mp hls₀
      have h2 : (s₀ : ℝ) * δ ^ 4 ≤ (s₀ : ℝ) * 1 := mul_le_mul_of_nonneg_left hδ4_le1 (Nat.cast_nonneg s₀)
      linarith
    have hsμ2 : Real.sqrt c_min * ε ≤ Real.sqrt μ := by
      refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt hμlo)
      rw [Real.sqrt_mul hcmin.le, Real.sqrt_sq hε.le]
    have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n₀ := one_le_pow₀ (by norm_num)
    have hs0_le : Real.sqrt c_min * ε * (s₀ : ℝ) ≤ η_scale := by
      calc Real.sqrt c_min * ε * (s₀ : ℝ)
          ≤ Real.sqrt c_min * ε * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact le_mul_of_one_le_left (Nat.cast_nonneg s₀) h2n_ge1
        _ ≤ Real.sqrt μ * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) :=
            mul_le_mul_of_nonneg_right hsμ2 (by positivity)
        _ ≤ η_scale := hs2
    have hmul : 2 * (l : ℝ) * (Real.sqrt c_min * ε) ≤ ξ_diam * Real.sqrt c_min := by
      have h1 : 2 * (l : ℝ) * (Real.sqrt c_min * ε) ≤ 2 * (Real.sqrt c_min * ε * (s₀ : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hl_le_s0 (by positivity : 0 ≤ 2 * (Real.sqrt c_min * ε))
        linarith
      linarith only [h1, hs0_le, hηs_diam]
    rw [le_div_iff₀ hε]
    have hrc : 0 < Real.sqrt c_min := Real.sqrt_pos.mpr hcmin
    exact le_of_mul_le_mul_right (by linarith only [hmul]) hrc
  obtain ⟨mL, pw, χ_tor, Γ, B_flip, ρ_hole, nCell, cellOf, cellDir,
      hpw0, hpw1, hχn, hΓa, hVan, hρh, hhsP, hΓf, hcDn, hcDeq, hdiam, hflipC, hspinL, hEx_eq⟩ :=
    extract_discrete_rich .d2 L h s₀ nW n₀ l ε μ ξ_diam hε hξd hl1 hlL_nat h2l
      ψ Ω center side η (fun i => ⟨(hside i).1, (hside i).2.2⟩) hη01 hηsupp
      v f hf_dummy hφ_sqn (fun X I_W => hφ_spinSq (cellIdx l v) X I_W) hF_supp hS_int
      (HubbardPlane.cbar l v) (fun _ _ _ => rfl) hSex_int
  refine ⟨mL, pw, χ_tor, Γ, B_flip, ρ_hole, nCell, cellOf, cellDir,
    hpw0, hpw1, hχn, hΓa, hVan, hρh, hhsP, hΓf, hcDn, hcDeq, hdiam, hflipC, hspinL, ?_⟩
  exact le_trans (le_of_eq (congrArg _ hEx_eq)) hInt_final

set_option maxHeartbeats 1200000 in

/-- Pure-state retained-excess lower bound for `d = 3`, given a fixed window cover. -/
private lemma retained_excess_pure_3d_rich
    (ζ c_min c_max ξ_diam : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hcmin : 0 < c_min) (hcmax : c_min ≤ c_max) (hξd : 0 < ξ_diam) :
    ∃ (n₀ : ℕ) (δ_win : ℝ), 1 ≤ n₀ ∧ 0 < δ_win ∧ δ_win ≤ ζ ∧
      ∀ (η_max C_box : ℝ) (μ_max : ℝ → ℝ),
        0 < η_max → 0 < C_box → (∀ r, 0 < r → 0 < μ_max r) →
        ∃ η_scale ε₀ C₁ Q₀ : ℝ,
          0 < η_scale ∧ η_scale ≤ η_max ∧
          0 < ε₀ ∧ c_max * ε₀ ^ 2 ≤ μ_max η_scale ∧
          0 < C₁ ∧ 0 < Q₀ ∧
          ∀ (ε μ : ℝ) (L h s₀ nW : ℕ) [NeZero L]
            (ψ : Fock (Site 3 L × Fin 2))
            (Ω : Finset (Site 3 L))
            (center : Fin nW → Site 3 L) (side : Fin nW → ℝ) (η : Fin nW → Site 3 L → ℝ)
            (Q_of : Fin nW → Finset (Site 3 L)),
            (∀ i, Q_of i = windowBox .d3 L (1 / ε) (side i * ε) (center i)) →
            0 < ε → ε ≤ ε₀ → C₁ / ε ≤ (L : ℝ) →
            c_min * ε ^ 2 ≤ μ → μ ≤ c_max * ε ^ 2 →
            1 ≤ s₀ → η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) →
            Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale →
            1 ≤ h → h ≤ torusSites .d3 L →
            ψ ∈ projectedSpace (Site 3 L) →
            ψ ∈ electronSector (Site 3 L × Fin 2) (torusSites .d3 L - h) →
            ‖ψ‖ = 1 →
            (∀ i, 0 < side i ∧ side i ≤ C_box / ε ∧ side i < (L : ℝ) / 2) →
            (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) →
            (∀ x, ∑ i, (η i x) ^ 2 = 1) →
            (∀ i x, η i x ≠ 0 → x ∈ Q_of i) →
            (∀ x y, (torusGraph 3 L).Adj x y → ∑ i, (η i x - η i y) ^ 2 ≤ δ_win * ε ^ 2) →
            (∑ i, ((Ω ∩ Q_of i).card : ℝ)) ≤ (1 + δ_win) * (Ω.card : ℝ) →
            ∃ (mL : ℕ) (pw : Fin mL → ℝ)
              (χ_tor : Fin mL → Site 3 L → Fin 2 → ℂ)
              (Γ : Fin mL → (i : Fin nW) →
                let Ωzi := liftTorusBox .d3 L (center i) (Ω ∩ Q_of i)
                Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ)
              (B_flip : Fin mL → Finset (Site 3 L))
              (ρ_hole : Fin mL → Module.End ℂ (Fock (Site 3 L)))
              (nCell : ℕ)
              (cellOf : Site 3 L → Fin nCell)
              (cellDir : Fin mL → Fin nCell → Fin 3 → ℝ),
              let Ωzi := fun i => liftTorusBox .d3 L (center i) (Ω ∩ Q_of i)
              let χ := fun ω i (z : Fin 3 → ℤ) => χ_tor ω (fun j => center i j + (z j : ZMod L))
              (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
              (∀ ω x, ∑ a : Fin 2, ‖χ_tor ω x a‖ ^ 2 = 1) ∧
              (∀ ω i, IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
              (∀ ω i, VanishesOn (liftTorusBox .d3 L (center i) (B_flip ω ∩ Ω ∩ Q_of i)) (Γ ω i)) ∧
              (∀ ω, (ρ_hole ω).IsPositive ∧ LinearMap.trace ℂ _ (ρ_hole ω) = 1 ∧
                LinearMap.range (ρ_hole ω) ≤ electronSector (Site 3 L) h) ∧
              (∀ X : Finset (Site 3 L),
                holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X =
                  ∑ ω, pw ω * basisProb (ρ_hole ω) X) ∧
              (∀ ω (i : Fin nW) (p q : ↥(Ωzi i) × Fin 2),
                let xp : Site 3 L := fun j => center i j + (p.1.1 j : ZMod L)
                let xq : Site 3 L := fun j => center i j + (q.1.1 j : ZMod L)
                Γ ω i p q =
                  (η i xp : ℂ) * χ_tor ω xp p.2 *
                    LinearMap.trace ℂ (Fock (Site 3 L))
                      (create xq * annihilate xp * ρ_hole ω) *
                    (η i xq : ℂ) * conj (χ_tor ω xq q.2)) ∧
              (∀ ω c, ∑ a : Fin 3, (cellDir ω c a) ^ 2 = 1) ∧
              (∀ ω x, cellDir ω (cellOf x) = blochVec (χ_tor ω x)) ∧
              (∀ c (x y : Site 3 L), cellOf x = c → cellOf y = c →
                (torusMaxDist x y : ℝ) ≤ ξ_diam / ε) ∧
              (∀ ω (X : Finset (Site 3 L)), basisProb (ρ_hole ω) X ≠ 0 →
                ∀ c : Fin nCell,
                  2 * ((Finset.univ.filter fun x => cellOf x = c ∧ x ∈ B_flip ω).card) ≤
                    (Finset.univ.filter fun x => cellOf x = c ∧ x ∉ X).card) ∧
              (∀ (X : Finset (Site 3 L)) (I_W : Finset (Fin nCell)),
                let Dc := fun c => Finset.univ.filter fun x : Site 3 L => cellOf x = c
                let W_inner := I_W.biUnion Dc
                (∑ ω, pw ω * basisProb (ρ_hole ω) X *
                  (∑ a : Fin 3,
                    (∑ c ∈ I_W,
                      ((((Dc c \ X).card : ℝ) / 2 -
                        ((Dc c ∩ B_flip ω).card : ℝ) + 1) *
                        cellDir ω c a)) ^ 2)) -
                  (∑ c ∈ I_W, (((Dc c \ X).card : ℝ) / 2 + 1) ^ 2) *
                    holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X ≤
                stateExpect (holeSetProj X * boxSpinSq W_inner * holeSetProj X)
                  (HubbardCoexistence.Phys.pureOp ψ)) ∧
              let K_op := projectionOp (Site 3 L) * hoppingOp (torusGraph 3 L) *
                projectionOp (Site 3 L) + ((2 * Dim.d3.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
              μ * (h : ℝ) - (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) -
                ζ * ε ^ 2 * (h : ℝ) +
                ∑ ω, pw ω * ∑ i, HubbardFerro.excessX .d3 n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) ≤
              (1 + ζ) * (⟪ψ, K_op ψ⟫_ℂ).re + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
  classical
  obtain ⟨K, hK, hone⟩ := HubbardTexture.one_body
  obtain ⟨C₂, hC₂, hbrack_raw⟩ := HubbardTexture.bracket_average
    (HubbardDoping.loopBound 3 (by norm_num)) (HubbardDoping.twoHoleBound 3 (by norm_num))
  let M₀ : ℝ := max 1 c_max
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hC₂0 : 0 < C₂ := by linarith
  let C_br2 : ℝ := 2 * C₂ + 1
  have hC_br2 : 1 ≤ C_br2 := by dsimp only [C_br2]; linarith
  let C_tot : ℝ := 100 * (K + 1) * (C_br2 + 1)
  have hC_tot : 1 ≤ C_tot := by dsimp only [C_tot]; nlinarith
  let δ : ℝ := min (ζ / (4 * C_tot)) (min (1 / (10 * K)) (min (1 / (10 * C_br2)) (min (1 / 16) c_min)))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδK : δ < 1 / K := by
    have h1 : δ ≤ 1 / (10 * K) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 1 / (10 * K) < 1 / K := by
      rw [div_lt_div_iff₀ (by positivity) hK0]; linarith
    linarith
  have hδC₂ : δ < 1 / C₂ := by
    have h1 : δ ≤ 1 / (10 * C_br2) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : 1 / (10 * C_br2) < 1 / C₂ := by
      rw [div_lt_div_iff₀ (by positivity) hC₂0]; dsimp only [C_br2]; linarith
    linarith
  have hδCbr2 : δ < 1 / C_br2 := by
    have h1 : δ ≤ 1 / (10 * C_br2) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : 1 / (10 * C_br2) < 1 / C_br2 := by
      rw [div_lt_div_iff₀ (by positivity) (by linarith)]; linarith
    linarith
  have hδ1 : δ ≤ 1 := by
    have h1 : δ ≤ 1 / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hCtot_δ : C_tot * δ ≤ ζ / 4 := by
    have h1 : δ ≤ ζ / (4 * C_tot) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hδζ : δ ≤ ζ := by
    have : δ ≤ C_tot * δ := le_mul_of_one_le_left hδ.le hC_tot
    linarith
  obtain ⟨n₀, hn₀, hone⟩ := hone δ hδ hδK
  refine ⟨n₀, δ, hn₀, hδ, hδζ, fun η_max C_box μ_max hηmax hCbox hμmax => ?_⟩
  obtain ⟨η_F, hηF, hF⟩ := HubbardFerro.Excess.fermi_rho_and_negE_asymp .d3 n₀ hn₀ hδ
  let η_scale : ℝ := min η_max (min η_F 1)
  have hηs : 0 < η_scale := lt_min hηmax (lt_min hηF one_pos)
  have hηs_max : η_scale ≤ η_max := min_le_left _ _
  have hηs_F : η_scale ≤ η_F := (min_le_right _ _).trans (min_le_left _ _)
  have hηs_1 : η_scale ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hμmax_s : 0 < μ_max η_scale := hμmax η_scale hηs
  obtain ⟨μ_F, hμF, hF⟩ := hF η_scale hηs hηs_F
  let A : ℝ := 4 * ((2 : ℝ) ^ n₀) ^ 2 * M₀ / η_scale ^ 2
  have hA1 : 1 ≤ A := by
    dsimp only [A]
    have h2 : (1 : ℝ) ≤ ((2 : ℝ) ^ n₀) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hη2 : η_scale ^ 2 ≤ 1 := pow_le_one₀ hηs.le hηs_1
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨b, Cw, hb, hCw, κ_ob, hκ_ob, hone⟩ := hone A hA1
  obtain ⟨κ_br, hκ_br, hbrack_raw⟩ := hbrack_raw δ hδ hδC₂ b hb
  let κ : ℝ := min κ_ob (min κ_br (min 1 (δ / Cw)))
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hκ_ob' : κ ≤ κ_ob := min_le_left _ _
  have hκ_br' : κ ≤ κ_br := (min_le_right _ _).trans (min_le_left _ _)
  have hκ_1 : κ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ_Cw : Cw * κ ^ 2 ≤ δ := by
    have h1 : κ ≤ δ / Cw := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : Cw * κ ≤ δ := by have := (le_div_iff₀ hCw).mp h1; linarith
    have h3 : κ ^ 2 ≤ κ := by nlinarith
    exact (mul_le_mul_of_nonneg_left h3 hCw.le).trans h2
  obtain ⟨ε_ob, D_ob, hε_ob, hD_ob, hone⟩ := hone κ hκ hκ_ob'
  obtain ⟨l₀, C', hC', hbrack_raw⟩ := hbrack_raw κ hκ hκ_br'
  let A' : ℝ := max C' 1
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hC'A' : C' ≤ A' := le_max_left _ _
  have hA'0 : 0 < A' := by linarith
  obtain ⟨ε_sc, C_sc, hε_sc, hC_sc, hsc⟩ :=
    HubbardTexture.scale_choice (D_ob * A' + D_ob + C₂ + 2 * A' + 2 / ξ_diam) δ
      (max (max D_ob (l₀ : ℝ)) (max (4 * Cw) (8 * (b : ℝ) + 4))) (by positivity) hδ
  let t_odd : ℝ := ζ / 4
  have ht_odd : 0 < t_odd := by dsimp only [t_odd]; positivity
  let C_odd : ℝ := Real.sqrt ((1 + 1 / t_odd) * (3 * Real.pi ^ 2) / (ζ / 8)) + 1
  have hC_odd : 0 < C_odd := by dsimp only [C_odd]; positivity
  let Q₀ : ℝ := 12 * (1 + 1 / δ) * A + M₀
  have hQ₀ : 0 < Q₀ := by dsimp only [Q₀]; positivity
  let ε₀ : ℝ := min 1 (min ε_ob (min ε_sc (Real.sqrt (min (μ_max η_scale) μ_F / c_max))))
  have hε₀ : 0 < ε₀ := by
    have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
    dsimp only [ε₀]; positivity
  have hε₀_μ : c_max * ε₀ ^ 2 ≤ μ_max η_scale := by
    have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
    have h1 : ε₀ ≤ Real.sqrt (min (μ_max η_scale) μ_F / c_max) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ε₀ ^ 2 ≤ min (μ_max η_scale) μ_F / c_max := by
      have := pow_le_pow_left₀ hε₀.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc c_max * ε₀ ^ 2 ≤ c_max * (min (μ_max η_scale) μ_F / c_max) := mul_le_mul_of_nonneg_left h2 hcmax0.le
      _ = min (μ_max η_scale) μ_F := mul_div_cancel₀ _ hcmax0.ne'
      _ ≤ μ_max η_scale := min_le_left _ _
  let C₁ : ℝ := max (max C_sc 4) (max (2 * C_box + 8 + 4 * η_scale / Real.sqrt c_min) C_odd)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hC_sc ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨η_scale, ε₀, C₁, Q₀, hηs, hηs_max, hε₀, hε₀_μ, hC₁, hQ₀, ?_⟩
  intro ε μ L h s₀ nW _ ψ Ω center side η Q_of hQ_eq hε hεle hL hμlo hμhi hs₀ hs1 hs2 hh1 hhN hψP hψE hψ1
    hside hη01 hηsq hηsupp hηgrad hΩcov
  have hQ_fun : Q_of = fun i => windowBox .d3 L (1 / ε) (side i * ε) (center i) := funext hQ_eq
  subst hQ_fun
  have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
  have hε_ob' : ε ≤ ε_ob := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_sc' : ε ≤ ε_sc := hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμlo
  have hμM : μ ≤ M₀ * ε ^ 2 := hμhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hμ_F' : μ ≤ μ_F := by
    have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
    have h1 : ε ≤ Real.sqrt (min (μ_max η_scale) μ_F / c_max) :=
      hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : ε ^ 2 ≤ min (μ_max η_scale) μ_F / c_max := by
      have := pow_le_pow_left₀ hε.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc μ ≤ c_max * ε ^ 2 := hμhi
      _ ≤ c_max * (min (μ_max η_scale) μ_F / c_max) := mul_le_mul_of_nonneg_left h2 hcmax0.le
      _ = min (μ_max η_scale) μ_F := mul_div_cancel₀ _ hcmax0.ne'
      _ ≤ μ_F := min_le_right _ _
  have hL3 : 3 ≤ L := by
    have h1 : (3 : ℝ) ≤ C₁ := by
      have : (4 : ℝ) ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    have h2 : (3 : ℝ) ≤ (L : ℝ) := by
      calc (3 : ℝ) ≤ C₁ := h1
        _ ≤ C₁ / ε := le_div_self hC₁.le hε hε1
        _ ≤ (L : ℝ) := hL
    exact_mod_cast h2
  -- Gauge bridge from Fock vector ψ to TJConf amplitude φ and holeVec f
  obtain ⟨φ, hφ_supp, hφ_nsq, hφ_vac, hφ_sqn, hφ_spinSq, hKop_nn, hφ_kin⟩ :=
    gauge_kin_le .d3 L h hL3 hhN ψ hψP hψE hψ1 ht_odd
  let sg := (stdSign (Site 3 L)).sgn
  have hsg : IsSignRule sg := signRule_isSignRule _
  let f : Finset (Site 3 L) → Cfg (Site 3 L) → ℂ := holeVec φ
  have hf_dummy : ∀ X, Dummy X (f X) := holeVec_dummy φ
  have hhole_eq : holeSum sg f = (h : ℝ) := by
    have h1 := sum_vacProb_eq (stdSign (Site 3 L)) φ fun _ => 1
    have h2 := Split.sum_vacProb h hφ_supp
    simp only [one_mul, hφ_nsq, mul_one] at h1 h2
    exact h1.trans h2
  have hkin_eq : kinSum sg f = kin (stdSign (Site 3 L)) (torusGraph 3 L) φ :=
    (kin_eq_kinSum hL3 (stdSign (Site 3 L)) φ).symm
  have hS_int_eq : ∑ X : Finset (Site 3 L), sqn (f X) = 1 :=
    (sum_sqn_holeVec φ).trans hφ_nsq
  have hΩ_vac : ∑ Y : Finset (Site 3 L), ∑ x ∈ Ω, sqn (amp sg f Y x) =
      ∑ x ∈ Ω, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have h1 := sum_vacProb_eq (stdSign (Site 3 L)) φ fun x => if x ∈ Ω then 1 else 0
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun x _ => hφ_vac x
  have hΩc_vac : ∑ Y : Finset (Site 3 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x) =
      ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have h1 := sum_vacProb_eq (stdSign (Site 3 L)) φ fun x => if x ∈ Ωᶜ then 1 else 0
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun x _ => hφ_vac x
  -- Scale bounds
  have hsA : 1 / (s₀ : ℝ) ^ 2 ≤ A * ε ^ 2 := by
    have h1 : (η_scale / 2) ^ 2 ≤ (Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs1 2
    have h2 : (Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ))) ^ 2 = μ * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hμ0.le, mul_pow]
    have h3 : μ * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) ≤ M₀ * ε ^ 2 * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hμM (by positivity)
    rw [div_le_iff₀ (by positivity)]
    dsimp only [A]
    have h4 : 4 * ((2 : ℝ) ^ n₀) ^ 2 * M₀ / η_scale ^ 2 * ε ^ 2 * (s₀ : ℝ) ^ 2 =
        4 * (M₀ * ε ^ 2 * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2)) / η_scale ^ 2 := by ring
    rw [h4, le_div_iff₀ (by positivity)]
    linarith
  have h2n2s0 : ((2 ^ (n₀ + 2) * s₀ : ℕ) : ℝ) ≤ 4 * η_scale / (Real.sqrt c_min * ε) := by
    have hsμ2 : Real.sqrt c_min * ε ≤ Real.sqrt μ := by
      refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt hμlo)
      rw [Real.sqrt_mul hcmin.le, Real.sqrt_sq hε.le]
    rw [le_div_iff₀ (by positivity)]
    have h1 : Real.sqrt c_min * ε * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) ≤ Real.sqrt μ * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) :=
      mul_le_mul_of_nonneg_right hsμ2 (by positivity)
    push_cast
    rw [pow_add]; norm_num
    linarith
  have hL2s0 : 2 ^ (n₀ + 2) * s₀ ≤ L := by
    have h1 : 4 * η_scale / (Real.sqrt c_min * ε) ≤ (L : ℝ) := by
      rw [← div_div]
      have h2 : 4 * η_scale / Real.sqrt c_min ≤ C₁ := by
        have : 2 * C_box + 8 + 4 * η_scale / Real.sqrt c_min ≤ C₁ :=
          (le_max_left _ _).trans (le_max_right _ _)
        linarith
      exact (div_le_div_of_nonneg_right h2 hε.le).trans hL
    exact_mod_cast h2n2s0.trans h1
  have hML_win : ∀ i : Fin nW, 2 * (⌊side i / 2⌋₊ + 1) + 2 ^ n₀ * s₀ ≤ L := by
    intro i
    have hfl : (⌊side i / 2⌋₊ : ℝ) ≤ side i / 2 := Nat.floor_le (by linarith [(hside i).1])
    have h1 : (2 * (⌊side i / 2⌋₊ + 1) : ℝ) ≤ C_box / ε + 2 := by
      have := (hside i).2.1; linarith
    have h2 : (2 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε]; linarith
    have h3 : ((2 ^ n₀ * s₀ : ℕ) : ℝ) ≤ 4 * η_scale / (Real.sqrt c_min * ε) := by
      have : 2 ^ n₀ * s₀ ≤ 2 ^ (n₀ + 2) * s₀ :=
        Nat.mul_le_mul_right s₀ (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact (Nat.cast_le.mpr this).trans h2n2s0
    have h4 : (2 * (⌊side i / 2⌋₊ + 1) + 2 ^ n₀ * s₀ : ℝ) ≤ C₁ / ε := by
      have h5 : 2 * C_box + 8 + 4 * η_scale / Real.sqrt c_min ≤ C₁ :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h6 := div_le_div_of_nonneg_right h5 hε.le
      rw [add_div, add_div, div_div] at h6
      have : C_box / ε ≤ 2 * C_box / ε := by gcongr; linarith
      push_cast at h3 ⊢; linarith
    exact_mod_cast h4.trans hL
  -- Choose l, v, w_b, β₁ from scale_choice + bracket_average
  have hLC_sc : C_sc / ε ≤ (L : ℝ) :=
    (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hε.le).trans hL
  obtain ⟨l, hl1, hl0, hs1_sc, hs2_sc, hs3_sc, hL_sc⟩ := hsc ε hε hε_sc'
  obtain ⟨ht1_sc, ht2_sc⟩ := hL_sc L hLC_sc
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  have hl_pos : (0 : ℝ) < (l : ℝ) := by linarith
  have hlDob : D_ob ≤ (l : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hl0)
  have hll0 : (l₀ : ℝ) ≤ (l : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hl0)
  have hl4Cw : 4 * Cw ≤ (l : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hl0)
  have hL8b : 8 * (b : ℝ) + 4 ≤ (L : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans ht2_sc)
  have hlL_Dob : D_ob * (l : ℝ) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hD_ob.le hA'0.le, hC₂0, hA'0, div_pos (by norm_num : (0 : ℝ) < 2) hξd] :
      D_ob ≤ D_ob * A' + D_ob + C₂ + 2 * A' + 2 / ξ_diam) hl_pos.le) ht1_sc
  have hlL_C₂ : C₂ * (l : ℝ) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hD_ob.le hA'0.le, hD_ob, hA'0, div_pos (by norm_num : (0 : ℝ) < 2) hξd] :
      C₂ ≤ D_ob * A' + D_ob + C₂ + 2 * A' + 2 / ξ_diam) hl_pos.le) ht1_sc
  obtain ⟨v, hbr_v⟩ := hbrack_raw L l sg f (by exact_mod_cast hll0) hlL_C₂ (by exact_mod_cast hL8b) hsg hf_dummy
  let w_b : ℝ := Cw / (l : ℝ)
  let β₁ : ℝ := δ / (A' * (l : ℝ) ^ 2)
  have hw0 : 0 < w_b := by dsimp only [w_b]; positivity
  have hw14 : w_b ≤ 1 / 4 := by dsimp only [w_b]; rw [div_le_iff₀ hl_pos]; linarith only [hl4Cw]
  have hw1 : w_b ≤ 1 := by linarith only [hw14]
  have hwl : Cw ≤ w_b * (l : ℝ) := by dsimp only [w_b]; rw [div_mul_cancel₀ _ hl_pos.ne']
  have hβ0 : 0 < β₁ := by dsimp only [β₁]; positivity
  have hβ1 : β₁ ≤ 1 := by
    dsimp only [β₁]; rw [div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl_ge1
    nlinarith only [hδ1, hA'1, h1]
  have hDob_εl : D_ob * ε * (l : ℝ) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [mul_nonneg hD_ob.le hA'0.le, hC₂0, hA'0, div_pos (by norm_num : (0 : ℝ) < 2) hξd]) hε.le) hl_pos.le) hs2_sc
  have hDob_εβ : D_ob * ε ≤ β₁ := by
    dsimp only [β₁]; rw [le_div_iff₀ (by positivity)]
    calc D_ob * ε * (A' * (l : ℝ) ^ 2) = D_ob * A' * (ε * (l : ℝ) ^ 2) := by ring
      _ ≤ (D_ob * A' + D_ob + C₂ + 2 * A' + 2 / ξ_diam) * (ε * (l : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hD_ob, hC₂0, hA'0, div_pos (by norm_num : (0 : ℝ) < 2) hξd]) (by positivity)
      _ = (D_ob * A' + D_ob + C₂ + 2 * A' + 2 / ξ_diam) * ε * (l : ℝ) ^ 2 := by ring
      _ ≤ δ := hs1_sc
  obtain ⟨hI_br, hE_br_raw⟩ := hbr_v w_b β₁ hw0.le hw14 hβ0.le
  have hK_nn : 0 ≤ kin (stdSign (Site 3 L)) (torusGraph 3 L) φ := by
    rw [← hkin_eq]; unfold kinSum sqn
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE_br : ∫ ω, HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω ∂allMeasure _ _ ≤
      (1 + C_br2 * δ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ +
        C_br2 * δ * ε ^ 2 * (h : ℝ) := by
    rw [hkin_eq, hhole_eq] at hE_br_raw
    have e1 : C₂ * w_b * κ ^ 2 * (l : ℝ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ ≤
        C₂ * δ * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ := by
      have h1 : C₂ * w_b * κ ^ 2 * (l : ℝ) = C₂ * (Cw * κ ^ 2) := by dsimp only [w_b]; field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ_Cw hC₂0.le) hK_nn
    have e2 : C' * β₁ * (l : ℝ) ^ 2 * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ ≤
        δ * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ := by
      refine mul_le_mul_of_nonneg_right ?_ hK_nn
      have h1 : C' * β₁ * (l : ℝ) ^ 2 = C' / A' * δ := by dsimp only [β₁]; field_simp
      rw [h1]
      exact mul_le_of_le_one_left hδ.le ((div_le_one hA'0).mpr hC'A')
    have e3 : C' * (1 / (l : ℝ) ^ 5 + β₁ / (l : ℝ) ^ 6) ≤ δ * ε ^ 2 := by
      have h5 : 0 < (l : ℝ) ^ 5 := by positivity
      have h1 : β₁ / (l : ℝ) ^ 6 ≤ 1 / (l : ℝ) ^ 5 :=
        div_le_div₀ (by norm_num) hβ1 h5 (pow_le_pow_right₀ hl_ge1 (by norm_num))
      have h1' : 1 / (l : ℝ) ^ 5 + β₁ / (l : ℝ) ^ 6 ≤ 2 * (1 / (l : ℝ) ^ 5) := by linarith only [h1]
      have h2 : C' * (1 / (l : ℝ) ^ 5 + β₁ / (l : ℝ) ^ 6) ≤ A' * (2 * (1 / (l : ℝ) ^ 5)) :=
        mul_le_mul hC'A' h1' (by positivity) hA'0.le
      refine h2.trans (le_trans ?_ hs3_sc)
      rw [show A' * (2 * (1 / (l : ℝ) ^ 5)) = 2 * A' / (l : ℝ) ^ 5 by ring]
      exact div_le_div_of_nonneg_right (by linarith only [mul_nonneg hD_ob.le hA'0.le, hD_ob, hC₂0, div_pos (by norm_num : (0 : ℝ) < 2) hξd]) h5.le
    have e4 := mul_le_mul_of_nonneg_right e3 (Nat.cast_nonneg h)
    have e5 : 0 ≤ 2 * C₂ * δ * ε ^ 2 * (h : ℝ) := by positivity
    dsimp only [C_br2]; linarith only [hE_br_raw, e1, e2, e4, e5]
  -- Define label-dependent objects on Ξ = T3 L → Label (T3 L)
  let F_of (ω : HubbardTexture.T3 L → Label (HubbardTexture.T3 L)) (X : Finset (HubbardTexture.T3 L)) : ℂ :=
    ampl (cellIdx l v) X ω (f X)
  let S_of (ω : HubbardTexture.T3 L → Label (HubbardTexture.T3 L)) : ℝ :=
    ∑ X : Finset (HubbardTexture.T3 L), ‖F_of ω X‖ ^ 2
  let χ_of (ω : HubbardTexture.T3 L → Label (HubbardTexture.T3 L)) (i : Fin nW) (z : Fin Dim.d3.toNat → ℤ) : Fin 2 → ℂ :=
    HubbardTexture.cbar l v ω (fun j => center i j + (z j : ZMod L))
  let Γ_of (ω : HubbardTexture.T3 L → Label (HubbardTexture.T3 L)) (i : Fin nW) :=
    windowGamma .d3 sg (F_of ω) (HubbardTexture.cbar l v ω) (center i) (η i)
      (liftTorusBox .d3 L (center i) (Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)))
  let Γ_raw (ω : HubbardTexture.T3 L → Label (HubbardTexture.T3 L)) (i : Fin nW) :=
    windowGammaRaw .d3 sg (F_of ω) (HubbardTexture.cbar l v ω) (center i) (η i)
      (liftTorusBox .d3 L (center i) (Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)))
  have hnegE_le : (∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p) ≤
      (1 + δ) * (fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2)) := by
    have h1 := (abs_le.mp (hF μ s₀ hμ0 hμ_F' hs₀ hs1 hs2).2).2
    linarith
  have hnegE_nn : 0 ≤ ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p :=
    integral_nonneg fun _ => le_max_left _ _
  have hF_supp : ∀ ω X, X.card ≠ h → F_of ω X = 0 := by
    intro ω X hX
    have hset_all : ∀ η : TJConf _, (∀ y, η y = none ↔ y ∈ X) → (holes η).card = X.card :=
      fun η hη => congrArg Finset.card (by ext x; simp [holes, hη])
    have hf0 : f X = 0 := by
      funext σ
      change holeVec φ X σ = 0
      unfold holeVec
      split_ifs with hd
      · refine hφ_supp _ ?_
        dsimp only
        intro hEq
        exact hX ((hset_all _ (fun y => by split_ifs with hy <;> [exact iff_of_true rfl hy; exact iff_of_false (by simp) hy])).symm.trans hEq)
      · rfl
    dsimp only [F_of, ampl]
    simp [hf0]
  have hΓ_all : ∀ ω i,
      (∀ x ∈ liftTorusBox .d3 L (center i) (Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)),
        ∑ a : Fin 2, ‖χ_of ω i x a‖ ^ 2 = 1) ∧
      IsAdmissibleGamma _ (χ_of ω i) (Γ_of ω i) ∧
      ((S_of ω : ℂ) • Γ_of ω i = Γ_raw ω i) ∧
      (S_of ω * (Γ_of ω i).trace.re =
        ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) := by
    intro ω i
    have hp := windowGamma_props .d3 hε (hside i).1 (hside i).2.2 sg hsg (F_of ω)
      (HubbardTexture.cbar l v ω) (cbar_norm_sq_sum_3d l v ω) Ω (center i) (η i)
      (hη01 i) (hηsupp i)
    exact ⟨fun _ _ => cbar_norm_sq_sum_3d l v ω _, hp.1, hp.2.1, hp.2.2.2⟩
  have htr_le_h : ∀ ω, ∑ i : Fin nW, (Γ_of ω i).trace.re ≤ (h : ℝ) := by
    intro ω
    by_cases hS0 : S_of ω = 0
    · have hz : ∀ i : Fin nW, (Γ_of ω i).trace.re = 0 := fun i => by
        change (windowGamma .d3 sg (F_of ω) (HubbardTexture.cbar l v ω) (center i) (η i) _).trace.re = 0
        unfold windowGamma
        have hS0' : (∑ X : Finset (Site Dim.d3.toNat L), ‖F_of ω X‖ ^ 2) = 0 := hS0
        simp only [hS0', ↓reduceIte, Matrix.trace_zero, Complex.zero_re]
      simp [hz]
    · have hSpos : 0 < S_of ω := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS0)
      have hmul : S_of ω * ∑ i : Fin nW, (Γ_of ω i).trace.re =
          ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [Finset.mul_sum]
        simp_rw [fun i => (hΓ_all ω i).2.2.2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, hηsq x, one_mul]
      have hle : S_of ω * ∑ i : Fin nW, (Γ_of ω i).trace.re ≤ S_of ω * (h : ℝ) := by
        rw [hmul, mul_comm (S_of ω) (h : ℝ), ← sum_amp_sq_eq_h_mul sg hsg.1 h (F_of ω) (hF_supp ω)]
        exact Finset.sum_le_sum fun Y _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ω) fun _ _ _ => sq_nonneg _
      exact le_of_mul_le_mul_left hle hSpos
  -- Per-label retained excess inequality
  have hpoint : ∀ ω : HubbardTexture.T3 L → Label (HubbardTexture.T3 L),
      μ * (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) -
        (1 + 3 * δ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * S_of ω +
        S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ≤
      (1 + δ) * (1 + K * δ) * HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω +
        ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        Q₀ * ε ^ 2 * (∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by
    intro ω
    have hS_ex : ∀ i : Fin nW,
        S_of ω * HubbardFerro.excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
        formQ .d3 (thetaVal .d3) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i) -
          μ * (∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
          S_of ω * (((Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)).card : ℝ) *
            ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p) := by
      intro i
      have hcard_i : ((liftTorusBox .d3 L (center i) (Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i))).card : ℝ) =
          ((Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)).card : ℝ) :=
        Nat.cast_inj.mpr (liftTorusBox_props .d3 hε (hside i).1 (hside i).2.2 (center i) Ω).2.2.2.2.2
      unfold HubbardFerro.excessX
      rw [mul_add, mul_sub, ← formQ_smul_real, (hΓ_all ω i).2.2.1, mul_left_comm (S_of ω) μ,
        (hΓ_all ω i).2.2.2, hcard_i]
    have hsum_ex :
        μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) -
          (1 + 3 * δ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * S_of ω +
          S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ≤
        ∑ i : Fin nW, ∑ Y : Finset (HubbardTexture.T3 L),
          HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω)
            (fun x => (η i x : ℂ) • if x ∈ Ω then fun a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x else 0) := by
      have hS_sum : S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
          (∑ i : Fin nW, formQ .d3 (thetaVal .d3) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i)) -
          μ * (∑ i : Fin nW, ∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
          S_of ω * ((∑ i : Fin nW, ((Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)).card : ℝ)) *
            ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p) := by
        rw [Finset.mul_sum]
        simp_rw [hS_ex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hS_sum]
      have htr_tot : ∑ i : Fin nW, ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω,
          η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2 =
          ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, hηsq x, one_mul]
      rw [htr_tot]
      have hvol_le : S_of ω * ((∑ i : Fin nW,
            ((Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)).card : ℝ)) *
            ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p) ≤
          (1 + 3 * δ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * S_of ω := by
        have hSnn : 0 ≤ S_of ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hL1nn : 0 ≤ fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) := by
          unfold fermiL1 unitBallVol Dim.toReal; positivity
        have h1 : (∑ i : Fin nW, ((Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)).card : ℝ)) *
            ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p ≤
            ((1 + δ) * (Ω.card : ℝ)) * ((1 + δ) * (fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2))) :=
          mul_le_mul hΩcov hnegE_le hnegE_nn (by positivity)
        have h2 : (1 + δ) * (1 + δ) ≤ 1 + 3 * δ := by nlinarith only [hδ, hδ1]
        have h3 := mul_le_mul_of_nonneg_left h1 hSnn
        have h4 : S_of ω * (((1 + δ) * (Ω.card : ℝ)) *
            ((1 + δ) * (fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2)))) ≤
            (1 + 3 * δ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * S_of ω := by
          have : S_of ω * (((1 + δ) * (Ω.card : ℝ)) *
              ((1 + δ) * (fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2)))) =
              (1 + δ) * (1 + δ) * (fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * S_of ω) := by
            ring
          rw [this]
          have hnn_rhs : 0 ≤ fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * S_of ω :=
            mul_nonneg (mul_nonneg hL1nn (Nat.cast_nonneg _)) hSnn
          have := mul_le_mul_of_nonneg_right h2 hnn_rhs
          linarith only [this]
        exact h3.trans h4
      have hform_le : ∑ i : Fin nW, formQ .d3 (thetaVal .d3) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i) ≤
          ∑ i : Fin nW, ∑ Y : Finset (HubbardTexture.T3 L),
            HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω)
              (fun x => (η i x : ℂ) • if x ∈ Ω then fun a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x else 0) :=
        Finset.sum_le_sum fun i _ => formQ_windowGammaRaw_le_d3 hε (hside i).1 (hside i).2.2
          n₀ s₀ sg (F_of ω) (HubbardTexture.cbar l v ω) (cbar_norm_sq_sum_3d l v ω) Ω (center i)
          (η i) (hηsupp i) (hML_win i)
      linarith
    -- IMS bound over windows
    have hIMS : ∑ i : Fin nW, ∑ Y : Finset (HubbardTexture.T3 L),
          HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω)
            (fun x => (η i x : ℂ) • if x ∈ Ω then fun a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x else 0) ≤
        (∑ Y : Finset (HubbardTexture.T3 L), HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω)
          (fun x => if x ∈ Ω then fun a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x else 0)) +
        3 * δ * ε ^ 2 * ∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun Y _ => ?_
      let GY : HubbardTexture.T3 L → Fin 2 → ℂ := fun x =>
        if x ∈ Ω then fun a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x else 0
      have hsqGY : ∑ x, HubbardTexture.sq2 (GY x) ≤ ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        dsimp only [GY]; split_ifs
        · simp only [HubbardTexture.sq2, norm_mul, mul_pow, ← Finset.sum_mul,
            cbar_norm_sq_sum_3d, one_mul, le_rfl]
        · simp [HubbardTexture.sq2]
      have hstep_adj : ∀ (x : HubbardTexture.T3 L) (a : Fin 3),
          ∑ i : Fin nW, (η i (x + Pi.single a (1 : ZMod L)) - η i x) ^ 2 ≤ δ * ε ^ 2 := by
        intro x a
        have h1ne0 : (1 : ZMod L) ≠ 0 := by
          intro h1
          have := (ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h1)
          have := Nat.le_of_dvd one_pos this; omega
        have hadj : (torusGraph 3 L).Adj x (x + Pi.single a (1 : ZMod L)) := by
          refine ⟨?_, a, Or.inl rfl⟩
          intro heq
          have := congrFun heq a
          simp [Pi.add_apply, Pi.single_eq_same] at this
          exact h1ne0 this
        simpa only [sub_sq_comm] using hηgrad x _ hadj
      unfold HubbardTexture.torQbar
      rw [Finset.sum_comm]
      have ha_le : ∀ a : Fin 3,
          ∑ i : Fin nW, HubbardTexture.scaleAvg n₀ s₀
            (HubbardTexture.torQ (HubbardTexture.cbar l v ω) (fun x => (η i x : ℂ) • GY x) a) ≤
          HubbardTexture.scaleAvg n₀ s₀ (HubbardTexture.torQ (HubbardTexture.cbar l v ω) GY a) +
            δ * ε ^ 2 * ∑ x, HubbardTexture.sq2 (GY x) := by
        intro a
        have haff := HubbardTexture.scaleAvg_affine n₀ s₀ hn₀ hs₀
          (HubbardTexture.torQ (HubbardTexture.cbar l v ω) GY a) 1 (δ * ε ^ 2 * ∑ x, HubbardTexture.sq2 (GY x))
        rw [one_mul] at haff
        rw [← haff, ← HubbardTexture.scaleAvg_sum]
        refine HubbardTexture.scaleAvg_mono n₀ s₀ fun s hs _ => ?_
        rw [one_mul]
        exact HubbardTexture.window_ims (HubbardTexture.cbar l v ω) GY
          (fun x => unit_ip_of_sum_norm_sq (cbar_norm_sq_sum_3d l v ω x))
          η hηsq hstep_adj a s (hs₀.trans hs)
      refine (Finset.sum_le_sum fun a _ => ha_le a).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have := mul_le_mul_of_nonneg_left hsqGY (by positivity : 0 ≤ 3 * δ * ε ^ 2)
      linarith
    -- Cutoff 1_Ω → all of Λ via HubbardTexture.avg_add_le summed over a : Fin 3
    have hcut : ∑ Y : Finset (HubbardTexture.T3 L),
          HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω)
            (fun x => if x ∈ Ω then fun a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x else 0) ≤
        (1 + δ) * (∑ Y : Finset (HubbardTexture.T3 L), HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω)
            (fun x a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x)) +
        12 * (1 + 1 / δ) * A * ε ^ 2 * ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun Y _ => ?_
      let F_full : HubbardTexture.T3 L → Fin 2 → ℂ := fun x a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x
      let R_out : HubbardTexture.T3 L → Fin 2 → ℂ :=
        fun x => if x ∈ Ω then 0 else fun a => HubbardTexture.cbar l v ω x a * (-amp sg (F_of ω) Y x)
      have h2 : (fun x => F_full x + R_out x) =
          fun x => if x ∈ Ω then fun a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x else 0 := by
        funext x a; dsimp only [F_full, R_out]; by_cases hx : x ∈ Ω <;> simp [hx]
      have h3 : ∑ x, HubbardTexture.sq2 (R_out x) = ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ Ω)]
        have e1 : ∑ x ∈ Finset.univ.filter (fun x => x ∈ Ω), HubbardTexture.sq2 (R_out x) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [R_out, (Finset.mem_filter.mp hx).2, HubbardTexture.sq2]
        rw [e1, zero_add]
        refine Finset.sum_congr (by ext x; simp) fun x hx => ?_
        have hx' : x ∉ Ω := by simpa using hx
        dsimp only [R_out]; rw [ite_eq_right hx']
        simp only [HubbardTexture.sq2, norm_mul, norm_neg, mul_pow, ← Finset.sum_mul,
          cbar_norm_sq_sum_3d, one_mul]
      have h1 : HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω) (fun x => F_full x + R_out x) ≤
          (1 + δ) * HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω) F_full +
          (1 + 1 / δ) * (12 / (s₀ : ℝ) ^ 2) * ∑ x, HubbardTexture.sq2 (R_out x) := by
        unfold HubbardTexture.torQbar
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun a (_ : a ∈ Finset.univ) =>
          HubbardTexture.avg_add_le n₀ s₀ hn₀ hs₀ (HubbardTexture.cbar l v ω) F_full R_out
            (fun x => unit_ip_of_sum_norm_sq (cbar_norm_sq_sum_3d l v ω x)) a hδ
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at hsum
        push_cast at hsum
        have heq : (3 : ℝ) * ((1 + 1 / δ) * (4 / (s₀ : ℝ) ^ 2) * ∑ x, HubbardTexture.sq2 (R_out x)) =
            (1 + 1 / δ) * (12 / (s₀ : ℝ) ^ 2) * ∑ x, HubbardTexture.sq2 (R_out x) := by ring
        linarith only [hsum, heq]
      rw [h2, h3] at h1
      have hDT : (1 + 1 / δ) * (12 / (s₀ : ℝ) ^ 2) ≤ 12 * (1 + 1 / δ) * A * ε ^ 2 := by
        have : 12 / (s₀ : ℝ) ^ 2 = 12 * (1 / (s₀ : ℝ) ^ 2) := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_left hsA (by positivity : 0 ≤ 12 * (1 + 1 / δ))
        linarith
      have htc_nn : 0 ≤ ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have := mul_le_mul_of_nonneg_right hDT htc_nn
      linarith
    -- One-body bound via HubbardTexture.one_body
    have hamp_eq : ∀ Y : Finset (HubbardTexture.T3 L),
        amp sg (F_of ω) Y = amplAt l v Y (amp sg f Y) ω := by
      intro Y; funext x
      unfold amplAt amp
      by_cases hx : x ∈ Y
      · simp [hx, ampl]
      · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
    have hflip_zero : ∀ Y x, HubbardTexture.Flipped l v ω x → amp sg (F_of ω) Y x = 0 := by
      intro Y x hx
      rw [hamp_eq Y]
      unfold amplAt ampl
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hbad : ¬(ω (cellIdx l v x)).2 ⊆
          cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) := by
        intro hsub
        exact (Finset.mem_filter.mp (hsub hx)).2.2 (Finset.mem_insert_self x Y)
      have hz : (∏ i, cellVec (cellSites (cellIdx l v) (insert x Y) i) (ω i) σ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (cellIdx l v x)) (by simp [cellVec, hbad])
      simp [hz]
    have hOB : ∑ Y : Finset (HubbardTexture.T3 L),
          HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω)
            (fun x a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x) ≤
        (1 + K * δ) * HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω +
          K * δ * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) := by
      have hY := fun Y : Finset (HubbardTexture.T3 L) =>
        (hone ε w_b β₁ s₀ l L v Y ω (amp sg (F_of ω) Y)
          hε hε_ob' hs₀ hsA hL2s0 hlDob hlL_Dob hw0 hw1 hwl hDob_εl hDob_εβ (hflip_zero Y)).2
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun Y _ => hY Y
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      have hB_eq : ∑ Y, HubbardTexture.bracket b κ δ w_b β₁ l v Y ω (amp sg (F_of ω) Y) =
          HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω := by
        unfold HubbardTexture.bracket HubbardTexture.labelBracket
        exact Finset.sum_congr rfl fun Y _ => by rw [hamp_eq Y]
      rw [hB_eq] at hsum
      exact hsum
    have hsplitH : ∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 =
        (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun Y _ => (Finset.sum_add_sum_compl Ω _).symm
    have hμTc : μ * ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 ≤
        M₀ * ε ^ 2 * ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hμM (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1δ_OB := mul_le_mul_of_nonneg_left hOB (by positivity : 0 ≤ 1 + δ)
    have h1δ_exp : (1 + δ) * ((1 + K * δ) * HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω +
          K * δ * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)) +
        3 * δ * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) =
        (1 + δ) * (1 + K * δ) * HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω +
        ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) := by ring
    have hQ₀_T : Q₀ * ε ^ 2 * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) =
        12 * (1 + 1 / δ) * A * ε ^ 2 * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        M₀ * ε ^ 2 * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by dsimp only [Q₀]; ring
    have hμ_split : μ * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) =
        μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        μ * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by rw [hsplitH, mul_add]
    linarith only [hsum_ex, hIMS, hcut, h1δ_OB, h1δ_exp, hQ₀_T, hμ_split, hμTc]
  -- Integrate hpoint over ω w.r.t. allMeasure
  have hmass_int : Integrable (fun ω => ∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)
      (allMeasure (HubbardTexture.T3 L) (HubbardTexture.T3 L)) ∧
      (∫ ω, (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) ∂allMeasure _ _) = (h : ℝ) := by
    rw [← hhole_eq]
    unfold holeSum
    have h1 : ∀ Y x, Integrable (fun ω => ‖amp sg (F_of ω) Y x‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖amp sg (F_of ω) Y x‖ ^ 2 ∂allMeasure _ _) = sqn (amp sg f Y x) := by
      intro Y x
      have heq : ∀ ω, amp sg (F_of ω) Y x = ampl (cellIdx l v) (insert x Y) ω (amp sg f Y x) := by
        intro ω; unfold amp
        by_cases hx : x ∈ Y
        · simp [hx, ampl]
        · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [heq]
      refine integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) ?_
      intro σ hσ; unfold amp; by_cases hx : x ∈ Y
      · simp [hx]
      · simp only [ite_eq_right hx, Pi.smul_apply, hf_dummy (insert x Y) σ hσ, smul_zero]
    refine ⟨integrable_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1, ?_⟩
    rw [integral_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finsetSum _ fun x _ => (h1 Y x).1]
    exact Finset.sum_congr rfl fun x _ => (h1 Y x).2
  have hS_int : Integrable S_of (allMeasure (HubbardTexture.T3 L) (HubbardTexture.T3 L)) ∧
      (∫ ω, S_of ω ∂allMeasure _ _) = 1 := by
    rw [← hS_int_eq]
    have h1 : ∀ X, Integrable (fun ω => ‖F_of ω X‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖F_of ω X‖ ^ 2 ∂allMeasure _ _) = sqn (f X) :=
      fun X => integral_ampl (cellIdx l v) X (f X) (hf_dummy X)
    refine ⟨integrable_finsetSum _ fun X _ => (h1 X).1, ?_⟩
    rw [integral_finsetSum _ fun X _ => (h1 X).1]
    exact Finset.sum_congr rfl fun X _ => (h1 X).2
  have hΩ_int : Integrable (fun ω => ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2)
      (allMeasure (HubbardTexture.T3 L) (HubbardTexture.T3 L)) ∧
      (∫ ω, (∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) ∂allMeasure _ _) =
        ∑ x ∈ Ω, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    rw [← hΩ_vac]
    have h1 : ∀ Y x, Integrable (fun ω => ‖amp sg (F_of ω) Y x‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖amp sg (F_of ω) Y x‖ ^ 2 ∂allMeasure _ _) = sqn (amp sg f Y x) := by
      intro Y x
      have heq : ∀ ω, amp sg (F_of ω) Y x = ampl (cellIdx l v) (insert x Y) ω (amp sg f Y x) := by
        intro ω; unfold amp
        by_cases hx : x ∈ Y
        · simp [hx, ampl]
        · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [heq]
      refine integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) ?_
      intro σ hσ; unfold amp; by_cases hx : x ∈ Y
      · simp [hx]
      · simp only [ite_eq_right hx, Pi.smul_apply, hf_dummy (insert x Y) σ hσ, smul_zero]
    refine ⟨integrable_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1, ?_⟩
    rw [integral_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finsetSum _ fun x _ => (h1 Y x).1]
    exact Finset.sum_congr rfl fun x _ => (h1 Y x).2
  have hΩc_int : Integrable (fun ω => ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2)
      (allMeasure (HubbardTexture.T3 L) (HubbardTexture.T3 L)) ∧
      (∫ ω, (∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) ∂allMeasure _ _) =
        ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    rw [← hΩc_vac]
    have h1 : ∀ Y x, Integrable (fun ω => ‖amp sg (F_of ω) Y x‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖amp sg (F_of ω) Y x‖ ^ 2 ∂allMeasure _ _) = sqn (amp sg f Y x) := by
      intro Y x
      have heq : ∀ ω, amp sg (F_of ω) Y x = ampl (cellIdx l v) (insert x Y) ω (amp sg f Y x) := by
        intro ω; unfold amp
        by_cases hx : x ∈ Y
        · simp [hx, ampl]
        · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [heq]
      refine integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) ?_
      intro σ hσ; unfold amp; by_cases hx : x ∈ Y
      · simp [hx]
      · simp only [ite_eq_right hx, Pi.smul_apply, hf_dummy (insert x Y) σ hσ, smul_zero]
    refine ⟨integrable_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1, ?_⟩
    rw [integral_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finsetSum _ fun x _ => (h1 Y x).1]
    exact Finset.sum_congr rfl fun x _ => (h1 Y x).2
  have hSex_int : Integrable (fun ω => S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i))
      (allMeasure (HubbardTexture.T3 L) (HubbardTexture.T3 L)) := by
    have heq : (fun ω => S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i)) =
        fun ω => (∑ i : Fin nW, formQ .d3 (thetaVal .d3) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i)) -
          μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) +
          ((∑ i : Fin nW, ((liftTorusBox .d3 L (center i) (Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i))).card : ℝ)) *
            ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p) * S_of ω := by
      funext ω
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin nW,
          S_of ω * HubbardFerro.excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
          formQ .d3 (thetaVal .d3) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i) -
            μ * (∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
            S_of ω * (((liftTorusBox .d3 L (center i) (Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i))).card : ℝ) *
              ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p) := fun i => by
        unfold HubbardFerro.excessX
        rw [mul_add, mul_sub, ← formQ_smul_real, (hΓ_all ω i).2.2.1, mul_left_comm (S_of ω) μ,
          (hΓ_all ω i).2.2.2]
      have hS_sum : ∑ i : Fin nW, S_of ω * HubbardFerro.excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
          (∑ i : Fin nW, formQ .d3 (thetaVal .d3) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i)) -
          μ * (∑ i : Fin nW, ∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
          S_of ω * ((∑ i : Fin nW, ((liftTorusBox .d3 L (center i) (Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i))).card : ℝ)) *
            ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p) := by
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hS_sum]
      have htr : ∑ i : Fin nW, ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω,
          η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2 =
          ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, hηsq x, one_mul]
      rw [htr]; ring
    rw [heq]
    refine ((integrable_finsetSum _ fun i _ =>
      measurable_formQ_windowGammaRaw .d3 n₀ s₀ (cellIdx l v) sg f (center i) (η i) _).sub
      (hΩ_int.1.const_mul μ)).add (hS_int.1.const_mul _)
  let cV : ℝ := (1 + 3 * δ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ)
  have hI_lhs : (∫ ω, (μ * (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) -
        cV * S_of ω +
        S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i)) ∂allMeasure _ _) =
      μ * (h : ℝ) - cV +
        ∫ ω, S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ∂allMeasure _ _ := by
    have h1 : Integrable (fun ω => μ * ∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)
        (allMeasure _ _) := hmass_int.1.const_mul μ
    have h2 : Integrable (fun ω => cV * S_of ω) (allMeasure _ _) := hS_int.1.const_mul cV
    have h12 : Integrable (fun ω => μ * ∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 - cV * S_of ω)
        (allMeasure _ _) := h1.sub h2
    rw [integral_add h12 hSex_int, integral_sub h1 h2, integral_const_mul, integral_const_mul,
      hmass_int.2, hS_int.2, mul_one]
  have hI_rhs : (∫ ω, ((1 + δ) * (1 + K * δ) * HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω +
        ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        Q₀ * ε ^ 2 * (∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2)) ∂allMeasure _ _) =
      (1 + δ) * (1 + K * δ) * (∫ ω, HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω ∂allMeasure _ _) +
        ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 * (h : ℝ) +
        Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have ha : Integrable (fun ω => (1 + δ) * (1 + K * δ) *
        HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω) (allMeasure _ _) := hI_br.const_mul _
    have hd' : Integrable (fun ω => ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 *
        (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)) (allMeasure _ _) :=
      hmass_int.1.const_mul _
    have he' : Integrable (fun ω => Q₀ * ε ^ 2 *
        (∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2)) (allMeasure _ _) :=
      hΩc_int.1.const_mul _
    have had : Integrable (fun ω => (1 + δ) * (1 + K * δ) *
        HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω +
        ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)) (allMeasure _ _) := ha.add hd'
    rw [integral_add had he', integral_add ha hd',
      integral_const_mul, integral_const_mul, integral_const_mul, hmass_int.2, hΩc_int.2]
  have hint_lhs : Integrable (fun ω =>
      μ * (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) -
        cV * S_of ω +
        S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i))
      (allMeasure (HubbardTexture.T3 L) (HubbardTexture.T3 L)) :=
    ((hmass_int.1.const_mul μ).sub (hS_int.1.const_mul cV)).add hSex_int
  have hint_rhs : Integrable (fun ω =>
      (1 + δ) * (1 + K * δ) * HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω +
        ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        Q₀ * ε ^ 2 * (∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2))
      (allMeasure (HubbardTexture.T3 L) (HubbardTexture.T3 L)) :=
    ((hI_br.const_mul _).add (hmass_int.1.const_mul _)).add (hΩc_int.1.const_mul _)
  have hI := integral_mono hint_lhs hint_rhs hpoint
  rw [hI_lhs, hI_rhs] at hI
  have hR1 : (1 + δ) * (1 + K * δ) * ∫ ω, HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω ∂allMeasure _ _ ≤
      (1 + δ) * (1 + K * δ) * ((1 + C_br2 * δ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ +
        C_br2 * δ * ε ^ 2 * (h : ℝ)) :=
    mul_le_mul_of_nonneg_left hE_br (by positivity)
  have hcK : (1 + δ) * (1 + K * δ) * (1 + C_br2 * δ) ≤ 1 + C_tot * δ := by
    have hKδ1 : K * δ ≤ 1 := by have := (lt_div_iff₀ hK0).1 hδK; linarith
    have h12 : (1 + δ) * (1 + K * δ) ≤ 1 + (K + 3) * δ := by nlinarith only [hδ, hδ1, hK, hKδ1]
    have h123 : (1 + δ) * (1 + K * δ) * (1 + C_br2 * δ) ≤ (1 + (K + 3) * δ) * (1 + C_br2 * δ) :=
      mul_le_mul_of_nonneg_right h12 (by positivity)
    have h6 : (K + 3) * δ * (C_br2 * δ) ≤ (K + 3) * C_br2 * δ := by
      have : 0 ≤ (K + 3) * C_br2 * δ := by positivity
      nlinarith only [hδ1, this]
    have h7 : (K + 3 + C_br2 + (K + 3) * C_br2) * δ ≤ C_tot * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ.le
      dsimp only [C_tot]; nlinarith only [hK, hC_br2]
    linarith only [h123, h6, h7]
  have hcE : (1 + δ) * (1 + K * δ) * (C_br2 * δ) + ((1 + δ) * K * δ + 3 * δ) ≤ C_tot * δ := by
    have hKδ1 : K * δ ≤ 1 := by have := (lt_div_iff₀ hK0).1 hδK; linarith
    have h12 : (1 + δ) * (1 + K * δ) ≤ 4 := by nlinarith only [hδ, hδ1, hK, hKδ1]
    have h1 : (1 + δ) * (1 + K * δ) * (C_br2 * δ) ≤ 4 * C_br2 * δ := by
      have : 0 ≤ C_br2 * δ := by positivity
      nlinarith only [h12, this]
    have h4 : (1 + δ) * K * δ ≤ 2 * K * δ := by
      have : 0 ≤ K * δ := by positivity
      nlinarith only [hδ1, this]
    have h5 : (4 * C_br2 + 2 * K + 3) * δ ≤ C_tot * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ.le
      dsimp only [C_tot]; nlinarith only [hK, hC_br2]
    linarith only [h1, h4, h5]
  -- Apply odd-L gauge bound hφ_kin
  have hodd_err : (1 + 1 / t_odd) * (Dim.d3.toReal * (Real.pi / (L : ℝ)) ^ 2) ≤ (ζ / 8) * ε ^ 2 := by
    have hCodd_le : C_odd ≤ C₁ := (le_max_right _ _).trans (le_max_right _ _)
    have hL_ge : C_odd / ε ≤ (L : ℝ) := (div_le_div_of_nonneg_right hCodd_le hε.le).trans hL
    have hCodd_gt : Real.sqrt ((1 + 1 / t_odd) * (3 * Real.pi ^ 2) / (ζ / 8)) ≤ C_odd := by
      dsimp only [C_odd]; linarith
    have hCsq : (1 + 1 / t_odd) * (3 * Real.pi ^ 2) / (ζ / 8) ≤ C_odd ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hCodd_gt 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    have h1 : (C_odd / ε) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge 2
    rw [div_pow] at h1
    have h2 : (1 + 1 / t_odd) * (3 * Real.pi ^ 2) ≤ (ζ / 8) * C_odd ^ 2 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ζ / 8)).mp hCsq; linarith
    have h3 : (1 + 1 / t_odd) * (Dim.d3.toReal * (Real.pi / (L : ℝ)) ^ 2) =
        ((1 + 1 / t_odd) * (3 * Real.pi ^ 2)) / (L : ℝ) ^ 2 := by
      norm_num [Dim.toReal]; ring
    rw [h3, div_le_iff₀ (by positivity)]
    have h4 : (ζ / 8) * ε ^ 2 * (L : ℝ) ^ 2 ≥ (ζ / 8) * C_odd ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ζ / 8)
      have heq : ζ / 8 * (C_odd ^ 2 / ε ^ 2) * ε ^ 2 = ζ / 8 * C_odd ^ 2 := by field_simp
      have heq2 : ζ / 8 * ((L : ℝ) ^ 2) * ε ^ 2 = ζ / 8 * ε ^ 2 * (L : ℝ) ^ 2 := by ring
      have := mul_le_mul_of_nonneg_right this (sq_nonneg ε)
      linarith
    linarith
  let K_op := projectionOp (Site 3 L) * hoppingOp (torusGraph 3 L) *
    projectionOp (Site 3 L) + ((2 * Dim.d3.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
  have hKop_nn' : 0 ≤ (⟪ψ, K_op ψ⟫_ℂ).re := hKop_nn
  have hInt_final :
      μ * (h : ℝ) - (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) -
        ζ * ε ^ 2 * (h : ℝ) +
        ∫ ω, S_of ω * ∑ i : Fin nW, HubbardFerro.excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ∂allMeasure _ _ ≤
      (1 + ζ) * (⟪ψ, K_op ψ⟫_ℂ).re + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have h3δ : cV ≤
        (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) := by
      have : 3 * δ ≤ ζ := by
        have : 3 * δ ≤ C_tot * δ := by
          have : (3 : ℝ) ≤ C_tot := by dsimp only [C_tot]; nlinarith only [hK, hC_br2]
          exact mul_le_mul_of_nonneg_right this hδ.le
        linarith
      have hL1 : 0 ≤ fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) := by
        unfold fermiL1 unitBallVol Dim.toReal; positivity
      have := mul_le_mul_of_nonneg_right (show 1 + 3 * δ ≤ 1 + ζ by linarith) hL1
      dsimp only [cV]; linarith
    have hprod_le : (1 + C_tot * δ) * (1 + t_odd) ≤ 1 + ζ := by
      dsimp only [t_odd]; nlinarith only [hCtot_δ, hζ, hζ1, hC_tot, hδ]
    have herr_le : C_tot * δ + (1 + C_tot * δ) * (ζ / 8) ≤ ζ := by
      nlinarith only [hCtot_δ, hζ, hζ1, hC_tot, hδ]
    have hRHS_kin : (1 + C_tot * δ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ +
        C_tot * δ * ε ^ 2 * (h : ℝ) ≤
        (1 + ζ) * (⟪ψ, K_op ψ⟫_ℂ).re + ζ * ε ^ 2 * (h : ℝ) := by
      have h1 : (1 + C_tot * δ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ ≤
          (1 + C_tot * δ) * (1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re +
          (1 + C_tot * δ) * (ζ / 8) * (ε ^ 2 * (h : ℝ)) := by
        have h1a : (1 + C_tot * δ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ ≤
            (1 + C_tot * δ) * ((1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re + (ζ / 8) * ε ^ 2 * (h : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h2 := mul_le_mul_of_nonneg_right hodd_err (Nat.cast_nonneg h)
          have hφ_kin' : kin (stdSign (Site 3 L)) (torusGraph 3 L) φ ≤
              (1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re +
              (1 + 1 / t_odd) * (Dim.d3.toReal * (Real.pi / (L : ℝ)) ^ 2) * (h : ℝ) := hφ_kin
          linarith only [hφ_kin', h2]
        have h1b : (1 + C_tot * δ) * ((1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re + (ζ / 8) * ε ^ 2 * (h : ℝ)) =
            (1 + C_tot * δ) * (1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re +
            (1 + C_tot * δ) * (ζ / 8) * (ε ^ 2 * (h : ℝ)) := by ring
        linarith only [h1a, h1b]
      have h3 := mul_le_mul_of_nonneg_right hprod_le hKop_nn'
      have h4 := mul_le_mul_of_nonneg_right herr_le (show 0 ≤ ε ^ 2 * (h : ℝ) by positivity)
      have h5 : (C_tot * δ + (1 + C_tot * δ) * (ζ / 8)) * (ε ^ 2 * (h : ℝ)) =
          C_tot * δ * ε ^ 2 * (h : ℝ) + (1 + C_tot * δ) * (ζ / 8) * (ε ^ 2 * (h : ℝ)) := by ring
      have h6 : ζ * (ε ^ 2 * (h : ℝ)) = ζ * ε ^ 2 * (h : ℝ) := by ring
      linarith only [h1, h3, h4, h5, h6]
    have hK_step : (1 + δ) * (1 + K * δ) * ((1 + C_br2 * δ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ +
          C_br2 * δ * ε ^ 2 * (h : ℝ)) +
        ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 * (h : ℝ) ≤
        (1 + C_tot * δ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ + C_tot * δ * ε ^ 2 * (h : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hcK hK_nn
      have h2 := mul_le_mul_of_nonneg_right hcE (show 0 ≤ ε ^ 2 * (h : ℝ) by positivity)
      linarith only [h1, h2]
    linarith only [hI, hR1, hK_step, hRHS_kin, h3δ]
  have hlL_nat : l ≤ L := by
    have h1 : (l : ℝ) ≤ (L : ℝ) := by
      calc (l : ℝ) = 1 * (l : ℝ) := (one_mul _).symm
        _ ≤ C₂ * (l : ℝ) := mul_le_mul_of_nonneg_right hC₂ hl_pos.le
        _ ≤ (L : ℝ) := hlL_C₂
    exact_mod_cast h1
  have h2l : 2 * (l : ℝ) ≤ ξ_diam / ε := by
    have hD_ge : 2 / ξ_diam ≤ D_ob * A' + D_ob + C₂ + 2 * A' + 2 / ξ_diam := by
      linarith [mul_nonneg hD_ob.le hA'0.le, hD_ob, hC₂0, hA'0]
    have h1 : (2 / ξ_diam) * ε * (l : ℝ) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD_ge hε.le) hl_pos.le) hs2_sc
    rw [le_div_iff₀ hε]
    have h2 := mul_le_mul_of_nonneg_left h1 hξd.le
    have h3 : ξ_diam * ((2 / ξ_diam) * ε * (l : ℝ)) = 2 * (l : ℝ) * ε := by field_simp [hξd.ne']
    linarith
  obtain ⟨mL, pw, χ_tor, Γ, B_flip, ρ_hole, nCell, cellOf, cellDir,
      hpw0, hpw1, hχn, hΓa, hVan, hρh, hhsP, hΓf, hcDn, hcDeq, hdiam, hflipC, hspinL, hEx_eq⟩ :=
    extract_discrete_rich .d3 L h s₀ nW n₀ l ε μ ξ_diam hε hξd hl1 hlL_nat h2l
      ψ Ω center side η (fun i => ⟨(hside i).1, (hside i).2.2⟩) hη01 hηsupp
      v f hf_dummy hφ_sqn (fun X I_W => hφ_spinSq (cellIdx l v) X I_W) hF_supp hS_int
      (HubbardTexture.cbar l v) (fun _ _ _ => rfl) hSex_int
  refine ⟨mL, pw, χ_tor, Γ, B_flip, ρ_hole, nCell, cellOf, cellDir,
    hpw0, hpw1, hχn, hΓa, hVan, hρh, hhsP, hΓf, hcDn, hcDeq, hdiam, hflipC, hspinL, ?_⟩
  exact le_trans (le_of_eq (congrArg _ hEx_eq)) hInt_final



/-! ## Section 3: Dimension-generic pure-state bundle & spectral flattening -/

private lemma pure_rich_of_dim (d : Dim) (ζ c_min c_max ξ_diam ℓ' : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hcmin : 0 < c_min) (hcmax : c_min ≤ c_max)
    (hξd : 0 < ξ_diam) (hℓ' : 0 < ℓ') :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (η_max : ℝ) (μ_max : ℝ → ℝ),
        0 < η_max → (∀ r, 0 < r → 0 < μ_max r) →
        ∃ η_scale ε₀ C₁ C_box Q₀ : ℝ,
          0 < η_scale ∧ η_scale ≤ η_max ∧
          0 < ε₀ ∧ c_max * ε₀ ^ 2 ≤ μ_max η_scale ∧
          0 < C₁ ∧ 0 < C_box ∧ 0 < Q₀ ∧
          ∀ (R μ : ℝ) (L h s₀ : ℕ) [NeZero L]
            (ψ : Fock (Site d.toNat L × Fin 2))
            (Ω : Finset (Site d.toNat L)),
            0 < R → 1 / R ≤ ε₀ → C₁ * R ≤ (L : ℝ) →
            c_min * (1 / R) ^ 2 ≤ μ → μ ≤ c_max * (1 / R) ^ 2 →
            1 ≤ s₀ →
            η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) →
            Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale →
            1 ≤ h → h ≤ torusSites d L →
            ψ ∈ projectedSpace (Site d.toNat L) →
            ψ ∈ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
            ‖ψ‖ = 1 →
            ∃ (nW : ℕ)
              (center : Fin nW → Site d.toNat L)
              (side : Fin nW → ℝ)
              (η : Fin nW → Site d.toNat L → ℝ)
              (mL : ℕ) (pw : Fin mL → ℝ)
              (χ_tor : Fin mL → Site d.toNat L → Fin 2 → ℂ)
              (Γ : Fin mL → (i : Fin nW) →
                let Qi := windowBox d L R (side i / R) (center i)
                let Ωzi := liftTorusBox d L (center i) (Ω ∩ Qi)
                Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ)
              (B_flip : Fin mL → Finset (Site d.toNat L))
              (ρ_hole : Fin mL → Module.End ℂ (Fock (Site d.toNat L)))
              (nCell : ℕ)
              (cellOf : Site d.toNat L → Fin nCell)
              (cellDir : Fin mL → Fin nCell → Fin 3 → ℝ),
              let Qi := fun i => windowBox d L R (side i / R) (center i)
              let Ωzi := fun i => liftTorusBox d L (center i) (Ω ∩ Qi i)
              let χ := fun ω i (z : Fin d.toNat → ℤ) => χ_tor ω (fun j => center i j + (z j : ZMod L))
              (∀ i, 0 < side i ∧ side i < (L : ℝ) / 2) ∧
              (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) ∧
              (∀ x, ∑ i, (η i x) ^ 2 = 1) ∧
              (∀ i x, η i x ≠ 0 → x ∈ Qi i) ∧
              (∑ i, ((Qi i).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + ζ ∧
              ((Finset.univ.filter fun x : Site d.toNat L =>
                  ¬∃ i, ∀ y ∈ windowBox d L R ℓ' x, η i y = 1).card : ℝ) /
                (torusSites d L : ℝ) ≤ ζ ∧
              (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
              (∀ ω x, ∑ a : Fin 2, ‖χ_tor ω x a‖ ^ 2 = 1) ∧
              (∀ ω i, IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
              (∀ ω i, VanishesOn (liftTorusBox d L (center i) (B_flip ω ∩ Ω ∩ Qi i)) (Γ ω i)) ∧
              (∀ ω, (ρ_hole ω).IsPositive ∧ LinearMap.trace ℂ _ (ρ_hole ω) = 1 ∧
                LinearMap.range (ρ_hole ω) ≤ electronSector (Site d.toNat L) h) ∧
              (∀ X : Finset (Site d.toNat L),
                holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X =
                  ∑ ω, pw ω * basisProb (ρ_hole ω) X) ∧
              (∀ ω (i : Fin nW) (p q : ↥(Ωzi i) × Fin 2),
                let xp : Site d.toNat L := fun j => center i j + (p.1.1 j : ZMod L)
                let xq : Site d.toNat L := fun j => center i j + (q.1.1 j : ZMod L)
                Γ ω i p q =
                  (η i xp : ℂ) * χ_tor ω xp p.2 *
                    LinearMap.trace ℂ (Fock (Site d.toNat L))
                      (create xq * annihilate xp * ρ_hole ω) *
                    (η i xq : ℂ) * conj (χ_tor ω xq q.2)) ∧
              (∀ ω c, ∑ a : Fin 3, (cellDir ω c a) ^ 2 = 1) ∧
              (∀ ω x, cellDir ω (cellOf x) = blochVec (χ_tor ω x)) ∧
              (∀ c (x y : Site d.toNat L), cellOf x = c → cellOf y = c →
                (torusMaxDist x y : ℝ) ≤ ξ_diam * R) ∧
              (∀ ω (X : Finset (Site d.toNat L)), basisProb (ρ_hole ω) X ≠ 0 →
                ∀ c : Fin nCell,
                  2 * ((Finset.univ.filter fun x => cellOf x = c ∧ x ∈ B_flip ω).card) ≤
                    (Finset.univ.filter fun x => cellOf x = c ∧ x ∉ X).card) ∧
              (∀ (X : Finset (Site d.toNat L)) (I_W : Finset (Fin nCell)),
                let Dc := fun c => Finset.univ.filter fun x : Site d.toNat L => cellOf x = c
                let W_inner := I_W.biUnion Dc
                (∑ ω, pw ω * basisProb (ρ_hole ω) X *
                  (∑ a : Fin 3,
                    (∑ c ∈ I_W,
                      ((((Dc c \ X).card : ℝ) / 2 -
                        ((Dc c ∩ B_flip ω).card : ℝ) + 1) *
                        cellDir ω c a)) ^ 2)) -
                  (∑ c ∈ I_W, (((Dc c \ X).card : ℝ) / 2 + 1) ^ 2) *
                    holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X ≤
                stateExpect (holeSetProj X * boxSpinSq W_inner * holeSetProj X)
                  (HubbardCoexistence.Phys.pureOp ψ)) ∧
              μ * (h : ℝ) - (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) -
                ζ * (1 / R) ^ 2 * (h : ℝ) +
                ∑ ω, pw ω * ∑ i, HubbardFerro.excessX d n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) ≤
              (1 + ζ) * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) +
                Q₀ * (1 / R) ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) (HubbardCoexistence.Phys.pureOp ψ) := by
  have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
  cases d with
  | d2 =>
    obtain ⟨n₀, δ_win, hn₀, hδ_win, hδ_win_le, hpure⟩ :=
      retained_excess_pure_2d_rich ζ c_min c_max ξ_diam hζ hζ1 hcmin hcmax hξd
    obtain ⟨C_win, C_box, hC_win, hC_box, hcov⟩ :=
      windowBox_cover .d2 δ_win ℓ' hδ_win (hδ_win_le.trans hζ1) hℓ'
    refine ⟨n₀, hn₀, fun η_max μ_max hηmax hμmax => ?_⟩
    obtain ⟨η_scale, ε₀_p, C₁_p, Q₀, hηs, hηs_max, hε₀_p, hε₀_μ, hC₁_p, hQ₀, hpure⟩ :=
      hpure η_max C_box μ_max hηmax hC_box hμmax
    let ε₀ : ℝ := min ε₀_p (min 1 (η_scale / ((2 : ℝ) ^ n₀ * Real.sqrt c_max)))
    let C₁ : ℝ := max C₁_p C_win
    have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; positivity
    have hε₀_le_p : ε₀ ≤ ε₀_p := min_le_left _ _
    have hε₀_μ' : c_max * ε₀ ^ 2 ≤ μ_max η_scale :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε₀.le hε₀_le_p 2) hcmax0.le).trans hε₀_μ
    have hC₁ : 0 < C₁ := lt_of_lt_of_le hC₁_p (le_max_left _ _)
    refine ⟨η_scale, ε₀, C₁, C_box, Q₀, hηs, hηs_max, hε₀, hε₀_μ', hC₁, hC_box, hQ₀, ?_⟩
    intro R μ L h s₀ _ ψ Ω hR hRε hL hμlo hμhi hs₀ hs1 hs2 hh1 hhN hψP hψE hψ1
    set ε : ℝ := 1 / R
    have hε : 0 < ε := by positivity
    have hε_p : ε ≤ ε₀_p := hRε.trans hε₀_le_p
    have hε_1 : ε ≤ 1 := hRε.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1ε : 1 / ε = R := one_div_one_div R
    have hL_div : C₁ / ε ≤ (L : ℝ) := by
      have : C₁ / ε = C₁ * R := by dsimp only [ε]; field_simp [hR.ne']
      linarith
    have hL_p : C₁_p / ε ≤ (L : ℝ) := (div_le_div_of_nonneg_right (le_max_left _ _) hε.le).trans hL_div
    have hL_w : C_win / ε ≤ (L : ℝ) := (div_le_div_of_nonneg_right (le_max_right _ _) hε.le).trans hL_div
    obtain ⟨nW, center, side, η, hside, hη01, hηsq, hηsupp, hηgrad, hvol, hΩcov, hplat⟩ :=
      hcov ε L Ω hε hε_1 hL_w
    let Q_of : Fin nW → Finset (Site 2 L) := fun i => windowBox .d2 L R (side i / R) (center i)
    have hQ_eq : ∀ i, Q_of i = windowBox .d2 L (1 / ε) (side i * ε) (center i) := fun i => by
      dsimp only [Q_of, ε]; rw [one_div_one_div, mul_one_div]
    have hΩcov' : (∑ i, ((Ω ∩ Q_of i).card : ℝ)) ≤ (1 + δ_win) * (Ω.card : ℝ) := by
      simp_rw [hQ_eq]; exact hΩcov
    have hvol' : (∑ i, ((Q_of i).card : ℝ)) / (torusSites .d2 L : ℝ) ≤ 1 + δ_win := by
      simp_rw [hQ_eq]; exact hvol
    have hplat' : ((Finset.univ.filter fun x : Site Dim.d2.toNat L =>
        ¬∃ i, ∀ y ∈ windowBox .d2 L R ℓ' x, η i y = 1).card : ℝ) / (torusSites .d2 L : ℝ) ≤ δ_win := by
      have hcard : (Finset.univ.filter fun x : Site Dim.d2.toNat L =>
            ¬∃ i, ∀ y ∈ windowBox .d2 L R ℓ' x, η i y = 1).card =
          (Finset.univ.filter fun x : Site Dim.d2.toNat L =>
            ¬∃ i, ∀ y ∈ windowBox .d2 L (1 / ε) ℓ' x, η i y = 1).card :=
        congrArg Finset.card (by ext x; simp [h1ε])
      rw [hcard]; exact hplat
    obtain ⟨mL, pw, χ_tor, Γ, B_flip, ρ_hole, nCell, cellOf, cellDir,
        hpw0, hpw1, hχn, hΓa, hVan, hρh, hhsP, hΓf, hcDn, hcDeq, hdiam, hflipC, hspinL, hineq⟩ :=
      hpure ε μ L h s₀ nW ψ Ω center side η Q_of hQ_eq hε hε_p hL_p hμlo hμhi hs₀ hs1 hs2
        hh1 hhN hψP hψE hψ1 hside hη01 hηsq (fun i x hx => by rw [hQ_eq i]; exact hηsupp i x hx)
        hηgrad hΩcov'
    refine ⟨nW, center, side, η, mL, pw, χ_tor, Γ, B_flip, ρ_hole, nCell, cellOf, cellDir,
      fun i => ⟨(hside i).1, (hside i).2.2⟩, hη01, hηsq,
      fun i x hx => by change x ∈ Q_of i; rw [hQ_eq i]; exact hηsupp i x hx,
      hvol'.trans (by linarith),
      hplat'.trans hδ_win_le,
      hpw0, hpw1, hχn, hΓa, hVan, hρh, hhsP, hΓf, hcDn, hcDeq,
      fun c x y hx hy => (hdiam c x y hx hy).trans_eq (by dsimp only [ε]; field_simp [hR.ne']),
      hflipC, hspinL, ?_⟩
    simp_rw [stateExpect_pureOp]
    exact hineq
  | d3 =>
    obtain ⟨n₀, δ_win, hn₀, hδ_win, hδ_win_le, hpure⟩ :=
      retained_excess_pure_3d_rich ζ c_min c_max ξ_diam hζ hζ1 hcmin hcmax hξd
    obtain ⟨C_win, C_box, hC_win, hC_box, hcov⟩ :=
      windowBox_cover .d3 δ_win ℓ' hδ_win (hδ_win_le.trans hζ1) hℓ'
    refine ⟨n₀, hn₀, fun η_max μ_max hηmax hμmax => ?_⟩
    obtain ⟨η_scale, ε₀_p, C₁_p, Q₀, hηs, hηs_max, hε₀_p, hε₀_μ, hC₁_p, hQ₀, hpure⟩ :=
      hpure η_max C_box μ_max hηmax hC_box hμmax
    let ε₀ : ℝ := min ε₀_p (min 1 (η_scale / ((2 : ℝ) ^ n₀ * Real.sqrt c_max)))
    let C₁ : ℝ := max C₁_p C_win
    have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; positivity
    have hε₀_le_p : ε₀ ≤ ε₀_p := min_le_left _ _
    have hε₀_μ' : c_max * ε₀ ^ 2 ≤ μ_max η_scale :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε₀.le hε₀_le_p 2) hcmax0.le).trans hε₀_μ
    have hC₁ : 0 < C₁ := lt_of_lt_of_le hC₁_p (le_max_left _ _)
    refine ⟨η_scale, ε₀, C₁, C_box, Q₀, hηs, hηs_max, hε₀, hε₀_μ', hC₁, hC_box, hQ₀, ?_⟩
    intro R μ L h s₀ _ ψ Ω hR hRε hL hμlo hμhi hs₀ hs1 hs2 hh1 hhN hψP hψE hψ1
    set ε : ℝ := 1 / R
    have hε : 0 < ε := by positivity
    have hε_p : ε ≤ ε₀_p := hRε.trans hε₀_le_p
    have hε_1 : ε ≤ 1 := hRε.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1ε : 1 / ε = R := one_div_one_div R
    have hL_div : C₁ / ε ≤ (L : ℝ) := by
      have : C₁ / ε = C₁ * R := by dsimp only [ε]; field_simp [hR.ne']
      linarith
    have hL_p : C₁_p / ε ≤ (L : ℝ) := (div_le_div_of_nonneg_right (le_max_left _ _) hε.le).trans hL_div
    have hL_w : C_win / ε ≤ (L : ℝ) := (div_le_div_of_nonneg_right (le_max_right _ _) hε.le).trans hL_div
    obtain ⟨nW, center, side, η, hside, hη01, hηsq, hηsupp, hηgrad, hvol, hΩcov, hplat⟩ :=
      hcov ε L Ω hε hε_1 hL_w
    let Q_of : Fin nW → Finset (Site 3 L) := fun i => windowBox .d3 L R (side i / R) (center i)
    have hQ_eq : ∀ i, Q_of i = windowBox .d3 L (1 / ε) (side i * ε) (center i) := fun i => by
      dsimp only [Q_of, ε]; rw [one_div_one_div, mul_one_div]
    have hΩcov' : (∑ i, ((Ω ∩ Q_of i).card : ℝ)) ≤ (1 + δ_win) * (Ω.card : ℝ) := by
      simp_rw [hQ_eq]; exact hΩcov
    have hvol' : (∑ i, ((Q_of i).card : ℝ)) / (torusSites .d3 L : ℝ) ≤ 1 + δ_win := by
      simp_rw [hQ_eq]; exact hvol
    have hplat' : ((Finset.univ.filter fun x : Site Dim.d3.toNat L =>
        ¬∃ i, ∀ y ∈ windowBox .d3 L R ℓ' x, η i y = 1).card : ℝ) / (torusSites .d3 L : ℝ) ≤ δ_win := by
      have hcard : (Finset.univ.filter fun x : Site Dim.d3.toNat L =>
            ¬∃ i, ∀ y ∈ windowBox .d3 L R ℓ' x, η i y = 1).card =
          (Finset.univ.filter fun x : Site Dim.d3.toNat L =>
            ¬∃ i, ∀ y ∈ windowBox .d3 L (1 / ε) ℓ' x, η i y = 1).card :=
        congrArg Finset.card (by ext x; simp [h1ε])
      rw [hcard]; exact hplat
    obtain ⟨mL, pw, χ_tor, Γ, B_flip, ρ_hole, nCell, cellOf, cellDir,
        hpw0, hpw1, hχn, hΓa, hVan, hρh, hhsP, hΓf, hcDn, hcDeq, hdiam, hflipC, hspinL, hineq⟩ :=
      hpure ε μ L h s₀ nW ψ Ω center side η Q_of hQ_eq hε hε_p hL_p hμlo hμhi hs₀ hs1 hs2
        hh1 hhN hψP hψE hψ1 hside hη01 hηsq (fun i x hx => by rw [hQ_eq i]; exact hηsupp i x hx)
        hηgrad hΩcov'
    refine ⟨nW, center, side, η, mL, pw, χ_tor, Γ, B_flip, ρ_hole, nCell, cellOf, cellDir,
      fun i => ⟨(hside i).1, (hside i).2.2⟩, hη01, hηsq,
      fun i x hx => by change x ∈ Q_of i; rw [hQ_eq i]; exact hηsupp i x hx,
      hvol'.trans (by linarith),
      hplat'.trans hδ_win_le,
      hpw0, hpw1, hχn, hΓa, hVan, hρh, hhsP, hΓf, hcDn, hcDeq,
      fun c x y hx hy => (hdiam c x y hx hy).trans_eq (by dsimp only [ε]; field_simp [hR.ne']),
      hflipC, hspinL, ?_⟩
    simp_rw [stateExpect_pureOp]
    exact hineq

private lemma stateExpect_sum_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} (s : Finset α) (p : α → ℝ) (σ : α → Module.End ℂ (Fock ι))
    (A : Module.End ℂ (Fock ι)) :
    stateExpect A (∑ a ∈ s, (p a : ℂ) • σ a) = ∑ a ∈ s, p a * stateExpect A (σ a) := by
  unfold stateExpect
  rw [Finset.mul_sum, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma holeSetProb_sum_real_smul {V : Type*} [Fintype V] [DecidableEq V]
    {α : Type*} (s : Finset α) (p : α → ℝ) (σ : α → Module.End ℂ (Fock (V × Fin 2)))
    (X : Finset V) :
    holeSetProb (∑ a ∈ s, (p a : ℂ) • σ a) X = ∑ a ∈ s, p a * holeSetProb (σ a) X := by
  unfold holeSetProb basisProb
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs
  · rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
  · simp

private lemma flatten_pure_ensemble {V : Type*} [Fintype V] [DecidableEq V]
    {K : Submodule ℂ (Fock (V × Fin 2))}
    (M : ℕ) (w : Fin M → ℝ) (ρs : Fin M → Module.End ℂ (Fock (V × Fin 2)))
    (Ωs : Fin M → Finset V)
    (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (hρs : ∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧ LinearMap.range (ρs s) ≤ K) :
    ∃ (M' : ℕ) (w' : Fin M' → ℝ) (ψ' : Fin M' → Fock (V × Fin 2)) (Ωs' : Fin M' → Finset V),
      (∀ s, 0 ≤ w' s) ∧ (∑ s, w' s = 1) ∧
      (∀ s, ‖ψ' s‖ = 1 ∧ ψ' s ∈ K) ∧
      (∀ A : Module.End ℂ (Fock (V × Fin 2)),
        ∑ s, w' s * stateExpect A (HubbardCoexistence.Phys.pureOp (ψ' s)) =
          ∑ s, w s * stateExpect A (ρs s)) ∧
      (∀ X : Finset V,
        ∑ s, w' s * holeSetProb (HubbardCoexistence.Phys.pureOp (ψ' s)) X =
          ∑ s, w s * holeSetProb (ρs s) X) ∧
      (∑ s, w' s * ((Ωs' s).card : ℝ) = ∑ s, w s * ((Ωs s).card : ℝ)) ∧
      (∑ s, w' s * ∑ x ∈ (Ωs' s)ᶜ, stateExpect (emptyOp x) (HubbardCoexistence.Phys.pureOp (ψ' s)) =
        ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s)) := by
  classical
  have hdec : ∀ s : Fin M, ∃ (k : ℕ) (p : Fin k → ℝ) (ψ : Fin k → Fock (V × Fin 2)),
      (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧ (∀ a, ‖ψ a‖ = 1 ∧ ψ a ∈ K) ∧
      ρs s = ∑ a, (p a : ℂ) • HubbardCoexistence.Phys.pureOp (ψ a) := fun s =>
    density_spectral_decomp (hρs s).1 (hρs s).2.1 (hρs s).2.2
  choose k p ψ hp0 hp1 hψ hρeq using hdec
  let M' := Fintype.card (Σ s : Fin M, Fin (k s))
  let e : (Σ s : Fin M, Fin (k s)) ≃ Fin M' := Fintype.equivFin _
  let w' : Fin M' → ℝ := fun t => w (e.symm t).1 * p (e.symm t).1 (e.symm t).2
  let ψ' : Fin M' → Fock (V × Fin 2) := fun t => ψ (e.symm t).1 (e.symm t).2
  let Ωs' : Fin M' → Finset V := fun t => Ωs (e.symm t).1
  have hsum_e : ∀ (F : (Σ s : Fin M, Fin (k s)) → ℝ),
      ∑ t : Fin M', F (e.symm t) = ∑ s : Fin M, ∑ a : Fin (k s), F ⟨s, a⟩ := fun F => by
    rw [← e.sum_comp]
    have hcomp : (fun x : Σ s : Fin M, Fin (k s) => F (e.symm (e x))) = F :=
      funext fun x => congrArg F (e.symm_apply_apply x)
    rw [hcomp, Fintype.sum_sigma]
  refine ⟨M', w', ψ', Ωs', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; exact mul_nonneg (hw0 _) (hp0 _ _)
  · exact (hsum_e (fun x => w x.1 * p x.1 x.2)).trans (by
      simp_rw [← Finset.mul_sum, hp1, mul_one]; exact hw1)
  · intro t; exact hψ _ _
  · intro A
    refine (hsum_e (fun x => w x.1 * p x.1 x.2 *
      stateExpect A (HubbardCoexistence.Phys.pureOp (ψ x.1 x.2)))).trans ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hρeq s, stateExpect_sum_real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  · intro X
    refine (hsum_e (fun x => w x.1 * p x.1 x.2 *
      holeSetProb (HubbardCoexistence.Phys.pureOp (ψ x.1 x.2)) X)).trans ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hρeq s, holeSetProb_sum_real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  · refine (hsum_e (fun x => w x.1 * p x.1 x.2 * ((Ωs x.1).card : ℝ))).trans ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    calc ∑ a : Fin (k s), w s * p s a * ((Ωs s).card : ℝ)
        = (∑ a : Fin (k s), p s a) * (w s * ((Ωs s).card : ℝ)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = w s * ((Ωs s).card : ℝ) := by rw [hp1 s, one_mul]
  · refine (hsum_e (fun x => w x.1 * p x.1 x.2 * ∑ y ∈ (Ωs x.1)ᶜ,
      stateExpect (emptyOp y) (HubbardCoexistence.Phys.pureOp (ψ x.1 x.2)))).trans ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    have hinner : ∑ a : Fin (k s), w s * p s a *
        ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (HubbardCoexistence.Phys.pureOp (ψ s a)) =
        w s * ∑ x ∈ (Ωs s)ᶜ, ∑ a : Fin (k s), p s a *
          stateExpect (emptyOp x) (HubbardCoexistence.Phys.pureOp (ψ s a)) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hinner]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hρeq s, stateExpect_sum_real_smul]

/-! ## Section 4: Construction of `Sec7.Lem71Inputs d` -/

/-- Complete construction of the Section 7 Lemma 7.1 hypothesis bundle `Sec7.Lem71Inputs d`,
from Lean's three standard axioms alone. -/
theorem lem71Inputs (d : Dim) : HubbardSurface.Sec7.Lem71Inputs d where
  lemma_7_1 := by
    intro ξ ℓ' hξ hξ1 hℓ' η_bound hηb μ_bound hμb
    have hd_pos := dim_toReal_pos d
    have ha_pos := exchangeDensity_pos d
    have hκ_pos := kappaConst_pos d
    have hρ_pos := rhoStarConst_pos d
    have hρ_lt1 := rhoStar_lt_one d
    obtain ⟨C_ex, hCex_pos, hdop⟩ := tJ_doping_lower_of_cell_meas_cond d
    let ζ : ℝ := min ξ (ξ / (8 * (rhoStarConst d * (kappaConst d + 3) + 1)))
    have hζ_pos : 0 < ζ := lt_min hξ (by positivity)
    have hζ_le_ξ : ζ ≤ ξ := min_le_left _ _
    have hζ_le1 : ζ ≤ 1 := hζ_le_ξ.trans hξ1.le
    let τ : ℝ := min (exchangeDensity d.toNat / 2) (ξ / 8)
    have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
    have hτ_lt_a : τ < exchangeDensity d.toNat := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    obtain ⟨n₀, hn₀, hpure⟩ :=
      pure_rich_of_dim d ζ (kappaConst d) (kappaConst d) ξ ℓ' hζ_pos hζ_le1 hκ_pos le_rfl hξ hℓ'
    obtain ⟨η_scale, ε₀, C₁, C_box, Q₀, hηs_pos, hηs_le, hε₀_pos, hε₀_sq, hC₁_pos, hCbox_pos, hQ₀_pos, hmain⟩ :=
      hpure (η_bound n₀) (μ_bound n₀) (hηb n₀ hn₀) (fun r hr => hμb n₀ r hn₀ hr)
    let l_of : ℝ → ℕ := fun R => Nat.floor (R ^ ((d.toReal + 1) / (2 * d.toReal)))
    let q_of : ℝ → ℕ := fun R => Nat.ceil (Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R))
    obtain ⟨h1l, h1q, hl2R2, hRq_ld, hlR⟩ := cell_scales_tendsto d
    have hev : ∀ᶠ R : ℝ in atTop,
        1 ≤ R ∧
        1 / R ≤ ε₀ ∧
        C₁ ≤ R ∧
        Real.sqrt (kappaConst d) * (2 : ℝ) ^ n₀ / R ≤ η_scale ∧
        1 ≤ l_of R ∧
        100 * (l_of R : ℝ) / R ≤ 1 ∧
        1 ≤ q_of R ∧
        C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) ≤ ξ ∧
        2 * (2 * Real.sqrt (kappaConst d + 1) * (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) +
            (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) ^ 2) * rhoStarConst d ≤ ξ / 4 ∧
        (2 / τ) * (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) +
            C_ex * (1 / (q_of R : ℝ))) ≤ min ξ (ξ / (8 * Q₀ * rhoStarConst d + 1)) ∧
        2 * C_ex * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) ≤ ξ / 4 := by
      have h_R1 : ∀ᶠ R : ℝ in atTop, 1 ≤ R := eventually_ge_atTop 1
      have h_Rε : ∀ᶠ R : ℝ in atTop, 1 / R ≤ ε₀ := by
        filter_upwards [eventually_ge_atTop (1 / ε₀)] with R hR
        rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hR)]
        have := (div_le_iff₀ hε₀_pos).mp hR; linarith
      have h_RC1 : ∀ᶠ R : ℝ in atTop, C₁ ≤ R := eventually_ge_atTop C₁
      have h_Rs0 : ∀ᶠ R : ℝ in atTop, Real.sqrt (kappaConst d) * (2 : ℝ) ^ n₀ / R ≤ η_scale := by
        filter_upwards [eventually_ge_atTop (max 1 (Real.sqrt (kappaConst d) * (2 : ℝ) ^ n₀ / η_scale))] with R hR
        have hRpos : 0 < R := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hR)
        rw [div_le_iff₀ hRpos]
        have h2 : Real.sqrt (kappaConst d) * (2 : ℝ) ^ n₀ / η_scale ≤ R := (le_max_right _ _).trans hR
        have := (div_le_iff₀ hηs_pos).mp h2
        linarith
      have h_l1 : ∀ᶠ R : ℝ in atTop, 1 ≤ l_of R := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        have hge1 : ((1 : ℕ) : ℝ) ≤ R ^ ((d.toReal + 1) / (2 * d.toReal)) := by
          simpa using Real.one_le_rpow hR (by positivity : (0 : ℝ) ≤ (d.toReal + 1) / (2 * d.toReal))
        exact Nat.le_floor hge1
      have h_100l : ∀ᶠ R : ℝ in atTop, 100 * (l_of R : ℝ) / R ≤ 1 := by
        have ht : Tendsto (fun R : ℝ => 100 * ((l_of R : ℝ) / R)) atTop (𝓝 0) := by
          have h := hlR.const_mul 100; rwa [mul_zero] at h
        filter_upwards [ht.eventually (Iic_mem_nhds one_pos)] with R hR
        linarith only [hR, show 100 * (l_of R : ℝ) / R = 100 * ((l_of R : ℝ) / R) by ring]
      have h_q1 : ∀ᶠ R : ℝ in atTop, 1 ≤ q_of R := by
        filter_upwards [h_l1, eventually_ge_atTop (1 : ℝ)] with R hl1 hR1
        exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr
          (Real.sqrt_pos.mpr (div_pos (pow_pos (by exact_mod_cast hl1) _) (by linarith)))).ne'
      have h_spin : ∀ᶠ R : ℝ in atTop,
          C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) ≤ ξ := by
        have ht : Tendsto (fun R : ℝ => C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) atTop (𝓝 0) := by
          have h := hRq_ld.const_mul C_ex; rwa [mul_zero] at h
        exact ht.eventually (Iic_mem_nhds hξ)
      have h_kin : ∀ᶠ R : ℝ in atTop,
          2 * (2 * Real.sqrt (kappaConst d + 1) * (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) +
              (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) ^ 2) * rhoStarConst d ≤ ξ / 4 := by
        have h1 : Tendsto (fun R : ℝ => C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) atTop (𝓝 0) := by
          have h := hRq_ld.const_mul C_ex; rwa [mul_zero] at h
        have ht : Tendsto (fun R : ℝ =>
            2 * (2 * Real.sqrt (kappaConst d + 1) * (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) +
              (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) ^ 2) * rhoStarConst d) atTop (𝓝 0) := by
          have h := (((h1.const_mul (2 * Real.sqrt (kappaConst d + 1))).add (h1.pow 2)).const_mul 2).mul_const
            (rhoStarConst d)
          simpa only [mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero] using h
        exact ht.eventually (Iic_mem_nhds (by positivity))
      have h_out : ∀ᶠ R : ℝ in atTop,
          (2 / τ) * (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) +
              C_ex * (1 / (q_of R : ℝ))) ≤ min ξ (ξ / (8 * Q₀ * rhoStarConst d + 1)) := by
        have ht : Tendsto (fun R : ℝ =>
            (2 / τ) * (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) +
              C_ex * (1 / (q_of R : ℝ)))) atTop (𝓝 0) := by
          have h := (((hl2R2.const_mul C_ex).mul_const (kappaConst d + 1)).add (h1q.const_mul C_ex)).const_mul (2 / τ)
          simpa only [mul_zero, zero_mul, add_zero] using h
        exact ht.eventually (Iic_mem_nhds (lt_min hξ (by positivity)))
      have h_ex : ∀ᶠ R : ℝ in atTop,
          2 * C_ex * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) ≤ ξ / 4 := by
        have ht : Tendsto (fun R : ℝ => 2 * C_ex * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ))) atTop (𝓝 0) := by
          have h := (h1l.add h1q).const_mul (2 * C_ex)
          simpa only [add_zero, mul_zero] using h
        exact ht.eventually (Iic_mem_nhds (by positivity))
      filter_upwards [h_R1, h_Rε, h_RC1, h_Rs0, h_l1, h_100l, h_q1, h_spin, h_kin, h_out, h_ex] with
        R h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    obtain ⟨R_raw, hR_spec⟩ := Filter.eventually_atTop.mp hev
    let R_ξ : ℝ := max 1 (max (1 / ε₀) (max C₁ R_raw))
    have hRξ_pos : 0 < R_ξ := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine ⟨R_ξ, n₀, η_scale, hRξ_pos, hn₀, hηs_pos, hηs_le, ?_⟩
    intro L _ hL U hU
    dsimp only
    intro hRge hLR h hh1 hhN hdens ρ hρpos hρtr hρsupp hYρ_le
    set R : ℝ := polaronR d U
    set μ : ℝ := kappaConst d * R ^ (-2 : ℤ)
    have hR_raw : R_raw ≤ R := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hRge
    obtain ⟨hR1, hRε, hRC1, hRs0, hl1, h100l_div, hq1, hspin_err, hkin_err, hout_err, hex_err⟩ := hR_spec R hR_raw
    have hR_pos : 0 < R := by linarith
    have hJ_pos : 0 < exchangeJ U := div_pos (by norm_num) hU
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hN_pos : (0 : ℝ) < (torusSites d L : ℝ) := by
      unfold torusSites; push_cast; exact pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _
    have hRneg2 : R ^ (-2 : ℤ) = (1 / R) ^ 2 := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, one_div, inv_pow]
    have hμ_eq : μ = kappaConst d * (1 / R) ^ 2 := by dsimp only [μ]; rw [hRneg2]
    have hμ_pos : 0 < μ := by rw [hμ_eq]; positivity
    have hμ_le_bound : μ ≤ μ_bound n₀ η_scale := by
      rw [hμ_eq]
      calc kappaConst d * (1 / R) ^ 2 ≤ kappaConst d * ε₀ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRε 2) hκ_pos.le
        _ ≤ μ_bound n₀ η_scale := hε₀_sq
    refine ⟨hμ_le_bound, ?_⟩
    have hR2J : R ^ 2 * exchangeJ U = R ^ (-d.toReal) := by
      have hRpow : R ^ (-(d.toReal + 2)) = exchangeJ U := by
        dsimp only [R]; unfold polaronR
        rw [← Real.rpow_mul hJ_pos.le]
        have hexp : -(1 : ℝ) / (d.toReal + 2) * -(d.toReal + 2) = 1 := by
          field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
        rw [hexp, Real.rpow_one]
      rw [← hRpow, ← Real.rpow_natCast R 2, ← Real.rpow_add hR_pos]
      congr 1; push_cast; ring
    have hhR2_le_NJ : (h : ℝ) * (1 / R) ^ 2 ≤ rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U) := by
      have h1 : (h : ℝ) * R ^ d.toReal ≤ rhoStarConst d * (torusSites d L : ℝ) :=
        (div_le_iff₀ hN_pos).mp hdens
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ R ^ (-d.toReal) * (1 / R) ^ 2)
      have hlhs : (h : ℝ) * R ^ d.toReal * (R ^ (-d.toReal) * (1 / R) ^ 2) = (h : ℝ) * (1 / R) ^ 2 := by
        calc _ = (h : ℝ) * (R ^ d.toReal * R ^ (-d.toReal)) * (1 / R) ^ 2 := by ring
          _ = (h : ℝ) * (1 / R) ^ 2 := by rw [← Real.rpow_add hR_pos]; simp
      have hrhs : rhoStarConst d * (torusSites d L : ℝ) * (R ^ (-d.toReal) * (1 / R) ^ 2) =
          rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U) := by
        rw [← hR2J]; field_simp [hR_pos.ne']
      linarith only [h2, hlhs, hrhs]
    have h100l : 100 * l_of R ≤ L := by
      have h1 : (100 * l_of R : ℝ) ≤ R := by
        have := (div_le_iff₀ hR_pos).mp h100l_div; linarith
      have h2 : R ≤ (L : ℝ) := by
        have : 1 * R ≤ R_ξ * R := mul_le_mul_of_nonneg_right (le_max_left _ _) hR_pos.le
        linarith
      exact_mod_cast (h1.trans h2)
    have hK_le_Y : stateExpect (torusKOp d L h) ρ ≤ stateDopingY d L U h ρ :=
      stateExpect_torusKOp_le_stateDopingY d L h U hL hU ρ hρpos hρtr (hρsupp.trans inf_le_left)
    have hK_le_big : stateExpect (torusKOp d L h) ρ ≤ (kappaConst d + 1) * (h : ℝ) * (1 / R) ^ 2 := by
      rw [hRneg2] at hYρ_le; exact hK_le_Y.trans hYρ_le
    obtain ⟨hK0, M₀, w₀, ρs₀, Ωs₀, hw0₀, hw1₀, hρs₀, hhole₀, hspin₀, hcond₀, hkin_meas₀, hp0₀, hpout_meas₀, hdop_meas₀⟩ :=
      hdop L (l_of R) (q_of R) h U τ ρ hL hU hl1 h100l hq1 hh1 hhN hτ_pos hτ_lt_a hρpos hρtr hρsupp
    obtain ⟨M, w, ψs, Ωs, hw0, hw1, hψs, hlin_exp, hlin_hole, hlin_card, hlin_out⟩ :=
      flatten_pure_ensemble M₀ w₀ ρs₀ Ωs₀ hw0₀ hw1₀ hρs₀
    let ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
      fun s => HubbardCoexistence.Phys.pureOp (ψs s)
    have hρs : ∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
        LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) := fun s =>
      ⟨pureOp_isPositive _, pureOp_trace (hψs s).1, pureOp_range_le (hψs s).2⟩
    have hs0_cond : Real.sqrt μ * (2 : ℝ) ^ n₀ ≤ η_scale := by
      rw [hμ_eq, Real.sqrt_mul hκ_pos.le, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / R)]
      have heq : Real.sqrt (kappaConst d) * (1 / R) * (2 : ℝ) ^ n₀ =
          Real.sqrt (kappaConst d) * (2 : ℝ) ^ n₀ / R := by ring
      rw [heq]; exact hRs0
    obtain ⟨s₀, hs₀1, hs₀_lo, hs₀_hi⟩ := choose_s0_scale n₀ hηs_pos hμ_pos hs0_cond
    have hL_ge_C1 : C₁ * R ≤ (L : ℝ) := by
      have : C₁ * R ≤ R_ξ * R :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hR_pos.le
      linarith
    have hD1_s : ∀ s : Fin M,
        ∃ (nW : ℕ)
          (center : Fin nW → Site d.toNat L)
          (side : Fin nW → ℝ)
          (η : Fin nW → Site d.toNat L → ℝ)
          (mL : ℕ) (pw : Fin mL → ℝ)
          (χ_tor : Fin mL → Site d.toNat L → Fin 2 → ℂ)
          (Γ : Fin mL → (i : Fin nW) →
            let Qi := windowBox d L R (side i / R) (center i)
            let Ωzi := liftTorusBox d L (center i) (Ωs s ∩ Qi)
            Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ)
          (B_flip : Fin mL → Finset (Site d.toNat L))
          (ρ_hole : Fin mL → Module.End ℂ (Fock (Site d.toNat L)))
          (nCell : ℕ)
          (cellOf : Site d.toNat L → Fin nCell)
          (cellDir : Fin mL → Fin nCell → Fin 3 → ℝ),
          let Qi := fun i => windowBox d L R (side i / R) (center i)
          let Ωzi := fun i => liftTorusBox d L (center i) (Ωs s ∩ Qi i)
          let χ := fun ω i (z : Fin d.toNat → ℤ) => χ_tor ω (fun j => center i j + (z j : ZMod L))
          (∀ i, 0 < side i ∧ side i < (L : ℝ) / 2) ∧
          (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) ∧
          (∀ x, ∑ i, (η i x) ^ 2 = 1) ∧
          (∀ i x, η i x ≠ 0 → x ∈ Qi i) ∧
          (∑ i, ((Qi i).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + ζ ∧
          ((Finset.univ.filter fun x : Site d.toNat L =>
              ¬∃ i, ∀ y ∈ windowBox d L R ℓ' x, η i y = 1).card : ℝ) /
            (torusSites d L : ℝ) ≤ ζ ∧
          (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
          (∀ ω x, ∑ a : Fin 2, ‖χ_tor ω x a‖ ^ 2 = 1) ∧
          (∀ ω i, IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
          (∀ ω i, VanishesOn (liftTorusBox d L (center i) (B_flip ω ∩ Ωs s ∩ Qi i)) (Γ ω i)) ∧
          (∀ ω, (ρ_hole ω).IsPositive ∧ LinearMap.trace ℂ _ (ρ_hole ω) = 1 ∧
            LinearMap.range (ρ_hole ω) ≤ electronSector (Site d.toNat L) h) ∧
          (∀ X : Finset (Site d.toNat L),
            holeSetProb (ρs s) X = ∑ ω, pw ω * basisProb (ρ_hole ω) X) ∧
          (∀ ω (i : Fin nW) (p q : ↥(Ωzi i) × Fin 2),
            let xp : Site d.toNat L := fun j => center i j + (p.1.1 j : ZMod L)
            let xq : Site d.toNat L := fun j => center i j + (q.1.1 j : ZMod L)
            Γ ω i p q =
              (η i xp : ℂ) * χ_tor ω xp p.2 *
                LinearMap.trace ℂ (Fock (Site d.toNat L))
                  (create xq * annihilate xp * ρ_hole ω) *
                (η i xq : ℂ) * conj (χ_tor ω xq q.2)) ∧
          (∀ ω c, ∑ a : Fin 3, (cellDir ω c a) ^ 2 = 1) ∧
          (∀ ω x, cellDir ω (cellOf x) = blochVec (χ_tor ω x)) ∧
          (∀ c (x y : Site d.toNat L), cellOf x = c → cellOf y = c →
            (torusMaxDist x y : ℝ) ≤ ξ * R) ∧
          (∀ ω (X : Finset (Site d.toNat L)), basisProb (ρ_hole ω) X ≠ 0 →
            ∀ c : Fin nCell,
              2 * ((Finset.univ.filter fun x => cellOf x = c ∧ x ∈ B_flip ω).card) ≤
                (Finset.univ.filter fun x => cellOf x = c ∧ x ∉ X).card) ∧
          (∀ (X : Finset (Site d.toNat L)) (I_W : Finset (Fin nCell)),
            let Dc := fun c => Finset.univ.filter fun x : Site d.toNat L => cellOf x = c
            let W_inner := I_W.biUnion Dc
            (∑ ω, pw ω * basisProb (ρ_hole ω) X *
              (∑ a : Fin 3,
                (∑ c ∈ I_W,
                  ((((Dc c \ X).card : ℝ) / 2 -
                    ((Dc c ∩ B_flip ω).card : ℝ) + 1) *
                    cellDir ω c a)) ^ 2)) -
              (∑ c ∈ I_W, (((Dc c \ X).card : ℝ) / 2 + 1) ^ 2) * holeSetProb (ρs s) X ≤
            stateExpect (holeSetProj X * boxSpinSq W_inner * holeSetProj X) (ρs s)) ∧
          μ * (h : ℝ) - (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ((Ωs s).card : ℝ) -
            ζ * (1 / R) ^ 2 * (h : ℝ) +
            ∑ ω, pw ω * ∑ i, HubbardFerro.excessX d n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) ≤
          (1 + ζ) * stateExpect (torusKOp d L h) (ρs s) +
            Q₀ * (1 / R) ^ 2 * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) := fun s =>
      hmain R μ L h s₀ (ψs s) (Ωs s) hR_pos hRε hL_ge_C1
        hμ_eq.ge hμ_eq.le hs₀1 hs₀_lo hs₀_hi hh1 hhN
        (Submodule.mem_inf.mp (hψs s).2).1 (Submodule.mem_inf.mp (hψs s).2).2 (hψs s).1
    choose nW center side η mL pw χ_tor Γ B_flip ρ_hole nCell cellOf cellDir hspec using hD1_s
    refine ⟨s₀, M, w, ρs, Ωs, nW, center, side, η, mL, pw, χ_tor, Γ, B_flip, ρ_hole,
      nCell, cellOf, cellDir,
      hs₀1, hs₀_lo, hs₀_hi, hw0, hw1, hρs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X; rw [hlin_hole X]; exact hhole₀ X
    · intro x y
      rw [hlin_exp (spinDotOp x y)]
      calc |stateExpect (spinDotOp x y) ρ - ∑ s, w₀ s * stateExpect (spinDotOp x y) (ρs₀ s)|
          ≤ C_ex * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat := hspin₀ x y
        _ ≤ C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) := by
            have h1 : (q_of R : ℝ) ≤ R * (q_of R : ℝ) := by
              have := mul_le_mul_of_nonneg_right hR1 (Nat.cast_nonneg (α := ℝ) (q_of R)); linarith
            have h2 : C_ex * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat ≤
                C_ex * (R * (q_of R : ℝ)) / (l_of R : ℝ) ^ d.toNat := by gcongr
            linarith only [h2,
              show C_ex * (R * (q_of R : ℝ)) / (l_of R : ℝ) ^ d.toNat =
                C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) by ring]
        _ ≤ ξ := hspin_err
    · intro X x y
      rw [hlin_exp (holeSetProj X * spinDotOp x y * holeSetProj X)]
      have hXnn : 0 ≤ holeSetProb ρ X := by
        unfold holeSetProb
        refine Finset.sum_nonneg fun S _ => ?_
        split_ifs
        · exact basisProb_nonneg hρpos S
        · exact le_rfl
      have hrate : C_ex * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat ≤ ξ := by
        calc C_ex * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat
            ≤ C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) := by
              have h1 : (q_of R : ℝ) ≤ R * (q_of R : ℝ) := by
                have := mul_le_mul_of_nonneg_right hR1 (Nat.cast_nonneg (α := ℝ) (q_of R)); linarith
              have h2 : C_ex * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat ≤
                  C_ex * (R * (q_of R : ℝ)) / (l_of R : ℝ) ^ d.toNat := by gcongr
              linarith only [h2,
                show C_ex * (R * (q_of R : ℝ)) / (l_of R : ℝ) ^ d.toNat =
                  C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) by ring]
          _ ≤ ξ := hspin_err
      exact (hcond₀ X x y).trans (mul_le_mul_of_nonneg_right hrate hXnn)
    · rw [hlin_out]
      have hstep : (2 / τ) * (C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ +
            C_ex / (q_of R : ℝ) * (h : ℝ)) ≤
          (2 / τ) * (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) +
            C_ex * (1 / (q_of R : ℝ))) * (h : ℝ) := by
        have h1 : C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ ≤
            C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) * (h : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hK_le_big (by positivity : 0 ≤ C_ex * (l_of R : ℝ) ^ 2)
          have heq : C_ex * (l_of R : ℝ) ^ 2 * ((kappaConst d + 1) * (h : ℝ) * (1 / R) ^ 2) =
              C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) * (h : ℝ) := by ring
          linarith only [hmul, heq]
        have h2 : C_ex / (q_of R : ℝ) * (h : ℝ) = C_ex * (1 / (q_of R : ℝ)) * (h : ℝ) := by ring
        have h3 : C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ + C_ex / (q_of R : ℝ) * (h : ℝ) ≤
            (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) + C_ex * (1 / (q_of R : ℝ))) * (h : ℝ) := by
          linarith only [h1, h2]
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / τ)
        linarith only [h4]
      exact hpout_meas₀.trans (hstep.trans (mul_le_mul_of_nonneg_right (hout_err.trans (min_le_left _ _)) hh_pos.le))
    · have hLμ_eq : fermiL1 d * μ ^ (1 + d.toReal / 2) = exchangeDensity d.toNat * exchangeJ U := by
        rw [hμ_eq, Real.mul_rpow hκ_pos.le (by positivity), one_div, inv_pow,
          Real.inv_rpow (sq_nonneg R), ← Real.rpow_neg (sq_nonneg R),
          ← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le]
        have he1 : (2 : ℕ) * -(1 + d.toReal / 2) = -(d.toReal + 2) := by push_cast; ring
        have hRpow : R ^ (-(d.toReal + 2)) = exchangeJ U := by
          dsimp only [R]; unfold polaronR
          rw [← Real.rpow_mul hJ_pos.le]
          have hexp : -(1 : ℝ) / (d.toReal + 2) * -(d.toReal + 2) = 1 := by
            field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
          rw [hexp, Real.rpow_one]
        rw [he1, hRpow, ← mul_assoc, L_one_mul_kappa_rpow_eq_a d]
      let EΩ : ℝ := ∑ s : Fin M, w s * ((Ωs s).card : ℝ)
      have hEΩ_eq : EΩ = ∑ s : Fin M₀, w₀ s * ((Ωs₀ s).card : ℝ) := hlin_card
      have hEΩ_le_N : EΩ ≤ (torusSites d L : ℝ) := by
        dsimp only [EΩ]
        calc ∑ s : Fin M, w s * ((Ωs s).card : ℝ)
            ≤ ∑ s : Fin M, w s * (torusSites d L : ℝ) := by
              refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hw0 s)
              have hcard : (Finset.univ : Finset (Site d.toNat L)).card = torusSites d L := by
                rw [Finset.card_univ]; unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
              exact_mod_cast (Finset.card_le_univ (Ωs s)).trans_eq hcard
          _ = (torusSites d L : ℝ) := by rw [← Finset.sum_mul, hw1, one_mul]
      have hD1_avg :
          μ * (h : ℝ) - (1 + ζ) * (exchangeDensity d.toNat * exchangeJ U) * EΩ -
            ζ * (1 / R) ^ 2 * (h : ℝ) +
            ∑ s, w s * ∑ ω, pw s ω * ∑ i,
              HubbardFerro.excessX d n₀ s₀ μ
                (liftTorusBox d L (center s i) (Ωs s ∩ windowBox d L R (side s i / R) (center s i)))
                (fun z => χ_tor s ω (fun j => center s i j + (z j : ZMod L))) (Γ s ω i) ≤
          (1 + ζ) * ∑ s, w s * stateExpect (torusKOp d L h) (ρs s) +
            Q₀ * (1 / R) ^ 2 * ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) := by
        have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
          mul_le_mul_of_nonneg_left (hspec s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hw0 s)
        have hlhs :
            ∑ s : Fin M, w s * (μ * (h : ℝ) -
              (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ((Ωs s).card : ℝ) -
              ζ * (1 / R) ^ 2 * (h : ℝ) +
              ∑ ω, pw s ω * ∑ i, HubbardFerro.excessX d n₀ s₀ μ
                (liftTorusBox d L (center s i) (Ωs s ∩ windowBox d L R (side s i / R) (center s i)))
                (fun z => χ_tor s ω (fun j => center s i j + (z j : ZMod L))) (Γ s ω i)) =
            μ * (h : ℝ) - (1 + ζ) * (exchangeDensity d.toNat * exchangeJ U) * EΩ -
              ζ * (1 / R) ^ 2 * (h : ℝ) +
              ∑ s, w s * ∑ ω, pw s ω * ∑ i,
                HubbardFerro.excessX d n₀ s₀ μ
                  (liftTorusBox d L (center s i) (Ωs s ∩ windowBox d L R (side s i / R) (center s i)))
                  (fun z => χ_tor s ω (fun j => center s i j + (z j : ZMod L))) (Γ s ω i) := by
          have hEΩ_term :
              ∑ s : Fin M, w s * ((1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ((Ωs s).card : ℝ)) =
              (1 + ζ) * (exchangeDensity d.toNat * exchangeJ U) * EΩ := by
            dsimp only [EΩ]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← hLμ_eq]; ring
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_mul, hw1, one_mul, hEΩ_term]
        have hrhs :
            ∑ s : Fin M, w s * ((1 + ζ) * stateExpect (torusKOp d L h) (ρs s) +
              Q₀ * (1 / R) ^ 2 * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s)) =
            (1 + ζ) * ∑ s, w s * stateExpect (torusKOp d L h) (ρs s) +
              Q₀ * (1 / R) ^ 2 * ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring)
        linarith only [hsum, hlhs, hrhs]
      have hkin_meas : ∑ s, w s * stateExpect (torusKOp d L h) (ρs s) ≤
          (Real.sqrt (stateExpect (torusKOp d L h) ρ) +
            C_ex * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2 := by
        rw [hlin_exp (torusKOp d L h)]; exact hkin_meas₀
      have hkin_diff : (1 + ζ) * (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) -
            stateExpect (torusKOp d L h) ρ) ≤ (ξ / 4) * ((torusSites d L : ℝ) * exchangeJ U) := by
        set α : ℝ := C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)
        have hα_nn : 0 ≤ α := by positivity
        have hterm_eq : C_ex * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat * Real.sqrt (h : ℝ) =
            α * (Real.sqrt (h : ℝ) * (1 / R)) := by dsimp only [α]; field_simp [hR_pos.ne']
        have hsq_K : Real.sqrt (stateExpect (torusKOp d L h) ρ) ≤
            Real.sqrt (kappaConst d + 1) * (Real.sqrt (h : ℝ) * (1 / R)) := by
          have h1 := Real.sqrt_le_sqrt hK_le_big
          have h2 : Real.sqrt ((kappaConst d + 1) * (h : ℝ) * (1 / R) ^ 2) =
              Real.sqrt (kappaConst d + 1) * (Real.sqrt (h : ℝ) * (1 / R)) := by
            rw [Real.sqrt_mul (by positivity : 0 ≤ (kappaConst d + 1) * (h : ℝ)),
              Real.sqrt_mul (by positivity : 0 ≤ kappaConst d + 1),
              Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / R)]
            ring
          linarith only [h1, h2]
        have hdiff1 : ∑ s, w s * stateExpect (torusKOp d L h) (ρs s) - stateExpect (torusKOp d L h) ρ ≤
            (2 * Real.sqrt (kappaConst d + 1) * α + α ^ 2) * ((h : ℝ) * (1 / R) ^ 2) := by
          have hsq := Real.sq_sqrt hK0
          have hsqh := Real.sq_sqrt hh_pos.le
          rw [hterm_eq] at hkin_meas
          have hcross : 2 * Real.sqrt (stateExpect (torusKOp d L h) ρ) * (α * (Real.sqrt (h : ℝ) * (1 / R))) ≤
              2 * Real.sqrt (kappaConst d + 1) * α * ((h : ℝ) * (1 / R) ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_right hsq_K (by positivity : 0 ≤ 2 * (α * (Real.sqrt (h : ℝ) * (1 / R))))
            have h2 : Real.sqrt (kappaConst d + 1) * (Real.sqrt (h : ℝ) * (1 / R)) *
                (2 * (α * (Real.sqrt (h : ℝ) * (1 / R)))) =
                2 * Real.sqrt (kappaConst d + 1) * α * ((Real.sqrt (h : ℝ) ^ 2) * (1 / R) ^ 2) := by ring
            rw [hsqh] at h2
            linarith only [h1, h2]
          have hsq_term : (α * (Real.sqrt (h : ℝ) * (1 / R))) ^ 2 = α ^ 2 * ((h : ℝ) * (1 / R) ^ 2) := by
            calc _ = α ^ 2 * ((Real.sqrt (h : ℝ) ^ 2) * (1 / R) ^ 2) := by ring
              _ = _ := by rw [hsqh]
          nlinarith only [hkin_meas, hsq, hcross, hsq_term]
        have h1ζ_le2 : 1 + ζ ≤ 2 := by linarith only [hζ_le1]
        calc (1 + ζ) * (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) - stateExpect (torusKOp d L h) ρ)
            ≤ 2 * ((2 * Real.sqrt (kappaConst d + 1) * α + α ^ 2) * ((h : ℝ) * (1 / R) ^ 2)) := by
              have hnn : 0 ≤ (2 * Real.sqrt (kappaConst d + 1) * α + α ^ 2) * ((h : ℝ) * (1 / R) ^ 2) := by positivity
              have h1 := mul_le_mul_of_nonneg_left hdiff1 (by positivity : 0 ≤ 1 + ζ)
              have h2 := mul_le_mul_of_nonneg_right h1ζ_le2 hnn
              linarith only [h1, h2]
          _ ≤ 2 * ((2 * Real.sqrt (kappaConst d + 1) * α + α ^ 2) *
                (rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U))) := by
              gcongr
          _ = (2 * (2 * Real.sqrt (kappaConst d + 1) * α + α ^ 2) * rhoStarConst d) *
                ((torusSites d L : ℝ) * exchangeJ U) := by ring
          _ ≤ (ξ / 4) * ((torusSites d L : ℝ) * exchangeJ U) :=
              mul_le_mul_of_nonneg_right hkin_err (by positivity)
      have hout_NJ : Q₀ * (1 / R) ^ 2 * ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
          (ξ / 8) * ((torusSites d L : ℝ) * exchangeJ U) := by
        rw [hlin_out]
        have hstep : ∑ s, w₀ s * ∑ x ∈ (Ωs₀ s)ᶜ, stateExpect (emptyOp x) (ρs₀ s) ≤
            (ξ / (8 * Q₀ * rhoStarConst d + 1)) * (h : ℝ) := by
          have h1 : C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ ≤
              C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) * (h : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hK_le_big (by positivity : 0 ≤ C_ex * (l_of R : ℝ) ^ 2)
            have heq : C_ex * (l_of R : ℝ) ^ 2 * ((kappaConst d + 1) * (h : ℝ) * (1 / R) ^ 2) =
                C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) * (h : ℝ) := by ring
            linarith only [hmul, heq]
          have h2 : (2 / τ) * (C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ +
                C_ex / (q_of R : ℝ) * (h : ℝ)) ≤
              (2 / τ) * (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) +
                C_ex * (1 / (q_of R : ℝ))) * (h : ℝ) := by
            have h3 : C_ex / (q_of R : ℝ) * (h : ℝ) = C_ex * (1 / (q_of R : ℝ)) * (h : ℝ) := by ring
            have hsum_le : C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ + C_ex / (q_of R : ℝ) * (h : ℝ) ≤
                (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) + C_ex * (1 / (q_of R : ℝ))) * (h : ℝ) := by
              linarith only [h1, h3,
                show (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) + C_ex * (1 / (q_of R : ℝ))) * (h : ℝ) =
                  C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) * (h : ℝ) +
                  C_ex * (1 / (q_of R : ℝ)) * (h : ℝ) by ring]
            have h4 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 / τ)
            linarith only [h4]
          exact hpout_meas₀.trans (h2.trans (mul_le_mul_of_nonneg_right (hout_err.trans (min_le_right _ _)) hh_pos.le))
        calc Q₀ * (1 / R) ^ 2 * ∑ s, w₀ s * ∑ x ∈ (Ωs₀ s)ᶜ, stateExpect (emptyOp x) (ρs₀ s)
            ≤ Q₀ * (1 / R) ^ 2 * ((ξ / (8 * Q₀ * rhoStarConst d + 1)) * (h : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (Q₀ * (ξ / (8 * Q₀ * rhoStarConst d + 1))) * ((h : ℝ) * (1 / R) ^ 2) := by ring
          _ ≤ (Q₀ * (ξ / (8 * Q₀ * rhoStarConst d + 1))) *
                (rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U)) :=
              mul_le_mul_of_nonneg_left hhR2_le_NJ (by positivity)
          _ = ((Q₀ * rhoStarConst d) / (8 * Q₀ * rhoStarConst d + 1)) * ξ *
                ((torusSites d L : ℝ) * exchangeJ U) := by ring
          _ ≤ (1 / 8 : ℝ) * ξ * ((torusSites d L : ℝ) * exchangeJ U) := by
              have hfrac : (Q₀ * rhoStarConst d) / (8 * Q₀ * rhoStarConst d + 1) ≤ 1 / 8 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac hξ.le) (by positivity)
          _ = (ξ / 8) * ((torusSites d L : ℝ) * exchangeJ U) := by ring
      have hEΩ_nn : 0 ≤ EΩ := Finset.sum_nonneg fun s _ => mul_nonneg (hw0 s) (Nat.cast_nonneg _)
      have hdop_meas : stateExpect (torusKOp d L h) ρ +
            exchangeJ U * ((exchangeDensity d.toNat - τ) * EΩ -
              C_ex * (torusSites d L : ℝ) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ))) ≤
          stateDopingY d L U h ρ := by
        rw [hEΩ_eq]; exact hdop_meas₀
      have hdop_mul := mul_le_mul_of_nonneg_left hdop_meas (by positivity : 0 ≤ 1 + ζ)
      have hτ_term : (1 + ζ) * (τ * EΩ * exchangeJ U) ≤ (ξ / 4) * ((torusSites d L : ℝ) * exchangeJ U) := by
        have h1 : 1 + ζ ≤ 2 := by linarith only [hζ_le1]
        have h2 : τ ≤ ξ / 8 := min_le_right _ _
        calc (1 + ζ) * (τ * EΩ * exchangeJ U)
            ≤ 2 * ((ξ / 8) * (torusSites d L : ℝ) * exchangeJ U) := by gcongr
          _ = (ξ / 4) * ((torusSites d L : ℝ) * exchangeJ U) := by ring
      have hex_term : (1 + ζ) * (C_ex * (torusSites d L : ℝ) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) * exchangeJ U) ≤
          (ξ / 4) * ((torusSites d L : ℝ) * exchangeJ U) := by
        have h1 : 1 + ζ ≤ 2 := by linarith only [hζ_le1]
        calc (1 + ζ) * (C_ex * (torusSites d L : ℝ) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) * exchangeJ U)
            ≤ (2 * C_ex * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ))) * ((torusSites d L : ℝ) * exchangeJ U) := by
              have := mul_le_mul_of_nonneg_right h1
                (by positivity : 0 ≤ C_ex * (torusSites d L : ℝ) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) * exchangeJ U)
              linarith only [this]
          _ ≤ (ξ / 4) * ((torusSites d L : ℝ) * exchangeJ U) :=
              mul_le_mul_of_nonneg_right hex_err (by positivity)
      have hζ_term : ζ * stateDopingY d L U h ρ + ζ * (1 / R) ^ 2 * (h : ℝ) ≤
          (ξ / 8) * ((torusSites d L : ℝ) * exchangeJ U) := by
        have hY_le_NJ : stateDopingY d L U h ρ ≤
            (kappaConst d + 1) * rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U) := by
          have hYρ_le' : stateDopingY d L U h ρ ≤ (kappaConst d + 1) * ((h : ℝ) * (1 / R) ^ 2) := by
            rw [hRneg2] at hYρ_le; linarith only [hYρ_le]
          calc stateDopingY d L U h ρ ≤ (kappaConst d + 1) * ((h : ℝ) * (1 / R) ^ 2) := hYρ_le'
            _ ≤ (kappaConst d + 1) * (rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U)) :=
                mul_le_mul_of_nonneg_left hhR2_le_NJ (by positivity)
            _ = _ := by ring
        have hsum_le : stateDopingY d L U h ρ + (1 / R) ^ 2 * (h : ℝ) ≤
            (rhoStarConst d * (kappaConst d + 3) + 1) * ((torusSites d L : ℝ) * exchangeJ U) := by
          have hnn : 0 ≤ (rhoStarConst d + 1) * ((torusSites d L : ℝ) * exchangeJ U) := by positivity
          linarith only [hY_le_NJ, hhR2_le_NJ, hnn,
            show (1 / R) ^ 2 * (h : ℝ) = (h : ℝ) * (1 / R) ^ 2 by ring,
            show (rhoStarConst d * (kappaConst d + 3) + 1) * ((torusSites d L : ℝ) * exchangeJ U) =
              (kappaConst d + 1) * rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U) +
              rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U) +
              (rhoStarConst d + 1) * ((torusSites d L : ℝ) * exchangeJ U) by ring]
        have hζ_le : ζ * (rhoStarConst d * (kappaConst d + 3) + 1) ≤ ξ / 8 := by
          have hden : 0 < rhoStarConst d * (kappaConst d + 3) + 1 := by positivity
          have h1 : ζ ≤ ξ / (8 * (rhoStarConst d * (kappaConst d + 3) + 1)) := min_le_right _ _
          have h2 := mul_le_mul_of_nonneg_right h1 hden.le
          have h3 : ξ / (8 * (rhoStarConst d * (kappaConst d + 3) + 1)) * (rhoStarConst d * (kappaConst d + 3) + 1) =
              ξ / 8 := by field_simp [hden.ne']
          linarith only [h2, h3]
        calc ζ * stateDopingY d L U h ρ + ζ * (1 / R) ^ 2 * (h : ℝ)
            = ζ * (stateDopingY d L U h ρ + (1 / R) ^ 2 * (h : ℝ)) := by ring
          _ ≤ ζ * ((rhoStarConst d * (kappaConst d + 3) + 1) * ((torusSites d L : ℝ) * exchangeJ U)) :=
              mul_le_mul_of_nonneg_left hsum_le hζ_pos.le
          _ = (ζ * (rhoStarConst d * (kappaConst d + 3) + 1)) * ((torusSites d L : ℝ) * exchangeJ U) := by ring
          _ ≤ (ξ / 8) * ((torusSites d L : ℝ) * exchangeJ U) :=
              mul_le_mul_of_nonneg_right hζ_le (by positivity)
      have hμh_eq : μ * (h : ℝ) = kappaConst d * (h : ℝ) * R ^ (-2 : ℤ) := by
        dsimp only [μ]; ring
      have hdop_expand :
          (1 + ζ) * (stateExpect (torusKOp d L h) ρ +
            exchangeJ U * ((exchangeDensity d.toNat - τ) * EΩ -
              C_ex * (torusSites d L : ℝ) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)))) =
          (1 + ζ) * stateExpect (torusKOp d L h) ρ +
          (1 + ζ) * (exchangeDensity d.toNat * exchangeJ U) * EΩ -
          (1 + ζ) * (τ * EΩ * exchangeJ U) -
          (1 + ζ) * (C_ex * (torusSites d L : ℝ) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) * exchangeJ U) := by
        ring
      have hmul_assoc_NJ : ξ * (torusSites d L : ℝ) * exchangeJ U =
          ξ * ((torusSites d L : ℝ) * exchangeJ U) := by ring
      linarith only [hD1_avg, hdop_mul, hdop_expand, hkin_diff, hout_NJ, hτ_term, hex_term,
        hζ_term, hμh_eq, hmul_assoc_NJ]
    · intro s
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, _⟩ := hspec s
      exact ⟨h1, h2, h3, h4, h5.trans (by linarith only [hζ_le_ξ]), h6.trans hζ_le_ξ,
        h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

end HubbardSurface.Sec7Lem
