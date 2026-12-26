-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Defs
public import HubbardFerro.Spins.Section43
public import HubbardDoping.Main.Bridge
public import HubbardDoping.Body.Cells
public import HubbardDoping.Body.Pauli
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Finite-Dimensional Convex Realization and Algebraic Bridges for Lemma 7.1

Provides:
- `fin_dim_realize_density`: finite-dimensional Carathéodory realization of any finite family of
  expectations under a weighted probability density `S dμ` with strict positivity `S(ω_r) > 0`.
- `trace_create_annihilate_pureOp`: exact match between `Tr(c†_q c_p |φ⟩⟨φ|)` and
  `∑_Y amp(φ, Y, p) conj(amp(φ, Y, q))`.
- `boxSpinSq_holeSetProj_eq_quad_spinA`: exact unitary equivalence between Fock conditional squared
  window spin `⟨P_X S_{W}^2 P_X⟩_ψ` and spin-configuration `∑_a ⟨(S'_W)^a (S'_W)^a⟩_{holeVec φ X}`
  under the lifted Jordan–Wigner gauge.
- `torusMaxDist_le_of_cellIdx_eq`: cell diameter bound `torusMaxDist x y ≤ 2 l`.
- `blochVec_eq_nvec` and `ampl_ne_zero_cell_props`: cellwise spin-direction and flip-count bridges.
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Sec7Lem

open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
  HubbardDoping HubbardDoping.Body HubbardDoping.Spin HubbardFerro HubbardSurface
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate

/-! ## Section 1: Finite-dimensional Carathéodory realization of expectations -/

private lemma convex_subset_closure_interior {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {K : Set V} (hK : Convex ℝ K) (hint : (interior K).Nonempty) :
    K ⊆ closure (interior K) := by
  intro x hx
  rcases hint with ⟨y₀, hy₀⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
  let t : ℝ := min (1 / 2) (ε / (2 * (‖y₀ - x‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1t_pos : 0 < 1 - t := by linarith
  let z : V := (1 - t) • x + t • y₀
  have hz_int : z ∈ interior K := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨t * r, mul_pos ht_pos hrpos, fun w hw => ?_⟩
    have hball : y₀ + t⁻¹ • (w - z) ∈ Metric.ball y₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht_pos)]
      have hw' : ‖w - z‖ < t * r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      calc t⁻¹ * ‖w - z‖ < t⁻¹ * (t * r) := mul_lt_mul_of_pos_left hw' (inv_pos.mpr ht_pos)
        _ = r := by field_simp [ht_pos.ne']
    have hy' : y₀ + t⁻¹ • (w - z) ∈ K := interior_subset (hrball hball)
    have hw_eq : w = (1 - t) • x + t • (y₀ + t⁻¹ • (w - z)) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      dsimp only [z]
      abel
    rw [hw_eq]
    exact hK hx hy' h1t_pos.le ht_pos.le (by ring)
  refine ⟨z, hz_int, ?_⟩
  rw [dist_eq_norm]
  have hsub : x - z = -(t • (y₀ - x)) := by
    dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
  rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
  have ht_le : t ≤ ε / (2 * (‖y₀ - x‖ + 1)) := min_le_right _ _
  calc t * ‖y₀ - x‖ ≤ (ε / (2 * (‖y₀ - x‖ + 1))) * ‖y₀ - x‖ :=
        mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
    _ < (ε / (2 * (‖y₀ - x‖ + 1))) * (‖y₀ - x‖ + 1) := by
        exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = ε / 2 := by
        have hpos : 0 < ‖y₀ - x‖ + 1 := by positivity
        field_simp [hpos.ne']
    _ < ε := by linarith

private lemma exists_supporting_functional {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) (hKne : K.Nonempty) {a : EuclideanSpace ℝ (Fin n)} (ha : a ∉ K) :
    ∃ L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)), L ≠ 0 ∧ ∀ x ∈ K, L x ≤ L a := by
  by_cases hcl : a ∉ closure K
  · obtain ⟨L, u, hLa, hLK⟩ := geometric_hahn_banach_point_closed hK.closure isClosed_closure hcl
    refine ⟨-L, ?_, ?_⟩
    · intro h0
      have hL0 : L = 0 := neg_eq_zero.mp h0
      rcases hKne with ⟨x₀, hx₀⟩
      have h1 := hLK x₀ (subset_closure hx₀)
      rw [hL0] at hLa h1
      simp at hLa h1
      linarith
    · intro x hx
      have h1 := hLK x (subset_closure hx)
      simp only [ContinuousLinearMap.coe_neg', Pi.neg_apply]
      linarith
  · push Not at hcl
    by_cases hint : (interior K).Nonempty
    · have ha_nint : a ∉ interior K := fun h => ha (interior_subset h)
      obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hK.interior isOpen_interior ha_nint
      refine ⟨-L, ?_, ?_⟩
      · intro h0
        have hL0 : L = 0 := neg_eq_zero.mp h0
        rcases hint with ⟨y₀, hy₀⟩
        have h1 := hL y₀ hy₀
        rw [hL0] at h1
        simp at h1
      · intro x hx
        have hxcl : x ∈ closure (interior K) := convex_subset_closure_interior hK hint hx
        have hle : L a ≤ L x := by
          have hmem : L x ∈ closure (L '' interior K) :=
            image_closure_subset_closure_image L.continuous ⟨x, hxcl, rfl⟩
          have hsub : L '' interior K ⊆ Set.Ici (L a) := by
            rintro _ ⟨y, hy, rfl⟩
            exact (hL y hy).le
          exact isClosed_Ici.closure_subset_iff.mpr hsub hmem
        simp only [ContinuousLinearMap.coe_neg', Pi.neg_apply]
        linarith
    · have hspan_ne : affineSpan ℝ K ≠ ⊤ := by
        intro htop
        exact hint ((hK.interior_nonempty_iff_affineSpan_eq_top).mpr htop)
      rcases hKne with ⟨x₀, hx₀⟩
      have hx₀_span : x₀ ∈ affineSpan ℝ K := subset_affineSpan ℝ K hx₀
      have hdir_lt : (affineSpan ℝ K).direction < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        apply hspan_ne
        ext y
        simp only [AffineSubspace.mem_top, iff_true]
        have hsub : y -ᵥ x₀ ∈ (affineSpan ℝ K).direction := htop ▸ Submodule.mem_top
        have := AffineSubspace.vadd_mem_of_mem_direction hsub hx₀_span
        simpa using this
      obtain ⟨f, hfne, hfker⟩ := Submodule.exists_le_ker_of_lt_top (affineSpan ℝ K).direction hdir_lt
      let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := f.toContinuousLinearMap
      have hL_const : ∀ x ∈ K, L x = L x₀ := fun x hx => by
        have hsub : x - x₀ ∈ (affineSpan ℝ K).direction :=
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hx) hx₀_span
        have h0 : f (x - x₀) = 0 := hfker hsub
        change f x = f x₀
        rw [map_sub, sub_eq_zero] at h0
        exact h0
      have hLa : L a = L x₀ := by
        have hmem : L a ∈ closure (L '' K) :=
          image_closure_subset_closure_image L.continuous ⟨a, hcl, rfl⟩
        have hsub : L '' K ⊆ {L x₀} := by
          rintro _ ⟨x, hx, rfl⟩
          exact hL_const x hx
        exact isClosed_singleton.closure_subset_iff.mpr hsub hmem
      refine ⟨L, ?_, fun x hx => by rw [hL_const x hx, hLa]⟩
      intro h0
      apply hfne
      ext y
      have := congrArg (fun g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) => g y) h0
      simpa [L] using this

/-- Exact finite-dimensional convex realization of expectations for a probability measure
supported on a measurable set `E` (`μ E = 1`). -/
theorem fin_dim_realize_eq {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] :
    ∀ (n : ℕ) (E : Set Ξ), MeasurableSet E → μ E = 1 →
      ∀ (v : Ξ → Fin n → ℝ), (∀ j, Integrable (fun ω => v ω j) μ) →
      ∃ (k : ℕ) (p : Fin k → ℝ) (ωs : Fin k → Ξ),
        (∀ r, 0 ≤ p r) ∧ (∑ r, p r = 1) ∧ (∀ r, ωs r ∈ E) ∧
        (∀ j, ∑ r, p r * v (ωs r) j = ∫ ω, v ω j ∂μ) := by
  intro n
  induction n with
  | zero =>
    intro E _ hE v _
    have hEne : E.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, measure_empty] at hE
      exact zero_ne_one hE
    rcases hEne with ⟨ω₀, hω₀⟩
    exact ⟨1, ![1], ![ω₀], fun r => by fin_cases r; norm_num, by simp,
      fun r => by fin_cases r; exact hω₀, fun j => Fin.elim0 j⟩
  | succ n ih =>
    intro E hEm hE v hv
    have hEne : E.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, measure_empty] at hE
      exact zero_ne_one hE
    let toE : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2
    let a : EuclideanSpace ℝ (Fin (n + 1)) := toE fun j => ∫ ω, v ω j ∂μ
    let S : Set (EuclideanSpace ℝ (Fin (n + 1))) := (fun ω => toE (v ω)) '' E
    let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := convexHull ℝ S
    by_cases haK : a ∈ K
    · dsimp only [K] at haK
      rw [convexHull_eq_union_convexHull_finite_subsets] at haK
      simp only [Set.mem_iUnion] at haK
      obtain ⟨t, htS, hat⟩ := haK
      rw [Finset.mem_convexHull] at hat
      obtain ⟨w, hw0, hw1, hcm⟩ := hat
      have hpick : ∀ y : ↥t, ∃ ω ∈ E, toE (v ω) = y.1 := fun y => htS y.2
      choose ω_y hωE hωeq using hpick
      let k := Fintype.card ↥t
      let e : Fin k ≃ ↥t := (Fintype.equivFin ↥t).symm
      refine ⟨k, fun r => w (e r).1, fun r => ω_y (e r),
        fun r => hw0 _ (e r).2, ?_, fun r => hωE (e r), fun j => ?_⟩
      · rw [e.sum_comp (fun y : ↥t => w y.1), Finset.sum_coe_sort t w, hw1]
      · have hcm_eq : ∑ y ∈ t, w y • y = a := by
          simpa [Finset.centerMass, hw1] using hcm
        have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z j) hcm_eq
        simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.toLp_apply, PiLp.smul_apply,
          smul_eq_mul, a, toE] at hcoord
        rw [← hcoord, e.sum_comp (fun y : ↥t => w y.1 * v (ω_y y) j),
          ← Finset.sum_coe_sort t (fun y => w y * y j)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hy := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z j) (hωeq y)
        simpa [toE] using congrArg (w y.1 * ·) hy
    · have hSne : S.Nonempty := hEne.image _
      have hKne : K.Nonempty := hSne.mono (subset_convexHull ℝ S)
      obtain ⟨L, hLne, hLle⟩ := exists_supporting_functional (convex_convexHull ℝ S) hKne haK
      -- Expand `L` in coordinates: `L z = ∑ j, c j * z j`
      let c : Fin (n + 1) → ℝ := fun j => L (EuclideanSpace.single j (1 : ℝ))
      have hL_eval : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), L z = ∑ j, c j * z j := fun z => by
        have hz : z = ∑ j : Fin (n + 1), z j • EuclideanSpace.single j (1 : ℝ) := by
          ext j
          simp [WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
        conv_lhs => rw [hz]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hc_ne : ∃ j₀ : Fin (n + 1), c j₀ ≠ 0 := by
        by_contra h
        push Not at h
        apply hLne
        ext z
        simp [hL_eval z, h]
      obtain ⟨j₀, hc0⟩ := hc_ne
      -- Show `L (toE (v ω)) = L a` for `μ`-a.e. `ω`
      have hLint : Integrable (fun ω => L (toE (v ω))) μ := by
        have heq : (fun ω => L (toE (v ω))) = fun ω => ∑ j, c j * v ω j :=
          funext fun ω => hL_eval (toE (v ω))
        rw [heq]
        exact integrable_finset_sum _ fun j _ => (hv j).const_mul (c j)
      have hLint_val : ∫ ω, L (toE (v ω)) ∂μ = L a := by
        have heq : (fun ω => L (toE (v ω))) = fun ω => ∑ j, c j * v ω j :=
          funext fun ω => hL_eval (toE (v ω))
        rw [heq, integral_finset_sum _ fun j _ => (hv j).const_mul (c j), hL_eval a]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]
      have hE_ae : ∀ᵐ ω ∂μ, ω ∈ E := by
        rw [ae_iff]
        have hcomp : μ Eᶜ = 0 := by
          rw [measure_compl hEm (measure_ne_top μ E), measure_univ, hE, tsub_self]
        simpa [Set.compl_def] using hcomp
      have hdiff_nn : ∀ᵐ ω ∂μ, 0 ≤ L a - L (toE (v ω)) := by
        filter_upwards [hE_ae] with ω hω
        have hmem : toE (v ω) ∈ K := subset_convexHull ℝ S ⟨ω, hω, rfl⟩
        linarith [hLle _ hmem]
      have hdiff_int : Integrable (fun ω => L a - L (toE (v ω))) μ :=
        (integrable_const (L a)).sub hLint
      have hdiff_zero : ∫ ω, (L a - L (toE (v ω))) ∂μ = 0 := by
        rw [integral_sub (integrable_const _) hLint, integral_const, probReal_univ, one_smul,
          hLint_val, sub_self]
      have hae_eq : ∀ᵐ ω ∂μ, L (toE (v ω)) = L a := by
        have h0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero
        filter_upwards [h0] with ω hω
        dsimp only [Pi.zero_apply] at hω
        linarith
      -- Pass to `E' = E ∩ {ω | L (toE (v ω)) = L a}`?Wait: `v` might only be `AEStronglyMeasurable`,
      -- so use `toMeasurable` or `MeasurableSet`! Wait: `L (toE (v ω))` is `AEStronglyMeasurable` ->
      -- pick a measurable subset `E' ⊆ E ∩ {ω | L (toE (v ω)) = L a}` with `μ E' = 1`!
      let N_bad : Set Ξ := toMeasurable μ {ω | L (toE (v ω)) ≠ L a}
      have hN_meas : MeasurableSet N_bad := measurableSet_toMeasurable μ _
      have hN_zero : μ N_bad = 0 := by
        rw [measure_toMeasurable]
        exact ae_iff.mp hae_eq
      let E' : Set Ξ := E \ N_bad
      have hE'_meas : MeasurableSet E' := hEm.diff hN_meas
      have hE'_one : μ E' = 1 := by
        rw [measure_sdiff_null hN_zero, hE]
      have hE'_sub : ∀ ω ∈ E', ω ∈ E ∧ L (toE (v ω)) = L a := fun ω ⟨h1, h2⟩ => by
        refine ⟨h1, ?_⟩
        by_contra hne
        exact h2 (subset_toMeasurable μ {ω | L (toE (v ω)) ≠ L a} hne)
      -- Project out coordinate `j₀` via `j₀.succAbove : Fin n → Fin (n + 1)`
      obtain ⟨k, p, ωs, hp0, hp1, hωsE', hmatch⟩ :=
        ih E' hE'_meas hE'_one (fun ω j => v ω (j₀.succAbove j)) (fun j => hv (j₀.succAbove j))
      refine ⟨k, p, ωs, hp0, hp1, fun r => (hE'_sub _ (hωsE' r)).1, fun j => ?_⟩
      by_cases hj : j = j₀
      · rw [hj]
        have hsumL : ∑ r : Fin k, p r * L (toE (v (ωs r))) = L a := by
          have heq : ∀ r : Fin k, p r * L (toE (v (ωs r))) = p r * L a := fun r => by
            rw [(hE'_sub _ (hωsE' r)).2]
          simp_rw [heq, ← Finset.sum_mul, hp1, one_mul]
        have hlhs : ∑ r : Fin k, p r * L (toE (v (ωs r))) =
            ∑ i : Fin (n + 1), c i * (∑ r : Fin k, p r * v (ωs r) i) := by
          simp_rw [hL_eval, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun r _ => ?_
          change p r * (c i * v (ωs r) i) = c i * (p r * v (ωs r) i)
          ring
        rw [hlhs, hL_eval a] at hsumL
        have hsplit := Fin.sum_univ_succAbove (fun i : Fin (n + 1) => c i * ∑ r : Fin k, p r * v (ωs r) i) j₀
        have hsplit2 := Fin.sum_univ_succAbove (fun i : Fin (n + 1) => c i * a i) j₀
        rw [hsplit, hsplit2] at hsumL
        have hrest : ∑ i : Fin n, c (j₀.succAbove i) * (∑ r : Fin k, p r * v (ωs r) (j₀.succAbove i)) =
            ∑ i : Fin n, c (j₀.succAbove i) * a (j₀.succAbove i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hmatch i]
        rw [hrest] at hsumL
        have hmul : c j₀ * (∑ r : Fin k, p r * v (ωs r) j₀) = c j₀ * a j₀ := by linarith
        exact mul_left_cancel₀ hc0 hmul
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        exact hmatch i

/-- Finite-dimensional Carathéodory realization for expectations under a weighted density `S ∂m`
(`S ≥ 0`, `∫ S ∂m = 1`), guaranteeing `0 < S (ωs r)` for every extracted point `ωs r`. -/
theorem fin_dim_realize_density {Ξ : Type*} [MeasurableSpace Ξ] (m : Measure Ξ)
    {S : Ξ → ℝ} (hS0 : ∀ ω, 0 ≤ S ω) (hSm : Measurable S)
    (hSi : Integrable S m) (hS1 : ∫ ω, S ω ∂m = 1)
    {I : Type*} [Fintype I] (g : I → Ξ → ℝ)
    (hg : ∀ j : I, Integrable (fun ω => S ω * g j ω) m) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (ωs : Fin k → Ξ),
      (∀ r, 0 ≤ p r) ∧ (∑ r, p r = 1) ∧ (∀ r, 0 < S (ωs r)) ∧
      (∀ j : I, ∑ r, p r * g j (ωs r) = ∫ ω, S ω * g j ω ∂m) := by
  let m' : Measure Ξ := m.withDensity (fun ω => ENNReal.ofReal (S ω))
  have hm'1 : m' Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hSi (Filter.Eventually.of_forall hS0),
      hS1, ENNReal.ofReal_one]
  have : IsProbabilityMeasure m' := ⟨hm'1⟩
  let E : Set Ξ := {ω | 0 < S ω}
  have hEm : MeasurableSet E := measurableSet_lt measurable_const hSm
  have hE1 : m' E = 1 := by
    have hEc : m' Eᶜ = 0 := by
      rw [withDensity_apply _ hEm.compl]
      refine setLIntegral_eq_zero hEm.compl fun ω hω => ?_
      have hle : S ω ≤ 0 := not_lt.mp hω
      simp [ENNReal.ofReal_eq_zero.mpr hle]
    have hsum := measure_add_measure_compl (μ := m') hEm
    rw [hEc, add_zero, hm'1] at hsum
    exact hsum
  let f_nn : Ξ → NNReal := fun ω => ⟨S ω, hS0 ω⟩
  have hf_meas : Measurable f_nn := hSm.subtype_mk
  have hf_coe : (fun ω => (f_nn ω : ENNReal)) = fun ω => ENNReal.ofReal (S ω) :=
    funext fun ω => (ENNReal.ofReal_eq_coe_nnreal (hS0 ω)).symm
  have hg' : ∀ j : I, Integrable (g j) m' ∧
      (∫ ω, g j ω ∂m') = ∫ ω, S ω * g j ω ∂m := fun j => by
    have hm'_eq : m' = m.withDensity (fun ω => (f_nn ω : ENNReal)) := by
      dsimp only [m']; rw [hf_coe]
    have h1 := integrable_withDensity_iff_integrable_smul₀ (μ := m) hf_meas.aemeasurable (g := g j)
    have heq : (fun ω => f_nn ω • g j ω) = fun ω => S ω * g j ω := by
      funext ω; rfl
    rw [heq, ← hm'_eq] at h1
    refine ⟨h1.mpr (hg j), ?_⟩
    rw [hm'_eq, integral_withDensity_eq_integral_smul₀ hf_meas.aemeasurable (g j)]
    simp_rw [heq]
  let n := Fintype.card I
  let e : I ≃ Fin n := Fintype.equivFin I
  obtain ⟨k, p, ωs, hp0, hp1, hωsE, hmatch⟩ :=
    fin_dim_realize_eq m' n E hEm hE1 (fun ω j => g (e.symm j) ω) (fun j => (hg' (e.symm j)).1)
  refine ⟨k, p, ωs, hp0, hp1, hωsE, fun j => ?_⟩
  have h := hmatch (e j)
  rw [Equiv.symm_apply_apply] at h
  exact h.trans (hg' j).2

/-! ## Section 2: Algebraic bridges for `ρ_hole`, `boxSpinSq`, `cellIdx`, and `cellVec` -/

/-- Exact Fock 1-RDM identity for a pure hole state `pureOp φ`:
`Tr(c†_{xq} c_{xp} |φ⟩⟨φ|) = ∑_Y amp(φ, Y, xp) * star(amp(φ, Y, xq))`. -/
theorem trace_create_annihilate_pureOp {V : Type*} [Fintype V] [DecidableEq V]
    (φ : Fock V) (xp xq : V) :
    LinearMap.trace ℂ (Fock V) (create xq * annihilate xp * HubbardCoexistence.Phys.pureOp φ) =
      ∑ Y : Finset V,
        amp (stdSign V).sgn (fun X => φ X) Y xp *
          star (amp (stdSign V).sgn (fun X => φ X) Y xq) := by
  have htr : LinearMap.trace ℂ (Fock V)
      (create xq * annihilate xp * HubbardCoexistence.Phys.pureOp φ) =
      ⟪φ, (create xq * annihilate xp) φ⟫_ℂ := by
    have hpure : HubbardCoexistence.Phys.pureOp φ = (innerₛₗ ℂ φ).smulRight φ := by
      ext1 χ; rfl
    have hcomp : create xq * annihilate xp * HubbardCoexistence.Phys.pureOp φ =
        (innerₛₗ ℂ φ).smulRight ((create xq * annihilate xp) φ) := by
      ext1 χ
      simp [Module.End.mul_apply, hpure, map_smul]
    rw [hcomp, LinearMap.trace_smulRight]
    rfl
  rw [htr, Module.End.mul_apply, create, LinearMap.adjoint_inner_right, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have hann : ∀ x : V, (annihilate x φ) Y = amp (stdSign V).sgn (fun X => φ X) Y x := fun x => by
    change (if x ∈ Y then 0 else (jwSign x Y : ℂ) * φ (insert x Y)) =
      if x ∈ Y then 0 else ((∏ z ∈ Y, (stdSign V).sgn z x : ℝ) : ℂ) • φ (insert x Y)
    rfl
  rw [hann xp, hann xq]
  simp

/-- `blochVec` and `nvec` are definitionally equal since `pauli = sigma`. -/
theorem blochVec_eq_nvec (χ : Fin 2 → ℂ) : blochVec χ = nvec χ := rfl

/-- If `cellIdx l v x = cellIdx l v y` with `1 ≤ l ≤ L`, then `torusMaxDist x y ≤ 2 * l`. -/
theorem torusMaxDist_le_of_cellIdx_eq {d L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (hlL : l ≤ L) (v x y : Site d L)
    (h : HubbardDoping.Body.cellIdx l v x = HubbardDoping.Body.cellIdx l v y) :
    torusMaxDist x y ≤ 2 * l := by
  unfold torusMaxDist
  refine Finset.sup_le fun j _ => ?_
  have hj := congrFun h j
  simp only [HubbardDoping.Body.cellIdx] at hj
  set a : ℕ := (x j - v j).val
  set b : ℕ := (y j - v j).val
  have haL : a < L := ZMod.val_lt _
  have hbL : b < L := ZMod.val_lt _
  have hq_lt : L / l - 1 < L := by
    have h1 : 1 ≤ L / l := Nat.div_pos hlL hl
    have h2 : L / l ≤ L := Nat.div_le_self L l
    omega
  have ha_lt : min (a / l) (L / l - 1) < L := lt_of_le_of_lt (min_le_right _ _) hq_lt
  have hb_lt : min (b / l) (L / l - 1) < L := lt_of_le_of_lt (min_le_right _ _) hq_lt
  have hmin_eq : min (a / l) (L / l - 1) = min (b / l) (L / l - 1) := by
    have h1 := congrArg ZMod.val hj
    rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at h1
    exact h1
  -- Both `a` and `b` lie in the same cell interval of width `< 2 * l`
  have hab_diff : (a ≤ b ∧ b - a ≤ 2 * l) ∨ (b ≤ a ∧ a - b ≤ 2 * l) := by
    have hq_pos : 1 ≤ L / l := Nat.div_pos hlL hl
    have hL_lt : L < (L / l + 1) * l := by
      have := Nat.div_add_mod L l
      have hmod := Nat.mod_lt L (by omega : 0 < l)
      nlinarith
    by_cases htop : min (a / l) (L / l - 1) = L / l - 1
    · have ha_ge : (L / l - 1) * l ≤ a := by
        have h1 : L / l - 1 ≤ a / l := by omega
        exact le_trans (Nat.mul_le_mul_right l h1) (Nat.div_mul_le_self a l)
      have hb_ge : (L / l - 1) * l ≤ b := by
        have h1 : L / l - 1 ≤ b / l := by omega
        exact le_trans (Nat.mul_le_mul_right l h1) (Nat.div_mul_le_self b l)
      have hspan : L ≤ (L / l - 1) * l + 2 * l := by
        have : (L / l + 1) * l = (L / l - 1) * l + 2 * l := by
          have : L / l + 1 = (L / l - 1) + 2 := by omega
          rw [this, add_mul]
        omega
      rcases le_total a b with hle | hle
      · exact Or.inl ⟨hle, by omega⟩
      · exact Or.inr ⟨hle, by omega⟩
    · have ha_div : a / l = b / l := by omega
      have ha1 : (a / l) * l ≤ a := Nat.div_mul_le_self a l
      have ha2 : a < (a / l) * l + l := by
        have := Nat.div_add_mod a l; have := Nat.mod_lt a (by omega : 0 < l); nlinarith
      have hb1 : (b / l) * l ≤ b := Nat.div_mul_le_self b l
      have hb2 : b < (b / l) * l + l := by
        have := Nat.div_add_mod b l; have := Nat.mod_lt b (by omega : 0 < l); nlinarith
      rw [ha_div] at ha1 ha2
      rcases le_total a b with hle | hle
      · exact Or.inl ⟨hle, by omega⟩
      · exact Or.inr ⟨hle, by omega⟩
  have hxy_eq : x j - y j = (x j - v j) - (y j - v j) := by ring
  rw [hxy_eq]
  have hcast : (x j - v j) - (y j - v j) = ((a : ZMod L) - (b : ZMod L)) := by
    simp [a, b]
  rw [hcast]
  rcases hab_diff with ⟨hle, hdiff⟩ | ⟨hle, hdiff⟩
  · -- `a ≤ b`: `(a - b : ZMod L) = ((L - (b - a)) : ZMod L)` (when `b > a`)
    by_cases heq : a = b
    · rw [heq]; simp
    · have hlt : a < b := lt_of_le_of_ne hle heq
      have hsub_pos : 0 < b - a := by omega
      have hsub_lt : b - a < L := by omega
      have hval : ((a : ZMod L) - (b : ZMod L)).val = L - (b - a) := by
        have h1 : (a : ZMod L) - (b : ZMod L) = ((L - (b - a) : ℕ) : ZMod L) := by
          rw [Nat.cast_sub (by omega : b - a ≤ L), ZMod.natCast_self, zero_sub,
            Nat.cast_sub hle]; ring
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      rw [hval]
      have : L - (L - (b - a)) = b - a := by omega
      exact (min_le_right _ _).trans (by omega)
  · have hsub_lt : a - b < L := by omega
    have hval : ((a : ZMod L) - (b : ZMod L)).val = a - b := by
      have h1 : (a : ZMod L) - (b : ZMod L) = ((a - b : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hle]
      rw [h1, ZMod.val_natCast_of_lt hsub_lt]
    rw [hval]
    exact (min_le_left _ _).trans hdiff

/-- If `ampl cell X ω g ≠ 0`, then in every cell `c`, `(ω c).2 ⊆ Dc c \ X`,
`2 * (ω c).2.card ≤ (Dc c \ X).card`, and `Dc c ∩ B_flip = (ω c).2`. -/
theorem ampl_ne_zero_cell_props {V ι : Type} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (cell : V → ι) (X : Finset V) (ω : ι → Label V)
    (g : Cfg V → ℂ) (hne : ampl cell X ω g ≠ 0) :
    let Dc (c : ι) := Finset.univ.filter fun x : V => cell x = c
    let B_flip := Finset.univ.filter fun x : V => x ∈ (ω (cell x)).2
    ∀ c : ι,
      (ω c).2 ⊆ Dc c \ X ∧
      2 * (ω c).2.card ≤ (Dc c \ X).card ∧
      Dc c ∩ B_flip = (ω c).2 := by
  intro Dc B_flip c
  have hcell_eq : HubbardDoping.Body.cellSites cell X c = Dc c \ X := by
    ext x
    simp [HubbardDoping.Body.cellSites, Dc, and_comm]
  have hcond : (ω c).2 ⊆ HubbardDoping.Body.cellSites cell X c ∧
      2 * (ω c).2.card ≤ (HubbardDoping.Body.cellSites cell X c).card := by
    by_contra h
    apply hne
    unfold ampl
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hz : cellVec (HubbardDoping.Body.cellSites cell X c) (ω c) σ = 0 := by
      simp [cellVec, h]
    have hprod : (∏ i : ι, cellVec (HubbardDoping.Body.cellSites cell X i) (ω i) σ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c) hz
    rw [hprod, map_zero, zero_mul]
  rw [hcell_eq] at hcond
  refine ⟨hcond.1, hcond.2, ?_⟩
  ext x
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Dc, B_flip]
  constructor
  · rintro ⟨rfl, hx⟩; exact hx
  · intro hx
    have hxD : x ∈ Dc c \ X := hcond.1 hx
    have hcx : cell x = c := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxD).1).2
    exact ⟨hcx, by rwa [hcx]⟩

/-- For the lifted sign rule `liftSign t`, flipping a spin at a singly occupied site `x`
has Jordan–Wigner hop amplitude `+1`. -/
private lemma hopAmp_liftSign_same_site {V : Type*} [Fintype V] [DecidableEq V]
    (t : SignRule V) {x : V} {η : TJConf V} {σ τ : Fin 2}
    (hx : η x = some τ) :
    hopAmp (liftSign t) (x, σ) (x, τ) (emb η) = 1 := by
  unfold hopAmp
  refine Finset.prod_eq_one fun k hk => ?_
  rw [Finset.mem_erase, mem_emb] at hk
  have hkx : k.1 ≠ x := by
    intro h
    have h1 : η x = some k.2 := h ▸ hk.2
    rw [hx, Option.some.injEq] at h1
    exact hk.1 (Prod.ext h h1.symm)
  simp only [liftSign, hkx, ↓reduceIte]
  exact t.sq_one k.1 x

private lemma create_apply_explicit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (χ : Fock ι) (S : Finset ι) :
    (create i χ) S = if i ∈ S then (jwSign i (S.erase i) : ℂ) * χ (S.erase i) else 0 := by
  have h1 : (create i χ) S = ⟪EuclideanSpace.single S (1 : ℂ), create i χ⟫_ℂ := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [h1, create, LinearMap.adjoint_inner_right]
  have hann : annihilate i (EuclideanSpace.single S (1 : ℂ)) =
      if i ∈ S then (jwSign i (S.erase i) : ℂ) • EuclideanSpace.single (S.erase i) (1 : ℂ) else 0 := by
    ext T
    change (if i ∈ T then 0 else (jwSign i T : ℂ) * EuclideanSpace.single S (1 : ℂ) (insert i T)) = _
    by_cases hiT : i ∈ T
    · rw [ite_eq_left hiT]
      split_ifs with hiS
      · have hne : T ≠ S.erase i := fun h => (h ▸ Finset.notMem_erase i S) hiT
        simp [EuclideanSpace.single, PiLp.single_apply, hne]
      · simp
    · rw [ite_eq_right hiT]
      by_cases hTS : insert i T = S
      · have hiS : i ∈ S := hTS ▸ Finset.mem_insert_self i T
        have hTeq : T = S.erase i := by rw [← hTS, Finset.erase_insert hiT]
        simp [hiS, hTeq, EuclideanSpace.single, PiLp.single_apply]
      · simp only [EuclideanSpace.single, PiLp.single_apply, hTS, ↓reduceIte, mul_zero]
        split_ifs with hiS
        · have hTne : T ≠ S.erase i := fun h => hTS (by rw [h, Finset.insert_erase hiS])
          simp [hTne]
        · simp
  rw [hann]
  split_ifs with hiS
  · rw [inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul]
    simp [Complex.conj_ofReal]
  · simp

private lemma create_annihilate_same_site_emb {V : Type*} [Fintype V] [DecidableEq V]
    (ψ : Fock (V × Fin 2)) (x : V) (σ τ : Fin 2) (η : TJConf V) :
    (create (x, σ) * annihilate (x, τ)) ψ (emb η) =
      if η x = some σ then
        let η' : TJConf V := Function.update η x (some τ)
        ((if σ = τ then (1 : ℝ) else
          hopAmp (stdSign (V × Fin 2)) (x, σ) (x, τ) (emb η')) : ℂ) * ψ (emb η')
      else 0 := by
  rw [Module.End.mul_apply, create_apply_explicit]
  have hmem : (x, σ) ∈ emb η ↔ η x = some σ := mem_emb η x σ
  by_cases hx : η x = some σ
  · rw [ite_eq_left (hmem.mpr hx), ite_eq_left hx]
    dsimp only
    let η' : TJConf V := Function.update η x (some τ)
    have hnot : (x, τ) ∉ (emb η).erase (x, σ) := by
      rw [Finset.mem_erase, mem_emb, hx]
      rintro ⟨hne, h1⟩
      exact hne (Prod.ext rfl (Option.some.inj h1).symm)
    change (jwSign (x, σ) ((emb η).erase (x, σ)) : ℂ) *
      (if (x, τ) ∈ (emb η).erase (x, σ) then 0 else
        (jwSign (x, τ) ((emb η).erase (x, σ)) : ℂ) *
          ψ (insert (x, τ) ((emb η).erase (x, σ)))) = _
    rw [ite_eq_right hnot]
    have hins : insert (x, τ) ((emb η).erase (x, σ)) = emb η' := by
      ext ⟨y, ρ⟩
      simp only [Finset.mem_insert, Finset.mem_erase, mem_emb, Prod.mk.injEq, η']
      by_cases hyx : y = x
      · subst hyx
        simp only [Function.update_self, Option.some.injEq, true_and, hx]
        constructor
        · rintro (h | ⟨hne, h⟩)
          · exact h.symm
          · exact absurd (by rw [h]) hne
        · intro h; exact Or.inl h.symm
      · simp [hyx]
    rw [hins, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    by_cases hστ : σ = τ
    · subst hστ
      rw [ite_eq_left rfl]
      unfold jwSign
      rw [← Finset.prod_mul_distrib]
      exact_mod_cast Finset.prod_eq_one fun k _ => (stdSign (V × Fin 2)).sq_one k (x, σ)
    · rw [ite_eq_right hστ]
      have herase_eq : (emb η).erase (x, σ) = (emb η').erase (x, τ) := by
        rw [← hins, Finset.erase_insert hnot]
      rw [herase_eq]
      unfold jwSign hopAmp
      rw [← Finset.prod_mul_distrib]
      rfl
  · rw [ite_eq_right (fun h => hx (hmem.mp h)), ite_eq_right hx]

/-- Exact unitary equivalence between Fock conditional squared window spin and the
`Cfg V` spin-configuration quadratic form under the lifted Jordan–Wigner gauge `gF`. -/
theorem boxSpinSq_holeSetProj_eq_quad_spinA {V ι : Type} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι]
    (gF : Finset (V × Fin 2) → ℝ)
    (hgF_sq : ∀ S, gF S * gF S = 1)
    (hgF_hop : ∀ a b S, b ∈ S → a ∉ S →
      hopAmp (stdSign (V × Fin 2)) a b S =
        gF (hopTo a b S) * gF S * hopAmp (liftSign (stdSign V)) a b S)
    (c : Finset V → ℂ) (hc : ∀ X, ‖c X‖ = 1)
    (ψ : Fock (V × Fin 2)) (hψP : ψ ∈ projectedSpace V)
    (cell : V → ι) (X : Finset V) (I_W : Finset ι) :
    let φ : TJConf V → ℂ := fun η =>
      (gF (emb η) : ℂ) * c (holes η) * ψ (emb η)
    let D (i : ι) := Finset.univ.filter fun x : V => cell x = i ∧ x ∉ X
    let Dc (i : ι) := Finset.univ.filter fun x : V => cell x = i
    let W_inner := I_W.biUnion Dc
    let S'_op (a : Fin 3) : Op V := ∑ i ∈ I_W, spinA (D i) a
    ∑ a : Fin 3, quad (S'_op a * S'_op a) (holeVec φ X) =
      stateExpect (holeSetProj X * boxSpinSq W_inner * holeSetProj X)
        (HubbardCoexistence.Phys.pureOp ψ) := by
  intro φ D Dc W_inner S'_op
  -- Helper: self-adjointness of `spinOp a x`, hence `boxSpinComp W a`
  have hspin_sa : ∀ (a : Fin 3) (x : V), LinearMap.adjoint (spinOp a x) = spinOp a x := fun a x => by
    unfold spinOp
    rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smulₛₗ]
    have hmul_adj : LinearMap.adjoint (create (x, σ) * annihilate (x, τ)) =
        create (x, τ) * annihilate (x, σ) := by
      change LinearMap.adjoint ((create (x, σ)).comp (annihilate (x, τ))) = _
      rw [LinearMap.adjoint_comp, create, LinearMap.adjoint_adjoint]
      rfl
    rw [hmul_adj]
    congr 1
    have hpauli_herm : star (pauli a σ τ) = pauli a τ σ := by
      fin_cases a <;> fin_cases σ <;> fin_cases τ <;> simp [pauli]
    simp only [map_div₀, map_ofNat]
    exact congrArg (· / 2) hpauli_herm
  have hbox_sa : ∀ a : Fin 3, LinearMap.adjoint (boxSpinComp W_inner a) = boxSpinComp W_inner a :=
    fun a => by
      unfold boxSpinComp
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ => hspin_sa a x
  -- Rewrite RHS as `∑ a, ‖boxSpinComp W_inner a (holeSetProj X ψ)‖ ^ 2`
  have hstateExpect_pure : ∀ (B : Module.End ℂ (Fock (V × Fin 2))) (χ : Fock (V × Fin 2)),
      stateExpect B (HubbardCoexistence.Phys.pureOp χ) = (⟪χ, B χ⟫_ℂ).re := fun B χ => by
    unfold stateExpect
    have hpure : HubbardCoexistence.Phys.pureOp χ = (innerₛₗ ℂ χ).smulRight χ := by
      ext1 v; rfl
    have hcomp : B * HubbardCoexistence.Phys.pureOp χ = (innerₛₗ ℂ χ).smulRight (B χ) := by
      ext1 v; simp [Module.End.mul_apply, hpure, map_smul]
    rw [hcomp, LinearMap.trace_smulRight]; rfl
  have hrhs : stateExpect (holeSetProj X * boxSpinSq W_inner * holeSetProj X)
        (HubbardCoexistence.Phys.pureOp ψ) =
      ∑ a : Fin 3, ‖boxSpinComp W_inner a (holeSetProj X ψ)‖ ^ 2 := by
    have hPX_sa : ∀ χ₁ χ₂ : Fock (V × Fin 2),
        ⟪χ₁, holeSetProj X χ₂⟫_ℂ = ⟪holeSetProj X χ₁, χ₂⟫_ℂ := fun χ₁ χ₂ => by
      simp only [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun S _ => ?_
      change (if emptySites S = X then χ₂ S else 0) * star (χ₁ S) =
        χ₂ S * star (if emptySites S = X then χ₁ S else 0)
      split_ifs <;> simp
    rw [hstateExpect_pure, Module.End.mul_apply, Module.End.mul_apply, hPX_sa]
    unfold boxSpinSq
    rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Module.End.mul_apply, ← hbox_sa a, LinearMap.adjoint_inner_right, hbox_sa a]
    simpa [RCLike.re_eq_complex_re] using
      inner_self_eq_norm_sq (𝕜 := ℂ) (boxSpinComp W_inner a (holeSetProj X ψ))
  -- Rewrite LHS as `∑ a, sqn (S'_op a *ᵥ holeVec φ X)`
  have hsigma_herm : ∀ (a : Fin 3) (s1 s2 : Fin 2), star (sigma a s2 s1) = sigma a s1 s2 := by
    intro a s1 s2; fin_cases a <;> fin_cases s1 <;> fin_cases s2 <;> simp [sigma]
  have hS'_herm : ∀ a : Fin 3, (S'_op a)ᴴ = S'_op a := fun a => by
    dsimp only [S'_op]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold spinA
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ext σ τ
    simp only [Matrix.conjTranspose_apply, siteOp, Matrix.of_apply]
    by_cases h1 : ∀ y, y ≠ x → τ y = σ y
    · have h2 : ∀ y, y ≠ x → σ y = τ y := fun y hy => (h1 y hy).symm
      rw [ite_eq_left h1, ite_eq_left h2]
      simp [hsigma_herm]
    · have h2 : ¬∀ y, y ≠ x → σ y = τ y := fun h => h1 fun y hy => (h y hy).symm
      rw [ite_eq_right h1, ite_eq_right h2, star_zero]
  have hlhs : ∑ a : Fin 3, quad (S'_op a * S'_op a) (holeVec φ X) =
      ∑ a : Fin 3, sqn (S'_op a *ᵥ holeVec φ X) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold quad sqn
    rw [← Matrix.mulVec_mulVec]
    have hdot : ∀ g : Cfg V → ℂ, star (holeVec φ X) ⬝ᵥ S'_op a *ᵥ g =
        star (S'_op a *ᵥ holeVec φ X) ⬝ᵥ g := fun g => by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
      have hent : conj (S'_op a τ σ) = S'_op a σ τ := by
        have := congrFun (congrFun (hS'_herm a) σ) τ
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
      rw [hent]; ring
    rw [hdot (S'_op a *ᵥ holeVec φ X), dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun a _ => ?_
  -- Show `sqn (S'_op a *ᵥ holeVec φ X) = ‖boxSpinComp W_inner a (holeSetProj X ψ)‖ ^ 2`
  have hS'_eq : S'_op a = spinA (W_inner \ X) a := by
    dsimp only [S'_op, spinA]
    have hdisj : (I_W : Set ι).PairwiseDisjoint D := by
      intro i _ j _ hij
      change Disjoint (D i) (D j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      exact hij ((Finset.mem_filter.mp hxi).2.1.symm.trans (Finset.mem_filter.mp hxj).2.1)
    rw [← Finset.sum_biUnion hdisj]
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, D, Dc, W_inner]
    constructor
    · rintro ⟨i, hi, hcx, hxX⟩; exact ⟨⟨i, hi, hcx⟩, hxX⟩
    · rintro ⟨⟨i, hi, hcx⟩, hxX⟩; exact ⟨i, hi, hcx, hxX⟩
  -- For `σ : Cfg V` with `∀ x ∈ X, σ x = 0`, let `confOfX σ` be the `TJConf` with holes `X`
  let confOfX : Cfg V → TJConf V := fun σ y => if y ∈ X then none else some (σ y)
  have hholes_conf : ∀ σ, holes (confOfX σ) = X := fun σ => by
    ext y; simp [confOfX]
  -- Pointwise norm equality on `Cfg V` vs `Fock (V × Fin 2)`
  have hstep_pt : ∀ σ : Cfg V,
      ‖(S'_op a *ᵥ holeVec φ X) σ‖ ^ 2 =
        if ∀ x ∈ X, σ x = 0 then
          ‖(boxSpinComp W_inner a (holeSetProj X ψ)) (emb (confOfX σ))‖ ^ 2
        else 0 := by
    intro σ
    rw [hS'_eq]
    by_cases hσX : ∀ x ∈ X, σ x = 0
    · rw [ite_eq_left hσX]
      -- Show `(spinA (W_inner \ X) a *ᵥ holeVec φ X) σ = gF(emb(confOfX σ)) * c(X) * (boxSpinComp W_inner a (holeSetProj X ψ)) (emb(confOfX σ))`
      have hval : (spinA (W_inner \ X) a *ᵥ holeVec φ X) σ =
          ((gF (emb (confOfX σ)) : ℂ) * c X) *
            (boxSpinComp W_inner a (holeSetProj X ψ)) (emb (confOfX σ)) := by
        unfold spinA boxSpinComp
        rw [Matrix.sum_mulVec, Finset.sum_apply, LinearMap.sum_apply, WithLp.ofLp_sum,
          Finset.sum_apply, Finset.mul_sum]
        have hzero_inX : ∀ x ∈ W_inner, x ∈ X →
            (spinOp a x (holeSetProj X ψ)) (emb (confOfX σ)) = 0 := by
          intro x _ hxX
          unfold spinOp
          rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun s1 _ => ?_
          rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun s2 _ => ?_
          rw [LinearMap.smul_apply, PiLp.smul_apply, create_annihilate_same_site_emb]
          have hnone : confOfX σ x = none := by simp [confOfX, hxX]
          simp [hnone]
        have hsum_sdiff :
            ∑ x ∈ W_inner, ((gF (emb (confOfX σ)) : ℂ) * c X) *
              (spinOp a x (holeSetProj X ψ)) (emb (confOfX σ)) =
            ∑ x ∈ W_inner \ X, ((gF (emb (confOfX σ)) : ℂ) * c X) *
              (spinOp a x (holeSetProj X ψ)) (emb (confOfX σ)) := by
          symm
          refine Finset.sum_subset Finset.sdiff_subset fun x hxW hxn => ?_
          have hxX : x ∈ X := by
            by_contra hxX; exact hxn (Finset.mem_sdiff.mpr ⟨hxW, hxX⟩)
          rw [hzero_inX x hxW hxX, mul_zero]
        rw [hsum_sdiff]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxX : x ∉ X := (Finset.mem_sdiff.mp hx).2
        -- Expand LHS `siteOp x ((1/2) • sigma a) *ᵥ holeVec φ X` at `σ`
        have hlhs_x : (siteOp x ((1 / 2 : ℂ) • sigma a) *ᵥ holeVec φ X) σ =
            ∑ τ : Fin 2, (sigma a (σ x) τ / 2) * holeVec φ X (Function.update σ x τ) := by
          simp only [Matrix.mulVec, dotProduct, siteOp, Matrix.of_apply, Matrix.smul_apply,
            smul_eq_mul]
          have hfilt : ∀ τ' : Cfg V,
              (if ∀ y, y ≠ x → σ y = τ' y then (1 / 2 : ℂ) * sigma a (σ x) (τ' x) else 0) *
                holeVec φ X τ' =
              if τ' = Function.update σ x (τ' x) then
                (sigma a (σ x) (τ' x) / 2) * holeVec φ X (Function.update σ x (τ' x))
              else 0 := fun τ' => by
            have hiff : (∀ y, y ≠ x → σ y = τ' y) ↔ τ' = Function.update σ x (τ' x) := by
              constructor
              · intro h; funext y
                by_cases hyx : y = x
                · subst hyx; simp
                · rw [Function.update_of_ne hyx]; exact (h y hyx).symm
              · intro h y hyx
                have := congrFun h y
                rw [Function.update_of_ne hyx] at this
                exact this.symm
            by_cases h : ∀ y, y ≠ x → σ y = τ' y
            · rw [ite_eq_left h, ite_eq_left (hiff.mp h), ← hiff.mp h]; ring
            · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h')), zero_mul]
          simp_rw [hfilt]
          rw [← Finset.sum_filter]
          symm
          refine Finset.sum_nbij (fun τ : Fin 2 => Function.update σ x τ)
            (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
            (fun τ₁ _ τ₂ _ heq => by simpa using congrFun heq x)
            (fun τ' hτ' => ⟨τ' x, Finset.mem_univ _, (Finset.mem_filter.mp hτ').2.symm⟩)
            (fun τ _ => by simp)
        rw [hlhs_x]
        -- Expand RHS `spinOp a x (holeSetProj X ψ)` at `emb (confOfX σ)`
        unfold spinOp
        simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
        rw [Finset.mul_sum]
        have honly : ∀ s1 : Fin 2, s1 ≠ σ x →
            ((gF (emb (confOfX σ)) : ℂ) * c X) *
              ∑ τ : Fin 2, (((pauli a s1 τ / 2) • (create (x, s1) * annihilate (x, τ)))
                (holeSetProj X ψ)) (emb (confOfX σ)) = 0 := fun s1 hs1 => by
          have hz : ∑ τ : Fin 2, (((pauli a s1 τ / 2) • (create (x, s1) * annihilate (x, τ)))
              (holeSetProj X ψ)) (emb (confOfX σ)) = 0 := by
            refine Finset.sum_eq_zero fun τ _ => ?_
            rw [LinearMap.smul_apply, PiLp.smul_apply, create_annihilate_same_site_emb]
            have hne : confOfX σ x ≠ some s1 := by
              simp [confOfX, hxX, hs1.symm]
            rw [ite_eq_right hne, smul_zero]
          rw [hz, mul_zero]
        rw [Finset.sum_eq_single (σ x) (fun s1 _ hs1 => honly s1 hs1) (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [LinearMap.smul_apply, PiLp.smul_apply, create_annihilate_same_site_emb]
        have hx_some : confOfX σ x = some (σ x) := by simp [confOfX, hxX]
        rw [ite_eq_left hx_some]
        dsimp only
        have hupd_conf : Function.update (confOfX σ) x (some τ) = confOfX (Function.update σ x τ) := by
          funext y
          by_cases hyx : y = x
          · subst hyx; simp [confOfX, hxX]
          · simp [Function.update_of_ne hyx, confOfX]
        rw [hupd_conf, smul_eq_mul]
        -- Simplify `holeSetProj X ψ (emb (confOfX ...))` = `ψ (emb (confOfX ...))`
        have hemp_eq : ∀ η : TJConf V, emptySites (emb η) = holes η := fun η => by
          ext y
          simp only [emptySites, Finset.mem_filter, Finset.mem_univ, true_and, mem_emb, mem_holes]
          cases hy : η y with
          | none => simp
          | some ρ => rcases (by decide : ∀ r : Fin 2, r = 0 ∨ r = 1) ρ with rfl | rfl <;> simp
        have hPX_val : (holeSetProj X ψ) (emb (confOfX (Function.update σ x τ))) =
            ψ (emb (confOfX (Function.update σ x τ))) := by
          change (if emptySites (emb (confOfX (Function.update σ x τ))) = X then _ else 0) = _
          rw [hemp_eq, hholes_conf, ite_eq_left rfl]
        rw [hPX_val]
        -- Compute `holeVec φ X (Function.update σ x τ)`
        have hσ'_X : ∀ y ∈ X, Function.update σ x τ y = 0 := fun y hy => by
          have hyx : y ≠ x := fun h => hxX (h ▸ hy)
          rw [Function.update_of_ne hyx]; exact hσX y hy
        have hhv : holeVec φ X (Function.update σ x τ) =
            (gF (emb (confOfX (Function.update σ x τ))) : ℂ) * c X *
              ψ (emb (confOfX (Function.update σ x τ))) := by
          unfold holeVec
          rw [ite_eq_left hσ'_X]
          change (gF (emb (confOfX (Function.update σ x τ))) : ℂ) *
            c (holes (confOfX (Function.update σ x τ))) *
            ψ (emb (confOfX (Function.update σ x τ))) = _
          rw [hholes_conf]
        rw [hhv]
        have hpauli_eq : pauli a (σ x) τ = sigma a (σ x) τ := rfl
        rw [hpauli_eq]
        -- Compute the gauge factor `gF(S) * (if σ x = τ then 1 else hopAmp) = gF(S')`!
        have hgauge_eq : gF (emb (confOfX σ)) *
            (if σ x = τ then (1 : ℝ) else
              hopAmp (stdSign (V × Fin 2)) (x, σ x) (x, τ)
                (emb (confOfX (Function.update σ x τ)))) =
            gF (emb (confOfX (Function.update σ x τ))) := by
          by_cases hστ : σ x = τ
          · rw [ite_eq_left hστ, mul_one]
            have hupd_id : Function.update σ x τ = σ := by
              rw [← hστ, Function.update_eq_self]
            rw [hupd_id]
          · rw [ite_eq_right hστ]
            have hmem_τ : (x, τ) ∈ emb (confOfX (Function.update σ x τ)) := by
              simp [mem_emb, confOfX, hxX]
            have hnmem_σ : (x, σ x) ∉ emb (confOfX (Function.update σ x τ)) := by
              simp [mem_emb, confOfX, hxX, Ne.symm hστ]
            have hhopTo : hopTo (x, σ x) (x, τ) (emb (confOfX (Function.update σ x τ))) =
                emb (confOfX σ) := by
              ext ⟨y, ρ⟩
              simp only [hopTo, Finset.mem_insert, Finset.mem_erase, mem_emb, Prod.mk.injEq,
                confOfX]
              by_cases hyx : y = x
              · subst hyx
                simp only [hxX, ↓reduceIte, Function.update_self, Option.some.injEq, true_and]
                constructor
                · rintro (h | ⟨hne, h⟩)
                  · exact h.symm
                  · exact absurd (by rw [h]) hne
                · intro h; exact Or.inl h.symm
              · simp [hyx]
            rw [hgF_hop (x, σ x) (x, τ) _ hmem_τ hnmem_σ, hhopTo,
              hopAmp_liftSign_same_site (stdSign V) (by simp [confOfX, hxX] : confOfX (Function.update σ x τ) x = some τ),
              mul_one]
            have hsq := hgF_sq (emb (confOfX σ))
            linear_combination gF (emb (confOfX (Function.update σ x τ))) * hsq
        have hgc : ((gF (emb (confOfX σ)) : ℂ) *
            ((if σ x = τ then ((1 : ℝ) : ℂ) else
              (hopAmp (stdSign (V × Fin 2)) (x, σ x) (x, τ)
                (emb (confOfX (Function.update σ x τ))) : ℂ)))) =
            (gF (emb (confOfX (Function.update σ x τ))) : ℂ) := by
          by_cases hστ : σ x = τ <;> simp only [hστ, ↓reduceIte] at hgauge_eq ⊢
          · exact_mod_cast hgauge_eq
          · exact_mod_cast hgauge_eq
        calc (sigma a (σ x) τ / 2) *
              ((gF (emb (confOfX (Function.update σ x τ))) : ℂ) * c X *
                ψ (emb (confOfX (Function.update σ x τ))))
            = (sigma a (σ x) τ / 2) *
                (((gF (emb (confOfX σ)) : ℂ) *
                  (if σ x = τ then ((1 : ℝ) : ℂ) else
                    (hopAmp (stdSign (V × Fin 2)) (x, σ x) (x, τ)
                      (emb (confOfX (Function.update σ x τ))) : ℂ))) * c X *
                  ψ (emb (confOfX (Function.update σ x τ)))) := by rw [hgc]
          _ = (gF (emb (confOfX σ)) : ℂ) * c X *
                ((sigma a (σ x) τ / 2) *
                  ((if σ x = τ then ((1 : ℝ) : ℂ) else
                    (hopAmp (stdSign (V × Fin 2)) (x, σ x) (x, τ)
                      (emb (confOfX (Function.update σ x τ))) : ℂ)) *
                    ψ (emb (confOfX (Function.update σ x τ))))) := by ring
      rw [hval, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hc X, mul_one]
      have habs : |gF (emb (confOfX σ))| = 1 := by
        have hsq : |gF (emb (confOfX σ))| ^ 2 = 1 ^ 2 := by
          rw [sq_abs, sq, hgF_sq, one_pow]
        nlinarith [abs_nonneg (gF (emb (confOfX σ)))]
      rw [habs, one_mul]
    · rw [ite_eq_right hσX]
      -- If `∃ y ∈ X, σ y ≠ 0`, then `(spinA (W_inner \ X) a *ᵥ holeVec φ X) σ = 0`
      have hzero : (spinA (W_inner \ X) a *ᵥ holeVec φ X) σ = 0 := by
        unfold spinA
        rw [Matrix.sum_mulVec, Finset.sum_apply]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxX : x ∉ X := (Finset.mem_sdiff.mp hx).2
        simp only [Matrix.mulVec, dotProduct, siteOp, Matrix.of_apply]
        refine Finset.sum_eq_zero fun τ' _ => ?_
        split_ifs with hmatch
        · have hnot : ¬∀ y ∈ X, τ' y = 0 := by
            intro h
            apply hσX
            intro y hy
            rw [hmatch y (fun hyx => hxX (hyx ▸ hy))]
            exact h y hy
          simp [holeVec, hnot]
        · simp
      rw [hzero, norm_zero, zero_pow two_ne_zero]
  -- Sum `hstep_pt` over all `σ : Cfg V` and match with `‖boxSpinComp W_inner a (holeSetProj X ψ)‖ ^ 2`
  unfold sqn
  simp_rw [hstep_pt]
  rw [PiLp.norm_sq_eq_of_L2]
  -- Show `boxSpinComp W_inner a (holeSetProj X ψ)` vanishes outside `{emb (confOfX σ) | ∀ x ∈ X, σ x = 0}`
  have hsupp_box : ∀ S : Finset (V × Fin 2),
      (¬∃ σ : Cfg V, (∀ x ∈ X, σ x = 0) ∧ emb (confOfX σ) = S) →
      (boxSpinComp W_inner a (holeSetProj X ψ)) S = 0 := by
    intro S hS
    -- `holeSetProj X ψ` is in `projectedSpace V` and supported on `{S | emptySites S = X}`
    have hPX_proj : holeSetProj X ψ ∈ projectedSpace V := by
      intro T hT
      change (if emptySites T = X then ψ T else 0) = 0
      rw [hψP T hT]; split_ifs <;> rfl
    have hspin_pres : ∀ x : V, (spinOp a x (holeSetProj X ψ)) S = 0 := fun x => by
      by_cases hnd : NoDouble S
      · -- `S = emb η` for some `η : TJConf V`
        let η : TJConf V := fun y =>
          if (y, (0 : Fin 2)) ∈ S then some 0
          else if (y, (1 : Fin 2)) ∈ S then some 1
          else none
        have hemb_S : emb η = S := by
          ext ⟨y, ρ⟩
          rw [mem_emb]
          rcases (by decide : ∀ r : Fin 2, r = 0 ∨ r = 1) ρ with rfl | rfl
          · by_cases h0 : (y, (0 : Fin 2)) ∈ S <;> simp [η, h0]
          · by_cases h0 : (y, (0 : Fin 2)) ∈ S
            · have h1 : (y, (1 : Fin 2)) ∉ S := fun h1 => hnd y ⟨h0, h1⟩
              simp [η, h0, h1]
            · by_cases h1 : (y, (1 : Fin 2)) ∈ S <;> simp [η, h0, h1]
        have hholes_ne : holes η ≠ X := by
          intro hEq
          apply hS
          refine ⟨fun y => (η y).getD 0, fun y hy => ?_, ?_⟩
          · have : η y = none := (mem_holes η y).mp (hEq.symm ▸ hy)
            simp [this]
          · rw [← hemb_S]; congr 1; funext y
            by_cases hyX : y ∈ X
            · have : η y = none := (mem_holes η y).mp (hEq.symm ▸ hyX)
              simp [confOfX, hyX, this]
            · have hne : η y ≠ none := fun h => hyX (hEq ▸ (mem_holes η y).mpr h)
              cases hyval : η y with
              | none => exact absurd hyval hne
              | some ρ => simp [confOfX, hyX, hyval]
        rw [← hemb_S]
        unfold spinOp
        rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun s1 _ => ?_
        rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun s2 _ => ?_
        rw [LinearMap.smul_apply, PiLp.smul_apply, create_annihilate_same_site_emb]
        by_cases hx : η x = some s1
        · rw [ite_eq_left hx]
          dsimp only
          have hemp_upd : emptySites (emb (Function.update η x (some s2))) = holes η := by
            ext y
            simp only [emptySites, Finset.mem_filter, Finset.mem_univ, true_and, mem_emb, mem_holes]
            by_cases hyx : y = x
            · subst hyx
              simp only [Function.update_self, hx, reduceCtorEq, iff_false, not_and, not_not]
              rcases (by decide : ∀ r : Fin 2, r = 0 ∨ r = 1) s2 with rfl | rfl <;> simp
            · rw [Function.update_of_ne hyx]
              cases hy : η y with
              | none => simp
              | some ρ => rcases (by decide : ∀ r : Fin 2, r = 0 ∨ r = 1) ρ with rfl | rfl <;> simp
          change (pauli a s1 s2 / 2) * (_ * (if emptySites (emb (Function.update η x (some s2))) = X then _ else 0)) = 0
          rw [hemp_upd, ite_eq_right hholes_ne, mul_zero, mul_zero]
        · rw [ite_eq_right hx, smul_zero]
      · -- `¬ NoDouble S`: `spinOp a x` preserves `projectedSpace V`!
        unfold spinOp
        rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun s1 _ => ?_
        rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun s2 _ => ?_
        rw [LinearMap.smul_apply, PiLp.smul_apply]
        -- Show `(create (x, s1) * annihilate (x, s2)) (holeSetProj X ψ) S = 0` when `¬ NoDouble S`
        have hzero_nd : ((create (x, s1) * annihilate (x, s2)) (holeSetProj X ψ)) S = 0 := by
          rw [Module.End.mul_apply, create_apply_explicit]
          split_ifs with hs1S
          · change (jwSign (x, s1) (S.erase (x, s1)) : ℂ) *
              (if (x, s2) ∈ S.erase (x, s1) then 0 else
                (jwSign (x, s2) (S.erase (x, s1)) : ℂ) *
                  (holeSetProj X ψ) (insert (x, s2) (S.erase (x, s1)))) = 0
            split_ifs with hs2
            · simp
            · have hnd' : ¬NoDouble (insert (x, s2) (S.erase (x, s1))) := by
                intro h
                apply hnd
                intro y ⟨hy0, hy1⟩
                by_cases hyx : y = x
                · subst hyx
                  rcases (by decide : ∀ r : Fin 2, r = 0 ∨ r = 1) s1 with rfl | rfl
                  · have h1e : (y, (1 : Fin 2)) ∈ S.erase (y, (0 : Fin 2)) :=
                      Finset.mem_erase.mpr ⟨fun h => absurd (Prod.mk.inj h).2 (by decide), hy1⟩
                    rcases (by decide : ∀ r : Fin 2, r = 0 ∨ r = 1) s2 with rfl | rfl
                    · exact h y ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h1e⟩
                    · exact hs2 h1e
                  · have h0e : (y, (0 : Fin 2)) ∈ S.erase (y, (1 : Fin 2)) :=
                      Finset.mem_erase.mpr ⟨fun h => absurd (Prod.mk.inj h).2 (by decide), hy0⟩
                    rcases (by decide : ∀ r : Fin 2, r = 0 ∨ r = 1) s2 with rfl | rfl
                    · exact hs2 h0e
                    · exact h y ⟨Finset.mem_insert_of_mem h0e, Finset.mem_insert_self _ _⟩
                · refine h y ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hy0⟩),
                    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hy1⟩)⟩ <;>
                    exact fun heq => hyx (Prod.mk.inj heq).1
              rw [hPX_proj _ hnd', mul_zero, mul_zero]
          · rfl
        rw [hzero_nd, smul_zero]
    unfold boxSpinComp
    rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun x _ => hspin_pres x
  -- Bijection between `{σ : Cfg V | ∀ x ∈ X, σ x = 0}` and its image under `emb ∘ confOfX`
  rw [← Finset.sum_filter]
  let A_cfg : Finset (Cfg V) := Finset.univ.filter fun σ : Cfg V => ∀ x ∈ X, σ x = 0
  have hinj : Set.InjOn (fun σ : Cfg V => emb (confOfX σ)) (A_cfg : Set (Cfg V)) := by
    intro σ₁ h₁ σ₂ h₂ heq
    have h1X := (Finset.mem_filter.mp h₁).2
    have h2X := (Finset.mem_filter.mp h₂).2
    have hconf : confOfX σ₁ = confOfX σ₂ := emb_injective heq
    funext y
    by_cases hyX : y ∈ X
    · rw [h1X y hyX, h2X y hyX]
    · have := congrFun hconf y
      simpa [confOfX, hyX] using this
  have hsub : ∑ S : Finset (V × Fin 2), ‖(boxSpinComp W_inner a (holeSetProj X ψ)) S‖ ^ 2 =
      ∑ S ∈ A_cfg.image (fun σ => emb (confOfX σ)),
        ‖(boxSpinComp W_inner a (holeSetProj X ψ)) S‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot => ?_
    have hnot : ¬∃ σ : Cfg V, (∀ x ∈ X, σ x = 0) ∧ emb (confOfX σ) = S := by
      rintro ⟨σ, hσX, rfl⟩
      exact hSnot (Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσX⟩, rfl⟩)
    rw [hsupp_box S hnot, norm_zero, zero_pow two_ne_zero]
  rw [hsub, Finset.sum_image (fun σ₁ h₁ σ₂ h₂ heq => hinj h₁ h₂ heq)]

end HubbardSurface.Sec7Lem
