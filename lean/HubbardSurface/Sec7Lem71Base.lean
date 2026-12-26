-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Defs
public import HubbardSurface.Sec7Caratheodory
public import HubbardFerro.Defs
public import HubbardFerro.Excess.LatticeJ
public import HubbardFerro.Total.Section3
public import HubbardPlane.Body.Window
public import HubbardPlane.Body.General
public import HubbardTexture.Body.Window
public import HubbardTexture.Body.General
public import HubbardPlane.Main.States
public import HubbardTexture.Main.States
public import HubbardDoping.Main.Infinite
import HubbardCoexistence.Phys.PhaseSplit.Energy
import HubbardCoexistence.Phys.DropletFinal
import HubbardCoexistence.Phys.Bridge
import HubbardCoexistence.Phys.Compare.Density

/-!
# Base Window-Cover, Gauge, and `formQ` Machinery for Lemma 7.1 (`Sec7Lem71`)

Adapts the private `WindowCover`, `GeneralGauge`, and `formQ`/`windowGamma`/measurability helpers
from `HubbardFerro.Total.RetainedExcess`, upgrading `gauge_kin_le` to also expose exact
`holeSetProb` and conditional squared-window-spin unitary equivalences (`boxSpinSq_holeSetProj_eq_quad_spinA`),
plus conjugate-Bloch and spin-square integrability bridges for `Sec7Lem71`.
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Sec7Lem

open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardDoping
  HubbardDoping.Body HubbardDoping.Spin HubbardFerro HubbardSurface
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate

/-! ### Section 2: Cube-window partition of unity (`windowBox_cover`) -/

section WindowCover

private lemma torusCoord_val_int {L : ℕ} [NeZero L] (v : ℤ)
    (hlo : -(L : ℤ) < 2 * v) (hhi : 2 * v ≤ (L : ℤ)) :
    torusCoord (v : ZMod L) = v := by
  have hLpos : 0 < L := NeZero.pos L
  unfold torusCoord
  by_cases hv : 0 ≤ v
  · have hvL : v.toNat < L := by omega
    have hval : ((v : ZMod L).val : ℤ) = v := by
      rw [show (v : ZMod L) = ((v.toNat : ℕ) : ZMod L) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hv]]
      rw [ZMod.val_natCast_of_lt hvL, Int.toNat_of_nonneg hv]
    have h2 : 2 * (v : ZMod L).val ≤ L := by omega
    rw [if_pos h2, hval]
  · have hpos : 0 < (L : ℤ) + v := by omega
    have hlt : ((L : ℤ) + v).toNat < L := by omega
    have hcast : (v : ZMod L) = ((((L : ℤ) + v).toNat : ℕ) : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos.le, Int.cast_add, Int.cast_natCast,
        ZMod.natCast_self, zero_add]
    have hval : ((v : ZMod L).val : ℤ) = (L : ℤ) + v := by
      rw [hcast, ZMod.val_natCast_of_lt hlt, Int.toNat_of_nonneg hpos.le]
    have h2 : ¬ 2 * (v : ZMod L).val ≤ L := by omega
    rw [if_neg h2, hval]; omega

private lemma torusCoord_eq_cast {L : ℕ} [NeZero L] (a : ZMod L) :
    ((torusCoord a : ℤ) : ZMod L) = a := by
  unfold torusCoord
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      sub_zero]

private lemma card_torusCoord_ball_1d {L H : ℕ} [NeZero L] (hHL : 2 * H < L) (c : ZMod L) :
    (Finset.univ.filter fun y : ZMod L => |(torusCoord (y - c) : ℝ)| ≤ (H : ℝ)).card ≤
      2 * H + 1 := by
  have hsub : (Finset.univ.filter fun y : ZMod L => |(torusCoord (y - c) : ℝ)| ≤ (H : ℝ)) ⊆
      (Finset.Icc (-(H : ℤ)) (H : ℤ)).image fun v : ℤ => c + (v : ZMod L) := by
    intro y hy
    have hle : |(torusCoord (y - c) : ℝ)| ≤ (H : ℝ) := (Finset.mem_filter.mp hy).2
    have hleZ : -(H : ℤ) ≤ torusCoord (y - c) ∧ torusCoord (y - c) ≤ (H : ℤ) := by
      have habs := abs_le.mp hle
      exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
    refine Finset.mem_image.mpr ⟨torusCoord (y - c), Finset.mem_Icc.mpr hleZ, ?_⟩
    rw [torusCoord_eq_cast, add_sub_cancel]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Int.card_Icc]
  omega

private lemma circ_nonneg_le_one :
    ∃ P Q : ℝ → ℝ,
      (∀ u, P u ^ 2 + Q u ^ 2 = 1) ∧
      (∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ P u ∧ P u ≤ 1 ∧ 0 ≤ Q u ∧ Q u ≤ 1) ∧
      P 0 = 0 ∧ Q 0 = 1 ∧ P 1 = 1 ∧ Q 1 = 0 ∧
      ∀ u v, (P v - P u) ^ 2 + (Q v - Q u) ^ 2 ≤ 4 * (v - u) ^ 2 := by
  refine ⟨fun u => 2 * u / (1 + u ^ 2), fun u => (1 - u ^ 2) / (1 + u ^ 2),
    ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro u
    have h : (1 + u ^ 2) ≠ 0 := by positivity
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h)]; ring
  · intro u hu0 hu1
    have hd : 0 < 1 + u ^ 2 := by positivity
    refine ⟨by positivity, (div_le_one hd).mpr (by nlinarith [sq_nonneg (1 - u)]),
      div_nonneg (by nlinarith) hd.le, (div_le_one hd).mpr (by nlinarith)⟩
  · intro u v
    have h : (1 + u ^ 2) ≠ 0 := by positivity
    have h' : (1 + v ^ 2) ≠ 0 := by positivity
    have e : (2 * v / (1 + v ^ 2) - 2 * u / (1 + u ^ 2)) ^ 2 +
        ((1 - v ^ 2) / (1 + v ^ 2) - (1 - u ^ 2) / (1 + u ^ 2)) ^ 2 =
        4 * (v - u) ^ 2 / ((1 + u ^ 2) * (1 + v ^ 2)) := by
      rw [div_sub_div _ _ h' h, div_sub_div _ _ h' h, div_pow, div_pow, ← add_div,
        div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero h' h)) (mul_ne_zero h h')]; ring
    rw [e]
    apply div_le_self (by positivity)
    nlinarith [sq_nonneg u, sq_nonneg v, mul_nonneg (sq_nonneg u) (sq_nonneg v)]

private lemma two_sum_fin {n : ℕ} (k q : Fin n) (h : q ≠ k) (A B : ℝ) :
    ∑ i, (A * (if i = k then 1 else 0) + B * (if i = q then 1 else 0)) ^ 2 = A ^ 2 + B ^ 2 := by
  have e : ∀ i : Fin n, (A * (if i = k then 1 else 0) + B * (if i = q then 1 else 0)) ^ 2 =
      (if i = k then A ^ 2 else 0) + (if i = q then B ^ 2 else 0) := by
    intro i
    by_cases h1 : i = k
    · simp [h1, Ne.symm h]
    · by_cases h2 : i = q
      · simp [h2, h]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib]; simp

private lemma real_prod_le_prod' {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    (∏ a ∈ s, f a) ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have hfs : ∀ b ∈ s, 0 ≤ f b := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hfgs : ∀ b ∈ s, f b ≤ g b := fun b hb => hfg b (Finset.mem_insert_of_mem hb)
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (hfa.trans hfga)

private lemma one_dim_eq_aux (s K S L N q remL : ℕ) [NeZero L]
    (hs : 1 ≤ s) (hS : 4 * s ≤ S) (hN2 : 2 ≤ N) (hSq : S ≤ q)
    (hLdiv : N * q + remL = L) (hrem_lt : remL < N) :
    ∃ (a b : Fin N → ℕ) (ζ : Fin N → ZMod L → ℝ),
      (∀ i, q ≤ b i ∧ b i ≤ q + 1) ∧
      (∀ i x, 0 ≤ ζ i x ∧ ζ i x ≤ 1) ∧
      (∀ x, ∑ i, ζ i x ^ 2 = 1) ∧
      (∀ x, ∑ i, (ζ i (x + 1) - ζ i x) ^ 2 ≤ 4 / (s : ℝ) ^ 2) ∧
      (∀ i x, ζ i x ≠ 0 → ∃ v : ℕ, 1 ≤ v ∧ v ≤ q + s ∧ x = (a i : ZMod L) + (v : ZMod L)) ∧
      ((Finset.univ.filter fun x : ZMod L =>
          ¬∃ i : Fin N, ∀ y : ZMod L, |(torusCoord (y - x) : ℝ)| ≤ (K : ℝ) → ζ i y = 1).card : ℝ) ≤
        (N : ℝ) * (s + 2 * K) := by
  have hS0 : 0 < S := by omega
  have hNpos : 0 < N := by omega
  have hqpos : 0 < q := by omega
  let b : Fin N → ℕ := fun i => if i.val < remL then q + 1 else q
  let a : Fin N → ℕ := fun i => i.val * q + min i.val remL
  have hb_bounds : ∀ i, q ≤ b i ∧ b i ≤ q + 1 := fun i => by dsimp only [b]; split_ifs <;> omega
  have hab_step : ∀ (i : Fin N) (hi : i.val + 1 < N), a ⟨i.val + 1, hi⟩ = a i + b i := by
    intro i hi
    dsimp only [a, b]
    rw [Nat.succ_mul]
    by_cases h1 : i.val < remL
    · rw [ite_eq_left h1, min_eq_left (by omega : i.val + 1 ≤ remL), min_eq_left (by omega : i.val ≤ remL)]
      omega
    · rw [ite_eq_right h1, min_eq_right (by omega : remL ≤ i.val + 1), min_eq_right (by omega : remL ≤ i.val)]
      omega
  have ha_mono : ∀ i j : Fin N, i.val ≤ j.val → a i ≤ a j := by
    intro i j hij
    dsimp only [a]
    have h1 := Nat.mul_le_mul_right q hij
    have h2 : min i.val remL ≤ min j.val remL := min_le_min_right remL hij
    omega
  have hab_last : a ⟨N - 1, by omega⟩ + b ⟨N - 1, by omega⟩ = L := by
    dsimp only [a, b]
    have hnot : ¬ (N - 1 < remL) := by omega
    rw [ite_eq_right hnot, min_eq_right (by omega : remL ≤ N - 1)]
    have hmul : (N - 1) * q + q = N * q := by
      cases N with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    omega
  have hab_le_L : ∀ i : Fin N, a i + b i ≤ L := by
    intro i
    have hiLt := i.isLt
    by_cases hlast : i.val + 1 < N
    · rw [← hab_step i hlast]
      have hle := ha_mono ⟨i.val + 1, hlast⟩ ⟨N - 1, by omega⟩ (by dsimp; omega)
      omega
    · have hi_last : i = ⟨N - 1, by omega⟩ := by ext; dsimp; omega
      rw [hi_last, hab_last]
  let cut : ℕ := remL * (q + 1)
  have hcut_add : cut + (N - remL) * q = L := by
    dsimp only [cut]
    have hsub : (N - remL) * q + remL * q = N * q := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    nlinarith
  let kNat : ℕ → ℕ := fun p =>
    if p < cut then p / (q + 1) else remL + (p - cut) / q
  let rNat : ℕ → ℕ := fun p =>
    if p < cut then p % (q + 1) else (p - cut) % q
  have hk_lt : ∀ p < L, kNat p < N := by
    intro p hp
    dsimp only [kNat]
    split_ifs with hpc
    · have : p / (q + 1) < remL := (Nat.div_lt_iff_lt_mul (by omega)).2 (by dsimp only [cut] at hpc; omega)
      omega
    · have : (p - cut) / q < N - remL := (Nat.div_lt_iff_lt_mul hqpos).2 (by omega)
      omega
  let k : ZMod L → Fin N := fun x => ⟨kNat x.val, hk_lt x.val (ZMod.val_lt x)⟩
  let r : ZMod L → ℕ := fun x => rNat x.val
  let prev : Fin N → Fin N := fun i => ⟨if i.val = 0 then N - 1 else i.val - 1, by split_ifs <;> omega⟩
  have hprev_ne : ∀ i : Fin N, prev i ≠ i := by
    intro i h; have := congrArg Fin.val h; dsimp only [prev] at this; split_ifs at this <;> omega
  have hr_spec : ∀ x : ZMod L, r x < b (k x) ∧ x.val = a (k x) + r x := by
    intro x
    have hxl := ZMod.val_lt x
    by_cases hpc : x.val < cut
    · have hkval : (k x).val = x.val / (q + 1) := by simp [k, kNat, hpc]
      have hrval : r x = x.val % (q + 1) := by simp [r, rNat, hpc]
      have hdiv := Nat.div_add_mod x.val (q + 1)
      rw [mul_comm] at hdiv
      have hmod := Nat.mod_lt x.val (by omega : 0 < q + 1)
      have hlt : x.val / (q + 1) < remL := (Nat.div_lt_iff_lt_mul (by omega)).2 (by dsimp only [cut] at hpc; omega)
      dsimp only [a, b]
      rw [hkval, hrval, ite_eq_left hlt, min_eq_left (by omega : x.val / (q + 1) ≤ remL)]
      constructor
      · exact hmod
      · have : x.val / (q + 1) * (q + 1) = x.val / (q + 1) * q + x.val / (q + 1) := by ring
        omega
    · have hkval : (k x).val = remL + (x.val - cut) / q := by simp [k, kNat, hpc]
      have hrval : r x = (x.val - cut) % q := by simp [r, rNat, hpc]
      have hdiv := Nat.div_add_mod (x.val - cut) q
      rw [mul_comm] at hdiv
      have hmod := Nat.mod_lt (x.val - cut) hqpos
      have hge : ¬ (remL + (x.val - cut) / q < remL) := Nat.not_lt.mpr (Nat.le_add_right _ _)
      dsimp only [a, b]
      rw [hkval, hrval, ite_eq_right hge, min_eq_right (Nat.le_add_right _ _)]
      constructor
      · exact hmod
      · have h1 : (remL + (x.val - cut) / q) * q + remL = cut + (x.val - cut) / q * q := by
          dsimp only [cut]; ring
        omega
  have hx_eq_k : ∀ x : ZMod L, x = (a (k x) : ZMod L) + (r x : ZMod L) := by
    intro x
    rw [← Nat.cast_add, ← (hr_spec x).2, ZMod.natCast_zmod_val]
  have hx_eq_prev : ∀ x : ZMod L,
      x = (a (prev (k x)) : ZMod L) + ((b (prev (k x)) + r x : ℕ) : ZMod L) := by
    intro x
    have h1 := (hr_spec x).2
    by_cases hk0 : (k x).val = 0
    · have hprev_val : prev (k x) = ⟨N - 1, by omega⟩ := by ext; simp [prev, hk0]
      have ha0 : a (k x) = 0 := by dsimp only [a]; rw [hk0]; simp
      rw [hprev_val, ← Nat.cast_add, ← Nat.add_assoc, hab_last, Nat.cast_add, ZMod.natCast_self,
        zero_add, show r x = x.val by omega, ZMod.natCast_zmod_val]
    · have hlt : (prev (k x)).val + 1 < N := by dsimp only [prev]; rw [ite_eq_right hk0]; omega
      have heq : (⟨(prev (k x)).val + 1, hlt⟩ : Fin N) = k x := by
        ext; dsimp only [prev]; rw [ite_eq_right hk0]; omega
      have hstep : a (k x) = a (prev (k x)) + b (prev (k x)) := by
        rw [← heq]; exact hab_step (prev (k x)) hlt
      rw [← Nat.cast_add, ← Nat.add_assoc, ← hstep, ← h1, ZMod.natCast_zmod_val]
  have huniq : ∀ (p : ℕ) (i : Fin N) (v : ℕ), v < b i → p = a i + v →
      (kNat p = i.val ∧ rNat p = v) := by
    intro p i v hv hp
    have hiLt := i.isLt
    have hpL : p < L := by have := hab_le_L i; omega
    have hkpLt : kNat p < N := hk_lt p hpL
    have hsp := hr_spec (p : ZMod L)
    have hvalp : ((p : ZMod L).val) = p := ZMod.val_natCast_of_lt hpL
    have hk_eq : kNat p = i.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : a ⟨kNat p, hkpLt⟩ + b ⟨kNat p, hkpLt⟩ ≤ a i := by
          rw [← hab_step ⟨kNat p, hkpLt⟩ (by dsimp; omega)]
          exact ha_mono ⟨kNat p + 1, by omega⟩ i (by dsimp; omega)
        have hsp1 : p < a ⟨kNat p, hkpLt⟩ + b ⟨kNat p, hkpLt⟩ := by
          have h1 := hsp.1; have h2 := hsp.2
          have hk_p : k (p : ZMod L) = ⟨kNat p, hkpLt⟩ := by ext; simp [k, hvalp]
          rw [hk_p] at h1 h2; rw [hvalp] at h2; omega
        omega
      · have hle : a i + b i ≤ a ⟨kNat p, hkpLt⟩ := by
          rw [← hab_step i (by omega)]
          exact ha_mono ⟨i.val + 1, by omega⟩ ⟨kNat p, hkpLt⟩ (by dsimp; omega)
        have hsp2 : a ⟨kNat p, hkpLt⟩ ≤ p := by
          have h2 := hsp.2
          have hk_p : k (p : ZMod L) = ⟨kNat p, hkpLt⟩ := by ext; simp [k, hvalp]
          rw [hk_p, hvalp] at h2; omega
        omega
    refine ⟨hk_eq, ?_⟩
    have hk_p : k (p : ZMod L) = i := by ext; simp [k, hvalp, hk_eq]
    have h2 := hsp.2
    rw [hk_p, hvalp] at h2
    have hr_p : r (p : ZMod L) = rNat p := by simp [r, hvalp]
    rw [hr_p] at h2
    omega
  have hstep_x : ∀ x : ZMod L,
      (k (x + 1) = k x ∧ prev (k (x + 1)) = prev (k x) ∧ r (x + 1) = r x + 1) ∨
      (r (x + 1) = 0 ∧ prev (k (x + 1)) = k x ∧ S ≤ r x + 1) := by
    intro x
    have hkxLt := (k x).isLt
    have hsp := hr_spec x
    have hval1 : (x + 1).val = (x.val + 1) % L := by
      have : x + 1 = ((x.val + 1 : ℕ) : ZMod L) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [this, ZMod.val_natCast]
    by_cases hr1 : r x + 1 < b (k x)
    · left
      have hltL : x.val + 1 < L := by have := hab_le_L (k x); omega
      rw [Nat.mod_eq_of_lt hltL] at hval1
      have hu := huniq (x.val + 1) (k x) (r x + 1) hr1 (by omega)
      have hk1 : k (x + 1) = k x := by ext; dsimp only [k]; rw [hval1]; exact hu.1
      refine ⟨hk1, congrArg prev hk1, ?_⟩
      dsimp only [r]; rw [hval1]; exact hu.2
    · right
      have hrb : r x + 1 = b (k x) := by omega
      have hS_le : S ≤ r x + 1 := by have := (hb_bounds (k x)).1; omega
      by_cases hlast : (k x).val + 1 < N
      · have hltL : x.val + 1 < L := by
          have h1 := hab_step (k x) hlast
          have h2 := hab_le_L ⟨(k x).val + 1, hlast⟩
          have h3 := (hb_bounds ⟨(k x).val + 1, hlast⟩).1
          omega
        rw [Nat.mod_eq_of_lt hltL] at hval1
        have hbpos : 0 < b ⟨(k x).val + 1, hlast⟩ := by
          have := (hb_bounds ⟨(k x).val + 1, hlast⟩).1; omega
        have hu := huniq (x.val + 1) ⟨(k x).val + 1, hlast⟩ 0 hbpos
          (by rw [hab_step (k x) hlast]; omega)
        have hk1 : (k (x + 1)).val = (k x).val + 1 := by dsimp only [k]; rw [hval1]; exact hu.1
        refine ⟨by dsimp only [r]; rw [hval1]; exact hu.2, ?_, hS_le⟩
        ext; dsimp only [prev]; rw [hk1]; simp
      · have hklast : k x = ⟨N - 1, by omega⟩ := by ext; dsimp; omega
        have hxL : x.val + 1 = L := by
          have := hsp.2; rw [hklast] at this hrb; omega
        rw [hxL, Nat.mod_self] at hval1
        have hbpos0 : 0 < b ⟨0, hNpos⟩ := by
          have := (hb_bounds ⟨0, hNpos⟩).1; omega
        have hu := huniq 0 ⟨0, hNpos⟩ 0 hbpos0 (by simp [a])
        have hk1 : (k (x + 1)).val = 0 := by dsimp only [k]; rw [hval1]; exact hu.1
        refine ⟨by dsimp only [r]; rw [hval1]; exact hu.2, ?_, hS_le⟩
        ext; dsimp only [prev]; rw [hk1, ite_eq_left rfl, hklast]
  obtain ⟨P, Q, hPQ, hPQ01, hP0, hQ0, hP1, hQ1, hlip⟩ := circ_nonneg_le_one
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  let u : ZMod L → ℝ := fun x => min ((r x : ℝ) / s) 1
  have hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1 := fun x =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hu1 : ∀ x, s ≤ r x → u x = 1 := fun x hx =>
    min_eq_right ((one_le_div hs0).2 (by exact_mod_cast hx))
  have hu0 : ∀ x, r x = 0 → u x = 0 := fun x hx => by simp [u, hx]
  let ζ : Fin N → ZMod L → ℝ := fun i x =>
    P (u x) * (if i = k x then 1 else 0) + Q (u x) * (if i = prev (k x) then 1 else 0)
  refine ⟨a, b, ζ, hb_bounds, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    have h01 := hPQ01 (u x) (hu01 x).1 (hu01 x).2
    dsimp only [ζ]
    by_cases hi : i = k x
    · have hi' : i ≠ prev (k x) := fun h => hprev_ne (k x) (h.symm.trans hi)
      rw [ite_eq_left hi, ite_eq_right hi']
      simp [h01.1, h01.2.1]
    · by_cases hi' : i = prev (k x)
      · rw [ite_eq_right hi, ite_eq_left hi']
        simp [h01.2.2.1, h01.2.2.2]
      · simp [hi, hi']
  · intro x
    exact (two_sum_fin (k x) (prev (k x)) (hprev_ne (k x)) (P (u x)) (Q (u x))).trans (hPQ (u x))
  · intro x
    dsimp only [ζ]
    rcases hstep_x x with ⟨e1, _, e3⟩ | ⟨e1, e2, e3⟩
    · rw [e1]
      have e4 : ∀ i, (P (u (x + 1)) * (if i = k x then 1 else 0) +
            Q (u (x + 1)) * (if i = prev (k x) then 1 else 0) -
            (P (u x) * (if i = k x then 1 else 0) +
              Q (u x) * (if i = prev (k x) then 1 else 0))) ^ 2 =
          ((P (u (x + 1)) - P (u x)) * (if i = k x then 1 else 0) +
            (Q (u (x + 1)) - Q (u x)) * (if i = prev (k x) then 1 else 0)) ^ 2 := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => e4 i, two_sum_fin (k x) (prev (k x)) (hprev_ne (k x))]
      refine (hlip _ _).trans ?_
      have h3 : |u (x + 1) - u x| ≤ 1 / (s : ℝ) := by
        dsimp only [u]; rw [e3]
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        have h5 : ((r x + 1 : ℕ) : ℝ) / s - (r x : ℝ) / s = 1 / s := by push_cast; ring
        rw [h5, sub_self, abs_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / s)]
        exact max_le le_rfl (by positivity)
      have h4 : (u (x + 1) - u x) ^ 2 ≤ (1 / (s : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      calc 4 * (u (x + 1) - u x) ^ 2 ≤ 4 * (1 / (s : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left h4 (by norm_num)
        _ = 4 / (s : ℝ) ^ 2 := by ring
    · rw [hu0 _ e1, hu1 x (by omega), e2, hP0, hQ0, hP1, hQ1]
      exact le_of_eq_of_le (Finset.sum_eq_zero fun i _ => by ring) (by positivity)
  · intro i x hne
    dsimp only [ζ] at hne
    by_cases hi : i = k x
    · by_cases hr0 : r x = 0
      · exfalso; apply hne
        have h3 : i ≠ prev (k x) := fun h => hprev_ne (k x) (h.symm.trans hi)
        simp [hu0 x hr0, hP0, h3]
      · have h1 := (hr_spec x).1
        have h2 := (hb_bounds i).2
        rw [← hi] at h1
        refine ⟨r x, by omega, by omega, ?_⟩
        rw [hi]; exact hx_eq_k x
    · by_cases hi' : i = prev (k x)
      · by_cases hrs : s ≤ r x
        · exfalso; apply hne; simp [hu1 x hrs, hQ1, hi]
        · have h1 := (hb_bounds i).1
          have h2 := (hb_bounds i).2
          refine ⟨b i + r x, by omega, by omega, ?_⟩
          rw [hi']; exact hx_eq_prev x
      · exact (hne (by simp [hi, hi'])).elim
  · have hsub : (Finset.univ.filter fun x : ZMod L =>
        ¬∃ i : Fin N, ∀ y : ZMod L, |(torusCoord (y - x) : ℝ)| ≤ (K : ℝ) → ζ i y = 1) ⊆
        Finset.univ.filter fun x : ZMod L => r x < s + K ∨ b (k x) ≤ r x + K := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hgood
      push Not at hgood
      apply hx.2
      refine ⟨k x, fun y hy => ?_⟩
      have hK_int : -(K : ℤ) ≤ torusCoord (y - x) ∧ torusCoord (y - x) ≤ (K : ℤ) := by
        have habs := abs_le.mp hy
        exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
      set Δ : ℤ := torusCoord (y - x)
      have hy_eq : y = x + (Δ : ZMod L) := by
        rw [torusCoord_eq_cast, add_sub_cancel]
      have hnew_r : 0 ≤ (r x : ℤ) + Δ ∧ (r x : ℤ) + Δ < (b (k x) : ℤ) := by omega
      have hy_val : y.val = a (k x) + ((r x : ℤ) + Δ).toNat := by
        have hsum_lt : a (k x) + ((r x : ℤ) + Δ).toNat < L := by
          have := hab_le_L (k x); omega
        have hcast : y = ((a (k x) + ((r x : ℤ) + Δ).toNat : ℕ) : ZMod L) := by
          have h1 : (((r x : ℤ) + Δ).toNat : ZMod L) = (r x : ZMod L) + (Δ : ZMod L) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hnew_r.1, Int.cast_add, Int.cast_natCast]
          calc y = x + (Δ : ZMod L) := hy_eq
            _ = (a (k x) : ZMod L) + (r x : ZMod L) + (Δ : ZMod L) := congrArg (· + (Δ : ZMod L)) (hx_eq_k x)
            _ = (a (k x) : ZMod L) + ((r x : ZMod L) + (Δ : ZMod L)) := add_assoc _ _ _
            _ = (a (k x) : ZMod L) + (((r x : ℤ) + Δ).toNat : ZMod L) := by rw [← h1]
            _ = ((a (k x) + ((r x : ℤ) + Δ).toNat : ℕ) : ZMod L) := (Nat.cast_add _ _).symm
        rw [hcast, ZMod.val_natCast_of_lt hsum_lt]
      have hu := huniq y.val (k x) ((r x : ℤ) + Δ).toNat (by omega) hy_val
      have hky : k y = k x := by ext; exact hu.1
      have hry : s ≤ r y := by
        change s ≤ rNat y.val; rw [hu.2]; omega
      dsimp only [ζ]
      rw [hky, ite_eq_left rfl, ite_eq_right (hprev_ne (k x)).symm, hu1 y hry, hP1]
      ring
    have hcard_bad : (Finset.univ.filter fun x : ZMod L =>
        r x < s + K ∨ b (k x) ≤ r x + K).card ≤ N * (s + 2 * K) := by
      have hpart : (Finset.univ.filter fun x : ZMod L => r x < s + K ∨ b (k x) ≤ r x + K) ⊆
          (Finset.univ : Finset (Fin N)).biUnion fun i =>
            ((Finset.range (s + K)) ∪ Finset.Ico (b i - K) (b i)).image fun v : ℕ =>
              (a i : ZMod L) + (v : ZMod L) := by
        intro x hx
        have hcond := (Finset.mem_filter.mp hx).2
        have hrlt := (hr_spec x).1
        refine Finset.mem_biUnion.mpr ⟨k x, Finset.mem_univ _, Finset.mem_image.mpr ⟨r x, ?_, (hx_eq_k x).symm⟩⟩
        rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        rcases hcond with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨by omega, hrlt⟩
      refine (Finset.card_le_card hpart).trans (Finset.card_biUnion_le.trans ?_)
      calc ∑ i : Fin N, (((Finset.range (s + K)) ∪ Finset.Ico (b i - K) (b i)).image
              fun v : ℕ => (a i : ZMod L) + (v : ZMod L)).card
          ≤ ∑ i : Fin N, (s + 2 * K) := by
            refine Finset.sum_le_sum fun i _ => Finset.card_image_le.trans ?_
            refine (Finset.card_union_le _ _).trans ?_
            rw [Finset.card_range, Nat.card_Ico]; omega
        _ = N * (s + 2 * K) := by simp
    exact_mod_cast (Finset.card_le_card hsub).trans hcard_bad

/-- Equalized 1D partition of `ZMod L` into `N` intervals of lengths `q` or `q + 1` (with `S ≤ q ≤ 2 S`),
supporting ramp cutoffs of width `s` and `K`-thick plateaus. -/
private lemma one_dim_eq (s K S L : ℕ) [NeZero L]
    (hs : 1 ≤ s) (hS : 4 * s ≤ S) (hL : 2 * S ≤ L) :
    ∃ (N q : ℕ) (a b : Fin N → ℕ) (ζ : Fin N → ZMod L → ℝ),
      2 ≤ N ∧ N * S ≤ L ∧ S ≤ q ∧ q ≤ 2 * S ∧
      N * q ≤ L ∧ (∀ i, q ≤ b i ∧ b i ≤ q + 1) ∧
      (∀ i x, 0 ≤ ζ i x ∧ ζ i x ≤ 1) ∧
      (∀ x, ∑ i, ζ i x ^ 2 = 1) ∧
      (∀ x, ∑ i, (ζ i (x + 1) - ζ i x) ^ 2 ≤ 4 / (s : ℝ) ^ 2) ∧
      (∀ i x, ζ i x ≠ 0 → ∃ v : ℕ, 1 ≤ v ∧ v ≤ q + s ∧ x = (a i : ZMod L) + (v : ZMod L)) ∧
      ((Finset.univ.filter fun x : ZMod L =>
          ¬∃ i : Fin N, ∀ y : ZMod L, |(torusCoord (y - x) : ℝ)| ≤ (K : ℝ) → ζ i y = 1).card : ℝ) ≤
        (N : ℝ) * (s + 2 * K) := by
  have hS0 : 0 < S := by omega
  let N : ℕ := L / S
  have hN2 : 2 ≤ N := (Nat.le_div_iff_mul_le hS0).2 hL
  have hNpos : 0 < N := by omega
  have hNS : N * S ≤ L := Nat.div_mul_le_self L S
  have hNS_lt : L < (N + 1) * S := (Nat.div_lt_iff_lt_mul hS0).1 (Nat.lt_succ_self _)
  let q : ℕ := L / N
  let remL : ℕ := L % N
  have hLdiv : N * q + remL = L := Nat.div_add_mod L N
  have hrem_lt : remL < N := Nat.mod_lt L hNpos
  have hSq : S ≤ q := (Nat.le_div_iff_mul_le hNpos).2 (by linarith)
  have hq2S : q ≤ 2 * S := by
    have hlt : L < (2 * S) * N := by nlinarith
    have hlt2 : L / N < 2 * S := (Nat.div_lt_iff_lt_mul hNpos).2 hlt
    exact hlt2.le
  have hNq : N * q ≤ L := by omega
  obtain ⟨a, b, ζ, hb, h01, hsq, hst, hsup, hcol⟩ :=
    one_dim_eq_aux s K S L N q remL hs hS hN2 hSq hLdiv hrem_lt
  exact ⟨N, q, a, b, ζ, hN2, hNS, hSq, hq2S, hNq, hb, h01, hsq, hst, hsup, hcol⟩

private lemma pow_bound_win (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) (d : ℕ) :
    (1 + y) ^ d ≤ 1 + 3 ^ d * y := by
  induction d with
  | zero => simp [h0]
  | succ d ih =>
    have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    have h4 : (3 : ℝ) ^ d * (y * y) ≤ 3 ^ d * y :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h5 : y ≤ 3 ^ d * y := le_mul_of_one_le_left h0 h3
    have h6 : (3 : ℝ) ^ (d + 1) * y = 3 * (3 ^ d * y) := by ring
    calc (1 + y) ^ (d + 1) = (1 + y) ^ d * (1 + y) := pow_succ _ _
      _ ≤ (1 + 3 ^ d * y) * (1 + y) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + y + 3 ^ d * y + 3 ^ d * (y * y) := by ring
      _ ≤ 1 + 3 ^ (d + 1) * y := by rw [h6]; linarith

private lemma sum_prod_pi_win {d n : ℕ} (f : Fin d → Fin n → ℝ) :
    ∑ α : Fin d → Fin n, ∏ j, f j (α j) = ∏ j, ∑ i, f j i := by
  have h := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (Fin n))) f
  rw [Fintype.piFinset_univ] at h
  exact h.symm

private lemma prod_diff_win {d n : ℕ} (a : Fin d) (f g : Fin d → Fin n → ℝ)
    (hfg : ∀ j, j ≠ a → f j = g j) (hg : ∀ j, ∑ i, g j i ^ 2 = 1) :
    ∑ α : Fin d → Fin n, (∏ j, f j (α j) - ∏ j, g j (α j)) ^ 2 = ∑ i, (f a i - g a i) ^ 2 := by
  have e : ∀ α : Fin d → Fin n, (∏ j, f j (α j) - ∏ j, g j (α j)) ^ 2 =
      ∏ j, (if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2) := by
    intro α
    have p1 := (Finset.mul_prod_erase Finset.univ (fun j => f j (α j)) (Finset.mem_univ a)).symm
    have p2 := (Finset.mul_prod_erase Finset.univ (fun j => g j (α j)) (Finset.mem_univ a)).symm
    have p3 := (Finset.mul_prod_erase Finset.univ
      (fun j => if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2) (Finset.mem_univ a)).symm
    have e1 : ∏ j ∈ Finset.univ.erase a, f j (α j) = ∏ j ∈ Finset.univ.erase a, g j (α j) :=
      Finset.prod_congr rfl fun j hj => by rw [hfg j (Finset.ne_of_mem_erase hj)]
    have e2 : ∏ j ∈ Finset.univ.erase a, (if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2) =
        (∏ j ∈ Finset.univ.erase a, g j (α j)) ^ 2 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [p3, e2, p1, p2, e1, ite_eq_left rfl]; ring
  have e' := sum_prod_pi_win fun j i => if j = a then (f j i - g j i) ^ 2 else g j i ^ 2
  rw [Finset.sum_congr rfl fun α _ => e α, e', Finset.prod_eq_single a]
  · exact Finset.sum_congr rfl fun i _ => ite_eq_left rfl
  · intro j _ hj; simp only [ite_eq_right hj]; exact hg j
  · intro h; exact absurd (Finset.mem_univ a) h

/-- **Cube-window cover on `(ℤ / Lℤ)^d`** with simultaneous IMS gradient, volume, `Ω`-overlap,
and `ℓ'`-plateau bounds. -/
lemma windowBox_cover (d : Dim) (δ ℓ' : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hℓ' : 0 < ℓ') :
    ∃ C_win C_box : ℝ, 0 < C_win ∧ 0 < C_box ∧
      ∀ (ε : ℝ) (L : ℕ) [NeZero L] (Ω : Finset (Site d.toNat L)),
        0 < ε → ε ≤ 1 → C_win / ε ≤ (L : ℝ) →
        ∃ (nW : ℕ) (center : Fin nW → Site d.toNat L) (side : Fin nW → ℝ)
          (η : Fin nW → Site d.toNat L → ℝ),
          (∀ i, 0 < side i ∧ side i ≤ C_box / ε ∧ side i < (L : ℝ) / 2) ∧
          (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) ∧
          (∀ x, ∑ i, (η i x) ^ 2 = 1) ∧
          (∀ i x, η i x ≠ 0 → x ∈ windowBox d L (1 / ε) (side i * ε) (center i)) ∧
          (∀ x y, (torusGraph d.toNat L).Adj x y → ∑ i, (η i x - η i y) ^ 2 ≤ δ * ε ^ 2) ∧
          (∑ i, ((windowBox d L (1 / ε) (side i * ε) (center i)).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + δ ∧
          (∑ i, ((Ω ∩ windowBox d L (1 / ε) (side i * ε) (center i)).card : ℝ)) ≤ (1 + δ) * (Ω.card : ℝ) ∧
          ((Finset.univ.filter fun x : Site d.toNat L =>
              ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1).card : ℝ) /
            (torusSites d L : ℝ) ≤ δ := by
  have hd_pos : 0 < d.toNat := by cases d <;> decide
  have hd_le3 : d.toNat ≤ 3 := by cases d <;> decide
  let Cs : ℝ := 3 / δ
  let CK : ℝ := ℓ' / 2 + 2
  let CS : ℝ := max (4 * Cs) (max (3 ^ d.toNat * (Cs + 4) / δ) (d.toNat * (Cs + 2 * CK) / δ)) + 2
  have hCs : 0 < Cs := by dsimp only [Cs]; positivity
  have hCK : 0 < CK := by dsimp only [CK]; positivity
  have hCS : 0 < CS := by
    dsimp only [CS]
    have : (0 : ℝ) ≤ max (4 * Cs) (max (3 ^ d.toNat * (Cs + 4) / δ) (d.toNat * (Cs + 2 * CK) / δ)) :=
      le_max_of_le_left (by positivity)
    linarith
  let C_box : ℝ := 2 * (CS + 1) + Cs + 4
  let C_win : ℝ := 4 * C_box + 4 * (CS + 1)
  have hC_box : 0 < C_box := by dsimp only [C_box]; positivity
  have hC_win : 0 < C_win := by dsimp only [C_win]; positivity
  refine ⟨C_win, C_box, hC_win, hC_box, ?_⟩
  intro ε L _ Ω hε hε1 hL
  have hδε : 0 < δ * ε := mul_pos hδ hε
  let s : ℕ := ⌈2 / (δ * ε)⌉₊
  have hs1 : 2 / (δ * ε) ≤ (s : ℝ) := Nat.le_ceil _
  have hs2 : (s : ℝ) ≤ Cs / ε := by
    have h1 : (s : ℝ) < 2 / (δ * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ 1 / (δ * ε) := (one_le_div hδε).2 (by nlinarith)
    have h3 : 2 / (δ * ε) + 1 / (δ * ε) = Cs / ε := by dsimp only [Cs]; field_simp; ring
    linarith
  have hs_pos : 1 ≤ s := by
    have : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs1
    exact_mod_cast this
  let K : ℕ := ⌈ℓ' / (2 * ε)⌉₊ + 1
  have hK1 : ℓ' / (2 * ε) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hK2 : (K : ℝ) ≤ CK / ε := by
    have h1 : (⌈ℓ' / (2 * ε)⌉₊ : ℝ) < ℓ' / (2 * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (K : ℝ) < ℓ' / (2 * ε) + 2 := by dsimp only [K]; push_cast; linarith
    have h3 : 2 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
    have h4 : ℓ' / (2 * ε) + 2 / ε = CK / ε := by dsimp only [CK]; field_simp
    linarith
  let S : ℕ := ⌈CS / ε⌉₊
  have hS1 : CS / ε ≤ (S : ℝ) := Nat.le_ceil _
  have hS2 : (S : ℝ) ≤ (CS + 1) / ε := by
    have h1 : (S : ℝ) < CS / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ 1 / ε := (one_le_div hε).2 hε1
    have h3 : CS / ε + 1 / ε = (CS + 1) / ε := by ring
    linarith
  have h4sS : 4 * s ≤ S := by
    have h4 : (4 : ℝ) * (s : ℝ) ≤ (S : ℝ) := by
      have hc : 4 * Cs ≤ CS := le_trans (le_max_left _ _) (by dsimp only [CS]; linarith)
      calc (4 : ℝ) * (s : ℝ) ≤ 4 * (Cs / ε) := by gcongr
        _ = (4 * Cs) / ε := by ring
        _ ≤ CS / ε := div_le_div_of_nonneg_right hc hε.le
        _ ≤ (S : ℝ) := hS1
    exact_mod_cast h4
  have h2SL : 2 * S ≤ L := by
    have h2 : (2 : ℝ) * (S : ℝ) ≤ (L : ℝ) := by
      calc (2 : ℝ) * (S : ℝ) ≤ 2 * ((CS + 1) / ε) := by gcongr
        _ = (2 * (CS + 1)) / ε := by ring
        _ ≤ C_win / ε := div_le_div_of_nonneg_right (by dsimp only [C_win]; linarith) hε.le
        _ ≤ (L : ℝ) := hL
    exact_mod_cast h2
  obtain ⟨N, q, a, b, ζ1, hN2, hNS, hSq, hq2S, hNq, hb_bds, hζ01, hζsq, hζstep, hζsupp, hζcol⟩ :=
    one_dim_eq s K S L hs_pos h4sS h2SL
  let mid : ℕ := (q + s + 1) / 2
  let half : ℕ := (q + s + 2) / 2
  let sideVal : ℝ := (2 * half : ℕ)
  have hside_pos : 0 < sideVal := by
    dsimp only [sideVal, half]; have : 1 ≤ half := by omega
    exact_mod_cast (by omega : 0 < 2 * half)
  have hside_le_box : sideVal ≤ C_box / ε := by
    have h1 : sideVal ≤ (q : ℝ) + (s : ℝ) + 2 := by
      dsimp only [sideVal, half]; exact_mod_cast (by omega : 2 * ((q + s + 2) / 2) ≤ q + s + 2)
    have hq_le : (q : ℝ) ≤ 2 * ((CS + 1) / ε) :=
      le_trans (by exact_mod_cast hq2S) (mul_le_mul_of_nonneg_left hS2 (by norm_num))
    have h2 : 2 ≤ 4 / ε := by rw [le_div_iff₀ hε]; linarith
    calc sideVal ≤ (q : ℝ) + (s : ℝ) + 2 := h1
      _ ≤ 2 * ((CS + 1) / ε) + Cs / ε + 4 / ε := by linarith
      _ = C_box / ε := by dsimp only [C_box]; ring
  have hside_halfL : sideVal < (L : ℝ) / 2 := by
    have h1 : C_box / ε ≤ (L : ℝ) / 4 := by
      have hle : 4 * C_box ≤ C_win := by dsimp only [C_win]; linarith
      have h2 : 4 * (C_box / ε) ≤ C_win / ε := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hle hε.le
      linarith
    linarith
  have h2half_ltL : 2 * half < L := by
    have : (2 * half : ℝ) < (L : ℝ) / 2 := by simpa [sideVal] using hside_halfL
    have : ((2 * half : ℕ) : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this
  have h4half_ltL : 4 * half < L := by
    have : ((2 * half : ℕ) : ℝ) < (L : ℝ) / 2 := by simpa [sideVal] using hside_halfL
    have : ((4 * half : ℕ) : ℝ) < (L : ℝ) := by push_cast at this ⊢; linarith
    exact_mod_cast this
  -- Volume ratio bound in d dimensions
  have hvol_ratio : ((N : ℝ) * (2 * half + 1)) ^ d.toNat ≤ (1 + δ) * (L : ℝ) ^ d.toNat := by
    have h2h : (2 * half + 1 : ℝ) ≤ (q : ℝ) + (s : ℝ) + 3 := by
      dsimp only [half]; exact_mod_cast (by omega : 2 * ((q + s + 2) / 2) + 1 ≤ q + s + 3)
    have hN_le : (N : ℝ) ≤ (L : ℝ) / (S : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < S))]
      exact_mod_cast hNS
    have hNq_le : (N : ℝ) * (q : ℝ) ≤ (L : ℝ) := by exact_mod_cast hNq
    have hy_le : ((s : ℝ) + 3) / (S : ℝ) ≤ δ / 3 ^ d.toNat := by
      have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
      rw [div_le_div_iff₀ hSpos (by positivity)]
      have hc : 3 ^ d.toNat * (Cs + 4) / δ ≤ CS :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (by dsimp only [CS]; linarith))
      have hc' : 3 ^ d.toNat * (Cs + 4) ≤ CS * δ := (div_le_iff₀ hδ).mp hc
      have h3 : (3 : ℝ) ≤ 4 / ε := by rw [le_div_iff₀ hε]; linarith
      calc ((s : ℝ) + 3) * 3 ^ d.toNat ≤ (Cs / ε + 4 / ε) * 3 ^ d.toNat := by gcongr
        _ = (3 ^ d.toNat * (Cs + 4)) / ε := by ring
        _ ≤ (CS * δ) / ε := div_le_div_of_nonneg_right hc' hε.le
        _ = δ * (CS / ε) := by ring
        _ ≤ δ * (S : ℝ) := mul_le_mul_of_nonneg_left hS1 hδ.le
    have hy1 : ((s : ℝ) + 3) / (S : ℝ) ≤ 1 := by
      have : δ / 3 ^ d.toNat ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hδ1.trans (one_le_pow₀ (by norm_num))
      exact hy_le.trans this
    have hbase : (N : ℝ) * (2 * half + 1) ≤ (L : ℝ) * (1 + ((s : ℝ) + 3) / (S : ℝ)) := by
      have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
      calc (N : ℝ) * (2 * half + 1) ≤ (N : ℝ) * ((q : ℝ) + (s : ℝ) + 3) := by gcongr
        _ = (N : ℝ) * (q : ℝ) + (N : ℝ) * ((s : ℝ) + 3) := by ring
        _ ≤ (L : ℝ) + ((L : ℝ) / (S : ℝ)) * ((s : ℝ) + 3) := by gcongr
        _ = (L : ℝ) * (1 + ((s : ℝ) + 3) / (S : ℝ)) := by ring
    calc ((N : ℝ) * (2 * half + 1)) ^ d.toNat
        ≤ ((L : ℝ) * (1 + ((s : ℝ) + 3) / (S : ℝ))) ^ d.toNat :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = (L : ℝ) ^ d.toNat * (1 + ((s : ℝ) + 3) / (S : ℝ)) ^ d.toNat := mul_pow _ _ _
      _ ≤ (L : ℝ) ^ d.toNat * (1 + 3 ^ d.toNat * (((s : ℝ) + 3) / (S : ℝ))) :=
          mul_le_mul_of_nonneg_left (pow_bound_win _ (by positivity) hy1 d.toNat) (by positivity)
      _ ≤ (L : ℝ) ^ d.toNat * (1 + δ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := mul_le_mul_of_nonneg_left hy_le (by positivity : (0 : ℝ) ≤ 3 ^ d.toNat)
          rw [mul_div_cancel₀ _ (by positivity : (3 : ℝ) ^ d.toNat ≠ 0)] at this
          linarith
      _ = (1 + δ) * (L : ℝ) ^ d.toNat := mul_comm _ _
  -- Product boxes before translation: center_0 α j = a (α j) + mid
  let center0 : (Fin d.toNat → Fin N) → Site d.toNat L :=
    fun α j => (a (α j) : ZMod L) + (mid : ZMod L)
  let Q0 : (Fin d.toNat → Fin N) → Finset (Site d.toNat L) :=
    fun α => windowBox d L (1 / ε) (sideVal * ε) (center0 α)
  have hside_simp : sideVal * ε * (1 / ε) / 2 = (half : ℝ) := by
    dsimp only [sideVal]; push_cast; field_simp
  have hQ0_card : ∀ α, ((Q0 α).card : ℝ) ≤ ((2 * half + 1 : ℕ) : ℝ) ^ d.toNat := by
    intro α
    have hprod : Q0 α = Fintype.piFinset fun j : Fin d.toNat =>
        Finset.univ.filter fun y : ZMod L => |(torusCoord (y - center0 α j) : ℝ)| ≤ (half : ℝ) := by
      ext y
      simp only [Q0, windowBox, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        hside_simp]
    rw [hprod, Fintype.card_piFinset]
    push_cast
    calc (∏ j : Fin d.toNat, ((Finset.univ.filter fun y : ZMod L =>
              |(torusCoord (y - center0 α j) : ℝ)| ≤ (half : ℝ)).card : ℝ))
        ≤ ∏ _j : Fin d.toNat, ((2 * half + 1 : ℕ) : ℝ) :=
          real_prod_le_prod' Finset.univ _ _ (fun _ _ => Nat.cast_nonneg _)
            (fun j _ => by exact_mod_cast card_torusCoord_ball_1d h2half_ltL (center0 α j))
      _ = ((2 * half + 1 : ℕ) : ℝ) ^ d.toNat := by simp
      _ = (2 * (half : ℝ) + 1) ^ d.toNat := by push_cast; rfl
  have hQ0_sum : ∑ α : Fin d.toNat → Fin N, ((Q0 α).card : ℝ) ≤ (1 + δ) * (torusSites d L : ℝ) := by
    calc ∑ α : Fin d.toNat → Fin N, ((Q0 α).card : ℝ)
        ≤ ∑ _α : Fin d.toNat → Fin N, ((2 * half + 1 : ℕ) : ℝ) ^ d.toNat :=
          Finset.sum_le_sum fun α _ => hQ0_card α
      _ = ((N : ℝ) * (2 * half + 1)) ^ d.toNat := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; rw [mul_pow]
      _ ≤ (1 + δ) * (torusSites d L : ℝ) := by
          simpa only [torusSites, Nat.cast_pow] using hvol_ratio
  -- Choose a translation t ∈ Site d L so that ∑_α |Ω ∩ (Q0 α + t)| ≤ (1 + δ) |Ω|
  have havg_t : ∃ t : Site d.toNat L,
      ∑ α : Fin d.toNat → Fin N,
        ((Ω ∩ windowBox d L (1 / ε) (sideVal * ε) (fun j => center0 α j + t j)).card : ℝ) ≤
        (1 + δ) * (Ω.card : ℝ) := by
    have hne : (Finset.univ : Finset (Site d.toNat L)).Nonempty := ⟨0, Finset.mem_univ _⟩
    have hsum_t : ∑ t : Site d.toNat L, ∑ α : Fin d.toNat → Fin N,
        ((Ω ∩ windowBox d L (1 / ε) (sideVal * ε) (fun j => center0 α j + t j)).card : ℝ) =
        (∑ α : Fin d.toNat → Fin N, ((Q0 α).card : ℝ)) * (Ω.card : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hcard_eq : ∀ t : Site d.toNat L,
          ((Ω ∩ windowBox d L (1 / ε) (sideVal * ε) (fun j => center0 α j + t j)).card : ℝ) =
          ∑ x ∈ Ω, if x - t ∈ Q0 α then (1 : ℝ) else 0 := by
        intro t
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1; congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_inter, Q0, windowBox, Finset.mem_univ, true_and,
          Pi.sub_apply]
        refine and_congr_right fun _ => forall_congr' fun j => ?_
        rw [show x j - t j - center0 α j = x j - (center0 α j + t j) by ring]
      simp_rw [hcard_eq]
      rw [Finset.sum_comm]
      calc ∑ x ∈ Ω, ∑ t : Site d.toNat L, (if x - t ∈ Q0 α then (1 : ℝ) else 0)
          = ∑ _x ∈ Ω, ((Q0 α).card : ℝ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            let e : Site d.toNat L ≃ Site d.toNat L :=
              { toFun := fun t => x - t
                invFun := fun y => x - y
                left_inv := fun t => by simp
                right_inv := fun y => by simp }
            exact (Equiv.sum_comp e (fun y => if y ∈ Q0 α then (1 : ℝ) else 0)).trans (by simp)
        _ = ((Q0 α).card : ℝ) * (Ω.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard_univ : ((Finset.univ : Finset (Site d.toNat L)).card : ℝ) = (torusSites d L : ℝ) := by
      simp [torusSites, ZMod.card]
    have hkey : ∑ t : Site d.toNat L, ∑ α : Fin d.toNat → Fin N,
        ((Ω ∩ windowBox d L (1 / ε) (sideVal * ε) (fun j => center0 α j + t j)).card : ℝ) ≤
        ∑ _t : Site d.toNat L, (1 + δ) * (Ω.card : ℝ) := by
      rw [hsum_t, Finset.sum_const, nsmul_eq_mul, hcard_univ]
      have h1 := mul_le_mul_of_nonneg_right hQ0_sum (Nat.cast_nonneg Ω.card)
      linarith
    obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le hne hkey
    exact ⟨t, ht⟩
  obtain ⟨t, ht_Ω⟩ := havg_t
  -- Reindex Fin d.toNat → Fin N into Fin (N ^ d.toNat)
  let eqv : Fin (Fintype.card (Fin d.toNat → Fin N)) ≃ (Fin d.toNat → Fin N) :=
    (Fintype.equivFin _).symm
  let center : Fin (Fintype.card (Fin d.toNat → Fin N)) → Site d.toNat L :=
    fun i j => center0 (eqv i) j + t j
  let η : Fin (Fintype.card (Fin d.toNat → Fin N)) → Site d.toNat L → ℝ :=
    fun i x => ∏ j : Fin d.toNat, ζ1 (eqv i j) (x j - t j)
  refine ⟨Fintype.card (Fin d.toNat → Fin N), center, fun _ => sideVal, η,
    fun _ => ⟨hside_pos, hside_le_box, hside_halfL⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    exact ⟨Finset.prod_nonneg fun j _ => (hζ01 _ _).1,
      (real_prod_le_prod' Finset.univ _ (fun _ => (1 : ℝ)) (fun j _ => (hζ01 _ _).1)
        (fun j _ => (hζ01 _ _).2)).trans (by simp)⟩
  · intro x
    rw [Equiv.sum_comp eqv (fun α => (∏ j : Fin d.toNat, ζ1 (α j) (x j - t j)) ^ 2)]
    simp_rw [← Finset.prod_pow]
    rw [sum_prod_pi_win fun j k => ζ1 k (x j - t j) ^ 2]
    exact Finset.prod_eq_one fun j _ => hζsq _
  · intro i x hne
    have hprod_ne : ∀ j : Fin d.toNat, ζ1 (eqv i j) (x j - t j) ≠ 0 :=
      fun j => Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ j)
    simp only [windowBox, Finset.mem_filter, Finset.mem_univ, true_and, hside_simp]
    intro j
    obtain ⟨v, hv1, hv2, hxv⟩ := hζsupp (eqv i j) (x j - t j) (hprod_ne j)
    let dZ : ℤ := (v : ℤ) - (mid : ℤ)
    have hdiff : x j - center i j = (dZ : ZMod L) := by
      have hx' : x j = (a (eqv i j) : ZMod L) + (v : ZMod L) + t j := by
        have := eq_add_of_sub_eq hxv; rw [this]
      dsimp only [center, center0, dZ]
      rw [hx', Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; ring
    have hlo : -(L : ℤ) < 2 * dZ := by
      dsimp only [dZ, mid, half] at h4half_ltL ⊢; omega
    have hhi : 2 * dZ ≤ (L : ℤ) := by
      dsimp only [dZ, mid, half] at h4half_ltL ⊢; omega
    have htc := torusCoord_val_int dZ hlo hhi
    rw [hdiff, htc, abs_le]
    have hZ1 : -((half : ℕ) : ℤ) ≤ dZ := by dsimp only [dZ, mid, half]; omega
    have hZ2 : dZ ≤ ((half : ℕ) : ℤ) := by dsimp only [dZ, mid, half]; omega
    exact ⟨by exact_mod_cast hZ1, by exact_mod_cast hZ2⟩
  · intro x y hadj
    have hstep_le : ∀ (z : Site d.toNat L) (c : Fin d.toNat),
        ∑ i, (η i (z + Pi.single c (1 : ZMod L)) - η i z) ^ 2 ≤ δ * ε ^ 2 := by
      intro z c
      let z' : Site d.toNat L := z + Pi.single c (1 : ZMod L)
      change ∑ i, (η i z' - η i z) ^ 2 ≤ δ * ε ^ 2
      rw [Equiv.sum_comp eqv (fun α =>
        (∏ j : Fin d.toNat, ζ1 (α j) (z' j - t j) -
          ∏ j : Fin d.toNat, ζ1 (α j) (z j - t j)) ^ 2)]
      have h1 : ∀ j, j ≠ c → (fun k => ζ1 k (z' j - t j)) = fun k => ζ1 k (z j - t j) := by
        intro j hj; funext k
        have : z' j = z j := by dsimp only [z']; simp [Pi.add_apply, Pi.single_eq_of_ne hj]
        rw [this]
      rw [prod_diff_win c _ _ h1 (fun j => hζsq (z j - t j))]
      have h2 : z' c - t c = (z c - t c) + 1 := by
        have : z' c = z c + 1 := by dsimp only [z']; simp [Pi.add_apply, Pi.single_eq_same]
        rw [this]; ring
      rw [h2]
      refine (hζstep (z c - t c)).trans ?_
      have hspos : (0 : ℝ) < s := by exact_mod_cast hs_pos
      rw [div_le_iff₀ (pow_pos hspos 2)]
      rw [div_le_iff₀ hδε] at hs1
      have hsq : (2 : ℝ) ^ 2 ≤ ((s : ℝ) * (δ * ε)) ^ 2 := pow_le_pow_left₀ (by norm_num) hs1 2
      have hle1 : δ * (δ * ε ^ 2 * (s : ℝ) ^ 2) ≤ 1 * (δ * ε ^ 2 * (s : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hδ1 (by positivity)
      linarith [show ((s : ℝ) * (δ * ε)) ^ 2 = δ * (δ * ε ^ 2 * (s : ℝ) ^ 2) by ring]
    obtain ⟨_, c, rfl | rfl⟩ := hadj
    · simpa only [sub_sq_comm] using hstep_le x c
    · exact hstep_le y c
  · have hQ_shift : ∀ α, (windowBox d L (1 / ε) (sideVal * ε) (fun j => center0 α j + t j)).card =
        (Q0 α).card := by
      intro α
      refine Finset.card_bij (fun y _ => y - t) ?_ (fun y₁ _ y₂ _ h => by
        simpa using congrArg (· + t) h) ?_
      · intro y hy
        simp only [Q0, windowBox, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply] at hy ⊢
        intro j
        simpa only [show y j - t j - center0 α j = y j - (center0 α j + t j) by ring] using hy j
      · intro y hy
        refine ⟨y + t, ?_, by simp⟩
        simp only [Q0, windowBox, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        intro j
        simpa only [Pi.add_apply, show y j + t j - (center0 α j + t j) = y j - center0 α j by ring] using hy j
    have hsum : ∑ i, ((windowBox d L (1 / ε) (sideVal * ε) (center i)).card : ℝ) =
        ∑ α, ((Q0 α).card : ℝ) := by
      rw [Equiv.sum_comp eqv (fun α =>
        ((windowBox d L (1 / ε) (sideVal * ε) (fun j => center0 α j + t j)).card : ℝ))]
      exact Finset.sum_congr rfl fun α _ => by exact_mod_cast hQ_shift α
    rw [hsum, div_le_iff₀ (InfiniteVolume.sites_pos d L)]
    exact hQ0_sum
  · rw [Equiv.sum_comp eqv (fun α =>
      ((Ω ∩ windowBox d L (1 / ε) (sideVal * ε) (fun j => center0 α j + t j)).card : ℝ))]
    exact ht_Ω
  · -- Collar fraction in d dimensions
    let bad1 : Finset (ZMod L) := Finset.univ.filter fun u : ZMod L =>
      ¬∃ k : Fin N, ∀ v : ZMod L, |(torusCoord (v - u) : ℝ)| ≤ (K : ℝ) → ζ1 k v = 1
    have hsub : (Finset.univ.filter fun x : Site d.toNat L =>
        ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1) ⊆
        (Finset.univ : Finset (Fin d.toNat)).biUnion fun j =>
          Finset.univ.filter fun x : Site d.toNat L => x j - t j ∈ bad1 := by
      intro x hx
      rw [Finset.mem_filter] at hx
      by_contra hnb
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, not_exists] at hnb
      apply hx.2
      have hgood : ∀ j : Fin d.toNat, ∃ k : Fin N,
          ∀ v : ZMod L, |(torusCoord (v - (x j - t j)) : ℝ)| ≤ (K : ℝ) → ζ1 k v = 1 := by
        intro j
        have hnj := hnb j
        simp only [bad1, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnj
        exact hnj
      choose α hα using hgood
      refine ⟨eqv.symm α, fun y hy => ?_⟩
      dsimp only [η]
      rw [Equiv.apply_symm_apply]
      refine Finset.prod_eq_one fun j _ => hα j (y j - t j) ?_
      have hyj := (Finset.mem_filter.mp hy).2 j
      have heq : y j - t j - (x j - t j) = y j - x j := by ring
      rw [heq]
      have hbd : ℓ' * (1 / ε) / 2 = ℓ' / (2 * ε) := by ring
      rw [hbd] at hyj
      exact hyj.trans hK1
    have hcard_j : ∀ j : Fin d.toNat,
        ((Finset.univ.filter fun x : Site d.toNat L => x j - t j ∈ bad1).card : ℝ) =
        (bad1.card : ℝ) * (L : ℝ) ^ (d.toNat - 1) := by
      intro j
      let e : Site d.toNat L ≃ ZMod L × ({i : Fin d.toNat // i ≠ j} → ZMod L) :=
        { toFun := fun x => (x j - t j, fun i => x i.1)
          invFun := fun p i => if h : i = j then p.1 + t j else p.2 ⟨i, h⟩
          left_inv := fun x => by funext i; by_cases h : i = j <;> simp [h]
          right_inv := fun p => by
            ext
            · simp
            · rename_i i; simp [i.2] }
      have hbij : (Finset.univ.filter fun x : Site d.toNat L => x j - t j ∈ bad1).card =
          (bad1 ×ˢ (Finset.univ : Finset ({i : Fin d.toNat // i ≠ j} → ZMod L))).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
        · intro x hx
          simp only [Finset.mem_product, Finset.mem_univ, and_true]
          exact (Finset.mem_filter.mp hx).2
        · intro p hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [e] using (Finset.mem_product.mp hp).1
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
      push_cast; rfl
    have hcard_tot : ((Finset.univ.filter fun x : Site d.toNat L =>
        ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1).card : ℝ) ≤
        (d.toNat : ℝ) * (bad1.card : ℝ) * (L : ℝ) ^ (d.toNat - 1) := by
      have h1 : (Finset.univ.filter fun x : Site d.toNat L =>
          ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1).card ≤
          ∑ j : Fin d.toNat, (Finset.univ.filter fun x : Site d.toNat L => x j - t j ∈ bad1).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc _ ≤ ∑ j : Fin d.toNat,
              ((Finset.univ.filter fun x : Site d.toNat L => x j - t j ∈ bad1).card : ℝ) := by
            exact_mod_cast h1
        _ = ∑ _j : Fin d.toNat, (bad1.card : ℝ) * (L : ℝ) ^ (d.toNat - 1) :=
            Finset.sum_congr rfl fun j _ => hcard_j j
        _ = (d.toNat : ℝ) * (bad1.card : ℝ) * (L : ℝ) ^ (d.toNat - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    rw [div_le_iff₀ (InfiniteVolume.sites_pos d L)]
    have hLpow : (torusSites d L : ℝ) = (L : ℝ) * (L : ℝ) ^ (d.toNat - 1) := by
      unfold torusSites; push_cast
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]
    rw [hLpow]
    have hd_bad : (d.toNat : ℝ) * (bad1.card : ℝ) ≤ δ * (L : ℝ) := by
      have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
      have hNS' : (N : ℝ) * (S : ℝ) ≤ (L : ℝ) := by exact_mod_cast hNS
      have hc : (d.toNat : ℝ) * (Cs + 2 * CK) / δ ≤ CS :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (by dsimp only [CS]; linarith))
      have hc' : (d.toNat : ℝ) * (Cs + 2 * CK) ≤ CS * δ := (div_le_iff₀ hδ).mp hc
      have h1 : (d.toNat : ℝ) * ((s : ℝ) + 2 * (K : ℝ)) ≤ δ * (S : ℝ) := by
        calc (d.toNat : ℝ) * ((s : ℝ) + 2 * (K : ℝ))
            ≤ (d.toNat : ℝ) * (Cs / ε + 2 * (CK / ε)) := by gcongr
          _ = ((d.toNat : ℝ) * (Cs + 2 * CK)) / ε := by ring
          _ ≤ (CS * δ) / ε := div_le_div_of_nonneg_right hc' hε.le
          _ = δ * (CS / ε) := by ring
          _ ≤ δ * (S : ℝ) := mul_le_mul_of_nonneg_left hS1 hδ.le
      calc (d.toNat : ℝ) * (bad1.card : ℝ)
          ≤ (d.toNat : ℝ) * ((N : ℝ) * ((s : ℝ) + 2 * (K : ℝ))) :=
            mul_le_mul_of_nonneg_left hζcol (Nat.cast_nonneg _)
        _ = (N : ℝ) * ((d.toNat : ℝ) * ((s : ℝ) + 2 * (K : ℝ))) := by ring
        _ ≤ (N : ℝ) * (δ * (S : ℝ)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = δ * ((N : ℝ) * (S : ℝ)) := by ring
        _ ≤ δ * (L : ℝ) := mul_le_mul_of_nonneg_left hNS' hδ.le
    calc ((Finset.univ.filter fun x : Site d.toNat L =>
            ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1).card : ℝ)
        ≤ (d.toNat : ℝ) * (bad1.card : ℝ) * (L : ℝ) ^ (d.toNat - 1) := hcard_tot
      _ ≤ (δ * (L : ℝ)) * (L : ℝ) ^ (d.toNat - 1) :=
          mul_le_mul_of_nonneg_right hd_bad (by positivity)
      _ = δ * ((L : ℝ) * (L : ℝ) ^ (d.toNat - 1)) := by ring

end WindowCover

/-! ### Section 3: General-`L` (even or odd) Fock-to-`TJConf` bridge -/

section GeneralGauge

private lemma norm_one_sub_exp_I_le (θ : ℝ) : ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ |θ| := by
  have h1 : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.one_im]
    linear_combination Real.sin_sq_add_cos_sq θ
  have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [norm_sub_rev, h1, sq_abs]; linarith
  exact le_of_sq_le_sq hsq (abs_nonneg θ)

private lemma complex_sub_sq_twist (a b β : ℂ) (hβ : ‖β‖ = 1) {t : ℝ} (ht : 0 < t) :
    ‖a - b‖ ^ 2 ≤ (1 + t) * ‖a - β * b‖ ^ 2 + (1 + 1 / t) * ‖1 - β‖ ^ 2 * ‖b‖ ^ 2 := by
  have heq : a - b = (a - β * b) + (β - 1) * b := by ring
  rw [heq]
  have htri : ‖(a - β * b) + (β - 1) * b‖ ≤ ‖a - β * b‖ + ‖(β - 1) * b‖ := norm_add_le _ _
  have hreal : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ 2 ≤ (1 + t) * x ^ 2 + (1 + 1 / t) * y ^ 2 := by
    intro x y _ _
    have h0 : 0 ≤ (t * x - y) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
    have h2 : (t * x - y) ^ 2 / t = t * x ^ 2 + (1 / t) * y ^ 2 - 2 * x * y := by field_simp; ring
    rw [h2] at h0; linarith [add_sq x y]
  have h1 := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (hreal _ _ (norm_nonneg _) (norm_nonneg _))
  rw [norm_mul, mul_pow, norm_sub_rev β 1] at h1
  linarith

/-- Sign-only vacancy gauge (works on ANY finite graph without bipartiteness):
every bond hop picks up a uniform `-1` sign relative to `holeSign`. -/
private lemma sign_only_gauge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s : SignRule (V × Fin 2)) (s' : SignRule V) :
    ∃ (gF : Finset (V × Fin 2) → ℝ) (gV : Finset V → ℝ),
      (∀ S, gF S * gF S = 1) ∧
      (∀ a b S, b ∈ S → a ∉ S →
        hopAmp s a b S = gF (hopTo a b S) * gF S * hopAmp (liftSign s') a b S) ∧
      (∀ T, gV T * gV T = 1) ∧
      ∀ x y η σ, G.Adj x y → η x = none → η y = some σ →
        hopAmp s (x, σ) (y, σ) (emb η) =
          -((gF (emb (swapAt x y η)) * gV (holes (swapAt x y η))) *
            (gF (emb η) * gV (holes η)) * holeSign s' x y η) := by
  obtain ⟨gF, hgF, hhop⟩ := exists_hopGauge (liftSign s') s
  let w : V → ℝ := fun z => colSign s' z
  have hw : ∀ z, w z * w z = 1 := fun z => colSign_mul_self s' z
  let gV : Finset V → ℝ := fun T => ∏ z ∈ T, w z
  have hgV : ∀ T, gV T * gV T = 1 := fun T => prod_mul_self_eq_one T w hw
  refine ⟨gF, gV, hgF, hhop, hgV, ?_⟩
  · intro x y η σ _ hx hy
    have hxS : (x, σ) ∉ emb η := by simp [mem_emb, hx]
    have hyS : (y, σ) ∈ emb η := by simp [mem_emb, hy]
    have hxh : x ∈ holes η := by simp [mem_holes, hx]
    have hyh : y ∉ holes η := by simp [mem_holes, hy]
    have h1 : gV (holes (swapAt x y η)) * gV (holes η) = w y * w x := by
      rw [holes_swapAt_hop hx (by simp [hy])]
      exact prod_hopTo_mul w hw hxh hyh
    have h2 : hopAmp s' x y (holes η)ᶜ * holeSign s' x y η = -(colSign s' y * colSign s' x) := by
      rw [holeSign_eq_hopAmp]
      exact hopAmp_compl s' hxh hyh
    have h3 : holeSign s' x y η * holeSign s' x y η = 1 := by
      rw [holeSign_eq_hopAmp]; exact hopAmp_mul_self _ _ _ _
    have h4 : hopAmp s' x y (holes η)ᶜ = -(gV (holes (swapAt x y η)) * gV (holes η) * holeSign s' x y η) := by
      rw [h1]
      change _ = -(colSign s' y * colSign s' x * holeSign s' x y η)
      linear_combination (-hopAmp s' x y (holes η)ᶜ) * h3 + holeSign s' x y η * h2
    change _ = -(gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) *
      (gF (emb η) * gV (holes η)) * holeSign s' x y η)
    rw [hhop _ _ _ hyS hxS, hopAmp_liftSign s' hx hy, emb_swapAt_hop hx hy, h4]
    ring

lemma basisProb_pureOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : Fock ι) (S : Finset ι) :
    basisProb (HubbardCoexistence.Phys.pureOp ψ) S = ‖ψ S‖ ^ 2 := by
  unfold basisProb
  change (⟪EuclideanSpace.single S (1 : ℂ),
    ⟪ψ, EuclideanSpace.single S (1 : ℂ)⟫_ℂ • ψ⟫_ℂ).re = ‖ψ S‖ ^ 2
  rw [inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    map_one, one_mul, one_mul, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma sqn_holeVec_eq_holeSetProb {V : Type} [Fintype V] [DecidableEq V]
    (ψ : Fock (V × Fin 2)) (hψP : ψ ∈ projectedSpace V)
    (φ : TJConf V → ℂ) (hφ_norm : ∀ η, ‖φ η‖ ^ 2 = ‖ψ (emb η)‖ ^ 2)
    (X : Finset V) :
    sqn (holeVec φ X) = holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X := by
  unfold sqn holeSetProb
  let confOfX : Cfg V → TJConf V := fun σ y => if y ∈ X then none else some (σ y)
  have hemp_conf : ∀ σ,
      (Finset.univ.filter fun y : V => (y, (0 : Fin 2)) ∉ emb (confOfX σ) ∧
        (y, (1 : Fin 2)) ∉ emb (confOfX σ)) = X := fun σ => by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_emb, confOfX]
    by_cases hy : y ∈ X
    · simp [hy]
    · rcases (by decide : ∀ r : Fin 2, r = 0 ∨ r = 1) (σ y) with h0 | h1
      · simp [hy, h0]
      · simp [hy, h1]
  have hlhs : ∑ σ : Cfg V, ‖holeVec φ X σ‖ ^ 2 =
      ∑ σ ∈ Finset.univ.filter (fun σ : Cfg V => ∀ x ∈ X, σ x = 0),
        ‖ψ (emb (confOfX σ))‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold holeVec
    split_ifs with hσX
    · exact hφ_norm (confOfX σ)
    · simp
  rw [hlhs]
  simp_rw [basisProb_pureOp]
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
  have hrhs : (∑ S : Finset (V × Fin 2),
        if (Finset.univ.filter fun y : V => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) = X
        then ‖ψ S‖ ^ 2 else 0) =
      ∑ S ∈ A_cfg.image (fun σ => emb (confOfX σ)), ‖ψ S‖ ^ 2 := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨σ, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemp_conf σ⟩
    · intro S hS
      rcases Finset.mem_sdiff.mp hS with ⟨hSf, hSni⟩
      have hXeq := (Finset.mem_filter.mp hSf).2
      by_cases hnd : NoDouble S
      · exfalso
        let η : TJConf V := fun y =>
          if (y, (0 : Fin 2)) ∈ S then some 0
          else if (y, (1 : Fin 2)) ∈ S then some 1
          else none
        have hembS : emb η = S := by
          ext ⟨y, ρ⟩
          rw [mem_emb]
          rcases (by decide : ∀ r : Fin 2, r = 0 ∨ r = 1) ρ with rfl | rfl
          · by_cases h0 : (y, (0 : Fin 2)) ∈ S <;> simp [η, h0]
          · by_cases h0 : (y, (0 : Fin 2)) ∈ S
            · have h1 : (y, (1 : Fin 2)) ∉ S := fun h1 => hnd y ⟨h0, h1⟩
              simp [η, h0, h1]
            · by_cases h1 : (y, (1 : Fin 2)) ∈ S <;> simp [η, h0, h1]
        let σ : Cfg V := fun y => (η y).getD 0
        have hσA : σ ∈ A_cfg := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => ?_⟩
          have hy' := (Finset.mem_filter.mp (hXeq.symm ▸ hy)).2
          simp [σ, η, hy'.1, hy'.2]
        have hconf_eq : confOfX σ = η := by
          funext y
          by_cases hy : y ∈ X
          · have hy' := (Finset.mem_filter.mp (hXeq.symm ▸ hy)).2
            simp [confOfX, hy, η, hy'.1, hy'.2]
          · have hne : ¬((y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) := fun h =>
              hy (hXeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            by_cases h0 : (y, (0 : Fin 2)) ∈ S
            · simp [confOfX, hy, σ, η, h0]
            · have h1 : (y, (1 : Fin 2)) ∈ S := by tauto
              simp [confOfX, hy, σ, η, h0, h1]
        exact hSni (Finset.mem_image.mpr ⟨σ, hσA, by rw [hconf_eq, hembS]⟩)
      · rw [hψP S hnd, norm_zero, zero_pow two_ne_zero]
  rw [hrhs, Finset.sum_image (fun σ₁ h₁ σ₂ h₂ heq => hinj h₁ h₂ heq)]

/-- **General-`L` (even OR odd) Fock-to-`TJConf` bridge:**
For any `L ≥ 3`, any projected `h`-hole unit vector `ψ`, and any `t > 0`, there is a `U(1)`-gauged
vacancy amplitude `φ : TJConf (Site d.toNat L) → ℂ` with identical hole probabilities and norm,
whose standard kinetic form `kin φ` is bounded by `(1 + t) ⟨K_op⟩_ψ + (1 + 1/t) d (π/L)² h`. -/
lemma gauge_kin_le (d : Dim) (L h : ℕ) [NeZero L] (hL : 3 ≤ L) (hh : h ≤ torusSites d L)
    (ψ : Fock (Site d.toNat L × Fin 2))
    (hψP : ψ ∈ projectedSpace (Site d.toNat L))
    (hψE : ψ ∈ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h))
    (hψ1 : ‖ψ‖ = 1) {t : ℝ} (ht : 0 < t) :
    ∃ φ : TJConf (Site d.toNat L) → ℂ,
      SuppOn (fun η => (holes η).card = h) φ ∧
      nsq φ = 1 ∧
      (∀ x, vacProb x φ = (⟪ψ, emptyOp x ψ⟫_ℂ).re) ∧
      (∀ X : Finset (Site d.toNat L),
        sqn (holeVec φ X) = holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (cell : Site d.toNat L → ι)
        (X : Finset (Site d.toNat L)) (I_W : Finset ι),
        let D (i : ι) := Finset.univ.filter fun x : Site d.toNat L => cell x = i ∧ x ∉ X
        let Dc (i : ι) := Finset.univ.filter fun x : Site d.toNat L => cell x = i
        let W_inner := I_W.biUnion Dc
        let S'_op (a : Fin 3) : Op (Site d.toNat L) := ∑ i ∈ I_W, spinA (D i) a
        ∑ a : Fin 3, quad (S'_op a * S'_op a) (holeVec φ X) =
          stateExpect (holeSetProj X * boxSpinSq W_inner * holeSetProj X)
            (HubbardCoexistence.Phys.pureOp ψ)) ∧
      let K_op := projectionOp (Site d.toNat L) * hoppingOp (torusGraph d.toNat L) *
        projectionOp (Site d.toNat L) + ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
      0 ≤ (⟪ψ, K_op ψ⟫_ℂ).re ∧
      kin (stdSign (Site d.toNat L)) (torusGraph d.toNat L) φ ≤
        (1 + t) * (⟪ψ, K_op ψ⟫_ℂ).re +
          (1 + 1 / t) * (d.toReal * (Real.pi / (L : ℝ)) ^ 2) * (h : ℝ) := by
  let V := Site d.toNat L
  let G := torusGraph d.toNat L
  obtain ⟨gF, gV, hgF_sq, hgF_hop, hgV_sq, hg₀_hop⟩ := sign_only_gauge G (stdSign (V × Fin 2)) (stdSign V)
  let g₀ : TJConf V → ℝ := fun η => gF (emb η) * gV (holes η)
  have hg₀_sq : ∀ η, g₀ η * g₀ η = 1 := fun η => by
    dsimp only [g₀]
    linear_combination (gV (holes η) * gV (holes η)) * hgF_sq (emb η) + hgV_sq (holes η)
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  let m : ℕ := L / 2
  let θstep : ℝ := 2 * Real.pi * (m : ℝ) / (L : ℝ)
  let u : V → ℂ := fun x => ∏ j : Fin d.toNat, Complex.exp (Complex.I * ((θstep * ((x j).val : ℝ) : ℝ) : ℂ))
  have hu_norm : ∀ x, ‖u x‖ = 1 := fun x => by
    dsimp only [u]
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => Complex.norm_exp_I_mul_ofReal _
  have hu_mul_conj : ∀ x, u x * star (u x) = 1 := fun x => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one]
  have hu_step : ∀ (x : V) (a : Fin d.toNat),
      u (x + Pi.single a (1 : ZMod L)) * star (u x) = Complex.exp (Complex.I * (θstep : ℂ)) := by
    intro x a
    let x' : V := x + Pi.single a (1 : ZMod L)
    change u x' * star (u x) = _
    dsimp only [u]
    rw [star_prod, ← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single a]
    · have hval : (x' a).val = (x a).val + 1 ∨ ((x' a).val = 0 ∧ (x a).val + 1 = L) := by
        have hlt := ZMod.val_lt (x a)
        have hcast : x' a = (((x a).val + 1 : ℕ) : ZMod L) := by
          have : x' a = x a + 1 := by
            dsimp only [x']
            rw [Pi.add_apply, Pi.single_eq_same]
          rw [this, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [hcast, ZMod.val_natCast]
        by_cases hlt' : (x a).val + 1 < L
        · exact Or.inl (Nat.mod_eq_of_lt hlt')
        · have heq : (x a).val + 1 = L := by omega
          exact Or.inr ⟨by rw [heq, Nat.mod_self], heq⟩
      have hconj : star (Complex.exp (Complex.I * ((θstep * ((x a).val : ℝ) : ℝ) : ℂ))) =
          Complex.exp (-(Complex.I * ((θstep * ((x a).val : ℝ) : ℝ) : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        simp [Complex.conj_I, Complex.conj_ofReal]
      rw [hconj, ← Complex.exp_add]
      rcases hval with h1 | ⟨h1, h2⟩
      · rw [h1]; push_cast; congr 1; ring
      · rw [h1, Nat.cast_zero, mul_zero, Complex.ofReal_zero, mul_zero, zero_add]
        have hxL : ((x a).val : ℝ) = (L : ℝ) - 1 := by
          have : ((x a).val : ℝ) + 1 = (L : ℝ) := by exact_mod_cast h2
          linarith
        rw [hxL]
        let nm : ℤ := -(m : ℤ)
        have heq : -(Complex.I * ((θstep * ((L : ℝ) - 1) : ℝ) : ℂ)) =
            Complex.I * (θstep : ℂ) + (nm : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp only [θstep, nm]; push_cast; field_simp; ring
        rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · intro j _ hja
      have heq : x' j = x j := by
        dsimp only [x']
        rw [Pi.add_apply, Pi.single_eq_of_ne hja, add_zero]
      rw [heq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_I_mul_ofReal, one_pow, Complex.ofReal_one]
    · intro h; exact absurd (Finset.mem_univ a) h
  let U : TJConf V → ℂ := fun η => ∏ z ∈ holes η, u z
  have hU_norm : ∀ η, ‖U η‖ = 1 := fun η => by
    dsimp only [U]; rw [norm_prod]; exact Finset.prod_eq_one fun z _ => hu_norm z
  have hU_swap : ∀ {x y : V} {η : TJConf V}, η x = none → η y ≠ none →
      U (swapAt x y η) * star (U η) = u y * star (u x) := by
    intro x y η hx hy
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    have hxh : x ∈ holes η := (mem_holes η x).mpr hx
    have hyh : y ∉ holes η := fun h => hy ((mem_holes η y).mp h)
    have hyne : y ∉ (holes η).erase x := fun h => hyh (Finset.mem_of_mem_erase h)
    have h1 : (∏ z ∈ (holes η).erase x, u z) * star (∏ z ∈ (holes η).erase x, u z) = 1 := by
      rw [star_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun z _ => hu_mul_conj z
    have hA : U (swapAt x y η) = u y * ∏ z ∈ (holes η).erase x, u z := by
      dsimp only [U]
      rw [holes_swapAt_hop hx hy, hopTo, Finset.prod_insert hyne]
    have hB : star (U η) = star (u x) * star (∏ z ∈ (holes η).erase x, u z) := by
      dsimp only [U]
      rw [← Finset.mul_prod_erase _ u hxh, star_mul', mul_comm]
    rw [hA, hB]
    calc (u y * ∏ z ∈ (holes η).erase x, u z) * (star (u x) * star (∏ z ∈ (holes η).erase x, u z))
        = u y * star (u x) * ((∏ z ∈ (holes η).erase x, u z) * star (∏ z ∈ (holes η).erase x, u z)) := by ring
      _ = u y * star (u x) := by rw [h1, mul_one]
  -- Phase α = - exp(i θstep), so |1 - α| ≤ π / L
  let α : ℂ := -Complex.exp (Complex.I * (θstep : ℂ))
  have hα_norm : ‖α‖ = 1 := by
    dsimp only [α]; rw [norm_neg, Complex.norm_exp_I_mul_ofReal]
  have h1sub_α : ‖(1 : ℂ) - α‖ ≤ Real.pi / (L : ℝ) := by
    have hcase : 2 * m = L ∨ 2 * m + 1 = L := by dsimp only [m]; omega
    rcases hcase with hev | hodd
    · have hθ : θstep = Real.pi := by
        dsimp only [θstep]
        have : 2 * (m : ℝ) = (L : ℝ) := by exact_mod_cast hev
        field_simp; linarith
      have hα1 : α = 1 := by
        dsimp only [α]; rw [hθ, mul_comm Complex.I, Complex.exp_pi_mul_I]; ring
      rw [hα1, sub_self, norm_zero]; positivity
    · have hθ : θstep = Real.pi - Real.pi / (L : ℝ) := by
        dsimp only [θstep]
        have : 2 * (m : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hodd
        field_simp; linarith
      have hαeq : α = Complex.exp (Complex.I * ((-(Real.pi / (L : ℝ)) : ℝ) : ℂ)) := by
        dsimp only [α]
        rw [hθ]
        have h1 : Complex.I * (((Real.pi - Real.pi / (L : ℝ) : ℝ) : ℂ)) =
            Real.pi * Complex.I + Complex.I * ((-(Real.pi / (L : ℝ)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      rw [hαeq]
      exact (norm_one_sub_exp_I_le _).trans (by rw [abs_neg, abs_of_pos (by positivity)])
  let β_edge : V → V → ℂ := fun x y => -(u y * star (u x))
  have hβ_norm : ∀ x y, ‖β_edge x y‖ = 1 := fun x y => by
    dsimp only [β_edge]; rw [norm_neg, norm_mul, hu_norm, norm_star, hu_norm, mul_one]
  have hβ_close : ∀ x y, G.Adj x y → ‖(1 : ℂ) - β_edge x y‖ ≤ Real.pi / (L : ℝ) := by
    intro x y hadj
    obtain ⟨_, a, rfl | rfl⟩ := hadj
    · have : β_edge x (x + Pi.single a 1) = α := by dsimp only [β_edge, α]; rw [hu_step]
      rw [this]; exact h1sub_α
    · have : β_edge (y + Pi.single a 1) y = star α := by
        dsimp only [β_edge, α]
        rw [← hu_step y a, star_neg, star_mul', star_star, mul_comm]
      rw [this, show (1 : ℂ) - star α = star ((1 : ℂ) - α) by simp, norm_star]
      exact h1sub_α
  -- Define the U(1)-gauged amplitude φ
  let φ : TJConf V → ℂ := fun η => U η * (g₀ η : ℂ) * ψ (emb η)
  have hφ_norm : ∀ η, ‖φ η‖ ^ 2 = ‖ψ (emb η)‖ ^ 2 := fun η => by
    dsimp only [φ]
    rw [norm_mul, norm_mul, hU_norm, one_mul, mul_pow]
    have hg : ‖(g₀ η : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, hg₀_sq]
    rw [hg, one_mul]
  have hsupp : SuppOn (fun η => (holes η).card = h) φ := by
    intro η hη
    have h1 : (emb η).card + (holes η).card = Fintype.card V := Compare.card_emb η
    have h2 : Fintype.card V = torusSites d L := card_site_dim d L
    have h4 : ψ (emb η) = 0 := hψE _ (by omega)
    simp [φ, h4]
  have hnsq : nsq φ = 1 := by
    unfold nsq
    simp_rw [hφ_norm]
    have hemb := (HubbardPlane.sum_emb (fun S => ‖ψ S‖ ^ 2) fun S hS => by simp [hψP S hS]).symm
    rw [hemb, ← EuclideanSpace.norm_sq_eq, hψ1, one_pow]
  have hvac : ∀ x, vacProb x φ = (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    intro x
    unfold vacProb emptyOp
    rw [PiLp.inner_apply, Complex.re_sum]
    symm
    refine (HubbardPlane.sum_emb (fun S => (⟪ψ S, ((1 - create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))) *
      (1 - create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2)))) ψ S⟫_ℂ).re)
      fun S hS => by simp [hψP S hS]).trans ?_
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [HubbardPlane.empty_apply, hφ_norm]
    by_cases h0 : η x = none
    · rw [ite_eq_right (by simp [h0]), ite_eq_left h0]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (ψ (emb η))
    · obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp h0
      have h1 : (x, (0 : Fin 2)) ∈ emb η ∨ (x, (1 : Fin 2)) ∈ emb η := by
        rcases (by decide : ∀ τ : Fin 2, τ = 0 ∨ τ = 1) σ with rfl | rfl <;> simp [hσ]
      rw [ite_eq_left h1, ite_eq_right h0, inner_zero_right, Complex.zero_re]
  have hsqn_hole : ∀ X : Finset V,
      sqn (holeVec φ X) = holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X :=
    sqn_holeVec_eq_holeSetProb ψ hψP φ hφ_norm
  have hspinSq : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (cell : V → ι)
      (X : Finset V) (I_W : Finset ι),
      let D (i : ι) := Finset.univ.filter fun x : V => cell x = i ∧ x ∉ X
      let Dc (i : ι) := Finset.univ.filter fun x : V => cell x = i
      let W_inner := I_W.biUnion Dc
      let S'_op (a : Fin 3) : Op V := ∑ i ∈ I_W, spinA (D i) a
      ∑ a : Fin 3, quad (S'_op a * S'_op a) (holeVec φ X) =
        stateExpect (holeSetProj X * boxSpinSq W_inner * holeSetProj X)
          (HubbardCoexistence.Phys.pureOp ψ) := by
    intro ι _ _ cell X I_W
    let c : Finset V → ℂ := fun T => (gV T : ℂ) * ∏ z ∈ T, u z
    have hc : ∀ T, ‖c T‖ = 1 := fun T => by
      dsimp only [c]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod,
        Finset.prod_eq_one (fun z _ => hu_norm z), mul_one]
      have hsq : |gV T| ^ 2 = 1 ^ 2 := by rw [sq_abs, sq, hgV_sq, one_pow]
      nlinarith [abs_nonneg (gV T)]
    have hφ_eq : φ = fun η => (gF (emb η) : ℂ) * c (holes η) * ψ (emb η) := by
      funext η; dsimp only [φ, U, g₀, c]; push_cast; ring
    rw [hφ_eq]
    exact boxSpinSq_holeSetProj_eq_quad_spinA gF hgF_sq hgF_hop c hc ψ hψP cell X I_W
  refine ⟨φ, hsupp, hnsq, hvac, hsqn_hole, hspinSq, ?_⟩
  -- Express ⟨ψ, K_op ψ⟩ as the twisted kinetic sum of φ
  have hhop_exp : (⟪ψ, (projectionOp V * hoppingOp G * projectionOp V) ψ⟫_ℂ).re =
      -∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none ∧ η y ≠ none then
          (star (φ (swapAt x y η)) * (β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η)).re
        else 0 else 0 := by
    rw [PiLp.inner_apply, Complex.re_sum]
    rw [HubbardPlane.sum_emb (fun S => (⟪ψ S, (projectionOp V * hoppingOp G * projectionOp V) ψ S⟫_ℂ).re)
      fun S hS => by simp [hψP S hS]]
    have hact : ∀ η' : TJConf V,
        (projectionOp V * hoppingOp G * projectionOp V) ψ (emb η') =
        -∑ x : V, ∑ y : V, if G.Adj x y then
          if η' y = none ∧ η' x ≠ none then
            (-(g₀ η' * g₀ (swapAt x y η') * holeSign (stdSign V) y x η' : ℝ) : ℂ) *
              ψ (emb (swapAt x y η')) else 0 else 0 := by
      intro η'
      rw [projected_apply _ hψP, hoppingOp_apply]
      congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : G.Adj x y
      · rw [ite_eq_left hadj, ite_eq_left hadj]
        have hne : ∀ σ : Fin 2, ((x, σ) : V × Fin 2) ≠ (y, σ) := fun σ h =>
          G.ne_of_adj hadj (Prod.ext_iff.mp h).1
        simp_rw [create_annihilate_apply (hne _), mem_emb]
        cases hx : η' x with
        | none => simp
        | some σ₀ =>
          rw [Finset.sum_eq_single σ₀]
          · cases hy : η' y with
            | none =>
              rw [ite_eq_left (by simp), ite_eq_left (by simp),
                hg₀_hop y x η' σ₀ hadj.symm hy hx, ← emb_swapAt_hop hy hx, swapAt_comm y x]
              congr 1; dsimp only [g₀]; push_cast; ring
            | some τ =>
              rw [ite_eq_right (c := some τ = none ∧ some σ₀ ≠ none) (by simp)]
              by_cases hτ : τ = σ₀
              · subst hτ; simp
              · rw [ite_eq_left (⟨rfl, by simpa using hτ⟩ : some σ₀ = some σ₀ ∧ ¬some τ = some σ₀),
                  hψP _ ?_, mul_zero]
                refine not_noDouble_of_mem (x := y) hτ ?_ (mem_hopTo_self _ _ _)
                have h1 : ((y, τ) : V × Fin 2) ≠ (x, σ₀) := fun h =>
                  G.ne_of_adj hadj (Prod.ext_iff.mp h).1.symm
                simp [hopTo, h1, mem_emb, hy]
          · intro σ _ hσ; exact ite_eq_right fun h => hσ (by simpa [eq_comm] using h.1)
          · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hadj]
    simp_rw [hact, inner_neg_right, Complex.neg_re, Finset.sum_neg_distrib]
    congr 1
    simp_rw [inner_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hadj : G.Adj x y
    · simp only [ite_eq_left hadj]
      let sw : TJConf V ≃ TJConf V :=
        { toFun := swapAt x y
          invFun := swapAt x y
          left_inv := swapAt_swapAt x y
          right_inv := swapAt_swapAt x y }
      rw [← Equiv.sum_comp sw]
      refine Finset.sum_congr rfl fun η _ => ?_
      change (⟪ψ (emb (swapAt x y η)),
        if swapAt x y η y = none ∧ swapAt x y η x ≠ none then
          (-(g₀ (swapAt x y η) * g₀ (swapAt x y (swapAt x y η)) *
              holeSign (stdSign V) y x (swapAt x y η) : ℝ) : ℂ) *
            ψ (emb (swapAt x y (swapAt x y η))) else 0⟫_ℂ).re = _
      rw [swapAt_right, swapAt_left, swapAt_swapAt]
      by_cases hcond : η x = none ∧ η y ≠ none
      · rw [ite_eq_left hcond, ite_eq_left hcond, holeSign_swapAt _ hcond.1 hcond.2]
        congr 1
        have hUprod : star (U (swapAt x y η)) * β_edge x y * U η = -1 := by
          dsimp only [β_edge]
          rw [← hU_swap hcond.1 hcond.2]
          have h1 : star (U (swapAt x y η)) * U (swapAt x y η) = 1 := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              hU_norm, one_pow, Complex.ofReal_one]
          have h2 : star (U η) * U η = 1 := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              hU_norm, one_pow, Complex.ofReal_one]
          calc star (U (swapAt x y η)) * -(U (swapAt x y η) * star (U η)) * U η
              = -(star (U (swapAt x y η)) * U (swapAt x y η)) * (star (U η) * U η) := by ring
            _ = -1 := by rw [h1, h2]; ring
        simp only [RCLike.inner_apply, φ, star_mul', Complex.star_def, Complex.conj_ofReal]
        push_cast
        have hUprod' : starRingEnd ℂ (U (swapAt x y η)) * β_edge x y * U η = -1 := hUprod
        linear_combination -((g₀ (swapAt x y η) : ℂ) * (g₀ η : ℂ) * (holeSign (stdSign V) x y η : ℂ) *
          starRingEnd ℂ (ψ (emb (swapAt x y η))) * ψ (emb η)) * hUprod'
      · rw [ite_eq_right hcond, ite_eq_right hcond, inner_zero_right, Complex.zero_re]
    · simp [hadj]
  -- Rewrite 2 d h as the sum of ‖φ η‖^2 over adjacent pairs (x, y) with η x = none
  have hdiag_sum : 2 * d.toReal * (h : ℝ) =
      ∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none then ‖φ η‖ ^ 2 else 0 else 0 := by
    have hdeg : ∀ x : V, ∑ y : V, (if G.Adj x y then
        ∑ η : TJConf V, if η x = none then ‖φ η‖ ^ 2 else 0 else 0) =
        2 * d.toReal * vacProb x φ := by
      intro x
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, torus_degree d.toNat L hL x]
      rw [InfiniteVolume.toReal_cast]; unfold vacProb; push_cast; ring
    have hsum_vac : ∑ x : V, vacProb x φ = (h : ℝ) := by
      have := Split.sum_vacProb h hsupp
      rw [hnsq, mul_one] at this
      exact this
    simp_rw [hdeg, ← Finset.mul_sum, hsum_vac]
  -- Symmetry of ∑_{x,y adj, η x = none, η y ≠ none} ‖φ(swapAt x y η)‖^2 = ∑ ‖φ η‖^2
  have hswap_norm :
      (∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none ∧ η y ≠ none then ‖φ (swapAt x y η)‖ ^ 2 else 0 else 0) =
      ∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases hadj : G.Adj y x
    · rw [ite_eq_left hadj.symm, ite_eq_left hadj]
      let sw : TJConf V ≃ TJConf V :=
        { toFun := swapAt y x
          invFun := swapAt y x
          left_inv := swapAt_swapAt y x
          right_inv := swapAt_swapAt y x }
      rw [← Equiv.sum_comp sw]
      refine Finset.sum_congr rfl fun η _ => ?_
      change (if swapAt y x η x = none ∧ swapAt y x η y ≠ none then
          ‖φ (swapAt x y (swapAt y x η))‖ ^ 2 else 0) = _
      rw [swapAt_right, swapAt_left, swapAt_comm x y, swapAt_swapAt]
    · rw [ite_eq_right (fun h => hadj h.symm), ite_eq_right hadj]
  -- Twisted SOS identity for ⟨ψ, K_op ψ⟩
  let K_op : Module.End ℂ (Fock (V × Fin 2)) :=
    projectionOp V * hoppingOp G * projectionOp V +
      ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ (Fock (V × Fin 2)))
  have hK_sos : (⟪ψ, K_op ψ⟫_ℂ).re =
      ∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none then
          (if η y = none then ‖φ η‖ ^ 2
           else (1 / 2) * ‖φ (swapAt x y η) - β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2)
        else 0 else 0 := by
    have hK_add : (⟪ψ, K_op ψ⟫_ℂ).re =
        (⟪ψ, (projectionOp V * hoppingOp G * projectionOp V) ψ⟫_ℂ).re + 2 * d.toReal * (h : ℝ) := by
      dsimp only [K_op]
      have hself : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ψ
      rw [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, inner_add_right,
        Complex.add_re, inner_smul_right, Complex.re_ofReal_mul, hself, hψ1, one_pow, mul_one]
    rw [hK_add, hhop_exp, hdiag_sum]
    have hpt : ∀ (x y : V) (η : TJConf V), η x = none → η y ≠ none →
        (1 / 2 : ℝ) * ‖φ (swapAt x y η) - β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2 =
        (1 / 2) * ‖φ (swapAt x y η)‖ ^ 2 + (1 / 2) * ‖φ η‖ ^ 2 -
          (star (φ (swapAt x y η)) * (β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η)).re := by
      intro x y η _ _
      have hnb : ‖β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2 = ‖φ η‖ ^ 2 := by
        rw [norm_mul, norm_mul, hβ_norm, one_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, sq, holeSign_eq_hopAmp, hopAmp_mul_self, one_mul]
      have hsub : ∀ u v : ℂ, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (star u * v).re := fun u v => by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
          Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [hsub, hnb]; ring
    have hsplit : (∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none then
          (if η y = none then ‖φ η‖ ^ 2
           else (1 / 2) * ‖φ (swapAt x y η) - β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2)
        else 0 else 0) =
        (∑ x : V, ∑ y : V, if G.Adj x y then
          ∑ η : TJConf V, if η x = none ∧ η y = none then ‖φ η‖ ^ 2 else 0 else 0) +
        (1 / 2) * (∑ x : V, ∑ y : V, if G.Adj x y then
          ∑ η : TJConf V, if η x = none ∧ η y ≠ none then ‖φ (swapAt x y η)‖ ^ 2 else 0 else 0) +
        (1 / 2) * (∑ x : V, ∑ y : V, if G.Adj x y then
          ∑ η : TJConf V, if η x = none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0 else 0) -
        (∑ x : V, ∑ y : V, if G.Adj x y then
          ∑ η : TJConf V, if η x = none ∧ η y ≠ none then
            (star (φ (swapAt x y η)) * (β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η)).re
          else 0 else 0) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : G.Adj x y
      · simp only [ite_eq_left hadj]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun η _ => ?_
        by_cases hx : η x = none
        · by_cases hy : η y = none
          · simp [hx, hy]
          · simp only [hx, hy, true_and, ne_eq, not_false_eq_true, ↓reduceIte]
            rw [hpt x y η hx hy]; ring
        · simp [hx]
      · simp [hadj]
    rw [hsplit, hswap_norm]
    have hdiag_split : (∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none then ‖φ η‖ ^ 2 else 0 else 0) =
        (∑ x : V, ∑ y : V, if G.Adj x y then
          ∑ η : TJConf V, if η x = none ∧ η y = none then ‖φ η‖ ^ 2 else 0 else 0) +
        (∑ x : V, ∑ y : V, if G.Adj x y then
          ∑ η : TJConf V, if η x = none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : G.Adj x y
      · simp only [ite_eq_left hadj, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun η _ => ?_
        by_cases hx : η x = none <;> by_cases hy : η y = none <;> simp [hx, hy]
      · simp [hadj]
    linarith
  -- Term-by-term comparison via complex_sub_sq_twist
  dsimp only
  change 0 ≤ (⟪ψ, K_op ψ⟫_ℂ).re ∧ kin (stdSign V) G φ ≤ (1 + t) * (⟪ψ, K_op ψ⟫_ℂ).re +
    (1 + 1 / t) * (d.toReal * (Real.pi / (L : ℝ)) ^ 2) * (h : ℝ)
  rw [hK_sos]
  refine ⟨Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
    · exact le_rfl, ?_⟩
  unfold kin ordCost
  have h1 : ∑ x : V, ∑ y : V, (if G.Adj x y then
      ∑ η : TJConf V, if η x = none then
        (if η y = none then ‖φ η‖ ^ 2
         else (1 / 2) * ‖φ (swapAt x y η) - holeSign (stdSign V) x y η • φ η‖ ^ 2) else 0 else 0) ≤
      (1 + t) * (∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none then
          (if η y = none then ‖φ η‖ ^ 2
           else (1 / 2) * ‖φ (swapAt x y η) - β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2)
        else 0 else 0) +
      (1 / 2) * (1 + 1 / t) * (Real.pi / (L : ℝ)) ^ 2 *
        (∑ x : V, ∑ y : V, if G.Adj x y then
          ∑ η : TJConf V, if η x = none then ‖φ η‖ ^ 2 else 0 else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hadj : G.Adj x y
    · simp only [ite_eq_left hadj, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun η _ => ?_
      by_cases hx : η x = none
      · simp only [ite_eq_left hx]
        by_cases hy : η y = none
        · simp only [ite_eq_left hy]
          have : 0 ≤ t * ‖φ η‖ ^ 2 + (1 / 2) * (1 + 1 / t) * (Real.pi / (L : ℝ)) ^ 2 * ‖φ η‖ ^ 2 := by
            positivity
          linarith
        · simp only [ite_eq_right hy]
          have htw := complex_sub_sq_twist (φ (swapAt x y η))
            (((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η) (β_edge x y) (hβ_norm x y) ht
          have hsmul : holeSign (stdSign V) x y η • φ η =
              ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η := by
            rw [Complex.real_smul]
          have hnb : ‖((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2 = ‖φ η‖ ^ 2 := by
            rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq,
              holeSign_eq_hopAmp, hopAmp_mul_self, one_mul]
          have hcl : ‖(1 : ℂ) - β_edge x y‖ ^ 2 ≤ (Real.pi / (L : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hβ_close x y hadj) 2
          have htw' : ‖φ (swapAt x y η) - ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2 ≤
              (1 + t) * ‖φ (swapAt x y η) - β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2 +
                (1 + 1 / t) * ‖(1 : ℂ) - β_edge x y‖ ^ 2 * ‖φ η‖ ^ 2 := by
            have h := htw
            rw [hnb] at h
            simpa only [mul_assoc] using h
          rw [hsmul]
          have h2 : (1 + 1 / t) * ‖(1 : ℂ) - β_edge x y‖ ^ 2 * ‖φ η‖ ^ 2 ≤
              (1 + 1 / t) * (Real.pi / (L : ℝ)) ^ 2 * ‖φ η‖ ^ 2 := by gcongr
          linarith
      · simp [hx]
    · simp [hadj]
  rw [← hdiag_sum] at h1
  linarith

end GeneralGauge

/-! ### Section 4: Retained excess `formQ ≤ latQbar` and IMS localization -/

section RetainedExcess

private lemma mFourier_int_ite {d : ℕ} (k : Fin d → ℤ) :
    (∫ p : TorMom d, (UnitAddTorus.mFourier k p : ℂ)) = if k = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := Fin d))) 0 k
  simp only [ContinuousMap.inner_toLp, UnitAddTorus.mFourier_zero, ContinuousMap.coe_one,
    Pi.one_apply, map_one, mul_one] at h
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have htvol : (volume : Measure (TorMom d)) =
      Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    change Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) = _
    rw [hvol]
  rw [htvol]
  refine Eq.trans h ?_
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk]

private lemma mFourier_norm_sq_coe {d : ℕ} (k : Fin d → ℤ) (p : TorMom d) :
    ((‖(UnitAddTorus.mFourier k p : ℂ) - 1‖ ^ 2 : ℝ) : ℂ) =
      2 - (UnitAddTorus.mFourier k p : ℂ) - (UnitAddTorus.mFourier (-k) p : ℂ) := by
  have h1 : (UnitAddTorus.mFourier k p : ℂ) * (UnitAddTorus.mFourier (-k) p : ℂ) = 1 := by
    rw [← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero,
      ContinuousMap.one_apply]
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sub, map_one, ← UnitAddTorus.mFourier_neg]
  linear_combination h1

private lemma dot_re_symm2 (u v : Fin 2 → ℂ) : (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def, Complex.add_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma sq2_eq_sum (u : Fin 2 → ℂ) : HubbardTexture.sq2 u = ∑ i : Fin 2, ‖u i‖ ^ 2 := rfl

private lemma momTrace_shift_rankOne {d : ℕ} (Ωz : Finset (Fin d → ℤ))
    (G : (Fin d → ℤ) → Fin 2 → ℂ) (hG0 : ∀ x, x ∉ Ωz → G x = 0) (k : Fin d → ℤ) :
    let Γ₁ : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ :=
      Matrix.of fun p q => G p.1.1 p.2 * star (G q.1.1 q.2)
    momTrace (fun p : TorMom d => ‖(UnitAddTorus.mFourier k p : ℂ) - 1‖ ^ 2) Ωz Γ₁ =
      2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
        ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + k)).re -
        ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - k)).re := by
  intro Γ₁
  unfold momTrace
  have hpt : ∀ p : TorMom d,
      ‖(UnitAddTorus.mFourier k p : ℂ) - 1‖ ^ 2 *
        (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ₁ (x, i) (y, i)).re =
      (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
        ((2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ)) *
          (G x.1 i * star (G y.1 i))).re := by
    intro p
    rw [← Complex.re_ofReal_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Γ₁, Matrix.of_apply]
    rw [mFourier_norm_sq_coe]
    have ha : (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ) =
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (UnitAddTorus.mFourier k p : ℂ) :=
      UnitAddTorus.mFourier_add
    have hs : (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ) =
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (UnitAddTorus.mFourier (-k) p : ℂ) := by
      rw [sub_eq_add_neg]; exact UnitAddTorus.mFourier_add
    rw [ha, hs]; ring
  simp_rw [hpt]
  have hint_m : ∀ (m : Fin d → ℤ) (c : ℂ),
      Integrable (fun p : TorMom d => (UnitAddTorus.mFourier m p : ℂ) * c) := fun m c =>
    ((UnitAddTorus.mFourier m).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_term : ∀ (x y : ↥Ωz) (i : Fin 2),
      Integrable (fun p : TorMom d =>
        ((2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ)) * (G x.1 i * star (G y.1 i))) := by
    intro x y i
    have hcont : Continuous (fun p : TorMom d =>
        ((2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ)) * (G x.1 i * star (G y.1 i))) := by
      refine Continuous.mul ?_ continuous_const
      exact ((continuous_const.mul (UnitAddTorus.mFourier _).continuous).sub
        (UnitAddTorus.mFourier _).continuous).sub (UnitAddTorus.mFourier _).continuous
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_all : Integrable (fun p : TorMom d =>
      ∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
        ((2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ)) * (G x.1 i * star (G y.1 i))) :=
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      integrable_finsetSum _ fun i _ => hint_term x y i
  have hre_all := integral_re hint_all
  change (∫ p : TorMom d, RCLike.re (K := ℂ) _) = _
  rw [hre_all]
  change Complex.re (∫ p : TorMom d, _) = _
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    integrable_finsetSum _ fun i _ => hint_term x y i]
  have heval : ∀ (x y : ↥Ωz) (i : Fin 2),
      (∫ p : TorMom d,
        ((2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ)) * (G x.1 i * star (G y.1 i))) =
      ((if y.1 = x.1 then (2 : ℂ) else 0) -
        (if y.1 = x.1 - k then (1 : ℂ) else 0) -
        (if y.1 = x.1 + k then (1 : ℂ) else 0)) * (G x.1 i * star (G y.1 i)) := by
    intro x y i
    rw [integral_mul_const]
    congr 1
    have h1 : Integrable (fun p : TorMom d => (2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ)) :=
      ((UnitAddTorus.mFourier _).continuous.const_mul _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun p : TorMom d => (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ)) :=
      (UnitAddTorus.mFourier _).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h3 : Integrable (fun p : TorMom d => (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ)) :=
      (UnitAddTorus.mFourier _).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h12 : Integrable (fun p : TorMom d => (2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) -
        (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ)) := h1.sub h2
    rw [integral_sub h12 h3, integral_sub h1 h2, integral_const_mul,
      mFourier_int_ite, mFourier_int_ite, mFourier_int_ite]
    have e1 : (y.1 - x.1 = 0) ↔ y.1 = x.1 := sub_eq_zero
    have e2 : (y.1 - x.1 + k = 0) ↔ y.1 = x.1 - k := by
      constructor <;> intro h <;> [exact eq_sub_of_add_eq (eq_of_sub_eq_zero (by rw [← h]; abel));
        (rw [h]; abel)]
    have e3 : (y.1 - x.1 - k = 0) ↔ y.1 = x.1 + k := by
      constructor <;> intro h <;> [exact eq_of_sub_eq_zero (by rw [← h]; abel); (rw [h]; abel)]
    simp only [e1, e2, e3, mul_ite, mul_one, mul_zero]
  have hinner : ∀ x : ↥Ωz,
      (∫ p : TorMom d, ∑ y : ↥Ωz, ∑ i : Fin 2,
        ((2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ)) * (G x.1 i * star (G y.1 i))).re =
      2 * HubbardTexture.sq2 (G x.1) - (star (G x.1) ⬝ᵥ G (x.1 + k)).re -
        (star (G x.1) ⬝ᵥ G (x.1 - k)).re := by
    intro x
    rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun i _ => hint_term x y i]
    simp_rw [integral_finsetSum _ fun i _ => hint_term x _ i, heval]
    have hsplit : ∀ y : ↥Ωz,
        (∑ i : Fin 2, ((if y.1 = x.1 then (2 : ℂ) else 0) -
            (if y.1 = x.1 - k then (1 : ℂ) else 0) -
            (if y.1 = x.1 + k then (1 : ℂ) else 0)) * (G x.1 i * star (G y.1 i))).re =
        (if y.1 = x.1 then 2 * HubbardTexture.sq2 (G x.1) else 0) -
        (if y.1 = x.1 - k then (star (G x.1) ⬝ᵥ G (x.1 - k)).re else 0) -
        (if y.1 = x.1 + k then (star (G x.1) ⬝ᵥ G (x.1 + k)).re else 0) := by
      intro y
      simp_rw [sub_mul, Finset.sum_sub_distrib, Complex.sub_re]
      congr 1
      · congr 1
        · by_cases hy : y.1 = x.1
          · rw [ite_eq_left hy, ite_eq_left hy, ← Finset.mul_sum]
            have h2 : ((2 : ℂ) * ∑ i : Fin 2, G x.1 i * star (G x.1 i)).re =
                2 * HubbardTexture.sq2 (G x.1) := by
              rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_sum]
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
            rw [hy]; exact h2
          · simp [hy]
        · by_cases hy : y.1 = x.1 - k
          · rw [ite_eq_left hy, ite_eq_left hy, hy]
            have : (∑ i : Fin 2, (1 : ℂ) * (G x.1 i * star (G (x.1 - k) i))).re =
                (star (G (x.1 - k)) ⬝ᵥ G x.1).re := by
              congr 1; simp only [one_mul, dotProduct, Pi.star_apply]
              exact Finset.sum_congr rfl fun i _ => mul_comm _ _
            rw [this, dot_re_symm2]
          · simp [hy]
      · by_cases hy : y.1 = x.1 + k
        · rw [ite_eq_left hy, ite_eq_left hy, hy]
          have : (∑ i : Fin 2, (1 : ℂ) * (G x.1 i * star (G (x.1 + k) i))).re =
              (star (G (x.1 + k)) ⬝ᵥ G x.1).re := by
            congr 1; simp only [one_mul, dotProduct, Pi.star_apply]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [this, dot_re_symm2]
        · simp [hy]
    rw [Complex.re_sum]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hsum_eq : ∀ (z : Fin d → ℤ) (v : ℝ), (z ∉ Ωz → v = 0) →
        (∑ y : ↥Ωz, if y.1 = z then v else 0) = v := by
      intro z v hv
      by_cases hz : z ∈ Ωz
      · rw [Finset.sum_eq_single ⟨z, hz⟩]
        · simp
        · intro y _ hy
          have : y.1 ≠ z := fun h => hy (Subtype.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hv hz]
        exact Finset.sum_eq_zero fun y _ => by
          have : y.1 ≠ z := fun h => hz (h ▸ y.2)
          simp [this]
    rw [hsum_eq x.1 _ (fun h => absurd x.2 h),
      hsum_eq (x.1 - k) _ (fun h => by simp [hG0 _ h]),
      hsum_eq (x.1 + k) _ (fun h => by simp [hG0 _ h])]
    ring
  rw [Complex.re_sum]
  simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have s1 : ∑ x : ↥Ωz, HubbardTexture.sq2 (G x.1) = ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) :=
    Finset.sum_coe_sort Ωz (fun x => HubbardTexture.sq2 (G x))
  have s2 : ∑ x : ↥Ωz, (star (G x.1) ⬝ᵥ G (x.1 + k)).re = ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + k)).re :=
    Finset.sum_coe_sort Ωz (fun x => (star (G x) ⬝ᵥ G (x + k)).re)
  have s3 : ∑ x : ↥Ωz, (star (G x.1) ⬝ᵥ G (x.1 - k)).re = ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - k)).re :=
    Finset.sum_coe_sort Ωz (fun x => (star (G x) ⬝ᵥ G (x - k)).re)
  rw [s1, s2, s3]

private lemma momTrace_multiW_rankOne (d : Dim) (n₀ s₀ : ℕ) (Ωz : Finset (Fin d.toNat → ℤ))
    (G : (Fin d.toNat → ℤ) → Fin 2 → ℂ) (hG0 : ∀ x, x ∉ Ωz → G x = 0) :
    let Γ₁ : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ :=
      Matrix.of fun p q => G p.1.1 p.2 * star (G q.1.1 q.2)
    momTrace (multiW d n₀ s₀) Ωz Γ₁ =
      ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun s =>
        (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + Pi.single a (s : ℤ))).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - Pi.single a (s : ℤ))).re) := by
  intro Γ₁
  let ker : TorMom d.toNat → ℝ := fun p =>
    (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
      (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ₁ (x, i) (y, i)).re
  have hK_cont : Continuous ker := by
    refine Complex.continuous_re.comp ?_
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      continuous_finsetSum _ fun i _ => (UnitAddTorus.mFourier _).continuous.mul continuous_const
  have hint : ∀ (f : TorMom d.toNat → ℝ), Continuous f → Integrable (fun p => f p * ker p) :=
    fun f hf => (hf.mul hK_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ p : TorMom d.toNat, multiW d n₀ s₀ p * ker p = _
  unfold multiW scaleAvg
  simp_rw [Finset.sum_mul]
  refine (integral_finsetSum Finset.univ fun a _ => hint _ (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_finsetSum _ fun s _ =>
      (((UnitAddTorus.mFourier _).continuous.sub continuous_const).norm.pow 2).div_const _)))).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  have hmul1 : (fun p : TorMom d.toNat => (1 / (n₀ : ℝ) * ∑ i ∈ Finset.range n₀,
      1 / ((2 : ℝ) ^ i * (s₀ : ℝ)) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
        ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) * ker p) =
      fun p => (1 / (n₀ : ℝ)) * ∑ i ∈ Finset.range n₀,
        (1 / ((2 : ℝ) ^ i * (s₀ : ℝ)) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
          ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) * ker p :=
    funext fun p => by rw [mul_assoc, Finset.sum_mul]
  rw [hmul1, integral_const_mul]
  congr 1
  refine (integral_finsetSum (Finset.range n₀) fun i _ => hint _ (continuous_const.mul (continuous_finsetSum _ fun s _ =>
    (((UnitAddTorus.mFourier _).continuous.sub continuous_const).norm.pow 2).div_const _))).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  have hmul2 : (fun p : TorMom d.toNat => (1 / ((2 : ℝ) ^ i * (s₀ : ℝ)) *
      ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
        ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) * ker p) =
      fun p => (1 / ((2 : ℝ) ^ i * (s₀ : ℝ))) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
        (‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) * ker p :=
    funext fun p => by rw [mul_assoc, Finset.sum_mul]
  rw [hmul2, integral_const_mul]
  congr 1
  refine (integral_finsetSum (Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀)) fun s _ => hint _
    ((((UnitAddTorus.mFourier _).continuous.sub continuous_const).norm.pow 2).div_const _)).trans
    (Finset.sum_congr rfl fun s _ => ?_)
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  have hdiv : ∀ p : TorMom d.toNat,
      ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2 * ker p =
      (1 / (s : ℝ) ^ 2) * (‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 * ker p) :=
    fun p => by ring
  simp_rw [hdiv, integral_const_mul]
  congr 1
  exact momTrace_shift_rankOne Ωz G hG0 (Pi.single a (s : ℤ))

private lemma trace_mul_rankOne_2 (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    (A * Matrix.of fun r c : Fin 2 => v r * star (v c)).trace = star v ⬝ᵥ A *ᵥ v := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two]
  ring

private lemma turnW_rankOne_pt (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₁ - A₂) *
        Matrix.of fun r c : Fin 2 => v r * star (v c)).trace.re =
      2 * HubbardTexture.sq2 v - (star v ⬝ᵥ A₁ *ᵥ v).re - (star v ⬝ᵥ A₂ *ᵥ v).re := by
  rw [trace_mul_rankOne_2]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, Complex.sub_re]
  congr 1; congr 1
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  congr 1
  simp only [dotProduct, Pi.star_apply, HubbardTexture.sq2, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma turnW_shift_rankOne {d : ℕ} (Ωz : Finset (Fin d → ℤ))
    (G : (Fin d → ℤ) → Fin 2 → ℂ)
    (Q : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ)
    (hQ : ∀ (x : ↥Ωz) (i j : Fin 2), Q (x, i) (x, j) = G x.1 i * star (G x.1 j))
    (M : (Fin d → ℤ) → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin d → ℤ) :
    ∑ x : ↥Ωz, (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M (x.1 + k) - M (x.1 - k)) *
        Matrix.of fun r c => Q (x, r) (x, c)).trace.re =
      2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
        ∑ x ∈ Ωz, (star (G x) ⬝ᵥ M (x + k) *ᵥ G x).re -
        ∑ x ∈ Ωz, (star (G x) ⬝ᵥ M (x - k) *ᵥ G x).re := by
  have hpt : ∀ x : ↥Ωz,
      (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M (x.1 + k) - M (x.1 - k)) *
          Matrix.of fun r c => Q (x, r) (x, c)).trace.re =
        2 * HubbardTexture.sq2 (G x.1) -
          (star (G x.1) ⬝ᵥ M (x.1 + k) *ᵥ G x.1).re -
          (star (G x.1) ⬝ᵥ M (x.1 - k) *ᵥ G x.1).re := by
    intro x
    have hdiag : (Matrix.of fun r c : Fin 2 => Q (x, r) (x, c)) =
        Matrix.of fun r c : Fin 2 => G x.1 r * star (G x.1 c) := by
      ext r c; exact hQ x r c
    rw [hdiag]
    exact turnW_rankOne_pt _ _ (G x.1)
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have s1 : ∑ x : ↥Ωz, HubbardTexture.sq2 (G x.1) = ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) :=
    Finset.sum_coe_sort Ωz (fun x => HubbardTexture.sq2 (G x))
  have s2 : ∑ x : ↥Ωz, (star (G x.1) ⬝ᵥ M (x.1 + k) *ᵥ G x.1).re =
      ∑ x ∈ Ωz, (star (G x) ⬝ᵥ M (x + k) *ᵥ G x).re :=
    Finset.sum_coe_sort Ωz (fun x => (star (G x) ⬝ᵥ M (x + k) *ᵥ G x).re)
  have s3 : ∑ x : ↥Ωz, (star (G x.1) ⬝ᵥ M (x.1 - k) *ᵥ G x.1).re =
      ∑ x ∈ Ωz, (star (G x) ⬝ᵥ M (x - k) *ᵥ G x).re :=
    Finset.sum_coe_sort Ωz (fun x => (star (G x) ⬝ᵥ M (x - k) *ᵥ G x).re)
  rw [s1, s2, s3]

private def turnWBody (d : Dim) (n₀ s₀ : ℕ) (Ωz : Finset (Fin d.toNat → ℤ))
    (Q : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ)
    (M : (Fin d.toNat → ℤ) → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) *
    ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun s =>
      (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz,
        (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          M (x.1 + Pi.single a (s : ℤ)) - M (x.1 - Pi.single a (s : ℤ))) *
          Matrix.of fun r c => Q (x, r) (x, c)).trace.re

private lemma turnW_eq_body (d : Dim) (n₀ s₀ : ℕ) (Ωz : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Q : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ) :
    turnW d n₀ s₀ Ωz χ Q = turnWBody d n₀ s₀ Ωz Q (fun z =>
      if d = .d3 then (if z ∈ Ωz then rankOneProj (χ z) else 0)
      else HubbardPlane.signN (if z ∈ Ωz then rankOneProj (χ z) else 0)) := rfl

private lemma turnW_eq_sum_M (d : Dim) (n₀ s₀ : ℕ) (Ωz : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Q : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ)
    (M : (Fin d.toNat → ℤ) → Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ z, M z = if d = .d3 then (if z ∈ Ωz then rankOneProj (χ z) else 0)
      else HubbardPlane.signN (if z ∈ Ωz then rankOneProj (χ z) else 0)) :
    turnW d n₀ s₀ Ωz χ Q = turnWBody d n₀ s₀ Ωz Q M :=
  (turnW_eq_body d n₀ s₀ Ωz χ Q).trans
    (congrArg (turnWBody d n₀ s₀ Ωz Q) (funext fun z => (hM z).symm))

private lemma turnW_eq_M (d : Dim) (n₀ s₀ : ℕ) (Ωz : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ) (G : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Q : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ)
    (hQ : ∀ (x : ↥Ωz) (i j : Fin 2), Q (x, i) (x, j) = G x.1 i * star (G x.1 j))
    (M : (Fin d.toNat → ℤ) → Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ z, M z = if d = .d3 then (if z ∈ Ωz then rankOneProj (χ z) else 0)
      else HubbardPlane.signN (if z ∈ Ωz then rankOneProj (χ z) else 0)) :
    turnW d n₀ s₀ Ωz χ Q =
      (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) *
        ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun s =>
          (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ M (x + Pi.single a (s : ℤ)) *ᵥ G x).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ M (x - Pi.single a (s : ℤ)) *ᵥ G x).re) := by
  rw [turnW_eq_sum_M d n₀ s₀ Ωz χ Q M hM]
  unfold turnWBody
  exact congrArg ((if d = .d3 then (1 / 2 : ℝ) else 1 / 4) * ·)
    (Finset.sum_congr rfl fun a _ =>
      congrArg (scaleAvg n₀ s₀) (funext fun s =>
        congrArg ((1 / (s : ℝ) ^ 2) * ·) (turnW_shift_rankOne Ωz G Q hQ M (Pi.single a (s : ℤ)))))

private lemma chiP_eq_rankOneProj (χ : Fin 2 → ℂ) : HubbardPlane.chiP χ = rankOneProj χ := by
  ext i j; rfl

lemma unit_ip_of_sum_norm_sq {χ : Fin 2 → ℂ} (h : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    ip χ χ = 1 := by
  have e : ip χ χ = ((∑ i : Fin 2, ‖χ i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Complex.conj_mul']
    push_cast; ring
  rw [e, h, Complex.ofReal_one]

/-- **2D rank-one comparison (`formQ ≤ latQbar`):**
Directly from `HubbardPlane.pair_both` and `HubbardPlane.pair_one` at `θ = 0.534`. -/
private lemma formQ_rankOne_le_d2 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 8)
    (n₀ s₀ : ℕ) (Ωz : Finset (Fin 2 → ℤ))
    (χ : (Fin 2 → ℤ) → Fin 2 → ℂ) (hχ : ∀ z, ∑ i : Fin 2, ‖χ z i‖ ^ 2 = 1)
    (G : (Fin 2 → ℤ) → Fin 2 → ℂ) (hG0 : ∀ z, z ∉ Ωz → G z = 0)
    (hGc : ∀ z, rankOneProj (χ z) *ᵥ G z = G z) :
    let Γ₁ : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ :=
      Matrix.of fun p q => G p.1.1 p.2 * star (G q.1.1 q.2)
    formQ .d2 (thetaVal .d2) n₀ s₀ Ωz χ Γ₁ ≤
      HubbardPlane.latQbar δ n₀ s₀ (fun z => HubbardPlane.chiP (χ z)) G := by
  intro Γ₁
  have hPproj : ∀ z, HubbardTexture.IsProj (HubbardPlane.chiP (χ z)) ∧
      (HubbardPlane.chiP (χ z)).trace = 1 := fun z =>
    HubbardPlane.chiP_proj (unit_ip_of_sum_norm_sq (hχ z))
  let P : (Fin 2 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ := fun z => HubbardPlane.chiP (χ z)
  have hPsite : ∀ z, (if z ∈ Ωz then rankOneProj (χ z) else 0) = HubbardPlane.cutP Ωz P z := by
    intro z
    by_cases hz : z ∈ Ωz
    · rw [ite_eq_left hz, HubbardPlane.cutP_in P hz]; exact (chiP_eq_rankOneProj (χ z)).symm
    · rw [ite_eq_right hz, HubbardPlane.cutP_out P hz]
  have hshift : ∀ (k : Fin 2 → ℤ),
      (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + k)).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - k)).re) -
        HubbardPlane.theta0 / 4 *
          (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, HubbardPlane.formN (HubbardPlane.cutP Ωz P (x + k)) (G x) -
            ∑ x ∈ Ωz, HubbardPlane.formN (HubbardPlane.cutP Ωz P (x - k)) (G x)) ≤
      ∑' z : Fin 2 → ℤ, HubbardPlane.formXY δ (P z) (P (z + k)) (G (z + k) - G z) := by
    intro k
    have sN : HasSum (fun y => HubbardTexture.sq2 (G y)) (∑ y ∈ Ωz, HubbardTexture.sq2 (G y)) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by simp [hG0 y hy, HubbardTexture.sq2]
    have sN' : HasSum (fun x => HubbardTexture.sq2 (G (x + k))) (∑ y ∈ Ωz, HubbardTexture.sq2 (G y)) :=
      ((Equiv.addRight k).hasSum_iff (f := fun y => HubbardTexture.sq2 (G y))).mpr sN
    have sC : HasSum (fun y => (star (G y) ⬝ᵥ G (y + k)).re) (∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y + k)).re) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by simp [hG0 y hy]
    have sC' : HasSum (fun y => (star (G y) ⬝ᵥ G (y - k)).re) (∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y - k)).re) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by simp [hG0 y hy]
    have eC : ∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y - k)).re = ∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y + k)).re := by
      have h1 := ((Equiv.addRight k).hasSum_iff (f := fun y => (star (G y) ⬝ᵥ G (y - k)).re)).mpr sC'
      have e : (fun y => (star (G y) ⬝ᵥ G (y - k)).re) ∘ (Equiv.addRight k) =
          fun x => (star (G x) ⬝ᵥ G (x + k)).re := funext fun x => by
        simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
        exact dot_re_symm2 _ _
      rw [e] at h1; exact h1.unique sC
    have sB1 : HasSum (fun x => HubbardPlane.formN (HubbardPlane.cutP Ωz P (x + k)) (G x))
        (∑ x ∈ Ωz, HubbardPlane.formN (HubbardPlane.cutP Ωz P (x + k)) (G x)) :=
      hasSum_sum_of_ne_finset_zero fun x hx => by rw [hG0 x hx, HubbardPlane.formN_vec_zero]
    have sB2' : HasSum (fun y => HubbardPlane.formN (HubbardPlane.cutP Ωz P (y - k)) (G y))
        (∑ y ∈ Ωz, HubbardPlane.formN (HubbardPlane.cutP Ωz P (y - k)) (G y)) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by rw [hG0 y hy, HubbardPlane.formN_vec_zero]
    have sB2 : HasSum (fun x => HubbardPlane.formN (HubbardPlane.cutP Ωz P x) (G (x + k)))
        (∑ y ∈ Ωz, HubbardPlane.formN (HubbardPlane.cutP Ωz P (y - k)) (G y)) := by
      have h1 := ((Equiv.addRight k).hasSum_iff
        (f := fun y => HubbardPlane.formN (HubbardPlane.cutP Ωz P (y - k)) (G y))).mpr sB2'
      have e : (fun y => HubbardPlane.formN (HubbardPlane.cutP Ωz P (y - k)) (G y)) ∘ (Equiv.addRight k) =
          fun x => HubbardPlane.formN (HubbardPlane.cutP Ωz P x) (G (x + k)) := funext fun x => by
        simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
      rwa [e] at h1
    have hs := ((sN.add sN').sub (sC.mul_left 2)).sub ((((sN.add sN').sub sB2).sub sB1).mul_left
      (HubbardPlane.theta0 / 4))
    have hr : Summable fun z : Fin 2 → ℤ => HubbardPlane.formXY δ (P z) (P (z + k)) (G (z + k) - G z) := by
      classical
      refine summable_of_ne_finset_zero (s := Ωz ∪ Ωz.image fun y => y - k) fun z hz => ?_
      rw [Finset.mem_union, not_or, Finset.mem_image] at hz
      have h1 : G z = 0 := hG0 z hz.1
      have h2 : G (z + k) = 0 := hG0 _ fun h => hz.2 ⟨z + k, h, by abel⟩
      rw [h1, h2, sub_zero]; simp [HubbardPlane.formXY, HubbardPlane.sq2]
    have hterm : ∀ z : Fin 2 → ℤ,
        (HubbardTexture.sq2 (G z) + HubbardTexture.sq2 (G (z + k)) -
            2 * (star (G z) ⬝ᵥ G (z + k)).re) -
          HubbardPlane.theta0 / 4 *
            (HubbardTexture.sq2 (G z) + HubbardTexture.sq2 (G (z + k)) -
              HubbardPlane.formN (HubbardPlane.cutP Ωz P z) (G (z + k)) -
              HubbardPlane.formN (HubbardPlane.cutP Ωz P (z + k)) (G z)) ≤
        HubbardPlane.formXY δ (P z) (P (z + k)) (G (z + k) - G z) := by
      intro z
      have hsqeq : ∀ u : Fin 2 → ℂ, HubbardTexture.sq2 u = HubbardPlane.sq2 u := fun _ => rfl
      simp_rw [hsqeq]
      have esub : HubbardPlane.sq2 (G z) + HubbardPlane.sq2 (G (z + k)) -
          2 * (star (G z) ⬝ᵥ G (z + k)).re = HubbardPlane.sq2 (G (z + k) - G z) := by
        simp only [HubbardPlane.sq2, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.star_apply,
          Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [esub]
      have hGc' : ∀ w, P w *ᵥ G w = G w := fun w => by rw [show P w = rankOneProj (χ w) from chiP_eq_rankOneProj _]; exact hGc w
      by_cases hz : z ∈ Ωz <;> by_cases hzk : z + k ∈ Ωz
      · rw [HubbardPlane.cutP_in P hz, HubbardPlane.cutP_in P hzk]
        exact HubbardPlane.pair_both δ (hPproj z).1 (hPproj (z + k)).1 (hPproj z).2 (hPproj (z + k)).2
          (hGc' z) (hGc' (z + k))
      · rw [hG0 _ hzk, HubbardPlane.cutP_out P hzk, HubbardPlane.formN_vec_zero,
          HubbardPlane.formN_zero, zero_sub]
        have hsq0 : HubbardPlane.sq2 (0 : Fin 2 → ℂ) = 0 := by simp [HubbardPlane.sq2]
        have hsqn : HubbardPlane.sq2 (-G z) = HubbardPlane.sq2 (G z) := by simp [HubbardPlane.sq2]
        have hfxn : HubbardPlane.formXY δ (P z) (P (z + k)) (-G z) =
            HubbardPlane.formXY δ (P z) (P (z + k)) (G z) := by
          simp only [HubbardPlane.formXY, Matrix.mulVec_neg, HubbardPlane.sq2, Pi.neg_apply, norm_neg]
        rw [hsq0, hsqn, hfxn]
        have h1 := (HubbardPlane.pair_one hδ hδ1 (hPproj z).1 (hPproj (z + k)).1 (hPproj z).2 (hGc' z)).1
        linarith
      · rw [hG0 _ hz, HubbardPlane.cutP_out P hz, HubbardPlane.formN_vec_zero,
          HubbardPlane.formN_zero, sub_zero]
        have hsq0 : HubbardPlane.sq2 (0 : Fin 2 → ℂ) = 0 := by simp [HubbardPlane.sq2]
        rw [hsq0]
        have h1 := (HubbardPlane.pair_one hδ hδ1 (hPproj (z + k)).1 (hPproj z).1 (hPproj (z + k)).2
          (hGc' (z + k))).2
        linarith
      · rw [hG0 _ hz, hG0 _ hzk, sub_zero, HubbardPlane.formN_vec_zero, HubbardPlane.formN_vec_zero]
        simp [HubbardPlane.formXY, HubbardPlane.sq2]
    have hkey := hasSum_le hterm hs hr.hasSum
    rw [eC]; linarith
  have hm : momTrace (multiW .d2 n₀ s₀) Ωz Γ₁ =
      ∑ a : Fin 2, scaleAvg n₀ s₀ fun s =>
        (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + Pi.single a (s : ℤ))).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - Pi.single a (s : ℤ))).re) :=
    momTrace_multiW_rankOne .d2 n₀ s₀ Ωz G hG0
  have ht_raw := turnW_eq_M .d2 n₀ s₀ Ωz χ G Γ₁
    (fun x i j => Matrix.of_apply _ (x, i) (x, j))
    (fun z => HubbardPlane.signN (HubbardPlane.cutP Ωz P z))
    (fun z => by
      simp only [reduceCtorEq, ↓reduceIte]
      exact congrArg HubbardPlane.signN (hPsite z).symm)
  simp only [reduceCtorEq, ↓reduceIte] at ht_raw
  have ht : turnW .d2 n₀ s₀ Ωz χ Γ₁ =
      (1 / 4 : ℝ) *
        ∑ a : Fin 2, scaleAvg n₀ s₀ fun s =>
          (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ HubbardPlane.signN (HubbardPlane.cutP Ωz P (x + Pi.single a (s : ℤ))) *ᵥ G x).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ HubbardPlane.signN (HubbardPlane.cutP Ωz P (x - Pi.single a (s : ℤ))) *ᵥ G x).re) :=
    ht_raw
  unfold formQ
  change momTrace (multiW .d2 n₀ s₀) Ωz Γ₁ - thetaVal .d2 * turnW .d2 n₀ s₀ Ωz χ Γ₁ ≤ _
  rw [hm, ht]
  have hθeq : thetaVal .d2 = HubbardPlane.theta0 := rfl
  rw [hθeq]
  unfold HubbardPlane.latQbar
  rw [← mul_assoc]
  conv_lhs => rhs; rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hscale_sub : ∀ (φ ψ : ℕ → ℝ) (c : ℝ),
      scaleAvg n₀ s₀ φ - c * scaleAvg n₀ s₀ ψ = scaleAvg n₀ s₀ fun s => φ s - c * ψ s := by
    intro φ ψ c; unfold scaleAvg
    rw [mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hscale_sub]
  change HubbardPlane.scaleAvg n₀ s₀ _ ≤ HubbardPlane.scaleAvg n₀ s₀ _
  refine HubbardPlane.scaleAvg_mono n₀ s₀ fun s _ _ => ?_
  unfold HubbardPlane.latQ
  have hterm_eq :
      (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + Pi.single a (s : ℤ))).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - Pi.single a (s : ℤ))).re) -
        HubbardPlane.theta0 * (1 / 4) * ((1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ HubbardPlane.signN (HubbardPlane.cutP Ωz P (x + Pi.single a (s : ℤ))) *ᵥ G x).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ HubbardPlane.signN (HubbardPlane.cutP Ωz P (x - Pi.single a (s : ℤ))) *ᵥ G x).re)) =
      (1 / (s : ℝ) ^ 2) *
        ((2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + HubbardPlane.stepZ s a)).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - HubbardPlane.stepZ s a)).re) -
          HubbardPlane.theta0 / 4 *
            (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
              ∑ x ∈ Ωz, HubbardPlane.formN (HubbardPlane.cutP Ωz P (x + HubbardPlane.stepZ s a)) (G x) -
              ∑ x ∈ Ωz, HubbardPlane.formN (HubbardPlane.cutP Ωz P (x - HubbardPlane.stepZ s a)) (G x))) := by
    unfold HubbardPlane.formN HubbardPlane.stepZ; ring
  rw [hterm_eq]
  exact mul_le_mul_of_nonneg_left (hshift (HubbardPlane.stepZ s a)) (by positivity)

/-- **3D rank-one comparison (`formQ = latQbar`):**
Exact equality at `θ = 0.347`. -/
private lemma formQ_rankOne_eq_d3 (n₀ s₀ : ℕ) (Ωz : Finset (Fin 3 → ℤ))
    (χ : (Fin 3 → ℤ) → Fin 2 → ℂ) (hχ : ∀ z, ∑ i : Fin 2, ‖χ z i‖ ^ 2 = 1)
    (G : (Fin 3 → ℤ) → Fin 2 → ℂ) (hG0 : ∀ z, z ∉ Ωz → G z = 0)
    (hGc : ∀ z, rankOneProj (χ z) *ᵥ G z = G z) :
    let Γ₁ : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ :=
      Matrix.of fun p q => G p.1.1 p.2 * star (G q.1.1 q.2)
    let Psite : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun z => if z ∈ Ωz then rankOneProj (χ z) else 0
    formQ .d3 (thetaVal .d3) n₀ s₀ Ωz χ Γ₁ =
      HubbardTexture.latQbar n₀ s₀ Psite G := by
  intro Γ₁ Psite
  have hPproj : ∀ z, HubbardTexture.IsProj (Psite z) := by
    intro z; dsimp only [Psite]
    by_cases hz : z ∈ Ωz
    · rw [ite_eq_left hz, ← chiP_eq_rankOneProj]
      exact (HubbardPlane.chiP_proj (unit_ip_of_sum_norm_sq (hχ z))).1
    · rw [ite_eq_right hz]; exact ⟨by simp, by simp⟩
  have hPG : ∀ z, Psite z *ᵥ G z = G z := by
    intro z; dsimp only [Psite]
    by_cases hz : z ∈ Ωz
    · rw [ite_eq_left hz]; exact hGc z
    · rw [ite_eq_right hz, hG0 z hz, Matrix.zero_mulVec]
  have hdot_proj : ∀ (z : Fin 3 → ℤ) (v : Fin 2 → ℂ),
      (star v ⬝ᵥ Psite z *ᵥ v).re = HubbardTexture.sq2 (Psite z *ᵥ v) := by
    intro z v
    have h1 : Psite z *ᵥ (Psite z *ᵥ v) = Psite z *ᵥ v := by
      rw [Matrix.mulVec_mulVec, (hPproj z).2]
    have h2 : star v ⬝ᵥ Psite z *ᵥ (Psite z *ᵥ v) = star (Psite z *ᵥ v) ⬝ᵥ (Psite z *ᵥ v) := by
      rw [Matrix.star_mulVec, (hPproj z).1, Matrix.dotProduct_mulVec]
    calc (star v ⬝ᵥ Psite z *ᵥ v).re
        = (star v ⬝ᵥ Psite z *ᵥ (Psite z *ᵥ v)).re := by rw [h1]
      _ = (star (Psite z *ᵥ v) ⬝ᵥ (Psite z *ᵥ v)).re := by rw [h2]
      _ = HubbardTexture.sq2 (Psite z *ᵥ v) := by
          simp only [dotProduct, Pi.star_apply, HubbardTexture.sq2, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hshift : ∀ (k : Fin 3 → ℤ),
      (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + k)).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - k)).re) -
        HubbardTexture.theta0 / 2 *
          (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x + k) *ᵥ G x).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x - k) *ᵥ G x).re) =
      (1 / 2) * ∑' z : Fin 3 → ℤ,
        (HubbardTexture.formP (Psite z) (G (z + k) - G z) +
          HubbardTexture.formP (Psite (z + k)) (G (z + k) - G z)) := by
    intro k
    have sN : HasSum (fun y => HubbardTexture.sq2 (G y)) (∑ y ∈ Ωz, HubbardTexture.sq2 (G y)) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by simp [hG0 y hy, HubbardTexture.sq2]
    have sN' : HasSum (fun x => HubbardTexture.sq2 (G (x + k))) (∑ y ∈ Ωz, HubbardTexture.sq2 (G y)) :=
      ((Equiv.addRight k).hasSum_iff (f := fun y => HubbardTexture.sq2 (G y))).mpr sN
    have sC : HasSum (fun y => (star (G y) ⬝ᵥ G (y + k)).re) (∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y + k)).re) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by simp [hG0 y hy]
    have sC' : HasSum (fun y => (star (G y) ⬝ᵥ G (y - k)).re) (∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y - k)).re) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by simp [hG0 y hy]
    have eC : ∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y - k)).re = ∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y + k)).re := by
      have h1 := ((Equiv.addRight k).hasSum_iff (f := fun y => (star (G y) ⬝ᵥ G (y - k)).re)).mpr sC'
      have e : (fun y => (star (G y) ⬝ᵥ G (y - k)).re) ∘ (Equiv.addRight k) =
          fun x => (star (G x) ⬝ᵥ G (x + k)).re := funext fun x => by
        simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
        exact dot_re_symm2 _ _
      rw [e] at h1; exact h1.unique sC
    have sB1 : HasSum (fun x => HubbardTexture.sq2 (Psite (x + k) *ᵥ G x))
        (∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x + k) *ᵥ G x).re) := by
      simp_rw [hdot_proj]
      exact hasSum_sum_of_ne_finset_zero fun x hx => by simp [hG0 x hx, HubbardTexture.sq2]
    have sB2' : HasSum (fun y => HubbardTexture.sq2 (Psite (y - k) *ᵥ G y))
        (∑ y ∈ Ωz, (star (G y) ⬝ᵥ Psite (y - k) *ᵥ G y).re) := by
      simp_rw [hdot_proj]
      exact hasSum_sum_of_ne_finset_zero fun y hy => by simp [hG0 y hy, HubbardTexture.sq2]
    have sB2 : HasSum (fun x => HubbardTexture.sq2 (Psite x *ᵥ G (x + k)))
        (∑ y ∈ Ωz, (star (G y) ⬝ᵥ Psite (y - k) *ᵥ G y).re) := by
      have h1 := ((Equiv.addRight k).hasSum_iff
        (f := fun y => HubbardTexture.sq2 (Psite (y - k) *ᵥ G y))).mpr sB2'
      have e : (fun y => HubbardTexture.sq2 (Psite (y - k) *ᵥ G y)) ∘ (Equiv.addRight k) =
          fun x => HubbardTexture.sq2 (Psite x *ᵥ G (x + k)) := funext fun x => by
        simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
      rwa [e] at h1
    have hsqsub : ∀ u v : Fin 2 → ℂ,
        HubbardTexture.sq2 (u - v) = HubbardTexture.sq2 u + HubbardTexture.sq2 v - 2 * (star v ⬝ᵥ u).re := by
      intro u v
      simp only [HubbardTexture.sq2, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.star_apply,
        Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hpt : ∀ z : Fin 3 → ℤ,
        HubbardTexture.formP (Psite z) (G (z + k) - G z) +
          HubbardTexture.formP (Psite (z + k)) (G (z + k) - G z) =
        (2 - HubbardTexture.theta0) * (HubbardTexture.sq2 (G z) + HubbardTexture.sq2 (G (z + k))) -
          4 * (star (G z) ⬝ᵥ G (z + k)).re +
          HubbardTexture.theta0 * (HubbardTexture.sq2 (Psite z *ᵥ G (z + k)) +
            HubbardTexture.sq2 (Psite (z + k) *ᵥ G z)) := by
      intro z
      unfold HubbardTexture.formP
      have h1 : HubbardTexture.sq2 (Psite z *ᵥ (G (z + k) - G z)) =
          HubbardTexture.sq2 (Psite z *ᵥ G (z + k)) + HubbardTexture.sq2 (G z) -
            2 * (star (G z) ⬝ᵥ G (z + k)).re := by
        rw [Matrix.mulVec_sub, hPG z, hsqsub]
        have hd : star (G z) ⬝ᵥ Psite z *ᵥ G (z + k) = star (G z) ⬝ᵥ G (z + k) := by
          rw [Matrix.dotProduct_mulVec, ← (hPproj z).1, ← Matrix.star_mulVec, hPG z]
        rw [hd]
      have h2 : HubbardTexture.sq2 (Psite (z + k) *ᵥ (G (z + k) - G z)) =
          HubbardTexture.sq2 (G (z + k)) + HubbardTexture.sq2 (Psite (z + k) *ᵥ G z) -
            2 * (star (G z) ⬝ᵥ G (z + k)).re := by
        rw [Matrix.mulVec_sub, hPG (z + k), hsqsub]
        have hd : (star (Psite (z + k) *ᵥ G z) ⬝ᵥ G (z + k)).re = (star (G z) ⬝ᵥ G (z + k)).re := by
          rw [Matrix.star_mulVec, (hPproj (z + k)).1, ← Matrix.dotProduct_mulVec, hPG (z + k)]
        rw [hd]
      have hα : HubbardTexture.alpha0 = 1 - HubbardTexture.theta0 := by
        norm_num [HubbardTexture.alpha0, HubbardTexture.theta0]
      rw [hsqsub, h1, h2, hα]; ring
    have hsum_all := ((((sN.add sN').mul_left (2 - HubbardTexture.theta0)).sub
      (sC.mul_left 4)).add ((sB2.add sB1).mul_left HubbardTexture.theta0))
    have htsum : ∑' z : Fin 3 → ℤ,
        (HubbardTexture.formP (Psite z) (G (z + k) - G z) +
          HubbardTexture.formP (Psite (z + k)) (G (z + k) - G z)) =
        (2 - HubbardTexture.theta0) * (∑ x ∈ Ωz, HubbardTexture.sq2 (G x) +
          ∑ x ∈ Ωz, HubbardTexture.sq2 (G x)) -
          4 * ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + k)).re +
          HubbardTexture.theta0 * (∑ y ∈ Ωz, (star (G y) ⬝ᵥ Psite (y - k) *ᵥ G y).re +
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x + k) *ᵥ G x).re) := by
      simp_rw [hpt]; exact hsum_all.tsum_eq
    rw [htsum, eC]; ring
  have hm : momTrace (multiW .d3 n₀ s₀) Ωz Γ₁ =
      ∑ a : Fin 3, scaleAvg n₀ s₀ fun s =>
        (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + Pi.single a (s : ℤ))).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - Pi.single a (s : ℤ))).re) :=
    momTrace_multiW_rankOne .d3 n₀ s₀ Ωz G hG0
  have ht_raw := turnW_eq_M .d3 n₀ s₀ Ωz χ G Γ₁
    (fun x i j => Matrix.of_apply _ (x, i) (x, j))
    Psite (fun _ => by simp only [↓reduceIte]; rfl)
  simp only [↓reduceIte] at ht_raw
  have ht : turnW .d3 n₀ s₀ Ωz χ Γ₁ =
      (1 / 2 : ℝ) *
        ∑ a : Fin 3, scaleAvg n₀ s₀ fun s =>
          (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x + Pi.single a (s : ℤ)) *ᵥ G x).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x - Pi.single a (s : ℤ)) *ᵥ G x).re) :=
    ht_raw
  unfold formQ
  change momTrace (multiW .d3 n₀ s₀) Ωz Γ₁ - thetaVal .d3 * turnW .d3 n₀ s₀ Ωz χ Γ₁ = _
  rw [hm, ht]
  have hθeq : thetaVal .d3 = HubbardTexture.theta0 := rfl
  rw [hθeq]
  unfold HubbardTexture.latQbar
  rw [← mul_assoc]
  conv_lhs => rhs; rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hscale_sub : ∀ (φ ψ : ℕ → ℝ) (c : ℝ),
      scaleAvg n₀ s₀ φ - c * scaleAvg n₀ s₀ ψ = scaleAvg n₀ s₀ fun s => φ s - c * ψ s := by
    intro φ ψ c; unfold scaleAvg
    rw [mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hscale_sub]
  refine congrArg (scaleAvg n₀ s₀) (funext fun s => ?_)
  unfold HubbardTexture.latQ HubbardTexture.stepZ
  have hsh := hshift (Pi.single a (s : ℤ))
  calc (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + Pi.single a (s : ℤ))).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - Pi.single a (s : ℤ))).re) -
        HubbardTexture.theta0 * (1 / 2) * ((1 / (s : ℝ) ^ 2) *
          (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x + Pi.single a (s : ℤ)) *ᵥ G x).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x - Pi.single a (s : ℤ)) *ᵥ G x).re))
      = (1 / (s : ℝ) ^ 2) * ((2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + Pi.single a (s : ℤ))).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - Pi.single a (s : ℤ))).re) -
          HubbardTexture.theta0 / 2 * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x + Pi.single a (s : ℤ)) *ᵥ G x).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x - Pi.single a (s : ℤ)) *ᵥ G x).re)) := by ring
    _ = (1 / (s : ℝ) ^ 2) * ((1 / 2) * ∑' z : Fin 3 → ℤ,
          (HubbardTexture.formP (Psite z) (G (z + Pi.single a (s : ℤ)) - G z) +
            HubbardTexture.formP (Psite (z + Pi.single a (s : ℤ))) (G (z + Pi.single a (s : ℤ)) - G z))) := by
        rw [hsh]
    _ = _ := by ring

private lemma formQ_sum_mat {ι : Type*} (s : Finset ι) (d : Dim) (θ : ℝ) (n₀ s₀ : ℕ)
    (Ωz : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Q : ι → Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ) :
    formQ d θ n₀ s₀ Ωz χ (∑ k ∈ s, Q k) = ∑ k ∈ s, formQ d θ n₀ s₀ Ωz χ (Q k) := by
  have hm : momTrace (multiW d n₀ s₀) Ωz (∑ k ∈ s, Q k) =
      ∑ k ∈ s, momTrace (multiW d n₀ s₀) Ωz (Q k) := by
    have hcont : Continuous (multiW d n₀ s₀) := by
      unfold multiW scaleAvg
      refine continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_finsetSum _ fun s _ =>
          (((UnitAddTorus.mFourier _).continuous.sub continuous_const).norm.pow 2).div_const _))
    have hint : ∀ k : ι, Integrable (fun p : TorMom d.toNat => multiW d n₀ s₀ p *
        (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Q k (x, i) (y, i)).re) := by
      intro k
      refine (hcont.mul (Complex.continuous_re.comp ?_)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
        continuous_finsetSum _ fun i _ => (UnitAddTorus.mFourier _).continuous.mul continuous_const
    unfold momTrace
    have hpt : ∀ p : TorMom d.toNat,
        multiW d n₀ s₀ p * (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (∑ k ∈ s, Q k) (x, i) (y, i)).re =
        ∑ k ∈ s, multiW d n₀ s₀ p * (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Q k (x, i) (y, i)).re := by
      intro p
      simp only [Matrix.sum_apply, Finset.mul_sum]
      have hswap : (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2, ∑ k ∈ s,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Q k (x, i) (y, i)) =
          ∑ k ∈ s, ∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Q k (x, i) (y, i) := by
        calc _ = ∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ k ∈ s, ∑ i : Fin 2, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x : ↥Ωz, ∑ k ∈ s, ∑ y : ↥Ωz, ∑ i : Fin 2, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap, Complex.re_sum, Finset.mul_sum]
    simp_rw [hpt]
    exact integral_finsetSum s fun k _ => hint k
  have hw : turnW d n₀ s₀ Ωz χ (∑ k ∈ s, Q k) = ∑ k ∈ s, turnW d n₀ s₀ Ωz χ (Q k) := by
    let Msite (z : Fin d.toNat → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
      if d = .d3 then (if z ∈ Ωz then rankOneProj (χ z) else 0)
      else HubbardPlane.signN (if z ∈ Ωz then rankOneProj (χ z) else 0)
    let term (a : Fin d.toNat) (r : ℕ) (x : ↥Ωz) (M : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ) : ℝ :=
      (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Msite (x.1 + Pi.single a (r : ℤ)) - Msite (x.1 - Pi.single a (r : ℤ))) *
        Matrix.of fun i j => M (x, i) (x, j)).trace.re
    have hinner : ∀ a r x, term a r x (∑ k ∈ s, Q k) = ∑ k ∈ s, term a r x (Q k) := by
      intro a r x; dsimp only [term]
      have hM : (Matrix.of fun i j : Fin 2 => (∑ k ∈ s, Q k) (x, i) (x, j)) =
          ∑ k ∈ s, Matrix.of fun i j : Fin 2 => Q k (x, i) (x, j) := by
        ext i j; simp [Matrix.sum_apply]
      rw [hM, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    have hturn : ∀ M, turnW d n₀ s₀ Ωz χ M =
        (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) *
          ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun r => (1 / (r : ℝ) ^ 2) * ∑ x : ↥Ωz, term a r x M :=
      fun _ => rfl
    rw [hturn]; simp_rw [hturn, hinner]
    unfold scaleAvg
    simp_rw [Finset.mul_sum]
    have hcomm : ∀ (a : Fin d.toNat) (i : ℕ) (r : ℕ),
        ∑ x : ↥Ωz, ∑ k ∈ s,
          (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) *
            ((1 / (n₀ : ℝ)) * ((1 / ((2 : ℝ) ^ i * (s₀ : ℝ))) * ((1 / (r : ℝ) ^ 2) * term a r x (Q k)))) =
        ∑ k ∈ s, ∑ x : ↥Ωz,
          (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) *
            ((1 / (n₀ : ℝ)) * ((1 / ((2 : ℝ) ^ i * (s₀ : ℝ))) * ((1 / (r : ℝ) ^ 2) * term a r x (Q k)))) :=
      fun _ _ _ => Finset.sum_comm
    calc _ = ∑ a : Fin d.toNat, ∑ i ∈ Finset.range n₀, ∑ r ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
              ∑ x : ↥Ωz, ∑ k ∈ s,
                (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) *
                  ((1 / (n₀ : ℝ)) * ((1 / ((2 : ℝ) ^ i * (s₀ : ℝ))) * ((1 / (r : ℝ) ^ 2) * term a r x (Q k)))) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ a : Fin d.toNat, ∑ i ∈ Finset.range n₀, ∑ r ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
              ∑ k ∈ s, ∑ x : ↥Ωz, _ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun r _ => hcomm a i r
      _ = ∑ a : Fin d.toNat, ∑ i ∈ Finset.range n₀, ∑ k ∈ s,
              ∑ r ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), ∑ x : ↥Ωz, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin d.toNat, ∑ k ∈ s, ∑ i ∈ Finset.range n₀,
              ∑ r ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), ∑ x : ↥Ωz, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k ∈ s, ∑ a : Fin d.toNat, ∑ i ∈ Finset.range n₀,
              ∑ r ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), ∑ x : ↥Ωz, _ := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
  unfold formQ
  rw [hm, hw, Finset.mul_sum, ← Finset.sum_sub_distrib]

lemma formQ_smul_real (d : Dim) (θ : ℝ) (n₀ s₀ : ℕ) (Ωz : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ) (r : ℝ)
    (Q : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ) :
    formQ d θ n₀ s₀ Ωz χ ((r : ℂ) • Q) = r * formQ d θ n₀ s₀ Ωz χ Q := by
  have hm : momTrace (multiW d n₀ s₀) Ωz ((r : ℂ) • Q) = r * momTrace (multiW d n₀ s₀) Ωz Q := by
    unfold momTrace
    have hpt : ∀ p : TorMom d.toNat,
        multiW d n₀ s₀ p * (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * ((r : ℂ) • Q) (x, i) (y, i)).re =
        r * (multiW d n₀ s₀ p * (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Q (x, i) (y, i)).re) := by
      intro p
      have h1 : (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * ((r : ℂ) • Q) (x, i) (y, i)) =
          (r : ℂ) * ∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Q (x, i) (y, i) := by
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, Complex.re_ofReal_mul]; ring
    simp_rw [hpt, integral_const_mul]
  have hw : turnW d n₀ s₀ Ωz χ ((r : ℂ) • Q) = r * turnW d n₀ s₀ Ωz χ Q := by
    let Msite (z : Fin d.toNat → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
      if d = .d3 then (if z ∈ Ωz then rankOneProj (χ z) else 0)
      else HubbardPlane.signN (if z ∈ Ωz then rankOneProj (χ z) else 0)
    let term (a : Fin d.toNat) (s : ℕ) (x : ↥Ωz) (M : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ) : ℝ :=
      (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Msite (x.1 + Pi.single a (s : ℤ)) - Msite (x.1 - Pi.single a (s : ℤ))) *
        Matrix.of fun i j => M (x, i) (x, j)).trace.re
    have hinner : ∀ a s x, term a s x ((r : ℂ) • Q) = r * term a s x Q := by
      intro a s x; dsimp only [term]
      have hM : (Matrix.of fun i j : Fin 2 => ((r : ℂ) • Q) (x, i) (x, j)) =
          (r : ℂ) • Matrix.of fun i j : Fin 2 => Q (x, i) (x, j) := by
        ext i j; simp [Matrix.smul_apply]
      rw [hM, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hturn : ∀ M, turnW d n₀ s₀ Ωz χ M =
        (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) *
          ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun s => (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz, term a s x M :=
      fun _ => rfl
    rw [hturn, hturn]; simp_rw [hinner]
    have hscale_r : ∀ a : Fin d.toNat,
        scaleAvg n₀ s₀ (fun s => (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz, r * term a s x Q) =
        r * scaleAvg n₀ s₀ (fun s => (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz, term a s x Q) := by
      intro a; unfold scaleAvg
      have h1 : ∀ s : ℕ, (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz, r * term a s x Q =
          r * ((1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz, term a s x Q) := fun s => by
        rw [← Finset.mul_sum]; ring
      have h2 : ∀ i : ℕ, (1 / ((2 : ℝ) ^ i * (s₀ : ℝ))) *
          ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
            r * ((1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz, term a s x Q) =
          r * ((1 / ((2 : ℝ) ^ i * (s₀ : ℝ))) *
            ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
              (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz, term a s x Q) := fun i => by
        rw [← Finset.mul_sum]; ring
      simp_rw [h1, h2, ← Finset.mul_sum]; ring
    simp_rw [hscale_r, ← Finset.mul_sum]
    ring
  unfold formQ; rw [hm, hw]; ring

/-- 2D IMS localization bound (reproducing the private `HubbardPlane.window_ims` using public `formXY` lemmas). -/
lemma window_ims_2d {L : ℕ} [NeZero L] (δ : ℝ) {n : ℕ}
    (χ F : HubbardPlane.T2 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1)
    (z : Fin n → HubbardPlane.T2 L → ℝ) {k : ℝ}
    (hz : ∀ x, ∑ α, z α x ^ 2 = 1)
    (hk : ∀ x a, ∑ α, (z α (x + Pi.single a (1 : ZMod L)) - z α x) ^ 2 ≤ k)
    (a : Fin 2) (s : ℕ) (hs : 1 ≤ s) :
    ∑ α, HubbardPlane.torQ δ χ (fun x => (z α x : ℂ) • F x) a s ≤
      HubbardPlane.torQ δ χ F a s + k * ∑ x, HubbardTexture.sq2 (F x) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hst : ∀ x : HubbardPlane.T2 L,
      ∑ α, (z α (x + Pi.single a (s : ZMod L)) - z α x) ^ 2 ≤ (s : ℝ) ^ 2 * k := by
    intro x
    have hstep : ∀ i : ℕ, (x + Pi.single a ((i + 1 : ℕ) : ZMod L) : HubbardPlane.T2 L) =
        x + Pi.single a (i : ZMod L) + Pi.single a 1 := fun i => by
      rw [add_assoc, ← Pi.single_add]; push_cast; rfl
    have h1 : ∀ α, (z α (x + Pi.single a (s : ZMod L)) - z α x) ^ 2 ≤
        s * ∑ i ∈ Finset.range s, (z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) -
          z α (x + Pi.single a (i : ZMod L))) ^ 2 := by
      intro α
      have h2 : z α (x + Pi.single a (s : ZMod L)) - z α x =
          ∑ i ∈ Finset.range s, (z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) -
            z α (x + Pi.single a (i : ZMod L))) := by
        have h3 := Finset.sum_range_sub (fun i : ℕ => z α (x + Pi.single a (i : ZMod L))) s
        simp only [hstep] at h3; rw [h3]; simp
      rw [h2]
      have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.range s)
        (f := fun i : ℕ => z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) -
          z α (x + Pi.single a (i : ZMod L)))
      rwa [Finset.card_range] at h4
    refine (Finset.sum_le_sum fun α _ => h1 α).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h5 : ∑ i ∈ Finset.range s, ∑ α, (z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) -
        z α (x + Pi.single a (i : ZMod L))) ^ 2 ≤ s * k := by
      refine (Finset.sum_le_sum fun i _ => hk _ a).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc _ ≤ (s : ℝ) * (s * k) := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg s)
      _ = _ := by ring
  have hxy_ims : ∀ (χ₁ χ₂ : Fin 2 → ℂ), ip χ₁ χ₁ = 1 → ip χ₂ χ₂ = 1 →
      ∀ (z' z : Fin n → ℝ), ∑ α, z' α ^ 2 = 1 → ∑ α, z α ^ 2 = 1 →
      ∀ {d' : ℝ}, ∑ α, (z' α - z α) ^ 2 ≤ d' → ∀ (u' u : Fin 2 → ℂ),
      ∑ α, HubbardPlane.formXY δ (HubbardPlane.chiP χ₁) (HubbardPlane.chiP χ₂)
        ((z' α : ℂ) • u' - (z α : ℂ) • u) ≤
        HubbardPlane.formXY δ (HubbardPlane.chiP χ₁) (HubbardPlane.chiP χ₂) (u' - u) +
          d' / 2 * (HubbardPlane.sq2 u' + HubbardPlane.sq2 u) := by
    intro χ₁ χ₂ h1 h2 z' z hz' hz d' hd u' u
    set q := HubbardPlane.formXY δ (HubbardPlane.chiP χ₁) (HubbardPlane.chiP χ₂)
    set B := (q (u' + u) - q (u' - u)) / 4 with hB_def
    have hpar := HubbardPlane.formXY_parallelogram δ (HubbardPlane.chiP χ₁) (HubbardPlane.chiP χ₂) u' u
    have hb_sub := HubbardPlane.formXY_bounds δ h1 h2 (u' - u)
    have hb_u' := HubbardPlane.formXY_bounds δ h1 h2 u'
    have hb_u := HubbardPlane.formXY_bounds δ h1 h2 u
    have hq_nn : 0 ≤ q (u' - u) :=
      (mul_nonneg (by norm_num [HubbardPlane.alpha0]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hb_sub.1
    have hB : B ≤ (HubbardPlane.sq2 u' + HubbardPlane.sq2 u) / 2 := by
      rw [hB_def]; linarith [hb_u'.2, hb_u.2]
    have hrc : ∀ (r' r : ℝ), q ((r' : ℂ) • u' - (r : ℂ) • u) =
        r' ^ 2 * q u' + r ^ 2 * q u - 2 * r' * r * B := by
      intro r' r
      have hsq : ∀ (a b : ℝ) (v' v : Fin 2 → ℂ),
          HubbardPlane.sq2 ((a : ℂ) • v' - (b : ℂ) • v) =
            a ^ 2 * HubbardPlane.sq2 v' + b ^ 2 * HubbardPlane.sq2 v -
              2 * a * b * ((HubbardPlane.sq2 (v' + v) - HubbardPlane.sq2 (v' - v)) / 4) := by
        intro a b v' v
        simp only [HubbardPlane.sq2, Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      dsimp only [B, q]; unfold HubbardPlane.formXY
      split_ifs
      · simp_rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_add]
        rw [hsq r' r u' u, hsq r' r _ _, hsq r' r _ _]
        ring
      · exact hsq r' r u' u
    have hcomb : ∑ α, q ((z' α : ℂ) • u' - (z α : ℂ) • u) =
        q (u' - u) + B * ∑ α, (z' α - z α) ^ 2 := by
      simp_rw [hrc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hz', hz,
        one_mul]
      have h3 : ∑ α, (z' α - z α) ^ 2 = 2 - 2 * ∑ α, z' α * z α := by
        have h4 : ∑ α, (z' α - z α) ^ 2 = ∑ α, (z' α ^ 2 + z α ^ 2 - 2 * (z' α * z α)) :=
          Finset.sum_congr rfl fun α _ => by ring
        rw [h4, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hz', hz]; ring
      have h5 : (∑ α, 2 * z' α * z α) * B = 2 * B * ∑ α, z' α * z α := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring
      rw [h5, h3, hB_def]; linarith
    rw [hcomb]
    have hsnn : 0 ≤ ∑ α, (z' α - z α) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hqnn : 0 ≤ (HubbardPlane.sq2 u' + HubbardPlane.sq2 u) / 2 := by
      have : 0 ≤ HubbardPlane.sq2 u' := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have : 0 ≤ HubbardPlane.sq2 u := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hstep1 := mul_le_mul_of_nonneg_right hB hsnn
    have hstep2 := mul_le_mul_of_nonneg_left hd hqnn
    linarith
  unfold HubbardPlane.torQ
  generalize (Pi.single a (s : ZMod L) : HubbardPlane.T2 L) = S at hst ⊢
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∑ x, ∑ α, HubbardPlane.formXY δ (HubbardPlane.chiP (χ x)) (HubbardPlane.chiP (χ (x + S)))
        ((z α (x + S) : ℂ) • F (x + S) - (z α x : ℂ) • F x) ≤
      ∑ x, HubbardPlane.formXY δ (HubbardPlane.chiP (χ x)) (HubbardPlane.chiP (χ (x + S))) (F (x + S) - F x) +
        (s : ℝ) ^ 2 * k * ∑ x, HubbardPlane.sq2 (F x) := by
    have h3 : ∑ x, HubbardPlane.sq2 (F (x + S)) = ∑ x, HubbardPlane.sq2 (F x) :=
      Equiv.sum_comp (Equiv.addRight S) (fun x => HubbardPlane.sq2 (F x))
    have h4 : (s : ℝ) ^ 2 * k * ∑ x, HubbardPlane.sq2 (F x) =
        ∑ x, (s : ℝ) ^ 2 * k / 2 * (HubbardPlane.sq2 (F (x + S)) + HubbardPlane.sq2 (F x)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, h3]; ring
    rw [h4, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ =>
      hxy_ims _ _ (hχ x) (hχ (x + S)) (fun α => z α (x + S)) (fun α => z α x)
        (hz (x + S)) (hz x) (hst x) (F (x + S)) (F x)
  have hsq_eq : ∑ x, HubbardTexture.sq2 (F x) = ∑ x, HubbardPlane.sq2 (F x) := rfl
  rw [hsq_eq]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  rw [mul_add]; congr 1
  rw [← mul_assoc, ← mul_assoc, one_div_mul_cancel (pow_ne_zero 2 hs0.ne'), one_mul]

/-- Lifting a `windowBox` around `center` into `ℤ^d` is injective when `side < L / 2`,
and its elements lie in `[-M, M]^d` where `M = ⌊side / 2⌋₊ + 1`. -/
lemma liftTorusBox_props (d : Dim) {L : ℕ} [NeZero L] {ε side : ℝ}
    (hε : 0 < ε) (hside0 : 0 < side) (hsideL : side < (L : ℝ) / 2)
    (center : Site d.toNat L) (Ω : Finset (Site d.toNat L)) :
    let Qi := windowBox d L (1 / ε) (side * ε) center
    let Ωz := liftTorusBox d L center (Ω ∩ Qi)
    let M : ℕ := ⌊side / 2⌋₊ + 1
    (∀ v ∈ Ωz, ∀ j : Fin d.toNat, -(M : ℤ) ≤ v j ∧ v j < (M : ℤ)) ∧
    (∀ y ∈ Ω ∩ Qi, (fun j => torusCoord (y j - center j)) ∈ Ωz) ∧
    (∀ v ∈ Ωz, (fun j => center j + (v j : ZMod L)) ∈ Ω ∩ Qi) ∧
    (∀ v ∈ Ωz, ∀ j : Fin d.toNat, torusCoord ((center j + (v j : ZMod L)) - center j) = v j) ∧
    (∀ v₁ ∈ Ωz, ∀ v₂ ∈ Ωz,
      (fun j => center j + (v₁ j : ZMod L)) = (fun j => center j + (v₂ j : ZMod L)) → v₁ = v₂) ∧
    (Ωz.card = (Ω ∩ Qi).card) := by
  intro Qi Ωz M
  have hside_simp : side * ε * (1 / ε) / 2 = side / 2 := by field_simp
  have hM_gt : side / 2 < (M : ℝ) := by dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (side / 2)
  have h2ML : 2 * (M : ℤ) ≤ (L : ℤ) + 1 := by
    have h1 : (⌊side / 2⌋₊ : ℝ) ≤ side / 2 := Nat.floor_le (by positivity)
    have h2 : 2 * (⌊side / 2⌋₊ : ℝ) < (L : ℝ) / 2 := by linarith
    have h3 : 2 * ⌊side / 2⌋₊ < L := by
      have : (2 * ⌊side / 2⌋₊ : ℝ) < (L : ℝ) := by linarith
      exact_mod_cast this
    dsimp only [M]; omega
  have hbound : ∀ v ∈ Ωz, ∀ j : Fin d.toNat, -(M : ℤ) ≤ v j ∧ v j < (M : ℤ) ∧
      2 * |v j| < (L : ℤ) := by
    intro v hv j
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hyQ : y ∈ Qi := (Finset.mem_inter.mp hy).2
    have hle : |(torusCoord (y j - center j) : ℝ)| ≤ side / 2 := by
      have h := (Finset.mem_filter.mp hyQ).2 j
      rwa [hside_simp] at h
    have hltM : |(torusCoord (y j - center j) : ℝ)| < (M : ℝ) := lt_of_le_of_lt hle hM_gt
    have hltL : 2 * |(torusCoord (y j - center j) : ℝ)| < (L : ℝ) := by linarith
    have habsM : |torusCoord (y j - center j)| < (M : ℤ) := by exact_mod_cast hltM
    have habsL : 2 * |torusCoord (y j - center j)| < (L : ℤ) := by exact_mod_cast hltL
    rw [abs_lt] at habsM
    exact ⟨habsM.1.le, habsM.2, habsL⟩
  have hback : ∀ v ∈ Ωz, (fun j => center j + (v j : ZMod L)) ∈ Ω ∩ Qi := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have heq : (fun j => center j + ((torusCoord (y j - center j) : ℤ) : ZMod L)) = y := by
      funext j; rw [torusCoord_eq_cast, add_sub_cancel]
    rwa [heq]
  have htc : ∀ v ∈ Ωz, ∀ j : Fin d.toNat,
      torusCoord ((center j + (v j : ZMod L)) - center j) = v j := by
    intro v hv j
    rw [add_sub_cancel_left]
    have hL := (hbound v hv j).2.2
    have h1 : -(L : ℤ) < 2 * v j := by
      have := neg_abs_le (v j); linarith
    have h2 : 2 * v j ≤ (L : ℤ) := by
      have := le_abs_self (v j); linarith
    exact torusCoord_val_int (v j) h1 h2
  have hinj : ∀ v₁ ∈ Ωz, ∀ v₂ ∈ Ωz,
      (fun j => center j + (v₁ j : ZMod L)) = (fun j => center j + (v₂ j : ZMod L)) → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ heq
    funext j
    rw [← htc v₁ hv₁ j, ← htc v₂ hv₂ j]
    exact congrArg (fun x : Site d.toNat L => torusCoord (x j - center j)) heq
  have hcard : Ωz.card = (Ω ∩ Qi).card := by
    unfold Ωz liftTorusBox
    refine Finset.card_image_of_injOn ?_
    intro y₁ hy₁ y₂ hy₂ heq
    funext j
    have hj := congrFun heq j
    have h1 := congrArg (fun z : ℤ => (z : ZMod L)) hj
    rw [torusCoord_eq_cast, torusCoord_eq_cast] at h1
    exact sub_left_inj.mp h1
  exact ⟨fun v hv j => ⟨(hbound v hv j).1, (hbound v hv j).2.1⟩,
    fun y hy => Finset.mem_image.mpr ⟨y, hy, rfl⟩, hback, htc, hinj, hcard⟩

open Classical in
/-- Centered `latQbar ≤ torQbar` in 2D via shifting `[-M, M)^2` to `[0, 2M)^2`. -/
private lemma latQbar_le_torQbar_d2 {L : ℕ} [NeZero L] {δ ε side : ℝ}
    (hε : 0 < ε) (hside0 : 0 < side) (hsideL : side < (L : ℝ) / 2)
    (n₀ s₀ : ℕ) (center : HubbardPlane.T2 L) (Ω : Finset (HubbardPlane.T2 L))
    (hML : 2 * (⌊side / 2⌋₊ + 1) + 2 ^ n₀ * s₀ ≤ L)
    (χ_tor : HubbardPlane.T2 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ_tor x) (χ_tor x) = 1)
    (G_tor : HubbardPlane.T2 L → Fin 2 → ℂ)
    (hG_supp : ∀ x, G_tor x ≠ 0 → x ∈ Ω ∩ windowBox .d2 L (1 / ε) (side * ε) center) :
    let Qi := windowBox .d2 L (1 / ε) (side * ε) center
    let Ωz := liftTorusBox .d2 L center (Ω ∩ Qi)
    let χ_z : HubbardPlane.Z2 → Fin 2 → ℂ := fun v => χ_tor (fun j => center j + (v j : ZMod L))
    let G_z : HubbardPlane.Z2 → Fin 2 → ℂ :=
      fun v => if v ∈ Ωz then G_tor (fun j => center j + (v j : ZMod L)) else 0
    HubbardPlane.latQbar δ n₀ s₀ (fun v => HubbardPlane.chiP (χ_z v)) G_z ≤
      HubbardPlane.torQbar δ n₀ s₀ χ_tor G_tor := by
  intro Qi Ωz χ_z G_z
  set M : ℕ := ⌊side / 2⌋₊ + 1
  obtain ⟨hbd, hmem, hback, htc, hinj, _⟩ := liftTorusBox_props .d2 hε hside0 hsideL center Ω
  let c' : HubbardPlane.T2 L := fun j => center j - (M : ZMod L)
  let m : Fin 2 → ℕ := fun _ => 2 * M
  let sh : HubbardPlane.Z2 := fun _ => (M : ℤ)
  have htorCh : ∀ v : HubbardPlane.Z2,
      HubbardPlane.torCh c' v = fun j => center j + (((v j - (M : ℤ)) : ℤ) : ZMod L) := by
    intro v; funext j; simp only [HubbardPlane.torCh, c', Int.cast_sub, Int.cast_natCast]; ring
  have hG_box : ∀ x, G_tor x ≠ 0 → ∃ w ∈ HubbardPlane.boxZ m, x = HubbardPlane.torCh c' w := by
    intro x hx
    have hxΩ := hG_supp x hx
    let v : HubbardPlane.Z2 := fun j => torusCoord (x j - center j)
    have hv : v ∈ Ωz := hmem x hxΩ
    refine ⟨v + sh, Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr ?_, ?_⟩
    · have := hbd v hv j
      dsimp only [sh, m, Pi.add_apply]; omega
    · funext j
      rw [htorCh]
      simp only [sh, Pi.add_apply, add_sub_cancel_right, v, torusCoord_eq_cast, add_sub_cancel]
  refine Finset.sum_le_sum fun a _ => HubbardPlane.scaleAvg_mono n₀ s₀ fun s _ hs => ?_
  have hshift_eq : HubbardPlane.latQ δ (fun v => HubbardPlane.chiP (χ_z v)) G_z a s =
      HubbardPlane.latQ δ (fun w => HubbardPlane.chiP (χ_tor (HubbardPlane.torCh c' w)))
        (fun w => if w ∈ HubbardPlane.boxZ m then G_tor (HubbardPlane.torCh c' w) else 0) a s := by
    unfold HubbardPlane.latQ
    congr 1
    symm
    rw [← (Equiv.addRight sh).tsum_eq]
    refine tsum_congr fun v => ?_
    have hP1 : χ_tor (HubbardPlane.torCh c' (v + sh)) = χ_z v := by
      rw [htorCh]; simp [χ_z, sh]
    have hP2 : χ_tor (HubbardPlane.torCh c' (v + sh + HubbardPlane.stepZ s a)) =
        χ_z (v + HubbardPlane.stepZ s a) := by
      rw [htorCh]; simp only [χ_z, sh, Pi.add_apply]
      congr 1; funext j; congr 1; ring
    have hG_eq : ∀ u : HubbardPlane.Z2,
        (if u + sh ∈ HubbardPlane.boxZ m then G_tor (HubbardPlane.torCh c' (u + sh)) else 0) = G_z u := by
      intro u
      have ht : HubbardPlane.torCh c' (u + sh) = fun j => center j + (u j : ZMod L) := by
        rw [htorCh]; simp [sh]
      rw [ht]
      by_cases hu : u ∈ Ωz
      · have hub : u + sh ∈ HubbardPlane.boxZ m :=
          Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr (by
            have := hbd u hu j; dsimp only [sh, m, Pi.add_apply]; omega)
        simp [G_z, hu, hub]
      · rw [show G_z u = 0 from ite_eq_right hu]
        by_cases hub : u + sh ∈ HubbardPlane.boxZ m
        · rw [ite_eq_left hub]
          by_contra hne
          have hx := hG_supp _ hne
          have hmem' := hmem _ hx
          have heq : (fun j => torusCoord ((center j + (u j : ZMod L)) - center j)) = u := by
            funext j
            rw [add_sub_cancel_left]
            have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hub j)
            dsimp only [sh, m, Pi.add_apply] at h1
            have h2M_le : 2 * M ≤ L := by omega
            exact torusCoord_val_int (u j) (by omega) (by omega)
          exact hu (heq ▸ hmem')
        · exact ite_eq_right hub
    have hstep_comm : v + HubbardPlane.stepZ s a + sh = v + sh + HubbardPlane.stepZ s a := by abel
    have hG1 := hG_eq v
    have hG2 : (if v + sh + HubbardPlane.stepZ s a ∈ HubbardPlane.boxZ m then
        G_tor (HubbardPlane.torCh c' (v + sh + HubbardPlane.stepZ s a)) else 0) =
        G_z (v + HubbardPlane.stepZ s a) := by
      rw [← hstep_comm]; exact hG_eq (v + HubbardPlane.stepZ s a)
    dsimp only [Equiv.coe_addRight]
    rw [hP1, hP2]
    congr 1
    exact congrArg₂ Sub.sub (by convert hG2) (by convert hG1)
  rw [hshift_eq]
  exact HubbardPlane.latQ_le_torQ δ c' m (2 * M) (fun _ => le_rfl) χ_tor G_tor hχ hG_box a s
    (by omega)

open Classical in
/-- Centered `latQbar ≤ torQbar` in 3D via shifting `[-M, M)^3` to `[0, 2M)^3`. -/
private lemma latQbar_le_torQbar_d3 {L : ℕ} [NeZero L] {ε side : ℝ}
    (hε : 0 < ε) (hside0 : 0 < side) (hsideL : side < (L : ℝ) / 2)
    (n₀ s₀ : ℕ) (center : HubbardTexture.T3 L) (Ω : Finset (HubbardTexture.T3 L))
    (hML : 2 * (⌊side / 2⌋₊ + 1) + 2 ^ n₀ * s₀ ≤ L)
    (χ_tor : HubbardTexture.T3 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ_tor x) (χ_tor x) = 1)
    (G_tor : HubbardTexture.T3 L → Fin 2 → ℂ)
    (hG_supp : ∀ x, G_tor x ≠ 0 → x ∈ Ω ∩ windowBox .d3 L (1 / ε) (side * ε) center) :
    let Qi := windowBox .d3 L (1 / ε) (side * ε) center
    let Ωz := liftTorusBox .d3 L center (Ω ∩ Qi)
    let χ_z : HubbardTexture.Z3 → Fin 2 → ℂ := fun v => χ_tor (fun j => center j + (v j : ZMod L))
    let Psite : HubbardTexture.Z3 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun v => if v ∈ Ωz then rankOneProj (χ_z v) else 0
    let G_z : HubbardTexture.Z3 → Fin 2 → ℂ :=
      fun v => if v ∈ Ωz then G_tor (fun j => center j + (v j : ZMod L)) else 0
    HubbardTexture.latQbar n₀ s₀ Psite G_z ≤
      HubbardTexture.torQbar n₀ s₀ χ_tor G_tor := by
  intro Qi Ωz χ_z Psite G_z
  set M : ℕ := ⌊side / 2⌋₊ + 1
  obtain ⟨hbd, hmem, hback, htc, hinj, _⟩ := liftTorusBox_props .d3 hε hside0 hsideL center Ω
  let c' : HubbardTexture.T3 L := fun j => center j - (M : ZMod L)
  let m : Fin 3 → ℕ := fun _ => 2 * M
  let sh : HubbardTexture.Z3 := fun _ => (M : ℤ)
  have htorCh : ∀ v : HubbardTexture.Z3,
      HubbardTexture.torCh c' v = fun j => center j + (((v j - (M : ℤ)) : ℤ) : ZMod L) := by
    intro v; funext j; simp only [HubbardTexture.torCh, c', Int.cast_sub, Int.cast_natCast]; ring
  have hG_box : ∀ x, G_tor x ≠ 0 → ∃ w ∈ HubbardTexture.boxZ m, x = HubbardTexture.torCh c' w := by
    intro x hx
    have hxΩ := hG_supp x hx
    let v : HubbardTexture.Z3 := fun j => torusCoord (x j - center j)
    have hv : v ∈ Ωz := hmem x hxΩ
    refine ⟨v + sh, Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr ?_, ?_⟩
    · have := hbd v hv j; dsimp only [sh, m, Pi.add_apply]; omega
    · funext j; rw [htorCh]
      simp only [sh, Pi.add_apply, add_sub_cancel_right, v, torusCoord_eq_cast, add_sub_cancel]
  let Psh : HubbardTexture.Z3 → Matrix (Fin 2) (Fin 2) ℂ := fun w => Psite (w - sh)
  have hP_le : ∀ w u, HubbardTexture.formP (Psh w) u ≤
      HubbardTexture.formA (χ_tor (HubbardTexture.torCh c' w)) u := by
    intro w u
    dsimp only [Psh, Psite]
    by_cases hw : w - sh ∈ Ωz
    · rw [ite_eq_left hw]
      have hχeq : χ_z (w - sh) = χ_tor (HubbardTexture.torCh c' w) := by
        rw [htorCh]; simp [χ_z, sh]
      rw [hχeq]
      unfold HubbardTexture.formP HubbardTexture.formA
      have hmul : rankOneProj (χ_tor (HubbardTexture.torCh c' w)) *ᵥ u =
          fun i => ip (χ_tor (HubbardTexture.torCh c' w)) u * χ_tor (HubbardTexture.torCh c' w) i := by
        funext i
        simp only [rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply, ip, Fin.sum_univ_two,
          Pi.star_apply]
        ring
      have hsq1 : HubbardTexture.sq2 (χ_tor (HubbardTexture.torCh c' w)) = 1 := by
        have h := hχ (HubbardTexture.torCh c' w)
        have e : ip (χ_tor (HubbardTexture.torCh c' w)) (χ_tor (HubbardTexture.torCh c' w)) =
            ((HubbardTexture.sq2 (χ_tor (HubbardTexture.torCh c' w)) : ℝ) : ℂ) := by
          simp only [ip, HubbardTexture.sq2, dotProduct, Fin.sum_univ_two, Pi.star_apply,
            RCLike.star_def, Complex.conj_mul']; push_cast; ring
        rw [e] at h; exact_mod_cast h
      rw [hmul]
      have hsq2 : HubbardTexture.sq2 (fun i => ip (χ_tor (HubbardTexture.torCh c' w)) u *
          χ_tor (HubbardTexture.torCh c' w) i) =
          ‖ip (χ_tor (HubbardTexture.torCh c' w)) u‖ ^ 2 := by
        simp only [HubbardTexture.sq2, norm_mul, mul_pow, ← Finset.mul_sum]
        rw [show ∑ i : Fin 2, ‖χ_tor (HubbardTexture.torCh c' w) i‖ ^ 2 = 1 from hsq1, mul_one]
      rw [hsq2]
    · rw [ite_eq_right hw]
      unfold HubbardTexture.formP HubbardTexture.formA
      have : HubbardTexture.sq2 ((0 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) = 0 := by
        simp [HubbardTexture.sq2]
      rw [this, mul_zero, add_zero]
      have hθ : (0 : ℝ) ≤ HubbardTexture.theta0 := by norm_num [HubbardTexture.theta0]
      linarith [mul_nonneg hθ (sq_nonneg ‖ip (χ_tor (HubbardTexture.torCh c' w)) u‖)]
  refine Finset.sum_le_sum fun a _ => HubbardTexture.scaleAvg_mono n₀ s₀ fun s _ hs => ?_
  have hshift_eq : HubbardTexture.latQ Psite G_z a s =
      HubbardTexture.latQ Psh
        (fun w => if w ∈ HubbardTexture.boxZ m then G_tor (HubbardTexture.torCh c' w) else 0) a s := by
    unfold HubbardTexture.latQ
    congr 1
    symm
    rw [← (Equiv.addRight sh).tsum_eq]
    refine tsum_congr fun v => ?_
    have hP1 : Psh (v + sh) = Psite v := by simp [Psh]
    have hP2 : Psh (v + sh + HubbardTexture.stepZ s a) = Psite (v + HubbardTexture.stepZ s a) := by
      dsimp only [Psh]; congr 1; abel
    have hG_eq : ∀ u : HubbardTexture.Z3,
        (if u + sh ∈ HubbardTexture.boxZ m then G_tor (HubbardTexture.torCh c' (u + sh)) else 0) = G_z u := by
      intro u
      have ht : HubbardTexture.torCh c' (u + sh) = fun j => center j + (u j : ZMod L) := by
        rw [htorCh]; simp [sh]
      rw [ht]
      by_cases hu : u ∈ Ωz
      · have hub : u + sh ∈ HubbardTexture.boxZ m :=
          Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr (by
            have := hbd u hu j; dsimp only [sh, m, Pi.add_apply]; omega)
        simp [G_z, hu, hub]
      · rw [show G_z u = 0 from ite_eq_right hu]
        by_cases hub : u + sh ∈ HubbardTexture.boxZ m
        · rw [ite_eq_left hub]
          by_contra hne
          have hx := hG_supp _ hne
          have hmem' := hmem _ hx
          have heq : (fun j => torusCoord ((center j + (u j : ZMod L)) - center j)) = u := by
            funext j
            rw [add_sub_cancel_left]
            have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hub j)
            dsimp only [sh, m, Pi.add_apply] at h1
            have h2M_le : 2 * M ≤ L := by omega
            exact torusCoord_val_int (u j) (by omega) (by omega)
          exact hu (heq ▸ hmem')
        · exact ite_eq_right hub
    have hstep_comm : v + HubbardTexture.stepZ s a + sh = v + sh + HubbardTexture.stepZ s a := by abel
    have hG1 := hG_eq v
    have hG2 : (if v + sh + HubbardTexture.stepZ s a ∈ HubbardTexture.boxZ m then
        G_tor (HubbardTexture.torCh c' (v + sh + HubbardTexture.stepZ s a)) else 0) =
        G_z (v + HubbardTexture.stepZ s a) := by
      rw [← hstep_comm]; exact hG_eq (v + HubbardTexture.stepZ s a)
    dsimp only [Equiv.coe_addRight]
    rw [hP1, hP2]
    have hd : (if v + sh + HubbardTexture.stepZ s a ∈ HubbardTexture.boxZ m then
        G_tor (HubbardTexture.torCh c' (v + sh + HubbardTexture.stepZ s a)) else 0) -
        (if v + sh ∈ HubbardTexture.boxZ m then G_tor (HubbardTexture.torCh c' (v + sh)) else 0) =
        G_z (v + HubbardTexture.stepZ s a) - G_z v :=
      congrArg₂ Sub.sub (by convert hG2) (by convert hG1)
    congr 1 <;> [exact congrArg (HubbardTexture.formP (Psite v)) hd;
      exact congrArg (HubbardTexture.formP (Psite (v + HubbardTexture.stepZ s a))) hd]
  rw [hshift_eq]
  exact HubbardTexture.latQ_le_torQ c' m (2 * M) (fun _ => le_rfl) χ_tor G_tor Psh hP_le hG_box a s
    (by omega)

/-- Construction of the raw and normalized one-particle density matrices `Γ_raw` and `Γ`
for a label amplitude `F` on a window `Qi` around `center`. -/
def windowGammaRaw (d : Dim) {L : ℕ} [NeZero L]
    (sg : Site d.toNat L → Site d.toNat L → ℝ) (F : Finset (Site d.toNat L) → ℂ)
    (χ_tor : Site d.toNat L → Fin 2 → ℂ)
    (center : Site d.toNat L) (η_i : Site d.toNat L → ℝ)
    (Ωz : Finset (Fin d.toNat → ℤ)) : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ :=
  Matrix.of fun p q =>
    let xp : Site d.toNat L := fun j => center j + (p.1.1 j : ZMod L)
    let xq : Site d.toNat L := fun j => center j + (q.1.1 j : ZMod L)
    ∑ Y : Finset (Site d.toNat L),
      (((η_i xp : ℂ) * amp sg F Y xp * χ_tor xp p.2) *
        star ((η_i xq : ℂ) * amp sg F Y xq * χ_tor xq q.2))

def windowGamma (d : Dim) {L : ℕ} [NeZero L]
    (sg : Site d.toNat L → Site d.toNat L → ℝ) (F : Finset (Site d.toNat L) → ℂ)
    (χ_tor : Site d.toNat L → Fin 2 → ℂ)
    (center : Site d.toNat L) (η_i : Site d.toNat L → ℝ)
    (Ωz : Finset (Fin d.toNat → ℤ)) : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ :=
  let S : ℝ := ∑ X : Finset (Site d.toNat L), ‖F X‖ ^ 2
  if S = 0 then 0 else ((S⁻¹ : ℝ) : ℂ) • windowGammaRaw d sg F χ_tor center η_i Ωz

lemma windowGamma_props (d : Dim) {L : ℕ} [NeZero L] {ε side : ℝ}
    (hε : 0 < ε) (hside0 : 0 < side) (hsideL : side < (L : ℝ) / 2)
    (sg : Site d.toNat L → Site d.toNat L → ℝ) (hsg : IsSignRule sg)
    (F : Finset (Site d.toNat L) → ℂ)
    (χ_tor : Site d.toNat L → Fin 2 → ℂ) (hχ : ∀ x, ∑ a : Fin 2, ‖χ_tor x a‖ ^ 2 = 1)
    (Ω : Finset (Site d.toNat L)) (center : Site d.toNat L) (η_i : Site d.toNat L → ℝ)
    (hη01 : ∀ x, 0 ≤ η_i x ∧ η_i x ≤ 1)
    (hηsupp : ∀ x, η_i x ≠ 0 → x ∈ windowBox d L (1 / ε) (side * ε) center) :
    let Qi := windowBox d L (1 / ε) (side * ε) center
    let Ωz := liftTorusBox d L center (Ω ∩ Qi)
    let χ_z : (Fin d.toNat → ℤ) → Fin 2 → ℂ := fun v => χ_tor (fun j => center j + (v j : ZMod L))
    let S : ℝ := ∑ X : Finset (Site d.toNat L), ‖F X‖ ^ 2
    let Γ_raw := windowGammaRaw d sg F χ_tor center η_i Ωz
    let Γ := windowGamma d sg F χ_tor center η_i Ωz
    IsAdmissibleGamma Ωz χ_z Γ ∧
    ((S : ℂ) • Γ = Γ_raw) ∧
    (Γ_raw.trace.re = ∑ Y : Finset (Site d.toNat L), ∑ x ∈ Ω, η_i x ^ 2 * ‖amp sg F Y x‖ ^ 2) ∧
    (S * Γ.trace.re = ∑ Y : Finset (Site d.toNat L), ∑ x ∈ Ω, η_i x ^ 2 * ‖amp sg F Y x‖ ^ 2) := by
  intro Qi Ωz χ_z S Γ_raw Γ
  obtain ⟨hbd, hmem, hback, htc, hinj, _⟩ := liftTorusBox_props d hε hside0 hsideL center Ω
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hF_of_S0 : S = 0 → ∀ X, F X = 0 := by
    intro h0 X
    have := (Finset.sum_eq_zero_iff_of_nonneg fun X _ => sq_nonneg ‖F X‖).mp h0 X (Finset.mem_univ X)
    simpa using this
  have hamp_of_S0 : S = 0 → ∀ Y x, amp sg F Y x = 0 := by
    intro h0 Y x; unfold amp; split_ifs
    · rfl
    · rw [hF_of_S0 h0, smul_zero]
  have hS_smul : (S : ℂ) • Γ = Γ_raw := by
    unfold Γ windowGamma
    by_cases h0 : S = 0
    · rw [ite_eq_left h0, smul_zero]
      ext ⟨x, a⟩ ⟨y, b⟩
      simp [Γ_raw, windowGammaRaw, hamp_of_S0 h0]
    · rw [ite_eq_right h0, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0,
        Complex.ofReal_one, one_smul]
  -- Trace of Γ_raw
  have htr_raw : Γ_raw.trace.re =
      ∑ Y : Finset (Site d.toNat L), ∑ x ∈ Ω, η_i x ^ 2 * ‖amp sg F Y x‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Γ_raw, windowGammaRaw, Matrix.of_apply,
      Fintype.sum_prod_type, Complex.re_sum]
    have hpt : ∀ x : ↥Ωz,
        (∑ a : Fin 2, ∑ Y : Finset (Site d.toNat L),
          (((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
              amp sg F Y (fun j => center j + (x.1 j : ZMod L)) *
              χ_tor (fun j => center j + (x.1 j : ZMod L)) a) *
            star ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
              amp sg F Y (fun j => center j + (x.1 j : ZMod L)) *
              χ_tor (fun j => center j + (x.1 j : ZMod L)) a)).re) =
        ∑ Y : Finset (Site d.toNat L),
          η_i (fun j => center j + (x.1 j : ZMod L)) ^ 2 *
            ‖amp sg F Y (fun j => center j + (x.1 j : ZMod L))‖ ^ 2 := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Y _ => ?_
      have hterm : ∀ a : Fin 2,
          (((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
              amp sg F Y (fun j => center j + (x.1 j : ZMod L)) *
              χ_tor (fun j => center j + (x.1 j : ZMod L)) a) *
            star ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
              amp sg F Y (fun j => center j + (x.1 j : ZMod L)) *
              χ_tor (fun j => center j + (x.1 j : ZMod L)) a)).re =
          η_i (fun j => center j + (x.1 j : ZMod L)) ^ 2 *
            ‖amp sg F Y (fun j => center j + (x.1 j : ZMod L))‖ ^ 2 *
            ‖χ_tor (fun j => center j + (x.1 j : ZMod L)) a‖ ^ 2 := by
        intro a
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
          norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hterm, ← Finset.mul_sum, hχ, mul_one]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [Finset.sum_coe_sort Ωz (fun v => η_i (fun j => center j + (v j : ZMod L)) ^ 2 *
        ‖amp sg F Y (fun j => center j + (v j : ZMod L))‖ ^ 2)]
    rw [← Finset.sum_image (f := fun x => η_i x ^ 2 * ‖amp sg F Y x‖ ^ 2)
      (g := fun v => fun j => center j + (v j : ZMod L))
      (fun v₁ hv₁ v₂ hv₂ h => hinj v₁ hv₁ v₂ hv₂ h)]
    refine Finset.sum_subset (fun x hx => ?_) (fun x hx hnx => ?_)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_inter.mp (hback v hv)).1
    · by_contra hne
      have hηne : η_i x ≠ 0 := fun h0 => hne (by simp [h0])
      have hxQ := hηsupp x hηne
      have hv := hmem x (Finset.mem_inter.mpr ⟨hx, hxQ⟩)
      apply hnx
      refine Finset.mem_image.mpr ⟨fun j => torusCoord (x j - center j), hv, ?_⟩
      funext j; rw [torusCoord_eq_cast, add_sub_cancel]
  have htr_S : S * Γ.trace.re =
      ∑ Y : Finset (Site d.toNat L), ∑ x ∈ Ω, η_i x ^ 2 * ‖amp sg F Y x‖ ^ 2 := by
    have h1 := congrArg (fun M : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ => M.trace.re) hS_smul
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
    exact h1.trans htr_raw
  -- Admissibility: 0 ≤ Γ ≤ projMat Ωz χ_z
  have hΓ_adm : IsAdmissibleGamma Ωz χ_z Γ := by
    have hP_psd : (projMat Ωz χ_z).PosSemidef := by
      have hPh : (projMat Ωz χ_z)ᴴ = projMat Ωz χ_z := by
        ext ⟨x, a⟩ ⟨y, b⟩
        simp only [Matrix.conjTranspose_apply, projMat, Matrix.of_apply]
        by_cases hxy : x = y
        · subst hxy; simp [rankOneProj, mul_comm]
        · simp [hxy, Ne.symm hxy]
      have hPp : projMat Ωz χ_z * projMat Ωz χ_z = projMat Ωz χ_z := by
        ext ⟨x, a⟩ ⟨y, b⟩
        simp only [Matrix.mul_apply, projMat, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x]
        · by_cases hxy : x = y
          · subst hxy
            simp only [↓reduceIte, rankOneProj, Matrix.of_apply]
            have hn : ∑ k : Fin 2, star (χ_z x.1 k) * χ_z x.1 k = 1 :=
              unit_ip_of_sum_norm_sq (hχ _)
            calc ∑ k : Fin 2, χ_z x.1 a * star (χ_z x.1 k) * (χ_z x.1 k * star (χ_z x.1 b))
                = χ_z x.1 a * (∑ k : Fin 2, star (χ_z x.1 k) * χ_z x.1 k) * star (χ_z x.1 b) := by
                  rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun _ _ => by ring
              _ = χ_z x.1 a * star (χ_z x.1 b) := by rw [hn, mul_one]
          · simp [hxy]
        · intro z _ hzx; simp [hzx.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [← hPp]; nth_rw 1 [← hPh]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    by_cases h0 : S = 0
    · unfold Γ windowGamma; rw [ite_eq_left h0]
      exact ⟨Matrix.PosSemidef.zero, by simpa using hP_psd⟩
    · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm h0)
      have hΓraw_herm : Γ_rawᴴ = Γ_raw := by
        ext ⟨x, a⟩ ⟨y, b⟩
        simp only [Matrix.conjTranspose_apply, Γ_raw, windowGammaRaw, Matrix.of_apply,
          star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun Y _ => by ring
      have hquad_raw : ∀ w : ↥Ωz × Fin 2 → ℂ,
          star w ⬝ᵥ Γ_raw *ᵥ w =
          ((∑ Y : Finset (Site d.toNat L),
            ‖∑ x : ↥Ωz,
              (((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                ip (fun a => w (x, a)) (χ_z x.1)) *
                amp sg F Y (fun j => center j + (x.1 j : ZMod L)))‖ ^ 2 : ℝ) : ℂ) := by
        intro w
        simp only [dotProduct, Matrix.mulVec, Γ_raw, windowGammaRaw, Matrix.of_apply, Pi.star_apply,
          Fintype.sum_prod_type]
        have hswap : (∑ x : ↥Ωz, ∑ a : Fin 2, star (w (x, a)) *
            ∑ y : ↥Ωz, ∑ b : Fin 2, (∑ Y : Finset (Site d.toNat L),
              ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                  amp sg F Y (fun j => center j + (x.1 j : ZMod L)) * χ_z x.1 a) *
                star ((η_i (fun j => center j + (y.1 j : ZMod L)) : ℂ) *
                  amp sg F Y (fun j => center j + (y.1 j : ZMod L)) * χ_z y.1 b)) * w (y, b)) =
          ∑ Y : Finset (Site d.toNat L),
            (∑ x : ↥Ωz, ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                ip (fun a => w (x, a)) (χ_z x.1)) *
                amp sg F Y (fun j => center j + (x.1 j : ZMod L))) *
            star (∑ y : ↥Ωz, ((η_i (fun j => center j + (y.1 j : ZMod L)) : ℂ) *
                ip (fun b => w (y, b)) (χ_z y.1)) *
                amp sg F Y (fun j => center j + (y.1 j : ZMod L))) := by
          have hexp : ∀ Y : Finset (Site d.toNat L),
              (∑ x : ↥Ωz, ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                  ip (fun a => w (x, a)) (χ_z x.1)) *
                  amp sg F Y (fun j => center j + (x.1 j : ZMod L))) *
              star (∑ y : ↥Ωz, ((η_i (fun j => center j + (y.1 j : ZMod L)) : ℂ) *
                  ip (fun b => w (y, b)) (χ_z y.1)) *
                  amp sg F Y (fun j => center j + (y.1 j : ZMod L))) =
              ∑ x : ↥Ωz, ∑ a : Fin 2, ∑ y : ↥Ωz, ∑ b : Fin 2,
                star (w (x, a)) * (((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                    amp sg F Y (fun j => center j + (x.1 j : ZMod L)) * χ_z x.1 a) *
                  star ((η_i (fun j => center j + (y.1 j : ZMod L)) : ℂ) *
                    amp sg F Y (fun j => center j + (y.1 j : ZMod L)) * χ_z y.1 b)) * w (y, b) := by
            intro Y
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            have h1 : ∀ a : Fin 2, ∑ y : ↥Ωz, ∑ b : Fin 2,
                star (w (x, a)) * (((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                    amp sg F Y (fun j => center j + (x.1 j : ZMod L)) * χ_z x.1 a) *
                  star ((η_i (fun j => center j + (y.1 j : ZMod L)) : ℂ) *
                    amp sg F Y (fun j => center j + (y.1 j : ZMod L)) * χ_z y.1 b)) * w (y, b) =
                (star (w (x, a)) * ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                    amp sg F Y (fun j => center j + (x.1 j : ZMod L)) * χ_z x.1 a)) *
                ∑ y : ↥Ωz, ∑ b : Fin 2,
                  star ((η_i (fun j => center j + (y.1 j : ZMod L)) : ℂ) *
                    amp sg F Y (fun j => center j + (y.1 j : ZMod L)) * χ_z y.1 b) * w (y, b) := by
              intro a; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
            simp_rw [h1, ← Finset.sum_mul, Finset.mul_sum]
            have hL : ∑ a : Fin 2, star (w (x, a)) *
                ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                  amp sg F Y (fun j => center j + (x.1 j : ZMod L)) * χ_z x.1 a) =
                ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                  ip (fun a => w (x, a)) (χ_z x.1)) *
                  amp sg F Y (fun j => center j + (x.1 j : ZMod L)) := by
              simp only [ip, dotProduct, Pi.star_apply, Fin.sum_univ_two]; ring
            rw [hL]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            simp only [ip, dotProduct, Pi.star_apply, Fin.sum_univ_two, star_mul', star_add, star_star]
            ring
          simp_rw [hexp]
          calc _ = ∑ x : ↥Ωz, ∑ a : Fin 2, ∑ y : ↥Ωz, ∑ b : Fin 2, ∑ Y : Finset (Site d.toNat L),
                  star (w (x, a)) * (((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                      amp sg F Y (fun j => center j + (x.1 j : ZMod L)) * χ_z x.1 a) *
                    star ((η_i (fun j => center j + (y.1 j : ZMod L)) : ℂ) *
                      amp sg F Y (fun j => center j + (y.1 j : ZMod L)) * χ_z y.1 b)) * w (y, b) := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun Y _ => by ring
            _ = ∑ x : ↥Ωz, ∑ a : Fin 2, ∑ y : ↥Ωz, ∑ Y : Finset (Site d.toNat L), ∑ b : Fin 2, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ x : ↥Ωz, ∑ a : Fin 2, ∑ Y : Finset (Site d.toNat L), ∑ y : ↥Ωz, ∑ b : Fin 2, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ x : ↥Ωz, ∑ Y : Finset (Site d.toNat L), ∑ a : Fin 2, ∑ y : ↥Ωz, ∑ b : Fin 2, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        rw [hswap, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hquad_P : ∀ w : ↥Ωz × Fin 2 → ℂ,
          star w ⬝ᵥ projMat Ωz χ_z *ᵥ w =
          ((∑ x : ↥Ωz, ‖ip (fun a => w (x, a)) (χ_z x.1)‖ ^ 2 : ℝ) : ℂ) := by
        intro w
        simp only [dotProduct, Matrix.mulVec, projMat, Matrix.of_apply, Pi.star_apply,
          Fintype.sum_prod_type, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : ∀ a : Fin 2, ∑ y : ↥Ωz, ∑ b : Fin 2,
            (if x = y then rankOneProj (χ_z x.1) a b else 0) * w (y, b) =
            ∑ b : Fin 2, rankOneProj (χ_z x.1) a b * w (x, b) := by
          intro a
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hyx; simp [hyx.symm]
          · intro h; exact absurd (Finset.mem_univ x) h
        simp_rw [h1]
        have h2 : ∑ a : Fin 2, star (w (x, a)) * ∑ b : Fin 2, rankOneProj (χ_z x.1) a b * w (x, b) =
            ip (fun a => w (x, a)) (χ_z x.1) * star (ip (fun a => w (x, a)) (χ_z x.1)) := by
          simp only [rankOneProj, Matrix.of_apply, ip, dotProduct, Pi.star_apply, Fin.sum_univ_two,
            star_add, star_mul', star_star]
          ring
        rw [h2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hpauli_w : ∀ w : ↥Ωz × Fin 2 → ℂ,
          ∑ Y : Finset (Site d.toNat L),
            ‖∑ x : ↥Ωz,
              (((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                ip (fun a => w (x, a)) (χ_z x.1)) *
                amp sg F Y (fun j => center j + (x.1 j : ZMod L)))‖ ^ 2 ≤
          S * ∑ x : ↥Ωz, ‖ip (fun a => w (x, a)) (χ_z x.1)‖ ^ 2 := by
        intro w
        let g : ↥Ωz → Site d.toNat L := fun x j => center j + (x.1 j : ZMod L)
        have hg_inj : Function.Injective g := fun x₁ x₂ h => Subtype.ext (hinj x₁.1 x₁.2 x₂.1 x₂.2 h)
        let dcoef : ↥Ωz → ℂ := fun x =>
          (η_i (g x) : ℂ) * ip (fun a => w (x, a)) (χ_z x.1)
        let bcoef : Site d.toNat L → ℂ := Function.extend g dcoef (fun _ => 0)
        have hb1 : ∀ x : ↥Ωz, bcoef (g x) = dcoef x := fun x => hg_inj.extend_apply dcoef (fun _ => 0) x
        have hb2 : ∀ y, y ∉ Set.range g → bcoef y = 0 := fun y hy => Function.extend_apply' dcoef (fun _ => 0) y hy
        have hsum_eq : ∀ Y, ∑ x : ↥Ωz, dcoef x * amp sg F Y (g x) = ∑ y, bcoef y * amp sg F Y y :=
          fun Y => Fintype.sum_of_injective g hg_inj _ _ (fun y hy => by rw [hb2 y hy, zero_mul])
            (fun x => by rw [hb1])
        have hnorm_eq : ∑ x : ↥Ωz, ‖dcoef x‖ ^ 2 = ∑ y, ‖bcoef y‖ ^ 2 :=
          Fintype.sum_of_injective g hg_inj _ _ (fun y hy => by rw [hb2 y hy]; simp)
            (fun x => by rw [hb1])
        have hpb := pauli_bound sg hsg.1 hsg.2 F bcoef
        simp_rw [show ∀ Y, ∑ x : ↥Ωz, ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
            ip (fun a => w (x, a)) (χ_z x.1)) * amp sg F Y (fun j => center j + (x.1 j : ZMod L)) =
            ∑ x : ↥Ωz, dcoef x * amp sg F Y (g x) from fun _ => rfl, hsum_eq]
        refine hpb.trans ?_
        rw [← hnorm_eq, mul_comm]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hS0
        dsimp only [dcoef]
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hηsq : η_i (g x) ^ 2 ≤ 1 := by
          have h := hη01 (g x); nlinarith
        exact mul_le_of_le_one_left (sq_nonneg _) hηsq
      have hfinsupp : ∀ (A : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ) (v : ↥Ωz × Fin 2 →₀ ℂ),
          (v.sum fun i xi => v.sum fun j xj => star xi * A i j * xj) = star (⇑v) ⬝ᵥ A *ᵥ (⇑v) := by
        intro A v
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hΓ_eq : Γ = ((S⁻¹ : ℝ) : ℂ) • Γ_raw := by unfold Γ windowGamma; rw [ite_eq_right h0]
      constructor
      · rw [hΓ_eq]
        refine Matrix.PosSemidef.smul ?_ (Complex.zero_le_real.mpr (inv_nonneg.mpr hS0))
        refine ⟨hΓraw_herm, fun v => ?_⟩
        rw [hfinsupp, hquad_raw]
        exact Complex.zero_le_real.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · refine ⟨show (projMat Ωz χ_z - Γ)ᴴ = projMat Ωz χ_z - Γ by
            rw [Matrix.conjTranspose_sub, hP_psd.isHermitian.eq, hΓ_eq,
              Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hΓraw_herm], fun v => ?_⟩
        rw [hfinsupp, Matrix.sub_mulVec, dotProduct_sub, hquad_P, hΓ_eq, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul, hquad_raw, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
        refine Complex.zero_le_real.mpr ?_
        have h1 := hpauli_w (⇑v)
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hS0)
        rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul] at h2
        linarith
  exact ⟨hΓ_adm, hS_smul, htr_raw, htr_S⟩

open Classical in
lemma formQ_windowGammaRaw_le_d2 {L : ℕ} [NeZero L] {δ ε side : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1 / 8) (hε : 0 < ε) (hside0 : 0 < side) (hsideL : side < (L : ℝ) / 2)
    (n₀ s₀ : ℕ) (sg : HubbardPlane.T2 L → HubbardPlane.T2 L → ℝ)
    (F : Finset (HubbardPlane.T2 L) → ℂ)
    (χ_tor : HubbardPlane.T2 L → Fin 2 → ℂ) (hχ : ∀ x, ∑ a : Fin 2, ‖χ_tor x a‖ ^ 2 = 1)
    (Ω : Finset (HubbardPlane.T2 L)) (center : HubbardPlane.T2 L) (η_i : HubbardPlane.T2 L → ℝ)
    (hηsupp : ∀ x, η_i x ≠ 0 → x ∈ windowBox .d2 L (1 / ε) (side * ε) center)
    (hML : 2 * (⌊side / 2⌋₊ + 1) + 2 ^ n₀ * s₀ ≤ L) :
    let Qi := windowBox .d2 L (1 / ε) (side * ε) center
    let Ωz := liftTorusBox .d2 L center (Ω ∩ Qi)
    let χ_z : (Fin Dim.d2.toNat → ℤ) → Fin 2 → ℂ := fun v => χ_tor (fun j => center j + (v j : ZMod L))
    formQ .d2 (thetaVal .d2) n₀ s₀ Ωz χ_z (windowGammaRaw .d2 sg F χ_tor center η_i Ωz) ≤
      ∑ Y : Finset (HubbardPlane.T2 L),
        HubbardPlane.torQbar δ n₀ s₀ χ_tor
          (fun x => (η_i x : ℂ) • if x ∈ Ω then fun a => χ_tor x a * amp sg F Y x else 0) := by
  intro Qi Ωz χ_z
  obtain ⟨_, _, hback, _, _, _⟩ := liftTorusBox_props .d2 hε hside0 hsideL center Ω
  let G_tor : Finset (HubbardPlane.T2 L) → HubbardPlane.T2 L → Fin 2 → ℂ := fun Y x =>
    (η_i x : ℂ) • if x ∈ Ω then fun a => χ_tor x a * amp sg F Y x else 0
  let G_z : Finset (HubbardPlane.T2 L) → (Fin 2 → ℤ) → Fin 2 → ℂ := fun Y v =>
    if v ∈ Ωz then G_tor Y (fun j => center j + (v j : ZMod L)) else 0
  have hraw_eq : windowGammaRaw .d2 sg F χ_tor center η_i Ωz =
      ∑ Y : Finset (HubbardPlane.T2 L),
        Matrix.of fun p q : ↥Ωz × Fin 2 => G_z Y p.1.1 p.2 * star (G_z Y q.1.1 q.2) := by
    have hmul : ∀ a b c d e f : ℂ,
        (a * b * c) * star (d * e * f) = (a * (c * b)) * star (d * (f * e)) := by
      intro a b c d e f; simp only [star_mul']; ring
    ext ⟨x, a⟩ ⟨y, b⟩
    have hx : (x.1 : Fin 2 → ℤ) ∈ Ωz := x.2
    have hy : (y.1 : Fin 2 → ℤ) ∈ Ωz := y.2
    have hxΩ : (fun j => center j + (x.1 j : ZMod L)) ∈ Ω := (Finset.mem_inter.mp (hback x.1 x.2)).1
    have hyΩ : (fun j => center j + (y.1 j : ZMod L)) ∈ Ω := (Finset.mem_inter.mp (hback y.1 y.2)).1
    simp only [windowGammaRaw, Matrix.of_apply, Matrix.sum_apply, G_z, G_tor]
    refine Finset.sum_congr rfl fun Y _ => ?_
    split_ifs <;> try contradiction
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hmul _ _ _ _ _ _
  rw [hraw_eq, formQ_sum_mat]
  refine Finset.sum_le_sum fun Y _ => ?_
  have hGc : ∀ v : Fin 2 → ℤ, rankOneProj (χ_z v) *ᵥ G_z Y v = G_z Y v := by
    intro v; dsimp only [G_z, G_tor]
    by_cases hv : v ∈ Ωz
    · have hvΩ : (fun j => center j + (v j : ZMod L)) ∈ Ω := (Finset.mem_inter.mp (hback v hv)).1
      rw [if_pos hv, if_pos hvΩ]
      funext a
      simp only [rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      have hn : ∑ b : Fin 2, star (χ_z v b) * χ_z v b = 1 := unit_ip_of_sum_norm_sq (hχ _)
      calc ∑ b : Fin 2, χ_z v a * star (χ_z v b) * ((η_i _ : ℂ) * (χ_z v b * amp sg F Y _))
          = (η_i _ : ℂ) * (χ_z v a * amp sg F Y _) * ∑ b : Fin 2, star (χ_z v b) * χ_z v b := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = (η_i _ : ℂ) * (χ_z v a * amp sg F Y _) := by rw [hn, mul_one]
    · rw [if_neg hv, Matrix.mulVec_zero]
  have h1 := formQ_rankOne_le_d2 hδ hδ1 n₀ s₀ Ωz χ_z (fun v => hχ _) (G_z Y)
    (fun v hv => ite_eq_right hv) hGc
  have h2 := latQbar_le_torQbar_d2 (δ := δ) hε hside0 hsideL n₀ s₀ center Ω hML χ_tor
    (fun x => unit_ip_of_sum_norm_sq (hχ x)) (G_tor Y) (fun x hx => by
      dsimp only [G_tor] at hx
      by_cases hxΩ : x ∈ Ω
      · have hηne : η_i x ≠ 0 := fun h0 => hx (by simp [h0])
        exact Finset.mem_inter.mpr ⟨hxΩ, hηsupp x hηne⟩
      · exfalso; exact hx (by simp [hxΩ]))
  exact h1.trans h2

set_option maxHeartbeats 600000 in
open Classical in
lemma formQ_windowGammaRaw_le_d3 {L : ℕ} [NeZero L] {ε side : ℝ}
    (hε : 0 < ε) (hside0 : 0 < side) (hsideL : side < (L : ℝ) / 2)
    (n₀ s₀ : ℕ) (sg : HubbardTexture.T3 L → HubbardTexture.T3 L → ℝ)
    (F : Finset (HubbardTexture.T3 L) → ℂ)
    (χ_tor : HubbardTexture.T3 L → Fin 2 → ℂ) (hχ : ∀ x, ∑ a : Fin 2, ‖χ_tor x a‖ ^ 2 = 1)
    (Ω : Finset (HubbardTexture.T3 L)) (center : HubbardTexture.T3 L) (η_i : HubbardTexture.T3 L → ℝ)
    (hηsupp : ∀ x, η_i x ≠ 0 → x ∈ windowBox .d3 L (1 / ε) (side * ε) center)
    (hML : 2 * (⌊side / 2⌋₊ + 1) + 2 ^ n₀ * s₀ ≤ L) :
    let Qi := windowBox .d3 L (1 / ε) (side * ε) center
    let Ωz := liftTorusBox .d3 L center (Ω ∩ Qi)
    let χ_z : (Fin Dim.d3.toNat → ℤ) → Fin 2 → ℂ := fun v => χ_tor (fun j => center j + (v j : ZMod L))
    formQ .d3 (thetaVal .d3) n₀ s₀ Ωz χ_z (windowGammaRaw .d3 sg F χ_tor center η_i Ωz) ≤
      ∑ Y : Finset (HubbardTexture.T3 L),
        HubbardTexture.torQbar n₀ s₀ χ_tor
          (fun x => (η_i x : ℂ) • if x ∈ Ω then fun a => χ_tor x a * amp sg F Y x else 0) := by
  intro Qi Ωz χ_z
  obtain ⟨_, _, hback, _, _, _⟩ := liftTorusBox_props .d3 hε hside0 hsideL center Ω
  let G_tor : Finset (HubbardTexture.T3 L) → HubbardTexture.T3 L → Fin 2 → ℂ := fun Y x =>
    (η_i x : ℂ) • if x ∈ Ω then fun a => χ_tor x a * amp sg F Y x else 0
  let G_z : Finset (HubbardTexture.T3 L) → (Fin 3 → ℤ) → Fin 2 → ℂ := fun Y v =>
    if v ∈ Ωz then G_tor Y (fun j => center j + (v j : ZMod L)) else 0
  have hraw_eq : windowGammaRaw .d3 sg F χ_tor center η_i Ωz =
      ∑ Y : Finset (HubbardTexture.T3 L),
        Matrix.of fun p q : ↥Ωz × Fin 2 => G_z Y p.1.1 p.2 * star (G_z Y q.1.1 q.2) := by
    have hmul : ∀ a b c d e f : ℂ,
        (a * b * c) * star (d * e * f) = (a * (c * b)) * star (d * (f * e)) := by
      intro a b c d e f; simp only [star_mul']; ring
    ext ⟨x, a⟩ ⟨y, b⟩
    have hx : (x.1 : Fin 3 → ℤ) ∈ Ωz := x.2
    have hy : (y.1 : Fin 3 → ℤ) ∈ Ωz := y.2
    have hxΩ : (fun j => center j + (x.1 j : ZMod L)) ∈ Ω := (Finset.mem_inter.mp (hback x.1 x.2)).1
    have hyΩ : (fun j => center j + (y.1 j : ZMod L)) ∈ Ω := (Finset.mem_inter.mp (hback y.1 y.2)).1
    simp only [windowGammaRaw, Matrix.of_apply, Matrix.sum_apply, G_z, G_tor]
    refine Finset.sum_congr rfl fun Y _ => ?_
    split_ifs <;> try contradiction
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hmul _ _ _ _ _ _
  rw [hraw_eq, formQ_sum_mat]
  refine Finset.sum_le_sum fun Y _ => ?_
  have hGc : ∀ v : Fin 3 → ℤ, rankOneProj (χ_z v) *ᵥ G_z Y v = G_z Y v := by
    intro v; dsimp only [G_z, G_tor]
    by_cases hv : v ∈ Ωz
    · have hvΩ : (fun j => center j + (v j : ZMod L)) ∈ Ω := (Finset.mem_inter.mp (hback v hv)).1
      rw [if_pos hv, if_pos hvΩ]
      funext a
      simp only [rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      have hn : ∑ b : Fin 2, star (χ_z v b) * χ_z v b = 1 := unit_ip_of_sum_norm_sq (hχ _)
      calc ∑ b : Fin 2, χ_z v a * star (χ_z v b) * ((η_i _ : ℂ) * (χ_z v b * amp sg F Y _))
          = (η_i _ : ℂ) * (χ_z v a * amp sg F Y _) * ∑ b : Fin 2, star (χ_z v b) * χ_z v b := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = (η_i _ : ℂ) * (χ_z v a * amp sg F Y _) := by rw [hn, mul_one]
    · rw [if_neg hv, Matrix.mulVec_zero]
  have h1 := formQ_rankOne_eq_d3 n₀ s₀ Ωz χ_z (fun v => hχ _) (G_z Y)
    (fun v hv => ite_eq_right hv) hGc
  have h2 := latQbar_le_torQbar_d3 hε hside0 hsideL n₀ s₀ center Ω hML χ_tor
    (fun x => unit_ip_of_sum_norm_sq (hχ x)) (G_tor Y) (fun x hx => by
      dsimp only [G_tor] at hx
      by_cases hxΩ : x ∈ Ω
      · have hηne : η_i x ≠ 0 := fun h0 => hx (by simp [h0])
        exact Finset.mem_inter.mpr ⟨hxΩ, hηsupp x hηne⟩
      · exfalso; exact hx (by simp [hxΩ]))
  have hlat_eq : ∀ (P₁ P₂ : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ),
      P₁ = P₂ → HubbardTexture.latQbar n₀ s₀ P₁ (G_z Y) = HubbardTexture.latQbar n₀ s₀ P₂ (G_z Y) :=
    fun _ _ h => h ▸ rfl
  refine h1.le.trans ((le_of_eq (hlat_eq _ _ (funext fun v => by split_ifs <;> first | rfl | contradiction))).trans h2)

/-! ### Measurability and integrability of label-dependent quantities -/

set_option maxHeartbeats 400000 in
lemma measurable_ampl_and_bound {V ι : Type} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) :
    Measurable (fun ω : ι → Label V => ampl cell X ω Ψ) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖ampl cell X ω Ψ‖ ≤ C := by
  classical
  have hmeas_dir : ∀ (k : Fin 2), Measurable (fun p : Label V => dirVec p.1 k) := fun k =>
    ((measurable_pi_apply k).comp measurable_dirVec).comp measurable_fst
  have hmeas_flip : ∀ (y : V) (j : Fin 2),
      Measurable (fun p : Label V => flipVec (dirVec p.1) p.2 y j) := by
    intro y j
    have hp : Measurable (fun p : Label V => perp (dirVec p.1) j) := by
      fin_cases j
      · exact (Complex.continuous_conj.measurable.comp (hmeas_dir 1)).neg
      · exact Complex.continuous_conj.measurable.comp (hmeas_dir 0)
    have hmem : MeasurableSet {p : Label V | y ∈ p.2} :=
      (show MeasurableSet {B : Finset V | y ∈ B} from by trivial).preimage measurable_snd
    have hm : Measurable (fun p : Label V => if y ∈ p.2 then perp (dirVec p.1) j else dirVec p.1 j) :=
      Measurable.ite hmem hp (hmeas_dir j)
    simpa only [flipVec, ite_apply] using hm
  have hmeas_cv : ∀ (A : Finset V) (σ : Cfg V),
      Measurable (fun p : Label V => cellVec A p σ) := by
    intro A σ
    have hgood : MeasurableSet {p : Label V | p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card} :=
      (show MeasurableSet {B : Finset V | B ⊆ A ∧ 2 * B.card ≤ A.card} from by trivial).preimage
        measurable_snd
    have hc : Measurable (fun p : Label V =>
        ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ)) :=
      (show Measurable (fun B : Finset V =>
        ((Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) : ℝ) : ℂ)) from fun _ _ => trivial).comp
        measurable_snd
    have hm : ∀ τ : Cfg V, Measurable (fun p : Label V =>
        spinProj A (A.card - 2 * p.2.card) σ τ) := fun τ =>
      (show Measurable (fun B : Finset V => spinProj A (A.card - 2 * B.card) σ τ) from
        fun _ _ => trivial).comp measurable_snd
    have hprod : ∀ τ : Cfg V, Measurable (fun p : Label V => prodVec A (dirVec p.1) p.2 τ) :=
      fun τ => Finset.measurable_prod _ fun y _ => hmeas_flip y (τ y)
    have hv : Measurable (fun p : Label V =>
        (spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) σ) :=
      Finset.measurable_sum _ fun τ _ => (hm τ).mul (hprod τ)
    have hmul : Measurable (fun p : Label V =>
        ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ) *
          (spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) σ) := hc.mul hv
    have hite : Measurable (fun p : Label V =>
        if p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card then
          ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ) *
            (spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) σ
        else 0) := Measurable.ite hgood hmul measurable_const
    simpa only [cellVec, ite_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hite
  have hdir_le : ∀ (z : Dir) (j : Fin 2), ‖dirVec z j‖ ≤ 1 := by
    intro z j
    have h := dirVec_unit z
    have hs : ∑ k : Fin 2, ‖dirVec z k‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re h
      simp only [ip, dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    have hle : ‖dirVec z j‖ ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun k => ‖dirVec z k‖ ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ j)).trans hs.le
    nlinarith [norm_nonneg (dirVec z j)]
  have hcv_bdd : ∀ (A : Finset V), ∃ M : ℝ, 0 ≤ M ∧ ∀ p σ, ‖cellVec A p σ‖ ≤ M := by
    intro A
    let C : Finset V → Cfg V → ℝ := fun B σ =>
      ‖((Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) : ℝ) : ℂ)‖ *
        ∑ τ : Cfg V, ‖spinProj A (A.card - 2 * B.card) σ τ‖
    have hCnn : ∀ B σ, 0 ≤ C B σ := fun B σ =>
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    refine ⟨∑ B : Finset V, ∑ σ : Cfg V, C B σ,
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCnn _ _, fun p σ => ?_⟩
    have hleC : C p.2 σ ≤ ∑ B : Finset V, ∑ τ : Cfg V, C B τ :=
      (Finset.single_le_sum (fun τ _ => hCnn p.2 τ) (Finset.mem_univ σ)).trans
        (Finset.single_le_sum (fun B _ => Finset.sum_nonneg fun τ _ => hCnn B τ)
          (Finset.mem_univ p.2))
    by_cases hp : p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card
    · refine le_trans ?_ hleC
      have hcv : cellVec A p σ =
          ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ) *
            (spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) σ := by
        simp [cellVec, hp]
      rw [hcv, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      change ‖∑ τ : Cfg V, spinProj A (A.card - 2 * p.2.card) σ τ * prodVec A (dirVec p.1) p.2 τ‖ ≤ _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      unfold prodVec; rw [norm_prod]
      refine (real_prod_le_prod' A _ (fun _ => (1 : ℝ)) (fun _ _ => norm_nonneg _) fun y _ => ?_).trans
        (by simp)
      unfold flipVec; split_ifs
      · generalize τ y = ty; fin_cases ty <;> simp [perp, hdir_le]
      · exact hdir_le _ _
    · have hcv : cellVec A p σ = 0 := by simp [cellVec, hp]
      rw [hcv, norm_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCnn _ _
  constructor
  · unfold ampl
    refine Finset.measurable_sum _ fun σ _ => ?_
    refine (Complex.continuous_conj.measurable.comp ?_).mul measurable_const
    exact Finset.measurable_prod _ fun i _ =>
      (hmeas_cv (cellSites cell X i) σ).comp (measurable_pi_apply i)
  · choose M hM0 hM using fun i => hcv_bdd (cellSites cell X i)
    refine ⟨∑ σ : Cfg V, (∏ i : ι, M i) * ‖Ψ σ‖,
      Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun i _ => hM0 i) (norm_nonneg _),
      fun ω => ?_⟩
    unfold ampl
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [norm_mul, Complex.norm_conj, norm_prod]
    exact mul_le_mul_of_nonneg_right
      (real_prod_le_prod' Finset.univ _ _ (fun _ _ => norm_nonneg _) fun i _ => hM i (ω i) σ)
      (norm_nonneg _)

lemma integrable_of_measurable_bounded {V ι : Type} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {g : (ι → Label V) → ℝ} (hm : Measurable g)
    (hb : ∃ C : ℝ, ∀ ω, |g ω| ≤ C) : Integrable g (allMeasure V ι) := by
  letI : IsFiniteMeasure (labelMeasure V) := by unfold labelMeasure; infer_instance
  letI : IsFiniteMeasure (allMeasure V ι) := by unfold allMeasure; infer_instance
  obtain ⟨C, hC⟩ := hb
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)

lemma dirVec_norm_sq_sum (z : Dir) : ∑ a : Fin 2, ‖dirVec z a‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (dirVec_unit z)
  simp only [ip, dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at h
  exact h

lemma cbar_norm_sq_sum_2d {L : ℕ} [NeZero L] (l : ℕ) (v : HubbardPlane.T2 L)
    (ω : HubbardPlane.T2 L → Label (HubbardPlane.T2 L)) (x : HubbardPlane.T2 L) :
    ∑ a : Fin 2, ‖HubbardPlane.cbar l v ω x a‖ ^ 2 = 1 := by
  have h := dirVec_norm_sq_sum (ω (cellIdx l v x)).1
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold HubbardPlane.cbar; rw [Complex.norm_conj]

lemma cbar_norm_sq_sum_3d {L : ℕ} [NeZero L] (l : ℕ) (v : HubbardTexture.T3 L)
    (ω : HubbardTexture.T3 L → Label (HubbardTexture.T3 L)) (x : HubbardTexture.T3 L) :
    ∑ a : Fin 2, ‖HubbardTexture.cbar l v ω x a‖ ^ 2 = 1 := by
  have h := dirVec_norm_sq_sum (ω (cellIdx l v x)).1
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold HubbardTexture.cbar; rw [Complex.norm_conj]

lemma measurable_formQ_windowGammaRaw (d : Dim) {L : ℕ} [NeZero L]
    (n₀ s₀ : ℕ) (cell : Site d.toNat L → Site d.toNat L)
    (sg : Site d.toNat L → Site d.toNat L → ℝ)
    (f : Finset (Site d.toNat L) → Cfg (Site d.toNat L) → ℂ)
    (center : Site d.toNat L) (η_i : Site d.toNat L → ℝ)
    (Ωz : Finset (Fin d.toNat → ℤ)) :
    let F_of (ω : Site d.toNat L → Label (Site d.toNat L)) (X : Finset (Site d.toNat L)) : ℂ :=
      ampl cell X ω (f X)
    let χ_tor (ω : Site d.toNat L → Label (Site d.toNat L)) (x : Site d.toNat L) (a : Fin 2) : ℂ :=
      conj (dirVec (ω (cell x)).1 a)
    let χ_z (ω : Site d.toNat L → Label (Site d.toNat L)) (v : Fin d.toNat → ℤ) : Fin 2 → ℂ :=
      χ_tor ω (fun j => center j + (v j : ZMod L))
    Integrable (fun ω =>
      formQ d (thetaVal d) n₀ s₀ Ωz (χ_z ω)
        (windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz))
      (allMeasure (Site d.toNat L) (Site d.toNat L)) := by
  intro F_of χ_tor χ_z
  have hamp_mb : ∀ (Y : Finset (Site d.toNat L)) (x : Site d.toNat L),
      Measurable (fun ω => amp sg (F_of ω) Y x) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖amp sg (F_of ω) Y x‖ ≤ C := by
    intro Y x
    unfold amp
    by_cases hx : x ∈ Y
    · simp only [ite_eq_left hx]
      exact ⟨measurable_const, 0, le_rfl, fun _ => by simp⟩
    · simp only [ite_eq_right hx]
      obtain ⟨hm, C, hC0, hC⟩ := measurable_ampl_and_bound cell (insert x Y) (f (insert x Y))
      refine ⟨?_, |∏ z ∈ Y, sg z x| * C, by positivity, fun ω => ?_⟩
      · simp only [smul_eq_mul]
        exact measurable_const.mul hm
      · simp only [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg _)
  have hχ_mb : ∀ (x : Site d.toNat L) (a : Fin 2),
      Measurable (fun ω => χ_tor ω x a) ∧ ∀ ω, ‖χ_tor ω x a‖ ≤ 1 := by
    intro x a
    constructor
    · exact Complex.continuous_conj.measurable.comp
        (((measurable_pi_apply a).comp measurable_dirVec).comp
          (measurable_fst.comp (measurable_pi_apply (cell x))))
    · intro ω
      have hsum := dirVec_norm_sq_sum (ω (cell x)).1
      have hle : ‖dirVec (ω (cell x)).1 a‖ ^ 2 ≤ 1 :=
        (Finset.single_le_sum (f := fun b => ‖dirVec (ω (cell x)).1 b‖ ^ 2)
          (fun b _ => sq_nonneg _) (Finset.mem_univ a)).trans hsum.le
      dsimp only [χ_tor]; rw [Complex.norm_conj]
      nlinarith [norm_nonneg (dirVec (ω (cell x)).1 a)]
  have hΓ_mb : ∀ (p q : ↥Ωz × Fin 2),
      Measurable (fun ω => windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz p q) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz p q‖ ≤ C := by
    intro p q
    let xp : Site d.toNat L := fun j => center j + (p.1.1 j : ZMod L)
    let xq : Site d.toNat L := fun j => center j + (q.1.1 j : ZMod L)
    have hterm : ∀ Y : Finset (Site d.toNat L),
        Measurable (fun ω => ((η_i xp : ℂ) * amp sg (F_of ω) Y xp * χ_tor ω xp p.2) *
          star ((η_i xq : ℂ) * amp sg (F_of ω) Y xq * χ_tor ω xq q.2)) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖((η_i xp : ℂ) * amp sg (F_of ω) Y xp * χ_tor ω xp p.2) *
          star ((η_i xq : ℂ) * amp sg (F_of ω) Y xq * χ_tor ω xq q.2)‖ ≤ C := by
      intro Y
      obtain ⟨hm1, C1, hC10, hC1⟩ := hamp_mb Y xp
      obtain ⟨hm2, C2, hC20, hC2⟩ := hamp_mb Y xq
      refine ⟨((measurable_const.mul hm1).mul (hχ_mb xp p.2).1).mul
        (Complex.continuous_conj.measurable.comp ((measurable_const.mul hm2).mul (hχ_mb xq q.2).1)),
        (|η_i xp| * C1) * (|η_i xq| * C2), by positivity, fun ω => ?_⟩
      rw [norm_mul, norm_star, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have ha1 : |η_i xp| * ‖amp sg (F_of ω) Y xp‖ * ‖χ_tor ω xp p.2‖ ≤ |η_i xp| * C1 := by
        calc _ ≤ |η_i xp| * C1 * 1 := by gcongr; exact hC1 ω; exact (hχ_mb xp p.2).2 ω
          _ = _ := mul_one _
      have ha2 : |η_i xq| * ‖amp sg (F_of ω) Y xq‖ * ‖χ_tor ω xq q.2‖ ≤ |η_i xq| * C2 := by
        calc _ ≤ |η_i xq| * C2 * 1 := by gcongr; exact hC2 ω; exact (hχ_mb xq q.2).2 ω
          _ = _ := mul_one _
      exact mul_le_mul ha1 ha2 (by positivity) (by positivity)
    choose hmY CY hCY0 hCY using hterm
    refine ⟨Finset.measurable_sum _ fun Y _ => hmY Y, ∑ Y, CY Y,
      Finset.sum_nonneg fun Y _ => hCY0 Y, fun ω =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun Y _ => hCY Y ω)⟩
  -- momTrace is a finite linear combination of matrix entries
  have hm_eq : ∀ ω, momTrace (multiW d n₀ s₀) Ωz
      (windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz) =
      ∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ a : Fin 2,
        ((∫ p : TorMom d.toNat, ((multiW d n₀ s₀ p : ℝ) : ℂ) *
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ)) *
          windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)).re := by
    intro ω
    have hcont : Continuous (multiW d n₀ s₀) := by
      unfold multiW scaleAvg
      refine continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_finsetSum _ fun s _ =>
          (((UnitAddTorus.mFourier _).continuous.sub continuous_const).norm.pow 2).div_const _))
    have hint1 : ∀ (x y : ↥Ωz) (a : Fin 2),
        Integrable (fun p : TorMom d.toNat =>
          ((multiW d n₀ s₀ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) *
            windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)) := fun x y a =>
      (((Complex.continuous_ofReal.comp hcont).mul (UnitAddTorus.mFourier _).continuous).mul
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold momTrace
    have hpt : ∀ p : TorMom d.toNat,
        multiW d n₀ s₀ p * (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ a : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) *
            windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)).re =
        (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ a : Fin 2,
          ((multiW d n₀ s₀ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) *
            windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)).re := by
      intro p
      rw [← Complex.re_ofReal_mul, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hpt]
    have hint_all : Integrable (fun p : TorMom d.toNat =>
        ∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ a : Fin 2,
          ((multiW d n₀ s₀ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) *
            windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)) :=
      integrable_finsetSum Finset.univ fun x _ =>
        integrable_finsetSum Finset.univ fun y _ =>
          integrable_finsetSum Finset.univ fun a _ => hint1 x y a
    have hre_all := integral_re hint_all
    change (∫ p : TorMom d.toNat, RCLike.re (K := ℂ) _) = _
    rw [hre_all]
    change Complex.re (∫ p : TorMom d.toNat, _) = _
    rw [integral_finsetSum Finset.univ fun x _ => integrable_finsetSum Finset.univ fun y _ =>
      integrable_finsetSum Finset.univ fun a _ => hint1 x y a, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum Finset.univ fun y _ => integrable_finsetSum Finset.univ fun a _ => hint1 x y a, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum Finset.univ fun a _ => hint1 x y a, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_mul_const]
  have hint_mom : Integrable (fun ω => momTrace (multiW d n₀ s₀) Ωz
      (windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz))
      (allMeasure (Site d.toNat L) (Site d.toNat L)) := by
    simp_rw [hm_eq]
    refine integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      integrable_finsetSum _ fun a _ => ?_
    obtain ⟨hm, C, hC0, hC⟩ := hΓ_mb (x, a) (y, a)
    set c : ℂ := ∫ p : TorMom d.toNat, ((multiW d n₀ s₀ p : ℝ) : ℂ) *
      (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ)
    refine integrable_of_measurable_bounded (Complex.continuous_re.measurable.comp (measurable_const.mul hm))
      ⟨‖c‖ * C, fun ω => ?_⟩
    calc |(c * windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)).re|
        ≤ ‖c * windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖c‖ * ‖windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)‖ := norm_mul _ _
      _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC ω) (norm_nonneg _)
  have hint_turn : Integrable (fun ω => turnW d n₀ s₀ Ωz (χ_z ω)
      (windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz))
      (allMeasure (Site d.toNat L) (Site d.toNat L)) := by
    unfold turnW scaleAvg
    refine Integrable.const_mul (integrable_finsetSum _ fun a _ =>
      Integrable.const_mul (integrable_finsetSum _ fun i _ =>
        Integrable.const_mul (integrable_finsetSum _ fun s _ =>
          Integrable.const_mul (integrable_finsetSum _ fun x _ => ?_) _) _) _) _
    have hM_mb : ∀ (z : Fin d.toNat → ℤ) (r c : Fin 2),
        Measurable (fun ω => (if d = .d3 then (if z ∈ Ωz then rankOneProj (χ_z ω z) else 0)
          else HubbardPlane.signN (if z ∈ Ωz then rankOneProj (χ_z ω z) else 0)) r c) ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ ω, ‖(if d = .d3 then (if z ∈ Ωz then rankOneProj (χ_z ω z) else 0)
          else HubbardPlane.signN (if z ∈ Ωz then rankOneProj (χ_z ω z) else 0)) r c‖ ≤ K := by
      intro z r c
      have hR_mb : ∀ r' c' : Fin 2,
          Measurable (fun ω => rankOneProj (χ_z ω z) r' c') ∧
          ∀ ω, ‖rankOneProj (χ_z ω z) r' c'‖ ≤ 1 := by
        intro r' c'
        refine ⟨(hχ_mb _ r').1.mul (Complex.continuous_conj.measurable.comp (hχ_mb _ c').1), fun ω => ?_⟩
        simp only [rankOneProj, Matrix.of_apply, norm_mul, norm_star]
        calc ‖χ_z ω z r'‖ * ‖χ_z ω z c'‖ ≤ 1 * 1 :=
              mul_le_mul ((hχ_mb _ r').2 ω) ((hχ_mb _ c').2 ω) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      by_cases hd : d = .d3
      · simp only [ite_eq_left hd]
        by_cases hz : z ∈ Ωz
        · simp only [ite_eq_left hz]
          exact ⟨(hR_mb r c).1, 1, zero_le_one, (hR_mb r c).2⟩
        · simp only [ite_eq_right hz, Matrix.zero_apply]
          exact ⟨measurable_const, 0, le_rfl, fun _ => by simp⟩
      · simp only [ite_eq_right hd]
        by_cases hz : z ∈ Ωz
        · simp only [ite_eq_left hz, HubbardPlane.signN, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
          refine ⟨(measurable_const.mul (hR_mb r c).1).sub
            (((hR_mb 0 0).1.add (hR_mb 1 1).1).mul measurable_const), 4, by norm_num, fun ω => ?_⟩
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
          have h1 : ‖rankOneProj (χ_z ω z) r c‖ ≤ 1 := (hR_mb r c).2 ω
          have h2 : ‖rankOneProj (χ_z ω z) 0 0 + rankOneProj (χ_z ω z) 1 1‖ ≤ 2 :=
            (norm_add_le _ _).trans (by linarith [(hR_mb 0 0).2 ω, (hR_mb 1 1).2 ω])
          have h3 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) r c‖ ≤ 1 := by
            by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
          have h4 := mul_le_mul h2 h3 (norm_nonneg _) (by norm_num)
          linarith
        · simp only [ite_eq_right hz, HubbardPlane.signN, Matrix.trace_zero, zero_smul, smul_zero,
            sub_zero, Matrix.zero_apply]
          exact ⟨measurable_const, 0, le_rfl, fun _ => by simp⟩
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Complex.re_sum]
    refine integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun c _ => ?_
    obtain ⟨hm1, K1, hK10, hK1⟩ := hM_mb (x.1 + Pi.single a (s : ℤ)) r c
    obtain ⟨hm2, K2, hK20, hK2⟩ := hM_mb (x.1 - Pi.single a (s : ℤ)) r c
    obtain ⟨hmG, CG, hCG0, hCG⟩ := hΓ_mb (x, c) (x, r)
    refine integrable_of_measurable_bounded
      (Complex.continuous_re.measurable.comp (((measurable_const.sub hm1).sub hm2).mul hmG))
      ⟨(2 + K1 + K2) * CG, fun ω => ?_⟩
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have h1 : ‖(2 : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) r c‖ ≤ 2 := by
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
    have hA : ‖(2 : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) r c -
        (if d = .d3 then (if x.1 + Pi.single a (s : ℤ) ∈ Ωz then rankOneProj (χ_z ω (x.1 + Pi.single a (s : ℤ))) else 0)
         else HubbardPlane.signN (if x.1 + Pi.single a (s : ℤ) ∈ Ωz then rankOneProj (χ_z ω (x.1 + Pi.single a (s : ℤ))) else 0)) r c -
        (if d = .d3 then (if x.1 - Pi.single a (s : ℤ) ∈ Ωz then rankOneProj (χ_z ω (x.1 - Pi.single a (s : ℤ))) else 0)
         else HubbardPlane.signN (if x.1 - Pi.single a (s : ℤ) ∈ Ωz then rankOneProj (χ_z ω (x.1 - Pi.single a (s : ℤ))) else 0)) r c‖ ≤
        2 + K1 + K2 := by
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ((norm_sub_le _ _).trans (add_le_add h1 (hK1 ω))) (hK2 ω)
    exact mul_le_mul hA (hCG ω) (norm_nonneg _) (by positivity)
  unfold formQ
  exact hint_mom.sub (hint_turn.const_mul _)

/-- Helper to choose the dyadic scale `s₀ ≥ 1` with `√μ * (2^n₀ * s₀) ∈ [η/2, η]`. -/
lemma choose_s0_scale (n₀ : ℕ) {η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (h : Real.sqrt μ * (2 : ℝ) ^ n₀ ≤ η) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧
      η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ∧
      Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η := by
  have hq : 0 < Real.sqrt μ * (2 : ℝ) ^ n₀ := by positivity
  set q := Real.sqrt μ * (2 : ℝ) ^ n₀ with hqdef
  have h1 : 1 ≤ η / q := (one_le_div hq).2 h
  have hs : 1 ≤ ⌊η / q⌋₊ := Nat.le_floor (by simpa using h1)
  have h2 : ((⌊η / q⌋₊ : ℕ) : ℝ) ≤ η / q := Nat.floor_le (by positivity)
  have h3 : η / q < ((⌊η / q⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs' : (1 : ℝ) ≤ ((⌊η / q⌋₊ : ℕ) : ℝ) := by exact_mod_cast hs
  have e : ∀ t : ℝ, Real.sqrt μ * (2 ^ n₀ * t) = q * t := fun t => by rw [hqdef]; ring
  refine ⟨⌊η / q⌋₊, hs, ?_, ?_⟩
  · rw [e]
    have h4 : η < (((⌊η / q⌋₊ : ℕ) : ℝ) + 1) * q := (div_lt_iff₀ hq).1 h3
    nlinarith
  · rw [e]
    have h4 : ((⌊η / q⌋₊ : ℕ) : ℝ) * q ≤ η := (le_div_iff₀ hq).1 h2
    linarith

/-- Total hole amplitude norm `∑_Y ∑_x ‖amp sg F Y x‖^2 = h * ∑_X ‖F X‖^2` when `F` is supported on `h`-element sets. -/
lemma sum_amp_sq_eq_h_mul {V : Type*} [Fintype V] [DecidableEq V]
    (sg : V → V → ℝ) (hsq : ∀ z x, sg z x * sg z x = 1) (h : ℕ) (F : Finset V → ℂ)
    (hF : ∀ X : Finset V, X.card ≠ h → F X = 0) :
    ∑ Y : Finset V, ∑ x : V, ‖amp sg F Y x‖ ^ 2 = (h : ℝ) * ∑ X : Finset V, ‖F X‖ ^ 2 := by
  have hterm : ∀ (Y : Finset V) (x : V),
      ‖amp sg F Y x‖ ^ 2 = if x ∈ Y then 0 else ‖F (insert x Y)‖ ^ 2 := by
    intro Y x
    unfold amp
    by_cases hx : x ∈ Y
    · simp [hx]
    · rw [ite_eq_right hx, ite_eq_right hx, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hprod : (∏ z ∈ Y, sg z x) ^ 2 = 1 := by
        rw [sq, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun z _ => hsq z x
      rw [hprod, one_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ x : V,
      ∑ Y : Finset V, (if x ∈ Y then (0 : ℝ) else ‖F (insert x Y)‖ ^ 2) =
      ∑ X : Finset V, if x ∈ X then ‖F X‖ ^ 2 else 0 := by
    intro x
    rw [← Finset.sum_filter (p := fun X => x ∈ X)]
    have hl : (∑ Y : Finset V, if x ∈ Y then (0 : ℝ) else ‖F (insert x Y)‖ ^ 2) =
        ∑ Y ∈ Finset.univ.filter fun Y : Finset V => x ∉ Y, ‖F (insert x Y)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun Y _ => by by_cases hx : x ∈ Y <;> simp [hx]
    rw [hl]
    refine Finset.sum_nbij' (fun Y => insert x Y) (fun X => X.erase x) ?_ ?_ ?_ ?_ ?_
    · intro Y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x Y⟩
    · intro X _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase x X⟩
    · intro Y hY; exact Finset.erase_insert (Finset.mem_filter.mp hY).2
    · intro X hX; exact Finset.insert_erase (Finset.mem_filter.mp hX).2
    · intro _ _; rfl
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun x : V => x ∈ X).card = X.card := by
    have : (Finset.univ.filter fun x : V => x ∈ X) = X := by ext x; simp
    rw [this]
  rw [hcard]
  by_cases hX : X.card = h
  · rw [hX]
  · rw [hF X hX]; simp


end RetainedExcess

/-! ### Extra algebraic & integrability helpers for `Sec7Lem71` -/

lemma blochVec_conj_coords (χ : Fin 2 → ℂ) :
    blochVec (fun i => conj (χ i)) 0 = nvec χ 0 ∧
    blochVec (fun i => conj (χ i)) 1 = -nvec χ 1 ∧
    blochVec (fun i => conj (χ i)) 2 = nvec χ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [blochVec, nvec, pauli, sigma, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    try ring

lemma sum_blochVec_conj_sq_eq {ι : Type*} (I_W : Finset ι) (α : ι → ℝ) (χ : ι → Fin 2 → ℂ) :
    ∑ a : Fin 3, (∑ c ∈ I_W, α c * blochVec (fun i => conj (χ c i)) a) ^ 2 =
      ∑ a : Fin 3, (∑ c ∈ I_W, α c * nvec (χ c) a) ^ 2 := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have h0 : ∀ c, blochVec (fun i => conj (χ c i)) 0 = nvec (χ c) 0 := fun c => (blochVec_conj_coords (χ c)).1
  have h1 : ∀ c, blochVec (fun i => conj (χ c i)) 1 = -nvec (χ c) 1 := fun c => (blochVec_conj_coords (χ c)).2.1
  have h2 : ∀ c, blochVec (fun i => conj (χ c i)) 2 = nvec (χ c) 2 := fun c => (blochVec_conj_coords (χ c)).2.2
  simp_rw [h0, h1, h2, mul_neg, Finset.sum_neg_distrib, neg_sq]

lemma blochVec_conj_norm_sq (z : Dir) :
    ∑ a : Fin 3, (blochVec (fun i => conj (dirVec z i)) a) ^ 2 = 1 := by
  have h := sum_blochVec_conj_sq_eq ({()} : Finset Unit) (fun _ => 1) (fun _ => dirVec z)
  simp only [Finset.sum_singleton, one_mul] at h
  rw [h]
  have hunit := dirVec_norm_sq_sum z
  rw [Fin.sum_univ_three]
  rw [Fin.sum_univ_two] at hunit
  simp [nvec, sigma, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  simp only [Complex.sq_norm, Complex.normSq_apply] at hunit
  nlinarith [hunit]

lemma cell_spinSq_integrand_integrable {V ι : Type} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (cell : V → ι) (X : Finset V) (I_W : Finset ι)
    (Ψ : Cfg V → ℂ) :
    let Dc (c : ι) := Finset.univ.filter fun x : V => cell x = c
    let B_flip (ω : ι → Label V) := Finset.univ.filter fun x : V => x ∈ (ω (cell x)).2
    Integrable (fun ω : ι → Label V =>
      ‖ampl cell X ω Ψ‖ ^ 2 *
        (∑ a : Fin 3,
          (∑ c ∈ I_W,
            ((((Dc c \ X).card : ℝ) / 2 - ((Dc c ∩ B_flip ω).card : ℝ) + 1) *
              nvec (dirVec (ω c).1) a)) ^ 2)) (allMeasure V ι) := by
  classical
  intro Dc B_flip
  obtain ⟨hmA, CA, hCA0, hCA⟩ := measurable_ampl_and_bound cell X Ψ
  have hmeas_dir : ∀ (k : Fin 2), Measurable (fun p : Label V => dirVec p.1 k) := fun k =>
    ((measurable_pi_apply k).comp measurable_dirVec).comp measurable_fst
  have hmeas_nvec : ∀ (a : Fin 3), Measurable (fun p : Label V => nvec (dirVec p.1) a) := fun a => by
    unfold nvec
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def]
    refine Complex.continuous_re.measurable.comp ?_
    refine Finset.measurable_sum _ fun i _ => ?_
    refine (Complex.continuous_conj.measurable.comp (hmeas_dir i)).mul ?_
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul (hmeas_dir j)
  have hmeas_card : ∀ (c : ι),
      Measurable (fun ω : ι → Label V => ((Dc c ∩ B_flip ω).card : ℝ)) := fun c => by
    have hcard_eq : ∀ ω : ι → Label V,
        ((Dc c ∩ B_flip ω).card : ℝ) = ∑ x ∈ Dc c, if x ∈ (ω c).2 then (1 : ℝ) else 0 := fun ω => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast congrArg Finset.card (by
        ext x
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Dc, B_flip]
        constructor
        · rintro ⟨hcx, hx⟩; exact ⟨hcx, hcx ▸ hx⟩
        · rintro ⟨hcx, hx⟩; exact ⟨hcx, hcx.symm ▸ hx⟩)
    simp_rw [hcard_eq]
    refine Finset.measurable_sum _ fun x _ => ?_
    have hset : MeasurableSet {ω : ι → Label V | x ∈ (ω c).2} :=
      ((show MeasurableSet {B : Finset V | x ∈ B} from by trivial).preimage measurable_snd).preimage
        (measurable_pi_apply c)
    exact Measurable.ite hset measurable_const measurable_const
  have hm_spin : Measurable (fun ω : ι → Label V =>
      ∑ a : Fin 3,
        (∑ c ∈ I_W,
          ((((Dc c \ X).card : ℝ) / 2 - ((Dc c ∩ B_flip ω).card : ℝ) + 1) *
            nvec (dirVec (ω c).1) a)) ^ 2) := by
    refine Finset.measurable_sum _ fun a _ => ?_
    refine (Finset.measurable_sum _ fun c _ => ?_).pow_const 2
    exact ((measurable_const.sub (hmeas_card c)).add measurable_const).mul
      ((hmeas_nvec a).comp (measurable_pi_apply c))
  have hm : Measurable (fun ω : ι → Label V =>
      ‖ampl cell X ω Ψ‖ ^ 2 *
        (∑ a : Fin 3,
          (∑ c ∈ I_W,
            ((((Dc c \ X).card : ℝ) / 2 - ((Dc c ∩ B_flip ω).card : ℝ) + 1) *
              nvec (dirVec (ω c).1) a)) ^ 2)) :=
    ((hmA.norm).pow_const 2).mul hm_spin
  have hnvec_le : ∀ (z : Dir) (a : Fin 3), |nvec (dirVec z) a| ≤ 1 := fun z a => by
    have h1 := blochVec_conj_norm_sq z
    have h2 : (nvec (dirVec z) a) ^ 2 ≤ 1 := by
      have h3 := sum_blochVec_conj_sq_eq ({()} : Finset Unit) (fun _ => 1) (fun _ => dirVec z)
      simp only [Finset.sum_singleton, one_mul] at h3
      rw [h3] at h1
      have hle := Finset.single_le_sum (f := fun b : Fin 3 => (nvec (dirVec z) b) ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ a)
      linarith
    have hsq : |nvec (dirVec z) a| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs, one_pow]; exact h2
    nlinarith [abs_nonneg (nvec (dirVec z) a)]
  let M_spin : ℝ := 3 * (∑ c ∈ I_W, (((Dc c \ X).card : ℝ) / 2 + (Dc c).card + 1)) ^ 2
  refine integrable_of_measurable_bounded hm ⟨CA ^ 2 * M_spin, fun ω => ?_⟩
  have hnn : 0 ≤ ‖ampl cell X ω Ψ‖ ^ 2 *
      (∑ a : Fin 3,
        (∑ c ∈ I_W,
          ((((Dc c \ X).card : ℝ) / 2 - ((Dc c ∩ B_flip ω).card : ℝ) + 1) *
            nvec (dirVec (ω c).1) a)) ^ 2) :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [abs_of_nonneg hnn]
  have hA2 : ‖ampl cell X ω Ψ‖ ^ 2 ≤ CA ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hCA ω) 2
  have hS2 : (∑ a : Fin 3,
        (∑ c ∈ I_W,
          ((((Dc c \ X).card : ℝ) / 2 - ((Dc c ∩ B_flip ω).card : ℝ) + 1) *
            nvec (dirVec (ω c).1) a)) ^ 2) ≤ M_spin := by
    have ha : ∀ a : Fin 3,
        (∑ c ∈ I_W,
          ((((Dc c \ X).card : ℝ) / 2 - ((Dc c ∩ B_flip ω).card : ℝ) + 1) *
            nvec (dirVec (ω c).1) a)) ^ 2 ≤
        (∑ c ∈ I_W, (((Dc c \ X).card : ℝ) / 2 + (Dc c).card + 1)) ^ 2 := fun a => by
      have habs : |∑ c ∈ I_W,
          ((((Dc c \ X).card : ℝ) / 2 - ((Dc c ∩ B_flip ω).card : ℝ) + 1) *
            nvec (dirVec (ω c).1) a)| ≤
          ∑ c ∈ I_W, (((Dc c \ X).card : ℝ) / 2 + (Dc c).card + 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [abs_mul]
        have h1 : |(((Dc c \ X).card : ℝ) / 2 - ((Dc c ∩ B_flip ω).card : ℝ) + 1)| ≤
            ((Dc c \ X).card : ℝ) / 2 + (Dc c).card + 1 := by
          have hcard : ((Dc c ∩ B_flip ω).card : ℝ) ≤ (Dc c).card := by
            exact_mod_cast Finset.card_le_card Finset.inter_subset_left
          rw [abs_le]
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Dc c \ X).card,
            Nat.cast_nonneg (α := ℝ) (Dc c ∩ B_flip ω).card]
        calc |(((Dc c \ X).card : ℝ) / 2 - ((Dc c ∩ B_flip ω).card : ℝ) + 1)| * |nvec (dirVec (ω c).1) a|
            ≤ (((Dc c \ X).card : ℝ) / 2 + (Dc c).card + 1) * 1 :=
              mul_le_mul h1 (hnvec_le _ _) (abs_nonneg _) (by positivity)
          _ = ((Dc c \ X).card : ℝ) / 2 + (Dc c).card + 1 := mul_one _
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at hsq
    calc ∑ a : Fin 3, _ ≤ ∑ _a : Fin 3, (∑ c ∈ I_W, (((Dc c \ X).card : ℝ) / 2 + (Dc c).card + 1)) ^ 2 :=
          Finset.sum_le_sum fun a _ => ha a
      _ = M_spin := by simp [M_spin]
  exact mul_le_mul hA2 hS2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

end HubbardSurface.Sec7Lem
