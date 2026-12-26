-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Strong Repulsion Gives the Holes in the Hubbard Model the Energy of a Liquid Drop at Every Light Doping

Theorem 1.1, Corollaries 1.2, 1.3 and 1.4, Theorem 1.5 and Corollary 1.6 of
the paper by Dave Goel, version 1. This file imports only Mathlib. The shared
Hubbard definitions come from the preceding paper in the series. Section numbers inside
HubbardCoexistence through HubbardFerro refer to the respective earlier papers.
Energy and state descriptions use U > 0 and integer 0 ≤ h ≤ N unless specified otherwise.
For h > N natural subtraction N - h gives zero. Normalized observables use zero for division by zero.
-/

@[expose] public section
noncomputable section
namespace HubbardCoexistence

/-! ## The model -/
section ModelPart

/-- Spatial dimension of the hypercubic lattice `Λ = (ℤ / Lℤ)^d`: `d = 2` (square) or `d = 3` (simple cubic). -/
inductive Dim where
  | d2
  | d3
  deriving DecidableEq, Repr

/-- Natural-number dimension `2` or `3`. -/
def Dim.toNat : Dim → ℕ
  | .d2 => 2
  | .d3 => 3

/-- Real-number dimension `2` or `3`. -/
def Dim.toReal : Dim → ℝ
  | .d2 => 2
  | .d3 => 3

/-- Which of the two Hamiltonians is considered: centered repulsive Hubbard or projected `t-J`. -/
inductive Model where
  | hubbard
  | tJ
  deriving DecidableEq, Repr

/-- Admissible even torus side length `L ≥ 4` (Section 1.1). -/
def IsEvenTorusSize (L : ℕ) : Prop :=
  4 ≤ L ∧ Even L

/-- Number of lattice sites `N = L^d` on the torus `Λ = (ℤ / Lℤ)^d`, for `L ≥ 1`. -/
def torusSites (d : Dim) (L : ℕ) : ℕ :=
  L ^ d.toNat

/-- Effective antiferromagnetic exchange coupling `J = 4 / U` in unit-hopping convention `t = 1`, for `U > 0`. -/
def exchangeJ (U : ℝ) : ℝ :=
  4 / U

/-- The length scale `R = J^{-1 / (d + 2)} = (4 / U)^{-1 / (d + 2)}`, for `U > 0`. -/
def polaronR (d : Dim) (U : ℝ) : ℝ :=
  (exchangeJ U) ^ (-(1 : ℝ) / (d.toReal + 2))

/-- Hole density `δ = h / N` on `Λ = (ℤ / Lℤ)^d`, for `L ≥ 1` and `h ≤ N`. -/
def holeDensity (d : Dim) (L h : ℕ) : ℝ :=
  (h : ℝ) / (torusSites d L : ℝ)

/-- Hubbard excess energy `X_h = E_h - E_0 - h (U / 2 - 2 d)`. -/
def excessX (d : Dim) (E_h E_0 U : ℝ) (h : ℕ) : ℝ :=
  E_h - E_0 - (h : ℝ) * (U / 2 - 2 * d.toReal)

/-- Projected `t-J` excess energy `Y_h = F_h - F_0 + 2 d h`. -/
def excessY (d : Dim) (F_h F_0 : ℝ) (h : ℕ) : ℝ :=
  F_h - F_0 + 2 * d.toReal * (h : ℝ)
end ModelPart

/-! ## Fermionic Fock space and the Hubbard and projected `t-J` Hamiltonians (Section 1.1) -/
section FockPart
open scoped BigOperators InnerProductSpace
section Fermions
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fermionic Fock space over the orbitals `ι`, in the occupation-number basis: the basis vector
of `S : Finset ι` has exactly the orbitals in `S` occupied. -/
abbrev Fock (ι : Type*) [Fintype ι] : Type _ := EuclideanSpace ℂ (Finset ι)

/-- Exchange sign of two orbitals in a fixed enumeration of `ι`. -/
def orbSign (k i : ι) : ℝ :=
  if Fintype.equivFin ι k < Fintype.equivFin ι i then -1 else 1

/-- Jordan--Wigner sign `(-1)^{number of occupied orbitals of S before i}`. -/
def jwSign (i : ι) (S : Finset ι) : ℝ := ∏ k ∈ S, orbSign k i

/-- Annihilation operator `c_i`. -/
def annihilate (i : ι) : Module.End ℂ (Fock ι) where
  toFun ψ := WithLp.toLp 2 fun S => if i ∈ S then 0 else (jwSign i S : ℂ) * ψ (insert i S)
  map_add' ψ χ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_add]
  map_smul' z ψ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_left_comm]

/-- Creation operator `c_i†`, the adjoint of `c_i`. -/
def create (i : ι) : Module.End ℂ (Fock ι) := LinearMap.adjoint (annihilate i)

/-- Vectors with exactly `n` electrons. -/
def electronSector (ι : Type*) [Fintype ι] (n : ℕ) : Submodule ℂ (Fock ι) where
  carrier := {ψ | ∀ S : Finset ι, S.card ≠ n → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- The infimum of the real part of `⟨ψ, A ψ⟩` over unit vectors of `K`. For a self-adjoint `A`, like the
Hamiltonians below, `⟨ψ, A ψ⟩` is real, and this is the ground energy of `A` on the subspace `K`. By the
convention for `sInf ∅` a zero sector gives `0`. This can occur at initial indices in
Corollary 1.6, whose conclusion holds on a tail with `1 ≤ h ≤ N`. -/
def groundEnergy (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι)) : ℝ :=
  sInf {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re}
end Fermions
section Lattice
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Electron number `n_x = ∑_σ c†_{xσ} c_{xσ}`. -/
def siteNumber (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, create (x, σ) * annihilate (x, σ)

/-- Nearest-neighbour hopping with unit amplitude,
`V_hop = -∑_{⟨xy⟩,σ} (c†_{xσ} c_{yσ} + c†_{yσ} c_{xσ})`, written as a sum over ordered pairs. -/
def hoppingOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  -∑ x : V, ∑ y : V, if G.Adj x y then
      ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0

/-- Centered Hubbard Hamiltonian `H = V_hop + (U/2) ∑_x (n_x - 1)^2`, repulsive for `U > 0`. -/
def hubbardOp (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  hoppingOp G + ((U / 2 : ℝ) : ℂ) • ∑ x : V, (siteNumber x - 1) ^ 2

/-- The three Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- Local spin component `S^a_x = ∑_{σ,τ} c†_{xσ} (σ^a_{στ} / 2) c_{xτ}`. It vanishes on empty and on
doubly occupied sites. -/
def spinOp (a : Fin 3) (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, ∑ τ : Fin 2, (pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))

/-- Projection onto single occupation of `x`, as the polynomial `n_x (2 - n_x)`. -/
def singleOp (x : V) : Module.End ℂ (Fock (V × Fin 2)) := siteNumber x * (2 - siteNumber x)

/-- Singlet projection `P_{xy}` of two distinct sites: zero unless both are singly occupied, and
`1/4 - S_x · S_y` there. -/
def singletOp (x y : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  (1 / 4 : ℂ) • (singleOp x * singleOp y) - ∑ a : Fin 3, spinOp a x * spinOp a y

/-- An occupation set without doubly occupied sites. -/
def NoDouble (S : Finset (V × Fin 2)) : Prop := ∀ x : V, ¬((x, 0) ∈ S ∧ (x, 1) ∈ S)

instance : DecidablePred (NoDouble (V := V)) := fun S => by unfold NoDouble; infer_instance

/-- The projected space without double occupation. -/
def projectedSpace (V : Type*) [Fintype V] [DecidableEq V] :
    Submodule ℂ (Fock (V × Fin 2)) where
  carrier := {ψ | ∀ S : Finset (V × Fin 2), ¬NoDouble S → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- The projection `Π` onto `projectedSpace`. -/
def projectionOp (V : Type*) [Fintype V] [DecidableEq V] :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun S => if NoDouble S then ψ S else 0
  map_add' ψ χ := by
    ext S
    by_cases h : NoDouble S <;> simp [h]
  map_smul' z ψ := by
    ext S
    by_cases h : NoDouble S <;> simp [h]

/-- Projected `t-J` Hamiltonian `H_{tJ} = Π V_hop Π - J ∑_{⟨xy⟩} P_{xy}`. The sum over unoriented
bonds is written as half the sum over ordered pairs. -/
def tJOp (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) : Module.End ℂ (Fock (V × Fin 2)) :=
  projectionOp V * hoppingOp G * projectionOp V -
    ((J / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V, if G.Adj x y then singletOp x y else 0

/-- Hubbard ground energy with `n` electrons on the finite graph `G`, for `n ≤ 2 |V|`. -/
def hubbardEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (hubbardOp G U) (electronSector (V × Fin 2) n)

/-- Projected `t-J` ground energy with `n` electrons on the finite graph `G`, for `n ≤ |V|`. -/
def tJEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (tJOp G J) (projectedSpace V ⊓ electronSector (V × Fin 2) n)
end Lattice
section Torus

/-- Sites of the periodic lattice `(ℤ / Lℤ)^d`, for `L ≥ 1`. -/
abbrev Site (d L : ℕ) : Type := Fin d → ZMod L

/-- Nearest-neighbour graph of `(ℤ / Lℤ)^d`. -/
def torusGraph (d L : ℕ) : SimpleGraph (Site d L) where
  Adj x y := x ≠ y ∧ ∃ j : Fin d, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hj => hj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (d L : ℕ) : DecidableRel (torusGraph d L).Adj := fun x y => by
  unfold torusGraph; infer_instance
variable (d : Dim) (L : ℕ) [NeZero L] (U : ℝ)

/-- Hubbard ground energy `E_h` at `N - h` electrons on `(ℤ / Lℤ)^d`, for `h ≤ N`. (For `h > N` the
truncated subtraction gives zero electrons.) -/
def torusE (h : ℕ) : ℝ := hubbardEnergy (torusGraph d.toNat L) U (torusSites d L - h)

/-- Projected `t-J` ground energy `F_h` at `h` holes and `J = 4 / U` on `(ℤ / Lℤ)^d`, for `U > 0` and `h ≤ N`. -/
def torusF (h : ℕ) : ℝ := tJEnergy (torusGraph d.toNat L) (exchangeJ U) (torusSites d L - h)

/-- `X_h = E_h - E_0 - h (U/2 - 2d)`. -/
def torusX (h : ℕ) : ℝ := excessX d (torusE d L U h) (torusE d L U 0) U h

/-- `Y_h = F_h - F_0 + 2 d h`. -/
def torusY (h : ℕ) : ℝ := excessY d (torusF d L U h) (torusF d L U 0) h
end Torus
end FockPart

/-! ## The exchange density (Section 1.1) -/
section ExchangePart
open scoped BigOperators
section Exchange
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum of the singlet projections over the unoriented bonds of `G`. -/
def exchangeOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  ((1 / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V, if G.Adj x y then singletOp x y else 0

/-- `A(G)`: the maximum of the exchange sum over unit vectors with one electron on every site, written
as minus the ground energy of its negative. -/
def undopedMax (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  -groundEnergy (-exchangeOp G)
    (projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V))
end Exchange

/-- The exchange density on even tori. The library proves that this limit superior is a positive limit for both dimensions. -/
def exchangeDensity (d : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ => undopedMax (torusGraph d (2 * n + 4)) / ((2 * n + 4 : ℕ) : ℝ) ^ d)
    Filter.atTop
end ExchangePart

/-! ## Ground states -/
section StatesPart
open scoped BigOperators InnerProductSpace
section Vectors
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expectation `tr (A ρ)` of a self-adjoint operator in the state with density operator `ρ`. -/
def stateExpect (A ρ : Module.End ℂ (Fock ι)) : ℝ := (LinearMap.trace ℂ (Fock ι) (A * ρ)).re

/-- Ground states of a self-adjoint operator `A` on `K`, pure or mixed: positive operators `ρ` of trace one that are carried by
`K` and have the lowest expectation of `A`. -/
def IsGroundState (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (ρ : Module.End ℂ (Fock ι)) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock ι) ρ = 1 ∧ LinearMap.range ρ ≤ K ∧
    stateExpect A ρ = groundEnergy A K
end Vectors
end StatesPart
end HubbardCoexistence
namespace HubbardDoping

/-- The volume of the unit ball in dimension `d`. -/
def Weyl.ballVol (d : ℕ) : ℝ := (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
end HubbardDoping
namespace HubbardTexture

/-- Momentum space `ℝ^d`. -/
abbrev Mom (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)
end HubbardTexture
namespace HubbardPlane
open MeasureTheory
open HubbardTexture (Mom)

/-- The measure `dp / (2π)^d` on `ℝ^d`. -/
def momMeasure (d : ℕ) : Measure (Mom d) := ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹ • volume
end HubbardPlane
namespace HubbardFerro
open Filter Topology MeasureTheory HubbardCoexistence HubbardDoping
open HubbardTexture (Mom)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

/-! ## The Hubbard and projected `t-J` models (Section 1.1) -/
section Models
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Double-occupancy projection `n_{x↑} n_{x↓}` at site `x`. -/
def doubleOp (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  (create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))) *
    (create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2)))

/-- The Hubbard Hamiltonian `H = -∑_{⟨x,y⟩,σ} (c*_{xσ} c_{yσ} + c*_{yσ} c_{xσ}) + U ∑_x n_{x↑} n_{x↓}`
in the uncentered convention. On a fixed electron-number sector it differs from the centered Hamiltonian
`HubbardCoexistence.hubbardOp` by an additive constant, so both have the exact same ground states. -/
def hubbardModelOp (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  hoppingOp G + (U : ℂ) • ∑ x : V, doubleOp x

/-- Ground states, pure or mixed, of the Hubbard Hamiltonian `H` on `(ℤ / Lℤ)^d` with `N - h` electrons. -/
def IsHubbardGround (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  IsGroundState (hubbardModelOp (torusGraph d.toNat L) U)
    (electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ρ

/-- Ground states, pure or mixed, of the projected `t-J` Hamiltonian `H_{tJ}` (`J = 4/U`) with `N - h` electrons. -/
def IsTJGround (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  IsGroundState (tJOp (torusGraph d.toNat L) (exchangeJ U))
    (projectedSpace (Site d.toNat L) ⊓ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ρ

/-- Ground states, pure or mixed, of the infinite-repulsion projected model (`U = ∞`, `J = 0`) with `N - h` electrons. -/
def IsInfUGround (d : Dim) (L : ℕ) [NeZero L] (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  IsGroundState (tJOp (torusGraph d.toNat L) 0)
    (projectedSpace (Site d.toNat L) ⊓ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ρ

/-- States, pure or mixed, of the projected model with `h` holes (`N - h` electrons) whose `H_{tJ}` energy
exceeds the ground energy `F_h` by at most `η`. -/
def IsNearTJGround (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) (η : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) ρ = 1 ∧
    LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) ∧
    stateExpect (tJOp (torusGraph d.toNat L) (exchangeJ U)) ρ ≤ torusF d L U h + η

/-- States, pure or mixed, of the projected model with `h` holes whose `U = ∞` kinetic energy
exceeds the ground energy at `J = 0` by at most `η`. -/
def IsNearInfUGround (d : Dim) (L : ℕ) [NeZero L] (h : ℕ) (η : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) ρ = 1 ∧
    LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) ∧
    stateExpect (tJOp (torusGraph d.toNat L) 0) ρ ≤
      tJEnergy (torusGraph d.toNat L) 0 (torusSites d L - h) + η
end Models

/-! ## Continuum Fermi constants -/
section Constants

/-- Volume `τ_d` of the unit ball in `ℝ^d`: `τ_2 = π`, `τ_3 = 4π / 3`. -/
def unitBallVol : Dim → ℝ
  | .d2 => Real.pi
  | .d3 => 4 * Real.pi / 3

/-- The semiclassical constant `L_{1,d} = (1 / (1 + d/2)) * τ_d / (2π)^d`. -/
def fermiL1 (d : Dim) : ℝ :=
  (1 + d.toReal / 2)⁻¹ * (unitBallVol d / (2 * Real.pi) ^ d.toNat)

/-- Density `ϱ(m) = (τ_d / (2π)^d) m^{d/2}` of spinless fermions with Fermi energy `m ≥ 0` in `ℝ^d`. -/
def fermiDensity (d : Dim) (m : ℝ) : ℝ :=
  (unitBallVol d / (2 * Real.pi) ^ d.toNat) * m ^ (d.toReal / 2)

/-- The constant `κ_d > 0` satisfying `L_{1,d} κ_d^{1 + d/2} = a`. -/
def kappaConst (d : Dim) : ℝ :=
  (exchangeDensity d.toNat / fermiL1 d) ^ (2 / (d.toReal + 2))

/-- The critical scaled hole density `ρ_* = ϱ(κ_d)`. -/
def rhoStarConst (d : Dim) : ℝ :=
  fermiDensity d (kappaConst d)

/-- Ferromagnetic volume fraction `p = min(1, c / ρ_*)` for `c > 0`. -/
def ferroFrac (d : Dim) (c : ℝ) : ℝ :=
  min 1 (c / rhoStarConst d)

/-- Scaled Fermi energy `m_c` for `c > 0`: `κ_d` if `c ≤ ρ_*`, and the solution of `ϱ(m_c) = c` if `c ≥ ρ_*`. -/
def fermiEnergy (d : Dim) (c : ℝ) : ℝ :=
  if c ≤ rhoStarConst d then kappaConst d
  else (c * (2 * Real.pi) ^ d.toNat / unitBallVol d) ^ (2 / d.toReal)

/-- Scaled Fermi energy `m_∞` for `c = ∞` or `U = ∞`, satisfying `ϱ(m_∞) = 1`. -/
def fermiEnergyInf (d : Dim) : ℝ :=
  ((2 * Real.pi) ^ d.toNat / unitBallVol d) ^ (2 / d.toReal)
end Constants

/-! ## Torus geometry, spin correlations, boxes, and empty-site operators -/
section GeometryAndOps

/-- For `L ≥ 1`, the symmetric integer representative of `a : ZMod L` in `(-L/2, L/2]`. -/
def torusCoord {L : ℕ} (a : ZMod L) : ℤ :=
  if 2 * a.val ≤ L then (a.val : ℤ) else (a.val : ℤ) - (L : ℤ)

/-- For `L ≥ 1`, the Euclidean distance `|y|` of `y` from `0` on the torus `(ℤ / Lℤ)^d`. -/
def torusDist {d L : ℕ} (y : Site d L) : ℝ :=
  Real.sqrt (∑ j : Fin d, ((min (y j).val (L - (y j).val) : ℕ) : ℝ) ^ 2)

/-- Spin inner product operator `S_x · S_y = ∑_{a=1}^3 S^a_x S^a_y`. -/
def spinDotOp {V : Type*} [Fintype V] [DecidableEq V] (x y : V) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ a : Fin 3, spinOp a x * spinOp a y

/-- Translation-averaged spin correlation `(1 / N) ∑_{x ∈ Λ} ⟨S_x · S_{x + y}⟩`. -/
def avgSpinDot {d : Dim} {L : ℕ} [NeZero L]
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) (y : Site d.toNat L) : ℝ :=
  ((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L, stateExpect (spinDotOp x (x + y)) ρ

/-- The window box `W_ℓ(x)` of side `ℓ R` around `x` on `(ℤ / Lℤ)^d`. -/
def windowBox (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (x : Site d.toNat L) :
    Finset (Site d.toNat L) :=
  Finset.univ.filter fun y => ∀ j : Fin d.toNat, |(torusCoord (y j - x j) : ℝ)| ≤ ℓ * R / 2

/-- Coordinatewise lift of a torus subset `S ⊆ (ℤ / Lℤ)^d` around `center` into `ℤ^d`
using shortest representatives `torusCoord (y j - center j) ∈ (-L/2, L/2]`. -/
def liftTorusBox (d : Dim) (L : ℕ) [NeZero L] (center : Site d.toNat L)
    (S : Finset (Site d.toNat L)) : Finset (Fin d.toNat → ℤ) :=
  S.image fun y j => torusCoord (y j - center j)

/-- Component `a` of the total spin `S_W = ∑_{x ∈ W} S_x` of a box `W`. -/
def boxSpinComp {V : Type*} [Fintype V] [DecidableEq V] (W : Finset V) (a : Fin 3) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ x ∈ W, spinOp a x

/-- Squared total spin `S_W^2 = ∑_{a=1}^3 (S_W^a)^2` of a box `W`. -/
def boxSpinSq {V : Type*} [Fintype V] [DecidableEq V] (W : Finset V) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ a : Fin 3, boxSpinComp W a * boxSpinComp W a

/-- Projection `p_x` onto the event that site `x` is empty (no electron of either spin). -/
def emptyOp {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  (1 - create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))) *
    (1 - create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2)))

/-- Projection `1_A` onto the event `A` that there is at least one empty site in `W`. -/
def hasHoleOp {V : Type*} [Fintype V] [DecidableEq V] (W : Finset V) :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun S =>
    if ∃ x ∈ W, (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then ψ S else 0
  map_add' ψ χ := by
    ext S
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' z ψ := by
    ext S
    simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

/-- Number of empty sites `∑_{x ∈ W} p_x` in a box `W`. -/
def windowEmptyCount {V : Type*} [Fintype V] [DecidableEq V] (W : Finset V) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ x ∈ W, emptyOp x

/-- Translation-averaged normalized squared spin `E[⟨S_W^2⟩ / ((1/2)|W|)^2]` over uniform `x ∈ Λ`. -/
def avgBoxSpinNorm (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : ℝ :=
  ((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L,
    stateExpect (boxSpinSq (windowBox d L R ℓ x)) ρ /
      ((1 / 2 : ℝ) * ((windowBox d L R ℓ x).card : ℝ)) ^ 2

/-- Translation-averaged `E[⟨1_A S_W^2⟩ / ((1/2)|W|)^2]` over uniform `x ∈ Λ`. -/
def avgEventASpinNorm (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : ℝ :=
  ((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L,
    stateExpect (hasHoleOp (windowBox d L R ℓ x) * boxSpinSq (windowBox d L R ℓ x)) ρ /
      ((1 / 2 : ℝ) * ((windowBox d L R ℓ x).card : ℝ)) ^ 2

/-- Translation-averaged probability `E[⟨1_A⟩]` that `W_ℓ(x)` contains at least one empty site. -/
def avgEventAProb (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : ℝ :=
  ((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L,
    stateExpect (hasHoleOp (windowBox d L R ℓ x)) ρ

/-- Translation-averaged mean number of empty sites in `W_ℓ(x)`. -/
def avgWindowEmptyCount (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : ℝ :=
  ((torusSites d L : ℝ))⁻¹ * ∑ x : Site d.toNat L,
    stateExpect (windowEmptyCount (windowBox d L R ℓ x)) ρ
end GeometryAndOps

/-! ## Finite point configurations and the determinantal point process of `1(-Δ < m)` -/
section PointProcess

/-- The closed cube `[-ℓ/2, ℓ/2]^d` in `ℝ^d`. -/
def Cube (d : ℕ) (ℓ : ℝ) : Type :=
  {y : Fin d → ℝ // ∀ j : Fin d, |y j| ≤ ℓ / 2}

instance (d : ℕ) (ℓ : ℝ) : TopologicalSpace (Cube d ℓ) :=
  inferInstanceAs (TopologicalSpace {y : Fin d → ℝ // ∀ j : Fin d, |y j| ≤ ℓ / 2})

instance (d : ℕ) (ℓ : ℝ) : MeasurableSpace (Cube d ℓ) :=
  Subtype.instMeasurableSpace

/-- Equivalence of `k`-tuples up to permutation of coordinates. -/
def symSetoid (X : Type*) (k : ℕ) : Setoid (Fin k → X) where
  r f g := ∃ σ : Equiv.Perm (Fin k), f ∘ σ = g
  iseqv :=
    { refl := fun f => ⟨Equiv.refl _, rfl⟩
      symm := fun ⟨σ, h⟩ => ⟨σ.symm, by rw [← h, Function.comp_assoc, Equiv.self_comp_symm]; rfl⟩
      trans := fun ⟨σ, h₁⟩ ⟨τ, h₂⟩ => ⟨τ.trans σ, by rw [← h₂, ← h₁]; rfl⟩ }

/-- Space of finite point configurations (finite counting measures) in `[-ℓ/2, ℓ/2]^d`,
equipped with the disjoint-union quotient topology (homeomorphic to the weak/vague topology
on finite counting measures on the compact cube). -/
abbrev PointConfig (d : ℕ) (ℓ : ℝ) : Type :=
  (k : ℕ) × Quotient (symSetoid (Cube d ℓ) k)

instance (d : ℕ) (ℓ : ℝ) : MeasurableSpace (PointConfig d ℓ) :=
  borel (PointConfig d ℓ)

instance (d : ℕ) (ℓ : ℝ) : BorelSpace (PointConfig d ℓ) := ⟨rfl⟩

/-- The empty point configuration in `[-ℓ/2, ℓ/2]^d`. -/
def emptyConfig (d : ℕ) (ℓ : ℝ) : PointConfig d ℓ :=
  ⟨0, Quotient.mk (symSetoid (Cube d ℓ) 0) Fin.elim0⟩

/-- The `n`-point factorial sum `∑_{i_1, ..., i_n distinct} φ(y_{i_1}, ..., y_{i_n})` on a point configuration. -/
def factorialSum {d n : ℕ} {ℓ : ℝ} (φ : (Fin n → Cube d ℓ) → ℂ) (ξ : PointConfig d ℓ) : ℂ :=
  Quotient.liftOn ξ.2 (fun x : Fin ξ.1 → Cube d ℓ => ∑ f : Fin n ↪ Fin ξ.1, φ (x ∘ f)) (by
    intro x y hxy
    rcases hxy with ⟨σ, hσ⟩
    let e : (Fin n ↪ Fin ξ.1) ≃ (Fin n ↪ Fin ξ.1) :=
      { toFun := fun f => f.trans σ.toEmbedding
        invFun := fun f => f.trans σ.symm.toEmbedding
        left_inv := fun f => by ext i; simp
        right_inv := fun f => by ext i; simp }
    refine (Equiv.sum_comp e (fun f => φ (x ∘ f))).symm.trans ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    have hcomp : x ∘ ⇑(e f) = y ∘ ⇑f := by
      funext i
      exact congrFun hσ (f i)
    rw [hcomp])

/-- The integral kernel `F_∞(z) = ∫_{|p|^2 < m} e^{i p·z} dp / (2π)^d` of the Fermi projection
`1(-Δ < m)` in `L^2(ℝ^d)`. -/
def fermiKernel (d : Dim) (m : ℝ) (z : Fin d.toNat → ℝ) : ℂ :=
  ∫ p : Mom d.toNat,
    (if ‖p‖ ^ 2 < m then Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ)) else 0)
    ∂(HubbardPlane.momMeasure d.toNat)

/-- The Lebesgue measure restricted to the cube `[-ℓ/2, ℓ/2]^d`, pulled back to `Cube d ℓ`. -/
def cubeMeasure (d : ℕ) (ℓ : ℝ) : Measure (Cube d ℓ) :=
  Measure.comap Subtype.val (volume : Measure (Fin d → ℝ))

/-- A probability measure `μ` on `PointConfig d.toNat ℓ` is the determinantal point process of the
projection `1(-Δ < m)` in `L^2(ℝ^d)` if for every `n ≥ 1` and every continuous
`φ : (Fin n → Cube d.toNat ℓ) → ℂ`, the factorial sum is integrable and its integral equals
`∫ φ(y_1, ..., y_n) det(F_∞(y_a - y_b))_{a,b} dy_1 ⋯ dy_n`. -/
def IsDeterminantalProcess (d : Dim) (m ℓ : ℝ)
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ)) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (φ : (Fin n → Cube d.toNat ℓ) → ℂ), Continuous φ →
    Integrable (factorialSum φ) (μ : Measure (PointConfig d.toNat ℓ)) ∧
    ∫ ξ, factorialSum φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) =
      ∫ y : Fin n → Cube d.toNat ℓ,
        φ y * (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det
        ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ)

/- The comparison below uses the finite occupation probabilities directly. -/

/-- Probability of occupation basis configuration `S` in a density operator `ρ`. -/
def basisProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Module.End ℂ (Fock ι)) (S : Finset ι) : ℝ :=
  (⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ).re

/-- Probability that the exact set of empty sites (hole positions) equals `X` in state `ρ`. -/
def holeSetProb {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : Module.End ℂ (Fock (V × Fin 2))) (X : Finset V) : ℝ :=
  ∑ S : Finset (V × Fin 2),
    if (Finset.univ.filter fun y : V => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) = X
    then basisProb ρ S else 0

lemma basisProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Module.End ℂ (Fock ι)} (hpos : ρ.IsPositive) (S : Finset ι) :
    0 ≤ basisProb ρ S := by
  unfold basisProb
  exact hpos.re_inner_nonneg_right (EuclideanSpace.single S (1 : ℂ))

lemma sum_basisProb_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Module.End ℂ (Fock ι)} (htr : LinearMap.trace ℂ (Fock ι) ρ = 1) :
    ∑ S : Finset ι, basisProb ρ S = 1 := by
  let b := (EuclideanSpace.basisFun (Finset ι) ℂ).toBasis
  have htr' := LinearMap.trace_eq_matrix_trace ℂ b ρ
  rw [htr, Matrix.trace] at htr'
  have hdiag : ∀ S : Finset ι, Matrix.diag (LinearMap.toMatrix b b ρ) S =
      ⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ := fun S => by
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  simp_rw [hdiag] at htr'
  have hre := congrArg Complex.re htr'.symm
  rw [Complex.re_sum, Complex.one_re] at hre
  exact hre
end PointProcess
end HubbardFerro

namespace HubbardSurface

section WindowModel
set_option backward.proofsInPublic true

-- Use the same numerical and scalar-action instances in both modules.
local instance two_neZero : NeZero (1 + 1 : ℕ) := Nat.instNeZeroSucc
local instance two_lower : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

/-- For `h ≤ N`, the Hubbard ground energy `E_{-h}` at `N + h` electrons. For `h > N` this sector is zero. -/
def torusEMinus (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) : ℝ :=
  hubbardEnergy (torusGraph d.toNat L) U (torusSites d L + h)

lemma polaronR_pos (d : Dim) {U : ℝ} (hU : 0 < U) : 0 < polaronR d U := by
  unfold polaronR exchangeJ
  exact Real.rpow_pos_of_pos (div_pos (by norm_num) hU) _

/-- For `L ≥ 1`, the maximum-norm distance `|x - y|_∞` on the torus `(ℤ / Lℤ)^d`. -/
def torusMaxDist {d L : ℕ} (x y : Site d L) : ℕ :=
  Finset.univ.sup fun j : Fin d => min (x j - y j).val (L - (x j - y j).val)

/-- Set of empty sites (holes) in an occupation configuration `S`. -/
def emptySites {V : Type*} [Fintype V] [DecidableEq V] (S : Finset (V × Fin 2)) : Finset V :=
  Finset.univ.filter fun x : V => (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S

/-- For `r ≥ 0`, count holes at maximum-norm distance at most `r` from `x`, including `x` if empty. Negative radii give zero. -/
def nearbyHoleCount {d L : ℕ} [NeZero L] (r : ℝ) (S : Finset (Site d L × Fin 2)) (x : Site d L) : ℕ :=
  ((emptySites S).filter fun y => (torusMaxDist x y : ℝ) ≤ r).card

/-- Number of holes of `S` that have strictly fewer than `H` holes within distance `r`. -/
def isolatedHoleCount {d L : ℕ} [NeZero L] (r H : ℝ) (S : Finset (Site d L × Fin 2)) : ℕ :=
  ((emptySites S).filter fun x => (nearbyHoleCount r S x : ℝ) < H).card

/-- Expected number of holes in state `ρ` with fewer than `H` holes within maximum-norm distance `r`. -/
def expectedIsolatedHoles {d L : ℕ} [NeZero L] (r H : ℝ)
    (ρ : Module.End ℂ (Fock (Site d L × Fin 2))) : ℝ :=
  ∑ S : Finset (Site d L × Fin 2), basisProb ρ S * (isolatedHoleCount r H S : ℝ)

/-- For `L ≥ 1`, the half-open symmetric integer representative of `a : ZMod L` in `[-L/2, L/2)`. -/
def windowCoord {L : ℕ} (a : ZMod L) : ℤ :=
  if 2 * a.val < L then (a.val : ℤ) else (a.val : ℤ) - (L : ℤ)

/-- For `R, ℓ > 0`, the half-open box `W = x₀ + (R [-ℓ/2, ℓ/2)^d ∩ ℤ^d)` of side `ℓ R` around `x₀` on `(ℤ / Lℤ)^d`. -/
def typicalWindowBox (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (x₀ : Site d.toNat L) :
    Finset (Site d.toNat L) :=
  Finset.univ.filter fun y =>
    ∀ j : Fin d.toNat,
      -(ℓ * R / 2) ≤ (windowCoord (y j - x₀ j) : ℝ) ∧
        (windowCoord (y j - x₀ j) : ℝ) < ℓ * R / 2

/-- Rescaled point configuration of the other holes in `W = typicalWindowBox d L R ℓ x₀`. -/
def otherWindowHoleConfig (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (x₀ : Site d.toNat L) (S : Finset (Site d.toNat L × Fin 2)) : PointConfig d.toNat ℓ :=
  let H := (typicalWindowBox d L R ℓ x₀).filter fun y =>
    y ≠ x₀ ∧ (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S
  let e := H.equivFin.symm
  ⟨H.card, Quotient.mk (symSetoid (Cube d.toNat ℓ) H.card) fun i =>
    ⟨fun j => (windowCoord ((e i).1 j - x₀ j) : ℝ) / R, fun j => by
      have hy : (e i).1 ∈ typicalWindowBox d L R ℓ x₀ := (Finset.mem_filter.mp (e i).2).1
      have hbd := (Finset.mem_filter.mp hy).2 j
      rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, abs_le]
      exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩⟩⟩

lemma finset_sum_measure_univ' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) : (∑ i ∈ s, μ i) Set.univ = ∑ i ∈ s, μ i Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Measure.add_apply, ih]

lemma fin_two_values : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

lemma card_emptySites_of_noDouble' {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (V × Fin 2)} (hnd : NoDouble S) :
    (emptySites S).card + S.card = Fintype.card V := by
  classical
  have hdisj : Disjoint (emptySites S) (S.image Prod.fst) := by
    rw [Finset.disjoint_left]
    intro x hx himg
    rcases Finset.mem_image.mp himg with ⟨⟨y, σ⟩, hmem, rfl⟩
    have hxe := (Finset.mem_filter.mp hx).2
    rcases fin_two_values σ with rfl | rfl
    · exact hxe.1 hmem
    · exact hxe.2 hmem
  have hunion : emptySites S ∪ S.image Prod.fst = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rw [Finset.mem_union, Finset.mem_image]
    by_cases h0 : (x, (0 : Fin 2)) ∈ S
    · exact Or.inr ⟨(x, 0), h0, rfl⟩
    · by_cases h1 : (x, (1 : Fin 2)) ∈ S
      · exact Or.inr ⟨(x, 1), h1, rfl⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1⟩)
  have hinj : Set.InjOn Prod.fst (S : Set (V × Fin 2)) := by
    rintro ⟨x₁, σ₁⟩ h₁ ⟨x₂, σ₂⟩ h₂ (hxeq : x₁ = x₂)
    subst hxeq
    rcases fin_two_values σ₁ with rfl | rfl <;>
      rcases fin_two_values σ₂ with rfl | rfl
    · rfl
    · exact absurd ⟨h₁, h₂⟩ (hnd x₁)
    · exact absurd ⟨h₂, h₁⟩ (hnd x₁)
    · rfl
  have hcard_img : (S.image Prod.fst).card = S.card := Finset.card_image_of_injOn hinj
  rw [← hcard_img, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

lemma basisProb_eq_zero_of_not_mem_range' {V : Type*} [Fintype V] [DecidableEq V]
    {h : ℕ} {ρ : Module.End ℂ (Fock (V × Fin 2))}
    (hsupp : LinearMap.range ρ ≤ projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V - h))
    {S : Finset (V × Fin 2)} (hbad : ¬NoDouble S ∨ S.card ≠ Fintype.card V - h) :
    basisProb ρ S = 0 := by
  unfold basisProb
  have hmem := hsupp ⟨EuclideanSpace.single S (1 : ℂ), rfl⟩
  have hval : (ρ (EuclideanSpace.single S (1 : ℂ))) S = 0 := by
    rcases hbad with hnd | hcard
    · exact hmem.1 S hnd
    · exact hmem.2 S hcard
  have hinner : ⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, hval]
  rw [hinner, Complex.zero_re]

lemma en_tower : IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞ := inferInstance

local instance scalarMeasure {α : Type*} [MeasurableSpace α] : SMul ℝ≥0∞ (Measure α) :=
  @Measure.instSMul α ℝ≥0∞ _ _ en_tower

lemma weighted_dirac_mass {α : Type*} [MeasurableSpace α] (w : ℝ≥0∞) (x : α) :
    (w • Measure.dirac x) Set.univ = w := by
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]

/-- Law of the rescaled positions of the other holes in `W = typicalWindowBox d L R ℓ x₀`
around a uniformly chosen hole `x₀` in an `h`-hole projected state `ρ`. -/
def typicalHoleProcessLaw (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R) (h : ℕ)
    (hh1 : 1 ≤ h) (hhN : h ≤ torusSites d L)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (hsupp : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) :
    ProbabilityMeasure (PointConfig d.toNat ℓ) :=
  ⟨∑ S : Finset (Site d.toNat L × Fin 2), ∑ x₀ ∈ emptySites S,
      ENNReal.ofReal (basisProb ρ S / (h : ℝ)) •
        Measure.dirac (otherWindowHoleConfig d L R ℓ hR x₀ S), by
    constructor
    rw [finset_sum_measure_univ']
    simp_rw [finset_sum_measure_univ', weighted_dirac_mass]
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
    have hcardV : Fintype.card (Site d.toNat L) = torusSites d L := by
      unfold Site torusSites
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hterm : ∀ S : Finset (Site d.toNat L × Fin 2),
        ∑ _x₀ ∈ emptySites S, ENNReal.ofReal (basisProb ρ S / (h : ℝ)) =
          ENNReal.ofReal (basisProb ρ S) := by
      intro S
      by_cases hgood : NoDouble S ∧ S.card = torusSites d L - h
      · have hempty : (emptySites S).card = h := by
          have hsum := card_emptySites_of_noDouble' hgood.1
          rw [hcardV, hgood.2] at hsum
          exact Nat.add_right_cancel (hsum.trans (Nat.add_sub_of_le hhN).symm)
        rw [Finset.sum_const, hempty, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hhpos.ne']
      · have hbad : ¬NoDouble S ∨ S.card ≠ Fintype.card (Site d.toNat L) - h := by
          rw [hcardV]; exact not_and_or.mp hgood
        have hz := basisProb_eq_zero_of_not_mem_range' (hcardV ▸ hsupp) hbad
        simp [hz]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => basisProb_nonneg hpos S),
      sum_basisProb_eq_one htr, ENNReal.ofReal_one]⟩

/-- The reduced Palm kernel `F_∞(y, y') - ρ_*^{-1} F_∞(y, 0) F_∞(0, y')` of equation (1.5). -/
def palmKernel (d : Dim) (y y' : Fin d.toNat → ℝ) : ℂ :=
  fermiKernel d (kappaConst d) (fun j => y j - y' j) -
    ((rhoStarConst d : ℝ) : ℂ)⁻¹ *
      fermiKernel d (kappaConst d) y *
      fermiKernel d (kappaConst d) (fun j => -y' j)

/-- Reduced Palm process of `1(-Δ < κ_d)` at `0`. For each positive order and continuous test,
the factorial sum must be integrable and satisfy the determinant identity. -/
def IsPalmDeterminantalProcess (d : Dim) (ℓ : ℝ)
    (μ : ProbabilityMeasure (PointConfig d.toNat ℓ)) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (φ : (Fin n → Cube d.toNat ℓ) → ℂ), Continuous φ →
    Integrable (factorialSum φ) (μ : Measure (PointConfig d.toNat ℓ)) ∧
    ∫ ξ, factorialSum φ ξ ∂(μ : Measure (PointConfig d.toNat ℓ)) =
      ∫ y : Fin n → Cube d.toNat ℓ,
        φ y * (Matrix.of fun a b : Fin n => palmKernel d (y a).1 (y b).1).det
        ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ)

/-- Orthogonal projection `P_X` onto the configurations whose exact set of empty sites is `X`. -/
def holeSetProj {V : Type*} [Fintype V] [DecidableEq V] (X : Finset V) :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun S => if emptySites S = X then ψ S else 0
  map_add' ψ χ := by
    ext S
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' z ψ := by
    ext S
    simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

/-- Conditional squared spin of `W` given hole set `X`, defined as zero on events of probability zero. -/
def condBoxSpinSq {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : Module.End ℂ (Fock (V × Fin 2))) (X W : Finset V) : ℝ :=
  if holeSetProb ρ X = 0 then 0
  else stateExpect (holeSetProj X * boxSpinSq W * holeSetProj X) ρ / holeSetProb ρ X

/-- For a normalized projected state with `1 ≤ h ≤ N` and `R, ℓ > 0`, the expected normalized squared spin around a uniformly chosen hole. -/
def typicalHoleSpinNorm (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : ℝ :=
  ∑ X : Finset (Site d.toNat L),
    holeSetProb ρ X *
      ((h : ℝ)⁻¹ * ∑ x₀ ∈ X,
        condBoxSpinSq ρ X (typicalWindowBox d L R ℓ x₀) /
          ((1 / 2 : ℝ) * ((typicalWindowBox d L R ℓ x₀).card : ℝ)) ^ 2)

end WindowModel

/-! ## The compared main statements of this paper -/
section Theorems

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

/-- **Theorem 1.1 (Volume and surface bounds for `X_h` and `Y_h`).**
For `d = 2` or `d = 3`, there exist constants `0 < c₀ < C₀` depending only on `d` such that
for every `ζ > 0` there exist `U_ζ > 0` and `C_ζ > 0` such that for all `U ≥ U_ζ` and all even
`L ≥ 4` with `L ≥ C_ζ R`:
(1.2) `R^2 Z_h ≥ κ_d h + c₀ h^{1 - 1/d} - ζ h` for all `1 ≤ h ≤ N` and `Z_h ∈ {X_h, Y_h}`;
(1.3) `R^2 X_h ≤ κ_d h + C₀ h^{1 - 1/d} + ζ h` and `R^2 Y_h ≤ κ_d h + C₀ h^{1 - 1/d}`
for all `1 ≤ h < ρ_* R^{-d} N` (the term `ζ h` is omitted for `Y_h`). -/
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
  sorry

/-- **Corollary 1.2 (Every low doping at fixed repulsion).**
For `d = 2` or `d = 3` and every `ζ > 0`, there exists `U_ζ > 0` such that for every fixed `U ≥ U_ζ` and every sequence
of even tori `L ≥ 4` with `L → ∞`, `1 ≤ h_L < ρ_* R^{-d} N` and `h_L → ∞`, the sequences
`R^2 X_{h_L} / h_L` and `R^2 Y_{h_L} / h_L` are bounded and have lower and upper limits in `[κ_d - ζ, κ_d + ζ]`.
Every density in `[0, ρ_* R^{-d}]` occurs as a limit along such a sequence. -/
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
  sorry

/-- **Corollary 1.3 (A fixed number of holes).**
For `d = 2` or `d = 3`, there exist `0 < c₀ < C₀` depending only on `d` such that for every fixed `j ≥ 1` and every sequence
with even `L ≥ 4`, `U > 0`, `R → ∞`, and `L / R → ∞`, the lower and upper limits of `R^2 X_j` and
`R^2 Y_j` lie in `[κ_d j + c₀ j^{1 - 1/d}, κ_d j + C₀ j^{1 - 1/d}]`. Both sequences are bounded. -/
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
  sorry

/-- **Corollary 1.4 (Clusters in `H_{tJ}` ground states, parts (a) and (b)).**
For `d = 2` or `d = 3`, even `L ≥ 4` and `U > 0`, use the maximum norm and count each hole itself. The parameters `H` and `j` are integers.
(a) For every `H ≥ 1` and `ζ > 0`, there exist `R₀, M > 0` and `h₀` such that for `R ≥ R₀`,
even `L ≥ M R`, and `h₀ ≤ h < ρ_* R^{-d} N` (`h ≤ N`), in every `H_{tJ}` ground state with `h` holes the expected
number of holes with fewer than `H` holes within distance `M R` is at most `ζ h`.
(b) There exists `C > 0` depending only on `d`, and for every `j ≥ 1` there exists `R_j > 0`,
such that for `R ≥ R_j` and even `L ≥ R_j R` (`j ≤ N`), in every `H_{tJ}` ground state with `j` holes
and every `ε > 0`, the expected number of holes with fewer than `ε j` holes within distance
`C j^{1/d} R` is at most `C ε^{1/d} j`. -/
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
            C * ε ^ (1 / d.toReal) * (j : ℝ)) := by
  sorry

/-- **Theorem 1.5 (The neighborhood of a typical hole in `H_{tJ}`, parts (i) and (ii)).**
For `d = 2` or `d = 3` and every `ℓ > 0` and every sequence of ground states of `H_{tJ}` on even tori `L ≥ 4` with
`U > 0`, `R → ∞`, `L / R → ∞`, `h → ∞`, and `1 ≤ h ≤ N`, `h < ρ_* R^{-d} N`:
there exists a unique reduced Palm determinantal point process `μ_palm` with kernel (1.5) on
`[-ℓ/2, ℓ/2]^d` such that:
(i) the rescaled positions of the other holes in `W = x₀ + (R [-ℓ/2, ℓ/2)^d ∩ ℤ^d)` around a
uniformly chosen hole `x₀` converge in law to `μ_palm`;
(ii) `((1/2)|W|)^{-2} E⟨S_W^2⟩_X → 1`. -/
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
        atTop (𝓝 1) := by
  sorry

/-- **Corollary 1.6 (The jump of the chemical potential at half filling).**
For `d = 2` or `d = 3` and every `ζ > 0`, there exists `U_ζ > 0` such that for every fixed `U ≥ U_ζ` and every sequence
of even tori `L ≥ 4` with `L → ∞`, `h_L → ∞` and `h_L / N → 0`, eventually
`|(E_h + E_{-h} - 2 E_0) / h - (U - 4 d + 2 κ_d R^{-2})| ≤ 3 ζ R^{-2}`. -/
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
  sorry
end Theorems
end HubbardSurface
