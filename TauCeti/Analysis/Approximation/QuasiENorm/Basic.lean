/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Algebra.Module.Submodule.Defs
import TauCeti.Analysis.MeanInequalities.Pow
import scripts.DocRoles

set_option doc.verso true

/-!
# Quasi-norms with values in $`\mathbb{R}\ge0\infty`

A _quasi-norm_ on a module $`X` over a normed field $`\mathbb{k}` is a function
$`N : X \to \mathbb{R}\ge0\infty` that is homogeneous, $`N(c \cdot x) = \|c\|_e N(x)`, and satisfies
the quasi-triangle inequality $`N(x + y) \le K (N(x) + N(y))` for some constant
{forward (full := TauCeti.QuasiENorm.K)}`K`. The value $`\infty` is allowed, so that several
quasi-norms, such as the two quasi-norms of an interpolation couple, can live on one ambient module;
the elements of finite quasi-norm form a submodule ({forward}`TauCeti.QuasiENorm.finiteSubmodule`).
A quasi-norm is data rather than a class, since one module carries several of them.

The main examples are the $`L^p` quasi-norms
{name (scope := "Mathlib.MeasureTheory.Function.LpSeminorm.Basic")}`MeasureTheory.eLpNorm` for
$`0 < p < 1`, which are not norms. They satisfy the stronger $`\rho`-triangle inequality
$`N (x + y)^{\rho} \le N x^{\rho} + N y^{\rho}` with $`\rho = \min 1 p`
({forward}`TauCeti.QuasiENorm.IsRhoNorm`), which, unlike the quasi-triangle inequality, does not
deteriorate when iterated over many summands. By the Aoki–Rolewicz theorem
({name (scope := "TauCeti.Analysis.Approximation.QuasiENorm.AokiRolewicz")}`TauCeti.QuasiENorm.exists_isRhoNorm_le_le`
in {module -checked}`TauCeti.Analysis.Approximation.QuasiENorm.AokiRolewicz`) every quasi-norm is
equivalent to a $`\rho`-norm.

## Main definitions

* $`\operatorname{QuasiENorm}(\mathbb{k}, X)`: quasi-norms on $`X` with values in
  $`\mathbb{R}\ge0\infty`.
* {forward}`TauCeti.QuasiENorm.K`: the least constant $`K \ge 1` of the quasi-triangle inequality.
* {forward}`TauCeti.QuasiENorm.finiteSubmodule`: the submodule of elements of finite quasi-norm.
* {forward}`TauCeti.QuasiENorm.IsDefinite`: the quasi-norm vanishes only at $`0`.
* {forward}`TauCeti.QuasiENorm.IsRhoNorm`: the $`\rho`-triangle inequality.
* {forward}`TauCeti.QuasiENorm.ofRpowAddLe`: the quasi-norm defined by a homogeneous function
  satisfying the $`\rho`-triangle inequality for some $`0 < \rho \le 1`.
* {forward}`TauCeti.QuasiENorm.ofENorm`: the extended norm of a seminormed space, a $`1`-norm.

## Main results

* {forward}`TauCeti.QuasiENorm.add_le`: the quasi-triangle inequality with the constant
  {forward}`TauCeti.QuasiENorm.K` of $`N`.
* {forward}`TauCeti.QuasiENorm.IsRhoNorm.add_le` and {forward}`TauCeti.QuasiENorm.IsRhoNorm.K_le`: a
  $`\rho`-norm, $`0 < \rho \le 1`, is a quasi-norm with constant $`2^{\rho^{-1} - 1}`.
* {forward}`TauCeti.QuasiENorm.IsRhoNorm.rpow_sum_le`: the $`\rho`-triangle inequality for finite
  sums.

## References

* N. J. Kalton, N. T. Peck and J. W. Roberts, _An F-space sampler_, London Math. Soc. Lecture
  Note Ser. 89, Cambridge University Press, 1984, §1.1.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti

/-- A *quasi-norm* on a {lean}`𝕜`-module {lean}`X`, with values in $`\mathbb{R}\ge0\infty`: a
function $`N : X \to \mathbb{R}\ge0\infty` with $`N(c \cdot x) = \|c\|_e N(x)` that satisfies the
quasi-triangle inequality $`N(x + y) \le C (N(x) + N(y))` for some constant $`C`. The least such
constant $`C \ge 1` is {forward}`TauCeti.QuasiENorm.K`. The value $`\infty` is allowed; the elements
of finite quasi-norm form {forward}`TauCeti.QuasiENorm.finiteSubmodule`. -/
structure QuasiENorm (𝕜 X : Type*) [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] where
  /-- The underlying function. Use the coercion $`N` to a function instead. -/
  toFun : X → ℝ≥0∞
  /-- Homogeneity: $`N(c \cdot x) = \|c\|_e N(x)`. -/
  map_smul' : ∀ (c : 𝕜) (x : X), toFun (c • x) = ‖c‖ₑ * toFun x
  /-- The quasi-triangle inequality holds with some constant. -/
  exists_add_le' : ∃ C : ℝ≥0, ∀ x y, toFun (x + y) ≤ C * (toFun x + toFun y)

namespace QuasiENorm

section Basic

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]

instance : FunLike (QuasiENorm 𝕜 X) X ℝ≥0∞ where
  coe := toFun
  coe_injective N N' h := by
    cases N
    cases N'
    congr

variable (N : QuasiENorm 𝕜 X)

/-- Two quasi-norms are equal when they agree at every point. -/
@[ext]
theorem ext {N N' : QuasiENorm 𝕜 X} (h : ∀ x, N x = N' x) : N = N' :=
  DFunLike.ext N N' h

@[simp]
theorem toFun_eq_coe : N.toFun = ⇑N := rfl

@[simp]
theorem coe_mk (f : X → ℝ≥0∞) (h₁ h₂) : ⇑(⟨f, h₁, h₂⟩ : QuasiENorm 𝕜 X) = f := rfl

/-- Homogeneity of a quasi-norm. -/
@[simp]
theorem map_smul_eq_mul (c : 𝕜) (x : X) : N (c • x) = ‖c‖ₑ * N x :=
  N.map_smul' c x

@[simp]
protected theorem map_zero : N 0 = 0 := by
  simpa using N.map_smul_eq_mul 0 0

@[simp]
theorem map_neg_eq_map (x : X) : N (-x) = N x := by
  simpa using N.map_smul_eq_mul (-1) x

theorem map_sub_rev (x y : X) : N (x - y) = N (y - x) := by
  rw [← neg_sub, map_neg_eq_map]

/-- The constants $`C \ge 1` for which the quasi-triangle inequality holds. -/
private def constants : Set ℝ≥0 :=
  {C | 1 ≤ C ∧ ∀ x y, N (x + y) ≤ C * (N x + N y)}

private theorem constants_nonempty : N.constants.Nonempty := by
  obtain ⟨C, hC⟩ := N.exists_add_le'
  simp only [toFun_eq_coe] at hC
  refine ⟨max 1 C, le_max_left _ _, fun x y => (hC x y).trans ?_⟩
  gcongr
  exact le_max_right _ _

/-- The *quasi-triangle constant* of a quasi-norm {lean}`N`: the least $`K \ge 1` with
$`N(x + y) \le K (N(x) + N(y))` for all $`x, y` ({forward}`TauCeti.QuasiENorm.add_le`,
{forward}`TauCeti.QuasiENorm.K_le`). -/
def K : ℝ≥0 :=
  sInf N.constants

theorem one_le_K : 1 ≤ N.K :=
  le_csInf N.constants_nonempty fun _ hC => hC.1

theorem K_pos : 0 < N.K :=
  zero_lt_one.trans_le N.one_le_K

/-- The *quasi-triangle inequality* with the constant {lean}`N.K`. -/
theorem add_le (x y : X) : N (x + y) ≤ N.K * (N x + N y) := by
  rcases eq_or_ne (N x + N y) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (by simpa using N.K_pos.ne')]
    exact le_top
  rcases eq_or_ne (N x + N y) 0 with h0 | h0
  · obtain ⟨C, hC⟩ := N.constants_nonempty
    simpa [h0] using hC.2 x y
  rw [K, ENNReal.coe_sInf N.constants_nonempty]
  simp_rw [ENNReal.iInf_mul_of_ne h0 htop]
  exact le_iInf₂ fun C hC => hC.2 x y

/-- {lean}`N.K` is at most every constant $`C \ge 1` of a quasi-triangle inequality for {lean}`N`.
-/
theorem K_le {C : ℝ≥0∞} (hC₁ : 1 ≤ C) (hC : ∀ x y, N (x + y) ≤ C * (N x + N y)) :
    (N.K : ℝ≥0∞) ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC_top
  · exact le_top
  rw [← ENNReal.coe_toNNReal hC_top, ENNReal.coe_le_coe]
  refine csInf_le (OrderBot.bddBelow _) ⟨?_, fun x y => ?_⟩
  · rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hC_top, ENNReal.coe_one]
  · rw [ENNReal.coe_toNNReal hC_top]
    exact hC x y

theorem add_lt_top {x y : X} (hx : N x < ∞) (hy : N y < ∞) : N (x + y) < ∞ :=
  (N.add_le x y).trans_lt <| ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨hx, hy⟩)

/-- The submodule of elements of finite quasi-norm. -/
def finiteSubmodule : Submodule 𝕜 X where
  carrier := {x | N x < ∞}
  add_mem' hx hy := N.add_lt_top hx hy
  zero_mem' := by simp
  smul_mem' c x hx := by
    simpa using ENNReal.mul_lt_top eNorm_lt_top hx

@[simp]
theorem mem_finiteSubmodule {x : X} : x ∈ N.finiteSubmodule ↔ N x < ∞ :=
  Iff.rfl

/-- A quasi-norm is *definite* when it vanishes only at $`0`. -/
def IsDefinite : Prop :=
  ∀ x, N x = 0 → x = 0

theorem isDefinite_iff : N.IsDefinite ↔ ∀ x, N x = 0 → x = 0 :=
  Iff.rfl

theorem IsDefinite.eq_zero {N : QuasiENorm 𝕜 X} (hN : N.IsDefinite) {x : X} (hx : N x = 0) :
    x = 0 :=
  hN x hx

theorem IsDefinite.map_eq_zero_iff {N : QuasiENorm 𝕜 X} (hN : N.IsDefinite) {x : X} :
    N x = 0 ↔ x = 0 :=
  ⟨hN x, fun h => h ▸ N.map_zero⟩

/-- A quasi-norm {lean}`N` is a *{lean}`ρ`-norm* when it satisfies the {lean}`ρ`-triangle inequality
$`N (x + y)^{\rho} \le N x^{\rho} + N y^{\rho}`. The notion is used for $`0 < \rho \le 1`, where
{forward}`TauCeti.QuasiENorm.IsRhoNorm.add_le` gives the quasi-triangle inequality with the constant
$`2^{\rho^{-1} - 1}`, and where the {lean}`ρ`-triangle inequality extends to finite sums
({forward}`TauCeti.QuasiENorm.IsRhoNorm.rpow_sum_le`). For $`\rho = 1` it is the triangle
inequality. -/
def IsRhoNorm (ρ : ℝ) : Prop :=
  ∀ x y, N (x + y) ^ ρ ≤ N x ^ ρ + N y ^ ρ

theorem isRhoNorm_iff {ρ : ℝ} : N.IsRhoNorm ρ ↔ ∀ x y, N (x + y) ^ ρ ≤ N x ^ ρ + N y ^ ρ :=
  Iff.rfl

/-- The {lean}`ρ`-triangle inequality of a {lean}`ρ`-norm. -/
theorem IsRhoNorm.rpow_add_le {N : QuasiENorm 𝕜 X} {ρ : ℝ} (h : N.IsRhoNorm ρ) (x y : X) :
    N (x + y) ^ ρ ≤ N x ^ ρ + N y ^ ρ :=
  h x y

end Basic

section RhoNorm

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] {N : QuasiENorm 𝕜 X}
  {ρ : ℝ}

/-- A {lean}`ρ`-norm, $`0 < \rho \le 1`, satisfies the quasi-triangle inequality with the constant
$`2^{\rho^{-1} - 1}`. -/
theorem IsRhoNorm.add_le (h : N.IsRhoNorm ρ) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (x y : X) :
    N (x + y) ≤ 2 ^ (ρ⁻¹ - 1) * (N x + N y) :=
  ENNReal.le_two_rpow_mul_add_of_rpow_le hρ₀ hρ₁ (h x y)

/-- The quasi-triangle constant of a {lean}`ρ`-norm, $`0 < \rho \le 1`, is at most
$`2^{\rho^{-1} - 1}`. -/
theorem IsRhoNorm.K_le (h : N.IsRhoNorm ρ) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    (N.K : ℝ≥0∞) ≤ 2 ^ (ρ⁻¹ - 1) :=
  N.K_le (ENNReal.one_le_two_rpow_inv_sub_one hρ₀ hρ₁) (h.add_le hρ₀ hρ₁)

/-- The {lean}`ρ`-triangle inequality for finite sums. -/
theorem IsRhoNorm.rpow_sum_le (h : N.IsRhoNorm ρ) (hρ₀ : 0 < ρ) {ι : Type*} (s : Finset ι)
    (f : ι → X) : N (∑ i ∈ s, f i) ^ ρ ≤ ∑ i ∈ s, N (f i) ^ ρ :=
  Finset.le_sum_of_subadditive (fun x => N x ^ ρ) (by simp [ENNReal.zero_rpow_of_pos hρ₀]) h s f

/-- A function {lean}`f` with {lean}`∀ (c : 𝕜) (x : X), f (c • x) = ‖c‖ₑ * f x` that satisfies the
{lean}`ρ`-triangle inequality $`f (x + y)^{\rho} \le f x^{\rho} + f y^{\rho}` for some
$`0 < \rho \le 1` is a quasi-norm, and a {lean}`ρ`-norm
({forward}`TauCeti.QuasiENorm.isRhoNorm_ofRpowAddLe`). -/
def ofRpowAddLe (f : X → ℝ≥0∞) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (map_smul : ∀ (c : 𝕜) (x : X), f (c • x) = ‖c‖ₑ * f x)
    (rpow_add_le : ∀ x y, f (x + y) ^ ρ ≤ f x ^ ρ + f y ^ ρ) : QuasiENorm 𝕜 X where
  toFun := f
  map_smul' := map_smul
  exists_add_le' := ⟨(2 : ℝ≥0) ^ (ρ⁻¹ - 1), fun x y => by
    rw [ENNReal.coe_rpow_of_ne_zero two_ne_zero, ENNReal.coe_ofNat]
    exact ENNReal.le_two_rpow_mul_add_of_rpow_le hρ₀ hρ₁ (rpow_add_le x y)⟩

@[simp]
theorem coe_ofRpowAddLe (f : X → ℝ≥0∞) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (map_smul rpow_add_le) :
    ⇑(ofRpowAddLe (𝕜 := 𝕜) f hρ₀ hρ₁ map_smul rpow_add_le) = f :=
  (rfl)

theorem isRhoNorm_ofRpowAddLe (f : X → ℝ≥0∞) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (map_smul rpow_add_le) :
    (ofRpowAddLe (𝕜 := 𝕜) f hρ₀ hρ₁ map_smul rpow_add_le).IsRhoNorm ρ :=
  rpow_add_le

end RhoNorm

section ENorm

variable (𝕜 X : Type*) [NormedField 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
  [NormSMulClass 𝕜 X]

/-- The extended norm $`\|\cdot\|_e` of a seminormed space, as a quasi-norm. It is a $`1`-norm
({forward}`TauCeti.QuasiENorm.isRhoNorm_ofENorm`) with constant $`1`, and definite when {lean}`X` is
a normed space. -/
def ofENorm : QuasiENorm 𝕜 X where
  toFun x := ‖x‖ₑ
  map_smul' := eNorm_smul
  exists_add_le' := ⟨1, fun x y => by simpa using eNorm_add_le x y⟩

variable {𝕜 X}

@[simp]
theorem ofENorm_apply (x : X) : ofENorm 𝕜 X x = ‖x‖ₑ :=
  (rfl)

theorem isRhoNorm_ofENorm : (ofENorm 𝕜 X).IsRhoNorm 1 := fun x y => by
  simpa using eNorm_add_le x y

@[simp]
theorem K_ofENorm : (ofENorm 𝕜 X).K = 1 := by
  refine le_antisymm ?_ (ofENorm 𝕜 X).one_le_K
  simpa using isRhoNorm_ofENorm.K_le zero_lt_one le_rfl

theorem isDefinite_ofENorm {X : Type*} [NormedAddCommGroup X] [Module 𝕜 X] [NormSMulClass 𝕜 X] :
    (ofENorm 𝕜 X).IsDefinite := fun _ hx => eNorm_eq_zero.1 hx

end ENorm

end QuasiENorm

end TauCeti
