/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
public import TauCeti.Analysis.PDE.Vortex.VacuumOperator.Basic
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Sobolev.BesselPotential.Laplacian.Power
import scripts.DocRoles

set_option doc.verso true

/-!
# The vacuum vortex operator on the Sobolev scale

The gauge-fixed linearization $`L_0` of the vortex equations at the vacuum
({name}`TauCeti.Vortex.vacuumOperator`) is a first-order operator with constant real coefficients
acting on fields $`x = (b_1, b_2, p, q)`. This file extends $`L_0` and its formal adjoint $`L_0^*`
to fields whose four components are complex tempered distributions on $`\mathbb{C}`, so that they
act on Mathlib's $`L^2` Sobolev spaces $`H^s` ({name}`TemperedDistribution.MemSobolev` with $`s` and
exponent $`2`) for every real $`s`. The complex components are the complexification of the real
fields: the coefficients of $`L_0` are real, and real fields are the ones whose components are real
distributions. A field lies in $`H^s` when each of its components does.

The Weitzenböck identities $`L_0^* L_0 = L_0 L_0^* = -\Delta + 1 / 4` continue to hold on tempered
distributions. With the resolvent $`(-\Delta + 1 / 4)^{-1}` of the Laplacian on tempered
distributions ({name}`TemperedDistribution.laplacianResolvent`), they show that $`L_0` and $`L_0^*`
are continuous linear automorphisms of the space of tempered fields, with inverses
$`L_0^{-1} = L_0^* (-\Delta + 1 / 4)^{-1}` and $`(L_0^*)^{-1} = L_0 (-\Delta + 1 / 4)^{-1}`. On the
Sobolev scale, $`L_0` maps $`H^s` to $`H^{s-1}`, since it has order one, while $`L_0^{-1}` maps
$`H^{s-1}` back to $`H^s`, since the resolvent gains two derivatives and $`L_0^*` loses one. Hence
$`L_0 : H^s \to H^{s-1}` is bijective for every $`s`, in particular $`H^k \to H^{k-1}` for every
integer $`k`, and a tempered field $`x` lies in $`H^s` exactly when $`L_0 x` lies in $`H^{s-1}`. On
Schwartz fields the tempered operators agree with
{forward_lean (ns := TauCeti.Vortex)}`vacuumOperator` and
{forward_lean (ns := TauCeti.Vortex)}`vacuumAdjoint`.

## Main declarations

* {forward}`TauCeti.Vortex.temperedVacuumOperator` and
  {forward}`TauCeti.Vortex.temperedVacuumAdjoint`: $`L_0` and $`L_0^*` on fields of tempered
  distributions, characterized by their component formulas.
* {forward}`TauCeti.Vortex.temperedVacuumOperator_toTemperedDistribution` and
  {forward}`TauCeti.Vortex.temperedVacuumAdjoint_toTemperedDistribution`: they extend
  {forward_lean (ns := TauCeti.Vortex)}`vacuumOperator` and
  {forward_lean (ns := TauCeti.Vortex)}`vacuumAdjoint` from Schwartz fields.
* {forward}`TauCeti.Vortex.sum_temperedVacuumOperator_apply` and
  {forward}`TauCeti.Vortex.sum_temperedVacuumAdjoint_apply`: on tempered fields, $`L_0` and $`L_0^*`
  are the transposes of {forward_lean (ns := TauCeti.Vortex)}`vacuumAdjoint` and
  {forward_lean (ns := TauCeti.Vortex)}`vacuumOperator` on real Schwartz fields.
* {forward}`TauCeti.Vortex.temperedVacuumAdjoint_temperedVacuumOperator` and
  {forward}`TauCeti.Vortex.temperedVacuumOperator_temperedVacuumAdjoint`: the Weitzenböck identities
  $`L_0^* L_0 = L_0 L_0^* = -\Delta + 1 / 4`.
* {forward}`TauCeti.Vortex.temperedVacuumOperatorEquiv` and
  {forward}`TauCeti.Vortex.temperedVacuumAdjointEquiv`: $`L_0` and $`L_0^*` as continuous linear
  automorphisms of the tempered fields, with inverses given by
  {forward}`TauCeti.Vortex.temperedVacuumOperatorEquiv_symm_apply` and
  {forward}`TauCeti.Vortex.temperedVacuumAdjointEquiv_symm_apply`.
* {forward}`TauCeti.Vortex.memSobolev_temperedVacuumOperator` and
  {forward}`TauCeti.Vortex.memSobolev_temperedVacuumOperatorEquiv_symm`: $`L_0 : H^s \to H^{s-1}`
  and $`L_0^{-1} : H^s \to H^{s+1}`.
* {forward}`TauCeti.Vortex.memSobolev_temperedVacuumOperator_iff`: $`x \in H^s` if and only if
  $`L_0 x \in H^{s-1}`; with the automorphism this is the bijectivity of $`L_0 : H^s \to H^{s-1}`.
  The same statements for $`L_0^*` are {forward}`TauCeti.Vortex.memSobolev_temperedVacuumAdjoint`,
  {forward}`TauCeti.Vortex.memSobolev_temperedVacuumAdjointEquiv_symm` and
  {forward}`TauCeti.Vortex.memSobolev_temperedVacuumAdjoint_iff`.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845--918.
* M. Taylor, _Partial Differential Equations I_, Chapter 4, §1 (the Sobolev spaces $`H^s`).
-/

public section

noncomputable section

namespace TauCeti.Vortex

open scoped SchwartzMap LineDeriv Laplacian
open Complex TemperedDistribution

/-- The derivative $`\partial_v` as a continuous linear map on tempered distributions on
$`\mathbb{C}`. -/
private abbrev D (v : ℂ) : 𝓢'(ℂ, ℂ) →L[ℂ] 𝓢'(ℂ, ℂ) := LineDeriv.lineDerivOpCLM ℂ 𝓢'(ℂ, ℂ) v

/-- The {lean}`i`-th component of a field of tempered distributions. -/
private abbrev P (i : Fin 4) : (Fin 4 → 𝓢'(ℂ, ℂ)) →L[ℂ] 𝓢'(ℂ, ℂ) := ContinuousLinearMap.proj i

/-- The vacuum operator $`L_0` on fields $`x = (b_1, b_2, p, q)` of complex tempered distributions
on $`\mathbb{C}`, producing $`(G, C, H_1, H_2)`; see the component formulas
{forward}`temperedVacuumOperator_apply_zero` through {forward}`temperedVacuumOperator_apply_three`.
On Schwartz fields it is {name}`vacuumOperator`
({forward}`temperedVacuumOperator_toTemperedDistribution`). -/
def temperedVacuumOperator : (Fin 4 → 𝓢'(ℂ, ℂ)) →L[ℂ] (Fin 4 → 𝓢'(ℂ, ℂ)) :=
  ContinuousLinearMap.pi ![
    D 1 ∘L P 0 + D I ∘L P 1 + (1 / 2 : ℝ) • P 3,
    D I ∘L P 0 - D 1 ∘L P 1 + (1 / 2 : ℝ) • P 2,
    D 1 ∘L P 2 - D I ∘L P 3 - (1 / 2 : ℝ) • P 1,
    D I ∘L P 2 + D 1 ∘L P 3 + (1 / 2 : ℝ) • P 0]

/-- The formal adjoint $`L_0^*` of the vacuum operator on fields of complex tempered distributions
on $`\mathbb{C}`; see the component formulas {forward}`temperedVacuumAdjoint_apply_zero` through
{forward}`temperedVacuumAdjoint_apply_three`. On Schwartz fields it is {name}`vacuumAdjoint`
({forward}`temperedVacuumAdjoint_toTemperedDistribution`). -/
def temperedVacuumAdjoint : (Fin 4 → 𝓢'(ℂ, ℂ)) →L[ℂ] (Fin 4 → 𝓢'(ℂ, ℂ)) :=
  ContinuousLinearMap.pi ![
    -(D 1 ∘L P 0) - D I ∘L P 1 + (1 / 2 : ℝ) • P 3,
    -(D I ∘L P 0) + D 1 ∘L P 1 - (1 / 2 : ℝ) • P 2,
    -(D 1 ∘L P 2) - D I ∘L P 3 + (1 / 2 : ℝ) • P 1,
    D I ∘L P 2 - D 1 ∘L P 3 + (1 / 2 : ℝ) • P 0]

variable (x y : Fin 4 → 𝓢'(ℂ, ℂ))

/-- The gauge component $`G = \partial_1 b_1 + \partial_2 b_2 + q / 2` of $`L_0`. -/
@[simp]
theorem temperedVacuumOperator_apply_zero :
    temperedVacuumOperator x 0 = ∂_{(1 : ℂ)} (x 0) + ∂_{I} (x 1) + (1 / 2 : ℝ) • x 3 :=
  (rfl)

/-- The curvature component $`C = \partial_2 b_1 - \partial_1 b_2 + p / 2` of $`L_0`. -/
@[simp]
theorem temperedVacuumOperator_apply_one :
    temperedVacuumOperator x 1 = ∂_{I} (x 0) - ∂_{(1 : ℂ)} (x 1) + (1 / 2 : ℝ) • x 2 :=
  (rfl)

/-- The first $`\bar\partial` component $`H_1 = \partial_1 p - \partial_2 q - b_2 / 2` of $`L_0`. -/
@[simp]
theorem temperedVacuumOperator_apply_two :
    temperedVacuumOperator x 2 = ∂_{(1 : ℂ)} (x 2) - ∂_{I} (x 3) - (1 / 2 : ℝ) • x 1 :=
  (rfl)

/-- The second $`\bar\partial` component $`H_2 = \partial_2 p + \partial_1 q + b_1 / 2` of $`L_0`.
-/
@[simp]
theorem temperedVacuumOperator_apply_three :
    temperedVacuumOperator x 3 = ∂_{I} (x 2) + ∂_{(1 : ℂ)} (x 3) + (1 / 2 : ℝ) • x 0 :=
  (rfl)

/-- The $`b_1` component $`-\partial_1 G - \partial_2 C + H_2 / 2` of $`L_0^* (G, C, H_1, H_2)`. -/
@[simp]
theorem temperedVacuumAdjoint_apply_zero :
    temperedVacuumAdjoint y 0 = -∂_{(1 : ℂ)} (y 0) - ∂_{I} (y 1) + (1 / 2 : ℝ) • y 3 :=
  (rfl)

/-- The $`b_2` component $`-\partial_2 G + \partial_1 C - H_1 / 2` of $`L_0^* (G, C, H_1, H_2)`. -/
@[simp]
theorem temperedVacuumAdjoint_apply_one :
    temperedVacuumAdjoint y 1 = -∂_{I} (y 0) + ∂_{(1 : ℂ)} (y 1) - (1 / 2 : ℝ) • y 2 :=
  (rfl)

/-- The $`p` component $`-\partial_1 H_1 - \partial_2 H_2 + C / 2` of $`L_0^* (G, C, H_1, H_2)`. -/
@[simp]
theorem temperedVacuumAdjoint_apply_two :
    temperedVacuumAdjoint y 2 = -∂_{(1 : ℂ)} (y 2) - ∂_{I} (y 3) + (1 / 2 : ℝ) • y 1 :=
  (rfl)

/-- The $`q` component $`\partial_2 H_1 - \partial_1 H_2 + G / 2` of $`L_0^* (G, C, H_1, H_2)`. -/
@[simp]
theorem temperedVacuumAdjoint_apply_three :
    temperedVacuumAdjoint y 3 = ∂_{I} (y 2) - ∂_{(1 : ℂ)} (y 3) + (1 / 2 : ℝ) • y 0 :=
  (rfl)

/-! ### Agreement with the vacuum operator on Schwartz fields -/

/-- {name}`temperedVacuumOperator` extends {name}`vacuumOperator`: on the components of a real
Schwartz field {lean}`x`, viewed as complex tempered distributions, it gives the components of
{lean}`vacuumOperator x`. -/
theorem temperedVacuumOperator_toTemperedDistribution (x : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4))) :
    temperedVacuumOperator
        (fun i ↦ (x.postcompCLM (ofRealCLM ∘L EuclideanSpace.proj i) : 𝓢'(ℂ, ℂ))) =
      fun i ↦ ((vacuumOperator x).postcompCLM (ofRealCLM ∘L EuclideanSpace.proj i) : 𝓢'(ℂ, ℂ)) := by
  ext1 i
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      temperedVacuumOperator_apply_zero, temperedVacuumOperator_apply_one,
      temperedVacuumOperator_apply_two, temperedVacuumOperator_apply_three,
      lineDerivOp_toTemperedDistributionCLM_postcompCLM]
    simp only [← ContinuousLinearMap.map_smul_of_tower, ← map_add, ← map_sub]
    congr 1
    ext z
    simp [div_eq_inv_mul]

/-- {name}`temperedVacuumAdjoint` extends {name}`vacuumAdjoint`: on the components of a real
Schwartz field {lean}`y`, viewed as complex tempered distributions, it gives the components of
{lean}`vacuumAdjoint y`. -/
theorem temperedVacuumAdjoint_toTemperedDistribution (y : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4))) :
    temperedVacuumAdjoint
        (fun i ↦ (y.postcompCLM (ofRealCLM ∘L EuclideanSpace.proj i) : 𝓢'(ℂ, ℂ))) =
      fun i ↦ ((vacuumAdjoint y).postcompCLM (ofRealCLM ∘L EuclideanSpace.proj i) : 𝓢'(ℂ, ℂ)) := by
  ext1 i
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      temperedVacuumAdjoint_apply_zero, temperedVacuumAdjoint_apply_one,
      temperedVacuumAdjoint_apply_two, temperedVacuumAdjoint_apply_three,
      lineDerivOp_toTemperedDistributionCLM_postcompCLM]
    simp only [← ContinuousLinearMap.map_smul_of_tower, ← map_neg, ← map_add, ← map_sub]
    congr 1
    ext z
    simp [div_eq_inv_mul]

/-- *$`L_0` on tempered fields is the transpose of $`L_0^*` on real Schwartz fields.* For every
field {lean}`Y` of complex tempered distributions and every real Schwartz field {lean}`η`,
$`\sum_i (L_0 Y)_i(\eta_i) = \sum_j Y_j((L_0^* \eta)_j)`. -/
theorem sum_temperedVacuumOperator_apply (Y : Fin 4 → 𝓢'(ℂ, ℂ))
    (η : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4))) :
    ∑ i, temperedVacuumOperator Y i (η.postcompCLM (ofRealCLM ∘L EuclideanSpace.proj i)) =
      ∑ j, Y j ((vacuumAdjoint η).postcompCLM (ofRealCLM ∘L EuclideanSpace.proj j)) := by
  set c : Fin 4 → 𝓢(ℂ, ℂ) := fun j ↦ η.postcompCLM (ofRealCLM ∘L EuclideanSpace.proj j)
  set c' : Fin 4 → 𝓢(ℂ, ℂ) :=
    fun j ↦ (vacuumAdjoint η).postcompCLM (ofRealCLM ∘L EuclideanSpace.proj j)
  obtain ⟨h₀, h₁, h₂, h₃⟩ :
      c' 0 = -∂_{(1 : ℂ)} (c 0) - ∂_{I} (c 1) + (1 / 2 : ℂ) • c 3 ∧
      c' 1 = -∂_{I} (c 0) + ∂_{(1 : ℂ)} (c 1) - (1 / 2 : ℂ) • c 2 ∧
      c' 2 = -∂_{(1 : ℂ)} (c 2) - ∂_{I} (c 3) + (1 / 2 : ℂ) • c 1 ∧
      c' 3 = ∂_{I} (c 2) - ∂_{(1 : ℂ)} (c 3) + (1 / 2 : ℂ) • c 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext z
      simp [c, c', SchwartzMap.lineDerivOp_postcompCLM]
      ring
  simp only [c, c'] at h₀ h₁ h₂ h₃
  simp only [Fin.sum_univ_four, h₀, h₁, h₂, h₃, temperedVacuumOperator_apply_zero,
    temperedVacuumOperator_apply_one, temperedVacuumOperator_apply_two,
    temperedVacuumOperator_apply_three]
  simp [lineDerivOp_apply_apply]
  ring

/-- *$`L_0^*` on tempered fields is the transpose of $`L_0` on real Schwartz fields.* For every
field {lean}`Y` of complex tempered distributions and every real Schwartz field {lean}`η`,
$`\sum_i (L_0^* Y)_i(\eta_i) = \sum_j Y_j((L_0 \eta)_j)`. -/
theorem sum_temperedVacuumAdjoint_apply (Y : Fin 4 → 𝓢'(ℂ, ℂ))
    (η : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4))) :
    ∑ i, temperedVacuumAdjoint Y i (η.postcompCLM (ofRealCLM ∘L EuclideanSpace.proj i)) =
      ∑ j, Y j ((vacuumOperator η).postcompCLM (ofRealCLM ∘L EuclideanSpace.proj j)) := by
  set c : Fin 4 → 𝓢(ℂ, ℂ) := fun j ↦ η.postcompCLM (ofRealCLM ∘L EuclideanSpace.proj j)
  set c' : Fin 4 → 𝓢(ℂ, ℂ) :=
    fun j ↦ (vacuumOperator η).postcompCLM (ofRealCLM ∘L EuclideanSpace.proj j)
  obtain ⟨h₀, h₁, h₂, h₃⟩ :
      c' 0 = ∂_{(1 : ℂ)} (c 0) + ∂_{I} (c 1) + (1 / 2 : ℂ) • c 3 ∧
      c' 1 = ∂_{I} (c 0) - ∂_{(1 : ℂ)} (c 1) + (1 / 2 : ℂ) • c 2 ∧
      c' 2 = ∂_{(1 : ℂ)} (c 2) - ∂_{I} (c 3) - (1 / 2 : ℂ) • c 1 ∧
      c' 3 = ∂_{I} (c 2) + ∂_{(1 : ℂ)} (c 3) + (1 / 2 : ℂ) • c 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext z
      simp [c, c', SchwartzMap.lineDerivOp_postcompCLM]
      ring
  simp only [c, c'] at h₀ h₁ h₂ h₃
  simp only [Fin.sum_univ_four, h₀, h₁, h₂, h₃, temperedVacuumAdjoint_apply_zero,
    temperedVacuumAdjoint_apply_one, temperedVacuumAdjoint_apply_two,
    temperedVacuumAdjoint_apply_three]
  simp [lineDerivOp_apply_apply]
  ring

/-! ### The Weitzenböck identities -/

/-- *The Weitzenböck identity at the vacuum* on tempered fields: $`L_0^* L_0 = -\Delta + 1 / 4`. -/
theorem temperedVacuumAdjoint_temperedVacuumOperator :
    temperedVacuumAdjoint (temperedVacuumOperator x) = fun i ↦ -Δ (x i) + (1 / 4 : ℝ) • x i := by
  ext1 i
  fin_cases i <;>
  · simp [laplacian_eq_lineDerivOp_one_I, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_smul,
      sub_eq_add_neg, lineDerivOp_comm _ I (1 : ℂ)]
    module

/-- The reverse Weitzenböck identity at the vacuum on tempered fields:
$`L_0 L_0^* = -\Delta + 1 / 4`. -/
theorem temperedVacuumOperator_temperedVacuumAdjoint :
    temperedVacuumOperator (temperedVacuumAdjoint y) = fun i ↦ -Δ (y i) + (1 / 4 : ℝ) • y i := by
  ext1 i
  fin_cases i <;>
  · simp [laplacian_eq_lineDerivOp_one_I, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_smul,
      sub_eq_add_neg, lineDerivOp_comm _ I (1 : ℂ)]
    module

/-! ### The inverses of the vacuum operator and its adjoint -/

private theorem temperedVacuumOperator_temperedVacuumAdjoint_laplacianResolvent :
    temperedVacuumOperator (temperedVacuumAdjoint fun i ↦ laplacianResolvent ℂ (1 / 4) (y i)) =
      y := by
  rw [temperedVacuumOperator_temperedVacuumAdjoint]
  ext1 i
  exact neg_laplacian_laplacianResolvent_add_smul (by norm_num) (y i)

private theorem temperedVacuumAdjoint_temperedVacuumOperator_laplacianResolvent :
    temperedVacuumAdjoint (temperedVacuumOperator fun i ↦ laplacianResolvent ℂ (1 / 4) (y i)) =
      y := by
  rw [temperedVacuumAdjoint_temperedVacuumOperator]
  ext1 i
  exact neg_laplacian_laplacianResolvent_add_smul (by norm_num) (y i)

/-- The vacuum operator has trivial kernel on tempered fields. -/
theorem temperedVacuumOperator_injective : Function.Injective temperedVacuumOperator :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ funext fun i ↦
    eq_zero_of_neg_laplacian_add_smul_eq_zero (c := 1 / 4) (by norm_num) <| by
      rw [← congrFun (temperedVacuumAdjoint_temperedVacuumOperator x) i, hx, map_zero,
        Pi.zero_apply]

/-- The adjoint of the vacuum operator has trivial kernel on tempered fields. -/
theorem temperedVacuumAdjoint_injective : Function.Injective temperedVacuumAdjoint :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ funext fun i ↦
    eq_zero_of_neg_laplacian_add_smul_eq_zero (c := 1 / 4) (by norm_num) <| by
      rw [← congrFun (temperedVacuumOperator_temperedVacuumAdjoint x) i, hx, map_zero,
        Pi.zero_apply]

/-- *The vacuum operator is invertible on tempered fields*: $`L_0` as a continuous linear
automorphism of the fields of tempered distributions. Its inverse is
$`L_0^{-1} = L_0^* (-\Delta + 1 / 4)^{-1}` ({forward}`temperedVacuumOperatorEquiv_symm_apply`). -/
def temperedVacuumOperatorEquiv : (Fin 4 → 𝓢'(ℂ, ℂ)) ≃L[ℂ] (Fin 4 → 𝓢'(ℂ, ℂ)) :=
  .ofContinuousLinearMap temperedVacuumOperator
    (temperedVacuumAdjoint ∘L .piMap fun _ ↦ laplacianResolvent ℂ (1 / 4))
    -- `ContinuousLinearMap.piMap` applies the resolvent componentwise, by definition.
    (ContinuousLinearMap.ext fun y ↦
      temperedVacuumOperator_temperedVacuumAdjoint_laplacianResolvent y)
    (ContinuousLinearMap.ext fun _ ↦ temperedVacuumOperator_injective <|
      temperedVacuumOperator_temperedVacuumAdjoint_laplacianResolvent _)

/-- *The adjoint of the vacuum operator is invertible on tempered fields*: $`L_0^*` as a continuous
linear automorphism of the fields of tempered distributions. Its inverse is
$`(L_0^*)^{-1} = L_0 (-\Delta + 1 / 4)^{-1}` ({forward}`temperedVacuumAdjointEquiv_symm_apply`). -/
def temperedVacuumAdjointEquiv : (Fin 4 → 𝓢'(ℂ, ℂ)) ≃L[ℂ] (Fin 4 → 𝓢'(ℂ, ℂ)) :=
  .ofContinuousLinearMap temperedVacuumAdjoint
    (temperedVacuumOperator ∘L .piMap fun _ ↦ laplacianResolvent ℂ (1 / 4))
    -- `ContinuousLinearMap.piMap` applies the resolvent componentwise, by definition.
    (ContinuousLinearMap.ext fun y ↦
      temperedVacuumAdjoint_temperedVacuumOperator_laplacianResolvent y)
    (ContinuousLinearMap.ext fun _ ↦ temperedVacuumAdjoint_injective <|
      temperedVacuumAdjoint_temperedVacuumOperator_laplacianResolvent _)

@[simp]
theorem coe_temperedVacuumOperatorEquiv : ⇑temperedVacuumOperatorEquiv = temperedVacuumOperator :=
  (rfl)

@[simp]
theorem coe_temperedVacuumAdjointEquiv : ⇑temperedVacuumAdjointEquiv = temperedVacuumAdjoint :=
  (rfl)

/-- The inverse of the vacuum operator on tempered fields is
$`L_0^{-1} = L_0^* (-\Delta + 1 / 4)^{-1}`. -/
theorem temperedVacuumOperatorEquiv_symm_apply :
    temperedVacuumOperatorEquiv.symm y =
      temperedVacuumAdjoint fun i ↦ laplacianResolvent ℂ (1 / 4) (y i) :=
  (rfl)

/-- The inverse of the adjoint of the vacuum operator on tempered fields is
$`(L_0^*)^{-1} = L_0 (-\Delta + 1 / 4)^{-1}`. -/
theorem temperedVacuumAdjointEquiv_symm_apply :
    temperedVacuumAdjointEquiv.symm y =
      temperedVacuumOperator fun i ↦ laplacianResolvent ℂ (1 / 4) (y i) :=
  (rfl)

@[simp]
theorem temperedVacuumOperator_temperedVacuumOperatorEquiv_symm :
    temperedVacuumOperator (temperedVacuumOperatorEquiv.symm y) = y :=
  temperedVacuumOperatorEquiv.apply_symm_apply y

@[simp]
theorem temperedVacuumOperatorEquiv_symm_temperedVacuumOperator :
    temperedVacuumOperatorEquiv.symm (temperedVacuumOperator x) = x :=
  temperedVacuumOperatorEquiv.symm_apply_apply x

@[simp]
theorem temperedVacuumAdjoint_temperedVacuumAdjointEquiv_symm :
    temperedVacuumAdjoint (temperedVacuumAdjointEquiv.symm y) = y :=
  temperedVacuumAdjointEquiv.apply_symm_apply y

@[simp]
theorem temperedVacuumAdjointEquiv_symm_temperedVacuumAdjoint :
    temperedVacuumAdjointEquiv.symm (temperedVacuumAdjoint x) = x :=
  temperedVacuumAdjointEquiv.symm_apply_apply x

/-! ### The Sobolev scale -/

variable {s : ℝ} {x y}

/-- *The vacuum operator has order one*: $`L_0` maps $`H^s` to $`H^{s-1}`. -/
theorem memSobolev_temperedVacuumOperator (hx : ∀ i, MemSobolev s 2 (x i)) (i : Fin 4) :
    MemSobolev (s - 1) 2 (temperedVacuumOperator x i) := by
  have hd (j : Fin 4) (v : ℂ) : MemSobolev (s - 1) 2 (∂_{v} (x j)) := (hx j).lineDerivOp
  have h₀ (j : Fin 4) : MemSobolev (s - 1) 2 ((1 / 2 : ℝ) • x j) :=
    ((hx j).mono (s' := s - 1) (by linarith)).smul_of_tower _
  fin_cases i
  exacts [((hd 0 1).add (hd 1 I)).add (h₀ 3), ((hd 0 I).sub (hd 1 1)).add (h₀ 2),
    ((hd 2 1).sub (hd 3 I)).sub (h₀ 1), ((hd 2 I).add (hd 3 1)).add (h₀ 0)]

/-- The adjoint of the vacuum operator has order one: $`L_0^*` maps $`H^s` to $`H^{s-1}`. -/
theorem memSobolev_temperedVacuumAdjoint (hy : ∀ i, MemSobolev s 2 (y i)) (i : Fin 4) :
    MemSobolev (s - 1) 2 (temperedVacuumAdjoint y i) := by
  have hd (j : Fin 4) (v : ℂ) : MemSobolev (s - 1) 2 (∂_{v} (y j)) := (hy j).lineDerivOp
  have h₀ (j : Fin 4) : MemSobolev (s - 1) 2 ((1 / 2 : ℝ) • y j) :=
    ((hy j).mono (s' := s - 1) (by linarith)).smul_of_tower _
  fin_cases i
  exacts [((hd 0 1).neg.sub (hd 1 I)).add (h₀ 3), ((hd 0 I).neg.add (hd 1 1)).sub (h₀ 2),
    ((hd 2 1).neg.sub (hd 3 I)).add (h₀ 1), ((hd 2 I).sub (hd 3 1)).add (h₀ 0)]

/-- *The inverse of the vacuum operator gains one derivative*: $`L_0^{-1}` maps $`H^s` to
$`H^{s+1}`. -/
theorem memSobolev_temperedVacuumOperatorEquiv_symm (hy : ∀ i, MemSobolev s 2 (y i))
    (i : Fin 4) : MemSobolev (s + 1) 2 (temperedVacuumOperatorEquiv.symm y i) := by
  rw [temperedVacuumOperatorEquiv_symm_apply, show s + 1 = s + 2 - 1 by ring]
  exact memSobolev_temperedVacuumAdjoint
    (fun j ↦ (hy j).laplacianResolvent (c := 1 / 4) (by norm_num)) i

/-- The inverse of the adjoint of the vacuum operator gains one derivative: $`(L_0^*)^{-1}` maps
$`H^s` to $`H^{s+1}`. -/
theorem memSobolev_temperedVacuumAdjointEquiv_symm (hy : ∀ i, MemSobolev s 2 (y i))
    (i : Fin 4) : MemSobolev (s + 1) 2 (temperedVacuumAdjointEquiv.symm y i) := by
  rw [temperedVacuumAdjointEquiv_symm_apply, show s + 1 = s + 2 - 1 by ring]
  exact memSobolev_temperedVacuumOperator
    (fun j ↦ (hy j).laplacianResolvent (c := 1 / 4) (by norm_num)) i

/-- *The vacuum operator restricts to a bijection $`H^s \to H^{s-1}`*: a tempered field {lean}`x`
lies in $`H^s` if and only if $`L_0 x` lies in $`H^{s-1}`. Since $`L_0` is bijective on tempered
fields ({name}`temperedVacuumOperatorEquiv`), it restricts to a bijection from $`H^s` onto
$`H^{s-1}`, for every real {lean}`s`. -/
theorem memSobolev_temperedVacuumOperator_iff :
    (∀ i, MemSobolev (s - 1) 2 (temperedVacuumOperator x i)) ↔ ∀ i, MemSobolev s 2 (x i) := by
  refine ⟨fun h i ↦ ?_, memSobolev_temperedVacuumOperator⟩
  simpa using memSobolev_temperedVacuumOperatorEquiv_symm h i

/-- The adjoint of the vacuum operator restricts to a bijection $`H^s \to H^{s-1}`: a tempered field
{lean}`y` lies in $`H^s` if and only if $`L_0^* y` lies in $`H^{s-1}`. Since $`L_0^*` is bijective
on tempered fields ({name}`temperedVacuumAdjointEquiv`), it restricts to a bijection from $`H^s`
onto $`H^{s-1}`, for every real {lean}`s`. -/
theorem memSobolev_temperedVacuumAdjoint_iff :
    (∀ i, MemSobolev (s - 1) 2 (temperedVacuumAdjoint y i)) ↔ ∀ i, MemSobolev s 2 (y i) := by
  refine ⟨fun h i ↦ ?_, memSobolev_temperedVacuumAdjoint⟩
  simpa using memSobolev_temperedVacuumAdjointEquiv_symm h i

end TauCeti.Vortex
