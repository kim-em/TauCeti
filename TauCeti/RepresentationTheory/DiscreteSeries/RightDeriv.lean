/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.Lie
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import scripts.DocRoles

set_option doc.verso true

/-!
# The chain rule for right derivatives on the unitary group of a Hermitian form

Let $`J` be a Hermitian involution, the Gram matrix of a Hermitian form, and let
$`U(J) =` {forward_lean}`Matrix.unitaryGroupOf J`. This file records the calculus of the foundation
layer's {name}`TauCeti.rightDeriv` on smooth functions on $`U(J)`:

* {forward}`TauCeti.smoothUnitaryFunctions.continuous`: a smooth function on $`U(J)` is
  continuous.
* {forward}`TauCeti.mem_unitaryLieAlgebraOf_of_hasDerivAt`: the logarithmic derivative of a
  curve in $`U(J)` lies in the unitary Lie algebra $`\mathfrak{u}(J)`.
* {forward}`TauCeti.hasDerivAt_rightDeriv_of_hasDerivAt` and
  {forward}`TauCeti.hasDerivAt_rightDeriv_expU`: the chain rule along a curve whose
  logarithmic derivative is a matrix $`X`, and along the one-parameter subgroups
  $`t \mapsto g \cdot \operatorname{expU}(t \cdot Y)`.
* {forward}`TauCeti.rightDeriv_apply_eq_of_hasFDerivAt` and
  {forward}`TauCeti.rightDeriv_eventuallyEq_clm_comp_of_eventuallyEq`:
  right derivatives are computed by any smooth extension to matrices, and are local.

## Provenance

Adapted from the chain-rule part of
[src/Lib/DiscreteSeries/FlenstedJensen/RightDerivatives.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/DiscreteSeries/FlenstedJensen/RightDerivatives.lean)
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC):
New.SmoothU.continuous, New.hasDerivAt\_curve, New.hasDerivAt\_rightDeriv\_expU,
New.rightDeriv\_apply\_eq\_of\_hasFDerivAt and New.rightDeriv\_comp\_clm, with the formulation
changes described in the provenance of
{module -checked}`TauCeti.RepresentationTheory.DiscreteSeries.BumpFunctions`: the group is
{name}`Matrix.unitaryGroupOf` $`J` for a general Hermitian involution $`J`, not the sign-matrix
group $`U(\operatorname{signMatrix}(\varepsilon))` of the source, and the source's bundled GlModule
actions are the bare Lie homomorphisms {name}`TauCeti.rightDeriv` of the foundation layer. The
supporting lemma
{forward (full := TauCeti.mem_unitaryLieAlgebraOf_of_hasDerivAt)}`mem_unitaryLieAlgebraOf_of_hasDerivAt`
is new.
-/

public section

open Matrix Topology ContinuousLinearMap

open scoped ContDiff Matrix.Norms.Operator Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-! ### Smooth functions on the group are continuous -/

/-- A smooth function on $`U(J)` is continuous. -/
@[fun_prop]
theorem smoothUnitaryFunctions.continuous (f : smoothUnitaryFunctions J V) :
    Continuous f.val := by
  obtain ⟨F, rfl⟩ := smoothMatrixFunctions.restrictUnitary.surjective_rangeRestrict f
  have hfun : (smoothMatrixFunctions.restrictUnitary.rangeRestrict F).val
      = fun g : Matrix.unitaryGroupOf J ↦ F.val g.val.val :=
    funext fun g ↦ smoothMatrixFunctions.restrictUnitary_apply F g
  rw [hfun]
  exact (smoothMatrixFunctions.differentiable_coe F).continuous.comp
    Matrix.unitaryGroupOf.continuous_val


/-- If a curve {lean}`γ` in $`U(J)` has matrix derivative $`(\gamma(t)) \cdot X` at {lean}`t`, then
{lean}`X` lies in the unitary Lie algebra $`\mathfrak{u}(J)`: differentiating
$`\gamma(s)^{\mathsf{H}} \cdot J \cdot \gamma(s) = J` at {lean}`t` gives {lean}`Xᴴ * J + J * X = 0`.
-/
theorem mem_unitaryLieAlgebraOf_of_hasDerivAt {γ : ℝ → Matrix.unitaryGroupOf J} {t : ℝ}
    {X : Matrix n n ℂ}
    (hγ : HasDerivAt (fun s : ℝ ↦ (γ s).val.val) ((γ t).val.val * X) t) :
    X ∈ unitaryLieAlgebraOf J := by
  have hmem : ∀ s : ℝ, (γ s).val.valᴴ * J * (γ s).val.val = J := fun s ↦
    Matrix.mem_unitaryGroupOf_iff.1 (γ s).property
  have hstar : HasDerivAt (fun s : ℝ ↦ (γ s).val.valᴴ) ((γ t).val.val * X)ᴴ t := by
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    have hγij : HasDerivAt (fun s : ℝ ↦ (γ s).val.val j i) (((γ t).val.val * X) j i) t :=
      (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hγ) j)) i
    simpa only [Matrix.conjTranspose_apply] using hγij.star
  have hprod : HasDerivAt (fun s : ℝ ↦ (γ s).val.valᴴ * J * (γ s).val.val)
      (((γ t).val.val * X)ᴴ * J * (γ t).val.val
        + (γ t).val.valᴴ * J * ((γ t).val.val * X)) t :=
    (hstar.mul_const J).mul hγ
  have hzero := hprod.unique ((hasDerivAt_const t J).congr_of_eventuallyEq
    (.of_forall hmem))
  rw [mem_unitaryLieAlgebraOf_iff]
  have e1 : (γ t).val.valᴴ * J * (γ t).val.val = J := hmem t
  have e2 : ((γ t).val.val * X)ᴴ * J * (γ t).val.val = Xᴴ * J := by
    rw [conjTranspose_mul]
    calc Xᴴ * (γ t).val.valᴴ * J * (γ t).val.val
        = Xᴴ * ((γ t).val.valᴴ * J * (γ t).val.val) := by
          simp only [Matrix.mul_assoc]
      _ = Xᴴ * J := by rw [e1]
  have e3 : (γ t).val.valᴴ * J * ((γ t).val.val * X) = J * X := by
    calc (γ t).val.valᴴ * J * ((γ t).val.val * X)
        = ((γ t).val.valᴴ * J * (γ t).val.val) * X := by
          simp only [Matrix.mul_assoc]
      _ = J * X := by rw [e1]
  rw [e2, e3] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-- Chain rule along a curve {lean}`γ` in $`U(J)`: if the matrix of {lean}`γ` satisfies
$`\gamma'(t) = \gamma(t) X`, then, for a smooth function {lean}`f` on the group, the derivative of
$`f \circ \gamma` at {lean}`t` is the right derivative of {lean}`f` along {lean}`X` at {lean}`γ t`.
-/
theorem hasDerivAt_rightDeriv_of_hasDerivAt (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (f : smoothUnitaryFunctions J V)
    {γ : ℝ → Matrix.unitaryGroupOf J} {t : ℝ} {X : Matrix n n ℂ}
    (hγ : HasDerivAt (fun s : ℝ ↦ (γ s).val.val) ((γ t).val.val * X) t) :
    HasDerivAt (fun s : ℝ ↦ f.val (γ s)) ((rightDeriv hJ hJJ X f).val (γ t)) t := by
  obtain ⟨F, rfl⟩ := smoothMatrixFunctions.restrictUnitary.surjective_rangeRestrict f
  have hX : X ∈ unitaryLieAlgebraOf J := mem_unitaryLieAlgebraOf_of_hasDerivAt hγ
  have h_re : ((unitaryLiePart hJ hJJ X : unitaryLieAlgebraOf J) : Matrix n n ℂ) = X :=
    coe_unitaryLiePart_of_mem hJ hJJ hX
  have h_im : ((unitaryLiePart hJ hJJ (-Complex.I • X) : unitaryLieAlgebraOf J) :
      Matrix n n ℂ) = 0 := by
    rw [unitaryLiePart_neg_I_smul_of_mem hJ hJJ hX, ZeroMemClass.coe_zero]
  have key := (smoothMatrixFunctions.differentiable_coe F _).hasFDerivAt.comp_hasDerivAt t hγ
  have e1 : (rightDeriv hJ hJJ X
        (smoothMatrixFunctions.restrictUnitary.rangeRestrict F)).val (γ t)
      = fderiv ℝ F.val (γ t).val.val ((γ t).val.val * X) := by
    rw [rightDeriv_restrictUnitary]
    have hpt : (smoothMatrixFunctions.restrictUnitary.rangeRestrict
        (rightDerivMatrix hJ hJJ X F)).val (γ t)
        = (rightDerivMatrix hJ hJJ X F).val (γ t).val.val :=
      smoothMatrixFunctions.restrictUnitary_apply _ _
    rw [hpt, rightDerivMatrix_apply_apply, h_re, h_im]
    simp
  rw [e1]
  have hfun : (fun s ↦ (smoothMatrixFunctions.restrictUnitary.rangeRestrict F).val (γ s))
      = fun s ↦ F.val (γ s).val.val :=
    funext fun s ↦ smoothMatrixFunctions.restrictUnitary_apply F (γ s)
  rw [hfun]
  exact key

/-- For a smooth function {lean}`f` on $`U(J)`, a point {lean}`g` of the group and {lean}`Y` in its
Lie algebra, the derivative of {lean}`fun s : ℝ ↦ f.val (g * expU (s • Y))` at {lean}`t` is the
right derivative of {lean}`f` along {lean}`Y` at {lean}`g * expU (t • Y)`. -/
theorem hasDerivAt_rightDeriv_expU (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (f : smoothUnitaryFunctions J V) (g : Matrix.unitaryGroupOf J)
    (Y : unitaryLieAlgebraOf J) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f.val (g * expU (s • Y)))
      ((rightDeriv hJ hJJ (Y : Matrix n n ℂ) f).val
        (g * expU (t • Y))) t :=
  hasDerivAt_rightDeriv_of_hasDerivAt hJ hJJ f (hasDerivAt_const_mul_expU_smul_const Y g t)

/-- If a smooth function {lean}`f` on $`U(J)` is the restriction of a function {lean}`F` on matrices
with complex derivative {lean}`D` at {lean}`g`, then the right derivative of {lean}`f` along a
complex matrix {lean}`X` has the value $`D(g X)` at {lean}`g`. -/
theorem rightDeriv_apply_eq_of_hasFDerivAt (hJ : Jᴴ = J) (hJJ : J * J = 1)
    {f : smoothUnitaryFunctions J V} {F : Matrix n n ℂ → V}
    {g : Matrix.unitaryGroupOf J} {D : Matrix n n ℂ →L[ℂ] V}
    (hF : HasFDerivAt F D g.val.val)
    (h_restrict : ∀ x : Matrix.unitaryGroupOf J, F x.val.val = f.val x)
    (X : Matrix n n ℂ) :
    (rightDeriv hJ hJJ X f).val g = D (g.val.val * X) := by
  have h_real (Y : unitaryLieAlgebraOf J) :
      (rightDeriv hJ hJJ (Y : Matrix n n ℂ) f).val g = D (g.val.val * (Y : Matrix n n ℂ)) := by
    have h_chain : HasDerivAt (fun s : ℝ ↦ f.val (g * expU (s • Y)))
        ((D.restrictScalars ℝ) (g.val.val * (Y : Matrix n n ℂ))) 0 := by
      have h1 := (hF.restrictScalars ℝ).comp_hasDerivAt_of_eq 0
        (hasDerivAt_const_mul_expU_smul_const Y g 0) (by simp)
      convert h1 using 1
      · funext s
        exact (h_restrict _).symm
      · congr 1
        simp only [zero_smul, expU_zero, mul_one]
    have h2 := hasDerivAt_rightDeriv_expU hJ hJJ f g Y 0
    have h_eq := h2.unique h_chain
    have h_norm : (rightDeriv hJ hJJ (Y : Matrix n n ℂ) f).val g
        = (D.restrictScalars ℝ) (g.val.val * (Y : Matrix n n ℂ)) := by
      simpa only [zero_smul, expU_zero, mul_one] using h_eq
    exact h_norm.trans (congr_fun (ContinuousLinearMap.coe_restrictScalars' D) _)
  rw [eq_unitaryLiePart_add_I_smul hJ hJJ X]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, Matrix.mul_add,
    Matrix.mul_smul, h_real]

/-- Right derivatives of smooth functions on $`U(J)` are local and commute with continuous linear
maps {lean}`L`: if $`f' = L \circ f` near {lean}`g`, then $`X f' = L \circ X f` near {lean}`g`. -/
theorem rightDeriv_eventuallyEq_clm_comp_of_eventuallyEq (hJ : Jᴴ = J) (hJJ : J * J = 1)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {X : Matrix n n ℂ} {f : smoothUnitaryFunctions J V}
    {f' : smoothUnitaryFunctions J W} {g : Matrix.unitaryGroupOf J}
    (L : V →L[ℂ] W) (h_germ : f'.val =ᶠ[𝓝 g] L ∘ f.val) :
    (rightDeriv hJ hJJ X f').val =ᶠ[𝓝 g] L ∘ (rightDeriv hJ hJJ X f).val := by
  filter_upwards [h_germ.eventually_nhds] with y hy
  have h_real (Y : unitaryLieAlgebraOf J) :
      (rightDeriv hJ hJJ (Y : Matrix n n ℂ) f').val y
        = L ((rightDeriv hJ hJJ (Y : Matrix n n ℂ) f).val y) := by
    have h_tendsto : Filter.Tendsto (fun t : ℝ ↦ y * expU (t • Y)) (𝓝 0) (𝓝 y) := by
      have hemb := Matrix.unitaryGroupOf.isClosedEmbedding_val
        (IsUnit.of_mul_eq_one J hJJ)
      have hcont : Continuous fun t : ℝ ↦ y * expU (t • Y) := by
        have hfun : (fun g : Matrix.unitaryGroupOf J ↦ g.val.val)
              ∘ (fun t : ℝ ↦ y * expU (t • Y))
            = fun t : ℝ ↦ y.val.val * (expU (t • Y)).val.val := by
          funext t
          simp only [Function.comp_apply, Subgroup.coe_mul, Units.val_mul]
        have hcomp : Continuous ((fun g : Matrix.unitaryGroupOf J ↦ g.val.val)
            ∘ (fun t : ℝ ↦ y * expU (t • Y))) := by
          rw [hfun]
          exact continuous_iff_continuousAt.mpr fun t ↦
            (hasDerivAt_const_mul_expU_smul_const Y y t).continuousAt
        exact hemb.isEmbedding.continuous_iff.mpr hcomp
      exact hcont.tendsto' 0 y (by simp)
    have hev : (fun t : ℝ ↦ f'.val (y * expU (t • Y)))
        =ᶠ[𝓝 0] (L.restrictScalars ℝ) ∘ (fun s : ℝ ↦ f.val (y * expU (s • Y))) :=
      h_tendsto.eventually hy
    have h_deriv : HasDerivAt (fun t : ℝ ↦ f'.val (y * expU (t • Y)))
        (L ((rightDeriv hJ hJJ (Y : Matrix n n ℂ) f).val (y * expU ((0 : ℝ) • Y)))) 0 :=
      ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_rightDeriv_expU hJ hJJ f y Y 0)).congr_of_eventuallyEq hev
    have h3 := (hasDerivAt_rightDeriv_expU hJ hJJ f' y Y 0).unique h_deriv
    simpa using h3
  rw [eq_unitaryLiePart_add_I_smul hJ hJJ X]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    h_real]

end TauCeti
