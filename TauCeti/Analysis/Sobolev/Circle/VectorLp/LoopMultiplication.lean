/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LoopMultiplication
public import TauCeti.Analysis.Sobolev.Circle.VectorLp
import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by a loop acts pointwise on $`L^2` representatives

Let $`F` be a finite-dimensional complex inner product space and $`S` a continuous loop of
real-linear maps of $`F`. Multiplication by $`S` on $`H^0(F)`
({name}`TauCeti.CircleSobolev.mulLoopL2`) is defined as the continuous extension of
$`f \mapsto (t \mapsto S(t)(f(t)))` from the classes of continuous loops, so it is only
characterized on those classes. This file reads it on all of $`H^0(F)` through the identification
{name}`TauCeti.CircleSobolev.toVectorLpₗᵢ` of $`H^0(F)` with $`L^2(\operatorname{AddCircle}(T), F)`:
the $`L^2` function of $`\operatorname{mulLoopL2}(T, S, a)` is almost everywhere
$`t \mapsto S(t)(f(t))`, for $`f` the $`L^2` function of $`a`
({forward}`TauCeti.CircleSobolev.toVectorLpₗᵢ_mulLoopL2_ae_eq`).

The proof compares two bounded operators on $`H^0(F)`:
{forward_lean (ns := TauCeti.CircleSobolev)}`toVectorLpₗᵢ` after $`\operatorname{mulLoopL2}(T, S)`,
and the multiplication operator {name}`BoundedContinuousFunction.mulLp` of $`L^2` after
{forward_lean (ns := TauCeti.CircleSobolev)}`toVectorLpₗᵢ`. Both send the class of a continuous loop
$`f` to the class of $`t \mapsto S(t)(f(t))`, since the $`L^2` function of the class of $`f` is $`f`
itself ({forward}`TauCeti.CircleSobolev.toVectorLpₗᵢ_ofContinuousMap`), and these classes are dense.

## Main results

* {forward}`TauCeti.CircleSobolev.toVectorLpₗᵢ_ofContinuousMap`: the $`L^2` function of the class of
  a continuous loop is the loop.
* {forward}`TauCeti.CircleSobolev.toVectorLpₗᵢ_mulLoopL2_ae_eq`: multiplication by a loop acts
  pointwise on $`L^2` representatives.
-/

public section

open MeasureTheory AddCircle
open ContinuousMap (applyContinuousLinearMap applyContinuousLinearMap_apply)
open scoped BoundedContinuousFunction

namespace TauCeti.CircleSobolev

variable (T : ℝ) [Fact (0 < T)] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- A finite-dimensional complex space is complete, as $`H^0(F) \simeq L^2` needs. -/
local instance instCompleteSpaceVectorLpLoopMultiplication : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

/-- *The $`L^2` function of a continuous loop.* The element of
$`L^2(\operatorname{AddCircle}(T), F)` attached to the class in $`H^0(F)` of a continuous loop
{lean}`f` is the class of {lean}`f`. -/
@[simp]
theorem toVectorLpₗᵢ_ofContinuousMap (f : C(AddCircle T, F)) :
    toVectorLpₗᵢ T (ofContinuousMap T f) = ContinuousMap.toLp 2 haarAddCircle ℂ f := by
  refine (toVectorLpₗᵢ T).symm.injective (CircleSobolev.ext (funext fun n ↦ ?_))
  rw [LinearIsometryEquiv.symm_apply_apply, coeff_toVectorLpₗᵢ_symm, coeff_ofContinuousMap,
    AddCircle.fourierCoeff_congr_ae
      (ContinuousMap.coeFn_toLp (E := F) (p := 2) (μ := haarAddCircle) (𝕜 := ℂ) f)]

/-- *Multiplication by a loop acts pointwise.* For a continuous loop {lean}`S` of real-linear maps
of {lean}`F` and $`a \in H^0(F)` with $`L^2` function $`f`, the $`L^2` function of
{lean}`mulLoopL2 T S a` is almost everywhere $`t \mapsto S(t)(f(t))`. -/
theorem toVectorLpₗᵢ_mulLoopL2_ae_eq (S : C(AddCircle T, F →L[ℝ] F)) (a : CircleSobolev 0 F) :
    toVectorLpₗᵢ T (mulLoopL2 T S a) =ᵐ[haarAddCircle]
      fun t ↦ S t (toVectorLpₗᵢ T a t) := by
  set Sb : AddCircle T →ᵇ (F →L[ℝ] F) := BoundedContinuousFunction.mkOfCompact S
  set e : CircleSobolev 0 F →L[ℝ] Lp F 2 (haarAddCircle (T := T)) :=
    (toVectorLpₗᵢ T).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have he (b : CircleSobolev 0 F) : e b = toVectorLpₗᵢ T b := by
    simp only [e, ContinuousLinearMap.coe_restrictScalars',
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  -- The two operators agree on the dense classes of continuous loops.
  have hcont (f : C(AddCircle T, F)) : e (mulLoopL2 T S (ofContinuousMap T f)) =
      Sb.mulLp haarAddCircle 2 ENNReal.ofNat_ne_top (e (ofContinuousMap T f)) := by
    rw [he, he, mulLoopL2_ofContinuousMap, toVectorLpₗᵢ_ofContinuousMap,
      toVectorLpₗᵢ_ofContinuousMap]
    refine ((BoundedContinuousFunction.mulLp_eq_iff (p := 2)).2 ?_).symm
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := haarAddCircle) (𝕜 := ℂ) f,
      ContinuousMap.coeFn_toLp (p := 2) (μ := haarAddCircle) (𝕜 := ℂ)
        (applyContinuousLinearMap S f)] with t ht hSt
    rw [ht, hSt, applyContinuousLinearMap_apply, BoundedContinuousFunction.mkOfCompact_apply]
  have key : e.comp (mulLoopL2 T S) = (Sb.mulLp haarAddCircle 2 ENNReal.ofNat_ne_top).comp e :=
    DFunLike.coe_injective ((denseRange_ofContinuousMap T).equalizer
      (e.comp (mulLoopL2 T S)).continuous
      ((Sb.mulLp haarAddCircle 2 ENNReal.ofNat_ne_top).comp e).continuous (funext hcont))
  rw [← he, ← ContinuousLinearMap.comp_apply, key, ContinuousLinearMap.comp_apply]
  filter_upwards [BoundedContinuousFunction.coeFn_mulLp (μ := haarAddCircle) ENNReal.ofNat_ne_top Sb
    (e a)] with t ht
  rw [ht, he, BoundedContinuousFunction.mkOfCompact_apply]

end TauCeti.CircleSobolev
