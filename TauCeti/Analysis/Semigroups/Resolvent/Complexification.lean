/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars
public import TauCeti.Analysis.Semigroups.Complexification
import scripts.DocRoles

set_option doc.verso true

/-!
# The resolvent of a complexified strongly continuous semigroup

Let $`S` be a C₀-semigroup on a real Banach space $`X` with generator $`A`, and let
$`S_{\mathbb{C}}` be its componentwise complexification on $`X_{\mathbb{C}}`
({name (full := TauCeti.Semigroups.StronglyContinuousSemigroup.complexify)}`StronglyContinuousSemigroup.complexify`),
a complex-linear semigroup whose complex generator $`A_{\mathbb{C}}` acts by
$`A_{\mathbb{C}}(x + i y) = A(x) + i A(y)`.

This file shows that the resolvent commutes with complexification at real spectral parameters:
every real point $`\lambda` of the resolvent set of $`A` is a point of the complex resolvent set of
$`A_{\mathbb{C}}`, and there

$`R(\lambda, A_{\mathbb{C}}) = R(\lambda, A)_{\mathbb{C}}`.

No growth bound is needed; the proof goes through the componentwise description of the generator
graph and the graph form of {name}`LinearPMap.IsResolventAt`.

Together with the complex half-plane theory of
{module -checked}`TauCeti.Analysis.Semigroups.Resolvent.Complex`, applied to $`S_{\mathbb{C}}` with
the growth bound
{name (full := TauCeti.Semigroups.StronglyContinuousSemigroup.HasGrowthBound.complexify)}`HasGrowthBound.complexify`,
this realizes the complex resolvent of a real semigroup: the half-plane
$`\omega < \operatorname{re} \lambda` lies in the resolvent set of $`A_{\mathbb{C}}`, the resolvent
is holomorphic there and satisfies
$`\|R(\lambda, A_{\mathbb{C}})^n\| \le M / (\operatorname{re} \lambda - \omega)^n`, and on the real
axis it is the complexification of the real resolvent of $`A`, with the same norm.

## Main results

* {forward (full := TauCeti.Semigroups.StronglyContinuousSemigroup.isResolventAt_complexify_generator)}`StronglyContinuousSemigroup.isResolventAt_complexify_generator`:
  a real inverse of $`\lambda \cdot I - A` complexifies to an inverse of
  $`\lambda \cdot I - A_{\mathbb{C}}` over the reals.
* {forward (full := TauCeti.Semigroups.StronglyContinuousSemigroup.resolvent_complexify_generator)}`StronglyContinuousSemigroup.resolvent_complexify_generator`:
  the real resolvent of the generator of $`S_{\mathbb{C}}` is the complexified resolvent.
* {forward (full := TauCeti.Semigroups.StronglyContinuousSemigroup.ofReal_mem_continuousResolventSet_complexify_complexGenerator)}`StronglyContinuousSemigroup.ofReal_mem_continuousResolventSet_complexify_complexGenerator`
  and
  {forward (full := TauCeti.Semigroups.StronglyContinuousSemigroup.resolvent_complexify_complexGenerator_ofReal)}`StronglyContinuousSemigroup.resolvent_complexify_complexGenerator_ofReal`:
  the same statements for the complex generator $`A_{\mathbb{C}}` at the real point $`\lambda`,
  viewed as a complex number.

## References

* K.-J. Engel and R. Nagel, _One-Parameter Semigroups for Linear Evolution Equations_,
  Sections II.2.1 and IV.1.
-/

public section

noncomputable section

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

open TauCeti.Complexification

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A real inverse {lean}`R` of $`\lambda \cdot I - A`, with $`A` the generator of {lean}`S`,
complexifies to an inverse of $`\lambda \cdot I - A_{\mathbb{C}}` for the generator
$`A_{\mathbb{C}}` of the complexified semigroup. -/
theorem isResolventAt_complexify_generator (S : StronglyContinuousSemigroup X) {lambda : ℝ}
    {R : X →L[ℝ] X} (h : LinearPMap.IsResolventAt S.generator lambda R) :
    LinearPMap.IsResolventAt S.complexify.generator lambda (R.complexify.restrictScalars ℝ) := by
  rw [LinearPMap.isResolventAt_iff_forall_mem_graph] at h ⊢
  refine ⟨fun z => ?_, fun p hp => ?_⟩
  · rw [mem_complexify_generator_graph_iff]
    simpa only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.complexify_apply_re,
      ContinuousLinearMap.complexify_apply_im, sub_re, sub_im, real_smul_re, real_smul_im]
      using And.intro (h.1 z.re) (h.1 z.im)
  · rw [mem_complexify_generator_graph_iff] at hp
    apply TauCeti.Complexification.ext
    · simpa only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.complexify_apply_re,
        sub_re, real_smul_re] using h.2 _ hp.1
    · simpa only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.complexify_apply_im,
        sub_im, real_smul_im] using h.2 _ hp.2

/-- Every real point of the resolvent set of the generator of {lean}`S` lies in the resolvent set of
the generator of the complexified semigroup. -/
theorem mem_continuousResolventSet_complexify_generator (S : StronglyContinuousSemigroup X)
    {lambda : ℝ} (h : lambda ∈ LinearPMap.continuousResolventSet S.generator) :
    lambda ∈ LinearPMap.continuousResolventSet S.complexify.generator :=
  (S.isResolventAt_complexify_generator
    (LinearPMap.isResolventAt_resolvent h)).mem_continuousResolventSet

/-- *The resolvent commutes with complexification*, read over the reals: at a point {lean}`lambda`
of the resolvent set of $`A`, the resolvent of the generator of $`S_{\mathbb{C}}` is the
complexification of $`R(\lambda, A)`. -/
theorem resolvent_complexify_generator (S : StronglyContinuousSemigroup X) {lambda : ℝ}
    (h : lambda ∈ LinearPMap.continuousResolventSet S.generator) :
    LinearPMap.resolvent S.complexify.generator lambda =
      (LinearPMap.resolvent S.generator lambda).complexify.restrictScalars ℝ :=
  LinearPMap.resolvent_eq_of_isResolventAt
    (S.isResolventAt_complexify_generator (LinearPMap.isResolventAt_resolvent h))

/-- Every real point {lean}`lambda` of the resolvent set of $`A` gives the point
{lean}`(lambda : ℂ)` of the complex resolvent set of the complex generator $`A_{\mathbb{C}}` of the
complexified semigroup. -/
theorem ofReal_mem_continuousResolventSet_complexify_complexGenerator
    (S : StronglyContinuousSemigroup X) {lambda : ℝ}
    (h : lambda ∈ LinearPMap.continuousResolventSet S.generator) :
    (lambda : ℂ) ∈
      LinearPMap.continuousResolventSet
        (S.complexify.complexGenerator S.isComplexLinear_complexify) := by
  have hreal : lambda ∈ LinearPMap.continuousResolventSet
      ((S.complexify.complexGenerator S.isComplexLinear_complexify).restrictScalars ℝ) := by
    rw [complexGenerator_restrictScalars]
    exact S.mem_continuousResolventSet_complexify_generator h
  simpa only [Complex.coe_algebraMap] using
    LinearPMap.mem_continuousResolventSet_restrictScalars_iff.mp hreal

/-- *The complex resolvent on the real axis.* At a real point {lean}`lambda` of the resolvent set of
$`A`, the resolvent of the complex generator $`A_{\mathbb{C}}` of the complexified semigroup is the
complexification of $`R(\lambda, A)`. -/
theorem resolvent_complexify_complexGenerator_ofReal (S : StronglyContinuousSemigroup X)
    {lambda : ℝ} (h : lambda ∈ LinearPMap.continuousResolventSet S.generator) :
    LinearPMap.resolvent (S.complexify.complexGenerator S.isComplexLinear_complexify) lambda =
      (LinearPMap.resolvent S.generator lambda).complexify := by
  have hreal : lambda ∈ LinearPMap.continuousResolventSet
      ((S.complexify.complexGenerator S.isComplexLinear_complexify).restrictScalars ℝ) := by
    rw [complexGenerator_restrictScalars]
    exact S.mem_continuousResolventSet_complexify_generator h
  have hrestrict := LinearPMap.restrictScalars_resolvent hreal
  rw [Complex.coe_algebraMap, complexGenerator_restrictScalars,
    S.resolvent_complexify_generator h] at hrestrict
  ext1 z
  exact congrArg (fun T : TauCeti.Complexification X →L[ℝ] TauCeti.Complexification X => T z)
    hrestrict

end TauCeti.Semigroups.StronglyContinuousSemigroup

end
