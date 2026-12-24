/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Curvature pairings with coadjoint-fixed covectors

Let $`G` be a finite-dimensional real Lie group with Lie algebra $`\mathfrak{g}`, and let $`\beta`
be the bracket of $`\mathfrak{g}`, read on the model space. A covector $`\nu \in \mathfrak{g}^*`
fixed by the coadjoint action vanishes on all brackets
({name}`TauCeti.Lie.apply_lie_eq_zero_of_apply_adjointContinuousLinearMap_eq`). So pairing the
curvature $`F_{\alpha} = d\alpha + \tfrac{1}{2} [\alpha \wedge \alpha]`
({name}`TauCeti.gaugeCurvature`) of a $`\mathfrak{g}`-valued one-form $`\alpha` with $`\nu` kills
the bracket term, and the real two-form $`\langle\nu, F_{\alpha}\rangle` is the exact form
$`d\langle\nu, \alpha\rangle`.

The pairing $`\langle\nu, A\rangle` of a $`\mathfrak{g}`-valued form $`A` that transforms by the
adjoint action, $`f^* A = \operatorname{Ad}(g) \circ A`, is pulled back by $`f` to the pairing
$`\langle \operatorname{Ad}^*_{g^{-1}} \nu, A\rangle` with the moved covector, so it is preserved by
$`f` when $`g` fixes $`\nu`. This is the invariance of $`\langle\nu, A\rangle` for a connection form
$`A` and a coadjoint-fixed $`\nu`, which also pairs the fundamental vector field $`\xi_M` with
$`-\nu(\xi)` when $`A(\xi_M) = -\xi`.

## Main results

* {forward}`TauCeti.Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ`:
  $`\langle\nu, F_{\alpha}\rangle = d\langle\nu, \alpha\rangle` for a coadjoint-fixed $`\nu` and
  every $`\mathfrak{g}`-valued one-form $`\alpha`.
* {forward}`TauCeti.Lie.mpullback_mapCoeff_eq_coadjointRepresentation`: a self-map $`f` with
  $`f^* A = \operatorname{Ad}(g) \circ A` pulls $`\langle\nu, A\rangle` back to
  $`\langle \operatorname{Ad}^*_{g^{-1}} \nu, A\rangle`.
* {forward}`TauCeti.Lie.mpullback_mapCoeff_eq_self_of_coadjointRepresentation_eq`: such an $`f`
  preserves $`\langle\nu, A\rangle` when $`\operatorname{Ad}^*_g \nu = \nu`.
* {forward}`TauCeti.Lie.mapCoeff_apply_eq_neg_of_apply_eq_neg`: if $`A(v) = -\xi`, then
  $`\langle\nu, A\rangle(v) = -\nu(\xi)`.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, §5 (curvature forms and the structure equation).
-/

public section

noncomputable section

open Manifold TauCeti
open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' 2 M]

/-- *The curvature pairing with a coadjoint-fixed covector is exact.* Let {lean}`β` be the bracket
of the Lie algebra $`\mathfrak{g}` of {lean}`G`, read on the model space, and let
$`\nu \in \mathfrak{g}^*` be fixed by the coadjoint action. Then {lean}`ν` vanishes on all brackets,
so pairing the curvature $`F_{\alpha} = d\alpha + \tfrac{1}{2} [\alpha \wedge \alpha]` of a
$`\mathfrak{g}`-valued one-form {lean}`α` with {lean}`ν` gives the exterior derivative:
$`\langle\nu, F_{\alpha}\rangle = d\langle\nu, \alpha\rangle`. -/
theorem mapCoeff_gaugeCurvature_eq_mextDerivₗ {β : E →L[ℝ] E →L[ℝ] E}
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) {ν : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hν : ∀ g : G, coadjointRepresentation ℝ I G g ν = ν) (α : SmoothForm I' M E 1) :
    SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) (gaugeCurvature β α) =
      mextDerivₗ I' 1 (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) α) := by
  -- `ν`, read on the model space, is `Ad`-invariant, so it vanishes on `β a b = ⁅a, b⁆`.
  exact TauCeti.mapCoeff_gaugeCurvature_eq_mextDerivₗ β _ (fun a b ↦ (congrArg _ (hβ a b)).trans
    (apply_lie_eq_zero_of_apply_adjointContinuousLinearMap_eq
      (fun g ↦ toContinuousLinearMap_apply_adjointContinuousLinearMap (hν g)) a b)) α

/-! ### Pairings of {name}`Ad`-equivariant forms with covectors -/

section Pairing

variable {k : ℕ} {A : SmoothForm I' M E k}

/-- *A self-map moves the covector paired with an {name}`Ad`-equivariant form.* If a smooth self-map
{lean}`f` of {lean}`M` pulls a $`\mathfrak{g}`-valued form {lean}`A` back to
$`\operatorname{Ad}(g) \circ A`, then it pulls the real form $`\langle\nu, A\rangle` back to
$`\langle \nu \circ \operatorname{Ad}(g), A\rangle = \langle \operatorname{Ad}^*_{g^{-1}} \nu, A\rangle`.
-/
theorem mpullback_mapCoeff_eq_coadjointRepresentation {f : M → M} {hf : ContMDiff I' I' ∞ f}
    {g : G} (hA : SmoothForm.mpullback f hf A =
      SmoothForm.mapCoeff (F := E) (G := E) (adjointContinuousLinearMap (I := I) g) A)
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    SmoothForm.mpullback f hf (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) A) =
      SmoothForm.mapCoeff (F := E)
        (LinearMap.toContinuousLinearMap (coadjointRepresentation ℝ I G g⁻¹ ν)) A := by
  -- `ν ∘ Ad(g) = Ad*_(g⁻¹) ν`, read as continuous linear maps of the model space.
  have hνg : (LinearMap.toContinuousLinearMap ν : E →L[ℝ] ℝ).comp
      (adjointContinuousLinearMap (I := I) g) =
        LinearMap.toContinuousLinearMap (coadjointRepresentation ℝ I G g⁻¹ ν) := by
    ext X
    -- On the model space, `toContinuousLinearMap` of a covector evaluates as the covector. The
    -- goal applies `toContinuousLinearMap`, which expects `E →ₗ[ℝ] ℝ`, to the covector
    -- `ν : Module.Dual ℝ (GroupLieAlgebra I G)`, so it is not type-correct at the transparency of
    -- `rw` and `simp`: neither `ContinuousLinearMap.comp_apply` nor
    -- `toContinuousLinearMap_dual_apply` rewrites it, and `change` reads it through the synonym.
    change ν (adjointContinuousLinearMap (I := I) g X) = coadjointRepresentation ℝ I G g⁻¹ ν X
    rw [coadjointRepresentation_apply, inv_inv]
  rw [SmoothForm.mpullback_mapCoeff, hA, ← LinearMap.comp_apply,
    ← SmoothForm.mapCoeff_comp (F := E) (G := E) (LinearMap.toContinuousLinearMap ν)
      (adjointContinuousLinearMap (I := I) g)]
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ SmoothForm.mapCoeff L A) hνg

/-- *The pairing of an {name}`Ad`-equivariant form with a fixed covector is invariant.* If a smooth
self-map {lean}`f` of {lean}`M` pulls a $`\mathfrak{g}`-valued form {lean}`A` back to
$`\operatorname{Ad}(g) \circ A` and $`\operatorname{Ad}^*_g \nu = \nu`, then {lean}`f` preserves the
real form $`\langle\nu, A\rangle`. -/
theorem mpullback_mapCoeff_eq_self_of_coadjointRepresentation_eq {f : M → M}
    {hf : ContMDiff I' I' ∞ f} {g : G} (hA : SmoothForm.mpullback f hf A =
      SmoothForm.mapCoeff (F := E) (G := E) (adjointContinuousLinearMap (I := I) g) A)
    {ν : Module.Dual ℝ (GroupLieAlgebra I G)} (hν : coadjointRepresentation ℝ I G g ν = ν) :
    SmoothForm.mpullback f hf (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) A) =
      SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) A := by
  rw [mpullback_mapCoeff_eq_coadjointRepresentation hA, ← hν, Representation.inv_self_apply, hν]

end Pairing

omit [LieGroup I ∞ G] in
/-- *Pairing a value $`-\xi` of a $`\mathfrak{g}`-valued one-form with a covector.* If a
$`\mathfrak{g}`-valued one-form {lean}`A` takes the value $`-\xi` on a tangent vector {lean}`v`,
then the real one-form $`\langle\nu, A\rangle` takes the value $`-\nu(\xi)` on {lean}`v`. For a
connection form, {lean}`v` is the fundamental vector field $`\xi_M`. -/
theorem mapCoeff_apply_eq_neg_of_apply_eq_neg {A : SmoothForm I' M E 1} {x : M}
    {v : TangentSpace I' x} {ξ : GroupLieAlgebra I G} (h : A.val x ![v] = -ξ)
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) A).val x ![v] = -ν ξ := by
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, h, toContinuousLinearMap_dual_apply,
    map_neg]

end TauCeti.Lie
