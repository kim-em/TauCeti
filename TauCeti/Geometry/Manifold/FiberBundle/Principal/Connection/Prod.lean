/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Prod
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Connection forms on fibre products of principal bundles

Let $`P` be a smooth principal $`G`-bundle and $`Q` a smooth principal $`H`-bundle over the same
base $`B`, and let $`P \times_B Q` be their fibre product
({name}`TauCeti.PrincipalBundle.FiberProd`), a principal $`(G \times H)`-bundle whose Lie algebra is
$`\mathfrak{g} \times \mathfrak{h}`. Write $`pr_1 : P \times_B Q \to P` and
$`pr_2 : P \times_B Q \to Q` for the projections $`(p, q) \mapsto p` and $`(p, q) \mapsto q`.
Connection forms $`A` on $`P` and $`A'` on $`Q` combine to the one-form

$`(A, A') = (pr_1^* A, pr_2^* A')`

on the fibre product, with values in $`\mathfrak{g} \times \mathfrak{h}`
({forward}`TauCeti.PrincipalBundle.FiberProd.prodForm`), and it is a connection form
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.prodForm`). Indeed $`pr_1` is equivariant along
the projection $`G \times H \to G`, so $`pr_1^* A` takes the value $`\xi` on the fundamental vector
field of $`(\xi, \eta)` and transforms by $`\operatorname{Ad}(g^{-1})` under right translation by
$`(g, h)`
({name}`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_apply_rightFundamentalVectorField`,
{name}`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_apply_mfderiv_op_smul`), and likewise for
$`pr_2^* A'`. The adjoint action of $`G \times H` is componentwise
({name}`TauCeti.Lie.adjointContinuousLinearMap_prod`), so the pair has both laws of a connection
form.

The components of $`(A, A')` are $`pr_1^* A` and $`pr_2^* A'`
({forward}`TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_prodForm`,
{forward}`TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_prodForm`), so for brackets on
$`\mathfrak{g} \times \mathfrak{h}` which are componentwise, the components of its curvature
$`F_{(A, A')}` are the pullbacks $`pr_1^* F_A` and $`pr_2^* F_{A'}` of the curvatures of $`A` and
$`A'` ({forward}`TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_gaugeCurvature_prodForm`,
{forward}`TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_gaugeCurvature_prodForm`).

This is the connection used to build the $`\operatorname{Spin}^c` connection of a Riemannian
four-manifold: the $`\operatorname{Spin}^c` frame bundle is a double cover of the fibre product of
the oriented orthonormal frame bundle and the determinant circle bundle, along the covering
homomorphism $`\operatorname{Spin}^c(n) \to \operatorname{SO}(n) \times \operatorname{U}(1)`, and
the product of the Levi-Civita connection and a unitary connection lifts to it
({name}`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_symm_mpullback`).

## Main definitions

* {forward}`TauCeti.PrincipalBundle.FiberProd.prodForm` of $`A` and $`A'`: the one-form
  $`(pr_1^* A, pr_2^* A')` on the fibre product.

## Main results

* {forward}`TauCeti.PrincipalBundle.FiberProd.prodForm_apply`: its value on a tangent vector $`v` is
  $`(A(d\,pr_1(v)), A'(d\,pr_2(v)))`.
* {forward}`TauCeti.PrincipalBundle.FiberProd.eq_prodForm_iff`: it is the only one-form on the fibre
  product whose components are $`pr_1^* A` and $`pr_2^* A'`.
* {forward}`TauCeti.PrincipalBundle.FiberProd.prodForm_add_left`,
  {forward}`TauCeti.PrincipalBundle.FiberProd.prodForm_add_right`: it is additive in each factor.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.prodForm`: it is a connection form when $`A`
  and $`A'` are.
* {forward}`TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_gaugeCurvature_prodForm`,
  {forward}`TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_gaugeCurvature_prodForm`: the components
  of its curvature are the pullbacks of the curvatures of $`A` and $`A'`.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, §6 (mappings of connections).
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Appendix D (connections on $`\operatorname{Spin}^c` bundles).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (fiberwiseMap)

namespace TauCeti.PrincipalBundle

variable {B G H : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [LieGroup IH ∞ H]
  [ContMDiffFiberBundle ∞ G P IB IG] [ContMDiffFiberBundle ∞ H Q IB IH]

namespace FiberProd

/-- The *product of one-forms* {lean}`A` on {lean}`P` and {lean}`A'` on {lean}`Q`: the
$`\mathfrak{g} \times \mathfrak{h}`-valued one-form $`(pr_1^* A, pr_2^* A')` on the fibre product
$`P \times_B Q`, where $`pr_1 (p, q) = p` and $`pr_2 (p, q) = q`. For connection forms {lean}`A` and
{lean}`A'` it is a connection form ({forward}`TauCeti.PrincipalBundle.IsConnectionForm.prodForm`).
-/
def prodForm (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1) :
    SmoothForm (IB.prod (IG.prod IH)) (ManifoldTotalSpace (G × H) (FiberProd P Q)) (EG × EH) 1 :=
  SmoothForm.mapCoeff (ContinuousLinearMap.inl ℝ EG EH)
      (SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst A) +
    SmoothForm.mapCoeff (ContinuousLinearMap.inr ℝ EG EH)
      (SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd A')

variable (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
  (A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1)

/-- The value of the product of one-forms on a tangent vector {lean}`v` of the fibre product is
$`(A(d\,pr_1(v)), A'(d\,pr_2(v)))`. -/
theorem prodForm_apply (z : ManifoldTotalSpace (G × H) (FiberProd P Q))
    (v : TangentSpace (IB.prod (IG.prod IH)) z) :
    (prodForm A A').val z ![v] =
      ((SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst A).val z ![v],
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd A').val z ![v]) := by
  rw [prodForm, Submodule.coe_add, Pi.add_apply, add_apply,
    SmoothForm.coe_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    RoughForm.mapCoeff_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add]

/-- The $`\mathfrak{g}`-component of the product of one-forms is the pullback $`pr_1^* A`. -/
@[simp]
theorem mapCoeff_fst_prodForm :
    SmoothForm.mapCoeff (ContinuousLinearMap.fst ℝ EG EH) (prodForm A A') =
      SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst A :=
  SmoothBundleForm.ext_eval₁ fun z v ↦ by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, prodForm_apply,
      ContinuousLinearMap.coe_fst']

/-- The $`\mathfrak{h}`-component of the product of one-forms is the pullback $`pr_2^* A'`. -/
@[simp]
theorem mapCoeff_snd_prodForm :
    SmoothForm.mapCoeff (ContinuousLinearMap.snd ℝ EG EH) (prodForm A A') =
      SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd A' :=
  SmoothBundleForm.ext_eval₁ fun z v ↦ by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, prodForm_apply,
      ContinuousLinearMap.coe_snd']

/-- Adding a one-form {lean}`C` to the first factor adds its pullback $`pr_1^* C`, placed in the
first coordinate, to the product of one-forms. -/
theorem prodForm_add_left (C : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    prodForm (A + C) A' = prodForm A A' +
      SmoothForm.mapCoeff (ContinuousLinearMap.inl ℝ EG EH)
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst C) := by
  rw [prodForm, prodForm, map_add, map_add, add_right_comm]

/-- Adding a one-form {lean}`C` to the second factor adds its pullback $`pr_2^* C`, placed in the
second coordinate, to the product of one-forms. -/
theorem prodForm_add_right (C : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1) :
    prodForm A (A' + C) = prodForm A A' +
      SmoothForm.mapCoeff (ContinuousLinearMap.inr ℝ EG EH)
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd C) := by
  rw [prodForm, prodForm, map_add, map_add, add_assoc]

/-- *The product of one-forms is determined by its components.* A
$`\mathfrak{g} \times \mathfrak{h}`-valued one-form on the fibre product is the product of {lean}`A`
and {lean}`A'` exactly when its two components are the pullbacks $`pr_1^* A` and $`pr_2^* A'`. -/
theorem eq_prodForm_iff
    {C : SmoothForm (IB.prod (IG.prod IH)) (ManifoldTotalSpace (G × H) (FiberProd P Q))
      (EG × EH) 1} :
    C = prodForm A A' ↔
      SmoothForm.mapCoeff (ContinuousLinearMap.fst ℝ EG EH) C =
          SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst A ∧
        SmoothForm.mapCoeff (ContinuousLinearMap.snd ℝ EG EH) C =
          SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd A' := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨mapCoeff_fst_prodForm A A', mapCoeff_snd_prodForm A A'⟩
  · refine Subtype.ext <| funext fun z ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [show v = ![v 0] from (FinVec.etaExpand_eq v).symm, prodForm_apply, ← h₁, ← h₂]
    simp [RoughForm.mapCoeff_apply]

/-- *The $`\mathfrak{g}`-component of the curvature of a product.* If the bracket {lean}`βprod` on
$`\mathfrak{g} \times \mathfrak{h}` has first component the bracket {lean}`β` of $`\mathfrak{g}` on
first components, then the $`\mathfrak{g}`-component of the curvature $`F_{(A, A')}` is the pullback
$`pr_1^* F_A` of the curvature of {lean}`A`. -/
theorem mapCoeff_fst_gaugeCurvature_prodForm {β : EG →L[ℝ] EG →L[ℝ] EG}
    {βprod : EG × EH →L[ℝ] EG × EH →L[ℝ] EG × EH} (hβ : ∀ a b, (βprod a b).1 = β a.1 b.1) :
    SmoothForm.mapCoeff (ContinuousLinearMap.fst ℝ EG EH)
        (gaugeCurvature βprod (prodForm A A')) =
      SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst (gaugeCurvature β A) := by
  rw [mapCoeff_gaugeCurvature βprod β _ hβ, mapCoeff_fst_prodForm,
    mpullback_gaugeCurvature]

/-- *The $`\mathfrak{h}`-component of the curvature of a product.* If the bracket {lean}`βprod` on
$`\mathfrak{g} \times \mathfrak{h}` has second component the bracket {lean}`β'` of $`\mathfrak{h}`
on second components, then the $`\mathfrak{h}`-component of the curvature $`F_{(A, A')}` is the
pullback $`pr_2^* F_{A'}` of the curvature of {lean}`A'`. -/
theorem mapCoeff_snd_gaugeCurvature_prodForm {β' : EH →L[ℝ] EH →L[ℝ] EH}
    {βprod : EG × EH →L[ℝ] EG × EH →L[ℝ] EG × EH} (hβ : ∀ a b, (βprod a b).2 = β' a.2 b.2) :
    SmoothForm.mapCoeff (ContinuousLinearMap.snd ℝ EG EH)
        (gaugeCurvature βprod (prodForm A A')) =
      SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd (gaugeCurvature β' A') := by
  rw [mapCoeff_gaugeCurvature βprod β' _ hβ, mapCoeff_snd_prodForm,
    mpullback_gaugeCurvature]

end FiberProd

namespace IsConnectionForm

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [PrincipalBundle H Q] {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}

/-- *Connection forms on fibre products.* For connection forms {lean}`A` on the principal
{lean}`G`-bundle {lean}`P` and {lean}`A'` on the principal {lean}`H`-bundle {lean}`Q`, the product
$`(pr_1^* A, pr_2^* A')` is a connection form on the principal $`(G \times H)`-bundle
$`P \times_B Q`. -/
theorem prodForm (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    IsConnectionForm (FiberProd.prodForm A A') where
  apply_rightFundamentalVectorField z ζ := by
    rw [FiberProd.prodForm_apply,
      hA.mpullback_apply_rightFundamentalVectorField (MonoidHom.fst G H) _
        FiberProd.fiberwiseMap_fst_op_smul mdifferentiableAt_fst,
      hA'.mpullback_apply_rightFundamentalVectorField (MonoidHom.snd G H) _
        FiberProd.fiberwiseMap_snd_op_smul mdifferentiableAt_snd,
      MonoidHom.groupLieAlgebraMap_fst, MonoidHom.groupLieAlgebraMap_snd]
    -- `GroupLieAlgebra (IG.prod IH) (G × H)` is `GroupLieAlgebra IG G × GroupLieAlgebra IH H` by
    -- definition, so `ContinuousLinearMap.fst` and `snd` applied to `ζ` are `ζ.1` and `ζ.2`.
    exact Prod.mk.eta
  apply_mfderiv_op_smul g z v := by
    rw [FiberProd.prodForm_apply, FiberProd.prodForm_apply,
      hA.mpullback_apply_mfderiv_op_smul (MonoidHom.fst G H) _
        FiberProd.fiberwiseMap_fst_op_smul,
      hA'.mpullback_apply_mfderiv_op_smul (MonoidHom.snd G H) _
        FiberProd.fiberwiseMap_snd_op_smul,
      Lie.adjointContinuousLinearMap_prod, MonoidHom.coe_fst, MonoidHom.coe_snd]
    -- `prodMap` acts componentwise by definition. Mathlib's `coe_prodMap'` cannot be rewritten
    -- here: the values of the forms lie in the coefficient spaces `EG` and `EH`, which are
    -- `GroupLieAlgebra IG G` and `GroupLieAlgebra IH H` only by definition.
    rfl

end IsConnectionForm

end TauCeti.PrincipalBundle
