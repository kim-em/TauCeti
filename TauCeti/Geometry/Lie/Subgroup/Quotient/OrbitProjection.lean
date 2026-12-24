/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Manifold.GroupAction.ExtDeriv
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Form
public import TauCeti.Geometry.Manifold.Submersion.Split
import scripts.DocRoles

set_option doc.verso true

/-!
# Orbit spaces of a closed subgroup over those of the ambient group

Let a finite-dimensional Lie group $`G` act smoothly, freely and properly on a boundaryless manifold
$`M`, and let $`K` be a closed subgroup of $`G`. Then $`K` acts freely and properly too, and the
orbit spaces $`M / K` and $`M / G` are smooth manifolds
({name}`Subgroup.orbitRelQuotientChartedSpaceOfIsClosed`,
{name}`ProperSMul.orbitRelQuotientChartedSpace`). This file relates them.

* *The projection.* The map $`M / K \to M / G`, $`[x] \mapsto [x]`, is the map of orbit spaces
  {name}`MulActionHom.orbitRelQuotientMap` induced by the identity of $`M`, equivariant along
  $`K \to G`. It is a submersion ({forward}`Subgroup.isSubmersion_orbitRelQuotientMap`), since
  composed with the submersion $`\rho_K : M \to M / K` it is the orbit projection of $`G`. Its
  fibres are the images of the $`G`-orbits, and its vertical tangent vectors at $`\rho_K x` are the
  images under $`d\rho_K` of the orbit directions $`\xi_M(x)` of $`G`
  ({forward}`Subgroup.ker_mfderiv_orbitRelQuotientMap`).
* *Descending exterior derivatives.* A one-form $`\alpha` on $`M` that is invariant under $`K` and
  pairs every fundamental vector field of $`G` with a constant, $`\alpha(\xi_M) = a(\xi)`, has
  $`d\alpha = \rho_K^* \beta` for a unique two-form $`\beta` on $`M / K`
  ({forward}`Subgroup.existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ`). This is
  {name}`ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ` for the action of $`K`, whose
  fundamental vector fields are those of $`G` along $`\mathfrak{k} \to \mathfrak{g}`. Only the
  $`K`-invariance is used: $`d\alpha` vanishes on the orbit directions of $`K`, while along the
  orbits of $`G` it is $`d\alpha(\xi_M, \eta_M) = a([\xi, \eta])`
  ({name}`TauCeti.mextDerivₗ_apply_fundamentalVectorField_fundamentalVectorField`), so it need not
  descend to $`M / G`. Accordingly, on the images $`d\rho_K(\xi_M)` of the fundamental vector
  fields, which span the tangent spaces of the fibres of $`M / K \to M / G`, the descended form is
  $`\beta(d\rho_K(\xi_M), d\rho_K(\eta_M)) = a([\xi, \eta])`
  ({forward}`Subgroup.eval₂_mfderiv_orbitRelQuotientMk_fundamentalVectorField`).

For the cotangent moment map of a free proper action on $`M = Q` and the coadjoint stabilizer
$`K = G_c` of a value $`c`, the space $`Q / G_c` is the orbit bundle of cotangent reduction, fibred
over $`Q / G` by copies of the coadjoint orbit of $`c`.

## Main results

* {forward}`Subgroup.isSubmersion_orbitRelQuotientMap`,
  {forward}`Subgroup.ker_mfderiv_orbitRelQuotientMap`: the projection $`M / K \to M / G` is a
  submersion whose vertical vectors are the images of the orbit directions of $`G`;
  {forward}`Subgroup.isSubmersion_orbitRelQuotientContinuousMap` is the same statement for its
  bundled continuous form {name}`Subgroup.orbitRelQuotientContinuousMap`.
* {forward}`Subgroup.existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ`: descent of $`d\alpha`
  to $`M / K`.
* {forward}`Subgroup.eval₂_mfderiv_orbitRelQuotientMk_fundamentalVectorField`: along the fibres of
  $`M / K \to M / G`, the descended form is $`a([\xi, \eta])` on the images of $`\xi_M` and
  $`\eta_M`.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Theorem 21.10 (the quotient manifold theorem) and Theorem 4.29
  (smooth maps out of the target of a surjective submersion).
-/

public section

noncomputable section

open Function Manifold TauCeti
open scoped ContDiff Manifold

namespace Subgroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] [IsCancelSMul G M]
  {K : Subgroup G} [hK : IsClosed (K : Set G)]

/-! ### The projection $`M / K \to M / G` -/

/-- *The projection $`M / K \to M / G` is a submersion*: composed with the orbit projection of
{lean}`K` it is the orbit projection of {lean}`G`, which is a submersion. -/
theorem isSubmersion_orbitRelQuotientMap :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := ProperSMul.orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    IsSubmersion
      𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
      𝓘(ℝ, ProperSMul.QuotientModelSpace E E') ∞
      (MulActionHom.orbitRelQuotientMap (σ := K.subtype) (X := M) (Y := M)
        ⟨id, fun _ _ ↦ rfl⟩) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  have := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
  have hρK := isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK
  -- Composed with the submersion `ρ_K`, the projection is the orbit projection of `G`.
  have hρ : IsSubmersion I' 𝓘(ℝ, ProperSMul.QuotientModelSpace E E') ∞
      (MulActionHom.orbitRelQuotientMap (σ := K.subtype) (X := M) (Y := M)
        ⟨id, fun _ _ ↦ rfl⟩ ∘ Quotient.mk _) := by
    rw [MulActionHom.orbitRelQuotientMap_comp_mk]
    exact ProperSMul.isSubmersion_quotientMk
  exact IsSubmersion.of_comp hρ hρK.contMDiff Quotient.mk_surjective
    ((hρK.contMDiff_comp_iff Quotient.mk_surjective le_rfl).1 hρ.contMDiff) (by simp)

/-- *The continuous projection $`M / K \to M / G` is a submersion*: as a function it is
{name}`MulActionHom.orbitRelQuotientMap` ({name}`Subgroup.coe_orbitRelQuotientContinuousMap`), which
is a submersion by {name}`Subgroup.isSubmersion_orbitRelQuotientMap`. -/
theorem isSubmersion_orbitRelQuotientContinuousMap :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := ProperSMul.orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    IsSubmersion
      𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
      𝓘(ℝ, ProperSMul.QuotientModelSpace E E') ∞ (K.orbitRelQuotientContinuousMap M) := by
  rw [coe_orbitRelQuotientContinuousMap]
  exact isSubmersion_orbitRelQuotientMap

/-- *The vertical vectors of $`M / K \to M / G` are the images of the orbit directions.* At
$`\rho_K x`, the kernel of the differential of the projection is the image under $`d\rho_K` of the
orbit tangent space $`\mathfrak{g} \cdot x` of {lean}`G`. -/
theorem ker_mfderiv_orbitRelQuotientMap (x : M) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := ProperSMul.orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    (mfderiv
        𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
        𝓘(ℝ, ProperSMul.QuotientModelSpace E E')
        (MulActionHom.orbitRelQuotientMap (σ := K.subtype) (X := M) (Y := M)
          ⟨id, fun _ _ ↦ rfl⟩)
        (Quotient.mk _ x)).ker =
      ((InfinitesimalAction.fundamental I G I' M).orbitTangent x).map
        (mfderiv I' 𝓘(ℝ,
          ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
          (Quotient.mk (MulAction.orbitRel K M)) x :
          TangentSpace I' x →ₗ[ℝ] TangentSpace 𝓘(ℝ,
            ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
            (Quotient.mk _ x)) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  have hρK := isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK
  have hσ := (isSubmersion_orbitRelQuotientMap (I := I) (I' := I') (M := M) (K := K)).contMDiff
  -- By the chain rule `dρ = dσ ∘ dρ_K`; the kernel of `dρ` is the orbit tangent space of `G`, and
  -- `dρ_K` is onto, so `ker dσ = dρ_K (dρ_K⁻¹ (ker dσ)) = dρ_K (ker dρ)`.
  have hcomp :
      mfderiv I' 𝓘(ℝ, ProperSMul.QuotientModelSpace E E') (Quotient.mk (MulAction.orbitRel G M)) x =
        (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace
            (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
          𝓘(ℝ, ProperSMul.QuotientModelSpace E E')
          (MulActionHom.orbitRelQuotientMap (σ := K.subtype) (X := M) (Y := M)
            ⟨id, fun _ _ ↦ rfl⟩)
          (Quotient.mk _ x)).comp
          (mfderiv I' 𝓘(ℝ, ProperSMul.QuotientModelSpace
            (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
            (Quotient.mk (MulAction.orbitRel K M)) x) := by
    have hmk : MulActionHom.orbitRelQuotientMap (σ := K.subtype) (X := M) (Y := M)
        ⟨id, fun _ _ ↦ rfl⟩ ∘ Quotient.mk _ = Quotient.mk (MulAction.orbitRel G M) :=
      MulActionHom.orbitRelQuotientMap_comp_mk _
    rw [← hmk]
    exact mfderiv_comp x (hσ.mdifferentiableAt (by simp))
      (hρK.contMDiff.mdifferentiableAt (by simp))
  rw [← ProperSMul.ker_mfderiv_quotientMk (I := I) (G := G) (I' := I') (M := M) x, hcomp,
    ContinuousLinearMap.toLinearMap_comp]
  exact (Submodule.map_comap_eq_of_surjective (hρK.surjective_mfderiv (by simp) x) _).symm.trans
    (congrArg _ (LinearMap.ker_comp _ _).symm)

/-! ### Descending exterior derivatives to $`M / K` -/

/-- *Descent of the exterior derivative to the orbit space of a closed subgroup.* Let {lean}`α` be a
one-form on {lean}`M` invariant under the closed subgroup {lean}`K` and pairing every fundamental
vector field of {lean}`G` with a constant, $`\alpha(\xi_M) = a(\xi)`. Then $`d\alpha` is the
pullback along the orbit projection $`\rho_K : M \to M / K` of a unique two-form on $`M / K`. This
is {name}`ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ` for the action of {lean}`K`,
whose fundamental vector fields are those of {lean}`G` along $`\mathfrak{k} \to \mathfrak{g}`. -/
theorem existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ {α : SmoothForm I' M ℝ 1}
    {a : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hαinv : ∀ g ∈ K, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = a ξ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    haveI := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
    ∃! β : SmoothForm 𝓘(ℝ,
        ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
        (MulAction.orbitRel.Quotient K M) ℝ 2,
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel K M))
          (isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK).contMDiff
          β =
        mextDerivₗ I' 1 α := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  -- The charts of `M ⧸ K` are those of the orbit space of the Lie group `K`
  -- (`orbitRelQuotientChartedSpaceOfIsClosed_eq`). Generalize the manifold and smoothness proofs
  -- stated for these charts, so that they can be rewritten.
  generalize (isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK).contMDiff
    = hρ
  generalize isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK = hM
  revert hρ hM
  rw [orbitRelQuotientChartedSpaceOfIsClosed_eq hK]
  intro _ _
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  -- The fundamental vector fields of `K` are those of `G`, along the differential of `K → G`, so
  -- `α` pairs them with the restriction of `a`.
  have hαK (y : M) (ζ : GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)
      K) :
      α.val y ![fundamentalVectorField I' ζ y] = a.comp (K.subtype.groupLieAlgebraMap
        𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I).toLinearMap ζ := by
    rw [← MonoidHom.fundamentalVectorField_groupLieAlgebraMap (I := I) K.subtype
      (d.contMDiff_subtypeVal.mdifferentiableAt (by simp)) (fun k x ↦ Subgroup.smul_def k x) ζ, hα]
    simp
  exact ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ
    (I := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)) (G := K)
    (fun g ↦ hαinv g g.property) hαK

/-- *The descended exterior derivative along the fibres of $`M / K \to M / G`.* Let {lean}`α` pair
every fundamental vector field of {lean}`G` with a constant, $`\alpha(\zeta_M) = a(\zeta)`, and let
{lean}`β` be a two-form on $`M / K` with $`\rho_K^* \beta = d\alpha`. At $`\rho_K x`, on the images
of the fundamental vector fields, which span the tangent spaces of the fibres of $`M / K \to M / G`,
$`\beta(d\rho_K(\xi_M), d\rho_K(\eta_M)) = a([\xi, \eta])`. -/
theorem eval₂_mfderiv_orbitRelQuotientMk_fundamentalVectorField {α : SmoothForm I' M ℝ 1}
    {a : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = a ξ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    haveI := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
    ∀ {β : SmoothForm 𝓘(ℝ,
        ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
        (MulAction.orbitRel.Quotient K M) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel K M))
          (isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK).contMDiff
          β =
        mextDerivₗ I' 1 α →
      ∀ (x : M) (ξ η : GroupLieAlgebra I G),
        β.eval₂ (Quotient.mk _ x)
            (mfderiv I' 𝓘(ℝ, ProperSMul.QuotientModelSpace
              (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E') (Quotient.mk _) x
              (fundamentalVectorField I' ξ x))
            (mfderiv I' 𝓘(ℝ, ProperSMul.QuotientModelSpace
              (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E') (Quotient.mk _) x
              (fundamentalVectorField I' η x)) =
          a ⁅ξ, η⁆ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  have := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
  intro β hβ x ξ η
  rw [← SmoothForm.eval₂_mpullback _
    (isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK).contMDiff, hβ,
    SmoothBundleForm.eval₂_apply]
  exact mextDerivₗ_apply_fundamentalVectorField_fundamentalVectorField hα ξ η x

end Subgroup
