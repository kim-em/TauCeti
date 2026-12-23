/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import scripts.DocRoles

set_option doc.verso true

/-!
# Affine charts of a closed immersion

Let $`j : X \longrightarrow Z` be a closed immersion and $`U` an affine open of $`Z`. Over $`U`, the
closed subscheme $`X` is $`\operatorname{Spec} (\Gamma(Z, U) / I(U))`, for $`I = \ker j` the ideal
sheaf of $`j`. This file records the corresponding open immersion

$`\operatorname{affineChart}(j, U) : \operatorname{Spec} (\Gamma(Z, U) / I(U)) \longrightarrow X`,

the chart of Mathlib's cover
{name (full := AlgebraicGeometry.Scheme.IdealSheafData.subschemeCover)}`subschemeCover` of $`I`,
a cover of the closed subscheme $`V(I)`, transported to $`X` along
{name}`AlgebraicGeometry.Scheme.Hom.toImage` of $`j`, a morphism $`X \longrightarrow V(I)`, which
is an isomorphism because $`j` is a closed immersion ({name}`CategoryTheory.asIso` of
{name}`AlgebraicGeometry.Scheme.Hom.toImage` of $`j`, an isomorphism $`X \cong V(I)`). Composed with
$`j`, it is the closed immersion
$`\operatorname{Spec} (\Gamma(Z, U) / I(U)) \longrightarrow \operatorname{Spec} \Gamma(Z, U)`
followed by the open immersion {name}`AlgebraicGeometry.IsAffineOpen.fromSpec` of $`U` into $`Z`
({forward (full := AlgebraicGeometry.Scheme.Hom.affineChart_comp)}`affineChart_comp`), and its image
is $`j^{-1} U`
({forward (full := AlgebraicGeometry.Scheme.Hom.mem_range_affineChart_iff)}`mem_range_affineChart_iff`).

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Hom.affineChart` of $`j` and $`U`: the open immersion
  $`\operatorname{Spec} (\Gamma(Z, U) / (\ker j)(U)) \longrightarrow X`.
* {forward}`AlgebraicGeometry.Scheme.Hom.affineChart_comp`: composed with $`j`, it is the quotient
  map followed by {name}`AlgebraicGeometry.IsAffineOpen.fromSpec` of $`U`.
* {forward}`AlgebraicGeometry.Scheme.Hom.mem_range_affineChart_iff`,
  {forward (full := AlgebraicGeometry.Scheme.Hom.opensRange_affineChart)}`opensRange_affineChart`:
  its image is the preimage of $`U`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Z : Scheme.{u}} (j : X ⟶ Z) [IsClosedImmersion j] (U : Z.affineOpens)

/-- The affine chart $`\operatorname{Spec} (\Gamma(Z, U) / I(U)) \longrightarrow X` of a closed
immersion $`j : X \longrightarrow Z` over an affine open {lean}`U` of {lean}`Z`, for $`I = \ker j`:
the member over {lean}`U` of Mathlib's cover
{name (full := AlgebraicGeometry.Scheme.IdealSheafData.subschemeCover)}`subschemeCover` of $`I`, a
cover of the closed subscheme $`V(I)`, followed by the inverse of the isomorphism
{name}`AlgebraicGeometry.Scheme.Hom.toImage` of $`j`, a morphism $`X \longrightarrow V(I)`. -/
noncomputable def affineChart : Spec (.of (Γ(Z, U) ⧸ j.ker.ideal U)) ⟶ X :=
  j.ker.subschemeCover.f U ≫ inv j.toImage

/-- The affine chart is the member of {lean}`(ker j).subschemeCover` over {lean}`U`, followed by the
inverse of {lean}`j.toImage`. -/
theorem affineChart_def : j.affineChart U = j.ker.subschemeCover.f U ≫ inv j.toImage :=
  (rfl)

/-- The affine chart of a closed immersion is an open immersion. -/
instance isOpenImmersion_affineChart : IsOpenImmersion (j.affineChart U) :=
  have := j.ker.subschemeCover.map_prop U
  IsOpenImmersion.comp (j.ker.subschemeCover.f U) _

/-- Composed with {lean}`j`, the affine chart over {lean}`U` is the closed immersion
$`\operatorname{Spec} (\Gamma(Z, U) / I(U)) \longrightarrow \operatorname{Spec} \Gamma(Z, U)`
followed by the open immersion {name}`AlgebraicGeometry.IsAffineOpen.fromSpec` of $`U` into
{lean}`Z`. -/
@[reassoc]
theorem affineChart_comp :
    j.affineChart U ≫ j =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (j.ker.ideal U))) ≫ U.property.fromSpec := by
  have h : j.affineChart U ≫ j = j.ker.subschemeCover.f U ≫ j.ker.subschemeι :=
    (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((IsIso.inv_comp_eq _).mpr j.toImage_imageι.symm))
  exact h.trans ((j.ker.subschemeCover_map_subschemeι U).trans (Category.assoc _ _ _))

/-- The open image of the affine chart over {lean}`U` is the preimage of {lean}`U`. -/
@[simp]
theorem opensRange_affineChart : (j.affineChart U).opensRange = j ⁻¹ᵁ U.val := by
  have := j.ker.subschemeCover.map_prop U
  refine (Scheme.Hom.opensRange_comp (j.ker.subschemeCover.f U) (inv j.toImage)).trans ?_
  -- Transport the image of the cover member, computed by Mathlib, along `j.toImage`.
  refine (congrArg ((asIso j.toImage).inv ''ᵁ ·) (j.ker.opensRange_subschemeCover_map U)).trans ?_
  rw [Scheme.Hom.inv_image, asIso_hom, ← Scheme.Hom.comp_preimage, j.toImage_imageι]

/-- A point of {lean}`X` lies in the image of the affine chart over {lean}`U` exactly when its image
under {lean}`j` lies in {lean}`U`. -/
theorem mem_range_affineChart_iff {x : X} : x ∈ Set.range (j.affineChart U) ↔ j x ∈ U.val := by
  rw [← Scheme.Hom.coe_opensRange, SetLike.mem_coe, opensRange_affineChart,
    Scheme.Hom.mem_preimage]

end AlgebraicGeometry.Scheme.Hom
