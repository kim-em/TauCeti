/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.GlobalSections
import scripts.DocRoles

set_option doc.verso true

/-!
# The zero morphism of projective Weierstrass models

Let $`W_1` and $`W_2` be Weierstrass curves over a commutative ring $`R`. The *zero morphism*
$`\operatorname{projModelZeroHom}(W_1, W_2) : \operatorname{projModel}(W_1) \longrightarrow \operatorname{projModel}(W_2)`
is the constant map to the zero section: the structure morphism of $`\operatorname{projModel}(W_1)`
followed by the zero section $`O_2 = [0 : 1 : 0]` of $`\operatorname{projModel}(W_2)`. For an
elliptic curve $`W_1 = W_2` it is multiplication by $`0`.

Over a field, the isogenies $`W_1 \to W_2` are the dominant morphisms of projective models carrying
$`O_1` to $`O_2` ({name}`TauCeti.Isogeny.equivProjModelHom`). The zero morphism also carries $`O_1`
to $`O_2`, but it lies outside this correspondence, as it induces no embedding of function fields.
Its image is the image of the zero section, which is closed and misses the chart $`D_+(Z)`, so over
a nonzero ring it is not dominant. Nor is it finite: otherwise the structure morphism of
$`\operatorname{projModel}(W_1)` would be finite, hence affine, and so an isomorphism, the global
functions of $`\operatorname{projModel}(W_1)` being the constants
({name}`WeierstrassCurve.isIso_appTop_projModelOver`); then the zero section of
$`\operatorname{projModel}(W_1)` would be an isomorphism too, but it misses $`D_+(Z)`.

The zero morphism factors through $`\operatorname{Spec} R`, so it pulls every line bundle back to
the trivial one as soon as line bundles on $`\operatorname{Spec} R` are trivial, for instance over a
local ring. It absorbs composition: preceded by a morphism over $`\operatorname{Spec} R`, or
followed by a morphism carrying $`O_2` to the zero section, such as the morphism of an isogeny on
either side, it is again the zero morphism.

## Main definitions

* {forward}`WeierstrassCurve.projModelZeroHom`: the zero morphism
  $`\operatorname{projModel}(W_1) \longrightarrow \operatorname{projModel}(W_2)`.

## Main results

* {forward}`WeierstrassCurve.projModelZeroHom_apply` and
  {forward}`WeierstrassCurve.range_projModelZeroHom`: every point goes to the zero section, and the
  image is that of the zero section; over a field, every point goes to the origin
  ({forward}`WeierstrassCurve.projModelZeroHom_apply_eq_projModelZeroPoint`).
* {forward}`WeierstrassCurve.comp_projModelZeroHom` and
  {forward}`WeierstrassCurve.projModelZeroHom_comp`: the zero morphism absorbs composition on either
  side.
* {forward}`WeierstrassCurve.projModelMulBy_zero`: multiplication by $`0` is the zero morphism.
* {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_projModelZeroHom`: the zero morphism
  pulls every line bundle back to the trivial one.
* {forward}`WeierstrassCurve.not_isDominant_projModelZeroHom` and
  {forward}`WeierstrassCurve.not_isFinite_projModelZeroHom`: over a nonzero ring the zero morphism
  is neither dominant nor finite.
* {forward}`TauCeti.Isogeny.toProjModelHom_ne_projModelZeroHom`: the zero morphism is not the
  morphism of an isogeny.

## References

* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], III.4.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj TauCeti TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

section CommRing

variable {R : Type u} [CommRing R] (W₁ W₂ : WeierstrassCurve R)

/-- *The zero morphism* {lean}`projModel W₁ ⟶ projModel W₂` of projective Weierstrass models: the
constant map to the zero section, the structure morphism of {lean}`projModel W₁` followed by the
zero section of {lean}`projModel W₂`. -/
noncomputable def projModelZeroHom : W₁.projModel ⟶ W₂.projModel :=
  W₁.projModelOver ≫ W₂.projModelZero

/-- The defining formula of {name}`projModelZeroHom`. -/
theorem projModelZeroHom_def : projModelZeroHom W₁ W₂ = W₁.projModelOver ≫ W₂.projModelZero :=
  (rfl)

/-- The zero morphism lies over $`\operatorname{Spec} R`. -/
@[reassoc (attr := simp)]
theorem projModelZeroHom_projModelOver :
    projModelZeroHom W₁ W₂ ≫ W₂.projModelOver = W₁.projModelOver := by
  rw [projModelZeroHom_def, Category.assoc, projModelZero_projModelOver, Category.comp_id]

/-- The zero morphism is a morphism of schemes over $`\operatorname{Spec} R`. -/
instance isOver_projModelZeroHom : (projModelZeroHom W₁ W₂).IsOver (Spec (.of R)) :=
  ⟨by rw [over_projModel, over_projModel, projModelZeroHom_projModelOver]⟩

/-- The zero morphism carries the zero section to the zero section. -/
@[reassoc (attr := simp)]
theorem projModelZero_comp_projModelZeroHom :
    W₁.projModelZero ≫ projModelZeroHom W₁ W₂ = W₂.projModelZero := by
  rw [projModelZeroHom_def, projModelZero_projModelOver_assoc]

/-- *The zero morphism sends every point to the zero section*: a point {lean}`x` goes to the point
of the zero section over the image of {lean}`x` in $`\operatorname{Spec} R`. -/
@[simp]
theorem projModelZeroHom_apply (x : W₁.projModel) :
    projModelZeroHom W₁ W₂ x = W₂.projModelZero (W₁.projModelOver x) := by
  rw [projModelZeroHom_def, Scheme.Hom.comp_apply]

/-- The image of the zero morphism is the image of the zero section, the complement of the chart
$`D_+(Z)` ({name}`WeierstrassCurve.range_projModelZero`). -/
theorem range_projModelZeroHom :
    Set.range (projModelZeroHom W₁ W₂) = Set.range W₂.projModelZero := by
  -- the structure morphism is surjective, having the zero section as a section
  have h : Function.Surjective W₁.projModelOver := fun s ↦
    ⟨W₁.projModelZero s, by rw [← Scheme.Hom.comp_apply, projModelZero_projModelOver]; rfl⟩
  rw [← h.range_comp]
  exact congrArg Set.range (funext (projModelZeroHom_apply W₁ W₂))

variable {W₁ W₂} in
/-- *The zero morphism absorbs precomposition* with a morphism over $`\operatorname{Spec} R`, such
as the morphism of an isogeny. -/
@[reassoc (attr := simp)]
theorem comp_projModelZeroHom {W₀ : WeierstrassCurve R} (f : W₀.projModel ⟶ W₁.projModel)
    [f.IsOver (Spec (.of R))] : f ≫ projModelZeroHom W₁ W₂ = projModelZeroHom W₀ W₂ := by
  rw [projModelZeroHom_def, projModelZeroHom_def, ← Category.assoc, ← over_projModel W₁,
    comp_over, over_projModel]

variable {W₂} in
/-- *The zero morphism absorbs postcomposition* with a morphism carrying the zero section to the
zero section, such as the morphism of an isogeny
({name}`TauCeti.Isogeny.projModelZero_comp_toProjModelHom`). -/
@[reassoc (attr := simp)]
theorem projModelZeroHom_comp {W₃ : WeierstrassCurve R} {g : W₂.projModel ⟶ W₃.projModel}
    (hg : W₂.projModelZero ≫ g = W₃.projModelZero) :
    projModelZeroHom W₁ W₂ ≫ g = projModelZeroHom W₁ W₃ := by
  rw [projModelZeroHom_def, projModelZeroHom_def, Category.assoc, hg]

/-- *Multiplication by $`0` is the zero morphism*, as on the elliptic curve
{lean}`toEllipticCurveGeom W` ({name}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mulBy_zero_left`).
-/
@[simp]
theorem projModelMulBy_zero (W : WeierstrassCurve R) [W.IsElliptic] :
    W.projModelMulBy 0 = projModelZeroHom W W := by
  simpa [Hom.one_def, projModelZeroHom_def] using
    W.comp_projModelMulBy (𝟙 (Over.mk W.projModelOver)) 0

/-- *Over a nonzero ring the zero morphism is not dominant*: its image is that of the zero
section, which is closed and misses the nonempty chart $`D_+(Z)`. -/
theorem not_isDominant_projModelZeroHom [Nontrivial R] : ¬IsDominant (projModelZeroHom W₁ W₂) := by
  intro h
  obtain ⟨x, hx⟩ := W₂.exists_notMem_range_projModelZero
  have hle := closure_minimal (range_projModelZeroHom W₁ W₂).le
    W₂.projModelZero.isClosedEmbedding.isClosed_range
  rw [h.denseRange.closure_range] at hle
  exact hx (hle (Set.mem_univ x))

/-- *Over a nonzero ring the zero morphism is not finite.* If it were, then so would be the
structure morphism of {lean}`projModel W₁`, the zero section of {lean}`projModel W₂` being
separated. The projective model of {lean}`W₁` would then be affine with global functions {lean}`R`
({name}`WeierstrassCurve.isIso_appTop_projModelOver`), so its structure morphism would be an
isomorphism, and so would be its zero section, which however misses the nonempty chart $`D_+(Z)`. -/
theorem not_isFinite_projModelZeroHom [Nontrivial R] : ¬IsFinite (projModelZeroHom W₁ W₂) := by
  intro h
  rw [projModelZeroHom_def] at h
  have : IsFinite W₁.projModelOver := IsFinite.of_comp _ W₂.projModelZero
  have : IsAffine W₁.projModel := isAffine_of_isAffineHom W₁.projModelOver
  have : IsIso W₁.projModelOver :=
    (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
      (arrowIsoSpecΓOfIsAffine W₁.projModelOver)).mpr
        (inferInstanceAs (IsIso (Spec.map W₁.projModelOver.appTop)))
  have : IsIso W₁.projModelZero := by
    rw [IsIso.eq_inv_of_inv_hom_id W₁.projModelZero_projModelOver]
    infer_instance
  obtain ⟨x, hx⟩ := W₁.exists_notMem_range_projModelZero
  exact hx (W₁.projModelZero.surjective x)

end CommRing

section Field

variable {K : Type u} [Field K] (W₁ W₂ : WeierstrassCurve K)

/-- Over a field, *the zero morphism is the constant map to the origin* $`O`. -/
theorem projModelZeroHom_apply_eq_projModelZeroPoint [W₂.IsElliptic] (x : W₁.projModel) :
    projModelZeroHom W₁ W₂ x = W₂.projModelZeroPoint := by
  rw [projModelZeroHom_apply, coe_projModelZeroPoint,
    Subsingleton.elim (W₁.projModelOver x) (IsLocalRing.closedPoint K)]

end Field

end WeierstrassCurve

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open WeierstrassCurve

variable {R : Type u} [CommRing R] {W₁ W₂ : WeierstrassCurve R}

/-- *The zero morphism pulls every line bundle back to the trivial one*, provided line bundles on
$`\operatorname{Spec} R` are trivial, for instance over a local ring
({name (scope := "TauCeti.AlgebraicGeometry.LineBundle.LocalRing")}`TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_spec_of_isLocalRing`):
the zero morphism factors through $`\operatorname{Spec} R`. -/
@[simp]
theorem pullback_projModelZeroHom [Subsingleton (LineBundleClass (Spec (.of R)))]
    (a : LineBundleClass W₂.projModel) : pullback (projModelZeroHom W₁ W₂) a = 1 := by
  rw [projModelZeroHom_def, ← pullback_comp, Subsingleton.elim (pullback W₂.projModelZero a) 1,
    pullback_one]

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.Isogeny

open WeierstrassCurve

variable {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]

/-- *The zero morphism is not the morphism of an isogeny*: the morphism of an isogeny is dominant,
and the zero morphism is not ({name}`WeierstrassCurve.not_isDominant_projModelZeroHom`). -/
theorem toProjModelHom_ne_projModelZeroHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    φ.toProjModelHom.hom ≠ projModelZeroHom W₁ W₂ := fun h ↦
  not_isDominant_projModelZeroHom W₁ W₂ (h ▸ inferInstance)

end TauCeti.Isogeny
