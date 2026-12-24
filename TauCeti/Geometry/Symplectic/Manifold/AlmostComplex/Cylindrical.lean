/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import TauCeti.LinearAlgebra.TotallyReal.Finrank
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Cylindrical almost complex structures on $`(\mathbb{R} \times \mathbb{R}) \times M`

Let $`M` be a manifold with a two-form $`\tau`, for instance a Heegaard surface $`\Sigma` with an
area form, and write $`(s, t)` for the coordinates of the plane $`\mathbb{R} \times \mathbb{R}`. In
Lipshitz's cylindrical reformulation of Heegaard Floer homology the holomorphic curves live in
$`W = \Sigma \times [0, 1]_s \times \mathbb{R}_t`, inside the boundaryless manifold
$`(\mathbb{R} \times \mathbb{R}) \times \Sigma`, and they are holomorphic for almost complex
structures $`J` on $`W` with the following three properties, among the conditions Lipshitz imposes
({forward}`TauCeti.SmoothAlmostComplexStructure.IsCylindrical`):

* $`J` is tamed by the split form $`ds \land dt + \tau`;
* $`J` is invariant under the translations $`((s, t), x) \mapsto ((s, t + c), x)`: these
  translations are $`J`-holomorphic;
* $`J \partial_s = \partial_t`.

The plane $`\mathbb{R} \times \mathbb{R}` carries its standard structure $`(a, b) \mapsto (-b, a)`,
which sends $`\partial_s` to $`\partial_t`, and $`ds \land dt` is the standard symplectic form of
the plane, positive on $`(\partial_s, \partial_t)`.

*Holomorphic projection.* For a structure with $`J \partial_s = \partial_t`, the projection
$`(\mathbb{R} \times \mathbb{R}) \times M \to \mathbb{R} \times \mathbb{R}` onto the plane is
pseudoholomorphic exactly when $`J` preserves the tangent planes of $`M`, a further condition of
Lipshitz
({forward}`TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphicAt_fst_iff_of_apply_stripTangent`).
In that case $`J` acts diagonally, by the standard structure on the plane and by its restriction to
the tangent plane of $`M`
({forward}`TauCeti.SmoothAlmostComplexStructure.apply_eq_of_isPseudoholomorphicAt_fst`).

Indeed $`J \partial_s = \partial_t` forces $`J \partial_t = -\partial_s`, so $`J` acts on the
horizontal tangent vectors $`a \partial_s + b \partial_t` as the standard structure
({forward}`TauCeti.SmoothAlmostComplexStructure.apply_stripTangent`), and the projection is
holomorphic exactly when the vertical vectors have no horizontal image. Then $`\pi \circ u` is a
holomorphic map to the plane for every $`J`-holomorphic curve $`u`. The same characterization for
almost complex structures on a product $`B \times V` of normed spaces, without the condition
$`J \partial_s = \partial_t`, is
{name (scope := "TauCeti.Geometry.Manifold.Complex.Family.Block")}`TauCeti.ComplexStructureFamily.isPseudoholomorphicAt_fst_iff`.

*Totally real cylinders.* If moreover $`M` is a surface, then at a point where the projection is
holomorphic the plane spanned by $`\partial_t` and any nonzero tangent vector of $`M` is maximal
totally real
({forward}`TauCeti.SmoothAlmostComplexStructure.isMaximalTotallyReal_span_pair_stripTangent_symm_zero`).
These planes are the tangent planes of the cylinders $`\alpha \times \{s\} \times \mathbb{R}` over
curves $`\alpha` in $`M`, so such cylinders are totally real boundary conditions, as for the
cylinders $`\alpha \times \{1\} \times \mathbb{R}` and $`\beta \times \{0\} \times \mathbb{R}` over
the attaching curves of a Heegaard diagram.

*Block structures.* The diagonal structures are the block structures
{name}`TauCeti.SmoothAlmostComplexStructure.prodFamily` with the standard horizontal block and a
jointly smooth vertical family $`K` of complex structures on the tangent spaces of $`M`. Such a
structure is cylindrical exactly when every member of $`K` is tamed by $`\tau` and $`K` does not
depend on $`t` ({forward}`TauCeti.SmoothAlmostComplexStructure.isCylindrical_prodFamily_iff`). In
particular the product $`\operatorname{std} \times j` of the standard structure with an almost
complex structure $`j` on $`M` is cylindrical exactly when $`\tau` tames $`j`
({forward}`TauCeti.SmoothAlmostComplexStructure.isCylindrical_prod_iff`), so cylindrical structures
with holomorphic projection exist as soon as $`\tau` tames some almost complex structure $`j`
({forward}`TauCeti.SmoothAlmostComplexStructure.exists_isCylindrical_isPseudoholomorphic_fst`). Such
a $`j` is assumed there, not constructed: this file does not produce a structure tamed by an area
form.

## Main definitions

* {forward}`TauCeti.stripTangent`: the horizontal tangent vector $`a \partial_s + b \partial_t`,
  linear in $`(a, b)`.
* {forward}`TauCeti.SmoothAlmostComplexStructure.IsCylindrical`: cylindrical almost complex
  structures.

## Main results

* {forward}`TauCeti.SmoothAlmostComplexStructure.apply_stripTangent`: if
  $`J \partial_s = \partial_t`, then $`J` sends $`a \partial_s + b \partial_t` to
  $`-b \partial_s + a \partial_t`.
* {forward}`TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphicAt_fst_iff_of_apply_stripTangent`:
  the projection to the plane is pseudoholomorphic exactly when $`J` preserves the vertical tangent
  planes.
* {forward}`TauCeti.SmoothAlmostComplexStructure.apply_eq_of_isPseudoholomorphicAt_fst`: such a $`J`
  acts diagonally.
* {forward}`TauCeti.SmoothAlmostComplexStructure.isMaximalTotallyReal_span_pair_stripTangent_symm_zero`:
  on a surface, the planes spanned by $`\partial_t` and a nonzero vertical vector are maximal
  totally real.
* {forward}`TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphic_translation_prodFamily_iff`: a
  translation of the plane by $`c` is holomorphic for a block structure exactly when its vertical
  family is invariant under that translation.
* {forward}`TauCeti.SmoothAlmostComplexStructure.isCylindrical_prodFamily_iff`: block structures are
  cylindrical exactly for translation-invariant tame vertical families.
* {forward}`TauCeti.SmoothAlmostComplexStructure.isCylindrical_prod_iff`: the product with an almost
  complex structure $`j` on $`M` is cylindrical exactly when $`\tau` tames $`j`.

## References

* R. Lipshitz, _A cylindrical reformulation of Heegaard Floer homology_, Geom. Topol. 10 (2006),
  955–1097, arXiv:math/0502404, Section 1.
-/

public noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {F H' M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] (I' : ModelWithCorners ℝ F H') [TopologicalSpace M] [ChartedSpace H' M]

/-- The horizontal tangent vector $`a \partial_s + b \partial_t` of
$`(\mathbb{R} \times \mathbb{R}) \times M` at {lean}`p`, for
$`(a, b) : \mathbb{R} \times \mathbb{R}`: the vector with plane component $`(a, b)` and zero
component along {lean}`M`. It is linear in $`(a, b)`. -/
def stripTangent (p : (ℝ × ℝ) × M) : (ℝ × ℝ) →L[ℝ] TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I') p :=
  ((Manifold.tangentSpaceProdEquiv p).symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.inl ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p.1) (TangentSpace I' p.2)).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm.toContinuousLinearMap)

variable {I'}

/-- The components of the horizontal tangent vector $`a \partial_s + b \partial_t` are $`(a, b)` and
$`0`. -/
-- Not `@[simp]`: `Manifold.tangentSpaceProdEquiv_apply` already rewrites the left-hand side.
theorem tangentSpaceProdEquiv_stripTangent (p : (ℝ × ℝ) × M) (a : ℝ × ℝ) :
    Manifold.tangentSpaceProdEquiv p (stripTangent I' p a) =
      ((NormedSpace.fromTangentSpace p.1).symm a, 0) := by
  simp only [stripTangent, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- A tangent vector of $`(\mathbb{R} \times \mathbb{R}) \times M` is the sum of its horizontal and
vertical parts. -/
theorem stripTangent_add_symm_zero (p : (ℝ × ℝ) × M)
    (v : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I') p) :
    stripTangent I' p (NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1) +
        (Manifold.tangentSpaceProdEquiv p).symm (0, (Manifold.tangentSpaceProdEquiv p v).2) =
      v := by
  apply (Manifold.tangentSpaceProdEquiv p).injective
  rw [map_add, tangentSpaceProdEquiv_stripTangent, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.symm_apply_apply, Prod.mk_add_mk, add_zero, zero_add]

/-- The horizontal tangent vector {name}`stripTangent` of {lean}`I'`, {lean}`p` and $`(a, b)` is
$`a \partial_s + b \partial_t`, for $`\partial_s` = {lean}`stripTangent I' p (1, 0)` and
$`\partial_t` = {lean}`stripTangent I' p (0, 1)`. -/
theorem stripTangent_eq_smul_add_smul (p : (ℝ × ℝ) × M) (a : ℝ × ℝ) :
    stripTangent I' p a = a.1 • stripTangent I' p (1, 0) + a.2 • stripTangent I' p (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

namespace SmoothAlmostComplexStructure

variable [IsManifold I' ∞ M]

variable (J : SmoothAlmostComplexStructure (𝓘(ℝ, ℝ × ℝ).prod I') ((ℝ × ℝ) × M))
  (τ : SmoothTwoForm I' M)

/-- An almost complex structure {lean}`J` on $`(\mathbb{R} \times \mathbb{R}) \times M` is
*cylindrical* for a two-form {lean}`τ` on {lean}`M` when it is tamed by the split form
$`ds \land dt + \tau`, the translations $`((s, t), x) \mapsto ((s, t + c), x)` are
{lean}`J`-holomorphic, and $`J \partial_s = \partial_t`. For {lean}`M` a Heegaard surface with an
area form {lean}`τ` these are among the conditions that Lipshitz imposes on the almost complex
structures of the cylindrical reformulation of Heegaard Floer homology. -/
structure IsCylindrical : Prop where
  /-- {lean}`J` is tamed by the split form $`ds \land dt + \tau`. -/
  tames : ((stdSymplecticForm (V := ℝ)).constSmooth.prod τ).Tames J
  /-- {lean}`J` is invariant under the translations in the $`t` direction. -/
  isPseudoholomorphic_translation :
    ∀ c : ℝ, IsPseudoholomorphic J J (Prod.map (fun q : ℝ × ℝ ↦ q + (0, c)) (id : M → M))
  /-- $`J \partial_s = \partial_t`. -/
  apply_stripTangent_one_zero : ∀ p, J p (stripTangent I' p (1, 0)) = stripTangent I' p (0, 1)

variable {J τ}

/-- If $`J \partial_s = \partial_t`, then $`J \partial_t = -\partial_s`, and {lean}`J` sends the
horizontal vector $`a \partial_s + b \partial_t` to $`-b \partial_s + a \partial_t`: on horizontal
vectors it is the standard structure of the plane. -/
theorem apply_stripTangent {p : (ℝ × ℝ) × M}
    (hJ : J p (stripTangent I' p (1, 0)) = stripTangent I' p (0, 1)) (a : ℝ × ℝ) :
    J p (stripTangent I' p a) = stripTangent I' p (-a.2, a.1) := by
  have ht : J p (stripTangent I' p (0, 1)) = -stripTangent I' p (1, 0) := by
    rw [← hJ, apply_apply]
  -- `J p` is the continuous linear map `J.toEndomorphism p`, so it is additive and homogeneous.
  rw [stripTangent_eq_smul_add_smul p a, stripTangent_eq_smul_add_smul p (-a.2, a.1)]
  simp only [map_add, map_smul, hJ, ht, smul_neg, neg_smul]
  abel

/-- A cylindrical structure sends $`a \partial_s + b \partial_t` to $`-b \partial_s + a \partial_t`.
-/
theorem IsCylindrical.apply_stripTangent (hJ : J.IsCylindrical τ) (p : (ℝ × ℝ) × M)
    (a : ℝ × ℝ) : J p (stripTangent I' p a) = stripTangent I' p (-a.2, a.1) :=
  SmoothAlmostComplexStructure.apply_stripTangent (hJ.apply_stripTangent_one_zero p) a

/-- If $`J \partial_s = \partial_t`, then {lean}`J` sends the horizontal tangent vector with plane
component {lean}`u` to the horizontal tangent vector whose plane component is the image of {lean}`u`
under the standard structure of the plane. -/
theorem tangentSpaceProdEquiv_apply_stripTangent {p : (ℝ × ℝ) × M}
    (hJ : J p (stripTangent I' p (1, 0)) = stripTangent I' p (0, 1))
    (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p.1) :
    Manifold.tangentSpaceProdEquiv p
        (J p (stripTangent I' p (NormedSpace.fromTangentSpace p.1 u))) =
      ((AlmostComplexStructure.product ℝ).constSmooth p.1 u, 0) := by
  rw [apply_stripTangent hJ, tangentSpaceProdEquiv_stripTangent]
  refine Prod.ext ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective ?_) rfl
  simp

/-- *The projection to the plane is holomorphic exactly when {lean}`J` preserves the vertical
tangent planes.* For a structure {lean}`J` on $`(\mathbb{R} \times \mathbb{R}) \times M` with
$`J \partial_s = \partial_t`, the projection onto the plane is pseudoholomorphic at {lean}`p` for
the standard structure of the plane if and only if {lean}`J` sends every vertical vector $`(0, w)`
at {lean}`p` to a vertical vector. -/
theorem isPseudoholomorphicAt_fst_iff_of_apply_stripTangent {p : (ℝ × ℝ) × M}
    (hJ : J p (stripTangent I' p (1, 0)) = stripTangent I' p (0, 1)) :
    IsPseudoholomorphicAt J (AlmostComplexStructure.product ℝ).constSmooth Prod.fst p ↔
      ∀ w : TangentSpace I' p.2,
        (Manifold.tangentSpaceProdEquiv p
          (J p ((Manifold.tangentSpaceProdEquiv p).symm (0, w)))).1 = 0 := by
  -- The derivative of the projection reads the plane component.
  have hd : ∀ v : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I') p,
      mfderiv (𝓘(ℝ, ℝ × ℝ).prod I') 𝓘(ℝ, ℝ × ℝ) Prod.fst p v =
        (Manifold.tangentSpaceProdEquiv p v).1 := fun v ↦ by
    rw [Manifold.tangentSpaceProdEquiv_apply]
    exact mfderiv_fst_apply p v
  rw [isPseudoholomorphicAt_iff_mfderiv]
  simp only [hd, mdifferentiableAt_fst, true_and]
  constructor
  · intro h w
    rw [h, ContinuousLinearEquiv.apply_symm_apply]
    exact map_zero _
  · intro h v
    conv_lhs => rw [← stripTangent_add_symm_zero p v]
    rw [map_add, map_add, Prod.fst_add, tangentSpaceProdEquiv_apply_stripTangent hJ,
      h (Manifold.tangentSpaceProdEquiv p v).2, add_zero]

/-- The projection to the plane is pseudoholomorphic exactly when {lean}`J` preserves the vertical
tangent planes everywhere. -/
theorem isPseudoholomorphic_fst_iff_of_apply_stripTangent
    (hJ : ∀ p, J p (stripTangent I' p (1, 0)) = stripTangent I' p (0, 1)) :
    IsPseudoholomorphic J (AlmostComplexStructure.product ℝ).constSmooth Prod.fst ↔
      ∀ (p : (ℝ × ℝ) × M) (w : TangentSpace I' p.2),
        (Manifold.tangentSpaceProdEquiv p
          (J p ((Manifold.tangentSpaceProdEquiv p).symm (0, w)))).1 = 0 := by
  simp only [isPseudoholomorphic_iff]
  exact forall_congr' fun p ↦ isPseudoholomorphicAt_fst_iff_of_apply_stripTangent (hJ p)

/-- *Diagonal form.* If $`J \partial_s = \partial_t` and the projection to the plane is
pseudoholomorphic at {lean}`p`, then {lean}`J` acts at {lean}`p` diagonally: by the standard
structure on the plane component and by its restriction to the vertical tangent plane on the
component along {lean}`M`. -/
theorem apply_eq_of_isPseudoholomorphicAt_fst
    {p : (ℝ × ℝ) × M} (hJ : J p (stripTangent I' p (1, 0)) = stripTangent I' p (0, 1))
    (hfst : IsPseudoholomorphicAt J (AlmostComplexStructure.product ℝ).constSmooth Prod.fst p)
    (v : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I') p) :
    J p v = (Manifold.tangentSpaceProdEquiv p).symm
      ((AlmostComplexStructure.product ℝ).constSmooth p.1 (Manifold.tangentSpaceProdEquiv p v).1,
        (Manifold.tangentSpaceProdEquiv p (J p ((Manifold.tangentSpaceProdEquiv p).symm
          (0, (Manifold.tangentSpaceProdEquiv p v).2)))).2) := by
  have hv := (isPseudoholomorphicAt_fst_iff_of_apply_stripTangent hJ).1 hfst
    (Manifold.tangentSpaceProdEquiv p v).2
  apply (Manifold.tangentSpaceProdEquiv p).injective
  conv_lhs => rw [← stripTangent_add_symm_zero p v]
  simp only [map_add]
  rw [tangentSpaceProdEquiv_apply_stripTangent hJ, ContinuousLinearEquiv.apply_symm_apply]
  ext
  · rw [Prod.fst_add, hv, add_zero]
  · rw [Prod.snd_add, zero_add]

/-- The vertical block of {lean}`J` at a point where $`J \partial_s = \partial_t` and the projection
to the plane is holomorphic: a linear map $`k` of the tangent space of {lean}`M` with $`k^2 = -1`
and $`J(0, w) = (0, k(w))`.
-/
private theorem exists_comp_eq_neg_id_and_apply_symm_zero {p : (ℝ × ℝ) × M}
    (hJ : J p (stripTangent I' p (1, 0)) = stripTangent I' p (0, 1))
    (hfst : IsPseudoholomorphicAt J (AlmostComplexStructure.product ℝ).constSmooth Prod.fst p) :
    ∃ k : TangentSpace I' p.2 →ₗ[ℝ] TangentSpace I' p.2, k.comp k = -LinearMap.id ∧
      ∀ w, J p ((Manifold.tangentSpaceProdEquiv p).symm (0, w)) =
        (Manifold.tangentSpaceProdEquiv p).symm (0, k w) := by
  set k : TangentSpace I' p.2 →ₗ[ℝ] TangentSpace I' p.2 :=
    LinearMap.snd ℝ _ _ ∘ₗ (Manifold.tangentSpaceProdEquiv p).toLinearMap ∘ₗ
      (J.toEndomorphism p).toLinearMap ∘ₗ (Manifold.tangentSpaceProdEquiv p).symm.toLinearMap ∘ₗ
        LinearMap.inr ℝ _ _ with hk
  have hvert : ∀ w, J p ((Manifold.tangentSpaceProdEquiv p).symm (0, w)) =
      (Manifold.tangentSpaceProdEquiv p).symm (0, k w) := fun w ↦ by
    refine (apply_eq_of_isPseudoholomorphicAt_fst hJ hfst _).trans ?_
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, hk, LinearMap.comp_apply,
      LinearMap.inr_apply, LinearMap.snd_apply, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearMap.coe_coe]
  refine ⟨k, LinearMap.ext fun w ↦ ?_, hvert⟩
  have h := J.apply_apply p ((Manifold.tangentSpaceProdEquiv p).symm (0, w))
  rw [hvert, hvert, ← map_neg, Prod.neg_mk, neg_zero] at h
  exact congrArg Prod.snd ((Manifold.tangentSpaceProdEquiv p).symm.injective h)

/-- *Cylinders over curves are totally real.* Let {lean}`M` be a surface and {lean}`J` an almost
complex structure on $`(\mathbb{R} \times \mathbb{R}) \times M` with $`J \partial_s = \partial_t`
whose projection to the plane is pseudoholomorphic at {lean}`p`. For every nonzero tangent vector
{lean}`v` of {lean}`M` at {lean}`p.2`, the plane spanned by $`\partial_t` and {lean}`v` is maximal
totally real for {lean}`J` at {lean}`p`. These planes are the tangent planes of the cylinders
$`\alpha \times \{s\} \times \mathbb{R}` over curves $`\alpha` of {lean}`M`, such as the boundary
conditions $`\alpha \times \{1\} \times \mathbb{R}` and $`\beta \times \{0\} \times \mathbb{R}` of
the cylindrical reformulation of Heegaard Floer homology. -/
theorem isMaximalTotallyReal_span_pair_stripTangent_symm_zero
    (hF : Module.finrank ℝ F = 2) {p : (ℝ × ℝ) × M}
    (hJ : J p (stripTangent I' p (1, 0)) = stripTangent I' p (0, 1))
    (hfst : IsPseudoholomorphicAt J (AlmostComplexStructure.product ℝ).constSmooth Prod.fst p)
    {v : TangentSpace I' p.2} (hv : v ≠ 0) :
    IsMaximalTotallyReal (J.almostComplexStructureAt p).toLinearMap
      (Submodule.span ℝ
        {stripTangent I' p (0, 1), (Manifold.tangentSpaceProdEquiv p).symm (0, v)}) := by
  obtain ⟨k, hkk, hvert⟩ := exists_comp_eq_neg_id_and_apply_symm_zero hJ hfst
  -- The tangent space of `M` is the model space `F`, of dimension two.
  have hF' : Module.finrank ℝ (TangentSpace I' p.2) = 2 := hF
  -- Read the tangent space at `p` as `(ℝ × ℝ) × T_{p.2} M`. There `J` is the product of the
  -- standard structure of the plane and `k`, and the plane is the product of two lines.
  let e : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I') p ≃ₗ[ℝ] (ℝ × ℝ) × TangentSpace I' p.2 :=
    (Manifold.tangentSpaceProdEquiv p).toLinearEquiv.trans
      ((NormedSpace.fromTangentSpace p.1).toLinearEquiv.prodCongr (LinearEquiv.refl ℝ _))
  have he : (AlmostComplexStructure.product ℝ).toLinearMap.prodMap k ∘ₗ e.toLinearMap =
      e.toLinearMap ∘ₗ (J.almostComplexStructureAt p).toLinearMap := by
    refine LinearMap.ext fun w ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, almostComplexStructureAt_apply,
      apply_eq_of_isPseudoholomorphicAt_fst hJ hfst w, hvert, e, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply,
      LinearEquiv.refl_apply, AlmostComplexStructure.fromTangentSpace_constSmooth_apply]
  have hspan : e '' {stripTangent I' p (0, 1), (Manifold.tangentSpaceProdEquiv p).symm (0, v)} =
      LinearMap.inl ℝ _ _ '' {(0, 1)} ∪ LinearMap.inr ℝ _ _ '' {v} := by
    simp only [e, Set.image_pair, Set.image_singleton, Set.singleton_union, LinearEquiv.trans_apply,
      LinearEquiv.prodCongr_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      tangentSpaceProdEquiv_stripTangent, ContinuousLinearEquiv.apply_symm_apply,
      LinearEquiv.refl_apply, map_zero, LinearMap.inl_apply, LinearMap.inr_apply]
  rw [← e.isMaximalTotallyReal_map_iff he, Submodule.map_span, LinearEquiv.coe_toLinearMap, hspan,
    LinearMap.span_inl_union_inr]
  exact (isMaximalTotallyReal_span_singleton (AlmostComplexStructure.product ℝ).square_neg
    (by simp) (by simp)).prod (isMaximalTotallyReal_span_singleton hkk hF' hv)

/-! ### Block structures -/

variable [FiniteDimensional ℝ F]
  (K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I' p.2))
  (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I') (I'.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun p ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun x : M ↦ TangentSpace I' x →L[ℝ] TangentSpace I' x)
      p.2 (K p).toLinearMap.toContinuousLinearMap))

/-- A block structure with the standard horizontal block sends $`\partial_s` to $`\partial_t`. -/
theorem prodFamily_apply_stripTangent_one_zero (p : (ℝ × ℝ) × M) :
    prodFamily (AlmostComplexStructure.product ℝ).constSmooth K hK p (stripTangent I' p (1, 0)) =
      stripTangent I' p (0, 1) := by
  apply (Manifold.tangentSpaceProdEquiv p).injective
  rw [prodFamily_apply, ContinuousLinearEquiv.apply_symm_apply,
    tangentSpaceProdEquiv_stripTangent, tangentSpaceProdEquiv_stripTangent]
  simp

/-- The translation $`(q, x) \mapsto (q + c, x)` of the plane by $`c : \mathbb{R} \times \mathbb{R}`
is holomorphic for a block structure with the standard horizontal block exactly when its vertical
family is invariant under that translation, {lean}`∀ p : (ℝ × ℝ) × M, K (p.1 + c, p.2) = K p`. -/
theorem isPseudoholomorphic_translation_prodFamily_iff (c : ℝ × ℝ) :
    IsPseudoholomorphic (prodFamily (AlmostComplexStructure.product ℝ).constSmooth K hK)
        (prodFamily (AlmostComplexStructure.product ℝ).constSmooth K hK)
        (Prod.map (fun q : ℝ × ℝ ↦ q + c) (id : M → M)) ↔
      ∀ (p : (ℝ × ℝ) × M) (w : TangentSpace I' p.2), K (p.1 + c, p.2) w = K p w := by
  simp only [isPseudoholomorphic_iff, isPseudoholomorphicAt_iff_mfderiv]
  refine forall_congr' fun p ↦ ?_
  have hmd : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod I') (𝓘(ℝ, ℝ × ℝ).prod I')
      (Prod.map (fun q : ℝ × ℝ ↦ q + c) (id : M → M)) p :=
    ((differentiableAt_id.add_const _).mdifferentiableAt).prodMap mdifferentiableAt_id
  have h := mfderiv_translation_prodFamily_iff K hK c (Diffeomorph.refl I' M ∞) p
  rw [Diffeomorph.coe_refl] at h
  simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] at h
  rw [and_iff_right hmd]
  exact h.trans (forall_congr' fun w ↦ eq_comm)

/-- *Cylindrical block structures.* The block structure with the standard horizontal block and the
vertical family {lean}`K` is cylindrical for {lean}`τ` exactly when every member of {lean}`K` is
tamed by {lean}`τ` and {lean}`K` does not depend on the coordinate $`t`. -/
theorem isCylindrical_prodFamily_iff :
    (prodFamily (AlmostComplexStructure.product ℝ).constSmooth K hK).IsCylindrical τ ↔
      (∀ (p : (ℝ × ℝ) × M) (w : TangentSpace I' p.2), w ≠ 0 → 0 < τ.eval₂ p.2 w (K p w)) ∧
        ∀ (c : ℝ) (p : (ℝ × ℝ) × M) (w : TangentSpace I' p.2),
          K (p.1 + (0, c), p.2) w = K p w := by
  constructor
  · intro hJ
    refine ⟨fun p w hw ↦ ?_, fun c ↦
      (isPseudoholomorphic_translation_prodFamily_iff K hK (0, c)).1
        (hJ.isPseudoholomorphic_translation c)⟩
    have h := SmoothTwoForm.tames_iff.1 hJ.tames p ((Manifold.tangentSpaceProdEquiv p).symm (0, w))
      ((Manifold.tangentSpaceProdEquiv p).symm.map_ne_zero_iff.2 fun h0 ↦
        hw (congrArg Prod.snd h0))
    rw [eval₂_prod_prodFamily_standard, ContinuousLinearEquiv.apply_symm_apply] at h
    simpa using h
  · rintro ⟨htame, hinv⟩
    exact ⟨tames_prodFamily _ K hK
        (SymplecticForm.compatible_constSmooth_iff.2 stdSymplecticForm_compatible_product).tames
        htame,
      fun c ↦ (isPseudoholomorphic_translation_prodFamily_iff K hK (0, c)).2 (hinv c),
      prodFamily_apply_stripTangent_one_zero K hK⟩

/-- The product of the standard structure of the plane with an almost complex structure {lean}`j` on
{lean}`M` is cylindrical for {lean}`τ` exactly when {lean}`τ` tames {lean}`j`. -/
theorem isCylindrical_prod_iff {j : SmoothAlmostComplexStructure I' M} :
    (prod (AlmostComplexStructure.product ℝ).constSmooth j).IsCylindrical τ ↔ τ.Tames j := by
  have hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I') (I'.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (F →L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I' x →L[ℝ] TangentSpace I' x)
        p.2 (j.almostComplexStructureAt p.2).toLinearMap.toContinuousLinearMap) := by
    simpa only [almostComplexStructureAt_toLinearMap, LinearMap.toContinuousLinearMap_coe,
      Function.comp_def] using j.toEndomorphism.contMDiff.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ × ℝ)))
  have hprod : prod (AlmostComplexStructure.product ℝ).constSmooth j =
      prodFamily (AlmostComplexStructure.product ℝ).constSmooth
        (fun p ↦ j.almostComplexStructureAt p.2) hK :=
    ext fun p v ↦ by rw [prod_apply, prodFamily_apply, almostComplexStructureAt_apply]
  rw [hprod, isCylindrical_prodFamily_iff, SmoothTwoForm.tames_iff]
  simp only [almostComplexStructureAt_apply, implies_true, and_true]
  exact ⟨fun h x w hw ↦ h ((0, 0), x) w hw, fun h p w hw ↦ h p.2 w hw⟩

/-- *Existence.* If {lean}`τ` tames a given almost complex structure {lean}`j` on {lean}`M`, there
is a cylindrical structure on $`(\mathbb{R} \times \mathbb{R}) \times M` whose projection to the
plane is pseudoholomorphic, namely the product of the standard structure of the plane with
{lean}`j`. The tamed {lean}`j` is a hypothesis, not constructed. -/
theorem exists_isCylindrical_isPseudoholomorphic_fst {j : SmoothAlmostComplexStructure I' M}
    (hj : τ.Tames j) :
    ∃ J : SmoothAlmostComplexStructure (𝓘(ℝ, ℝ × ℝ).prod I') ((ℝ × ℝ) × M),
      J.IsCylindrical τ ∧
        IsPseudoholomorphic J (AlmostComplexStructure.product ℝ).constSmooth Prod.fst :=
  ⟨_, isCylindrical_prod_iff.2 hj, isPseudoholomorphic_fst_prod⟩

end SmoothAlmostComplexStructure

end TauCeti
