/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.ProjectiveSpace.Proj
public import TauCeti.Geometry.Toric.Analytic.Fan.Comparison.Manifold
public import TauCeti.Geometry.Toric.Analytic.Fan.ProjectiveSpace.Manifold
import scripts.DocRoles

set_option doc.verso true

/-!
# Projective space and the algebraic–analytic toric comparison

Let $`b` be an integral basis of $`N` indexed by {forward_lean}`Fin n`. The toric scheme of the fan
of projective space is identified with $`\operatorname{Proj} \mathbb{C}[X_j]`, the homogeneous
coordinates $`X_j` indexed by {forward_lean}`(j : Option (Fin n))`, by the isomorphism
{name}`TauCeti.Toric.Fan.projectiveSpaceToProj` over $`\operatorname{Spec} \mathbb{C}`. On the
analytic side, {name}`TauCeti.Toric.projectiveSpaceHomeomorph` identifies the analytic realization
of the same fan with complex projective space $`\mathbb{CP}^n`, the circle quotient of the unit
sphere, by homogeneous coordinates. Composing with the algebraic–analytic comparison
{name}`TauCeti.Toric.Fan.algebraicAnalyticHomeomorph`, the complex points of the toric scheme, its
morphisms $`\operatorname{Spec} \mathbb{C} \longrightarrow X` over
$`\operatorname{Spec} \mathbb{C}`, are homeomorphic and biholomorphic to $`\mathbb{CP}^n`.

This file shows that the resulting identification respects homogeneous coordinates in the sense of
$`\operatorname{Proj}`. A complex point $`p` of the toric scheme lands, under
{name (full := TauCeti.Toric.Fan.projectiveSpaceToProj)}`projectiveSpaceToProj`, in the standard
open $`D_+(X_k)` exactly when the composite of the morphism underlying $`p` with
{name (full := TauCeti.Toric.Fan.projectiveSpaceToProj)}`projectiveSpaceToProj` is
$`\operatorname{Spec}` of a $`\mathbb{C}`-algebra homomorphism $`\varphi` from the ring of
$`D_+(X_k)`, the degree-zero part of $`\mathbb{C}[X_j]` localized away from $`X_k`, followed by the
inclusion of $`D_+(X_k)`. This happens exactly when the corresponding point of $`\mathbb{CP}^n` lies
in the standard affine open where the homogeneous coordinate $`k` does not vanish, and then the
homogeneous ratio $`X_j / X_k` of that point of $`\mathbb{CP}^n` is the value of $`\varphi` at the
fraction $`X_j / X_k`. On the toric side, the locus is the chart of the maximal cone omitting the
ray $`k`.

Under the correspondence between {forward_lean}`Fin (n + 1)` and {forward_lean}`Option (Fin n)`
given by {forward_lean}`finSuccEquiv n`, the homogeneous coordinate {name}`none` of
$`\operatorname{Proj}` is coordinate $`0` of $`\mathbb{CP}^n`.

## Main declarations

* {forward}`TauCeti.Toric.Fan.coe_ofAffinePoint_projectiveSpaceMaximalCone_comp_projectiveSpaceToProj`:
  on the chart of the maximal cone omitting $`k`, the morphism to $`\operatorname{Proj}` is the
  point of $`D_+(X_k)` given by the chart isomorphism
  {name}`TauCeti.Toric.projectiveSpaceAwayEquiv`.
* {forward}`TauCeti.Toric.Fan.projectiveSpaceAlgebraicComplexPointHomeomorph` and
  {forward}`TauCeti.Toric.Fan.projectiveSpaceAlgebraicComplexPointDiffeomorph`: the complex points
  of the toric scheme of the fan of projective space are homeomorphic and biholomorphic to
  $`\mathbb{CP}^n`.
* {forward}`TauCeti.Toric.Fan.projectiveSpaceAlgebraicComplexPointHomeomorph_mem_affineOpen_iff`:
  the standard affine open $`X_k \ne 0` of $`\mathbb{CP}^n` consists of the complex points whose
  image in $`\operatorname{Proj}` lies in $`D_+(X_k)`.
* {forward}`TauCeti.Toric.Fan.ratio_projectiveSpaceAlgebraicComplexPointHomeomorph_of_comp_eq`: the
  homogeneous ratios of the point of $`\mathbb{CP}^n` are the values of the corresponding point of
  $`D_+(X_k)` at the fractions $`X_j / X_k`.

## References

* W. Fulton, _Introduction to Toric Varieties_, §§1.4 and 2.1.
* D. Cox, J. Little and H. Schenck, _Toric Varieties_, §§3.1 and 3.4.
* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Proposition II.2.5.
-/

public section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped ContDiff Manifold

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {n : ℕ} (b : Module.Basis (Fin n) ℤ N) {i : N →+ V} (hi : IsIntegralLattice i)

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule ℂ (Option (Fin n) → ℂ)
local notation "X" j => _root_.SymmetricAlgebra.ι ℂ (Option (Fin n) → ℂ) (Pi.single j 1)

open AlgebraicComplexPoint

/-! ### Complex points of the charts in {name}`Proj` -/

/-- On the chart of the maximal cone omitting {lean}`k`, the complex point of a chart point
{lean}`x`, followed by the isomorphism to {name}`Proj`, is the complex point of the standard open
$`D_+(X_k)` whose value at a fraction $`a / X_k^d` is the value of {lean}`x` at the homogeneous
polynomial $`a` evaluated at the homogeneous coordinates with $`X_k = 1`. -/
theorem coe_ofAffinePoint_projectiveSpaceMaximalCone_comp_projectiveSpaceToProj
    (k : Option (Fin n))
    (x : AffineSemigroupComplexPoint (dualSemigroup hi (projectiveSpaceCone b i {k}ᶜ))) :
    (ofAffinePoint (projectiveSpaceMaximalCone b hi k) x).val ≫ projectiveSpaceToProj b hi =
      Spec.map (CommRingCat.ofHom
          (x.comp (projectiveSpaceAwayEquiv b hi k).toAlgHom).toRingHom) ≫
        Proj.awayι 𝒜 (X k) (SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) one_pos := by
  rw [coe_ofAffinePoint, Category.assoc,
    affineToricChartι_comp_projectiveSpaceToProj (projectiveSpaceMaximalCone b hi k) le_rfl,
    projectiveSpaceChartToProj_self, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  -- The two ring homomorphisms agree by `AlgHom.comp_toRingHom`, which holds by definition; the
  -- coercion of `projectiveSpaceAwayEquiv` appears here as `AlgHom.toRingHom`, so `rw` cannot
  -- match that lemma.
  rfl

/-- A complex point of the toric scheme of the fan of projective space whose image in {name}`Proj`
is the complex point of $`D_+(X_k)` given by {lean}`φ` is the point of the chart of the maximal cone
omitting {lean}`k` corresponding to {lean}`φ` under the chart isomorphism
{name}`projectiveSpaceAwayEquiv`. -/
theorem eq_ofAffinePoint_of_comp_projectiveSpaceToProj_eq
    {p : (projectiveSpace b hi).AlgebraicComplexPoint} {k : Option (Fin n)}
    (φ : Away 𝒜 (X k) →ₐ[ℂ] ℂ)
    (h : p.val ≫ projectiveSpaceToProj b hi =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        Proj.awayι 𝒜 (X k) (SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) one_pos) :
    p = ofAffinePoint (projectiveSpaceMaximalCone b hi k)
      (φ.comp (projectiveSpaceAwayEquiv b hi k).symm.toAlgHom) := by
  refine Subtype.ext ((cancel_mono (projectiveSpaceToProj b hi)).1 ?_)
  rw [h, coe_ofAffinePoint_projectiveSpaceMaximalCone_comp_projectiveSpaceToProj,
    AlgHom.comp_assoc, AlgEquiv.symm_comp, AlgHom.comp_id]

/-- A complex point of the toric scheme of the fan of projective space lies in the chart of the
maximal cone omitting {lean}`k` exactly when its image in {name}`Proj` is a complex point of
$`D_+(X_k)`. -/
theorem mem_range_ofAffinePoint_projectiveSpaceMaximalCone_iff
    (p : (projectiveSpace b hi).AlgebraicComplexPoint) (k : Option (Fin n)) :
    p ∈ Set.range (ofAffinePoint (projectiveSpaceMaximalCone b hi k)) ↔
      ∃ φ : Away 𝒜 (X k) →ₐ[ℂ] ℂ, p.val ≫ projectiveSpaceToProj b hi =
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
          Proj.awayι 𝒜 (X k) (SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) one_pos := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, coe_ofAffinePoint_projectiveSpaceMaximalCone_comp_projectiveSpaceToProj b hi k x⟩
  · rintro ⟨φ, h⟩
    exact ⟨_, (eq_ofAffinePoint_of_comp_projectiveSpaceToProj_eq b hi φ h).symm⟩

/-! ### The comparison with complex projective space -/

/-- The complex points of the toric scheme of the fan of projective space are homeomorphic to
complex projective space, through the algebraic–analytic comparison and the homogeneous
coordinates of the analytic realization. -/
noncomputable def projectiveSpaceAlgebraicComplexPointHomeomorph :
    (projectiveSpace b hi).AlgebraicComplexPoint ≃ₜ ComplexProjectiveSpace n :=
  (algebraicAnalyticHomeomorph (isRegular_projectiveSpace b hi)).trans
    (projectiveSpaceHomeomorph b hi)

/-- The homeomorphism is the algebraic–analytic comparison followed by the homogeneous
coordinates of the analytic realization. -/
theorem projectiveSpaceAlgebraicComplexPointHomeomorph_apply
    (p : (projectiveSpace b hi).AlgebraicComplexPoint) :
    projectiveSpaceAlgebraicComplexPointHomeomorph b hi p =
      projectiveSpaceHomeomorph b hi
        (algebraicAnalyticEquiv (isRegular_projectiveSpace b hi) p) := by
  rw [projectiveSpaceAlgebraicComplexPointHomeomorph, Homeomorph.trans_apply,
    coe_algebraicAnalyticHomeomorph]

/-- On the chart of the maximal cone omitting {lean}`k`, the homogeneous ratio $`X_j / X_k` of the
point of $`\mathbb{CP}^n` corresponding to a chart point {lean}`x` is the value of {lean}`x` at the
monomial of the ratio. -/
@[simp]
theorem ratio_projectiveSpaceAlgebraicComplexPointHomeomorph_ofAffinePoint (k : Option (Fin n))
    (x : AffineSemigroupComplexPoint (dualSemigroup hi (projectiveSpaceCone b i {k}ᶜ)))
    (j : Fin (n + 1)) :
    ComplexProjectiveSpace.ratio ((finSuccEquiv n).symm k) j
        (projectiveSpaceAlgebraicComplexPointHomeomorph b hi
          (ofAffinePoint (projectiveSpaceMaximalCone b hi k) x)) =
      x (projectiveSpaceRatioMonomial b hi le_rfl (finSuccEquiv n j)) := by
  have hx : algebraicAnalyticEquiv (isRegular_projectiveSpace b hi)
      (ofAffinePoint (projectiveSpaceMaximalCone b hi k) x) =
        (projectiveSpace b hi).analyticAffineChartι (isRegular_projectiveSpace b hi)
          (projectiveSpaceMaximalCone b hi k) x :=
    algebraicAnalyticEquiv_ofAffinePoint (isRegular_projectiveSpace b hi)
      (projectiveSpaceMaximalCone b hi k) x
  rw [projectiveSpaceAlgebraicComplexPointHomeomorph_apply, hx,
    ratio_projectiveSpaceHomeomorph_analyticAffineChartι, projectiveSpaceHomogeneousCoordinate_def,
    projectiveSpaceRatioMonomial_def]

/-- The standard affine open of $`\mathbb{CP}^n` where the homogeneous coordinate {lean}`k` does not
vanish corresponds to the chart of the maximal cone omitting the ray {lean}`k`. -/
theorem preimage_projectiveSpaceAlgebraicComplexPointHomeomorph_affineOpen (k : Option (Fin n)) :
    projectiveSpaceAlgebraicComplexPointHomeomorph b hi ⁻¹'
        ComplexProjectiveSpace.affineOpen ((finSuccEquiv n).symm k) =
      Set.range (ofAffinePoint (projectiveSpaceMaximalCone b hi k)) := by
  ext p
  rw [Set.mem_preimage, projectiveSpaceAlgebraicComplexPointHomeomorph_apply, ← Set.mem_preimage,
    preimage_projectiveSpaceHomeomorph_affineOpen]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [← algebraicAnalyticEquiv_symm_analyticAffineChartι (isRegular_projectiveSpace b hi), hx,
      Equiv.symm_apply_apply]
  · rintro ⟨x, rfl⟩
    exact ⟨x, (algebraicAnalyticEquiv_ofAffinePoint (isRegular_projectiveSpace b hi)
      (projectiveSpaceMaximalCone b hi k) x).symm⟩

/-- *The standard affine opens agree.* A complex point of the toric scheme of the fan of projective
space corresponds to a point of $`\mathbb{CP}^n` whose homogeneous coordinate {lean}`k` does not
vanish exactly when its image in {name}`Proj` is a complex point of the standard open $`D_+(X_k)`.
-/
theorem projectiveSpaceAlgebraicComplexPointHomeomorph_mem_affineOpen_iff
    (p : (projectiveSpace b hi).AlgebraicComplexPoint) (k : Option (Fin n)) :
    projectiveSpaceAlgebraicComplexPointHomeomorph b hi p ∈
        ComplexProjectiveSpace.affineOpen ((finSuccEquiv n).symm k) ↔
      ∃ φ : Away 𝒜 (X k) →ₐ[ℂ] ℂ, p.val ≫ projectiveSpaceToProj b hi =
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
          Proj.awayι 𝒜 (X k) (SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) one_pos := by
  rw [← Set.mem_preimage, preimage_projectiveSpaceAlgebraicComplexPointHomeomorph_affineOpen,
    mem_range_ofAffinePoint_projectiveSpaceMaximalCone_iff]

/-- *The comparison respects homogeneous coordinates.* If the image in {name}`Proj` of a complex
point of the toric scheme of the fan of projective space is the complex point of $`D_+(X_k)` given
by {lean}`φ`, then the homogeneous ratio $`X_j / X_k` of the corresponding point of $`\mathbb{CP}^n`
is the value of {lean}`φ` at the fraction $`X_j / X_k`. -/
theorem ratio_projectiveSpaceAlgebraicComplexPointHomeomorph_of_comp_eq
    {p : (projectiveSpace b hi).AlgebraicComplexPoint} {k : Option (Fin n)}
    (φ : Away 𝒜 (X k) →ₐ[ℂ] ℂ)
    (h : p.val ≫ projectiveSpaceToProj b hi =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        Proj.awayι 𝒜 (X k) (SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) one_pos)
    (j : Fin (n + 1)) :
    ComplexProjectiveSpace.ratio ((finSuccEquiv n).symm k) j
        (projectiveSpaceAlgebraicComplexPointHomeomorph b hi p) =
      φ (Away.mk 𝒜 (SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) 1 (X (finSuccEquiv n j))
        (by simp)) := by
  rw [eq_ofAffinePoint_of_comp_projectiveSpaceToProj_eq b hi φ h,
    ratio_projectiveSpaceAlgebraicComplexPointHomeomorph_ofAffinePoint, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, projectiveSpaceAwayEquiv_symm_projectiveSpaceRatioMonomial]

/-- The complex points of the toric scheme of the fan of projective space are biholomorphic to
complex projective space, for the complex structure pulled back from the analytic realization and
the homogeneous-ratio atlas of $`\mathbb{CP}^n`, at every smoothness order. -/
noncomputable def projectiveSpaceAlgebraicComplexPointDiffeomorph (r : ℕ∞ω) :
    letI := algebraicComplexPointChartedSpace (isRegular_projectiveSpace b hi)
    (projectiveSpace b hi).AlgebraicComplexPoint ≃ₘ^r⟮𝓘(ℂ, Fin (Module.finrank ℤ N) → ℂ),
      𝓘(ℂ, Fin n → ℂ)⟯ ComplexProjectiveSpace n :=
  letI := (projectiveSpace b hi).analyticChartedSpace (isRegular_projectiveSpace b hi)
  letI := algebraicComplexPointChartedSpace (isRegular_projectiveSpace b hi)
  (algebraicAnalyticDiffeomorph (isRegular_projectiveSpace b hi) r).trans
    (projectiveSpaceDiffeomorph b hi r)

/-- The biholomorphism is the homeomorphism {name}`projectiveSpaceAlgebraicComplexPointHomeomorph`.
-/
@[simp]
theorem coe_projectiveSpaceAlgebraicComplexPointDiffeomorph (r : ℕ∞ω) :
    letI := algebraicComplexPointChartedSpace (isRegular_projectiveSpace b hi)
    ⇑(projectiveSpaceAlgebraicComplexPointDiffeomorph b hi r) =
      projectiveSpaceAlgebraicComplexPointHomeomorph b hi := by
  let := (projectiveSpace b hi).analyticChartedSpace (isRegular_projectiveSpace b hi)
  let := algebraicComplexPointChartedSpace (isRegular_projectiveSpace b hi)
  funext p
  rw [projectiveSpaceAlgebraicComplexPointDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    coe_algebraicAnalyticDiffeomorph, coe_projectiveSpaceDiffeomorph,
    projectiveSpaceAlgebraicComplexPointHomeomorph_apply]

end TauCeti.Toric.Fan
