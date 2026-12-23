/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Jacobi.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Scheme
import TauCeti.CategoryTheory.Yoneda
import scripts.DocRoles

set_option doc.verso true

/-!
# The Abel morphism into the Picard scheme

Let $`f : X \longrightarrow S` be a separated morphism of schemes which is smooth of relative
dimension one, such as a family of smooth curves. A $`T`-point $`x` of $`X` over $`S` has a graph
$`\Gamma_x \subseteq T \times_S X`, a relative effective Cartier divisor, and hence a line bundle
$`\mathcal{O}(\Gamma_x)` on $`T \times_S X`. Sending $`x` to the class of $`\mathcal{O}(\Gamma_x)`
in the relative Picard fppf sheaf is the composite of the graph divisor and the Abel map
$`D \mapsto \mathcal{O}(D)` with fppf sheafification
({forward (full := TauCeti.AlgebraicGeometry.abelMapToPicFppf)}`abelMapToPicFppf`). No section of
$`f` is needed.

When the relative Picard fppf sheaf is representable, Yoneda turns this natural transformation into
the *Abel morphism* $`\operatorname{abelMorphism}(f) : X \longrightarrow \operatorname{Pic}_{X/S}`
of schemes over $`S`, characterized by $`a(x) = [\mathcal{O}(\Gamma_x)]` on $`T`-points for every
$`T`, nonreduced ones included
({forward (full := TauCeti.AlgebraicGeometry.picardSchemeRepresentableBy_homEquiv_comp_abelMorphism)}`picardSchemeRepresentableBy_homEquiv_comp_abelMorphism`).
If $`f` has a section $`x_0`, dividing by the value at the base point $`{x_0}_T` gives the
Abel–Jacobi map $`x \mapsto [\mathcal{O}(\Gamma_x - {x_0}_T)]` on functors of points
({forward (full := TauCeti.AlgebraicGeometry.picardSchemeRepresentableBy_homEquiv_comp_abelMorphism_div)}`picardSchemeRepresentableBy_homEquiv_comp_abelMorphism_div`).

For a smooth proper curve family the Abel morphism lands in the degree-one part of the Picard
scheme; the degree is not treated here.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.abelMapToPicFppf`: the natural transformation
  $`x \mapsto [\mathcal{O}(\Gamma_x)]` from the functor of points of $`X` to the relative Picard
  fppf sheaf;
* {forward}`TauCeti.AlgebraicGeometry.abelMorphism`: the Abel morphism
  $`X \longrightarrow \operatorname{Pic}_{X/S}`;
* {forward}`TauCeti.AlgebraicGeometry.picardSchemeRepresentableBy_homEquiv_comp_abelMorphism`: its
  value on $`T`-points;
* {forward}`TauCeti.AlgebraicGeometry.picardSchemeRepresentableBy_homEquiv_comp_abelMorphism_div`:
  the comparison with the Abel–Jacobi map of a section.

## References

* S. Kleiman, _The Picard scheme_, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.3 (the Abel map); Definition 4.6 in the arXiv version,
  arXiv:math/0504020.
* V. Dimitrov, Z. Gao, P. Habegger, _Uniformity in Mordell–Lang for curves_, Annals of
  Mathematics 194 (2021), Section 6.1 (the Abel map of a family of curves without a section).
-/

public section

open CategoryTheory Limits Opposite MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [SmoothOfRelativeDimension 1 f]

/-- *The Abel map on points*: the natural transformation from the functor of points of {lean}`X`
over {lean}`S` to the relative Picard fppf sheaf sending a $`T`-point $`x` to the class of the line
bundle $`\mathcal{O}(\Gamma_x)` of its graph ({forward}`abelMapToPicFppf_app_apply`). It is the
graph divisor followed by the Abel map $`D \mapsto \mathcal{O}(D)` and fppf sheafification, and
needs no section of {lean}`f`. -/
def abelMapToPicFppf : yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1} ⟶
    (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  Functor.whiskerRight (graphDivisor f) uliftFunctor.{u + 1} ≫ abelMap f ≫
    relativePicardToFppfSheafOfMul f

/-- The Abel map on points is the graph divisor, followed by the Abel map
$`D \mapsto \mathcal{O}(D)` and the canonical map to the relative Picard fppf sheaf. -/
theorem abelMapToPicFppf_eq :
    abelMapToPicFppf f = Functor.whiskerRight (graphDivisor f) uliftFunctor.{u + 1} ≫
      abelMap f ≫ relativePicardToFppfSheafOfMul f :=
  (rfl)

variable {f} in
/-- The Abel map on points sends a {lean}`T`-point {lean}`x` to the image in the relative Picard
fppf sheaf of the Abel map at the graph divisor of {lean}`x`. -/
theorem abelMapToPicFppf_app_eq_relativePicardToFppfSheafOfMul {T : Over S}
    (x : T ⟶ Over.mk f) :
    (abelMapToPicFppf f).app (op T) (ULift.up x) =
      (relativePicardToFppfSheafOfMul f).app (op T)
        ((abelMap f).app (op T) (ULift.up ((graphDivisor f).app (op T) x))) :=
  (rfl)

-- The source and target of `(abelMapToPicFppf f).app (op T)` are spelled out in their
-- simp-normal form, so that the left-hand side passes the `simpNF` linter.
/-- The Abel map on points sends a {lean}`T`-point {lean}`x` to the class of
$`\mathcal{O}(\Gamma_x)`, the dual of the ideal sheaf of the graph of {lean}`x`, in the relative
Picard fppf sheaf. -/
@[simp]
lemma abelMapToPicFppf_app_apply {T : Over S} (x : T ⟶ Over.mk f) :
    ConcreteCategory.hom (C := Type (u + 1)) (X := ULift.{u + 1} (T ⟶ Over.mk f))
      (Y := ToType ((relativePicardFppfSheaf f).obj.obj (op T)))
      ((abelMapToPicFppf f).app (op T)) (ULift.up x) =
      (relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T)
        (graphDivisorIdealClass f x)⁻¹) := by
  -- Use functor application in the proof to match the graph and sheafification formulas.
  change (abelMapToPicFppf f).app (op T) (ULift.up x) = _
  rw [abelMapToPicFppf_app_eq_relativePicardToFppfSheafOfMul, abelMap_app_graphDivisor,
    relativePicardToFppfSheafOfMul_app_mk]

variable [HasPicardScheme f]

/-- *The Abel morphism* $`X \longrightarrow \operatorname{Pic}_{X/S}` of a separated morphism
$`f : X \longrightarrow S` which is smooth of relative dimension one and has a Picard scheme: the
morphism of schemes over {lean}`S` representing the Abel map on points
$`x \mapsto [\mathcal{O}(\Gamma_x)]`
({forward}`picardSchemeRepresentableBy_homEquiv_comp_abelMorphism`). No section of {lean}`f` is
needed. -/
def abelMorphism : Over.mk f ⟶ picardScheme f :=
  (Functor.RepresentableBy.uliftYoneda (Over.mk f)).homOfNatTrans
    (picardSchemeRepresentableBy f) (abelMapToPicFppf f)

/-- The Abel morphism corresponds to the class of the diagonal, the graph of the identity point
of {lean}`X`. -/
lemma picardSchemeRepresentableBy_homEquiv_abelMorphism :
    (picardSchemeRepresentableBy f).homEquiv (abelMorphism f) =
      (abelMapToPicFppf f).app (op (Over.mk f)) ⟨𝟙 _⟩ := by
  rw [abelMorphism, Functor.RepresentableBy.homEquiv_homOfNatTrans,
    Functor.RepresentableBy.uliftYoneda_homEquiv_apply]

/-- *The Abel morphism on {lean}`T`-points*: for every scheme {lean}`T` over {lean}`S` and every
{lean}`T`-point {lean}`x` of {lean}`X`, the composite {lean}`x ≫ abelMorphism f` is the class of
$`\mathcal{O}(\Gamma_x)` in the relative Picard fppf sheaf. -/
lemma picardSchemeRepresentableBy_homEquiv_comp_abelMorphism {T : Over S}
    (x : T ⟶ Over.mk f) :
    (picardSchemeRepresentableBy f).homEquiv (x ≫ abelMorphism f) =
      (abelMapToPicFppf f).app (op T) ⟨x⟩ := by
  rw [abelMorphism, Functor.RepresentableBy.homEquiv_comp_homOfNatTrans,
    Functor.RepresentableBy.uliftYoneda_homEquiv_apply]

/-- The Abel morphism represents the Abel map on points: under the representing isomorphism of
the Picard scheme, composition with {lean}`abelMorphism f` is {lean}`abelMapToPicFppf f`. -/
lemma uliftYoneda_map_abelMorphism_comp_picardSchemeIso_hom :
    uliftYoneda.{u + 1}.map (abelMorphism f) ≫ (picardSchemeIso f).hom = abelMapToPicFppf f := by
  ext T ⟨x⟩
  exact (picardSchemeIso_hom_app f T ⟨x ≫ abelMorphism f⟩).trans
    (picardSchemeRepresentableBy_homEquiv_comp_abelMorphism f x)

/-- *The Abel morphism and the Abel–Jacobi map.* If {lean}`f` has a section {lean}`x₀`, then for
every {lean}`T`-point {lean}`x` of {lean}`X`, the quotient of {lean}`x ≫ abelMorphism f` by the
value of the Abel morphism at the base point $`{x_0}_T` is the image in the relative Picard fppf
sheaf of the Abel–Jacobi class $`\mathcal{O}(\Gamma_x - {x_0}_T)` of {lean}`x`. -/
theorem picardSchemeRepresentableBy_homEquiv_comp_abelMorphism_div {x₀ : S ⟶ X}
    (hx₀ : x₀ ≫ f = 𝟙 S) {T : Over S} (x : T ⟶ Over.mk f) :
    (picardSchemeRepresentableBy f).homEquiv
        ((x ≫ abelMorphism f) / (basePoint hx₀ T ≫ abelMorphism f)) =
      (relativePicardToFppfSheafOfMul f).app (op T) ((abelJacobiMap f hx₀).app (op T) ⟨x⟩) := by
  rw [picardSchemeRepresentableBy_homEquiv_div,
    picardSchemeRepresentableBy_homEquiv_comp_abelMorphism,
    picardSchemeRepresentableBy_homEquiv_comp_abelMorphism,
    abelMapToPicFppf_app_eq_relativePicardToFppfSheafOfMul,
    abelMapToPicFppf_app_eq_relativePicardToFppfSheafOfMul, abelJacobiMap_app_apply,
    relativePicardToFppfSheafOfMul_app_div]

end

end TauCeti.AlgebraicGeometry
