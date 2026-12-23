/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Graph
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Abel–Jacobi map on functors of points

Let $`f : X \longrightarrow S` be a separated morphism of schemes which is smooth of relative
dimension one, with a section $`x_0`. A $`T`-point $`x : T \longrightarrow X` of $`X` over $`S` has
a graph $`\Gamma_x \subseteq X_T = T \times_S X`, a relative effective Cartier divisor on $`X_T`
over $`T`, natural in $`T` ({name}`TauCeti.AlgebraicGeometry.graphDivisor`). Composing with the Abel
map $`D \mapsto \mathcal{O}(D)` into the relative Picard presheaf
$`T \mapsto \operatorname{Pic}(X_T) / \operatorname{Pic}(T)`
({name}`TauCeti.AlgebraicGeometry.abelMap`) gives the degree-one Abel map
$`x \mapsto \mathcal{O}(\Gamma_x)`. Dividing by its value at the base point normalizes it to the
*Abel–Jacobi map* {forward (full := TauCeti.AlgebraicGeometry.abelJacobiMap)}`abelJacobiMap`, which
sends a $`T`-point $`x` to the class of
$`\mathcal{O}(\Gamma_x) \otimes \mathcal{O}({x_0}_T)^{-1} = \mathcal{O}(\Gamma_x - {x_0}_T)`, where
$`{x_0}_T` is the base change of $`x_0`, and sends the base point to the identity
({forward (full := TauCeti.AlgebraicGeometry.abelJacobiMap_app_basePoint)}`abelJacobiMap_app_basePoint`).

For a smooth proper geometrically connected curve $`X` over a field with a rational point $`x_0`,
this is the map $`x \mapsto \mathcal{O}(x - x_0)` from $`X` to its Jacobian, written on functors of
points. Representability of the Picard functor and of its degree-zero part is not treated here, so
no morphism of schemes is constructed.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.abelJacobiMap`: the natural transformation from the functor of
  points $`T \mapsto \operatorname{Hom}_S(T, X)` to
  $`T \mapsto \operatorname{Pic}(X_T) / \operatorname{Pic}(T)`, sending $`x` to the class of
  $`\mathcal{O}(\Gamma_x - {x_0}_T)`
  ({forward (full := TauCeti.AlgebraicGeometry.abelJacobiMap_app_apply)}`abelJacobiMap_app_apply`);
* {forward}`TauCeti.AlgebraicGeometry.abelJacobiMap_app_basePoint`: it sends $`x_0` to the identity;
* {forward}`TauCeti.AlgebraicGeometry.abelJacobiMap_app_change_basePoint`: changing the base point
  divides the normalized class by the class of the new base point.

## References

* S. Kleiman, _The Picard scheme_, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.3 (the Abel map).
* J. S. Milne, _Jacobian varieties_, in _Arithmetic Geometry_ (G. Cornell, J. H. Silverman, eds.),
  Springer, 1986, Section 2 (the canonical map $`Q \mapsto \mathcal{O}(Q - P)` from a curve to its
  Jacobian).
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

/-- The class of $`\mathcal{O}(\Gamma_x - {x_0}_T)` in
$`\operatorname{Pic}(X_T) / \operatorname{Pic}(T)` attached to a {lean}`T`-point {lean}`x`. -/
private def abelJacobiClass {T : (Over S)ᵒᵖ} (x : T.unop ⟶ Over.mk f) :
    (relativePicardPresheaf f).obj T :=
  (abelMap f).app T (ULift.up ((graphDivisor f).app T x)) /
    (abelMap f).app T (ULift.up ((graphDivisor f).app T (basePoint hx₀ T.unop)))

/-- The class of $`\mathcal{O}(\Gamma_x - {x_0}_T)` is compatible with base change. -/
private lemma relativePicardPresheaf_map_abelJacobiClass {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (x : T.unop ⟶ Over.mk f) :
    (relativePicardPresheaf f).map φ (abelJacobiClass f hx₀ x) =
      abelJacobiClass f hx₀ (φ.unop ≫ x) := by
  -- Naturality of the graph divisor and of the Abel map.
  have hD (y : T.unop ⟶ Over.mk f) :
      (relativePicardPresheaf f).map φ ((abelMap f).app T (ULift.up ((graphDivisor f).app T y))) =
        (abelMap f).app T' (ULift.up ((graphDivisor f).app T' (φ.unop ≫ y))) := by
    rw [graphDivisor_app_comp]
    exact (NatTrans.naturality_apply (abelMap f) φ
      (ULift.up ((graphDivisor f).app T y) :
        ((relativeEffectiveCartierSubfunctor f).toFunctor ⋙ uliftFunctor.{u + 1}).obj T)).symm
  rw [abelJacobiClass, abelJacobiClass, map_div, ← comp_basePoint hx₀ φ.unop]
  exact congrArg₂ (· / ·) (hD x) (hD _)

/-- The *Abel–Jacobi map* of a separated morphism $`f : X \longrightarrow S`, smooth of relative
dimension one, with a section {lean}`x₀`: the natural transformation from the functor of points
$`T \mapsto \operatorname{Hom}_S(T, X)` of {lean}`X` to the relative Picard presheaf
$`T \mapsto \operatorname{Pic}(X_T) / \operatorname{Pic}(T)`, sending a $`T`-point $`x` to the class
of $`\mathcal{O}(\Gamma_x - {x_0}_T) = \mathcal{O}(\Gamma_x) \otimes \mathcal{O}({x_0}_T)^{-1}`,
where $`\Gamma_x` is the graph of $`x` and $`{x_0}_T` the base change of {lean}`x₀`
({forward}`abelJacobiMap_app_apply`). -/
def abelJacobiMap : yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1} ⟶
    relativePicardPresheaf f ⋙ forget CommGrpCat where
  app T := TypeCat.ofHom fun x ↦ abelJacobiClass f hx₀ x.down
  naturality T T' φ := by
    ext ⟨x⟩
    exact (relativePicardPresheaf_map_abelJacobiClass f hx₀ φ x).symm

-- The source and target of `(abelJacobiMap f hx₀).app T` are spelled out in their simp-normal form
-- (without `Functor.comp_obj` and `yoneda_obj_obj`), so that the left-hand sides pass the `simpNF`
-- linter.
/-- The Abel–Jacobi map sends a {lean}`T`-point {lean}`x` to the quotient of the Abel map at its
graph by the Abel map at the graph of the base point, that is, to the class of
$`\mathcal{O}(\Gamma_x - {x_0}_T)`. -/
lemma abelJacobiMap_app_apply {T : (Over S)ᵒᵖ} (x : T.unop ⟶ Over.mk f) :
    ConcreteCategory.hom (C := Type (u + 1)) (X := ULift.{u + 1} (T.unop ⟶ Over.mk f))
      (Y := ToType ((relativePicardPresheaf f).obj T)) ((abelJacobiMap f hx₀).app T)
      (ULift.up x) =
      (abelMap f).app T (ULift.up ((graphDivisor f).app T x)) /
        (abelMap f).app T (ULift.up ((graphDivisor f).app T (basePoint hx₀ T.unop))) :=
  (rfl)

/-- *The Abel–Jacobi map sends the base point to the identity*:
$`\mathcal{O}({x_0}_T - {x_0}_T) = \mathcal{O}`. -/
@[simp]
lemma abelJacobiMap_app_basePoint (T : (Over S)ᵒᵖ) :
    ConcreteCategory.hom (C := Type (u + 1)) (X := ULift.{u + 1} (T.unop ⟶ Over.mk f))
      (Y := ToType ((relativePicardPresheaf f).obj T)) ((abelJacobiMap f hx₀).app T)
      (ULift.up (basePoint hx₀ T.unop)) = 1 := by
  rw [abelJacobiMap_app_apply, div_self']

variable {x₁ : S ⟶ X} (hx₁ : x₁ ≫ f = 𝟙 S)

/-- Changing the base point from {lean}`x₀` to {lean}`x₁` divides the Abel–Jacobi class by the class
of $`x_1 - x_0`. -/
theorem abelJacobiMap_app_change_basePoint {T : (Over S)ᵒᵖ}
    (x : T.unop ⟶ Over.mk f) :
    (abelJacobiMap f hx₁).app T (ULift.up x) =
      (abelJacobiMap f hx₀).app T (ULift.up x) /
        (abelJacobiMap f hx₀).app T (ULift.up (basePoint hx₁ T.unop)) := by
  rw [abelJacobiMap_app_apply, abelJacobiMap_app_apply, abelJacobiMap_app_apply]
  exact (div_div_div_cancel_right _ _ _).symm

end

end AlgebraicGeometry

end TauCeti
