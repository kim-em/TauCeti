/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Jacobi.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.PointSeparation
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.Pullback.FieldValued
import scripts.DocRoles

set_option doc.verso true

/-!
# The Abel–Jacobi map separates field-valued points in positive genus

Let $`f : X \longrightarrow S` be a smooth proper geometrically connected morphism of relative
dimension one with a section $`x_0`, and let $`\xi : \operatorname{Spec} K \longrightarrow S` be a
point with values in a field $`K`. If the fibre $`X_{\xi} = \operatorname{Spec} K \times_S X` has
positive genus, then the Abel–Jacobi map $`x \mapsto \mathcal{O}(\Gamma_x - x_0)`
({name}`TauCeti.AlgebraicGeometry.abelJacobiMap`) is injective on the $`K`-points of $`X` over
$`\xi`. Over a field $`k` this says that for a smooth proper geometrically connected curve $`X` of
genus $`g \ge 1` with a rational point, the Abel–Jacobi map is injective on $`K`-points for every
field extension $`K / k`, in particular on geometric points.

The proof works on the fibre $`X_{\xi}`, a smooth proper integral curve over $`K` with $`K`
algebraically closed in its function field. There the graph of a $`K`-point $`x` is the closed point
$`p` it hits, and its ideal sheaf is $`\mathcal{O}(-p)`
({name}`AlgebraicGeometry.Scheme.Hom.kerSheafIsoNegPoint`). Since
$`\operatorname{Pic}(\operatorname{Spec} K)` is trivial, equal Abel–Jacobi classes make the ideal
sheaves of the two graphs isomorphic, and rational points of a curve of positive genus are separated
by their ideal sheaves
({name}`AlgebraicGeometry.Scheme.Hom.eq_of_mk_toInvertibleSheaf_eq_of_genus_pos`).

This is the injectivity on geometric points in the statement that the Abel–Jacobi map of a curve
of positive genus is a closed immersion. Neither the Jacobian scheme nor the injectivity of the
Abel–Jacobi map on tangent vectors is treated here.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.abelJacobiMap_app_injective_of_nontrivial_cohomology`: the
  Abel–Jacobi map is injective on the points of $`X` with values in a field over which the fibre
  has nonzero $`H^1(X_{\xi}, \mathcal{O})`;
* {forward}`TauCeti.AlgebraicGeometry.abelJacobiMap_app_injective_of_genus_pos`: for a curve of
  positive genus over a field $`k`, the Abel–Jacobi map is injective on $`K`-points for every field
  extension $`K / k`.

## References

* R. Hartshorne, _Algebraic Geometry_, Chapter IV, Section 1: on a curve of positive genus
  distinct points are not linearly equivalent.
* J. S. Milne, _Jacobian varieties_, in _Arithmetic Geometry_ (G. Cornell, J. H. Silverman, eds.),
  Springer, 1986, Section 2: the canonical map $`Q \mapsto \mathcal{O}(Q - P)` from a curve of
  positive genus to its Jacobian is a closed immersion.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Order

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

open scoped FieldValuedPullback in
/-- *The Abel–Jacobi map separates the points of a field-valued fibre of positive genus.* Let
$`f : X \longrightarrow S` be a smooth proper geometrically connected morphism of relative dimension
one with a section {lean}`x₀`, and let $`\xi : \operatorname{Spec} K \longrightarrow S` be a point
with values in a field. If the first cohomology $`H^1(X_{\xi}, \mathcal{O})` of the fibre
$`X_{\xi} = \operatorname{Spec} K \times_S X` is nonzero, that is, if $`X_{\xi}` has positive genus,
then two {lean}`K`-points of {lean}`X` over {lean}`ξ` with the same class
$`\mathcal{O}(\Gamma_x - x_0)` in
$`\operatorname{Pic}(X_{\xi}) / \operatorname{Pic}(\operatorname{Spec} K)` are equal. -/
theorem abelJacobiMap_app_injective_of_nontrivial_cohomology {K : Type u} [Field K]
    (ξ : Spec (.of K) ⟶ S)
    (hg : Nontrivial (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback ξ f)).obj 1)) :
    Function.Injective ((abelJacobiMap f hx₀).app (Opposite.op (Over.mk ξ))) := by
  rintro ⟨x⟩ ⟨y⟩ hxy
  rw [abelJacobiMap_app_apply, abelJacobiMap_app_apply, div_left_inj, abelMap_app_apply,
    abelMap_app_apply] at hxy
  -- Line bundles on `Spec K` are trivial, so the quotient by `Pic(Spec K)` is injective.
  obtain ⟨c, hc⟩ := QuotientGroup.eq.mp hxy
  rw [Subsingleton.elim (α := LineBundleClass (Spec (.of K))) c 1, map_one, eq_comm,
    inv_mul_eq_one, inv_inj] at hc
  -- The fibre `X_ξ` is a smooth proper integral curve over `K` with exact constants.
  have := SmoothOfRelativeDimension.smooth 1 f
  have : GeometricallyIntegral (pullback ξ f ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst ξ f))
  have := finiteDimensional_cohomology_one_trivial_of_smooth K (pullback ξ f)
  have hpos : 0 < (pullback ξ f).genus K := by
    rw [Scheme.genus_def]
    exact Module.finrank_pos
  -- The divisor class only depends on the ideal sheaf, here the ideal sheaf of the graph.
  have hst := Scheme.Hom.eq_of_mk_toInvertibleSheaf_eq_of_genus_pos hpos
    (graphSection_fst x) (graphSection_fst y)
    ((LineBundleClass.mk_toInvertibleSheaf_congr _ _ (graphDivisor_app_apply_val x).symm).trans
      (hc.trans (LineBundleClass.mk_toInvertibleSheaf_congr _ _ (graphDivisor_app_apply_val y))))
  exact congrArg ULift.up (ker_graphSection_inj.mp (congrArg Scheme.Hom.ker hst))

/-- *The Abel–Jacobi map of a curve of positive genus separates points over every field extension.*
Let {lean}`X` be a smooth proper geometrically connected curve of genus $`g \ge 1` over a field
{lean}`k`, with a rational point {lean}`x₀`. For every field extension $`K / k`, two
{lean}`K`-points of {lean}`X` with the same class $`\mathcal{O}(\Gamma_x - x_0)` in
$`\operatorname{Pic}(X_K) / \operatorname{Pic}(\operatorname{Spec} K)` are equal. Taking {lean}`K`
algebraically closed, the Abel–Jacobi map is injective on geometric points. -/
theorem abelJacobiMap_app_injective_of_genus_pos {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
    {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (hg : haveI := GeometricallyConnected.connectedSpace_of_subsingleton (f := X ↘ Spec (.of k))
      haveI := finiteDimensional_cohomology_one_trivial_of_smooth k X; 0 < X.genus k)
    (K : Type u) [Field K] [Algebra k K] :
    Function.Injective ((abelJacobiMap (X ↘ Spec (.of k)) hx₀).app
      (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))))) := by
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let _ : (pullback ξ (X ↘ Spec (.of k))).Over (Spec (.of K)) :=
    ⟨pullback.fst ξ (X ↘ Spec (.of k))⟩
  have : ConnectedSpace X :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := X ↘ Spec (.of k))
  -- The genus does not change under extension of the base field.
  have H : IsPullback (pullback.snd ξ (X ↘ Spec (.of k)))
      (pullback ξ (X ↘ Spec (.of k)) ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    (IsPullback.of_hasPullback ξ (X ↘ Spec (.of k))).flip
  have h := finrank_cohomology_one_trivial_eq_of_isPullback_of_smooth H
  rw [Scheme.genus_def, ← h] at hg
  exact abelJacobiMap_app_injective_of_nontrivial_cohomology _ hx₀ ξ
    (Module.nontrivial_of_finrank_pos hg)

end TauCeti.AlgebraicGeometry
