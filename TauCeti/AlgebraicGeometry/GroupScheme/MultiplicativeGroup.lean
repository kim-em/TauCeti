/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplicative group scheme over an arbitrary base

For a scheme $`S`, the multiplicative group scheme
$`\mathbb{G}_{m,S} = \operatorname{Spec} \mathbb{Z}[t, t^{-1}] \times_{\operatorname{Spec} \mathbb{Z}} S`
is the base change to $`S` of the multiplicative group scheme $`\mathbb{G}_m = D(\mathbb{Z})` over
$`\operatorname{Spec} \mathbb{Z}` ({name}`TauCeti.DiagonalizableGroup.multiplicativeGroupScheme`).
It is defined here as a group object in schemes over $`S`, using that
$`\operatorname{Spec} \mathbb{Z}` is terminal, so that every scheme lies over it in a unique way.

Its functor of points is the functor of units of global sections: for every scheme $`T` over $`S`,
not necessarily affine, morphisms $`T \longrightarrow \mathbb{G}_{m,S}` over $`S` form a group
isomorphic to $`\Gamma(T, \mathcal{O}_T)^x`, and restriction along a morphism
$`T \longrightarrow T'` over $`S` corresponds to the map of units induced by
$`\Gamma(T', \mathcal{O}) \longrightarrow \Gamma(T, \mathcal{O})`. This is the group-scheme
counterpart of the sheaf
{name (scope := "TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf")}`AlgebraicGeometry.Scheme.Gm`
of units on the big site of $`S`. The identification composes the base-change adjunction
({name}`TauCeti.GroupScheme.baseChangePointMulEquiv`) with the description of points of
$`\mathbb{G}_m` over $`\operatorname{Spec} \mathbb{Z}` on arbitrary test schemes
({name}`TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsAlgΓMulEquiv`).

## Main declarations

* {forward}`TauCeti.GroupScheme.Gm`: the multiplicative group scheme $`\mathbb{G}_{m,S}` over a
  scheme $`S`, and {forward}`TauCeti.GroupScheme.GmCommGrp`: the same group scheme as a commutative
  group scheme.
* {forward}`TauCeti.GroupScheme.Gm.pointsMulEquiv`: points of $`\mathbb{G}_{m,S}` over $`S` with
  values in an $`S`-scheme $`T` are the units of $`\Gamma(T, \mathcal{O}_T)`, as groups.
* {forward}`TauCeti.GroupScheme.Gm.pointsMulEquiv_naturality`: this identification is natural in
  $`T`.

## References

* The Stacks Project, Chapter _Groupoid Schemes_, Section 39.5, Example 39.5.1.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.GroupScheme

universe u

/-- The multiplicative group scheme $`\mathbb{G}_{m,S}` over a scheme {lean}`S`: the base change of
the multiplicative group scheme over $`\operatorname{Spec} \mathbb{Z}` along the unique morphism
$`S \longrightarrow \operatorname{Spec} \mathbb{Z}`. -/
noncomputable abbrev Gm (S : Scheme.{u}) : Grp (Over S) :=
  (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj
    (DiagonalizableGroup.multiplicativeGroupScheme (ULift.{u} ℤ))

/-- The multiplicative group scheme is commutative. -/
instance (S : Scheme.{u}) : IsCommMonObj (Gm S).X :=
  inferInstanceAs <| IsCommMonObj <| (Over.pullback (specULiftZIsTerminal.from S)).obj
    (DiagonalizableGroup.multiplicativeGroupScheme (ULift.{u} ℤ)).X

/-- The multiplicative group scheme $`\mathbb{G}_{m,S}` over a scheme {lean}`S`, as a commutative
group scheme. -/
noncomputable abbrev GmCommGrp (S : Scheme.{u}) : CommGrp (Over S) :=
  CommGrp.mk (Gm S).X

namespace Gm

variable {S : Scheme.{u}}

/-- Points of $`\mathbb{G}_{m,S}` with values in a scheme {lean}`T` over {lean}`S` are the units of
the global sections of {lean}`T`: morphisms $`T \longrightarrow \mathbb{G}_{m,S}` over {lean}`S`,
with their pointwise group law, form a group isomorphic to $`\Gamma(T, \mathcal{O}_T)^x`. The scheme
{lean}`T` need not be affine. -/
noncomputable def pointsMulEquiv (T : Over S) : (T ⟶ (Gm S).X) ≃* Γ(T.left, ⊤)ˣ :=
  (baseChangePointMulEquiv _ _ T).trans
    (DiagonalizableGroup.multiplicativeGroupSchemePointsAlgΓMulEquiv _)

/-- The unit attached to a point of $`\mathbb{G}_{m,S}` is the unit attached to the corresponding
point of $`\mathbb{G}_m` over $`\operatorname{Spec} \mathbb{Z}`, through the base-change adjunction.
-/
theorem pointsMulEquiv_apply (T : Over S) (x : T ⟶ (Gm S).X) :
    pointsMulEquiv T x =
      DiagonalizableGroup.multiplicativeGroupSchemePointsAlgΓMulEquiv _
        (baseChangePointMulEquiv _ _ T x) := (rfl)

/-- The identification of points of $`\mathbb{G}_{m,S}` with units of global sections is natural in
the test scheme: restricting a point along $`f : T \longrightarrow T'` over {lean}`S` maps its unit
along $`\Gamma(T', \mathcal{O}) \longrightarrow \Gamma(T, \mathcal{O})`. -/
theorem pointsMulEquiv_naturality {T T' : Over S} (f : T ⟶ T') (x : T' ⟶ (Gm S).X) :
    pointsMulEquiv T (f ≫ x) =
      Units.map f.left.appTop.hom.toMonoidHom (pointsMulEquiv T' x) := by
  rw [pointsMulEquiv_apply, pointsMulEquiv_apply, baseChangePointMulEquiv_naturality_left,
    DiagonalizableGroup.multiplicativeGroupSchemePointsAlgΓMulEquiv_precomp, Over.map_map_left]

end Gm

end TauCeti.GroupScheme
