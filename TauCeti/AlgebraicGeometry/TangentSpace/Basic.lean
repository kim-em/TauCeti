/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.RegularLocalRing.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Zariski tangent spaces of schemes

For a point $`x` of a scheme $`X`, the Zariski cotangent space is
$`\mathfrak{m}_x / \mathfrak{m}_x^2`, where $`\mathfrak{m}_x` is the maximal ideal of the local ring
$`\mathcal{O}_{X,x}`. The Zariski tangent space is its dual over the residue field $`\kappa(x)`.

Mathlib supplies the local-ring cotangent space as {name}`IsLocalRing.CotangentSpace`; this file
gives it a scheme-level interface:

* {forward_lean (ns := TauCeti.AlgebraicGeometry)}`ZariskiCotangentSpace X x` is
  $`\mathfrak{m}_x / \mathfrak{m}_x^2` over $`\kappa(x)`;
* {forward_lean (ns := TauCeti.AlgebraicGeometry)}`ZariskiTangentSpace X x` is its
  $`\kappa(x)`-linear dual;
* Mathlib's existing instances make both spaces finite-dimensional when the stalk is Noetherian;
* a point with Noetherian stalk is regular exactly when the dimension of the tangent space is the
  coheight of the point.

The last statement combines Mathlib's cotangent-space criterion for regular local rings with its
identification of the Krull dimension of $`\mathcal{O}_{X,x}` and the coheight of $`x`.

This is the tangent space of a scheme at a point, over the residue field there. For an affine group
scheme the library also carries a Hopf-algebra description of the tangent space at the identity:
{name (scope := "TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent")}`TauCeti.Bialgebra.CotangentSpace`
in {module -checked}`TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent` is the augmentation ideal
modulo its square, and {module -checked}`TauCeti.Algebra.AlgebraicGroup.Tangent.Basic` describes
that tangent space by counit-valued derivations. The two interfaces are independent here; no
comparison between them is made.

This file does not construct $`\operatorname{Pic}^0` or prove the comparison
$`T_0 \operatorname{Pic}^0 \cong H^1(X, \mathcal{O}_X)`. No formalization is vendored; the
construction reuses Mathlib's {name}`IsLocalRing.CotangentSpace`, {name}`Module.Dual`,
{name}`IsRegularLocalRing.iff_finrank_cotangentSpace`, and
{name (full := AlgebraicGeometry.ringKrullDim_stalk_eq_coheight)}`ringKrullDim_stalk_eq_coheight`.
-/

public section

open AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

/-- The Zariski cotangent space $`\mathfrak{m}_x / \mathfrak{m}_x^2` of a scheme {lean}`X` at a
point {lean}`x`, as a vector space over the residue field $`\kappa(x)`. -/
abbrev ZariskiCotangentSpace (X : Scheme.{u}) (x : X) : Type u :=
  IsLocalRing.CotangentSpace (X.presheaf.stalk x)

/-- The Zariski tangent space of a scheme {lean}`X` at a point {lean}`x`: the dual over $`\kappa(x)`
of the cotangent space $`\mathfrak{m}_x / \mathfrak{m}_x^2`. -/
abbrev ZariskiTangentSpace (X : Scheme.{u}) (x : X) : Type u :=
  Module.Dual (IsLocalRing.ResidueField (X.presheaf.stalk x))
    (ZariskiCotangentSpace X x)

/-- A point of a scheme with Noetherian stalk is regular exactly when the dimension of its
Zariski tangent space is the coheight of the point. -/
lemma isRegularLocalRing_stalk_iff_finrank_zariskiTangentSpace_eq_coheight (X : Scheme.{u})
    (x : X) [IsNoetherianRing (X.presheaf.stalk x)] :
    IsRegularLocalRing (X.presheaf.stalk x) ↔
      (Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk x))
        (ZariskiTangentSpace X x) : ℕ∞) = Order.coheight x := by
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace, ringKrullDim_stalk_eq_coheight,
    Subspace.dual_finrank_eq]
  norm_cast

/-- At a regular point of a scheme, the dimension of the Zariski tangent space is the coheight of
the point. -/
lemma finrank_zariskiTangentSpace_eq_coheight (X : Scheme.{u}) (x : X)
    [IsRegularLocalRing (X.presheaf.stalk x)] :
    (Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk x))
      (ZariskiTangentSpace X x) : ℕ∞) = Order.coheight x :=
  (isRegularLocalRing_stalk_iff_finrank_zariskiTangentSpace_eq_coheight X x).mp inferInstance

end

end AlgebraicGeometry

end TauCeti
