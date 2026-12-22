/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Central
import scripts.DocRoles

set_option doc.verso true

/-!
# The center is commutative

The center of an affine group scheme is a commutative group scheme. On coordinate Hopf algebras,
this says that the quotient by
{name (full := TauCeti.CommHopfAlgCat.centerDefiningIdeal)}`centerDefiningIdeal` is cocommutative.
The result follows from the more general fact that the coordinate Hopf algebra of every central
closed subgroup is cocommutative.

The cocommutativity result supplies the commutative-group-object structure on the Hopf spectrum,
registered here on the canonical
{name (full := TauCeti.CommHopfAlgCat.centerGroupScheme)}`centerGroupScheme` and bundled as
{forward (full := TauCeti.CommHopfAlgCat.centerCommGroupScheme)}`centerCommGroupScheme`.

## Main declarations

* {forward}`TauCeti.CommHopfAlgCat.isCocomm_quotient_centerDefiningIdeal`: the coordinate Hopf
  algebra of the center is cocommutative.
* {forward}`TauCeti.CommHopfAlgCat.isCommMonObj_centerGroupScheme`: the canonical center group
  scheme is a commutative group object.
* {forward}`TauCeti.CommHopfAlgCat.centerCommGroupScheme`: the center bundled as a commutative group
  scheme.
* {forward}`TauCeti.CommHopfAlgCat.centerCommGroupScheme_toGrp`: its underlying group scheme is the
  canonical center group scheme.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Sections 1.k and 2.
* W. C. Waterhouse, _Introduction to Affine Group Schemes_, Chapter 2.
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u v

variable {k : Type u} [CommRing k]

/-- The coordinate Hopf algebra of the center is cocommutative. -/
noncomputable instance isCocomm_quotient_centerDefiningIdeal
    (H : _root_.CommHopfAlgCat.{v} k) [Module.Projective k H] :
    _root_.Coalgebra.IsCocomm k (quotient H (centerDefiningIdeal H)) :=
  (isCentral_centerDefiningIdeal H).isCocomm_quotient

section Scheme

open AlgebraicGeometry

/-- The canonical center group scheme is a commutative group object. -/
instance isCommMonObj_centerGroupScheme (H : _root_.CommHopfAlgCat.{u} k)
    [Module.Projective k H] :
    IsCommMonObj (centerGroupScheme H).X :=
  (isCentral_centerDefiningIdeal H).isCommMonObj_quotientSpec

/-- The center of an affine group scheme, bundled as a commutative group scheme. -/
noncomputable def centerCommGroupScheme (H : _root_.CommHopfAlgCat.{u} k)
    [Module.Projective k H] :
    CommGrp (Over (Spec (CommRingCat.of k))) :=
  CommGrp.mk (centerGroupScheme H).X

/-- The underlying group scheme of the bundled commutative center is the canonical center. -/
@[simp]
theorem centerCommGroupScheme_toGrp (H : _root_.CommHopfAlgCat.{u} k)
    [Module.Projective k H] :
    (centerCommGroupScheme H).toGrp = centerGroupScheme H :=
  by rw [centerCommGroupScheme]

end Scheme

end TauCeti.CommHopfAlgCat
