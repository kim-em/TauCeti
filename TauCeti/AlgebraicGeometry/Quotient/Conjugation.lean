/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Coaction
public import TauCeti.AlgebraicGeometry.Quotient.ComoduleAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import scripts.DocRoles

set_option doc.verso true

/-!
# The conjugation quotient $`\operatorname{Conj}_H = H /\!/ H`

Let $`H = \operatorname{Spec} O(H)` be an affine group over a commutative ring $`R`, acting on
itself by conjugation ({name}`TauCeti.HopfAlgebra.conjugationComoduleAlgebra`). Its *conjugation
quotient* is the affine quotient $`\operatorname{Conj}_H = H /\!/ H = \operatorname{Spec} O(H)^H` of
this action ({forward}`TauCeti.HopfAlgebra.conjugationQuotient`), and the quotient morphism
$`\chi_H : H \longrightarrow \operatorname{Conj}_H`
({forward}`TauCeti.HopfAlgebra.conjugationQuotientMap`) is induced by the inclusion of the
conjugation-invariant functions {name}`TauCeti.HopfAlgebra.conjugationInvariants`.

The quotient morphism is invariant under conjugation
({forward}`TauCeti.HopfAlgebra.conjugationCoact_conjugationQuotientMap`). On points with values in
any commutative $`R`-algebra $`K'`, in particular any field over the base, this says
$`\chi_H(g h g^{-1}) = \chi_H(h)` for $`g, h \in H(K')`
({name}`TauCeti.HopfAlgebra.comp_val_conjugationInvariants_conj`), so $`\chi_H` is constant on
$`H(K')`-conjugacy classes. Every conjugation-invariant morphism from $`H` to an affine scheme
factors uniquely through $`\chi_H`
({forward}`TauCeti.HopfAlgebra.existsUnique_conjugationQuotientMap_comp_eq`).

For $`H` linearly reductive over a field, in particular reductive in characteristic zero, $`\chi_H`
is surjective ({forward}`TauCeti.HopfAlgebra.surjective_conjugationQuotientMap`); finite generation
of the invariants and the lifting of algebraically closed points are in
{module -checked}`TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Invariants`. For $`H` connected
reductive over a field, $`\operatorname{Conj}_H(K)` for algebraically closed $`K` is the set of
semisimple conjugacy classes; this is not proved here.

## Main declarations

* {forward}`TauCeti.HopfAlgebra.conjugationQuotient`: the conjugation quotient
  $`\operatorname{Conj}_H = H /\!/ H`.
* {forward}`TauCeti.HopfAlgebra.conjugationQuotientMap`: the quotient morphism
  $`\chi_H : H \longrightarrow \operatorname{Conj}_H`.
* {forward}`TauCeti.HopfAlgebra.conjugationCoact_conjugationQuotientMap`: $`\chi_H` is conjugation
  invariant.
* {forward}`TauCeti.HopfAlgebra.existsUnique_conjugationQuotientMap_comp_eq`: the affine-target
  universal property of $`\chi_H`.
* {forward}`TauCeti.HopfAlgebra.surjective_conjugationQuotientMap`: $`\chi_H` is surjective for
  linearly reductive $`H`.

## References

* R. Steinberg, _Regular elements of semisimple algebraic groups_, Publ. Math. IHÉS *25* (1965),
  §6.
* G. Böckle, M. Harris, C. Khare, J. A. Thorne, arXiv:1609.03491v2, §3 (the paragraph before
  Proposition 3.2, and Proposition 3.2).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

universe u v

variable (R : Type*) (H : Type u) [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

/-- The *conjugation quotient* $`\operatorname{Conj}_H = H /\!/ H = \operatorname{Spec} O(H)^H` of
an affine group {lean}`H`: the affine quotient of {lean}`H` by its conjugation action on itself. -/
noncomputable abbrev conjugationQuotient : Scheme.{u} :=
  letI := conjugationComoduleAlgebra (R := R) (H := H)
  ComoduleAlgebra.AffineQuotient.quotient R H H

/-- The quotient morphism $`\chi_H : H \longrightarrow \operatorname{Conj}_H` of the conjugation
action, induced by the inclusion of the conjugation-invariant functions. -/
noncomputable def conjugationQuotientMap : Spec (CommRingCat.of H) ⟶ conjugationQuotient R H :=
  letI := conjugationComoduleAlgebra (R := R) (H := H)
  ComoduleAlgebra.AffineQuotient.projection R H H

/-- The quotient morphism $`\chi_H` is the affine-quotient morphism of the conjugation action. -/
theorem conjugationQuotientMap_def :
    conjugationQuotientMap R H =
      letI := conjugationComoduleAlgebra (R := R) (H := H)
      ComoduleAlgebra.AffineQuotient.projection R H H :=
  (rfl)

/-- The coordinate ring of $`\operatorname{Conj}_H` is the ring of conjugation-invariant functions.
-/
theorem conjugationQuotient_eq :
    conjugationQuotient R H = Spec (CommRingCat.of (conjugationInvariants R H)) := by
  rw [conjugationInvariants_def]

/-- *The quotient morphism $`\chi_H` is conjugation invariant*: composing it with the conjugation
action $`\operatorname{Spec} (H \otimes_{R} H) \longrightarrow H` or with the projection
$`\operatorname{Spec} (H \otimes_{R} H) \longrightarrow H` gives the same morphism. -/
@[reassoc]
theorem conjugationCoact_conjugationQuotientMap :
    Spec.map (CommRingCat.ofHom (conjugationCoactAlgHom R H).toRingHom) ≫
        conjugationQuotientMap R H =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : H →+* H ⊗[R] H)) ≫
        conjugationQuotientMap R H := by
  let := conjugationComoduleAlgebra (R := R) (H := H)
  rw [conjugationQuotientMap_def, ← conjugationComoduleAlgebra_coactAlgHom]
  exact ComoduleAlgebra.AffineQuotient.act_projection R H H

variable {R H}

/-- *$`\chi_H` is a categorical quotient in affine schemes*: every conjugation-invariant morphism
from {lean}`H` to an affine scheme factors uniquely through $`\chi_H`. -/
theorem existsUnique_conjugationQuotientMap_comp_eq {Y : Scheme.{u}} [IsAffine Y]
    (f : Spec (CommRingCat.of H) ⟶ Y)
    (hf : Spec.map (CommRingCat.ofHom (conjugationCoactAlgHom R H).toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : H →+* H ⊗[R] H)) ≫ f) :
    ∃! g : conjugationQuotient R H ⟶ Y, conjugationQuotientMap R H ≫ g = f := by
  let := conjugationComoduleAlgebra (R := R) (H := H)
  rw [conjugationQuotientMap_def]
  rw [← conjugationComoduleAlgebra_coactAlgHom] at hf
  exact ComoduleAlgebra.AffineQuotient.existsUnique_desc f hf

/-- *The conjugacy quotient map of a linearly reductive group is surjective*: for {lean}`H` linearly
reductive over a field {lean}`k`, every point of $`\operatorname{Conj}_H` lifts along
$`\chi_H : H \longrightarrow \operatorname{Conj}_H`. -/
theorem surjective_conjugationQuotientMap {k : Type v} [Field k] [_root_.HopfAlgebra k H]
    (hH : Coalgebra.IsLinearlyReductive.{v, u, v} k H) :
    Surjective (conjugationQuotientMap k H) := by
  let := conjugationComoduleAlgebra (R := k) (H := H)
  rw [conjugationQuotientMap_def]
  exact ComoduleAlgebra.AffineQuotient.surjective_projection_of_isLinearlyReductive hH

end TauCeti.HopfAlgebra
