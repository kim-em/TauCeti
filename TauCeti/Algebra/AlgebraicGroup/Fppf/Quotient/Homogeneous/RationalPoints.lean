/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Map
public import TauCeti.AlgebraicGeometry.Sites.FppfAlgClosed
import TauCeti.CategoryTheory.Sites.LocallyBijective
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational points of homogeneous quotients over an algebraically closed field

Let $`G` be an affine group over an algebraically closed field $`k` and $`N` a closed subgroup.
The fppf homogeneous quotient $`G/N` is the sheafification of the presheaf of left cosets
$`A \mapsto G(A)/N(A)`, so in general its $`A`-points are not cosets. Over $`k` itself they are:
sheafification never identifies distinct cosets
({name}`CommHopfAlgCat.fppfHomogeneousQuotientProjection_app_eq_iff`), and every fppf covering of
$`\operatorname{Spec} k` splits, so every section over $`k` already comes from a coset. Thus

```
(G/N)(k) = G(k)/N(k).
```

No finiteness, reducedness, smoothness or normality is assumed of $`G` or $`N`. The comparison is
compatible with the quotient projection from $`G` and with the projections
$`G/P \longrightarrow G/Q` induced by inclusions $`P \subseteq Q` of closed subgroups. It also
intertwines the actual sheaf translation by $`k`-points with the usual left action on cosets; this
is not an internal action morphism of sheaves.

In particular every $`k`-point of $`G/N` lifts to a $`k`-point of $`G`.

## Main declarations

* {forward}`CommHopfAlgCat.fppfHomogeneousQuotientRationalPointsEquiv`: the bijection
  $`G(k)/N(k) \simeq (G/N)(k)`.
* {forward}`CommHopfAlgCat.fppfHomogeneousQuotientProjection_app_surjective`: rational points of
  $`G/N` lift to rational points of $`G`.
* {forward}`CommHopfAlgCat.fppfHomogeneousQuotientMap_app_rationalPointsEquiv`: the comparison
  commutes with the projections induced by inclusions of closed subgroups.
* {forward}`CommHopfAlgCat.fppfHomogeneousQuotientTranslation_hom_app_rationalPointsEquiv`: the
  comparison intertwines left translation with the usual left action on cosets.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Chapter 5, quotient sheaves of affine groups and
  their rational points.
-/

public section

open CategoryTheory Opposite

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u

noncomputable section

variable {k : Type u} [Field k] [IsAlgClosed k] (H : _root_.CommHopfAlgCat.{u} k)
variable (I : HopfIdeal k H)

/-- *Rational points of $`G/N` lift to $`G`.* Over an algebraically closed field, every
{lean}`k`-point of the fppf homogeneous quotient is the image of a {lean}`k`-point of the group. -/
theorem fppfHomogeneousQuotientProjection_app_surjective :
    Function.Surjective
      ((fppfHomogeneousQuotientProjection H I).app (op (op (CommAlgCat.of k k)))) :=
  Presheaf.surjective_app_of_isLocallySurjective _ _
    (CommAlgCat.eq_top_of_mem_fppfTopology_of_isAlgClosed k)

/-- *Rational points of a homogeneous quotient.* Over an algebraically closed field {lean}`k`, the
{lean}`k`-points of the fppf homogeneous quotient $`G/N` are the left cosets $`G(k)/N(k)`. -/
def fppfHomogeneousQuotientRationalPointsEquiv :
    HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k) ⧸
        quotientPointsSubgroup H I (CommAlgCat.of k k) ≃
      (fppfHomogeneousQuotient H I).obj.obj (op (op (CommAlgCat.of k k))) :=
  Equiv.ofBijective
    (Quotient.lift
      (fun g ↦ (fppfHomogeneousQuotientProjection H I).app (op (op (CommAlgCat.of k k)))
        (ULift.up g))
      fun g g' h ↦ (fppfHomogeneousQuotientProjection_app_eq_iff H I
        (op (op (CommAlgCat.of k k))) g g').mpr (QuotientGroup.leftRel_apply.mp h))
    ⟨fun q q' ↦ Quotient.inductionOn₂ q q' fun g g' h ↦
      QuotientGroup.eq.mpr ((fppfHomogeneousQuotientProjection_app_eq_iff H I
        (op (op (CommAlgCat.of k k))) g g').mp h),
     fun x ↦ by
      obtain ⟨⟨g⟩, rfl⟩ := fppfHomogeneousQuotientProjection_app_surjective H I x
      exact ⟨QuotientGroup.mk g, rfl⟩⟩

/-- The identification of rational points sends the coset of {lean}`g` to the image of {lean}`g`
under the quotient projection $`G \longrightarrow G/N`. -/
@[simp]
theorem fppfHomogeneousQuotientRationalPointsEquiv_mk
    (g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k)) :
    fppfHomogeneousQuotientRationalPointsEquiv H I (QuotientGroup.mk g) =
      (fppfHomogeneousQuotientProjection H I).app (op (op (CommAlgCat.of k k))) (ULift.up g) :=
  (rfl)

/-- The inverse identification sends the image of {lean}`g` under the quotient projection to the
coset of {lean}`g`. -/
theorem fppfHomogeneousQuotientRationalPointsEquiv_symm_projection_app
    (g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k)) :
    (fppfHomogeneousQuotientRationalPointsEquiv H I).symm
        ((fppfHomogeneousQuotientProjection H I).app (op (op (CommAlgCat.of k k)))
          (ULift.up g)) =
      QuotientGroup.mk g := by
  rw [Equiv.symm_apply_eq, fppfHomogeneousQuotientRationalPointsEquiv_mk]

/-- *Compatibility with subgroup projections.* For closed subgroups $`P \subseteq Q`, defined by
{lean}`I` and {lean}`J` with $`J \le I`, the projection $`G/P \longrightarrow G/Q` on
{lean}`k`-points is the map of coset spaces $`G(k)/P(k) \to G(k)/Q(k)`. -/
theorem fppfHomogeneousQuotientMap_app_rationalPointsEquiv {J : HopfIdeal k H} (hJI : J ≤ I)
    (q : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k) ⧸
      quotientPointsSubgroup H I (CommAlgCat.of k k)) :
    (fppfHomogeneousQuotientMap H hJI).hom.app (op (op (CommAlgCat.of k k)))
        (fppfHomogeneousQuotientRationalPointsEquiv H I q) =
      fppfHomogeneousQuotientRationalPointsEquiv H J
        (Subgroup.quotientMapOfLE (quotientPointsSubgroup_le_of_le H hJI _) q) := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [Subgroup.quotientMapOfLE_apply_mk, fppfHomogeneousQuotientRationalPointsEquiv_mk,
      fppfHomogeneousQuotientRationalPointsEquiv_mk,
      ← fppfHomogeneousQuotientProjection_comp_map H hJI, NatTrans.comp_app,
      ConcreteCategory.comp_apply]

/-- Over an algebraically closed field, the rational-point/coset comparison intertwines
left translation on the fppf quotient with the usual left action on cosets. -/
theorem fppfHomogeneousQuotientTranslation_hom_app_rationalPointsEquiv
    (g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k))
    (q : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k) ⧸
      quotientPointsSubgroup H I (CommAlgCat.of k k)) :
    (fppfHomogeneousQuotientTranslation H I g).hom.hom.app (op (op (CommAlgCat.of k k)))
        (fppfHomogeneousQuotientRationalPointsEquiv H I q) =
      fppfHomogeneousQuotientRationalPointsEquiv H I (g • q) := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    rw [fppfHomogeneousQuotientRationalPointsEquiv_mk,
      fppfHomogeneousQuotientTranslation_hom_app_projection,
      MulAction.Quotient.smul_mk, smul_eq_mul,
      fppfHomogeneousQuotientRationalPointsEquiv_mk, HopfAlgebra.extendPoint_self]

end

end CommHopfAlgCat
