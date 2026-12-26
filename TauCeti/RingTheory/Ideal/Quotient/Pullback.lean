/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.RingTheory.LocalRing.Pullback
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# When is the quotient square of a ring map cartesian?

Let $`f \colon A \to B` be a ring map, and let $`I` and $`J` be two-sided ideals of $`A` and $`B`
with $`I \le f^{-1}(J)`, for instance $`J = \operatorname{map}(f, I)` when the rings are
commutative. The square

```
  A  ──f──▶  B
  │          │
  ▼          ▼
 A/I ─────▶ B/J
```

commutes, so $`a \mapsto (f a, [a])` is a ring map {forward}`RingHom.toQuotientPullback` applied to
$`f`, $`J` and hIJ from $`A` to the fibre product $`B \times_{B/J} A/I`, realised as Mathlib's
{name}`RingHom.pullback`, the carrier of {name}`CommRingCat.pullbackCone`. No finiteness,
injectivity or Noetherian hypothesis is needed to define it. This file computes its kernel and
characterises when it is surjective.

* Its kernel is $`\ker f \sqcap I`.
* It is surjective exactly when $`J \subseteq f '' I`. Since
  $`f(I) \subseteq \operatorname{map}(f, I) \subseteq J` always holds, this says that
  $`J = \operatorname{map}(f, I)` and that the image of $`I` is already an ideal of $`B`.

Hence, for commutative rings, the square is cartesian in {name}`CommRingCat` exactly when both
conditions hold ({forward}`RingHom.isPullback_quotient_iff`). The two conditions are independent.
For {lean}`ℤ →+* ZMod 2` with $`I = 2\mathbb{Z}` and $`J = 0`, the image of $`I` is the ideal $`J`,
but $`2` and $`0` have the same image. For the diagonal {lean}`ZMod 2 →+* ZMod 2 × ZMod 2` with
$`I = \top` and $`J = \top`, the map is injective, but $`J` is not the diagonal $`f '' I`.

The main instance is a subring $`S` of $`B` together with an ideal $`C` of $`B` contained in $`S`,
such as the conductor of $`S` in $`B`. Then $`S` is the fibre product of $`B` and $`S/(C \cap S)`
over $`B/C` ({forward}`Subring.isPullback_quotient_comap_subtype`). These are the squares along
which $`\operatorname{Spec} B` is pinched to $`\operatorname{Spec} S`.

## Main definitions

* {forward}`RingHom.toQuotientPullback` applied to $`f`, $`J` and hIJ: the comparison map a ring
  homomorphism from $`A` to $`B \times_{B/J} A/I`.
* {forward}`RingHom.quotientPullbackEquiv`: the comparison as a ring isomorphism, when
  $`\ker f \sqcap I = \bot` and $`J \subseteq f '' I`.

## Main results

* {forward}`RingHom.ker_toQuotientPullback`: the kernel of the comparison is $`\ker f \sqcap I`.
* {forward}`RingHom.toQuotientPullback_surjective_iff`: the comparison is surjective exactly when
  $`J \subseteq f '' I`.
* {forward}`RingHom.toQuotientPullback_bijective_iff`: the comparison is bijective exactly when
  $`\ker f \sqcap I = \bot` and $`J \subseteq f '' I`.
* {forward}`RingHom.isPullback_quotient_iff`: the quotient square is a pullback square in
  {name}`CommRingCat` exactly when $`\ker f \sqcap I = \bot` and $`J \subseteq f '' I`.
* {forward}`Subring.isPullback_quotient_comap_subtype`: for an ideal $`C` of $`B` contained in a
  subring $`S`, the square $`S \to B`, $`S/(C \cap S) \to B/C` is a pullback square.

## References

* D. Ferrand, _Conducteur, descente et pincement_, Bull. Soc. Math. France 131 (2003),
  553–585, §1.1 and Lemme 1.3.
-/

public section

open CategoryTheory Limits

namespace RingHom

variable {A B : Type*} [Ring A] [Ring B] (f : A →+* B) {I : Ideal A} (J : Ideal B)
  [I.IsTwoSided] [J.IsTwoSided] (hIJ : I ≤ J.comap f)

/-- The comparison map $`a \mapsto (f a, [a])` from {lean}`A` to the fibre product
$`B \times_{B/J} A/I` of the quotient square of {lean}`f` along ideals {lean}`I` and {lean}`J` with
{lean}`I ≤ J.comap f`: the {name}`RingHom.pullbackLift` of {lean}`f` and the quotient map from $`A`
to $`A/I`. -/
def toQuotientPullback :
    A →+* (Ideal.Quotient.mk J).pullback (Ideal.quotientMap J f hIJ) :=
  (Ideal.Quotient.mk J).pullbackLift (Ideal.quotientMap J f hIJ) f (Ideal.Quotient.mk I)
    (RingHom.ext fun _ ↦ by simp)

@[simp]
theorem coe_toQuotientPullback_apply (a : A) :
    (f.toQuotientPullback J hIJ a : B × A ⧸ I) = (f a, Ideal.Quotient.mk I a) :=
  coe_pullbackLift_apply _ _ _ a

/-- The {lean}`B`-coordinate of the comparison map is {lean}`f`. -/
@[simp]
theorem pullbackFst_comp_toQuotientPullback :
    (pullbackFst _ _).comp (f.toQuotientPullback J hIJ) = f :=
  pullbackFst_comp_pullbackLift _ _ _

/-- The $`A/I`-coordinate of the comparison map is the quotient map. -/
@[simp]
theorem pullbackSnd_comp_toQuotientPullback :
    (pullbackSnd _ _).comp (f.toQuotientPullback J hIJ) = Ideal.Quotient.mk I :=
  pullbackSnd_comp_pullbackLift _ _ _

/-- The comparison map is the only ring map to the fibre product whose coordinates are {lean}`f` and
the quotient map. -/
theorem eq_toQuotientPullback
    {g : A →+* (Ideal.Quotient.mk J).pullback (Ideal.quotientMap J f hIJ)}
    (h₁ : (pullbackFst _ _).comp g = f) (h₂ : (pullbackSnd _ _).comp g = Ideal.Quotient.mk I) :
    g = f.toQuotientPullback J hIJ :=
  eq_pullbackLift _ h₁ h₂

/-- The kernel of the comparison map is {lean}`ker f ⊓ I`. -/
@[simp]
theorem ker_toQuotientPullback : ker (f.toQuotientPullback J hIJ) = ker f ⊓ I := by
  ext a
  simp [mem_ker, Subtype.ext_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- The comparison map is injective exactly when {lean}`ker f ⊓ I = ⊥`. -/
theorem toQuotientPullback_injective_iff :
    Function.Injective (f.toQuotientPullback J hIJ) ↔ ker f ⊓ I = ⊥ := by
  rw [injective_iff_ker_eq_bot, ker_toQuotientPullback]

/-- The comparison map is surjective exactly when every element of {lean}`J` is the image of an
element of {lean}`I`. -/
theorem toQuotientPullback_surjective_iff :
    Function.Surjective (f.toQuotientPullback J hIJ) ↔ (J : Set B) ⊆ f '' I := by
  refine ⟨fun h b hb ↦ ?_, fun h ⟨⟨b, x⟩, hx⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h ⟨(b, 0), by simpa [Ideal.Quotient.eq_zero_iff_mem] using hb⟩
    simp only [Subtype.ext_iff, coe_toQuotientPullback_apply, Prod.ext_iff,
      Ideal.Quotient.eq_zero_iff_mem] at ha
    exact ⟨a, ha.2, ha.1⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨i, hi, hfi⟩ := h <| Ideal.Quotient.eq.mp <| by simpa using hx
    refine ⟨a + i, Subtype.ext <| Prod.ext ?_ ?_⟩
    · simp [hfi]
    · simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hi

/-- The comparison map is bijective exactly when {lean}`ker f ⊓ I = ⊥` and every element of
{lean}`J` is the image of an element of {lean}`I`. -/
theorem toQuotientPullback_bijective_iff :
    Function.Bijective (f.toQuotientPullback J hIJ) ↔ ker f ⊓ I = ⊥ ∧ (J : Set B) ⊆ f '' I := by
  rw [Function.Bijective, toQuotientPullback_injective_iff, toQuotientPullback_surjective_iff]

/-- When {lean}`ker f ⊓ I = ⊥` and every element of {lean}`J` is the image of an element of
{lean}`I`, the comparison map identifies {lean}`A` with the fibre product $`B \times_{B/J} A/I`. -/
noncomputable def quotientPullbackEquiv (hker : ker f ⊓ I = ⊥) (him : (J : Set B) ⊆ f '' I) :
    A ≃+* (Ideal.Quotient.mk J).pullback (Ideal.quotientMap J f hIJ) :=
  .ofBijective (f.toQuotientPullback J hIJ) <|
    (toQuotientPullback_bijective_iff f J hIJ).mpr ⟨hker, him⟩

variable {f J hIJ}

@[simp]
theorem coe_quotientPullbackEquiv (hker : ker f ⊓ I = ⊥) (him : (J : Set B) ⊆ f '' I) :
    ⇑(f.quotientPullbackEquiv J hIJ hker him) = f.toQuotientPullback J hIJ :=
  (rfl)

/-- The image under {lean}`f` of the preimage of a point of the fibre product is its
{lean}`B`-coordinate. -/
@[simp]
theorem apply_quotientPullbackEquiv_symm (hker : ker f ⊓ I = ⊥) (him : (J : Set B) ⊆ f '' I)
    (x : (Ideal.Quotient.mk J).pullback (Ideal.quotientMap J f hIJ)) :
    f ((f.quotientPullbackEquiv J hIJ hker him).symm x) = (x : B × A ⧸ I).1 := by
  obtain ⟨a, rfl⟩ := (f.quotientPullbackEquiv J hIJ hker him).surjective x
  rw [RingEquiv.symm_apply_apply]
  simp

/-- The class modulo {lean}`I` of the preimage of a point of the fibre product is its
$`A/I`-coordinate. -/
@[simp]
theorem mk_quotientPullbackEquiv_symm (hker : ker f ⊓ I = ⊥) (him : (J : Set B) ⊆ f '' I)
    (x : (Ideal.Quotient.mk J).pullback (Ideal.quotientMap J f hIJ)) :
    Ideal.Quotient.mk I ((f.quotientPullbackEquiv J hIJ hker him).symm x) = (x : B × A ⧸ I).2 := by
  obtain ⟨a, rfl⟩ := (f.quotientPullbackEquiv J hIJ hker him).surjective x
  rw [RingEquiv.symm_apply_apply]
  simp

end RingHom

universe u

namespace RingHom

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {I : Ideal A} (J : Ideal B)
  (hIJ : I ≤ J.comap f)

/-- The quotient square of {lean}`f` along ideals {lean}`I` and {lean}`J` with {lean}`I ≤ J.comap f`
is a pullback square in {name}`CommRingCat` exactly when {lean}`ker f ⊓ I = ⊥` and every element of
{lean}`J` is the image of an element of {lean}`I`. -/
theorem isPullback_quotient_iff :
    IsPullback (CommRingCat.ofHom f) (CommRingCat.ofHom (Ideal.Quotient.mk I))
        (CommRingCat.ofHom (Ideal.Quotient.mk J)) (CommRingCat.ofHom (Ideal.quotientMap J f hIJ)) ↔
      ker f ⊓ I = ⊥ ∧ (J : Set B) ⊆ f '' I := by
  have hsq : CommSq (CommRingCat.ofHom f) (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom (Ideal.Quotient.mk J)) (CommRingCat.ofHom (Ideal.quotientMap J f hIJ)) :=
    ⟨by ext; simp⟩
  have hlift : (CommRingCat.pullbackConeIsLimit _ _).lift hsq.cone =
      CommRingCat.ofHom (f.toQuotientPullback J hIJ) :=
    PullbackCone.IsLimit.hom_ext (CommRingCat.pullbackConeIsLimit _ _)
      (by simpa using CommRingCat.hom_ext (pullbackFst_comp_toQuotientPullback f J hIJ).symm)
      (by simpa using CommRingCat.hom_ext (pullbackSnd_comp_toQuotientPullback f J hIJ).symm)
  refine (⟨fun h ↦ h.isLimit', fun h ↦ ⟨hsq, h⟩⟩ : _ ↔ Nonempty (IsLimit hsq.cone)).trans ?_
  rw [(CommRingCat.pullbackConeIsLimit _ _).nonempty_isLimit_iff_isIso_lift, hlift]
  exact (ConcreteCategory.isIso_iff_bijective _).trans (toQuotientPullback_bijective_iff f J hIJ)

end RingHom

namespace Subring

variable {B : Type u} [CommRing B] {S : Subring B} {C : Ideal B}

/-- For an ideal {lean}`C` of {lean}`B` contained in a subring {lean}`S`, the square formed by the
inclusion $`S \to B` and the quotient maps $`S \to S/(C \cap S)` and $`B \to B/C` is a pullback
square of commutative rings: {lean}`S` is the fibre product $`B \times_{B/C} S/(C \cap S)`. -/
theorem isPullback_quotient_comap_subtype (hC : (C : Set B) ⊆ S) :
    IsPullback (CommRingCat.ofHom S.subtype)
      (CommRingCat.ofHom (Ideal.Quotient.mk (C.comap S.subtype)))
      (CommRingCat.ofHom (Ideal.Quotient.mk C))
      (CommRingCat.ofHom (Ideal.quotientMap C S.subtype le_rfl)) := by
  refine (RingHom.isPullback_quotient_iff _ _ _).mpr ⟨?_, fun c hc ↦ ⟨⟨c, hC hc⟩, hc, rfl⟩⟩
  rw [(RingHom.injective_iff_ker_eq_bot _).mp S.subtype_injective, bot_inf_eq]

end Subring
