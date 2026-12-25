/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.DedekindDomain.PID

import TauCeti.NumberTheory.ClassGroup.Equiv
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import scripts.DocRoles

set_option doc.verso true

/-!
# Transport of class groups and class numbers along isomorphisms

An isomorphism of fields $`e : K \simeq_{+*} L` restricts to an isomorphism
{name}`NumberField.RingOfIntegers.mapRingEquiv` $`e : \mathcal{O} K \simeq_{+*} \mathcal{O} L`
of the rings of integers, and a ring isomorphism of domains induces an isomorphism of ideal class
groups, {name}`ClassGroup.mulEquiv`.
This file composes the two into the class-group isomorphism {forward}`RingEquiv.classGroupEquiv`
$`e` attached to an isomorphism of fields, and records that the construction is functorial and acts
on ideal classes by pushing ideals forward. A $`\mathbb{Q}`-algebra isomorphism
$`e : K \simeq_{\mathbb{Q}\text{-alg}} L` is used through its underlying ring isomorphism
{name}`AlgEquiv.toRingEquiv` of $`e`.

Consequently the class number of a number field is an isomorphism invariant, and it can be computed
from any ring isomorphic to the ring of integers, such as an explicit integral model:
$`\operatorname{Nat.card}(\operatorname{ClassGroup}(R)) = \operatorname{classNumber}(K)` for every
ring isomorphism $`R \simeq_{+*} \mathcal{O} K`.
In the same way the native Dedekind equivalences *class number one ⇔ principal ideal domain ⇔ unique
factorization domain* hold for every such model $`R`, not only for $`\mathcal{O} K` itself.

## Main definitions and results

* {forward}`RingEquiv.classGroupEquiv`: the isomorphism
  $`\operatorname{ClassGroup}(\mathcal{O} K) \simeq_{*} \operatorname{ClassGroup}(\mathcal{O} L)`
  induced by an isomorphism of fields $`K \simeq_{+*} L`.
* {forward}`RingEquiv.classGroupEquiv_mk0`: it sends the class of a nonzero ideal $`I` to the class
  of the image of $`I` under
  {name}`NumberField.RingOfIntegers.mapRingEquiv` $`e`.
* {forward}`RingEquiv.classGroupEquiv_refl`, {forward}`RingEquiv.classGroupEquiv_symm`,
  {forward}`RingEquiv.classGroupEquiv_trans`: functoriality, including inverses.
* {forward}`TauCeti.classGroupAction` applied to $`G` and $`K`: for a group $`G` acting on $`K` by
  ring automorphisms, such as a Galois group $`K \simeq_{F\text{-alg}} K`, the induced action a
  monoid homomorphism from $`G` to
  $`\operatorname{MulAut}(\operatorname{ClassGroup}(\mathcal{O} K))`, with
  {forward}`TauCeti.classGroupAction_mk0`: $`g` sends the class of $`I` to the class of its image
  under $`g`. By {forward}`TauCeti.classGroupAction_eq_mulEquiv` it acts through the ring
  automorphism of $`\mathcal{O} K` it induces, and by {forward}`TauCeti.classGroupAction_congr` it
  depends only on how $`g` acts on $`K`.
* {forward}`RingEquiv.classNumber_eq`: isomorphic number fields have equal class numbers.
* {forward}`RingEquiv.natCard_classGroup_eq_classNumber`: a ring isomorphic to $`\mathcal{O} K` has
  $`\operatorname{classNumber}(K)` ideal classes.
* {forward}`NumberField.classNumber_eq_one_iff_uniqueFactorizationMonoid`:
  $`\operatorname{classNumber}(K) = 1` exactly when $`\mathcal{O} K` is a unique factorization
  domain.
* {forward}`RingEquiv.classNumber_eq_one_iff_isPrincipalIdealRing`,
  {forward}`RingEquiv.classNumber_eq_one_iff_uniqueFactorizationMonoid`: for a ring
  $`R \simeq_{+*} \mathcal{O} K`, $`\operatorname{classNumber}(K) = 1` exactly when $`R` is a
  principal ideal domain, respectively a unique factorization domain.

## Source note

The construction of {forward}`RingEquiv.classGroupEquiv` as {name}`ClassGroup.mulEquiv` of
{name}`NumberField.RingOfIntegers.mapRingEquiv` $`e`, and the deduction of
{forward}`RingEquiv.classNumber_eq` from it, follow the earlier Tau Ceti formalization in [TauCeti
PR #19781](https://github.com/TauCetiProject/TauCeti/pull/19781) by @aisathome-agent (feat:
isomorphic number fields have the same class number).
-/

public section

open NumberField
open scoped nonZeroDivisors

namespace RingEquiv

variable {K L M : Type*} [Field K] [Field L] [Field M]

/-- The isomorphism of ideal class groups of the rings of integers induced by an isomorphism of
fields {lean}`e : K ≃+* L`. -/
noncomputable def classGroupEquiv (e : K ≃+* L) : ClassGroup (𝓞 K) ≃* ClassGroup (𝓞 L) :=
  ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e)

/-- The class-group isomorphism of {lean}`e` is the one induced by the restriction of {lean}`e` to
the rings of integers. This gives access to the general {name}`ClassGroup.mulEquiv` API. -/
theorem classGroupEquiv_def (e : K ≃+* L) :
    e.classGroupEquiv = ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e) := by
  unfold classGroupEquiv
  rfl

/-- The class-group isomorphism of {lean}`e` sends the class of a nonzero ideal {lean}`I` of
{lean}`𝓞 K` to the class of its image {name}`Ideal.map` of $`I` along
{name}`NumberField.RingOfIntegers.mapRingEquiv` $`e` in {lean}`𝓞 L`. -/
@[simp]
theorem classGroupEquiv_mk0 [IsDedekindDomain (𝓞 K)] [IsDedekindDomain (𝓞 L)] (e : K ≃+* L)
    (I : (Ideal (𝓞 K))⁰) :
    e.classGroupEquiv (ClassGroup.mk0 I) =
      ClassGroup.mk0 ⟨I.val.map (RingOfIntegers.mapRingEquiv e : 𝓞 K →+* 𝓞 L),
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.mapRingEquiv e).injective).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp I.property)⟩ := by
  rw [classGroupEquiv_def]
  exact ClassGroup.mulEquiv_mk0 _ I

/-- The identity isomorphism of a field induces the identity of its class group. -/
@[simp]
theorem classGroupEquiv_refl : (RingEquiv.refl K).classGroupEquiv = MulEquiv.refl _ := by
  rw [classGroupEquiv_def, RingOfIntegers.mapRingEquiv_refl, ClassGroup.mulEquiv_refl]

/-- The inverse of the class-group isomorphism of {lean}`e` is the class-group isomorphism of
{lean}`e.symm`. -/
@[simp]
theorem classGroupEquiv_symm (e : K ≃+* L) : e.classGroupEquiv.symm = e.symm.classGroupEquiv := by
  rw [classGroupEquiv_def, classGroupEquiv_def, ClassGroup.mulEquiv_symm,
    RingOfIntegers.mapRingEquiv_symm]

/-- The class-group isomorphism of a composite of isomorphisms of fields is the composite of
their class-group isomorphisms. -/
@[simp]
theorem classGroupEquiv_trans (e : K ≃+* L) (e' : L ≃+* M) :
    (e.trans e').classGroupEquiv = e.classGroupEquiv.trans e'.classGroupEquiv := by
  rw [classGroupEquiv_def, classGroupEquiv_def, classGroupEquiv_def,
    RingOfIntegers.mapRingEquiv_trans, ClassGroup.mulEquiv_trans]

end RingEquiv

namespace TauCeti

variable (G : Type*) [Group G] (K : Type*) [Field K] [MulSemiringAction G K]

/-- The action on the ideal class group of {lean}`𝓞 K` of a group {lean}`G` acting on the field
{lean}`K` by ring automorphisms: $`g` acts by the class-group automorphism induced by the
restriction of $`g` to {lean}`𝓞 K`, so that $`g [I] = [g I]`. For a Galois group
$`G = K \simeq_{F\text{-alg}} K` this is the Galois action on ideal classes. -/
noncomputable def classGroupAction : G →* MulAut (ClassGroup (𝓞 K)) :=
  ClassGroup.mulEquivHom.comp (MulSemiringAction.toRingAut G (𝓞 K))

variable {G K} in
/-- The element {lean}`g` acts on ideal classes through the class-group isomorphism of the ring
automorphism of {lean}`K` by which it acts. -/
theorem classGroupAction_apply (g : G) :
    classGroupAction G K g = (MulSemiringAction.toRingEquiv G K g).classGroupEquiv := by
  rw [RingEquiv.classGroupEquiv_def, classGroupAction, MonoidHom.comp_apply,
    ClassGroup.mulEquivHom_apply]
  exact congrArg _ <| RingEquiv.ext fun _ ↦ RingOfIntegers.ext rfl

variable {G K} in
/-- The element {lean}`g` acts on ideal classes through the class-group isomorphism of the ring
automorphism of {lean}`𝓞 K` by which it acts. -/
theorem classGroupAction_eq_mulEquiv (g : G) :
    classGroupAction G K g = ClassGroup.mulEquiv (MulSemiringAction.toRingEquiv G (𝓞 K) g) := by
  rw [classGroupAction, MonoidHom.comp_apply, ClassGroup.mulEquivHom_apply,
    MulSemiringAction.toRingAut_apply]

variable {G K} in
/-- Elements of two groups acting on {lean}`K` by the same ring automorphism act on ideal classes in
the same way. -/
theorem classGroupAction_congr {G' : Type*} [Group G'] [MulSemiringAction G' K] {g : G} {g' : G'}
    (h : ∀ x : K, g • x = g' • x) : classGroupAction G K g = classGroupAction G' K g' := by
  rw [classGroupAction_apply, classGroupAction_apply]
  exact congrArg _ <| RingEquiv.ext h

variable {G K} in
/-- The element {lean}`g` sends the class of a nonzero ideal {lean}`I` of {lean}`𝓞 K` to the class
of its image under {lean}`g`. -/
@[simp]
theorem classGroupAction_mk0 [NumberField K] (g : G) (I : (Ideal (𝓞 K))⁰) :
    classGroupAction G K g (ClassGroup.mk0 I) =
      ClassGroup.mk0 ⟨I.val.map
          (RingOfIntegers.mapRingEquiv (MulSemiringAction.toRingEquiv G K g) : 𝓞 K →+* 𝓞 K),
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective (RingEquiv.injective _)).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp I.property)⟩ := by
  rw [classGroupAction_apply, RingEquiv.classGroupEquiv_mk0]

end TauCeti

namespace RingEquiv

variable {K L M : Type*} [Field K] [Field L] [Field M]

/-- *The class number is an isomorphism invariant.* Isomorphic number fields have equal class
numbers. -/
theorem classNumber_eq [NumberField K] [NumberField L] (e : K ≃+* L) :
    classNumber K = classNumber L :=
  Fintype.card_congr e.classGroupEquiv.toEquiv

/-- A ring {lean}`R` isomorphic to the ring of integers of a number field {lean}`K` has exactly
{lean}`classNumber K` ideal classes. This identifies the class number of {lean}`K` with that of an
explicit model of {lean}`𝓞 K`. -/
theorem natCard_classGroup_eq_classNumber {R : Type*} [CommRing R] [IsDomain R] [NumberField K]
    (f : R ≃+* 𝓞 K) : Nat.card (ClassGroup R) = classNumber K :=
  (Nat.card_congr (ClassGroup.mulEquiv f).toEquiv).trans Nat.card_eq_fintype_card

/-- *Class number one for a model of the ring of integers.* For a ring {lean}`R` isomorphic to the
ring of integers of {lean}`K`, the class number of {lean}`K` is $`1` exactly when {lean}`R` is a
principal ideal ring. -/
theorem classNumber_eq_one_iff_isPrincipalIdealRing {R : Type*} [CommRing R] [NumberField K]
    (f : R ≃+* 𝓞 K) : classNumber K = 1 ↔ IsPrincipalIdealRing R :=
  classNumber_eq_one_iff.trans
    ⟨fun _ ↦ .of_surjective f.symm.toRingHom f.symm.surjective,
      fun _ ↦ .of_surjective f.toRingHom f.surjective⟩

end RingEquiv

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- *Class number one is unique factorization.* The class number of a number field {lean}`K` is $`1`
exactly when {lean}`𝓞 K` is a unique factorization domain: a principal ideal domain has unique
factorization, and a Dedekind domain with unique factorization is a principal ideal domain. -/
theorem classNumber_eq_one_iff_uniqueFactorizationMonoid :
    classNumber K = 1 ↔ UniqueFactorizationMonoid (𝓞 K) :=
  classNumber_eq_one_iff.trans
    ⟨fun _ ↦ inferInstance,
      fun _ ↦ IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid (𝓞 K)⟩

end NumberField

namespace RingEquiv

variable {K : Type*} [Field K] [NumberField K]

/-- *Unique factorization in a model of the ring of integers.* For a ring {lean}`R` isomorphic to
the ring of integers of {lean}`K`, the class number of {lean}`K` is $`1` exactly when {lean}`R` is a
unique factorization domain. -/
theorem classNumber_eq_one_iff_uniqueFactorizationMonoid {R : Type*} [CommRing R]
    (f : R ≃+* 𝓞 K) : classNumber K = 1 ↔ UniqueFactorizationMonoid R :=
  NumberField.classNumber_eq_one_iff_uniqueFactorizationMonoid.trans
    (f.toMulEquiv.uniqueFactorizationMonoid_iff).symm

end RingEquiv
