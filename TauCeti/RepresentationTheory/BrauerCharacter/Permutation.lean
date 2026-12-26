/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Augmentation.BaseChange
public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
import Mathlib.GroupTheory.GroupAction.Period
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.RepresentationTheory.OfMulAction.Charpoly
import scripts.DocRoles

set_option doc.verso true

/-!
# Brauer characters of permutation modules

Let $`k` be a field containing a primitive $`m`-th root of unity,
$`\tau : \mu_m(k) \simeq_{*} \mu_m(L)`, a multiplicative isomorphism from {name}`rootsOfUnity` $`m`
$`k` to {name}`rootsOfUnity` $`m` $`L`, with $`L` a domain, and $`G` a group acting on a finite set
$`\Omega`. At an element $`g` of order prime to $`p` and dividing $`m`, the Brauer character of the
permutation module $`k[\Omega]` is the number of fixed points of $`g` on $`\Omega`
({forward}`Representation.brauerCharacter_ofMulAction`).

The characteristic polynomial of $`g` on $`k[\Omega]` is $`\prod (X^d - 1)` over the cycle lengths
$`d` of $`g` on $`\Omega` ({name}`Representation.charpoly_ofMulAction`). Each $`d` divides $`m`, so
the roots of $`X^d - 1` in $`k` are the powers of a primitive $`d`-th root of unity, and their lifts
along $`\tau` are the powers of a primitive $`d`-th root of unity of $`L`: they sum to $`0` unless
$`d = 1` ({name}`TauCeti.sum_map_rootsOfUnityLift_nthRoots_one`).

For $`\Omega = G / H` this gives the induction formula for the trivial module, the permutation
module on $`G / H` being the module induced from the trivial module of $`H`:
$`|H| \varphi(g) = \#\{x \in G \mid x^{-1} g x \in H\}`
({forward}`Representation.natCard_mul_brauerCharacter_ofMulAction`).

For nonempty $`\Omega`, the vectors in $`k[\Omega]` whose coefficients sum to zero form the
augmentation subrepresentation with trivial quotient $`k`. At a $`p`-regular element its Brauer
character is therefore that of $`k[\Omega]` less $`1`, in every characteristic
({forward}`Representation.brauerCharacter_augmentationSubrepresentation`).

The scalar extension $`K \otimes k[\Omega]` is $`K[\Omega]`
({name}`TauCeti.baseChangeOfMulActionEquiv`), so its Brauer character is that of $`K[\Omega]` by
{name}`Representation.Equiv.brauerCharacter_eq`. The characteristic polynomial of the augmentation
subrepresentation commutes with change of coefficients
({name}`TauCeti.charpoly_augmentationSubrepresentation_map`), even for empty $`\Omega` and monoid
actions. Thus for every field extension $`K` of $`k`, the scalar extension
$`K \otimes \ker(\operatorname{sum})` has the same Brauer character over $`K` as the augmentation
subrepresentation of $`K[\Omega]`
({forward}`Representation.brauerCharacter_baseChange_augmentationSubrepresentation`). Only $`K`
needs a primitive $`m`-th root of unity to apply the fixed-point formulas above.

## Main results

* {forward}`Representation.brauerCharacter_ofMulAction`: the Brauer character of a permutation
  module counts fixed points.
* {forward}`Representation.natCard_mul_brauerCharacter_ofMulAction`: the induction formula for the
  trivial module.
* {forward}`Representation.brauerCharacter_augmentationSubrepresentation`: the Brauer character of
  the augmentation subrepresentation is that of $`k[\Omega]` less $`1`.
* {forward}`Representation.brauerCharacter_baseChange_augmentationSubrepresentation`: for every
  field $`k`, which need not contain a primitive $`m`-th root of unity, the scalar extension of the
  augmentation subrepresentation of $`k[\Omega]` to $`K` has the Brauer character of the
  augmentation subrepresentation of $`K[\Omega]`.

## References

* P. Webb, _A Course in Finite Group Representation Theory_, 2016, §10.1, p. 170, and
  Proposition 10.1.3, pp. 170–171.
-/

public section

open Module Polynomial

namespace Representation

open TauCeti

section Group

variable {k L G Ω : Type*} [Field k] [CommRing L] [IsDomain L] {m : ℕ} [NeZero m]
  [Group G] [MulAction G Ω] [Finite Ω] (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)

/-- *The Brauer character of a permutation module counts fixed points.* Let {lean}`G` act on a
finite set {lean}`Ω`, and let {lean}`k` contain a primitive {lean}`m`-th root of unity. At an
element {lean}`g` of order prime to {lean}`p` and dividing {lean}`m`, the Brauer character of the
permutation module $`k[\Omega]` is the number of points of {lean}`Ω` fixed by {lean}`g`. -/
theorem brauerCharacter_ofMulAction [HasEnoughRootsOfUnity k m] {g : G}
    (hg : p.Coprime (orderOf g)) (hgm : orderOf g ∣ m) :
    (ofMulAction k G Ω).brauerCharacter p τ g = Nat.card (MulAction.fixedBy Ω g) := by
  classical
  let := Fintype.ofFinite Ω
  let π : Equiv.Perm Ω := MulAction.toPerm g
  have hπ : ⇑π = (g • ·) := funext (MulAction.toPerm_apply g)
  have hdvd {d : ℕ} (hd : d ∈ π.fullCycleType) : d ∣ m := by
    obtain ⟨x, rfl⟩ := Equiv.Perm.mem_fullCycleType_iff.1 hd
    rw [hπ, ← MulAction.period_eq_minimalPeriod]
    exact (MulAction.period_dvd_orderOf g x).trans hgm
  rw [brauerCharacter_of_coprime p τ _ hg, charpoly_ofMulAction,
    roots_multiset_prod _ (by
      simp only [Multiset.mem_map, not_exists, not_and]
      intro d hd h
      exact X_pow_sub_C_ne_zero (Equiv.Perm.pos_of_mem_fullCycleType hd) (1 : k)
        (by simpa using h)),
    Multiset.bind_map, Multiset.map_bind, Multiset.sum_bind]
  have hsum : (π.fullCycleType.map fun d ↦ ((X ^ d - 1 : k[X]).roots.map
      (rootsOfUnityLift τ)).sum) = π.fullCycleType.map fun d ↦ if d = 1 then (1 : L) else 0 :=
    Multiset.map_congr rfl fun d hd ↦ by
      have h : (X ^ d - 1 : k[X]).roots = nthRoots d 1 := by simp [nthRoots]
      rw [h, sum_map_rootsOfUnityLift_nthRoots_one τ (hdvd hd)]
  rw [hsum, Multiset.sum_map_eq_nsmul_single 1 fun d hd _ ↦ ite_eq_right hd, ite_eq_left rfl,
    nsmul_one, Equiv.Perm.count_one_fullCycleType_eq_card_filter, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp [hπ, MulAction.mem_fixedBy]

/-- *The induction formula for the trivial module.* The permutation module $`k[G / H]` is the module
induced from the trivial module of {lean}`H`, and at an element {lean}`g` of order prime to
{lean}`p` and dividing {lean}`m` its Brauer character satisfies
$`|H| \varphi(g) = \#\{x \in G \mid x^{-1} g x \in H\}`.
-/
theorem natCard_mul_brauerCharacter_ofMulAction [HasEnoughRootsOfUnity k m] (H : Subgroup G)
    [Finite (G ⧸ H)] {g : G} (hg : p.Coprime (orderOf g)) (hgm : orderOf g ∣ m) :
    Nat.card H * (ofMulAction k G (G ⧸ H)).brauerCharacter p τ g =
      Nat.card {x : G // x⁻¹ * g * x ∈ H} := by
  rw [brauerCharacter_ofMulAction p τ hg hgm, ← Nat.cast_mul, H.natCard_mul_natCard_fixedBy]

omit [IsDomain L] in
/-- *The Brauer character of the augmentation subrepresentation* of $`k[\Omega]` is the Brauer
character of $`k[\Omega]` less $`1` at every {lean}`p`-regular element: the quotient by it is the
trivial module {lean}`k`. No hypothesis on $`|\Omega|` in {lean}`k` is needed. -/
theorem brauerCharacter_augmentationSubrepresentation [Nonempty Ω] {g : G}
    (hg : p.Coprime (orderOf g)) :
    (augmentationSubrepresentation k G Ω).toRepresentation.brauerCharacter p τ g =
      (ofMulAction k G Ω).brauerCharacter p τ g - 1 := by
  have : Module.Finite k (MonoidAlgebra k Ω) := Module.Finite.of_basis (MonoidAlgebra.basis Ω k)
  rw [brauerCharacter_of_coprime p τ _ hg, brauerCharacter_of_coprime p τ _ hg,
    ← charpoly_augmentationSubrepresentation_mul_X_sub_one, ← C_1,
    roots_mul ((LinearMap.charpoly_monic _).mul (monic_X_sub_C 1)).ne_zero,
    roots_X_sub_C, Multiset.map_add, Multiset.sum_add]
  simp [rootsOfUnityLift_one]

/-- At an element of order prime to {lean}`p` and dividing {lean}`m`, the Brauer character of the
augmentation subrepresentation of $`k[\Omega]` is the number of fixed points less $`1`. -/
theorem brauerCharacter_augmentationSubrepresentation_eq_natCard_sub_one
    [HasEnoughRootsOfUnity k m] [Nonempty Ω] {g : G} (hg : p.Coprime (orderOf g))
    (hgm : orderOf g ∣ m) :
    (augmentationSubrepresentation k G Ω).toRepresentation.brauerCharacter p τ g =
      Nat.card (MulAction.fixedBy Ω g) - 1 := by
  rw [brauerCharacter_augmentationSubrepresentation p τ hg, brauerCharacter_ofMulAction p τ hg hgm]

end Group

/-- *The Brauer character of the scalar extension of the augmentation subrepresentation* of
$`k[\Omega]` to a field extension {lean}`K` of {lean}`k` is that of the augmentation
subrepresentation of $`K[\Omega]`, at every monoid element, even if {lean}`k` has no primitive
{lean}`m`-th root of unity. -/
theorem brauerCharacter_baseChange_augmentationSubrepresentation
    {k L G Ω : Type*} [Field k] [CommRing L] {m : ℕ} [NeZero m]
    [Monoid G] [MulAction G Ω] [Finite Ω] (p : ℕ) {K : Type*} [Field K] [Algebra k K]
    (τ' : rootsOfUnity m K ≃* rootsOfUnity m L) (g : G) :
    ((augmentationSubrepresentation k G Ω).toRepresentation.baseChange K).brauerCharacter p τ' g =
      (augmentationSubrepresentation K G Ω).toRepresentation.brauerCharacter p τ' g :=
  brauerCharacter_baseChange_eq_of_charpoly p _ K _ τ'
    (TauCeti.charpoly_augmentationSubrepresentation_map (algebraMap k K) g).symm

end Representation
