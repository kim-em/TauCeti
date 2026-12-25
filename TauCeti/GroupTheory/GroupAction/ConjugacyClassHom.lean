/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.GroupTheory.GroupAction.ConjAct
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugacy classes of homomorphisms from $`\mathbb{Z}` and into commutative groups

{name}`MonoidHom.ConjugacyClass` applied to $`G` and $`K` is the set $`\operatorname{Rep}(G, K)` of
homomorphisms $`G \to K` modulo simultaneous conjugation in $`K`. This file records two of its basic
computations.

* For a commutative target every conjugation is trivial, so the quotient map from the monoid
  homomorphisms $`G \to K` is a bijection ({forward}`MonoidHom.conjugacyClass_bijective`,
  {forward}`MonoidHom.ConjugacyClass.equivOfIsMulCommutative`).
* The group $`\mathbb{Z}` is written multiplicatively as {lean}`Multiplicative ℤ`, with generator
  {lean}`Multiplicative.ofAdd 1`. A homomorphism from it is determined by its value at that
  generator, and conjugating the homomorphism conjugates that value, so
  $`\operatorname{Rep}(\mathbb{Z}, H)` is the set of conjugacy classes of $`H`
  ({forward}`MonoidHom.ConjugacyClass.intEquivConjClasses`).

For the trivial target there is a single class, and for $`H = S_3` there are three classes of
homomorphisms from $`\mathbb{Z}`, while there are six homomorphisms: the quotient is needed to count
representations up to conjugacy.

## Main definitions

* {forward}`MonoidHom.ConjugacyClass.equivOfIsMulCommutative`: for commutative $`K`,
  $`\operatorname{Rep}(G, K)` is equivalent to the type of monoid homomorphisms from $`G` to $`K`.
* {forward}`MonoidHom.ConjugacyClass.intEquivConjClasses`:
  $`\operatorname{Rep}(\mathbb{Z}, H) \simeq \operatorname{ConjClasses}(H)`,
  $`[\rho] \mapsto [\rho(\operatorname{ofAdd}(1))]`.

## Main results

* {forward}`MonoidHom.ConjugacyClass.natCard_int_perm_fin_three`:
  $`\operatorname{Rep}(\mathbb{Z}, S_3)` has three elements.
* {forward}`MonoidHom.natCard_int_perm_fin_three`: $`\operatorname{Hom}(\mathbb{Z}, S_3)` has six
  elements.
-/

public section

namespace MonoidHom

section Commutative

variable {G K : Type*} [Monoid G] [Group K] [IsMulCommutative K]

/-- For a commutative target, two homomorphisms have the same class only if they are equal. -/
theorem conjugacyClass_injective :
    Function.Injective (conjugacyClass : (G →* K) → ConjugacyClass G K) := by
  intro ρ σ h
  obtain ⟨k, hk⟩ := conjugacyClass_eq_iff.mp h
  rw [hk]
  ext x
  simp [mul_comm' k]

/-- For a commutative target, two homomorphisms have the same class exactly when they are
equal. -/
@[simp]
theorem conjugacyClass_inj {ρ σ : G →* K} : ρ.conjugacyClass = σ.conjugacyClass ↔ ρ = σ :=
  conjugacyClass_injective.eq_iff

/-- For a commutative target, the quotient map to classes of homomorphisms is a bijection. -/
theorem conjugacyClass_bijective :
    Function.Bijective (conjugacyClass : (G →* K) → ConjugacyClass G K) :=
  ⟨conjugacyClass_injective, fun c ↦ ⟨_, ConjugacyClass.out_conjugacyClass c⟩⟩

end Commutative

section Int

variable {H : Type*} [Group H]

/-- A homomorphism from $`\mathbb{Z}` and its conjugates have conjugate values at the generator
{lean}`Multiplicative.ofAdd 1`, and conversely. -/
theorem int_conjugacyClass_eq_iff {ρ σ : Multiplicative ℤ →* H} :
    ρ.conjugacyClass = σ.conjugacyClass ↔
      IsConj (ρ (Multiplicative.ofAdd 1)) (σ (Multiplicative.ofAdd 1)) := by
  rw [conjugacyClass_eq_iff, isConj_comm, isConj_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; simp⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  refine (zpowersHom H).symm.injective ?_
  simp [hk]

end Int

section Checks

/-- $`\operatorname{Hom}(\mathbb{Z}, S_3)` has six elements, so
$`\operatorname{Rep}(\mathbb{Z}, S_3)` is a proper quotient of it. -/
theorem natCard_int_perm_fin_three :
    Nat.card (Multiplicative ℤ →* Equiv.Perm (Fin 3)) = 6 := by
  rw [← Nat.card_congr (zpowersHom (Equiv.Perm (Fin 3))), Nat.card_perm, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  rfl

end Checks

namespace ConjugacyClass

section Commutative

variable {G K : Type*} [Monoid G] [Group K] [IsMulCommutative K]

/-- For a commutative target, classes of homomorphisms are homomorphisms. -/
noncomputable def equivOfIsMulCommutative : ConjugacyClass G K ≃ (G →* K) :=
  (Equiv.ofBijective _ conjugacyClass_bijective).symm

/-- The class of a homomorphism corresponds to the homomorphism itself. -/
@[simp]
theorem equivOfIsMulCommutative_conjugacyClass (ρ : G →* K) :
    equivOfIsMulCommutative ρ.conjugacyClass = ρ :=
  (Equiv.ofBijective _ conjugacyClass_bijective).symm_apply_apply ρ

/-- The inverse of {name}`equivOfIsMulCommutative` takes a homomorphism to its class. -/
@[simp]
theorem equivOfIsMulCommutative_symm_apply (ρ : G →* K) :
    equivOfIsMulCommutative.symm ρ = ρ.conjugacyClass :=
  (rfl)

end Commutative

section Subsingleton

variable {G K : Type*} [Monoid G] [Group K] [Subsingleton K]

/-- There is exactly one class of homomorphisms into the trivial group. -/
instance instUniqueOfSubsingleton : Unique (ConjugacyClass G K) where
  default := (1 : G →* K).conjugacyClass
  uniq c := c.induction_on fun ρ ↦ by
    rw [show ρ = 1 from MonoidHom.ext fun _ ↦ Subsingleton.elim _ _]

end Subsingleton

section Int

variable {H : Type*} [Group H]

/-- *$`\operatorname{Rep}(\mathbb{Z}, H)` is the set of conjugacy classes of {lean}`H`*, through
$`[\rho] \mapsto [\rho(\operatorname{ofAdd}(1))]`, the class of the value at the generator. -/
def intEquivConjClasses : ConjugacyClass (Multiplicative ℤ) H ≃ ConjClasses H :=
  Quotient.congr (zpowersHom H).symm fun ρ σ ↦ by
    rw [← Quotient.eq, quotient_mk_eq_conjugacyClass, quotient_mk_eq_conjugacyClass,
      int_conjugacyClass_eq_iff, zpowersHom_symm_apply, zpowersHom_symm_apply]
    -- The relation of the setoid `IsConj.setoid H` underlying `ConjClasses H` is `IsConj`.
    exact Iff.rfl

/-- The class of {lean}`ρ` corresponds to the conjugacy class of its value at the generator
{lean}`Multiplicative.ofAdd 1`. -/
@[simp]
theorem intEquivConjClasses_conjugacyClass (ρ : Multiplicative ℤ →* H) :
    intEquivConjClasses ρ.conjugacyClass = ConjClasses.mk (ρ (Multiplicative.ofAdd 1)) := by
  rw [← quotient_mk_eq_conjugacyClass]
  exact Quotient.congr_mk _ _ ρ

/-- The class corresponding to the conjugacy class of {lean}`h` is that of $`n \mapsto h^n`. -/
@[simp]
theorem intEquivConjClasses_symm_mk (h : H) :
    intEquivConjClasses.symm (ConjClasses.mk h) = (zpowersHom H h).conjugacyClass := by
  rw [Equiv.symm_apply_eq, intEquivConjClasses_conjugacyClass, ← zpowersHom_symm_apply,
    Equiv.symm_apply_apply]

/-- Changing the target group along {lean}`f` corresponds to the map {lean}`ConjClasses.map f` of
conjugacy classes. -/
@[simp]
theorem intEquivConjClasses_postcomp {L : Type*} [Group L] (f : H →* L)
    (c : ConjugacyClass (Multiplicative ℤ) H) :
    intEquivConjClasses (postcomp f c) = ConjClasses.map f (intEquivConjClasses c) := by
  refine c.induction_on fun ρ ↦ ?_
  rw [postcomp_conjugacyClass, intEquivConjClasses_conjugacyClass,
    intEquivConjClasses_conjugacyClass]
  -- `ConjClasses.map f` is a `Quotient.lift`, so it sends `ConjClasses.mk a` to
  -- `ConjClasses.mk (f a)` by definition.
  rfl

end Int

section Checks

/-- $`\operatorname{Rep}(\mathbb{Z}, S_3)` has three elements, the conjugacy classes of $`S_3`. -/
theorem natCard_int_perm_fin_three :
    Nat.card (ConjugacyClass (Multiplicative ℤ) (Equiv.Perm (Fin 3))) = 3 := by
  rw [Nat.card_congr intEquivConjClasses, Nat.card_eq_fintype_card]
  decide

end Checks

end ConjugacyClass

end MonoidHom
