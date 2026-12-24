/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Defs
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.Preorder.Chain
public import TauCeti.Data.Finset.Chain
import scripts.DocRoles

set_option doc.verso true

/-!
# Specialization of sign vectors

A sign vector $`\tau : \iota \to \operatorname{SignType}` specializes $`\sigma` when it is obtained
from $`\sigma` by replacing some of its signs with zero. This is a partial order on sign vectors:
the face order of sign cells of an arrangement, and, read upwards, the order of the critical points
of the Euclidean quartic.

## Main definitions

* {forward_lean}`TauCeti.SignSpecializes τ σ`: each coordinate of $`\tau` is zero or equal to that
  of $`\sigma`.
* {forward_lean}`TauCeti.signSupport σ`: the finite set of coordinates where $`\sigma` is nonzero.

## Main results

* {forward}`TauCeti.SignSpecializes.refl`, {forward}`TauCeti.SignSpecializes.trans`,
  {forward}`TauCeti.SignSpecializes.antisymm`: specialization is a partial order (an
  {name}`IsPartialOrder` instance).
* {forward}`TauCeti.SignSpecializes.neg`: specialization is preserved by negation.
* {forward}`TauCeti.SignSpecializes.eq_piecewise`: a specialization of $`\sigma` is the restriction
  of $`\sigma` to its support, and {forward}`TauCeti.signSpecializes_iff_signSupport_subset`: two
  specializations of $`\sigma` are comparable exactly as their supports are.
* {forward}`TauCeti.card_le_card_of_isChain_of_signSupport_subset`: a chain of nonzero sign vectors
  supported in $`T` has at most $`\#T` elements.

{forward (full := TauCeti.SignSpecializes)}`SignSpecializes`,
{forward (full := TauCeti.signSpecializes_iff)}`signSpecializes_iff`,
{forward (full := TauCeti.SignSpecializes.refl)}`SignSpecializes.refl` and
{forward (full := TauCeti.SignSpecializes.trans)}`SignSpecializes.trans` are adapted from
[Mei/Geometry/Convex/Polyhedron/SignCell.lean][SignCell] in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
[a79c57178cc83666fc244ca6e6eeaa722e9b8bc7][Mei-a79c571] (Apache 2.0).

[SignCell]: https://github.com/yuma-mizuno-lean/Mei/blob/a79c57178cc83666fc244ca6e6eeaa722e9b8bc7/Mei/Geometry/Convex/Polyhedron/SignCell.lean
[Mei-a79c571]: https://github.com/yuma-mizuno-lean/Mei/tree/a79c57178cc83666fc244ca6e6eeaa722e9b8bc7
-/

public section

namespace TauCeti

variable {ι : Type*}

/-- A sign assignment specializes another by replacing some of its signs with zero. -/
def SignSpecializes (τ σ : ι → SignType) : Prop := ∀ j, τ j = 0 ∨ τ j = σ j

/-- A specialization replaces each sign with zero or retains it. -/
theorem signSpecializes_iff {τ σ : ι → SignType} :
    SignSpecializes τ σ ↔ ∀ j, τ j = 0 ∨ τ j = σ j := (Iff.rfl)

instance [Fintype ι] (τ σ : ι → SignType) : Decidable (SignSpecializes τ σ) :=
  decidable_of_iff' _ signSpecializes_iff

/-- Each sign assignment specializes itself. -/
@[refl] theorem SignSpecializes.refl {σ : ι → SignType} : SignSpecializes σ σ :=
  fun _ => Or.inr rfl

/-- Specializing twice is again a specialization. -/
@[trans] theorem SignSpecializes.trans {ρ τ σ : ι → SignType}
    (hρτ : SignSpecializes ρ τ) (hτσ : SignSpecializes τ σ) : SignSpecializes ρ σ := by
  intro j
  rcases hρτ j with hz | ht
  · exact Or.inl hz
  · rcases hτσ j with hz | hs
    · exact Or.inl (ht.trans hz)
    · exact Or.inr (ht.trans hs)

/-- A specialization agrees with the original assignment at its nonzero coordinates. -/
theorem SignSpecializes.apply_eq {τ σ : ι → SignType} (h : SignSpecializes τ σ) {j : ι}
    (hj : τ j ≠ 0) : σ j = τ j :=
  ((h j).resolve_left hj).symm

/-- Two sign assignments that specialize each other are equal. -/
theorem SignSpecializes.antisymm {τ σ : ι → SignType} (hτσ : SignSpecializes τ σ)
    (hστ : SignSpecializes σ τ) : τ = σ := by
  funext j
  rcases hτσ j with hτ | hτ
  · rcases hστ j with hσ | hσ
    · exact hτ.trans hσ.symm
    · exact hσ.symm
  · exact hτ

/-- Negating both sign assignments preserves specialization. -/
theorem SignSpecializes.neg {τ σ : ι → SignType} (h : SignSpecializes τ σ) :
    SignSpecializes (-τ) (-σ) := fun j =>
  (h j).imp SignType.neg_eq_zero_iff.2 (congrArg Neg.neg)

/-- Specialization is a partial order on sign assignments. -/
instance : IsPartialOrder (ι → SignType) SignSpecializes where
  refl _ := SignSpecializes.refl
  trans _ _ _ := SignSpecializes.trans
  antisymm _ _ := SignSpecializes.antisymm

/-! ### The support of a sign vector -/

/-- The restriction {lean}`T.piecewise σ 0` of {lean}`σ` to a set {lean}`T` of coordinates
specializes {lean}`σ`. -/
theorem signSpecializes_piecewise [DecidableEq ι] (σ : ι → SignType) (T : Finset ι) :
    SignSpecializes (T.piecewise σ 0) σ := signSpecializes_iff.2 fun j => by
  by_cases h : j ∈ T
  · exact .inr (Finset.piecewise_eq_of_mem _ _ _ h)
  · exact .inl (Finset.piecewise_eq_of_notMem _ _ _ h)

section Support

variable [Fintype ι]

/-- The support of a sign vector: the coordinates where it is nonzero. -/
def signSupport (σ : ι → SignType) : Finset ι := {j | σ j ≠ 0}

@[simp] theorem mem_signSupport {σ : ι → SignType} {j : ι} : j ∈ signSupport σ ↔ σ j ≠ 0 := by
  simp [signSupport]

/-- The support as a finite set is Mathlib's {name}`Function.support`. -/
@[simp, norm_cast] theorem coe_signSupport (σ : ι → SignType) :
    (signSupport σ : Set ι) = Function.support σ := by
  ext
  simp

@[simp] theorem signSupport_neg (σ : ι → SignType) : signSupport (-σ) = signSupport σ := by
  ext
  simp [SignType.neg_eq_zero_iff]

@[simp] theorem signSupport_eq_empty {σ : ι → SignType} : signSupport σ = ∅ ↔ σ = 0 := by
  simp [Finset.eq_empty_iff_forall_notMem, funext_iff]

theorem signSupport_nonempty {σ : ι → SignType} : (signSupport σ).Nonempty ↔ σ ≠ 0 := by
  rw [← Finset.ne_empty_iff_nonempty, Ne, signSupport_eq_empty]

/-- The support of a specialization is contained in the original support. -/
theorem SignSpecializes.signSupport_subset {τ σ : ι → SignType} (h : SignSpecializes τ σ) :
    signSupport τ ⊆ signSupport σ := fun j hj => by
  rw [mem_signSupport] at hj ⊢
  rwa [h.apply_eq hj]

/-- A specialization with the same support is the original sign vector. -/
theorem SignSpecializes.eq_of_signSupport_subset {τ σ : ι → SignType} (h : SignSpecializes τ σ)
    (h' : signSupport σ ⊆ signSupport τ) : τ = σ := by
  funext j
  by_cases hj : τ j = 0
  · by_contra hne
    exact mem_signSupport.1 (h' (mem_signSupport.2 fun hσ => hne (hj.trans hσ.symm))) hj
  · exact (h.apply_eq hj).symm

/-- Two specializations of a common {lean}`σ` are comparable exactly as their supports are. -/
theorem signSpecializes_iff_signSupport_subset {τ τ' σ : ι → SignType}
    (hτ : SignSpecializes τ σ) (hτ' : SignSpecializes τ' σ) :
    SignSpecializes τ τ' ↔ signSupport τ ⊆ signSupport τ' := by
  refine ⟨SignSpecializes.signSupport_subset, fun h => signSpecializes_iff.2 fun j =>
    or_iff_not_imp_left.2 fun hj => ?_⟩
  rw [← hτ'.apply_eq (mem_signSupport.1 (h (mem_signSupport.2 hj))), hτ.apply_eq hj]

variable [DecidableEq ι]

/-- The restriction of {lean}`σ` to a part {lean}`T` of its support has support {lean}`T`. -/
theorem signSupport_piecewise {σ : ι → SignType} {T : Finset ι} (hT : T ⊆ signSupport σ) :
    signSupport (T.piecewise σ 0) = T := by
  ext j
  rw [mem_signSupport]
  by_cases h : j ∈ T
  · rw [Finset.piecewise_eq_of_mem _ _ _ h]
    exact iff_of_true (mem_signSupport.1 (hT h)) h
  · rw [Finset.piecewise_eq_of_notMem _ _ _ h]
    exact iff_of_false (not_not.2 rfl) h

/-- A specialization of {lean}`σ` is the restriction of {lean}`σ` to its support. -/
theorem SignSpecializes.eq_piecewise {τ σ : ι → SignType} (h : SignSpecializes τ σ) :
    τ = (signSupport τ).piecewise σ 0 := by
  funext j
  by_cases hj : j ∈ signSupport τ
  · rw [Finset.piecewise_eq_of_mem _ _ _ hj]
    exact (h.apply_eq (mem_signSupport.1 hj)).symm
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]
    exact not_not.1 (mt mem_signSupport.2 hj)

end Support

/-! ### Finite chains of sign vectors -/

section Chain

variable [Fintype ι]

/-- In a chain of sign vectors, the support determines the element. -/
theorem injOn_signSupport_of_isChain {s : Set (ι → SignType)} (hs : IsChain SignSpecializes s) :
    Set.InjOn signSupport s := fun τ hτ σ hσ h => by
  rcases hs.total hτ hσ with h' | h'
  · exact h'.eq_of_signSupport_subset h.ge
  · exact (h'.eq_of_signSupport_subset h.le).symm

/-- The supports of a chain of sign vectors form a chain of finite sets. -/
theorem isChain_image_signSupport {s : Set (ι → SignType)} (hs : IsChain SignSpecializes s) :
    IsChain (· ⊆ ·) (signSupport '' s) :=
  hs.image_of_map_rel SignSpecializes (· ⊆ ·) signSupport fun _ _ =>
    SignSpecializes.signSupport_subset

/-- A chain of nonzero sign vectors supported in {lean}`T` has at most $`\#T` elements. -/
theorem card_le_card_of_isChain_of_signSupport_subset {s : Finset (ι → SignType)}
    (hs : IsChain SignSpecializes (s : Set (ι → SignType))) {T : Finset ι}
    (hT : ∀ σ ∈ s, σ ≠ 0 ∧ signSupport σ ⊆ T) : s.card ≤ T.card := by
  classical
  rw [← Finset.card_image_of_injOn (injOn_signSupport_of_isChain hs)]
  refine Finset.card_le_of_isChain (by simpa using isChain_image_signSupport hs) fun S hS => ?_
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hS
  exact ⟨signSupport_nonempty.2 (hT σ hσ).1, (hT σ hσ).2⟩

end Chain

end TauCeti
