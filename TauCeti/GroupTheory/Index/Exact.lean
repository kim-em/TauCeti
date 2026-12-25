/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Orders along an exact sequence of groups

The order-index formula
{lean}`∀ {G H : Type} [Group G] [Group H] (f : G →* H), Nat.card f.ker * Nat.card f.range = Nat.card G`
for a group homomorphism $`f` ({name}`Subgroup.card_ker_mul_card_range`) turns exactness of a
sequence of homomorphisms into identities between the orders of its terms. Along a six-term exact
sequence $`1 \to A_0 \to A_1 \to A_2 \to A_3 \to A_4 \to A_5 \to 1` the alternating product of the
orders is $`1`, written without division as
$`|A_0| \cdot |A_2| \cdot |A_4| = |A_1| \cdot |A_3| \cdot |A_5|`: at each inner node the order of
the term is the product of the orders of the incoming and outgoing ranges.

The identity holds for {name}`Nat.card` with no finiteness hypothesis, an infinite term contributing
the factor $`0` to both sides; for finite groups it is the usual statement. It is the shape a long
exact cohomology sequence takes once one of its terms vanishes, and it is what turns the
additivity of an Euler characteristic along a short exact sequence of coefficients into a
statement about orders.

At a single node $`A_0 \to A_1 \to A_2` the same count gives a divisibility
$`|A_1| \mid |A_0| \cdot |A_2|` as soon as the kernel of the outgoing map lies in the range of the
incoming one (in particular at a node of an exact sequence), with no injectivity or surjectivity
hypothesis: $`|A_1|` is the product of the orders of the kernel and the range of the outgoing map,
which divide $`|A_0|` and $`|A_2|`. Hence $`A_1` is finite as soon as $`A_0` and $`A_2` are; this is
recorded for exact sequences of bundled homomorphisms of any type, in the form in which a long exact
cohomology sequence delivers it.

## Main results

* {forward}`MonoidHom.card_dvd_card_mul_card_of_ker_le_range`: the order of the middle term of a
  sequence $`A_0 \to A_1 \to A_2` whose outgoing kernel lies in the incoming range (for instance an
  exact one) divides the product of the orders of the outer ones.
* {forward}`MonoidHom.card_eq_card_mul_card_of_exact`: the order of the middle term of a short exact
  sequence $`1 \to A_0 \to A_1 \to A_2 \to 1` is the product of the orders of the outer ones.
* {forward}`Function.MulExact.finite`, {forward}`Function.Exact.finite`: the middle term of an exact
  sequence of groups with finite outer terms is finite.
* {forward}`MonoidHom.card_mul_card_mul_card_mul_card_mul_card_of_exact`: the nine-term alternating
  identity
  $`|A_0| \cdot |A_2| \cdot |A_4| \cdot |A_6| \cdot |A_8| = |A_1| \cdot |A_3| \cdot |A_5| \cdot |A_7|`,
  the shape of a long exact cohomology sequence cut off by a vanishing $`H^3`.
* {forward}`MonoidHom.card_mul_card_mul_card_of_exact`: the six-term alternating identity
  $`|A_0| \cdot |A_2| \cdot |A_4| = |A_1| \cdot |A_3| \cdot |A_5|`, the nine-term one padded with
  trivial groups.
-/

public section

namespace MonoidHom

variable {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : Type*} [Group A₀] [Group A₁] [Group A₂] [Group A₃]
  [Group A₄] [Group A₅] [Group A₆] [Group A₇] [Group A₈]

/-- *The order of the middle term of an exact sequence.* For groups $`A_0 \to A_1 \to A_2` such that
the kernel of $`A_1 \to A_2` lies in the range of $`A_0 \to A_1` (in particular for an exact
sequence), $`|A_1|` divides $`|A_0| \cdot |A_2|`. For an exact sequence with finite outer terms,
finiteness of {lean}`A₁` is {forward}`Function.MulExact.finite`. -/
@[to_additive card_dvd_card_mul_card_of_ker_le_range /-- *The order of the middle term of an exact
sequence.* For additive groups $`A_0 \to A_1 \to A_2` such that the kernel of $`A_1 \to A_2` lies in
the range of $`A_0 \to A_1` (in particular for an exact sequence), $`|A_1|` divides
$`|A_0| \cdot |A_2|`. For an exact sequence with finite outer terms, finiteness of {lean}`A₁` is
{forward}`Function.Exact.finite`. -/]
theorem card_dvd_card_mul_card_of_ker_le_range (f₀ : A₀ →* A₁) (f₁ : A₁ →* A₂)
    (h : f₁.ker ≤ f₀.range) : Nat.card A₁ ∣ Nat.card A₀ * Nat.card A₂ := by
  rw [← Subgroup.card_ker_mul_card_range f₁]
  exact mul_dvd_mul ((Subgroup.card_dvd_of_le h).trans (Subgroup.card_range_dvd f₀))
    (Subgroup.card_subgroup_dvd_card f₁.range)

/-- *The order of the middle term of a short exact sequence.* For a short exact sequence
$`1 \to A_0 \to A_1 \to A_2 \to 1` of groups, $`|A_1| = |A_0| \cdot |A_2|`. -/
@[to_additive card_eq_card_mul_card_of_exact /-- *The order of the middle term of a short exact
sequence.* For a short exact sequence $`0 \to A_0 \to A_1 \to A_2 \to 0` of additive groups,
$`|A_1| = |A_0| \cdot |A_2|`. -/]
theorem card_eq_card_mul_card_of_exact (f₀ : A₀ →* A₁) (f₁ : A₁ →* A₂)
    (h₀ : Function.Injective f₀) (h₁ : f₀.range = f₁.ker) (h₂ : Function.Surjective f₁) :
    Nat.card A₁ = Nat.card A₀ * Nat.card A₂ := by
  rw [← Subgroup.card_ker_mul_card_range f₁, ← h₁, range_eq_top.mpr h₂, Subgroup.card_top,
    Nat.card_congr (ofInjective h₀).toEquiv]

/-- *The alternating product of orders along a nine-term exact sequence.* For an exact sequence
$`1 \to A_0 \to A_1 \to \cdots \to A_7 \to A_8 \to 1` of groups,
$`|A_0| \cdot |A_2| \cdot |A_4| \cdot |A_6| \cdot |A_8| = |A_1| \cdot |A_3| \cdot |A_5| \cdot |A_7|`.
-/
@[to_additive card_mul_card_mul_card_mul_card_mul_card_of_exact /-- *The alternating product of
orders along a nine-term exact sequence.* For an exact sequence
$`0 \to A_0 \to A_1 \to \cdots \to A_7 \to A_8 \to 0` of additive groups,
$`|A_0| \cdot |A_2| \cdot |A_4| \cdot |A_6| \cdot |A_8| = |A_1| \cdot |A_3| \cdot |A_5| \cdot |A_7|`.
-/]
theorem card_mul_card_mul_card_mul_card_mul_card_of_exact (f₀ : A₀ →* A₁) (f₁ : A₁ →* A₂)
    (f₂ : A₂ →* A₃) (f₃ : A₃ →* A₄) (f₄ : A₄ →* A₅) (f₅ : A₅ →* A₆) (f₆ : A₆ →* A₇)
    (f₇ : A₇ →* A₈) (h₀ : Function.Injective f₀) (h₁ : f₀.range = f₁.ker)
    (h₂ : f₁.range = f₂.ker) (h₃ : f₂.range = f₃.ker) (h₄ : f₃.range = f₄.ker)
    (h₅ : f₄.range = f₅.ker) (h₆ : f₅.range = f₆.ker) (h₇ : f₆.range = f₇.ker)
    (h₈ : Function.Surjective f₇) :
    Nat.card A₀ * Nat.card A₂ * Nat.card A₄ * Nat.card A₆ * Nat.card A₈ =
      Nat.card A₁ * Nat.card A₃ * Nat.card A₅ * Nat.card A₇ := by
  have e₀ : Nat.card A₀ = Nat.card f₀.range := Nat.card_congr (ofInjective h₀).toEquiv
  have e₈ : Nat.card A₈ = Nat.card f₇.range := by
    rw [range_eq_top.2 h₈, Subgroup.card_top]
  -- at each inner node, `|Aᵢ| = |ker fᵢ| * |range fᵢ| = |range fᵢ₋₁| * |range fᵢ|`
  rw [e₀, e₈, ← Subgroup.card_ker_mul_card_range f₁, ← h₁, ← Subgroup.card_ker_mul_card_range f₂,
    ← h₂, ← Subgroup.card_ker_mul_card_range f₃, ← h₃, ← Subgroup.card_ker_mul_card_range f₄,
    ← h₄, ← Subgroup.card_ker_mul_card_range f₅, ← h₅, ← Subgroup.card_ker_mul_card_range f₆,
    ← h₆, ← Subgroup.card_ker_mul_card_range f₇, ← h₇]
  ring

/-- *The alternating product of orders along a six-term exact sequence.* For an exact sequence
$`1 \to A_0 \to A_1 \to A_2 \to A_3 \to A_4 \to A_5 \to 1` of groups,
$`|A_0| \cdot |A_2| \cdot |A_4| = |A_1| \cdot |A_3| \cdot |A_5|`. -/
@[to_additive card_mul_card_mul_card_of_exact /-- *The alternating product of orders along a
six-term exact sequence.* For an exact sequence
$`0 \to A_0 \to A_1 \to A_2 \to A_3 \to A_4 \to A_5 \to 0` of additive groups,
$`|A_0| \cdot |A_2| \cdot |A_4| = |A_1| \cdot |A_3| \cdot |A_5|`. -/]
theorem card_mul_card_mul_card_of_exact (f₀ : A₀ →* A₁) (f₁ : A₁ →* A₂) (f₂ : A₂ →* A₃)
    (f₃ : A₃ →* A₄) (f₄ : A₄ →* A₅) (h₀ : Function.Injective f₀) (h₁ : f₀.range = f₁.ker)
    (h₂ : f₁.range = f₂.ker) (h₃ : f₂.range = f₃.ker) (h₄ : f₃.range = f₄.ker)
    (h₅ : Function.Surjective f₄) :
    Nat.card A₀ * Nat.card A₂ * Nat.card A₄ = Nat.card A₁ * Nat.card A₃ * Nat.card A₅ := by
  -- pad the sequence with three copies of the trivial group `⊥ ≤ A₅` and read off the nine-term
  -- identity
  have h := card_mul_card_mul_card_mul_card_mul_card_of_exact f₀ f₁ f₂ f₃ f₄
    (1 : A₅ →* (⊥ : Subgroup A₅)) (1 : (⊥ : Subgroup A₅) →* (⊥ : Subgroup A₅))
    (1 : (⊥ : Subgroup A₅) →* (⊥ : Subgroup A₅)) h₀ h₁ h₂ h₃ h₄
    ((range_eq_top.2 h₅).trans ker_one.symm) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (Function.surjective_to_subsingleton _)
  simpa only [Subgroup.card_bot, mul_one] using h

end MonoidHom

namespace Function.MulExact

variable {A₀ A₁ A₂ : Type*} [Group A₀] [Group A₁] [Group A₂] {F₀ F₁ : Type*} [FunLike F₀ A₀ A₁]
  [MonoidHomClass F₀ A₀ A₁] [FunLike F₁ A₁ A₂] [MonoidHomClass F₁ A₁ A₂] {f₀ : F₀} {f₁ : F₁}

/-- *The middle term of an exact sequence of groups with finite outer terms is finite.* If
$`A_0 \to A_1 \to A_2` is an exact sequence of groups and {lean}`A₀`, {lean}`A₂` are finite, then
{lean}`A₁` is finite. Its order divides $`|A_0| \cdot |A_2|` by
{name}`MonoidHom.card_dvd_card_mul_card_of_ker_le_range`. -/
@[to_additive /-- *The middle term of an exact sequence of additive groups with finite outer terms
is finite.* If $`A_0 \to A_1 \to A_2` is an exact sequence of additive groups and {lean}`A₀`,
{lean}`A₂` are finite, then {lean}`A₁` is finite. Its order divides $`|A_0| \cdot |A_2|` by
{name}`AddMonoidHom.card_dvd_card_mul_card_of_ker_le_range`. -/]
theorem finite (h : Function.MulExact f₀ f₁) [Finite A₀] [Finite A₂] : Finite A₁ :=
  Nat.finite_of_card_ne_zero <|
    ne_zero_of_dvd_ne_zero (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne') <|
      MonoidHom.card_dvd_card_mul_card_of_ker_le_range (MonoidHom.ofClass f₀)
        (MonoidHom.ofClass f₁) fun x hx ↦ by simpa using (h x).1 (by simpa using hx)

end Function.MulExact
