/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Stack.Delineation
public import TauCeti.Data.Finset.Sort
import scripts.DocRoles

set_option doc.verso true

/-!
# The roots of one member of a delineation

For a delineation $`D` of a family $`P(k, x)` of real polynomials, we follow the
{name}`Polynomial.roots` convention: for a nonzero member $`P(k, x)`,
$`\operatorname{roots}(P(k, x))` is its finset of distinct real roots, while for a zero (nullified)
member $`P(k, x) = 0`, $`\operatorname{roots}(0) = \emptyset` and
$`\operatorname{multiplicity}_D(k, i) = 0` at every stack position $`i`. Thus
$`\operatorname{roots}(P(k, x))` consists of the stack values $`\operatorname{root}_D(i, x)` at the
positions $`i` where $`P(k)` has positive multiplicity.

These positions $`\operatorname{rootIndices}_D(k)` do not depend on $`x` (and are empty for a
nullified member). So the increasing enumeration of $`\operatorname{roots}(P(k, x))` is the stack
root at the corresponding position of the increasing enumeration $`\operatorname{rootOrderEmb}_D(k)`
of $`\operatorname{rootIndices}_D(k)`, uniformly over the base: the element with exactly $`a`
smaller elements of $`\operatorname{roots}(P(k, x))` below it is
$`\operatorname{root}_D(\operatorname{rootOrderEmb}_D(k, a), x)`. In particular
$`\#\operatorname{roots}(P(k, x))` does not depend on $`x`.

A fixed member $`k` and an in-range root rank
$`b \in \operatorname{Fin}(\#\operatorname{rootIndices}_D(k))` therefore identify a single stack
section $`\operatorname{sectionSet}(\operatorname{root}_D, \operatorname{rootOrderEmb}_D(k, b))`
over the base, whose points $`(x, t)` are recognized by $`t \in \operatorname{roots}(P(k, x))` and
$`\#\{s \in \operatorname{roots}(P(k, x)) \mid s < t\} = b`. Conversely, every stack section arises
in this way from some member and rank.

## Main declarations

* {forward}`TauCeti.Delineation.rootIndices`: the stack positions of the roots of one member.
* {forward}`TauCeti.Delineation.rootOrderEmb`: their increasing enumeration.
* {forward}`TauCeti.Delineation.rootOrderEmb_def`: $`\operatorname{rootOrderEmb}_D(k)` is
  {name}`Finset.orderEmbOfFin` on $`\operatorname{rootIndices}_D(k)`.
* {forward}`TauCeti.Delineation.roots_toFinset_eq_image`: $`\operatorname{roots}(P(k, x))` is the
  image of $`\operatorname{rootIndices}_D(k)` under $`i \mapsto \operatorname{root}_D(i, x)`.
* {forward}`TauCeti.Delineation.orderEmbOfFin_roots_toFinset`: the increasing enumeration of
  $`\operatorname{roots}(P(k, x))` is
  $`b \mapsto \operatorname{root}_D(\operatorname{rootOrderEmb}_D(k, b), x)`.
* {forward}`TauCeti.Delineation.mem_roots_toFinset_and_card_filter_lt_iff`: the element of
  $`\operatorname{roots}(P(k, x))` with exactly $`a` smaller elements below it is the stack root at
  position $`\operatorname{rootOrderEmb}_D(k, a)`.
* {forward}`TauCeti.Delineation.exists_rootOrderEmb_eq`: every stack section is a root position of
  some member.
* {forward}`TauCeti.Delineation.mem_sectionSet_rootOrderEmb_iff`: member-indexed description of a
  stack section by membership and rank in $`\operatorname{roots}(P(k, x))`.
-/

public section

open Finset Polynomial

namespace TauCeti.Delineation

variable {X ι : Type*} [TopologicalSpace X] {P : ι → X → ℝ[X]} (D : Delineation P)

/-- The positions in the stack of the roots of the {lean}`k`-th member: the root functions in which
it has positive multiplicity. -/
def rootIndices (k : ι) : Finset (Fin D.count) :=
  {i | 0 < D.multiplicity k i}

/-- The increasing enumeration of the stack positions of the roots of the {lean}`k`-th member. -/
noncomputable def rootOrderEmb (k : ι) : Fin #(D.rootIndices k) ↪o Fin D.count :=
  (D.rootIndices k).orderEmbOfFin rfl

/-- The increasing enumeration of a member's root positions is {name}`Finset.orderEmbOfFin` on
{lean}`D.rootIndices k`. -/
theorem rootOrderEmb_def (k : ι) :
    D.rootOrderEmb k = (D.rootIndices k).orderEmbOfFin rfl :=
  (rfl)

/-- A stack position lies in {lean}`D.rootIndices k` iff the {lean}`k`-th member has positive
multiplicity there. -/
@[simp]
theorem mem_rootIndices {k : ι} {i : Fin D.count} :
    i ∈ D.rootIndices k ↔ 0 < D.multiplicity k i := by
  simp [rootIndices]

/-- Every enumerated root position of the {lean}`k`-th member belongs to {lean}`D.rootIndices k`. -/
theorem rootOrderEmb_mem_rootIndices (k : ι) (b : Fin #(D.rootIndices k)) :
    D.rootOrderEmb k b ∈ D.rootIndices k := by
  rw [D.rootOrderEmb_def k]
  exact orderEmbOfFin_mem (D.rootIndices k) rfl b

/-- The {lean}`k`-th member has positive multiplicity at each of its enumerated root positions. -/
@[simp]
theorem multiplicity_rootOrderEmb_pos (k : ι) (b : Fin #(D.rootIndices k)) :
    0 < D.multiplicity k (D.rootOrderEmb k b) :=
  D.mem_rootIndices.1 (D.rootOrderEmb_mem_rootIndices k b)

/-- The range of {lean}`D.rootOrderEmb k` is the set of root positions {lean}`D.rootIndices k`. -/
@[simp]
theorem range_rootOrderEmb (k : ι) :
    Set.range (D.rootOrderEmb k) = D.rootIndices k := by
  rw [D.rootOrderEmb_def k, range_orderEmbOfFin]

/-- The finset {lean}`(P k x).roots.toFinset` (the distinct real roots when {lean}`P k x ≠ 0`, and
{lean}`(∅ : Finset ℝ)` when {lean}`P k x = 0` by {name}`Polynomial.roots` convention) consists of
the stack values at the root positions of the {lean}`k`-th member. -/
theorem roots_toFinset_eq_image (k : ι) (x : X) :
    (P k x).roots.toFinset = (D.rootIndices k).image fun i ↦ D.root i x := by
  ext t
  simp only [Multiset.mem_toFinset, mem_roots', mem_image, mem_rootIndices]
  constructor
  · rintro ⟨hk, ht⟩
    obtain ⟨i, heq, hpos⟩ := (D.isRoot_iff hk t).1 ht
    exact ⟨i, hpos, heq⟩
  · rintro ⟨i, hi, rfl⟩
    exact (D.multiplicity_pos_iff x).1 hi

/-- The cardinality {lean}`#(P k x).roots.toFinset` (the number of distinct real roots when
{lean}`P k x ≠ 0`, and $`0` when {lean}`P k x = 0` by {name}`Polynomial.roots` convention) equals
{lean}`#(D.rootIndices k)` at every point. -/
theorem card_roots_toFinset (k : ι) (x : X) :
    #(P k x).roots.toFinset = #(D.rootIndices k) := by
  rw [D.roots_toFinset_eq_image k x, card_image_of_injective _ (D.strictMono_root x).injective]

/-- The increasing enumeration of {lean}`(P k x).roots.toFinset` (vacuous when {lean}`P k x = 0`,
where both sets are empty by {name}`Polynomial.roots` convention) is the stack root at the
corresponding root position of the member. -/
theorem orderEmbOfFin_roots_toFinset (k : ι) (x : X) (b : Fin #(D.rootIndices k)) :
    (P k x).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k x) b =
      D.root (D.rootOrderEmb k b) x := by
  refine (congrFun (orderEmbOfFin_unique (D.card_roots_toFinset k x) (fun b ↦ ?_)
    ((D.strictMono_root x).comp (D.rootOrderEmb k).strictMono)) b).symm
  rw [D.roots_toFinset_eq_image k x]
  exact mem_image_of_mem _ (D.rootOrderEmb_mem_rootIndices k b)

/-- *Root indices.* The element of {lean}`(P k x).roots.toFinset` (empty when {lean}`P k x = 0` by
{name}`Polynomial.roots` convention) with exactly {lean}`a` smaller elements below it is the stack
root at position $`\operatorname{rootOrderEmb}_D(k, a)`. The enumeration does not depend on the
point. -/
theorem mem_roots_toFinset_and_card_filter_lt_iff {k : ι} {x : X} {a : ℕ} {t : ℝ} :
    t ∈ (P k x).roots.toFinset ∧ #{s ∈ (P k x).roots.toFinset | s < t} = a ↔
      ∃ h : a < #(D.rootIndices k), D.root (D.rootOrderEmb k ⟨a, h⟩) x = t := by
  simp only [← D.orderEmbOfFin_roots_toFinset k x, orderEmbOfFin_eq_iff]
  refine ⟨fun ⟨ht, hcard⟩ ↦ ⟨?_, ht, hcard⟩, fun ⟨_, h⟩ ↦ h⟩
  obtain ⟨b, rfl⟩ : ∃ b, (P k x).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k x) b = t :=
    by
      rw [← Set.mem_range, range_orderEmbOfFin]
      exact mem_coe.2 ht
  rw [← hcard, card_filter_lt_orderEmbOfFin]
  exact b.isLt

/-- Every stack section of a delineation is the $`b`-th root position of some member of the
family. -/
theorem exists_rootOrderEmb_eq (i : Fin D.count) :
    ∃ (k : ι) (b : Fin #(D.rootIndices k)), D.rootOrderEmb k b = i := by
  obtain ⟨k, hk⟩ := D.exists_multiplicity_pos i
  refine ⟨k, ?_⟩
  rw [← Set.mem_range, D.range_rootOrderEmb k]
  exact mem_coe.2 (D.mem_rootIndices.2 hk)

/-- A point {lean}`z` lies on the stack section at position {lean}`D.rootOrderEmb k b` if and only
if {lean}`z.2` belongs to {lean}`(P k z.1).roots.toFinset` and has exactly {lean}`b` elements of
{lean}`(P k z.1).roots.toFinset` strictly below it. -/
theorem mem_sectionSet_rootOrderEmb_iff {k : ι} {b : Fin #(D.rootIndices k)} {z : X × ℝ} :
    z ∈ sectionSet D.root (D.rootOrderEmb k b) ↔
      z.2 ∈ (P k z.1).roots.toFinset ∧ #{s ∈ (P k z.1).roots.toFinset | s < z.2} = b.val := by
  rw [mem_sectionSet, ← D.orderEmbOfFin_roots_toFinset k z.1 b, orderEmbOfFin_eq_iff]

end TauCeti.Delineation
