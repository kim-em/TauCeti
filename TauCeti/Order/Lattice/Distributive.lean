/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Cover
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Intervals of a distributive lattice spanned by their atoms

Let $`L` be a distributive lattice, $`s \le t`, and let $`A` be a finite set of atoms $`a` of
$`[s, t]`, that is $`s \lessdot a \le t`. If $`t` is the only element of $`[s, t]` lying above every
$`a \in A`, then $`[s, t]` is boolean: $`B \mapsto s \sqcup \bigsqcup_{b \in B} b` is an order
isomorphism from the subsets of $`A` onto $`[s, t]`, with inverse
$`x \mapsto \{a \in A \mid a \le x\}`. The join is written as the nonempty supremum
{name}`Finset.sup'` of {name}`id` over $`\{s\} \cup B` (built with {name}`insert`), since $`L` need
not have a bottom element.

Both inverse laws come from the identity
$`x \sqcap (s \sqcup \bigsqcup_{b \in B} b) = s \sqcup \bigsqcup_{b \in B,\, b \le x} b` for
$`s \le x` and $`B \subseteq A`, which holds by distributivity because $`x \sqcap b` is $`b` or $`s`
for an atom $`b`.

## Main declarations

* {forward}`Finset.inf_sup'_insert_of_covBy`: the identity above.
* {forward}`Finset.IccOrderIsoIccOfCovBy`: the order isomorphism between the subsets of $`A` and
  $`[s, t]`.

## References

* R. P. Stanley, _Enumerative Combinatorics, Volume 1_, 2nd ed., Example 3.9.6.
-/

public section

namespace Finset

variable {L : Type*} [DistribLattice L] [DecidableEq L] [DecidableLE L]

/-- If every $`b \in B` covers {lean}`s` and $`s \le x`, then
$`x \sqcap (s \sqcup \bigsqcup_{b \in B} b) = s \sqcup \bigsqcup_{b \in B,\, b \le x} b`: the meet
of {lean}`x` with the join of {lean}`insert s B` is the join of {lean}`insert s {b ∈ B | b ≤ x}`. -/
theorem inf_sup'_insert_of_covBy {s x : L} (hsx : s ≤ x) {B : Finset L}
    (hB : ∀ b ∈ B, s ⋖ b) :
    x ⊓ (insert s B).sup' (insert_nonempty s B) id =
      (insert s {b ∈ B | b ≤ x}).sup' (insert_nonempty _ _) id := by
  refine le_antisymm ?_ (le_inf ?_ (sup'_mono id (insert_subset_insert s (filter_subset _ _)) _))
  · rw [sup'_inf_distrib_left]
    refine sup'_le _ _ fun b hb => ?_
    obtain rfl | hb := mem_insert.1 hb
    · exact inf_le_right.trans (le_sup' id (mem_insert_self _ _))
    · -- `x ⊓ b` is `s` or `b`, since `b` covers `s`.
      obtain hs | hb' := (hB b hb).eq_or_eq (le_inf hsx (hB b hb).le) inf_le_right
      · exact hs.le.trans (le_sup' id (mem_insert_self _ _))
      · exact hb'.le.trans
          (le_sup' id (mem_insert_of_mem (mem_filter.2 ⟨hb, hb' ▸ inf_le_left⟩)))
  · simp [hsx]

variable {s t : L} {A : Finset L}

/-- If {lean}`A` is a finite set of atoms $`s \lessdot a \le t` of $`[s, t]` in a distributive
lattice and {lean}`t` is the only element of $`[s, t]` lying above all of them, then
$`B \mapsto s \sqcup \bigsqcup_{b \in B} b` is an order isomorphism from the subsets of {lean}`A`
onto $`[s, t]`, with inverse $`x \mapsto \{a \in A \mid a \le x\}`.
-/
def IccOrderIsoIccOfCovBy (hA : ∀ a ∈ A, s ⋖ a ∧ a ≤ t) (hst : s ≤ t)
    (h : ∀ u ∈ Set.Icc s t, (∀ a ∈ A, a ≤ u) → u = t) :
    Set.Icc (∅ : Finset L) A ≃o Set.Icc s t :=
  have hinf {x : L} (hsx : s ≤ x) {B : Finset L} (hB : B ⊆ A) :=
    inf_sup'_insert_of_covBy hsx fun b hb => (hA b (hB hb)).1
  have hle {B : Finset L} (hB : B ⊆ A) : (insert s B).sup' (insert_nonempty s B) id ≤ t := by
    simpa [hst] using fun b hb => (hA b (hB hb)).2
  Equiv.toOrderIso
    { toFun B := ⟨(insert s (B : Finset L)).sup' (insert_nonempty _ _) id,
        le_sup' id (mem_insert_self _ _), hle B.property.2⟩
      invFun x := ⟨{a ∈ A | a ≤ x}, empty_subset _, filter_subset _ _⟩
      left_inv B := by
        refine Subtype.ext (Finset.ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩)
        · obtain ⟨haA, haB⟩ := mem_filter.1 ha
          by_contra hnot
          -- An atom `a ∉ B` meets the join of `B` in `s`, so `a` below that join forces `a = s`.
          have hfilter : {b ∈ (B : Finset L) | b ≤ a} = ∅ := by
            refine filter_eq_empty_iff.2 fun b hb hba => hnot ?_
            obtain hbs | hba' := (hA a haA).1.eq_or_eq (hA b (B.property.2 hb)).1.le hba
            · exact absurd hbs (hA b (B.property.2 hb)).1.lt.ne'
            · exact hba' ▸ hb
          have := hinf (hA a haA).1.le B.property.2
          rw [hfilter, inf_eq_left.2 haB] at this
          simp only [insert_empty, sup'_singleton, id] at this
          exact (hA a haA).1.lt.ne' this
        · exact mem_filter.2 ⟨B.property.2 ha, le_sup' id (mem_insert_of_mem ha)⟩
      right_inv x := by
        refine Subtype.ext ?_
        -- unfold the two structure projections to the join of the filter
        change (insert s {a ∈ A | a ≤ (x : L)}).sup' (insert_nonempty _ _) id = x
        rw [← hinf x.property.1 Subset.rfl, inf_eq_left]
        exact x.property.2.trans (h _ ⟨le_sup' id (mem_insert_self _ _), hle Subset.rfl⟩
          fun _ ha => le_sup' id (mem_insert_of_mem ha)).ge }
    (fun _ _ hBB' => sup'_mono id (insert_subset_insert s hBB') (insert_nonempty _ _))
    fun _ _ hxy _ ha => mem_filter.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.trans hxy⟩

/-- {name}`Finset.IccOrderIsoIccOfCovBy` sends {lean}`B` to the join
$`s \sqcup \bigsqcup_{b \in B} b`. -/
@[simp]
theorem coe_IccOrderIsoIccOfCovBy_apply (hA : ∀ a ∈ A, s ⋖ a ∧ a ≤ t) (hst : s ≤ t)
    (h : ∀ u ∈ Set.Icc s t, (∀ a ∈ A, a ≤ u) → u = t) (B : Set.Icc (∅ : Finset L) A) :
    (IccOrderIsoIccOfCovBy hA hst h B : L) =
      (insert s (B : Finset L)).sup' (insert_nonempty _ _) id := by
  rfl

/-- The inverse of {name}`Finset.IccOrderIsoIccOfCovBy` sends {lean}`x` to the atoms $`a \in A`
below {lean}`x`. -/
@[simp]
theorem coe_IccOrderIsoIccOfCovBy_symm_apply (hA : ∀ a ∈ A, s ⋖ a ∧ a ≤ t) (hst : s ≤ t)
    (h : ∀ u ∈ Set.Icc s t, (∀ a ∈ A, a ≤ u) → u = t) (x : Set.Icc s t) :
    ((IccOrderIsoIccOfCovBy hA hst h).symm x : Finset L) = {a ∈ A | a ≤ (x : L)} := by
  rfl

end Finset
