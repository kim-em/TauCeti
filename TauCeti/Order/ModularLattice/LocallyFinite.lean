/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms.Finite
public import Mathlib.Order.ModularLattice
import TauCeti.Order.Interval.Finset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak upper modularity in locally finite lattices

A lattice is _weakly upper modular_ ({name}`IsWeakUpperModularLattice`) when $`a \sqcup b` covers
$`a` and $`b` whenever $`a` and $`b` both cover $`a \sqcap b`; this is Stanley's definition of a
semimodular lattice. It is _upper modular_ ({name}`IsUpperModularLattice`) when $`b` is covered by
$`a \sqcup b` as soon as $`a` covers $`a \sqcap b`. Mathlib proves that upper modularity implies
weak upper modularity. This file proves the converse for locally finite lattices, so that the two
notions of semimodularity agree there, and results such as Rota's sign theorem for the Möbius
function apply under either hypothesis.

## Main results

* {forward}`TauCeti.isUpperModularLattice_of_isWeakUpperModularLattice`: a locally finite weakly
  upper modular lattice is upper modular.
* {forward}`TauCeti.isUpperModularLattice_iff_isWeakUpperModularLattice`: for locally finite
  lattices the two notions agree.

## Implementation notes

Given $`a \sqcap b \lessdot a` with $`a \sqcap b < b`, pick $`c` with
$`a \sqcap b \lessdot c \le b`. Then $`a` and $`c` both cover $`a \sqcap c = a \sqcap b`, so
$`c \lessdot a \sqcup c`, and $`(a \sqcup c) \sqcap b = c`. The pair $`(a \sqcup c, b)` satisfies
the same hypothesis with the strictly smaller interval $`[c, b]` in place of $`[a \sqcap b, b]`, and
has the same join $`a \sqcup b`; induction on the size of this interval concludes. This avoids the
detour of \[EC1, Prop. 3.3.2\] through gradings and submodularity of the rank.

## References

* \[EC1\] R. P. Stanley, _Enumerative Combinatorics, Volume 1_, 2nd ed., Cambridge University
  Press, 2012, §3.3 and Proposition 3.3.2.
-/

public section

open Finset

variable {α : Type*} [Lattice α] [LocallyFiniteOrder α]

namespace TauCeti

/-- In a locally finite lattice, Stanley's semimodularity implies upper semimodularity: if
$`a \sqcup b` covers $`a` and $`b` whenever $`a` and $`b` both cover $`a \sqcap b`, then
$`a \sqcap b \lessdot a` implies $`b \lessdot a \sqcup b`. -/
theorem isUpperModularLattice_of_isWeakUpperModularLattice [IsWeakUpperModularLattice α] :
    IsUpperModularLattice α where
  covBy_sup_of_inf_covBy {a b} h := by
    induction hn : #(Icc (a ⊓ b) b) using Nat.strong_induction_on generalizing a with
    | _ n ih =>
    obtain hm | hm := (inf_le_right : a ⊓ b ≤ b).eq_or_lt
    · -- If `a ⊓ b = b`, then `b ≤ a`, so `a ⊔ b = a` and the hypothesis is the claim.
      rw [inf_eq_right] at hm
      rw [inf_eq_right.2 hm] at h
      rwa [sup_eq_left.2 hm]
    -- Otherwise choose `c` with `a ⊓ b ⋖ c ≤ b`; then `a ⊓ c = a ⊓ b`, and `c ⋖ a ⊔ c`.
    obtain ⟨c, hmc, hcb⟩ := exists_covBy_le_of_lt hm
    have hac : a ⊓ c = a ⊓ b := le_antisymm (inf_le_inf_left _ hcb) (le_inf inf_le_left hmc.le)
    have hc : c ⋖ a ⊔ c :=
      covBy_sup_of_inf_covBy_of_inf_covBy_right (hac ▸ h) (hac ▸ hmc)
    -- `(a ⊔ c) ⊓ b` lies between `c` and `a ⊔ c`, and is not `a ⊔ c` since `a ≰ b`.
    have hab : ¬a ≤ b := fun hab => h.lt.ne (inf_eq_left.2 hab)
    have hcb' : (a ⊔ c) ⊓ b = c := by
      refine ((hc.eq_or_eq (le_inf le_sup_right hcb) inf_le_left).resolve_right fun h' => hab ?_)
      exact le_sup_left.trans (h' ▸ inf_le_right)
    have := ih _ (hn ▸ card_Icc_lt_card_Icc_left inf_le_right hmc.lt le_rfl) (a := a ⊔ c)
      (hcb'.symm ▸ hc) (by rw [hcb'])
    rwa [sup_assoc, sup_eq_right.2 hcb] at this

/-- In a locally finite lattice, upper semimodularity ($`a \sqcap b \lessdot a` implies
$`b \lessdot a \sqcup b`) is equivalent to Stanley's semimodularity ($`a \sqcap b \lessdot a` and
$`a \sqcap b \lessdot b` imply $`a \lessdot a \sqcup b`). -/
theorem isUpperModularLattice_iff_isWeakUpperModularLattice :
    IsUpperModularLattice α ↔ IsWeakUpperModularLattice α :=
  ⟨fun _ => inferInstance, fun _ => isUpperModularLattice_of_isWeakUpperModularLattice⟩

end TauCeti
