/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Parabolic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Minimal representatives of the cosets $`W_J w`

For a Coxeter system $`cs` and a set $`J` of simple generators, minimality is phrased for the left
cosets $`u W_J` of the standard parabolic subgroup $`W_J`, given by {name}`CoxeterSystem.parabolic`
applied to $`cs` and $`J` ({name}`CoxeterSystem.IsMinimalCosetRep` for $`J` and $`u`). The minimal
elements of the right cosets $`W_J w`, which are Kostant's representatives $`{}^J W` when $`W_J` is
the Weyl group of a Levi subgroup, are therefore the $`w` with $`w^{-1}` minimal in the sense of
{name}`CoxeterSystem.IsMinimalCosetRep` for $`cs` and $`J`. This file restates that condition on
$`w` itself:

* $`w` is no longer than any element $`u w` of its coset $`W_J w`
  ({forward}`CoxeterSystem.isMinimalCosetRep_inv_iff`), because length is invariant under inversion;
* equivalently, no simple reflection of $`J` is a left descent of $`w`
  ({forward}`CoxeterSystem.isMinimalCosetRep_inv_iff_forall_not_isLeftDescent`).

With {name}`CoxeterSystem.existsUnique_mem_parabolic_mul` and
{name}`CoxeterSystem.length_mul_of_forall_not_isLeftDescent`, every element factors uniquely as
$`u v` with $`u \in W_J` and $`v` minimal in $`W_J v`, and then $`\ell(u v) = \ell(u) + \ell(v)`.

Below the length of a minimal element of a coset $`W_J w`, every length is that of another one
({forward}`CoxeterSystem.exists_isMinimalCosetRep_inv_length_eq_of_le`).

## Main results

* {forward}`CoxeterSystem.isMinimalCosetRep_inv_iff`: $`w^{-1}` is minimal in $`w^{-1} W_J` exactly
  when $`\mathcal{l}(w) \le \mathcal{l}(u \cdot w)` for every $`u \in W_J`.
* {forward}`CoxeterSystem.isMinimalCosetRep_inv_iff_forall_not_isLeftDescent`: exactly when no
  simple reflection of $`J` is a left descent of $`w`.
* {forward}`CoxeterSystem.exists_isMinimalCosetRep_inv_length_eq_of_le`: the lengths of the minimal
  elements of the cosets $`W_J w` have no gaps.

## References

* A. Björner and F. Brenti, _Combinatorics of Coxeter Groups_, Springer GTM 231 (2005),
  Section 2.4.
* J. E. Humphreys, _Reflection Groups and Coxeter Groups_, CUP (1990), Section 1.10.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {J : Set B}

/-- $`w^{-1}` is the minimal representative of its coset $`w^{-1} W_J` exactly when no simple
reflection of {lean}`J` is a left descent of {lean}`w`. -/
theorem isMinimalCosetRep_inv_iff_forall_not_isLeftDescent {w : W} :
    cs.IsMinimalCosetRep J w⁻¹ ↔ ∀ j ∈ J, ¬ cs.IsLeftDescent w j := by
  simp only [cs.isMinimalCosetRep_iff, cs.isRightDescent_inv_iff]

/-- *Minimal elements of the cosets $`W_J w`.* $`w^{-1}` is the minimal representative of its coset
$`w^{-1} W_J` exactly when {lean}`w` is no longer than any element $`u w` of its coset $`W_J w`. -/
theorem isMinimalCosetRep_inv_iff {w : W} :
    cs.IsMinimalCosetRep J w⁻¹ ↔ ∀ u ∈ cs.parabolic J, cs.length w ≤ cs.length (u * w) := by
  rw [isMinimalCosetRep_inv_iff_forall_not_isLeftDescent]
  refine ⟨fun h u hu ↦ ?_, fun h j hj hdesc ↦ ?_⟩
  · rw [cs.length_mul_of_forall_not_isLeftDescent hu h]
    exact Nat.le_add_left _ _
  · have := h _ (cs.simple_mem_parabolic hj)
    have := cs.isLeftDescent_iff.mp hdesc
    omega

/-- *The lengths of the minimal elements of the cosets $`W_J w` have no gaps.* Below the length
of any such minimal element, every length is the length of another one, obtained by deleting
right descents ({name}`CoxeterSystem.IsMinimalCosetRep.simple_mul_of_isLeftDescent`). -/
theorem exists_isMinimalCosetRep_inv_length_eq_of_le {w : W} (hw : cs.IsMinimalCosetRep J w⁻¹)
    {k : ℕ} (hk : k ≤ cs.length w) : ∃ v, cs.IsMinimalCosetRep J v⁻¹ ∧ cs.length v = k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing w with
  | zero => exact ⟨w, hw, hd⟩
  | succ d ih =>
    have hne : w ≠ 1 := by
      rintro rfl
      simp at hd
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
    have hmin : cs.IsMinimalCosetRep J (w * cs.simple i)⁻¹ := by
      rw [mul_inv_rev, cs.inv_simple]
      exact hw.simple_mul_of_isLeftDescent cs (cs.isLeftDescent_inv_iff.mpr hi)
    have h := cs.isRightDescent_iff.mp hi
    exact ih hmin (by omega) (by omega)

end CoxeterSystem
