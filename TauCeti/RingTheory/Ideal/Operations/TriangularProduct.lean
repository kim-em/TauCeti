/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Basic
public import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Triangular products modulo an ideal

Let $`I` be an ideal of a commutative ring and $`\Gamma t`, $`m(t)`, $`\zeta t` elements indexed by
a finite linearly ordered set. If every correction $`\zeta t`, multiplied by the product of the
$`m(t')` with $`t' < t`, lies in $`I`, then the product of the $`\Gamma(t) \cdot m(t) + \zeta(t)` is
congruent modulo $`I` to $`\left(\prod_t \Gamma(t)\right) \cdot \prod_t m(t)`
({forward}`Ideal.prod_mul_add_sub_prod_mul_prod_mem`).

This is how the leading coefficient of a product of polynomials
$`\Gamma(t) \cdot \prod_{j \in P(t)} X(j) + \zeta(t)` is read off modulo the monomials that do not
divide $`\prod_j X j`, when each $`\zeta t` is only known to be negligible after multiplication by
the variables of the earlier factors, as in Ribet's method to first order.

## Provenance

The statement isolates the ideal-theoretic step of
[New.Selmer.coeff\_mul\_prod\_of\_mem\_colon][coeffMulProd] (file
[src/New/Congruences/FirstOrder/FittingBlock.lean][FittingBlock]) in grh-lean
(https://github.com/lsernau/grh-lean, at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), for any ideal of any commutative ring.

[coeffMulProd]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/FittingBlock.lean#L537
[FittingBlock]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/FittingBlock.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace Ideal

/-- *Triangular products modulo an ideal.* If, for every $`t \in s`, the correction $`\zeta t` times
the product of the $`m(t')` with $`t' < t` lies in {lean}`I`, then
$`\prod_t (\Gamma(t) \cdot m(t) + \zeta(t))` is congruent to
$`\left(\prod_t \Gamma(t)\right) \cdot \prod_t m(t)` modulo {lean}`I`: in the expansion, every term
containing some $`\zeta t` contains, for the least such $`t`, all the $`m(t')` with $`t' < t`. -/
theorem prod_mul_add_sub_prod_mul_prod_mem {R ι : Type*} [CommRing R] [LinearOrder ι]
    {I : Ideal R} {Γ m ζ : ι → R} (s : Finset ι)
    (h : ∀ t ∈ s, ζ t * ∏ t' ∈ s with t' < t, m t' ∈ I) :
    ∏ t ∈ s, (Γ t * m t + ζ t) - (∏ t ∈ s, Γ t) * ∏ t ∈ s, m t ∈ I := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    have hfilt (t : ι) (ht : t ∈ s) : {t' ∈ insert a s | t' < t} = {t' ∈ s | t' < t} := by
      simp [Finset.filter_insert, (ha t ht).not_gt]
    have ih' := ih fun t ht ↦ hfilt t ht ▸ h t (Finset.mem_insert_of_mem ht)
    have hfa : {t' ∈ insert a s | t' < a} = s := by
      rw [Finset.filter_insert, ite_eq_right_iff.2 fun h ↦ absurd h (lt_irrefl a),
        Finset.filter_true_of_mem ha]
    have hζ : ζ a * ∏ t ∈ s, m t ∈ I := hfa ▸ h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.prod_insert has]
    have hsplit : (Γ a * m a + ζ a) * ∏ t ∈ s, (Γ t * m t + ζ t) -
        Γ a * (∏ t ∈ s, Γ t) * (m a * ∏ t ∈ s, m t) =
        (Γ a * m a + ζ a) * (∏ t ∈ s, (Γ t * m t + ζ t) - (∏ t ∈ s, Γ t) * ∏ t ∈ s, m t) +
          (∏ t ∈ s, Γ t) * (ζ a * ∏ t ∈ s, m t) := by
      ring
    rw [hsplit]
    exact add_mem (I.mul_mem_left _ ih') (I.mul_mem_left _ hζ)

end Ideal
