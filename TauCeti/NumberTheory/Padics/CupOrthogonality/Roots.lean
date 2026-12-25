/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
public import TauCeti.NumberTheory.Padics.CupOrthogonality.TameType
import scripts.DocRoles

set_option doc.verso true

/-!
# Tame types from roots of unity in {name}`PadicAlgCl` $`p`

When {name}`PadicAlgCl` $`p` is a compatible $`O`-algebra ({name}`IsScalarTower` for
$`\mathbb{Z}_p`, $`O` and {name}`PadicAlgCl` $`p`), any predicate $`K` on $`O[X]` that holds
whenever a polynomial vanishes on a finite set $`S` of at most $`N` roots of unity of orders
$`p^a - 1` ($`1 \le a \le r`) is a tame type for $`(p, r, N \cdot r)`
({forward}`TauCeti.Padics.CupOrthogonality.isTameType_of_roots`).

For the definitions {forward_lean (ns := TauCeti.Padics.CupOrthogonality)}`lcmPowSubOne` and
{forward_lean (ns := TauCeti.Padics.CupOrthogonality)}`IsTameType` and their basic API without
importing {name}`PadicAlgCl`, see {module}`TauCeti.NumberTheory.Padics.CupOrthogonality.TameType`.

## Main results

* {forward}`TauCeti.Padics.CupOrthogonality.isTameType_of_roots`: any polynomial predicate holding
  on all polynomials vanishing on a finite set $`S` ($`|S| \le N`) of $`(p^a - 1)`-th roots of unity
  ($`1 \le a \le r`) in {name}`PadicAlgCl` $`p` is a tame type for $`(p, r, N \cdot r)`.

## Provenance

{forward (full := TauCeti.Padics.CupOrthogonality.isTameType_of_roots)}`isTameType_of_roots` is
adapted from the source's theorem of the same name in
[grh/src/New/Congruences/LocalLoss/LocalLattices.lean][LocalLattices] of
[grh-lean](https://github.com/lsernau/grh-lean) (commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC), proved directly via
$`\operatorname{minpoly}(\mathbb{Z}_p, \zeta)` and {name}`IsIntegrallyClosed`
without auxiliary Witt vectors.

[LocalLattices]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/LocalLoss/LocalLattices.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open scoped Polynomial

namespace TauCeti.Padics.CupOrthogonality

/-- *Tame types from roots of unity.* Let {lean}`O` be a commutative $`\mathbb{Z}_p`-algebra such
that {lean}`PadicAlgCl p` is an {lean}`O`-algebra compatible with $`\mathbb{Z}_p`
({lean}`IsScalarTower ℤ_[p] O (PadicAlgCl p)`), and let {lean}`S` be a finite set of at most
{lean}`N` elements of {lean}`PadicAlgCl p`, each satisfying $`y^{p^a - 1} = 1` for some
$`1 \le a \le r`. Any predicate {lean}`K` on $`O[X]` that holds for every polynomial vanishing on
{lean}`S` is a tame type for $`(p, r, N \cdot r)`. -/
theorem isTameType_of_roots {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    [Algebra O (PadicAlgCl p)] [IsScalarTower ℤ_[p] O (PadicAlgCl p)]
    {r N : ℕ} (S : Finset (PadicAlgCl p)) (hcard : S.card ≤ N)
    (hS : ∀ y ∈ S, ∃ a ∈ Finset.Icc 1 r, y ^ (p ^ a - 1) = 1)
    {K : O[X] → Prop} (hK : ∀ Q : O[X], (∀ y ∈ S, Polynomial.aeval y Q = 0) → K Q) :
    IsTameType p r (N * r) K := by
  refine (isTameType_iff p r (N * r) K).mpr ⟨hK _ fun y hy ↦ ?_, ?_⟩
  · obtain ⟨a, ha, hy_pow⟩ := hS y hy
    simp [pow_lcmPowSubOne_eq_one ha hy_pow]
  · obtain ⟨q, hq_monic, hq_deg, hq_zero⟩ :=
      PadicAlgCl.exists_monic_natDegree_le_forall_aeval_eq_zero_of_pow_prime_pow_sub_one_eq_one S hS
    refine ⟨q, hq_monic, hq_deg.trans (Nat.mul_le_mul_right r hcard), hK _ fun y hy ↦ ?_⟩
    rw [Polynomial.aeval_map_algebraMap]
    exact hq_zero y hy

end TauCeti.Padics.CupOrthogonality
