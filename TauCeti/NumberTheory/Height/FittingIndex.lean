/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.ColengthIndex
public import TauCeti.RingTheory.FittingIdeal.ColengthDvd
import scripts.DocRoles

set_option doc.verso true

/-!
# Index bounds from Fitting ideals

Let $`L \iota` be the submodule of vectors integral at the pair $`\iota`. Suppose that at every pair
$`\iota` a finitely generated submodule $`M` of $`V` over the integers at $`\iota`
({name (full := TauCeti.PrimePadicIso.integers)}`PrimePadicIso.integers`) contains the finite
family $`y`, and that the zeroth Fitting ideal of $`M / (M \cap L \iota)` contains
$`\mathcal{l}(\iota)^j` for a natural number $`j` at most the budget $`e \mathcal{l}(\iota)` of the
prime $`\mathcal{l}(\iota)`.
If $`\sum_{\mathcal{l} \in S} e \mathcal{l} \cdot \log \mathcal{l} \le \delta` for every finite set
$`S` of primes, then $`y` has index at most $`\delta`.

The integers at a pair form a valuation ring, so the Fitting ideal condition at $`\iota` is the
colength bound $`M \multimap_{\mathcal{l}(\iota)^j} M \cap L \iota`
({name}`Submodule.colengthDvd_iff_mem_fittingIdeal`), the hypothesis of
{name}`TauCeti.PrimePadicIso.indexLe_of_colengthDvd`. By
{name}`Submodule.exists_mem_fittingIdeal_iff_exists_colengthDvd`, the hypothesis at $`\iota` holds
exactly when the colength bound holds for some submodule containing the family, finitely generated
or not.

## Main results

* {forward}`TauCeti.PrimePadicIso.indexLe_of_mem_fittingIdeal`: the index bound of a finite family
  from Fitting ideal bounds at every pair.

## References

* The folder
  [grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207 (the
  source's theorem indexLe_of_colengthDvd in its namespace New.TwistedLattice, stated with colength
  bounds).
-/

public section

open scoped NNReal

namespace TauCeti.PrimePadicIso

/-- *Index bounds from Fitting ideals.* Let $`e \mathcal{l} \ge 0` be budgets for the primes with
$`\sum_{\mathcal{l} \in S} e \mathcal{l} \cdot \log \mathcal{l} \le \delta` for every finite set
$`S` of primes. Suppose that at every pair $`\iota` some finitely generated
submodule $`M` of {lean}`V` over the integers at $`\iota` ({name}`integers`) contains the family
{lean}`y`, and that
$`\mathcal{l}(\iota)^j \in \operatorname{Fitt}_0(M / (M \cap L \iota))` for a natural number
$`j \le e \mathcal{l}(\iota)`. Then {lean}`y` has index at most {lean}`δ` relative to {lean}`L`. The
submodule $`M` and the exponent $`j` may depend on the pair. -/
theorem indexLe_of_mem_fittingIdeal {V I : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype I] [DecidableEq I] {L : (ι : PrimePadicIso) → Submodule ι.integers V}
    {y : I → V} {δ : ℝ} (e : ℕ → ℝ≥0)
    (hbudget : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∑ p ∈ S, (e p : ℝ) * Real.log p ≤ δ)
    (hlocal : ∀ ι : PrimePadicIso,
      ∃ (M : Submodule ι.integers V) (_ : Module.Finite ι.integers M), (∀ i, y i ∈ M) ∧
        ∃ j : ℕ, (j : ℝ) ≤ e ι.prime ∧
          (ι.prime : ι.integers) ^ j ∈ fittingIdeal ι.integers (M ⧸ (L ι).comap M.subtype) 0) :
    IndexLe L y δ :=
  indexLe_of_colengthDvd e hbudget fun ι ↦
    let ⟨M, _, hy, j, hj, hfit⟩ := hlocal ι
    ⟨M, hy, j, hj, Submodule.colengthDvd_iff_mem_fittingIdeal.2 hfit⟩

end TauCeti.PrimePadicIso
