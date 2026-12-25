/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AllowedLoss
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ExceptionalPrimes.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SmallNonsplitPrimes
import scripts.DocRoles

set_option doc.verso true

/-!
# Small nonsplit primes and the loss on admissible data

Let $`D` be admissible data with chain length
{forward_lean (ns := TauCeti.OneSidedBound)}`(m : ℕ) = 2 ^ (D : AdmissibleData _ _ _).e`, $`f`
cyclotomic place labels and long order $`a = x \cdot b`. At a natural number $`p`:

* $`p` is _small nonsplit_ if $`p < x_1` and $`p` does not split in the quadratic base, that is, for
  a prime $`p`, if $`p \in \operatorname{smallNonsplitPrimes}(P.d, x_1)`
  ({name (full := TauCeti.OneSidedBound.smallNonsplitPrimes)}`smallNonsplitPrimes`);
* the _loss_ {forward}`TauCeti.OneSidedBound.AdmissibleData.primeLoss` of $`D` at $`p` is
  $`f a (\log b)^2 / p`, multiplied by $`m` if $`p \equiv \pm1 (\operatorname{mod}(m))`: the generic
  {name (full := TauCeti.OneSidedBound.primeLoss)}`OneSidedBound.primeLoss` on the datum. At a small
  nonsplit prime the allowed loss
  {forward_lean (ns := TauCeti.OneSidedBound.AdmissibleData.IsExceptional)}`allowedLoss` is twice
  the loss
  ({name (full := TauCeti.OneSidedBound.allowedLoss_of_prime_of_lt_of_legendreSym_ne_one)}`allowedLoss_of_prime_of_lt_of_legendreSym_ne_one`).

## Main definitions

* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsSmallNonsplit`
* {forward}`TauCeti.OneSidedBound.AdmissibleData.primeLoss`

## Main results

* {forward}`TauCeti.OneSidedBound.AdmissibleData.isSmallNonsplit_iff_mem_smallNonsplitPrimes`: a
  prime is small nonsplit exactly when it lies in
  {forward_lean (ns := TauCeti.OneSidedBound.AdmissibleData.IsExceptional)}`smallNonsplitPrimes`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.div_le_primeLoss`:
  $`f a (\log b)^2 / p \le \operatorname{loss}(p)`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsExceptional.primeLoss_eq`: the loss at an
  exceptional prime is not amplified.

## References

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/New/UpperBound/Size/ShortColumns.lean][ShortColumns], declarations the source's
small-nonsplit predicate and the source's loss definition, and file
[grh/src/New/UpperBound/Divisibility/JetExponent.lean][JetExponent], declaration the source's lower
bound lemma for the loss.

[ShortColumns]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
[JetExponent]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/JetExponent.lean
-/

public noncomputable section

open Real

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- {lean}`p` is _small nonsplit_: below the second cutoff and not split in the quadratic base. -/
def IsSmallNonsplit (p : ℕ) : Prop := p < D.x₁ ∧ legendreSym P.d p ≠ 1

/-- Unfold the small nonsplit condition. -/
theorem isSmallNonsplit_iff (p : ℕ) :
    D.IsSmallNonsplit p ↔ p < D.x₁ ∧ legendreSym P.d p ≠ 1 := Iff.rfl

/-- A prime is small nonsplit exactly when it lies in the normalization's small-prime set. -/
theorem isSmallNonsplit_iff_mem_smallNonsplitPrimes {p : Nat.Primes} :
    D.IsSmallNonsplit p.val ↔ p ∈ smallNonsplitPrimes P.d D.x₁ :=
  mem_smallNonsplitPrimes.symm

/-- The loss at {lean}`p`: $`f a (\log b)^2 / p`, with $`f` the number of place labels and
$`a = x \cdot b`, multiplied by the chain length {lean}`2 ^ D.e` when $`p \equiv \pm1` modulo it. -/
def primeLoss (p : ℕ) : ℝ :=
  OneSidedBound.primeLoss (2 ^ D.e) (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ) (x * D.b) D.b p

/-- The loss is the generic local loss at the parameters of the datum. -/
theorem primeLoss_def (p : ℕ) : D.primeLoss p =
    OneSidedBound.primeLoss (2 ^ D.e) (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ) (x * D.b) D.b p :=
  (rfl)

/-- The loss is nonnegative. -/
theorem primeLoss_nonneg (p : ℕ) : 0 ≤ D.primeLoss p := OneSidedBound.primeLoss_nonneg _ _ _ _ _

/-- The loss is at least $`f a (\log b)^2 / p`; it is this quantity, multiplied by the chain length
{lean}`2 ^ D.e ≥ 1` when $`p \equiv \pm1` modulo it. -/
theorem div_le_primeLoss (p : ℕ) :
    (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * (x * D.b : ℕ) * log D.b ^ 2 / p ≤
      D.primeLoss p :=
  OneSidedBound.div_le_primeLoss Nat.one_le_two_pow _ _ _ _

/-- At an exceptional prime, which is not $`\pm1` modulo the chain length, the loss is not
amplified. -/
theorem IsExceptional.primeLoss_eq {D : AdmissibleData P vacuumBound x} {p : ℕ}
    (h : D.IsExceptional p) :
    D.primeLoss p = (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * (x * D.b : ℕ) *
      log D.b ^ 2 / p :=
  primeLoss_of_not_dvd _ _ _ (not_or.mpr ⟨h.not_dvd_sub_one, h.not_dvd_add_one⟩)

end TauCeti.OneSidedBound.AdmissibleData
