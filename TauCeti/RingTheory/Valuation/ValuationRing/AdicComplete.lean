/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.AdicCompletion.BoundedQuotient
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Localizations of adically complete valuation rings

Let $`V` be a valuation ring and $`a \in V` such that $`V` is $`a`-adically complete. For a prime
$`\mathfrak{q} \ni a`, every element outside $`\mathfrak{q}` divides every element of
$`\mathfrak{q}`, in particular $`a`. So multiplication by $`a` maps the localization
$`V_{\mathfrak{q}}` into $`V`, and $`V_{\mathfrak{q}}` is again $`a`-adically complete. The prime
$`\mathfrak{q} = 0` must be excluded when $`a \ne 0`: the fraction field is not $`a`-adically
separated.

Conversely, if $`V` is $`\pi`-adically separated then every nonzero prime of $`V` contains $`\pi`:
an element outside a prime $`\mathfrak{q}` has all its powers outside $`\mathfrak{q}`, so they all
divide every element of $`\mathfrak{q}`.

These are the completeness statements needed to localize integral perfectoid valuation rings at
their nonzero primes, for instance at the height-one prime $`\sqrt{pV}`.

## Main results

* {forward}`TauCeti.ValuationRing.isAdicComplete_of_isLocalization_atPrime`: the localization of an
  $`a`-adically complete valuation ring at a prime containing $`a` is $`a`-adically complete.
* {forward}`TauCeti.PreValuationRing.mem_of_isHausdorff_of_ne_bot`: in a $`\pi`-adically separated
  valuation ring, every nonzero prime contains $`\pi`.

## References

* K. Česnavičius, P. Scholze, _Purity for flat cohomology_, proof of Proposition 2.1.9, last
  paragraph and footnote 8.
-/

public section

open Ideal

namespace TauCeti

namespace ValuationRing

variable {V : Type*} [CommRing V] [IsDomain V] [_root_.ValuationRing V]

/-- *Localizations of complete valuation rings are complete.* If a valuation ring {lean}`V` is
{lean}`a`-adically complete, then so is its localization at any prime $`\mathfrak{q}` containing
{lean}`a`. -/
theorem isAdicComplete_of_isLocalization_atPrime {a : V} [IsAdicComplete (span {a}) V]
    {q : Ideal V} [q.IsPrime] (ha : a ∈ q) (S : Type*) [CommRing S] [Algebra V S]
    [IsLocalization.AtPrime S q] : IsAdicComplete (span {algebraMap V S a}) S :=
  IsLocalization.isAdicComplete_of_forall_dvd q.primeCompl_le_nonZeroDivisors
    (fun _ hs ↦ PreValuationRing.dvd_of_mem_of_notMem ha hs) S

end ValuationRing

namespace PreValuationRing

variable {R : Type*} [CommRing R] [PreValuationRing R]

/-- In a ring with total divisibility which is {lean}`π`-adically separated, every nonzero prime
contains {lean}`π`. -/
theorem mem_of_isHausdorff_of_ne_bot {π : R} [IsHausdorff (span {π}) R] {q : Ideal R}
    [q.IsPrime] (hq : q ≠ ⊥) : π ∈ q := by
  by_contra hπ
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq
  -- Every power of `π` lies outside `q`, so divides `x`.
  refine hx0 (IsHausdorff.haus ‹_› x fun n ↦ SModEq.zero.mpr ?_)
  rw [span_singleton_pow, smul_eq_mul, mul_top, mem_span_singleton]
  exact dvd_of_mem_of_notMem hx fun h ↦ hπ (‹q.IsPrime›.mem_of_pow_mem n h)

end PreValuationRing

end TauCeti
