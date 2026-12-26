/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.Perfectoid.Integral.Basic

import TauCeti.RingTheory.AdicCompletion.Pow
import scripts.DocRoles

set_option doc.verso true

/-!
# Complete absolutely integrally closed domains are integral perfectoid

Let $`V` be a domain in which every monic polynomial of positive degree has a root
({name}`TauCeti.IsAbsolutelyIntegrallyClosed`), and which is $`p`-adically complete and separated.
Then $`V` is integral perfectoid ({name}`TauCeti.Perfectoid.IsIntegralPerfectoid`). Typical examples
are the $`p`-adically complete valuation rings with algebraically closed fraction field, such as the
ring of integers of $`\mathbb{C}_p` or of the completion of any algebraically closed nonarchimedean
field over $`\mathbb{Q}_p`; with the stability of integral perfectoid rings under products
({name (scope := "TauCeti.RingTheory.Perfectoid.Integral.Pi")}`TauCeti.Perfectoid.IsIntegralPerfectoid.pi`),
so is every product of such rings. On these products, which serve as test objects for $`p`-adic
comparison theorems, Fontaine's map $`\theta : W(V^\flat) \to V` is therefore surjective with
principal kernel. So, over a fixed nonzero integral perfectoid base $`R` such as $`O_C`, tilting is
fully faithful on such $`R`-algebras: their $`R`-algebra homomorphisms correspond to the maps of
tilts compatible with the tilts of the structure maps
({name (scope := "TauCeti.RingTheory.Perfectoid.Integral.FullyFaithful")}`PreTilt.algHomEquiv`).

If $`p = 0` in $`V`, then $`V` has characteristic $`p`, its Frobenius is injective because $`V` is a
domain, and surjective because $`X^p - x` has a root; so $`V` is perfect
({name}`PerfectRing.of_isAbsolutelyIntegrallyClosed`), and perfect rings are integral perfectoid
({name}`TauCeti.Perfectoid.IsIntegralPerfectoid.of_perfectRing`). Otherwise pick $`\pi` with
$`\pi^p = p`. Then $`V` is $`\pi`-adically complete, since $`(\pi)^p = (p)`, and relative Frobenius
$`V / (\pi) \to V / (\pi^p)` is bijective: it is onto because every element is a $`p`-th power, and
injective because $`\pi^p \mid y^p` forces $`\pi \mid y` in an integrally closed domain. This is the
criterion of Bhatt–Morrow–Scholze
({name}`TauCeti.Perfectoid.IsIntegralPerfectoid.of_bijective_frobeniusModPow`).

## Main results

* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.of_isAbsolutelyIntegrallyClosed`: a
  $`p`-adically complete absolutely integrally closed domain is integral perfectoid.

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral p-adic Hodge theory_, Lemma 3.10.
* [grh-lean](https://github.com/lsernau/grh-lean), file
  [src/Lib/PadicComparison/Descent/TestCovers.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/PadicComparison/Descent/TestCovers.lean),
  where products of $`p`-adically complete absolutely integrally closed valuation rings with
  $`p \ne 0` are the $`p`-adic tests; Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open Ideal
open scoped nonZeroDivisors

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [hp : Fact p.Prime] {V : Type*} [CommRing V] [IsDomain V]
  [IsAbsolutelyIntegrallyClosed V] [IsAdicComplete (span {(p : V)}) V]

/-- A {lean}`p`-th root {lean}`π` of a nonzero {lean}`p` in a {lean}`p`-adically complete absolutely
integrally closed domain satisfies the hypotheses of the relative Frobenius criterion
{name}`of_bijective_frobeniusModPow`.
-/
private theorem of_pow_eq_natCast {π : V} (hπ : π ^ p = p) (hp0 : (p : V) ≠ 0) :
    IsIntegralPerfectoid p V := by
  have hdvd : π ^ p ∣ (p : V) := hπ ▸ dvd_rfl
  have : IsAdicComplete (span {π}) V := .of_span_singleton_pow_eq hp.out.ne_zero (by rw [hπ])
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact hp0 (hπ.symm.trans (zero_pow hp.out.ne_zero))
  refine of_bijective_frobeniusModPow (hdvd := hdvd) (mem_nonZeroDivisors_of_ne_zero hπ0)
    ⟨(frobeniusModPow_injective_iff hdvd).mpr fun y ↦
      (IsIntegrallyClosed.pow_dvd_pow_iff hp.out.ne_zero).mp,
    (frobeniusModPow_surjective_iff hdvd).mpr fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq x hp.out.pos
  exact ⟨y, by rw [hy, sub_self]; exact dvd_zero _⟩

variable (p V) in
/-- *A {lean}`p`-adically complete absolutely integrally closed domain is integral perfectoid.* If
$`p \ne 0`, a {lean}`p`-th root $`\pi` of {lean}`p` makes {lean}`V` $`\pi`-adically complete with
bijective relative Frobenius $`V / (\pi) \to V / (\pi^p)`; if $`p = 0`, then {lean}`V` is a perfect
ring of characteristic {lean}`p`. -/
instance (priority := 100) of_isAbsolutelyIntegrallyClosed : IsIntegralPerfectoid p V := by
  by_cases hp0 : (p : V) = 0
  · have : CharP V p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp0
    have : PerfectRing V p := PerfectRing.of_isAbsolutelyIntegrallyClosed V p
    infer_instance
  · obtain ⟨π, hπ⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (p : V) hp.out.pos
    exact of_pow_eq_natCast hπ hp0

end TauCeti.Perfectoid.IsIntegralPerfectoid
