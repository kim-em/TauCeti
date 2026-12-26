/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import TauCeti.RingTheory.AdicCompletion.CofinalLimit
public import TauCeti.RingTheory.AdicCompletion.Frobenius
public import TauCeti.RingTheory.AdicCompletion.Regular.Basic
public import TauCeti.RingTheory.Perfectoid.Integral.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Completions that are integral perfectoid

Let $`A` be a commutative ring and $`\pi \in A` a nonzerodivisor with $`\pi^p \mid p` such that the
relative Frobenius $`A / \pi \to A / \pi^p`, $`[x] \mapsto [x^p]`, is bijective. No completeness is
assumed. Then the $`\pi`-adic completion {forward_lean}`Â` of $`A` is integral perfectoid. Indeed
{forward_lean}`Â` is complete for the image $`\pi'` of $`\pi`, which stays a nonzerodivisor
({name}`IsRegular.adicCompletion`); reduction identifies $`A / \pi^n` with $`\hat{A} / \pi'^n`
compatibly with $`[x] \mapsto [x^p]`, so the relative Frobenius of {forward_lean}`Â` is bijective
({name}`TauCeti.frobeniusModPow_adicCompletion_bijective_iff`); and the criterion of
Bhatt–Morrow–Scholze applies
({name}`TauCeti.Perfectoid.IsIntegralPerfectoid.of_bijective_frobeniusModPow`).

Česnavičius's criterion is a special case. Let $`B` be an $`A`-algebra in which $`p` is a unit and
in which $`A` is integrally closed, such as $`A[1/p]` when $`A` is $`p`-torsion-free and integrally
closed there. Suppose that Frobenius on $`A / p` is surjective and that $`(\pi^p) = (p)` for some
$`\pi`, or more generally that $`\pi^p \mid p` and $`p \mid \pi^n` for some $`n`. Then $`\pi` is a
nonzerodivisor, relative Frobenius is surjective because $`\pi^p \mid p`, and it is injective
because $`\pi^p \mid y^p` makes $`(y / \pi)^p` lie in $`A`, so that $`y / \pi` is integral over $`A`
and lies in $`A` ({name}`TauCeti.frobeniusModPow_injective`). The $`\pi`-adic and $`p`-adic
completions agree, since $`(\pi)^n \subseteq (p) \subseteq (\pi)`
({name}`AdicCompletion.equivOfPowLe`), so the $`p`-adic completion of $`A` is integral perfectoid.

## Main results

* {forward}`TauCeti.Perfectoid.isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow`:
  the $`\pi`-adic completion of a ring with bijective relative Frobenius $`A / \pi \to A / \pi^p`,
  for a nonzerodivisor $`\pi` with $`\pi^p \mid p`, is integral perfectoid.
* {forward}`TauCeti.Perfectoid.isIntegralPerfectoid_adicCompletion_natCast_of_isIntegrallyClosedIn`:
  if $`A` is integrally closed in an $`A`-algebra in which $`p` is a unit,
  $`\pi^p \mid p \mid \pi^n`, and Frobenius on $`A / p` is surjective, then the $`p`-adic completion
  of $`A` is integral perfectoid.

## References

* K. Česnavičius, _Purity for the Brauer group_, Lemma 4.7.
* B. Bhatt, M. Morrow, P. Scholze, _Integral p-adic Hodge theory_, Lemma 3.10.
-/

public section

open Ideal
open scoped nonZeroDivisors

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] {π : A}

/-- *The completion of a ring with bijective relative Frobenius is integral perfectoid.* Let
$`\pi \in A` be a nonzerodivisor with $`\pi^p \mid p` for which $`A / \pi \to A / \pi^p`,
$`[x] \mapsto [x^p]`, is bijective. Then the {lean}`π`-adic completion of {lean}`A` is integral
perfectoid. -/
theorem isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow (hreg : π ∈ A⁰)
    (h : π ^ p ∣ (p : A)) (hbij : Function.Bijective (frobeniusModPow p h)) :
    IsIntegralPerfectoid p (AdicCompletion (span {π}) A) := by
  set f := algebraMap A (AdicCompletion (span {π}) A)
  have h' : f π ^ p ∣ (p : AdicCompletion (span {π}) A) := by
    simpa using map_dvd f h
  have : IsAdicComplete (span {f π}) (AdicCompletion (span {π}) A) := by
    simpa [map_span] using
      AdicCompletion.isAdicComplete_self (span {π}) (Submodule.fg_span_singleton π)
  have hreg' : f π ∈ (AdicCompletion (span {π}) A)⁰ :=
    isRegular_iff_mem_nonZeroDivisors.mp (isRegular_iff_mem_nonZeroDivisors.mpr hreg).adicCompletion
  exact .of_bijective_frobeniusModPow hreg'
    ((frobeniusModPow_adicCompletion_bijective_iff h h').mpr hbij)

/-- *Česnavičius's completion criterion.* Let {lean}`A` be integrally closed in an {lean}`A`-algebra
{lean}`B` in which {lean}`p` is a unit, for instance $`A[1/p]` when {lean}`A` is
{lean}`p`-torsion-free. Suppose that some $`\pi \in A` has $`\pi^p \mid p` and $`p \mid \pi^n` for
some {lean}`n`, for instance $`(\pi^p) = (p)`, and that Frobenius on $`A / p` is surjective. Then
the {lean}`p`-adic completion of {lean}`A` is integral perfectoid (Česnavičius, _Purity for the
Brauer group_, Lemma 4.7). -/
theorem isIntegralPerfectoid_adicCompletion_natCast_of_isIntegrallyClosedIn {B : Type*}
    [CommRing B] [Algebra A B] [IsIntegrallyClosedIn A B] (hpB : IsUnit (algebraMap A B p))
    (h : π ^ p ∣ (p : A)) {n : ℕ} (hn : (p : A) ∣ π ^ n)
    (hfrob : Function.Surjective fun x : ModP A p ↦ x ^ p) :
    IsIntegralPerfectoid p (AdicCompletion (span {(p : A)}) A) := by
  have hp := (Fact.out : p.Prime)
  -- `π` becomes a unit in `B`, and `π` is a nonzerodivisor of `A` since `A → B` is injective.
  have hπB : IsUnit (algebraMap A B π) := by
    obtain ⟨c, hc⟩ := h
    refine (isUnit_pow_iff hp.ne_zero).mp (isUnit_of_mul_isUnit_left (y := algebraMap A B c) ?_)
    rwa [← map_pow, ← map_mul, ← hc]
  have hreg : π ∈ A⁰ := mem_nonZeroDivisors_iff_right.mpr fun x hx ↦
    IsIntegralClosure.algebraMap_injective A A B <| by
      simpa [hπB.mul_left_eq_zero] using congrArg (algebraMap A B) hx
  have hbij : Function.Bijective (frobeniusModPow p h) :=
    ⟨frobeniusModPow_injective h hπB, (frobeniusModPow_surjective_iff h).mpr fun x ↦
      (((surjective_pow_modP_iff A).mp hfrob) x).imp fun _ ↦ h.trans⟩
  have := isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow hreg h hbij
  refine .of_ringEquiv
    (AdicCompletion.equivOfPowLe (I := span {π}) (J := span {(p : A)}) ⟨n, ?_⟩ ⟨1, ?_⟩).toRingEquiv
  · rw [span_singleton_pow, span_singleton_le_span_singleton]
    exact hn
  · rw [pow_one, span_singleton_le_span_singleton]
    exact (dvd_pow_self π hp.ne_zero).trans h

end TauCeti.Perfectoid
