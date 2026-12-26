/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal
public import TauCeti.RingTheory.Perfectoid.AMax
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt

import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Perfectoid.FontaineTheta
import TauCeti.RingTheory.Perfectoid.Untilt
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius-twisted $`W(S)`-algebra structures on $`A_{\max}` and
{forward_lean (ns := TauCeti.Perfectoid.AMax)}`factorialDvdPowIdeal` quotients

For a perfect ring $`S` of characteristic $`p` and an element $`\varepsilon : S`, precomposing the
canonical structure map from $`W(S)` to $`A_{\max}` with the $`k`-th iterate of Witt vector
Frobenius produces the Frobenius-twisted ring homomorphism
$`\operatorname{frobeniusTwistHom}(p, \varepsilon, k)` from $`W(S)` to $`A_{\max}`.

Because $`p \mid \xi` in $`A_{\max}`, every element of $`(p, \xi)^n` in $`W(S)` maps to a multiple
of $`p^n` in $`A_{\max}`. In particular, $`\operatorname{frobeniusTwistHom}(p, \varepsilon, k)`
sends $`\xi` into $`(p)` and $`\mu = [\varepsilon] - 1` into $`(p^{k + 1})` (hence into $`(p^3)`
once $`2 \le k`). When $`S = \operatorname{PreTilt}(A, p)` for a $`p`-adically complete ring $`A`
with $`p` not a unit in $`A` and Fontaine's map $`\theta` from $`W(A^\flat)` to $`A` surjective with
$`\ker \theta \le (\xi)`, the composite
$`W(A^\flat) \to A_{\max} \to A_{\max} / \operatorname{factorialDvdPowIdeal}(A_{\max})` factors
uniquely through $`\theta`
({forward (full := TauCeti.Perfectoid.AMax.toQuotFactorialDvdPowIdealOfFrobeniusTwist)}`AMax.toQuotFactorialDvdPowIdealOfFrobeniusTwist`).
If moreover $`A` is integral perfectoid and $`x \mapsto x^p` is surjective on $`A`, then for any
$`y : A` with $`p \mid y^N` this quotient map kills $`y` whenever $`N \le p^k`.

## Main definitions and results

* {forward}`TauCeti.Perfectoid.AMax.natCast_pow_dvd_algebraMap_of_mem_span_pow`,
  {forward}`TauCeti.Perfectoid.AMax.natCast_dvd_algebraMap_of_mem_span`: elements of $`(p, \xi)^n`
  (resp. $`(p, \xi)`) in $`W(S)` map to multiples of $`p^n` (resp. $`p`) in $`A_{\max}`.
* {forward}`TauCeti.Perfectoid.AMax.frobeniusTwistHom`: the $`k`-fold Frobenius-twisted homomorphism
  from $`W(S)` to $`A_{\max}`, with
  {forward (full := TauCeti.Perfectoid.AMax.frobeniusTwistHom_apply)}`frobeniusTwistHom_apply`,
  {forward (full := TauCeti.Perfectoid.AMax.frobeniusTwistHom_eq_iterate_frobenius)}`frobeniusTwistHom_eq_iterate_frobenius`,
  {forward (full := TauCeti.Perfectoid.AMax.frobeniusTwistHom_zero)}`frobeniusTwistHom_zero`,
  {forward (full := TauCeti.Perfectoid.AMax.frobeniusTwistHom_teichmuller)}`frobeniusTwistHom_teichmuller`,
  {forward (full := TauCeti.Perfectoid.AMax.frobenius_frobeniusTwistHom)}`frobenius_frobeniusTwistHom`,
  and
  {forward (full := TauCeti.Perfectoid.AMax.frobeniusTwistHom_comm_of_comm)}`frobeniusTwistHom_comm_of_comm`.
* {forward}`TauCeti.Perfectoid.AMax.natCast_dvd_frobeniusTwistHom_xi`: $`p` divides the image of
  $`\xi` under $`\operatorname{frobeniusTwistHom}(p, \varepsilon, k)`.
* {forward}`TauCeti.Perfectoid.AMax.natCast_pow_dvd_frobeniusTwistHom_mu`: $`p^{k + 1}` divides the
  image of $`\mu` under $`\operatorname{frobeniusTwistHom}(p, \varepsilon, k)`.
* {forward}`TauCeti.Perfectoid.AMax.toQuotFactorialDvdPowIdealOfFrobeniusTwist`: the induced ring
  homomorphism from $`A` to the quotient of $`A_{\max}` by {name}`TauCeti.factorialDvdPowIdeal` of
  $`A_{\max}` factoring through Fontaine's map $`\theta`, with
  {forward (full := TauCeti.Perfectoid.AMax.toQuotFactorialDvdPowIdealOfFrobeniusTwist_fontaineTheta)}`toQuotFactorialDvdPowIdealOfFrobeniusTwist_fontaineTheta`,
  {forward (full := TauCeti.Perfectoid.AMax.toQuotFactorialDvdPowIdealOfFrobeniusTwist_unique)}`toQuotFactorialDvdPowIdealOfFrobeniusTwist_unique`,
  and
  {forward (full := TauCeti.Perfectoid.AMax.toQuotFactorialDvdPowIdealOfFrobeniusTwist_untilt)}`toQuotFactorialDvdPowIdealOfFrobeniusTwist_untilt`.
* {forward}`TauCeti.Perfectoid.AMax.toQuotFactorialDvdPowIdealOfFrobeniusTwist_eq_zero_of_dvd_pow`:
  for integral perfectoid $`A` with surjective $`p`-th power map, if $`p \mid y^N` and $`N \le p^k`,
  then
  {forward (full := TauCeti.Perfectoid.AMax.toQuotFactorialDvdPowIdealOfFrobeniusTwist)}`toQuotFactorialDvdPowIdealOfFrobeniusTwist`
  kills $`y`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicComparison/Crystalline/ComparisonMap.lean][ComparisonMap]
(the source's map from the integers to the PD quotient, its evaluation lemma on untilts,
the source's existence result for the crystalline period algebra).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ComparisonMap]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Crystalline/ComparisonMap.lean
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid.AMax

section General

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p] (ε : S)

/-- Elements of $`(p, \xi)^n` in $`W(S)` map to multiples of $`p^n` in $`A_{\max}`. -/
theorem natCast_pow_dvd_algebraMap_of_mem_span_pow {n : ℕ} {a : WittVector p S}
    (ha : a ∈ Ideal.span {(p : WittVector p S), xi p ε} ^ n) :
    (p : AMax p ε) ^ n ∣ algebraMap (WittVector p S) (AMax p ε) a := by
  have hle : Ideal.span {(p : WittVector p S), xi p ε} ≤
      (Ideal.span {(p : AMax p ε)}).comap (algebraMap (WittVector p S) (AMax p ε)) := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, Ideal.mem_comap, map_natCast]
      exact Ideal.subset_span rfl
    · rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton, ← natCast_mul_xiDivP p ε]
      exact dvd_mul_right _ _
  have hpow : Ideal.span {(p : WittVector p S), xi p ε} ^ n ≤
      (Ideal.span {(p : AMax p ε)} ^ n).comap (algebraMap (WittVector p S) (AMax p ε)) :=
    (pow_le_pow_left hle n).trans (Ideal.le_comap_pow _ n)
  simpa only [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hpow ha

/-- Elements of $`(p, \xi)` in $`W(S)` map to multiples of {lean}`p` in $`A_{\max}`. -/
theorem natCast_dvd_algebraMap_of_mem_span {a : WittVector p S}
    (ha : a ∈ Ideal.span {(p : WittVector p S), xi p ε}) :
    (p : AMax p ε) ∣ algebraMap (WittVector p S) (AMax p ε) a := by
  simpa only [pow_one] using
    natCast_pow_dvd_algebraMap_of_mem_span_pow p ε (n := 1) (by simpa only [pow_one] using ha)

/-- The {lean}`k`-fold Frobenius-twisted ring homomorphism from $`W(S)` to $`A_{\max}`, sending $`a`
to $`\operatorname{algebraMap}(\varphi^k(a))`. -/
noncomputable def frobeniusTwistHom (k : ℕ) : WittVector p S →+* AMax p ε :=
  (algebraMap (WittVector p S) (AMax p ε)).comp ((frobeniusEquiv p S ^ k : _ ≃+* _).toRingHom)

/-- Evaluation of {lean}`frobeniusTwistHom p ε k`. -/
@[simp]
theorem frobeniusTwistHom_apply (k : ℕ) (a : WittVector p S) :
    frobeniusTwistHom p ε k a =
      algebraMap (WittVector p S) (AMax p ε) (((frobeniusEquiv p S)^[k]) a) := by
  simp [frobeniusTwistHom]

/-- {lean}`frobeniusTwistHom p ε k` agrees with the {lean}`k`-th iterate of {name}`AMax.frobenius`
applied to {name}`algebraMap`. -/
theorem frobeniusTwistHom_eq_iterate_frobenius (k : ℕ) (a : WittVector p S) :
    frobeniusTwistHom p ε k a =
      ((frobenius p ε)^[k]) (algebraMap (WittVector p S) (AMax p ε) a) := by
  rw [frobeniusTwistHom_apply]
  exact Function.Semiconj.iterate_right (fun x ↦ (frobenius_algebraMap p ε x).symm) k a

/-- At $`k = 0`, {name}`frobeniusTwistHom` is the canonical structure map from $`W(S)` to
$`A_{\max}`. -/
@[simp]
theorem frobeniusTwistHom_zero :
    frobeniusTwistHom p ε 0 = algebraMap (WittVector p S) (AMax p ε) := by
  ext a
  simp

-- Not `@[simp]`: `simp` already derives this from `frobeniusTwistHom_apply`,
-- `WittVector.frobeniusEquiv_apply`, `WittVector.iterate_frobenius_teichmuller`, and `map_pow`.
/-- On a Teichmüller lift $`[t]`, {lean}`frobeniusTwistHom p ε k` evaluates to
$`\operatorname{algebraMap}([t])^{p^k}`. -/
theorem frobeniusTwistHom_teichmuller (k : ℕ) (t : S) :
    frobeniusTwistHom p ε k (teichmuller p t) =
      algebraMap (WittVector p S) (AMax p ε) (teichmuller p t) ^ p ^ k := by
  simp only [frobeniusTwistHom_apply, WittVector.frobeniusEquiv_apply,
    iterate_frobenius_teichmuller, map_pow]

/-- {name}`AMax.frobenius` intertwines {lean}`frobeniusTwistHom p ε k` with Witt vector Frobenius.
-/
theorem frobenius_frobeniusTwistHom (k : ℕ) (a : WittVector p S) :
    frobenius p ε (frobeniusTwistHom p ε k a) =
      frobeniusTwistHom p ε k (frobeniusEquiv p S a) := by
  simp only [frobeniusTwistHom_apply, frobenius_algebraMap, Function.iterate_succ_apply',
    ← Function.iterate_succ_apply]

/-- Any pair of endomorphisms $`(\sigma, \tau)` on $`(W(S), A_{\max})` compatible with
{name}`algebraMap` such that {lean}`σ` commutes with Witt vector Frobenius is also intertwined by
{lean}`frobeniusTwistHom p ε k`. -/
theorem frobeniusTwistHom_comm_of_comm (k : ℕ) {σ : WittVector p S →+* WittVector p S}
    {τ : AMax p ε →+* AMax p ε}
    (hσ : ∀ a, σ (frobeniusEquiv p S a) = frobeniusEquiv p S (σ a))
    (hτ : ∀ a, τ (algebraMap (WittVector p S) (AMax p ε) a) =
      algebraMap (WittVector p S) (AMax p ε) (σ a)) (a : WittVector p S) :
    τ (frobeniusTwistHom p ε k a) = frobeniusTwistHom p ε k (σ a) := by
  rw [frobeniusTwistHom_apply, hτ, Function.Semiconj.iterate_right hσ k a, frobeniusTwistHom_apply]

/-- For every $`k : \mathbb{N}`, {lean}`p` divides the image of $`\xi` under
{lean}`frobeniusTwistHom p ε k`. -/
theorem natCast_dvd_frobeniusTwistHom_xi (k : ℕ) :
    (p : AMax p ε) ∣ frobeniusTwistHom p ε k (xi p ε) := by
  rw [frobeniusTwistHom_eq_iterate_frobenius, ← natCast_mul_xiDivP, iterate_map_mul,
    Function.iterate_fixed (map_natCast (frobenius p ε) p) k]
  exact dvd_mul_right _ _

/-- For every $`k : \mathbb{N}`, $`p^{k + 1}` divides the image of $`\mu = [\varepsilon] - 1` under
{lean}`frobeniusTwistHom p ε k`. -/
theorem natCast_pow_dvd_frobeniusTwistHom_mu (k : ℕ) :
    (p : AMax p ε) ^ (k + 1) ∣ frobeniusTwistHom p ε k (mu p ε) := by
  have hbase : teichmuller p ε - 1 ∈ Ideal.span {(p : WittVector p S), xi p ε} := by
    rw [← mu_eq, mu_eq_xi_mul_frobeniusEquiv_symm]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hpow := Ideal.pow_pow_sub_pow_pow_mem_pow_succ (n := p)
    (Ideal.subset_span (Set.mem_insert (p : WittVector p S) _)) (Commute.all _ _) hbase k
  rw [frobeniusTwistHom_apply, iterate_frobeniusEquiv_mu, mu_eq, map_pow]
  simpa only [one_pow] using natCast_pow_dvd_algebraMap_of_mem_span_pow p ε hpow

end General

section FactorialDvdPowQuotient

variable (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] (ε : PreTilt A p)

/-- The ring homomorphism from $`A` to the quotient of $`A_{\max}` by
{name}`TauCeti.factorialDvdPowIdeal` of $`A_{\max}` induced by {lean}`frobeniusTwistHom p ε k` via
Fontaine's surjection $`\theta` from $`W(A^\flat)` to $`A`. -/
noncomputable def toQuotFactorialDvdPowIdealOfFrobeniusTwist (k : ℕ)
    (hθ_surj : Function.Surjective (WittVector.fontaineTheta A p))
    (hker : RingHom.ker (WittVector.fontaineTheta A p) ≤ Ideal.span {xi p ε}) :
    A →+* AMax p ε ⧸ TauCeti.factorialDvdPowIdeal (AMax p ε) :=
  RingHom.liftOfSurjective (WittVector.fontaineTheta A p) hθ_surj
    ⟨(Ideal.Quotient.mk (TauCeti.factorialDvdPowIdeal (AMax p ε))).comp
        (frobeniusTwistHom p ε k), by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (hker ha)
      rw [RingHom.mem_ker, RingHom.comp_apply, map_mul]
      exact TauCeti.mk_factorialDvdPowIdeal_eq_zero_of_natCast_dvd
        (dvd_mul_of_dvd_left (natCast_dvd_frobeniusTwistHom_xi p ε k) _)⟩

/-- {name}`toQuotFactorialDvdPowIdealOfFrobeniusTwist` composed with {name}`fontaineTheta` is
{name}`frobeniusTwistHom` modulo {name}`factorialDvdPowIdeal`. -/
@[simp]
theorem toQuotFactorialDvdPowIdealOfFrobeniusTwist_fontaineTheta (k : ℕ)
    (hθ_surj : Function.Surjective (WittVector.fontaineTheta A p))
    (hker : RingHom.ker (WittVector.fontaineTheta A p) ≤ Ideal.span {xi p ε})
    (a : WittVector p (PreTilt A p)) :
    toQuotFactorialDvdPowIdealOfFrobeniusTwist p ε k hθ_surj hker (WittVector.fontaineTheta A p a) =
      Ideal.Quotient.mk (TauCeti.factorialDvdPowIdeal (AMax p ε))
        (frobeniusTwistHom p ε k a) :=
  RingHom.liftOfSurjective_comp_apply (WittVector.fontaineTheta A p) hθ_surj _ a

/-- Uniqueness of {name}`toQuotFactorialDvdPowIdealOfFrobeniusTwist`: any ring homomorphism out of
{lean}`A` whose precomposition with {lean}`fontaineTheta A p` agrees with
{lean}`frobeniusTwistHom p ε k` modulo {name}`factorialDvdPowIdeal` equals
{name}`toQuotFactorialDvdPowIdealOfFrobeniusTwist`. -/
theorem toQuotFactorialDvdPowIdealOfFrobeniusTwist_unique (k : ℕ)
    (hθ_surj : Function.Surjective (WittVector.fontaineTheta A p))
    (hker : RingHom.ker (WittVector.fontaineTheta A p) ≤ Ideal.span {xi p ε})
    (g : A →+* AMax p ε ⧸ TauCeti.factorialDvdPowIdeal (AMax p ε))
    (hg : ∀ a, g (WittVector.fontaineTheta A p a) =
      Ideal.Quotient.mk (TauCeti.factorialDvdPowIdeal (AMax p ε))
        (frobeniusTwistHom p ε k a)) :
    g = toQuotFactorialDvdPowIdealOfFrobeniusTwist p ε k hθ_surj hker := by
  ext x
  obtain ⟨a, rfl⟩ := hθ_surj x
  rw [hg, toQuotFactorialDvdPowIdealOfFrobeniusTwist_fontaineTheta]

/-- On an untilt {lean}`t.untilt`, {name}`toQuotFactorialDvdPowIdealOfFrobeniusTwist` evaluates to
the class of $`\operatorname{algebraMap}([t])^{p^k}`. -/
@[simp]
theorem toQuotFactorialDvdPowIdealOfFrobeniusTwist_untilt (k : ℕ)
    (hθ_surj : Function.Surjective (WittVector.fontaineTheta A p))
    (hker : RingHom.ker (WittVector.fontaineTheta A p) ≤ Ideal.span {xi p ε})
    (t : PreTilt A p) :
    toQuotFactorialDvdPowIdealOfFrobeniusTwist p ε k hθ_surj hker t.untilt =
      Ideal.Quotient.mk (TauCeti.factorialDvdPowIdeal (AMax p ε))
        (algebraMap (WittVector p (PreTilt A p)) (AMax p ε) (teichmuller p t) ^ p ^ k) := by
  rw [← WittVector.fontaineTheta_teichmuller (R := A) (p := p) t,
    toQuotFactorialDvdPowIdealOfFrobeniusTwist_fontaineTheta, frobeniusTwistHom_teichmuller]

/-- If {lean}`A` is integral perfectoid with every element admitting a {lean}`p`-th root,
$`\ker \theta \le (\xi)`, and $`p \mid y^N` in {lean}`A`, then
{lean}`toQuotFactorialDvdPowIdealOfFrobeniusTwist p ε k` kills {lean}`y` whenever $`N \le p^k`. -/
theorem toQuotFactorialDvdPowIdealOfFrobeniusTwist_eq_zero_of_dvd_pow [IsIntegralPerfectoid p A]
    (k N : ℕ) (hk : N ≤ p ^ k)
    (hker : RingHom.ker (WittVector.fontaineTheta A p) ≤ Ideal.span {xi p ε})
    (hroot : Function.Surjective fun x : A ↦ x ^ p)
    {y : A} (hy : (p : A) ∣ y ^ N) :
    toQuotFactorialDvdPowIdealOfFrobeniusTwist p ε k
      IsIntegralPerfectoid.surjective_fontaineTheta hker y = 0 := by
  have hξ₀ : ((xi p ε).coeff 0).untilt ∣ (p : A) :=
    WittVector.untilt_coeff_zero_dvd_natCast hker hroot
  obtain ⟨t, rfl⟩ := PreTilt.untilt_surjective hroot y
  rw [toQuotFactorialDvdPowIdealOfFrobeniusTwist_untilt, ← map_pow, ← map_pow]
  have hdvd_untilt : ((xi p ε).coeff 0).untilt ∣ (t ^ p ^ k).untilt := by
    rw [map_pow]
    exact hξ₀.trans (hy.trans (pow_dvd_pow _ hk))
  have hdvd : (xi p ε).coeff 0 ∣ t ^ p ^ k :=
    (IsIntegralPerfectoid.dvd_iff_untilt_dvd hξ₀).mpr hdvd_untilt
  exact TauCeti.mk_factorialDvdPowIdeal_eq_zero_of_natCast_dvd
    (natCast_dvd_algebraMap_of_mem_span p ε
      (WittVector.teichmuller_mem_span_natCast_of_coeff_zero_dvd
        (_root_.frobeniusEquiv (PreTilt A p) p).surjective hdvd))

end FactorialDvdPowQuotient

end TauCeti.Perfectoid.AMax
