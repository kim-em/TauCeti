/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.Untilt
public import TauCeti.Algebra.Ring.NonZeroDivisors
public import TauCeti.RingTheory.AdicCompletion.Frobenius
public import TauCeti.RingTheory.Jacobson.Associated
public import TauCeti.RingTheory.Perfection
import scripts.DocRoles

set_option doc.verso true

/-!
# Approximation and divisibility along the untilt map

Let $`p` be a prime and $`A` a $`(p)`-adically complete commutative ring in which $`p` is not a
unit, so Mathlib's tilt $`\operatorname{PreTilt}(A, p)` and multiplicative untilt map
{name}`PreTilt.untilt`, a monoid hom $`\operatorname{PreTilt}(A, p) \to A`, are defined.

Under the hypotheses of Bhatt–Morrow–Scholze, _Integral $`p`-adic Hodge theory_, Lemmas 3.9 and
3.10(ii) — $`A` is $`\pi`-adically complete with $`\pi^p \mid p` and surjective relative Frobenius
$`A / (\pi) \to A / (\pi^p)` — every element of $`A` agrees modulo $`\pi p` with
{name}`PreTilt.untilt` of $`f` for some $`f \in \operatorname{PreTilt}(A, p)`. In particular, a unit
multiple of $`\pi` lies in the image of {name}`PreTilt.untilt` and therefore admits compatible
$`p`-power roots in $`A`.

When $`\varpi \in \operatorname{PreTilt}(A, p)` has a nonzerodivisor untilt
$`\operatorname{untilt}(\varpi) \in A^0`, $`\varpi` is a nonzerodivisor of
$`\operatorname{PreTilt}(A, p)`. If moreover $`\operatorname{untilt}(\varpi)^p \mid p` and relative
Frobenius $`A / (\operatorname{untilt}(\varpi)) \to A / (\operatorname{untilt}(\varpi)^p)` is
injective, divisibility by $`\varpi` in $`\operatorname{PreTilt}(A, p)` is detected after untilting
($`\varpi \mid f \iff \operatorname{untilt}(\varpi) \mid \operatorname{untilt}(f)`). For integral
perfectoid rings the same holds without the nonzerodivisor hypothesis, and the sharp map induces
$`\operatorname{PreTilt}(A, p) / (\varpi) \simeq_{+*} A / (\operatorname{untilt}(\varpi))`
({module -checked}`TauCeti.RingTheory.Perfectoid.Integral.Tilt`).

## Main results

* {forward}`PreTilt.untilt_equivPerfection_symm`, {forward}`PreTilt.teichmuller₀_equivPerfection`,
  {forward}`PreTilt.untilt_zero`: compatibility of {name}`PreTilt.untilt` and
  {name}`Perfection.teichmuller₀` across {name}`PreTilt.equivPerfection`, and
  $`\operatorname{untilt}(0) = 0`.
* {forward}`PreTilt.untilt_add_sModEq`: $`(x + y)^\sharp` is congruent modulo $`p^{n + 1}` to the
  $`p^n`-th power of the sum of the sharps of the $`p^n`-th roots of $`x` and $`y`.
* {forward}`PreTilt.isUnit_untilt_iff`: $`x` is a unit exactly when {name}`PreTilt.untilt` of $`x`
  is.
* {forward}`PreTilt.ofRoots` applied to $`f` and its compatibility proof: the tilt element whose
  $`p^n`-th root untilts to $`f(n)`, for a compatible sequence $`f (n + 1)^p = f n` in $`A`
  ({forward}`PreTilt.untilt_iterate_ofRoots`). Every tilt
  element is {forward (full := PreTilt.ofRoots)}`ofRoots` of the untilts of its $`p`-power roots
  ({forward}`PreTilt.ofRoots_untilt_iterate`).
* {forward}`PreTilt.untilt_surjective`: the untilt is onto when every element of $`A` has a $`p`-th
  root.
* {forward}`PreTilt.coeff_eq_mk_untilt_iterate`,
  {forward}`PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow`: the $`n`-th
  $`\operatorname{ModP}(A, p)` coordinate of $`x \in \operatorname{PreTilt}(A, p)` is the reduction
  modulo $`p` of $`\operatorname{untilt}\bigl((\operatorname{frobeniusEquiv}^{-1})^{[n]}(x)\bigr)`,
  whose $`p`-th powers step along the root tower. Hence $`x` is determined by these untilts
  ({forward}`PreTilt.ext_untilt_iterate`).
* {forward}`PreTilt.untilt_eq_one_of_geom_sum_eq_zero`: if $`\zeta = (\varepsilon^{1/p})^\sharp`
  satisfies $`\sum_{j < p} \zeta^j = 0`, then $`\varepsilon^\sharp = 1`.
* {forward}`PreTilt.mem_nonZeroDivisors_of_untilt`: $`\varpi` is a nonzerodivisor of
  $`\operatorname{PreTilt}(A, p)` whenever $`\operatorname{untilt}(\varpi)` is a nonzerodivisor of
  $`A`.
* {forward}`PreTilt.untilt_eq_zero_iff`, {forward}`PreTilt.untilt_ne_zero_iff`,
  {forward}`PreTilt.instIsDomain`: for reduced $`A`, $`\operatorname{untilt}(x) = 0` if and only if
  $`x = 0`, so $`\operatorname{PreTilt}(A, p)` is a domain when $`A` is.
* {forward}`PreTilt.exists_mul_natCast_dvd_sub_untilt`, {forward}`PreTilt.exists_associated_untilt`:
  every element of $`A` is congruent modulo $`\pi p` to an untilt, and $`\pi` is associated to an
  untilt.
* {forward}`PreTilt.dvd_iff_untilt_dvd`: $`\varpi \mid f` in $`\operatorname{PreTilt}(A, p)` iff
  $`\operatorname{untilt}(\varpi) \mid \operatorname{untilt}(f)` in $`A`.

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Lemmas 3.9 and 3.10.
* P. Scholze, _Étale cohomology of diamonds_, Lemma 3.10 and Lemma 3.14.
-/

public section

open Ideal
open scoped nonZeroDivisors

namespace PreTilt

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

/-- An integer power of a tilt unit untilting to one also untilts to one. -/
theorem untilt_zpow_eq_one (ε : (PreTilt A p)ˣ) (hε : (ε : PreTilt A p).untilt = 1)
    (n : ℤ) : untilt ((ε ^ n : (PreTilt A p)ˣ) : PreTilt A p) = 1 := by
  have h : Units.map untilt ε = 1 := Units.ext hε
  rw [← Units.coe_map, map_zpow, h, one_zpow, Units.val_one]

/-- A tilt element is a unit exactly when its untilt is: both are detected by the zeroth
coordinate modulo {lean}`p`. -/
@[simp]
theorem isUnit_untilt_iff {x : PreTilt A p} : IsUnit x.untilt ↔ IsUnit x :=
  ⟨fun h ↦ isUnit_of_map_unit (coeff 0) x (mk_untilt_eq_coeff_zero x ▸ h.map _),
    fun h ↦ h.map untilt⟩

/-- The {lean}`n`-th coordinate of {lean}`x : PreTilt A p` is the reduction modulo {lean}`p` of the
untilt of its $`p^n`-th root {lean}`((frobeniusEquiv (PreTilt A p) p).symm^[n]) x`. -/
theorem coeff_eq_mk_untilt_iterate (n : ℕ) (x : PreTilt A p) :
    coeff n x =
      Ideal.Quotient.mk (span {(p : A)})
        (untilt (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x)) := by
  have h0 : coeff 0 (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x) = coeff n x := by
    simpa only [zero_add] using coeff_iterate_frobeniusEquiv_symm 0 n x
  exact h0.symm.trans (mk_untilt_eq_coeff_zero _).symm

/-- A tilt element is determined by the untilts of its {lean}`p`-power roots. -/
theorem ext_untilt_iterate {x y : PreTilt A p}
    (h : ∀ n, (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x).untilt =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) y).untilt) : x = y := by
  ext n
  rw [coeff_eq_mk_untilt_iterate, coeff_eq_mk_untilt_iterate, h]

/-- Raising the untilt of {lean}`((frobeniusEquiv (PreTilt A p) p).symm^[n + 1]) x` to the
{lean}`p`-th power recovers the untilt of {lean}`((frobeniusEquiv (PreTilt A p) p).symm^[n]) x`. -/
theorem untilt_iterate_frobeniusEquiv_symm_succ_pow (x : PreTilt A p) (n : ℕ) :
    untilt (((frobeniusEquiv (PreTilt A p) p).symm^[n + 1]) x) ^ p =
      untilt (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x) := by
  rw [← map_pow, Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p]

/-- If $`\zeta = (\varepsilon^{1/p})^\sharp` satisfies $`\sum_{j < p} \zeta^j = 0`, then
$`\varepsilon^\sharp = \zeta^p = 1`. -/
theorem untilt_eq_one_of_geom_sum_eq_zero {ε : PreTilt A p}
    (hε : ∑ j ∈ Finset.range p, ((frobeniusEquiv (PreTilt A p) p).symm ε).untilt ^ j = 0) :
    ε.untilt = 1 := by
  rw [← sub_eq_zero, ← untilt_iterate_frobeniusEquiv_symm_pow ε 1, pow_one,
    Function.iterate_one, ← mul_geom_sum, hε, mul_zero]

/-- {name}`PreTilt.untilt` on {lean}`equivPerfection.symm x` is {name}`Perfection.teichmuller₀` on
{lean}`x`. -/
@[simp]
theorem untilt_equivPerfection_symm (x : Perfection (ModP A p) p) :
    (equivPerfection.symm x).untilt = Perfection.teichmuller₀ p (span {(p : A)}) x := by
  symm
  refine Perfection.teichmuller₀_spec fun n ↦
    ⟨untilt (((frobeniusEquiv (PreTilt A p) p).symm^[n]) (equivPerfection.symm x)), ?_, ?_⟩
  · rw [← coeff_equivPerfection_symm, coeff_eq_mk_untilt_iterate]
  · rw [untilt_iterate_frobeniusEquiv_symm_pow]

/-- {name}`Perfection.teichmuller₀` on {lean}`equivPerfection x` is {lean}`x.untilt`. -/
@[simp]
theorem teichmuller₀_equivPerfection (x : PreTilt A p) :
    Perfection.teichmuller₀ p (span {(p : A)}) (equivPerfection x) = x.untilt := by
  symm
  simpa using untilt_equivPerfection_symm (equivPerfection x)

/-- The untilt of {lean}`0 : PreTilt A p` is $`0`. -/
@[simp]
theorem untilt_zero : (0 : PreTilt A p).untilt = 0 := by
  rw [← teichmuller₀_equivPerfection, map_zero, map_zero]

/-- The sharp of a sum is congruent modulo $`p^{n + 1}` to the $`p^n`-th power of the sum of the
sharps of the $`p^n`-th roots of the summands: $`(x + y)^\sharp` is the {lean}`p`-adic limit of
these powers. -/
theorem untilt_add_sModEq (x y : PreTilt A p) (n : ℕ) :
    (x + y).untilt ≡ (((frobeniusEquiv (PreTilt A p) p).symm^[n] x).untilt +
      ((frobeniusEquiv (PreTilt A p) p).symm^[n] y).untilt) ^ p ^ n
      [SMOD span {(p : A)} ^ (n + 1)] := by
  -- `x ↦ x♯` is the Teichmüller map of `A ⧸ p`, and the right side lifts the `n`-th coordinate
  rw [← teichmuller₀_equivPerfection]
  refine Perfection.teichmuller₀_sModEq ?_
  rw [coeff_equivPerfection, map_add, map_add, coeff_eq_mk_untilt_iterate,
    coeff_eq_mk_untilt_iterate]

section ofRoots

omit [IsAdicComplete (span {(p : A)}) A] in
/-- The tilt element whose $`p^n`-th root untilts to $`f(n)`, for a sequence {lean}`f` of compatible
{lean}`p`-power roots in {lean}`A` ({forward}`PreTilt.untilt_iterate_ofRoots`). -/
def ofRoots (f : ℕ → A) (hf : ∀ n, f (n + 1) ^ p = f n) : PreTilt A p :=
  equivPerfection.symm (Perfection.mapMonoidHom p (Ideal.Quotient.mk (span {(p : A)}))
    (⟨f, hf⟩ : Perfection A p))

omit [IsAdicComplete (span {(p : A)}) A] in
/-- The {lean}`n`-th coordinate of {lean}`ofRoots f hf` is the reduction of {lean}`f n` modulo
{lean}`p`. -/
@[simp]
theorem coeff_ofRoots (f : ℕ → A) (hf : ∀ n, f (n + 1) ^ p = f n) (n : ℕ) :
    coeff n (ofRoots f hf) = Ideal.Quotient.mk (span {(p : A)}) (f n) := by
  rw [ofRoots, coeff_equivPerfection_symm]
  -- `Perfection.coeff_mapMonoidHom`, up to the `n`-th coordinate of `⟨f, hf⟩` being `f n` by
  -- definition (`rw` cannot match the anonymous constructor against `Perfection A p`)
  exact Perfection.coeff_mapMonoidHom _ n _

omit [IsAdicComplete (span {(p : A)}) A] in
/-- The $`p^n`-th root of {lean}`ofRoots f hf` is {name}`ofRoots` of the shifted sequence. -/
theorem iterate_frobeniusEquiv_symm_ofRoots (f : ℕ → A) (hf : ∀ n, f (n + 1) ^ p = f n)
    (n : ℕ) :
    ((frobeniusEquiv (PreTilt A p) p).symm^[n]) (ofRoots f hf) =
      ofRoots (fun m ↦ f (m + n)) (fun m ↦ by rw [Nat.add_right_comm]; exact hf _) := by
  ext m
  rw [coeff_iterate_frobeniusEquiv_symm, coeff_ofRoots, coeff_ofRoots]

/-- {lean}`ofRoots f hf` untilts to {lean}`f 0`. -/
@[simp]
theorem untilt_ofRoots (f : ℕ → A) (hf : ∀ n, f (n + 1) ^ p = f n) : (ofRoots f hf).untilt = f 0 :=
  (untilt_equivPerfection_symm _).trans Perfection.teichmuller₀_mapMonoidHom_idealQuotientMk

/-- The $`p^n`-th root of {lean}`ofRoots f hf` untilts to {lean}`f n`. -/
@[simp]
theorem untilt_iterate_ofRoots (f : ℕ → A) (hf : ∀ n, f (n + 1) ^ p = f n) (n : ℕ) :
    (((frobeniusEquiv (PreTilt A p) p).symm^[n]) (ofRoots f hf)).untilt = f n := by
  rw [iterate_frobeniusEquiv_symm_ofRoots, untilt_ofRoots, zero_add]

/-- A tilt element is {name}`ofRoots` of the untilts of its {lean}`p`-power roots. -/
@[simp]
theorem ofRoots_untilt_iterate (x : PreTilt A p) :
    ofRoots (fun n ↦ (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x).untilt)
      (untilt_iterate_frobeniusEquiv_symm_succ_pow x) = x :=
  ext_untilt_iterate fun n ↦ untilt_iterate_ofRoots _ _ n

end ofRoots

/-- *The untilt is onto when every element has a {lean}`p`-th root.* If $`x \mapsto x^p` is
surjective on {lean}`A`, for instance if {lean}`A` is absolutely integrally closed, then every
$`a \in A` is the untilt $`x^\sharp` of some $`x \in \operatorname{PreTilt}(A, p)`: reducing a
compatible system of {lean}`p`-power roots of $`a` modulo {lean}`p` gives $`x`.
-/
theorem untilt_surjective (h : Function.Surjective fun x : A ↦ x ^ p) :
    Function.Surjective (untilt : PreTilt A p → A) := by
  intro a
  obtain ⟨f, rfl⟩ := Perfection.coeffMonoidHom_surjective h 0 a
  exact ⟨ofRoots f.val f.property, untilt_ofRoots f.val f.property⟩

/-- *Nonzerodivisors lift along {name}`untilt`.* If {lean}`ϖ.untilt` is a nonzerodivisor of
{lean}`A`, then {lean}`ϖ` is a nonzerodivisor of {lean}`PreTilt A p` (the converse can fail when
{lean}`A` has nilpotent elements killed by perfection). -/
theorem mem_nonZeroDivisors_of_untilt {ϖ : PreTilt A p} (hreg : ϖ.untilt ∈ A⁰) :
    ϖ ∈ (PreTilt A p)⁰ := by
  refine mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ ext fun n ↦ ?_
  set ψ : PreTilt A p ≃+* PreTilt A p := (frobeniusEquiv (PreTilt A p) p).symm
  have hmul : untilt ((ψ^[n]) ϖ) * untilt ((ψ^[n]) x) = 0 := by
    rw [← map_mul, ← iterate_map_mul ψ n ϖ x, hx, iterate_map_zero ψ n, untilt_zero]
  have hpow : untilt ((ψ^[n]) ϖ) ^ p ^ n = ϖ.untilt :=
    untilt_iterate_frobeniusEquiv_symm_pow ϖ n
  have hreg_n : untilt ((ψ^[n]) ϖ) ∈ A⁰ :=
    (TauCeti.pow_mem_nonZeroDivisors_iff (pow_ne_zero n hp.out.ne_zero)).mp (hpow.symm ▸ hreg)
  have hx_n : untilt ((ψ^[n]) x) = 0 :=
    (mul_left_mem_nonZeroDivisors_eq_zero_iff hreg_n).mp hmul
  rw [map_zero, coeff_eq_mk_untilt_iterate, hx_n, map_zero]

/-- *The sharp map detects zero on the tilt of a reduced ring.* If {lean}`A` is reduced, then
$`x^\sharp = 0` only for $`x = 0`. -/
@[simp]
theorem untilt_eq_zero_iff [IsReduced A] {x : PreTilt A p} : x.untilt = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ext fun n ↦ ?_, fun h ↦ h ▸ untilt_zero⟩
  have hn : untilt (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x) = 0 :=
    IsReduced.eq_zero _ ⟨p ^ n, by rw [untilt_iterate_frobeniusEquiv_symm_pow, h]⟩
  rw [coeff_eq_mk_untilt_iterate, hn, map_zero, map_zero]

/-- For reduced {lean}`A`, $`x^\sharp \ne 0` if and only if $`x \ne 0`. -/
theorem untilt_ne_zero_iff [IsReduced A] {x : PreTilt A p} : x.untilt ≠ 0 ↔ x ≠ 0 :=
  untilt_eq_zero_iff.not

/-- *The tilt of a {lean}`p`-adically complete domain is a domain.* -/
instance instIsDomain [IsDomain A] : IsDomain (PreTilt A p) :=
  have : Nontrivial (PreTilt A p) := CharP.nontrivial_of_char_ne_one hp.out.ne_one
  have : NoZeroDivisors (PreTilt A p) := ⟨fun {x y} hxy ↦ by
    have h0 : x.untilt * y.untilt = 0 := by rw [← map_mul, hxy, untilt_zero]
    simpa only [untilt_eq_zero_iff] using mul_eq_zero.mp h0⟩
  NoZeroDivisors.to_isDomain _

/-- *Approximation modulo $`\pi p` by untilts* (Bhatt–Morrow–Scholze, *Integral {lean}`p`-adic Hodge
theory*, Lemma 3.9). In a {lean}`π`-adically complete ring {lean}`A` with $`\pi^p \mid p` in which
every element is a {lean}`p`-th power modulo $`\pi^p`, every element of {lean}`A` is congruent
modulo $`\pi p` to {name}`PreTilt.untilt` of $`f` for some $`f \in \operatorname{PreTilt}(A, p)`. -/
theorem exists_mul_natCast_dvd_sub_untilt {π : A} (hdvd : π ^ p ∣ (p : A))
    [IsAdicComplete (span {π}) A] (hs : ∀ x : A, ∃ y, π ^ p ∣ x - y ^ p) (x : A) :
    ∃ f : PreTilt A p, π * (p : A) ∣ x - f.untilt := by
  choose r hr using fun a : A ↦ TauCeti.exists_mul_dvd_sub_pow hs a
  let f₀ : Perfection (ModP A p) p := ⟨fun n ↦ Ideal.Quotient.mk (span {(p : A)}) (r^[n] x),
    fun n ↦ by
      dsimp only
      rw [Function.iterate_succ_apply', ← map_pow, Ideal.Quotient.eq, mem_span_singleton]
      exact (dvd_mul_left (p : A) π).trans (dvd_sub_comm.mp (hr (r^[n] x)))⟩
  let f : PreTilt A p := equivPerfection.symm f₀
  have hmod : (r x) ^ p ≡ f.untilt [SMOD (span {(p : A)}) ^ 2] := by
    have hf1 : Ideal.Quotient.mk (span {(p : A)}) (r x) =
        Perfection.coeff (ModP A p) p 1 (equivPerfection f) := by
      rw [equivPerfection.apply_symm_apply]
      symm
      exact Perfection.coeff_mk _ _ 1
    have h := Perfection.teichmuller₀_sModEq (I := span {(p : A)})
      (x := equivPerfection f) (y := r x) (n := 1) hf1
    rw [teichmuller₀_equivPerfection, pow_one] at h
    exact h.symm
  have hp2 : (p : A) ^ 2 ∣ (r x) ^ p - f.untilt := by
    rwa [SModEq.sub_mem, span_singleton_pow, mem_span_singleton] at hmod
  have hπp : π * (p : A) ∣ (p : A) ^ 2 := by
    rw [sq]
    exact mul_dvd_mul_right ((dvd_pow_self π hp.out.ne_zero).trans hdvd) _
  refine ⟨f, ?_⟩
  have hadd := dvd_add (hr x) (hπp.trans hp2)
  rwa [sub_add_sub_cancel] at hadd

/-- *Existence of compatible {lean}`p`-power roots up to a unit* (Bhatt–Morrow–Scholze, *Integral
{lean}`p`-adic Hodge theory*, Lemma 3.9). In a {lean}`π`-adically complete ring {lean}`A` with
$`\pi^p \mid p` in which every element is a {lean}`p`-th power modulo $`\pi^p`, some
$`\varpi \in \operatorname{PreTilt}(A, p)` satisfies
$`\pi \cdot p \mid \pi - \operatorname{untilt}(\varpi)` and $`\pi` is {name}`Associated` to
$`\operatorname{untilt}(\varpi)`. -/
theorem exists_associated_untilt {π : A} (hdvd : π ^ p ∣ (p : A))
    [IsAdicComplete (span {π}) A] (hs : ∀ x : A, ∃ y, π ^ p ∣ x - y ^ p) :
    ∃ ϖ : PreTilt A p, π * (p : A) ∣ π - ϖ.untilt ∧ Associated π ϖ.untilt := by
  obtain ⟨ϖ, hϖ⟩ := exists_mul_natCast_dvd_sub_untilt hdvd hs π
  have hp_mem : (p : A) ∈ span {π} :=
    mem_span_singleton.mpr ((dvd_pow_self π hp.out.ne_zero).trans hdvd)
  have hp_jac : (p : A) ∈ Ring.jacobson A := IsAdicComplete.le_jacobson (span {π}) hp_mem
  exact ⟨ϖ, hϖ,
    TauCeti.associated_of_mul_dvd_sub_of_mem_jacobson hp_jac (dvd_sub_comm.mp hϖ)⟩

/-- *Divisibility by {lean}`ϖ` is detected after untilting.* Let {lean}`ϖ : PreTilt A p` be such
that {lean}`ϖ.untilt` is a nonzerodivisor of {lean}`A` with {lean}`ϖ.untilt ^ p ∣ p` and injective
relative Frobenius $`A / (\operatorname{untilt}(\varpi)) \to A / (\operatorname{untilt}(\varpi)^p)`.
Then $`\varpi \mid f` in {lean}`PreTilt A p` if and only if {lean}`ϖ.untilt ∣ f.untilt` in
{lean}`A`. -/
theorem dvd_iff_untilt_dvd {ϖ : PreTilt A p} {hdvd : ϖ.untilt ^ p ∣ (p : A)}
    (hreg : ϖ.untilt ∈ A⁰) (hinj : Function.Injective (TauCeti.frobeniusModPow p hdvd))
    {f : PreTilt A p} : ϖ ∣ f ↔ ϖ.untilt ∣ f.untilt := by
  refine ⟨map_dvd untilt, fun hf ↦ ?_⟩
  set ψ : PreTilt A p ≃+* PreTilt A p := (frobeniusEquiv (PreTilt A p) p).symm
  set w : ℕ → A := fun n ↦ untilt ((ψ^[n]) ϖ)
  set y : ℕ → A := fun n ↦ untilt ((ψ^[n]) f)
  have hw_pow (n : ℕ) : w (n + 1) ^ p = w n := untilt_iterate_frobeniusEquiv_symm_succ_pow ϖ n
  have hy_pow (n : ℕ) : y (n + 1) ^ p = y n := untilt_iterate_frobeniusEquiv_symm_succ_pow f n
  -- Inductively propagate regularity, root-divisibility, and `w n ∣ y n` along the root tower.
  have hstep (n : ℕ) :
      w n ∈ A⁰ ∧ (∀ z : A, w n ^ p ∣ z ^ p → w n ∣ z) ∧ w n ∣ y n := by
    induction n with
    | zero => exact ⟨hreg, (TauCeti.frobeniusModPow_injective_iff hdvd).mp hinj, hf⟩
    | succ n ih =>
      obtain ⟨hwn_reg, hwn_inj, _⟩ := ih
      have hw1_reg : w (n + 1) ∈ A⁰ :=
        (TauCeti.pow_mem_nonZeroDivisors_iff hp.out.ne_zero).mp ((hw_pow n).symm ▸ hwn_reg)
      have hw1_inj (z : A) (hz : w (n + 1) ^ p ∣ z ^ p) : w (n + 1) ∣ z :=
        TauCeti.dvd_of_pow_dvd_pow hp.out.ne_zero ((hw_pow n).symm ▸ hwn_reg)
          ((hw_pow n).symm ▸ hwn_inj) hz
      refine ⟨hw1_reg, hw1_inj, hw1_inj (y (n + 1)) ?_⟩
      rwa [hw_pow n, hy_pow n]
  choose q hq using fun n ↦ (hstep n).2.2
  have hq_compat (n : ℕ) : q (n + 1) ^ p = q n := by
    apply (mul_cancel_left_mem_nonZeroDivisors (hstep n).1).mp
    calc w n * q (n + 1) ^ p
      _ = (w (n + 1) * q (n + 1)) ^ p := by rw [← hw_pow n, mul_pow]
      _ = y n := by rw [← hq (n + 1), hy_pow n]
      _ = w n * q n := hq n
  refine ⟨ofRoots q hq_compat, ext fun n ↦ ?_⟩
  rw [map_mul, coeff_eq_mk_untilt_iterate n f, coeff_eq_mk_untilt_iterate n ϖ, coeff_ofRoots,
    ← map_mul]
  exact congrArg (Ideal.Quotient.mk (span {(p : A)})) (hq n)

end PreTilt

end
