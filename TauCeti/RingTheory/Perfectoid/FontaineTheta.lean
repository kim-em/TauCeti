/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.RingTheory.WittVector.Complete
public import TauCeti.RingTheory.AdicCompletion.Perfection
public import TauCeti.RingTheory.Perfectoid.Untilt
public import TauCeti.RingTheory.WittVector.Primitive.Quotient
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel of Fontaine's map

This file determines the kernel of Mathlib's Fontaine map $`\theta : W(A^\flat) \to A`
({name}`WittVector.fontaineTheta`, where $`A^\flat = \operatorname{PreTilt}(A, p)`) in two settings:

1. *Characteristic $`p`:* when $`A` has characteristic $`p`, $`p = 0` in $`A`, $`A / p = A`,
   $`A^\flat` is the perfection of $`A`, and $`\theta` sends a Witt vector to the zeroth coordinate
   of its zeroth Witt component. So $`\ker \theta = (p)` as soon as the zeroth coordinate
   $`A^\flat \to A` is injective, for instance when $`A` is reduced. Conversely, if
   $`\ker \theta = (\xi)` is principal, the zeroth coordinate is injective (Bhatt–Morrow–Scholze,
   _Integral $`p`-adic Hodge theory_, proof of Lemma 3.10 and Example 3.15): its kernel $`J` is
   $`(\xi_0)`, since $`\theta` kills $`[j]` for $`j \in J`; the first two Witt coordinates of
   $`p = \xi a` give $`\xi_0 a_0 = 0` and $`\xi_0^p a_1 + \xi_1 a_0^p = 1`, so $`\xi_0 = \xi_0 e`
   for the idempotent $`e = \xi_0^p a_1 \in J`; and an idempotent of $`A^\flat` has all coordinates
   equal, so $`e = 0` and $`J = (\xi_0) = 0`.
2. *Regular $`\pi`-adic setting* (Scholze, _Étale cohomology of diamonds_, Lemma 3.14;
   Bhatt–Morrow–Scholze, _Integral $`p`-adic Hodge theory_, Lemma 3.10): let $`A` be $`\pi`-adically
   complete for a nonzerodivisor $`\pi` with $`\pi^p \mid p` and bijective relative Frobenius
   $`A / (\pi) \to A / (\pi^p)`. When $`\pi` is the untilt $`\varpi^\sharp` of $`\varpi` for
   $`\varpi \in A^\flat`, approximating $`-p` modulo $`\pi p` by untilts produces
   $`\alpha \in W(A^\flat)` such that $`\xi := p + [\varpi] \alpha` lies in $`\ker \theta`.
   Equipping $`A^\flat` with its $`(\varpi)`-adic topology makes $`\xi` primitive, hence
   distinguished and a nonzerodivisor of $`W(A^\flat)`. Repeated division using
   $`(\xi, [\varpi]) = (p, [\varpi])` and $`[\varpi]`-adic separatedness of $`W(A^\flat) / (\xi)`
   shows $`\ker \theta = (\xi)`. More generally, a $`\pi` without pre-chosen $`p`-power roots is
   associated to some the untilt $`\varpi^\sharp` of $`\varpi`.

For every $`p`-adically complete $`A`, the zeroth Witt coordinate of an element of $`\ker \theta`
reduces to $`0` modulo $`p`, hence lies in the Jacobson radical of $`A^\flat`. For integral
perfectoid rings this characterises the generators of $`\ker \theta` as its distinguished elements
({name (scope := "TauCeti.RingTheory.Perfectoid.Integral.Tilt")}`TauCeti.Perfectoid.IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_isDistinguished`).

## Main results

* {forward}`WittVector.fontaineTheta_eq_zero_iff_of_preTilt_coeff_zero_injective`,
  {forward}`WittVector.ker_fontaineTheta_eq_span_p_of_preTilt_coeff_zero_injective`: in
  characteristic $`p`, if the zeroth tilt coordinate is injective, $`\theta(x) = 0 \iff x_0 = 0` and
  $`\ker \theta = (p)`; {forward}`WittVector.fontaineTheta_eq_zero_iff`,
  {forward}`WittVector.ker_fontaineTheta_eq_span_p` are the case of a reduced ring.
* {forward}`PreTilt.coeff_zero_injective_of_isPrincipal_ker_fontaineTheta`,
  {forward}`WittVector.ker_fontaineTheta_eq_span_p_of_isPrincipal`,
  {forward}`WittVector.isPrincipal_ker_fontaineTheta_iff_preTilt_coeff_zero_injective`: in
  characteristic $`p`, a principal $`\ker \theta` makes the zeroth tilt coordinate injective, hence
  is $`(p)`.
* {forward}`WittVector.surjective_fontaineTheta_of_frobeniusModPow_surjective`: $`\theta` is
  surjective when $`A` is $`\pi`-adically complete with $`\pi^p \mid p` and surjective Frobenius
  $`A / (\pi) \to A / (\pi^p)`.
* {forward}`WittVector.exists_ker_fontaineTheta_eq_span_p_add_teichmuller_mul`: when
  $`\varpi^\sharp \in A^0` has $`(\varpi^\sharp)^p \mid p`, $`A` is $`(\varpi^\sharp)`-adically
  complete, and relative Frobenius is bijective, $`\ker \theta = (p + [\varpi] \alpha)` for some
  $`\alpha \in W(A^\flat)` with $`p + [\varpi] \alpha` distinguished and a nonzerodivisor.
* {forward}`WittVector.exists_isDistinguished_mem_nonZeroDivisors_ker_fontaineTheta`: the same for
  an arbitrary nonzerodivisor $`\pi : A` with $`\pi^p \mid p`, $`A` is $`(\pi)`-adically complete,
  and bijective relative Frobenius.
* {forward}`WittVector.coeff_zero_mem_jacobson_of_mem_ker_fontaineTheta`: the zeroth Witt coordinate
  of an element of $`\ker \theta` lies in the Jacobson radical of $`A^\flat`.
* {forward}`WittVector.natCast_dvd_fontaineTheta_sub_untilt`: $`\theta(x) \equiv (x_0)^\sharp`
  modulo $`p`.
* {forward}`WittVector.fontaineTheta_teichmuller_add_natCast_mul`:
  $`\theta([x] + p s) = x^\sharp + p\,\theta(s)`.
* {forward}`WittVector.associated_untilt_coeff_zero_of_isDistinguished`: for a distinguished
  $`\xi \in \ker \theta`, $`(\xi_0)^\sharp` is a unit multiple of $`p`.

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Definition 3.5, Lemma 3.10
  and Example 3.15.
* P. Scholze, _Étale cohomology of diamonds_, Lemma 3.14.
-/

public section

open Ideal
open scoped nonZeroDivisors

namespace WittVector

section CharP

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [CharP A p]
  [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A]

/-- In characteristic {lean}`p`, Fontaine's map $`\theta : W(A^\flat) \to A` vanishes at {lean}`x`
exactly when the zeroth coordinate in $`A / p` of the zeroth Witt component of {lean}`x` does. -/
theorem fontaineTheta_eq_zero_iff_preTilt_coeff_coeff_zero_eq_zero
    (x : WittVector p (PreTilt A p)) :
    fontaineTheta A p x = 0 ↔ PreTilt.coeff 0 (x.coeff 0) = 0 := by
  -- `p = 0` in `A`, so reduction modulo `p` is injective
  rw [← mk_fontaineTheta, _root_.map_eq_zero_iff _ (ModP.mk_bijective (CharP.cast_eq_zero A p)).1]

/-- *Fontaine's map in characteristic {lean}`p`.* For a ring {lean}`A` of characteristic {lean}`p`
whose zeroth tilt coordinate $`A^\flat \to A / p` is injective, $`\theta : W(A^\flat) \to A`
vanishes exactly on the Witt vectors with vanishing zeroth component. -/
theorem fontaineTheta_eq_zero_iff_of_preTilt_coeff_zero_injective
    (hinj : Function.Injective (PreTilt.coeff (O := A) (p := p) 0))
    (x : WittVector p (PreTilt A p)) : fontaineTheta A p x = 0 ↔ x.coeff 0 = 0 := by
  rw [fontaineTheta_eq_zero_iff_preTilt_coeff_coeff_zero_eq_zero, _root_.map_eq_zero_iff _ hinj]

/-- *The kernel of Fontaine's map in characteristic {lean}`p` is $`(p)`* when the zeroth tilt
coordinate $`A^\flat \to A / p` is injective. -/
theorem ker_fontaineTheta_eq_span_p_of_preTilt_coeff_zero_injective
    (hinj : Function.Injective (PreTilt.coeff (O := A) (p := p) 0)) :
    RingHom.ker (fontaineTheta A p) = span {(p : WittVector p (PreTilt A p))} := by
  ext x
  rw [RingHom.mem_ker, fontaineTheta_eq_zero_iff_of_preTilt_coeff_zero_injective hinj,
    mem_span_p_iff_coeff_zero_eq_zero]

/-- *Fontaine's map in characteristic {lean}`p`.* For a reduced ring {lean}`A` of characteristic
{lean}`p`, $`\theta : W(A^\flat) \to A` vanishes exactly on the Witt vectors with vanishing zeroth
component. -/
theorem fontaineTheta_eq_zero_iff [IsReduced A] (x : WittVector p (PreTilt A p)) :
    fontaineTheta A p x = 0 ↔ x.coeff 0 = 0 :=
  fontaineTheta_eq_zero_iff_of_preTilt_coeff_zero_injective (PreTilt.coeff_injective 0) x

/-- *The kernel of Fontaine's map in characteristic {lean}`p` is $`(p)`.* For a reduced ring
{lean}`A` of characteristic {lean}`p`, the kernel of $`\theta : W(A^\flat) \to A` is generated by
{lean}`p`; in particular it is principal, as the definition of integral perfectoid rings requires.
-/
theorem ker_fontaineTheta_eq_span_p [IsReduced A] :
    RingHom.ker (fontaineTheta A p) = span {(p : WittVector p (PreTilt A p))} :=
  ker_fontaineTheta_eq_span_p_of_preTilt_coeff_zero_injective (PreTilt.coeff_injective 0)

/-- *A principal Fontaine kernel in characteristic {lean}`p` makes the tilt embed modulo {lean}`p`*
(Bhatt–Morrow–Scholze, _Integral {lean}`p`-adic Hodge theory_, proof of Lemma 3.10 and Example
3.15). If {lean}`A` has characteristic {lean}`p` and the kernel of $`\theta : W(A^\flat) \to A` is
principal, then the zeroth coordinate $`A^\flat \to A / p` of the tilt is injective. Neither
reducedness of {lean}`A` nor surjectivity of Frobenius is assumed. -/
theorem _root_.PreTilt.coeff_zero_injective_of_isPrincipal_ker_fontaineTheta
    (h : (RingHom.ker (fontaineTheta A p)).IsPrincipal) :
    Function.Injective (PreTilt.coeff (O := A) (p := p) 0) := by
  obtain ⟨ξ, hξ⟩ := h
  rw [submodule_span_eq] at hξ
  have hpker : (p : WittVector p (PreTilt A p)) ∈ RingHom.ker (fontaineTheta A p) := by simp
  obtain ⟨a, ha⟩ := mem_span_singleton.mp (hξ ▸ hpker)
  have hξk : ξ ∈ RingHom.ker (fontaineTheta A p) := hξ ▸ mem_span_singleton_self ξ
  have hξ₀ : PreTilt.coeff 0 (ξ.coeff 0) = 0 :=
    (fontaineTheta_eq_zero_iff_preTilt_coeff_coeff_zero_eq_zero ξ).mp hξk
  -- the kernel `J` of the zeroth coordinate lies in `(ξ₀)`, since `[j] ∈ ker θ = (ξ)` for `j ∈ J`
  have hJ (j : PreTilt A p) (hj : PreTilt.coeff 0 j = 0) : ξ.coeff 0 ∣ j := by
    have hj' : teichmuller p j ∈ span {ξ} := hξ ▸
      (fontaineTheta_eq_zero_iff_preTilt_coeff_coeff_zero_eq_zero _).mpr
        (by rwa [teichmuller_coeff_zero])
    obtain ⟨b, hb⟩ := mem_span_singleton.mp hj'
    exact ⟨b.coeff 0, by rw [← mul_coeff_zero, ← hb, teichmuller_coeff_zero]⟩
  -- the Witt coordinates zero and one of `p = ξ a`
  have h0 : ξ.coeff 0 * a.coeff 0 = 0 := by rw [← mul_coeff_zero, ← ha, coeff_p_zero]
  have h1 : ξ.coeff 0 ^ p * a.coeff 1 + a.coeff 0 ^ p * ξ.coeff 1 = 1 := by
    rw [← mul_coeff_one_charP, ← ha, coeff_p_one]
  -- `e = ξ₀ ^ p a₁` satisfies `ξ₀ e = ξ₀`, so `e` is an idempotent in `J`; hence `e = 0`, `ξ₀ = 0`
  set e := ξ.coeff 0 ^ p * a.coeff 1 with he_def
  have hξe : ξ.coeff 0 * e = ξ.coeff 0 := by
    obtain ⟨c, hc⟩ := dvd_pow_self (a.coeff 0) hp.out.ne_zero
    linear_combination ξ.coeff 0 * h1 - ξ.coeff 0 * ξ.coeff 1 * hc - ξ.coeff 1 * c * h0
  have hpow (n : ℕ) : ξ.coeff 0 ^ (n + 1) * e = ξ.coeff 0 ^ (n + 1) := by
    induction n with
    | zero => rw [zero_add, pow_one, hξe]
    | succ n ih => rw [pow_succ', mul_assoc, ih, ← pow_succ']
  have hpow' := hpow (p - 1)
  rw [Nat.sub_add_cancel hp.out.one_le] at hpow'
  have he : IsIdempotentElem e := isIdempotentElem_iff.mpr <| by
    linear_combination a.coeff 1 * hpow' + (e - 1) * he_def
  have he₀ : PreTilt.coeff 0 e = 0 := by simp [he_def, hξ₀, hp.out.ne_zero]
  have he0 : e = 0 := PreTilt.ext fun n ↦ by
    rw [map_zero, PreTilt.coeff_eq_coeff_zero_of_isIdempotentElem he, he₀]
  rw [he0, mul_zero] at hξe
  refine (injective_iff_map_eq_zero _).mpr fun j hj ↦ ?_
  obtain ⟨c, rfl⟩ := hJ j hj
  rw [← hξe, zero_mul]

/-- *Principal Fontaine kernels in characteristic {lean}`p` are $`(p)`* (Bhatt–Morrow–Scholze,
_Integral {lean}`p`-adic Hodge theory_, proof of Lemma 3.10 and Example 3.15). If {lean}`A` has
characteristic {lean}`p` and the kernel of $`\theta : W(A^\flat) \to A` is principal, then it is
generated by {lean}`p`. -/
theorem ker_fontaineTheta_eq_span_p_of_isPrincipal
    (h : (RingHom.ker (fontaineTheta A p)).IsPrincipal) :
    RingHom.ker (fontaineTheta A p) = span {(p : WittVector p (PreTilt A p))} :=
  ker_fontaineTheta_eq_span_p_of_preTilt_coeff_zero_injective
    (PreTilt.coeff_zero_injective_of_isPrincipal_ker_fontaineTheta h)

/-- In characteristic {lean}`p`, the kernel of Fontaine's map $`\theta : W(A^\flat) \to A` is
principal exactly when the zeroth tilt coordinate $`A^\flat \to A / p` is injective. -/
theorem isPrincipal_ker_fontaineTheta_iff_preTilt_coeff_zero_injective :
    (RingHom.ker (fontaineTheta A p)).IsPrincipal ↔
      Function.Injective (PreTilt.coeff (O := A) (p := p) 0) :=
  ⟨PreTilt.coeff_zero_injective_of_isPrincipal_ker_fontaineTheta,
    fun h ↦ ⟨⟨p, ker_fontaineTheta_eq_span_p_of_preTilt_coeff_zero_injective h⟩⟩⟩

end CharP

section Kernel

variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

/-- *Zeroth Witt coordinates of $`\ker \theta` lie in the Jacobson radical.* If
$`\xi \in \ker \theta`, its zeroth Witt coordinate $`\xi_0 \in A^\flat` reduces modulo {lean}`p` to
$`\theta \xi = 0` ({name}`WittVector.mk_fontaineTheta`), so {lean}`PreTilt A p` is
$`(\xi_0)`-adically complete and $`\xi_0` lies in its Jacobson radical. -/
theorem coeff_zero_mem_jacobson_of_mem_ker_fontaineTheta {ξ : WittVector p (PreTilt A p)}
    (hξ : ξ ∈ RingHom.ker (fontaineTheta A p)) : ξ.coeff 0 ∈ Ring.jacobson (PreTilt A p) := by
  have h : PreTilt.coeff 0 (ξ.coeff 0) = 0 := by
    rw [← mk_fontaineTheta, RingHom.mem_ker.mp hξ, map_zero]
  have : IsAdicComplete (span {ξ.coeff 0}) (PreTilt A p) :=
    Perfection.isAdicComplete_span_singleton_of_coeff_zero_eq_zero h
  exact IsAdicComplete.le_jacobson _ (mem_span_singleton_self _)

/-- *Fontaine's map modulo {lean}`p`.* For every $`x \in W(A^\flat)`, $`\theta x` agrees modulo
{lean}`p` with the sharp $`(x_0)^\sharp` of its zeroth Witt coordinate: both reduce to the zeroth
coordinate of $`x_0` in $`A / p`. -/
theorem natCast_dvd_fontaineTheta_sub_untilt (x : WittVector p (PreTilt A p)) :
    (p : A) ∣ fontaineTheta A p x - (x.coeff 0).untilt := by
  rw [← mem_span_singleton, ← Ideal.Quotient.eq, mk_fontaineTheta, PreTilt.mk_untilt_eq_coeff_zero]

/-- $`\theta([x] + p s) = x^\sharp + p\,\theta(s)`: Fontaine's map on a Witt vector split as its
Teichmüller part plus a multiple of {lean}`p`
({name}`WittVector.exists_eq_teichmuller_add_natCast_mul`). -/
theorem fontaineTheta_teichmuller_add_natCast_mul (x : PreTilt A p)
    (s : WittVector p (PreTilt A p)) :
    fontaineTheta A p (teichmuller p x + p * s) = x.untilt + p * fontaineTheta A p s := by
  rw [map_add, map_mul, map_natCast, fontaineTheta_teichmuller]

/-- *The sharp of the zeroth Witt coordinate of a distinguished element of $`\ker \theta` is a unit
multiple of {lean}`p`.* Writing a distinguished {lean}`ξ` as $`[\xi_0] + p u` with $`u` a unit,
$`0 = \theta(\xi) = (\xi_0)^\sharp + p\,\theta(u)`. -/
theorem associated_untilt_coeff_zero_of_isDistinguished {ξ : WittVector p (PreTilt A p)}
    (hξ : ξ ∈ RingHom.ker (fontaineTheta A p)) (hd : ξ.IsDistinguished) :
    Associated (ξ.coeff 0).untilt (p : A) := by
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hd
  have h := RingHom.mem_ker.mp hξ
  rw [hu, fontaineTheta_teichmuller_add_natCast_mul] at h
  have hθu : IsUnit (fontaineTheta A p u) := u.isUnit.map _
  refine Associated.symm ⟨-hθu.unit, ?_⟩
  rw [Units.val_neg, hθu.unit_spec]
  linear_combination -h

end Kernel

section Regular

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

local notation "A♭" => PreTilt A p

/-- *Surjectivity of Fontaine's $`\theta` from relative Frobenius.* If {lean}`A` is
{lean}`π`-adically complete with $`\pi^p \mid p` and surjective relative Frobenius
$`A / (\pi) \to A / (\pi^p)`, then {lean}`fontaineTheta A p` is surjective. -/
theorem surjective_fontaineTheta_of_frobeniusModPow_surjective {π : A}
    {hdvd : π ^ p ∣ (p : A)} [IsAdicComplete (span {π}) A]
    (hsurj : Function.Surjective (TauCeti.frobeniusModPow p hdvd)) :
    Function.Surjective (fontaineTheta A p) :=
  surjective_fontaineTheta (TauCeti.surjective_frobenius_modP_of_frobeniusModPow_surjective hsurj)

/-- Approximating $`-p` modulo {lean}`ϖ.untilt * p` by an untilt produces $`\alpha \in W(A^\flat)`
such that $`p + [\varpi] \alpha \in \ker \theta`. -/
private theorem exists_ker_p_add_teichmuller_mul {ϖ : A♭} {hdvd : ϖ.untilt ^ p ∣ (p : A)}
    [IsAdicComplete (span {ϖ.untilt}) A] (hreg : ϖ.untilt ∈ A⁰)
    (hbij : Function.Bijective (TauCeti.frobeniusModPow p hdvd)) :
    ∃ α : WittVector p A♭,
      (p : WittVector p A♭) + teichmuller p ϖ * α ∈ RingHom.ker (fontaineTheta A p) := by
  have hs := (TauCeti.frobeniusModPow_surjective_iff hdvd).mp hbij.2
  obtain ⟨f, c, hc⟩ := PreTilt.exists_mul_natCast_dvd_sub_untilt hdvd hs (-(p : A))
  have hdvd1 : ϖ.untilt ∣ (p : A) := (dvd_pow_self _ hp.out.ne_zero).trans hdvd
  have hf_dvd : ϖ.untilt ∣ f.untilt := by
    have hfeq : f.untilt = -(p : A) - ϖ.untilt * (p : A) * c := by linear_combination -hc
    rw [hfeq]
    exact dvd_sub (dvd_neg.mpr hdvd1) ((hdvd1.mul_left ϖ.untilt).mul_right c)
  obtain ⟨g, rfl⟩ := (PreTilt.dvd_iff_untilt_dvd hreg hbij.1).mpr hf_dvd
  obtain ⟨w, hw⟩ := surjective_fontaineTheta_of_frobeniusModPow_surjective hbij.2 c
  refine ⟨teichmuller p g + (p : WittVector p A♭) * w, ?_⟩
  suffices (p : A) + ϖ.untilt * (g.untilt + (p : A) * c) = 0 by simpa [hw]
  linear_combination -hc - map_mul PreTilt.untilt ϖ g

/-- One $`[\varpi]`-division step inside $`\ker \theta`: if $`\xi \in \ker \theta` is distinguished
with {lean}`ϖ ∣ ξ.coeff 0`, then every $`x \in \ker \theta` satisfies
$`x \equiv [\varpi] y \pmod{\xi}` for some $`y \in \ker \theta`. -/
private theorem ker_fontaineTheta_div_step {ϖ : A♭} {hdvd : ϖ.untilt ^ p ∣ (p : A)}
    (hreg : ϖ.untilt ∈ A⁰) (hinj : Function.Injective (TauCeti.frobeniusModPow p hdvd))
    {ξ : WittVector p A♭} (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0)
    (hker : ξ ∈ RingHom.ker (fontaineTheta A p)) (x : RingHom.ker (fontaineTheta A p)) :
    ∃ y : RingHom.ker (fontaineTheta A p),
      (x : WittVector p A♭) - teichmuller p ϖ * (y : WittVector p A♭) ∈ span {ξ} := by
  have hdvd1 : ϖ.untilt ∣ (p : A) := (dvd_pow_self _ hp.out.ne_zero).trans hdvd
  have hx0 : PreTilt.coeff 0 ((x : WittVector p A♭).coeff 0) = 0 := by
    rw [← mk_fontaineTheta, RingHom.mem_ker.mp x.property, map_zero]
  have hp_dvd : (p : A) ∣ ((x : WittVector p A♭).coeff 0).untilt := by
    rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, PreTilt.mk_untilt_eq_coeff_zero]
    exact hx0
  have hϖ_dvd : ϖ ∣ (x : WittVector p A♭).coeff 0 :=
    (PreTilt.dvd_iff_untilt_dvd hreg hinj).mpr (hdvd1.trans hp_dvd)
  have hx_mem : (x : WittVector p A♭) ∈ span {ξ, teichmuller p ϖ} := by
    rw [hξ.span_pair_teichmuller_eq hξ₀, mem_span_p_teichmuller_iff]
    exact hϖ_dvd
  obtain ⟨u, y, huy⟩ := mem_span_pair.mp hx_mem
  have hy_ker : y ∈ RingHom.ker (fontaineTheta A p) := by
    rw [RingHom.mem_ker, ← mul_right_mem_nonZeroDivisors_eq_zero_iff hreg]
    simpa [RingHom.mem_ker.mp x.property, RingHom.mem_ker.mp hker] using
      congrArg (fontaineTheta A p) huy
  refine ⟨⟨y, hy_ker⟩, mem_span_singleton.mpr ⟨u, ?_⟩⟩
  linear_combination -huy

/-- If $`\xi \in \ker \theta` is distinguished with {lean}`ϖ ∣ ξ.coeff 0`, then every element of
$`\ker \theta` is divisible by {lean}`ξ`, since its image in the $`[\varpi]`-adically Hausdorff
quotient $`W(A^\flat) / (\xi)` is divisible by $`[\varpi]^n` for all $`n`. -/
private theorem ker_fontaineTheta_le_span {ϖ : A♭} {hdvd : ϖ.untilt ^ p ∣ (p : A)}
    [IsAdicComplete (span {ϖ.untilt}) A] (hreg : ϖ.untilt ∈ A⁰)
    (hinj : Function.Injective (TauCeti.frobeniusModPow p hdvd))
    {ξ : WittVector p A♭} (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0)
    (hker : ξ ∈ RingHom.ker (fontaineTheta A p)) :
    RingHom.ker (fontaineTheta A p) ≤ span {ξ} := by
  have : IsAdicComplete (span {ϖ}) A♭ := PreTilt.isAdicComplete_span_singleton_of_pow_dvd hdvd
  choose F hF using ker_fontaineTheta_div_step hreg hinj hξ hξ₀ hker
  let t : WittVector p A♭ ⧸ span {ξ} := Ideal.Quotient.mk (span {ξ}) (teichmuller p ϖ)
  have : IsAdicComplete (span {t}) (WittVector p A♭ ⧸ span {ξ}) :=
    hξ.isAdicComplete_quotient (Ideal.le_radical (mem_span_singleton.mpr hξ₀))
  intro x hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine IsHausdorff.haus' (I := span {t}) _ fun n ↦ ?_
  have hpow (k : ℕ) (z : RingHom.ker (fontaineTheta A p)) :
      Ideal.Quotient.mk (span {ξ}) (z : WittVector p A♭) =
        t ^ k * Ideal.Quotient.mk (span {ξ}) (F^[k] z : WittVector p A♭) := by
    induction k generalizing z with
    | zero => simp
    | succ k ih =>
      have h1 : Ideal.Quotient.mk (span {ξ}) (z : WittVector p A♭) =
          t * Ideal.Quotient.mk (span {ξ}) (F z : WittVector p A♭) := by
        rw [← map_mul, Ideal.Quotient.eq]
        exact hF z
      rw [h1, Function.iterate_succ_apply, ih (F z), pow_succ', mul_assoc]
  rw [smul_eq_mul, mul_top, SModEq.zero, span_singleton_pow, mem_span_singleton]
  exact ⟨_, hpow n ⟨x, hx⟩⟩

/-- *Generator of $`\ker \theta` of the form $`p + [\varpi] \alpha`* (Scholze, _Étale cohomology of
diamonds_, Lemma 3.14; Bhatt–Morrow–Scholze, Lemma 3.10). Let {lean}`ϖ : PreTilt A p` be such that
{lean}`ϖ.untilt` is a nonzerodivisor of {lean}`A` with {lean}`ϖ.untilt ^ p ∣ p`, {lean}`A` is
{lean}`(ϖ.untilt)`-adically complete, and relative Frobenius
$`A / (\varpi^\sharp) \to A / ((\varpi^\sharp)^p)` is bijective. Then there exists
$`\alpha \in W(\operatorname{PreTilt}(A, p))` such that $`\xi := p + [\varpi] \alpha` is
distinguished, is a nonzerodivisor of $`W(\operatorname{PreTilt}(A, p))`, and generates
$`\ker(\operatorname{fontaineTheta}(A, p))`. -/
theorem exists_ker_fontaineTheta_eq_span_p_add_teichmuller_mul {ϖ : A♭}
    {hdvd : ϖ.untilt ^ p ∣ (p : A)} [IsAdicComplete (span {ϖ.untilt}) A] (hreg : ϖ.untilt ∈ A⁰)
    (hbij : Function.Bijective (TauCeti.frobeniusModPow p hdvd)) :
    ∃ α : WittVector p A♭,
      ((p : WittVector p A♭) + teichmuller p ϖ * α).IsDistinguished ∧
        (p : WittVector p A♭) + teichmuller p ϖ * α ∈ (WittVector p A♭)⁰ ∧
        RingHom.ker (fontaineTheta A p) = span {(p : WittVector p A♭) + teichmuller p ϖ * α} := by
  have : IsAdicComplete (span {ϖ}) A♭ := PreTilt.isAdicComplete_span_singleton_of_pow_dvd hdvd
  obtain ⟨α, hker⟩ := exists_ker_p_add_teichmuller_mul hreg hbij
  have hξ : ((p : WittVector p A♭) + teichmuller p ϖ * α).IsDistinguished :=
    isDistinguished_p_add_teichmuller_mul_of_isAdicComplete (mem_span_singleton_self ϖ) α
  have hξ₀_dvd : ϖ ∣ ((p : WittVector p A♭) + teichmuller p ϖ * α).coeff 0 :=
    mem_span_p_teichmuller_iff.mp
      (add_mem (subset_span (by simp)) (mul_mem_right _ _ (subset_span (by simp))))
  have hξ_reg : (p : WittVector p A♭) + teichmuller p ϖ * α ∈ (WittVector p A♭)⁰ :=
    hξ.mem_nonZeroDivisors (Ideal.le_radical (mem_span_singleton.mpr hξ₀_dvd))
  refine ⟨α, hξ, hξ_reg, le_antisymm (ker_fontaineTheta_le_span hreg hbij.1 hξ hξ₀_dvd hker) ?_⟩
  exact span_le.mpr (Set.singleton_subset_iff.mpr hker)

/-- Transport $`(\pi)`-adic completeness, regularity, and bijectivity of relative Frobenius along an
associated element $`\varpi \in \operatorname{PreTilt}(A, p)` obtained from
{name}`PreTilt.exists_associated_untilt`. -/
private theorem exists_untilt_of_frobeniusModPow_bijective {π : A} {hdvd : π ^ p ∣ (p : A)}
    [IsAdicComplete (span {π}) A] (hreg : π ∈ A⁰)
    (hbij : Function.Bijective (TauCeti.frobeniusModPow p hdvd)) :
    ∃ (ϖ : A♭) (hdvd' : ϖ.untilt ^ p ∣ (p : A)),
      IsAdicComplete (span {ϖ.untilt}) A ∧ ϖ.untilt ∈ A⁰ ∧
        Function.Bijective (TauCeti.frobeniusModPow p hdvd') := by
  have hs := (TauCeti.frobeniusModPow_surjective_iff hdvd).mp hbij.2
  obtain ⟨ϖ, -, hassoc⟩ := PreTilt.exists_associated_untilt hdvd hs
  have hspan : span {ϖ.untilt} = span {π} := by
    obtain ⟨u, hu⟩ := hassoc
    rw [← hu, span_singleton_mul_right_unit u.isUnit]
  have hc : IsAdicComplete (span {ϖ.untilt}) A := hspan ▸ inferInstance
  have hdvd' : ϖ.untilt ^ p ∣ (p : A) := (pow_dvd_pow_of_dvd hassoc.symm.dvd p).trans hdvd
  have hinj' : Function.Injective (TauCeti.frobeniusModPow p hdvd') :=
    (TauCeti.frobeniusModPow_injective_iff hdvd').mpr fun y hy ↦
      hassoc.symm.dvd.trans
        (((TauCeti.frobeniusModPow_injective_iff hdvd).mp hbij.1) y
          ((pow_dvd_pow_of_dvd hassoc.dvd p).trans hy))
  have hsurj' : Function.Surjective (TauCeti.frobeniusModPow p hdvd') :=
    (TauCeti.frobeniusModPow_surjective_iff hdvd').mpr fun x ↦
      (hs x).imp fun _ ↦ (pow_dvd_pow_of_dvd hassoc.symm.dvd p).trans
  obtain ⟨u, hu⟩ := hassoc
  have hreg' : ϖ.untilt ∈ A⁰ := hu ▸ mul_mem hreg u.isUnit.mem_nonZeroDivisors
  exact ⟨ϖ, hdvd', hc, hreg', hinj', hsurj'⟩

/-- *Regular distinguished generator of $`\ker \theta`* (Bhatt–Morrow–Scholze, *Integral
{lean}`p`-adic Hodge theory*, Lemma 3.10). If {lean}`A` is {lean}`π`-adically complete for a
nonzerodivisor {lean}`π` with $`\pi^p \mid p` and bijective relative Frobenius
$`A / (\pi) \to A / (\pi^p)`, then $`\ker(\operatorname{fontaineTheta}(A, p))` is generated by a
distinguished nonzerodivisor of $`W(\operatorname{PreTilt}(A, p))`. -/
theorem exists_isDistinguished_mem_nonZeroDivisors_ker_fontaineTheta {π : A}
    {hdvd : π ^ p ∣ (p : A)} [IsAdicComplete (span {π}) A] (hreg : π ∈ A⁰)
    (hbij : Function.Bijective (TauCeti.frobeniusModPow p hdvd)) :
    ∃ ξ : WittVector p A♭,
      ξ.IsDistinguished ∧ ξ ∈ (WittVector p A♭)⁰ ∧
        RingHom.ker (fontaineTheta A p) = span {ξ} := by
  obtain ⟨ϖ, hdvd', hc, hreg', hbij'⟩ := exists_untilt_of_frobeniusModPow_bijective hreg hbij
  obtain ⟨α, hξ, hξ_reg, hker⟩ :=
    exists_ker_fontaineTheta_eq_span_p_add_teichmuller_mul hreg' hbij'
  exact ⟨_, hξ, hξ_reg, hker⟩

end Regular

/-- If $`x \mapsto x^p` is surjective on {lean}`A` and
{lean}`RingHom.ker (fontaineTheta A p) ≤ Ideal.span {w}`, then the untilt of the zeroth Witt
coordinate of {lean}`w` divides {lean}`p` in {lean}`A`. -/
theorem untilt_coeff_zero_dvd_natCast {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
    {w : WittVector p (PreTilt A p)}
    (hker : RingHom.ker (fontaineTheta A p) ≤ Ideal.span {w})
    (hroot : Function.Surjective fun x : A ↦ x ^ p) :
    (w.coeff 0).untilt ∣ (p : A) := by
  obtain ⟨ϖ, hϖ⟩ := PreTilt.untilt_surjective hroot (p : A)
  have hmem : (p : WittVector p (PreTilt A p)) - teichmuller p ϖ ∈
      RingHom.ker (fontaineTheta A p) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, fontaineTheta_teichmuller, hϖ, sub_self]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hker hmem)
  have hcoeff := congrArg constantCoeff hc
  simp only [map_sub, map_natCast, CharP.cast_eq_zero, zero_sub, map_mul, constantCoeff_apply,
    teichmuller_coeff_zero] at hcoeff
  have hdvd_tilt : w.coeff 0 ∣ ϖ := ⟨-c.coeff 0, by linear_combination -hcoeff⟩
  simpa only [hϖ] using map_dvd PreTilt.untilt hdvd_tilt

end WittVector

end
