/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Frobenius.RootClosure
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.ShiftedFontaineTheta
import scripts.DocRoles

set_option doc.verso true

/-!
# An integral perfectoid ring and its tilt modulo divisors of $`p`

Let $`A` be a nonzero integral perfectoid ring ({name}`TauCeti.Perfectoid.IsIntegralPerfectoid`),
with tilt $`A^\flat` = {name}`PreTilt` applied to $`A` and $`p`, sharp map $`x \mapsto x^\sharp`,
where $`x^\sharp` is {name}`PreTilt.untilt` of $`x` and Fontaine's map $`\theta : W(A^\flat) \to A`.
No nonzerodivisor hypothesis is made: $`A` may have $`p`-torsion and zero divisors. This file shows
that $`A` and $`A^\flat` agree modulo every divisor of $`p` that is a sharp, and deduces that
relative Frobenius $`A / \pi \to A / \pi^p` is bijective.

* *Generators of $`\ker \theta`.* The zeroth Witt coordinate of every element of $`\ker \theta` lies
  in the Jacobson radical of $`A^\flat`
  ({name}`WittVector.coeff_zero_mem_jacobson_of_mem_ker_fontaineTheta`), so a distinguished multiple
  $`y \xi` of an element $`\xi \in \ker \theta` forces $`y` to be a unit and $`\xi` to be
  distinguished ({name}`WittVector.isDistinguished_mul_iff_of_coeff_zero_mem_jacobson`). As
  $`\ker \theta` is principal and contains a distinguished element, an element of $`\ker \theta`
  generates it exactly when it is distinguished. A generator $`\xi = [\xi_0] + p u` then has
  $`(\xi_0)^\sharp = -p\,\theta(u)`, a unit multiple of $`p`, so $`A^\flat` is $`(\xi_0)`-adically
  complete and $`\xi` is a nonzerodivisor of $`W(A^\flat)`.
* *The tilt modulo $`t`.* Let $`t : A^\flat` with $`t^\sharp \mid p`, and let $`g = [g_0] + p u` be
  a distinguished generator of $`\ker \theta`. Comparing Witt coordinates modulo $`t` in
  $`p = z g + [t] w` shows $`t \mid g_0`. Hence $`\ker \theta = (p + [t] \alpha)` for some $`\alpha`
  and $`\ker \theta + ([t]) = (p, [t])`, so $`A / t^\sharp = W(A^\flat) / (\ker \theta, [t])` is
  $`W(A^\flat) / (p, [t]) = A^\flat / t`: divisibility by $`t` in $`A^\flat` is detected by the
  sharp map, and $`x \mapsto x^\sharp` induces a ring isomorphism
  $`A^\flat / (t) \simeq_{+*} A / (t^\sharp)`. For $`t = (\varpi^\flat)^p` with
  $`((\varpi^\flat)^\sharp)^p \mid p` this is
  $`A^\flat / (\varpi^\flat)^p \cong A / ((\varpi^\flat)^\sharp)^p`; for $`t = p^\flat` with
  $`(p^\flat)^\sharp` a unit multiple of $`p`, it is $`A^\flat / p^\flat \cong A / p`. Divisibility
  also shows that the ideal $`(t)` of $`A^\flat` depends only on the ideal $`(t^\sharp)` of $`A`.
* *Relative Frobenius.* For $`\pi` with $`\pi^p \mid p` and $`A` $`\pi`-adically complete, $`\pi` is
  a unit multiple of some $`\varpi^\sharp`, and Frobenius $`A / \pi \to A / \pi^p` is identified
  with the Frobenius $`A^\flat / \varpi \to A^\flat / \varpi^p` of the perfect ring $`A^\flat`,
  which is bijective.

## Main results

* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineThetaShifted`,
  {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.ker_fontaineThetaShifted_eq_span_iff_isDistinguished`,
  {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineThetaShifted_eq_span`,
  {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.isPrincipal_ker_fontaineThetaShifted`:
  surjectivity, distinguished-generator characterization, and principality of $`\ker \theta_n`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_isDistinguished`:
  an element of $`\ker \theta` generates $`\ker \theta` if and only if it is distinguished.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span`:
  every generator of $`\ker \theta` is distinguished.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineTheta_eq_span`:
  $`\ker \theta` has a distinguished generator.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.dvd_coeff_zero_of_ker_fontaineTheta_eq_span`:
  for $`t^\sharp \mid p`, $`t` divides the zeroth Witt coordinate of every generator of
  $`\ker \theta`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_ker_fontaineTheta_eq_span_p_add_teichmuller_mul`:
  for $`t^\sharp \mid p`, $`\ker \theta = (p + [t] \alpha)` for some $`\alpha`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.ker_fontaineTheta_sup_span_teichmuller`: for
  $`t^\sharp \mid p`, $`\ker \theta + ([t]) = (p, [t])`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.dvd_iff_untilt_dvd`: for $`t^\sharp \mid p`,
  $`t \mid x` in $`A^\flat` if and only if $`t^\sharp \mid x^\sharp` in $`A`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.span_singleton_eq_span_singleton_iff_untilt`:
  for $`s^\sharp \mid p` and $`t^\sharp \mid p`, $`(s) = (t)` in $`A^\flat` if and only if
  $`(s^\sharp) = (t^\sharp)` in $`A`.
* {forward}`PreTilt.quotientSpanEquiv`: for $`t^\sharp \mid p`, the sharp map induces
  $`A^\flat / (t) \simeq_{+*} A / (t^\sharp)`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.associated_untilt_coeff_zero`: for a generator
  $`g` of $`\ker \theta`, $`(g_0)^\sharp` is a unit multiple of $`p`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_associated_untilt_natCast`: some
  $`t : A^\flat` has $`t^\sharp` a unit multiple of $`p`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_mem_ringJacobson`: the sharp map sends
  the Jacobson radical of $`A^\flat` into that of $`A`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.isAdicComplete_span_coeff_zero`: for a generator
  $`g` of $`\ker \theta`, $`A^\flat` is $`(g_0)`-adically complete.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.isAdicComplete_preTilt_iff`: for
  $`t^\sharp \mid p`, $`A^\flat` is $`t`-adically complete if and only if $`A` is
  $`t^\sharp`-adically complete.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span`:
  every generator of $`\ker \theta` is a nonzerodivisor of $`W(A^\flat)`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.frobeniusModPow_injective`,
  {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.frobeniusModPow_bijective`: for $`\pi^p \mid p`
  with $`A` $`\pi`-adically complete, relative Frobenius $`A / \pi \to A / \pi^p` is bijective.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.isPRootClosed_bot`: if moreover $`\pi` is a
  nonzerodivisor, $`A` is $`p`-root closed in $`A[1/\pi]`.

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Lemma 3.10(i) and its proof,
  and Remark 3.11.
* K. Česnavičius, P. Scholze, _Purity for flat cohomology_, (2.1.2.2), §2.1.7 and
  Proposition 2.1.9.
-/

public section

open Ideal WittVector
open scoped nonZeroDivisors

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]

section Tilt

variable [Fact ¬IsUnit (p : A)]

/-- $`\ker \theta` contains a distinguished element. If $`\pi^p \mid p` and {lean}`A` is
$`\pi`-adically complete, then $`\pi` is a unit multiple of some $`\varpi^\sharp`
(Bhatt–Morrow–Scholze, Lemma 3.9), $`A^\flat` is $`(\varpi)`-adically complete, and writing
$`p = \varpi^\sharp \theta(\gamma)` gives the distinguished element $`p - [\varpi] \gamma` of
$`\ker \theta`. -/
private theorem exists_mem_ker_isDistinguished :
    ∃ ξ ∈ RingHom.ker (fontaineTheta A p), ξ.IsDistinguished := by
  obtain ⟨π, hπ, hπc⟩ := exists_adic_element (p := p) (A := A)
  obtain ⟨ϖ, -, hassoc⟩ := exists_associated_untilt hπ
  have hϖ : ϖ.untilt ∣ (p : A) := hassoc.symm.dvd.trans ((dvd_pow_self π hp.out.ne_zero).trans hπ)
  have : IsAdicComplete (span {ϖ.untilt}) A := by
    obtain ⟨u, hu⟩ := hassoc
    rwa [← hu, span_singleton_mul_right_unit u.isUnit]
  have := PreTilt.isAdicComplete_span_singleton hϖ
  obtain ⟨c, hc⟩ := hϖ
  obtain ⟨γ, rfl⟩ := surjective_fontaineTheta (p := p) c
  refine ⟨(p : WittVector p (PreTilt A p)) + teichmuller p ϖ * -γ, ?_,
    isDistinguished_p_add_teichmuller_mul_of_isAdicComplete (mem_span_singleton_self ϖ) _⟩
  rw [RingHom.mem_ker, map_add, map_mul, map_neg, map_natCast, fontaineTheta_teichmuller, hc]
  ring

/-- *Generators of $`\ker \theta` are the distinguished elements of $`\ker \theta`*
(Bhatt–Morrow–Scholze, _Integral {lean}`p`-adic Hodge theory_, Remark 3.11). For an integral
perfectoid ring {lean}`A`, possibly with {lean}`p`-torsion, an element $`\xi \in \ker \theta`
generates $`\ker \theta` if and only if its first Witt coordinate is a unit. -/
theorem ker_fontaineTheta_eq_span_iff_isDistinguished {ξ : WittVector p (PreTilt A p)}
    (hξ : ξ ∈ RingHom.ker (fontaineTheta A p)) :
    RingHom.ker (fontaineTheta A p) = span {ξ} ↔ ξ.IsDistinguished := by
  have hξ₀ := coeff_zero_mem_jacobson_of_mem_ker_fontaineTheta hξ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- A distinguished element of `ker θ` is a multiple `y ξ` of `ξ`.
    obtain ⟨d, hd, hdd⟩ := exists_mem_ker_isDistinguished (p := p) (A := A)
    rw [h] at hd
    obtain ⟨y, rfl⟩ := mem_span_singleton'.mp hd
    exact ((isDistinguished_mul_iff_of_coeff_zero_mem_jacobson hξ₀ y).mp hdd).2
  · -- `ξ` is a multiple `y g` of a generator `g` of `ker θ`, and `y` is a unit.
    obtain ⟨g, hg⟩ := (isPrincipal_ker_fontaineTheta (p := p) (A := A)).principal
    rw [submodule_span_eq] at hg
    have hg₀ := coeff_zero_mem_jacobson_of_mem_ker_fontaineTheta
      (hg ▸ mem_span_singleton_self g : g ∈ RingHom.ker (fontaineTheta A p))
    obtain ⟨y, rfl⟩ := mem_span_singleton'.mp (hg ▸ hξ)
    rw [hg, span_singleton_mul_left_unit
      ((isDistinguished_mul_iff_of_coeff_zero_mem_jacobson hg₀ y).mp h).1]

/-- *A generator of $`\ker \theta` is distinguished* (Bhatt–Morrow–Scholze, *Integral {lean}`p`-adic
Hodge theory*, Remark 3.11): the forward direction of
{name}`ker_fontaineTheta_eq_span_iff_isDistinguished`. -/
theorem isDistinguished_of_ker_fontaineTheta_eq_span {g : WittVector p (PreTilt A p)}
    (hg : RingHom.ker (fontaineTheta A p) = span {g}) : g.IsDistinguished :=
  (ker_fontaineTheta_eq_span_iff_isDistinguished (hg ▸ mem_span_singleton_self g)).mp hg

/-- $`\ker \theta` is generated by a distinguished element. -/
theorem exists_isDistinguished_ker_fontaineTheta_eq_span :
    ∃ g : WittVector p (PreTilt A p),
      g.IsDistinguished ∧ RingHom.ker (fontaineTheta A p) = span {g} := by
  obtain ⟨g, hg⟩ := (isPrincipal_ker_fontaineTheta (p := p) (A := A)).principal
  rw [submodule_span_eq] at hg
  exact ⟨g, isDistinguished_of_ker_fontaineTheta_eq_span hg, hg⟩

/-- The {lean}`n`-fold Frobenius-shifted Fontaine map $`\theta_n : W(A^\flat) \to A` of an integral
perfectoid ring is surjective. -/
theorem surjective_fontaineThetaShifted (n : ℕ) :
    Function.Surjective (TauCeti.WittVector.fontaineThetaShifted A p n) :=
  (TauCeti.WittVector.surjective_fontaineThetaShifted_iff n).mpr surjective_fontaineTheta

/-- *Generators of $`\ker \theta_n` are the distinguished elements of $`\ker \theta_n`.* For an
integral perfectoid ring, an element of $`\ker \theta_n` generates it if and only if its first Witt
coordinate is a unit. -/
theorem ker_fontaineThetaShifted_eq_span_iff_isDistinguished (n : ℕ)
    {ξ : WittVector p (PreTilt A p)}
    (hξ : ξ ∈ RingHom.ker (TauCeti.WittVector.fontaineThetaShifted A p n)) :
    RingHom.ker (TauCeti.WittVector.fontaineThetaShifted A p n) = span {ξ} ↔
      ξ.IsDistinguished := by
  obtain ⟨η, rfl⟩ := (frobeniusEquiv p (PreTilt A p) ^ n).surjective ξ
  rw [TauCeti.WittVector.frobeniusEquiv_pow_mem_ker_fontaineThetaShifted_iff] at hξ
  rw [TauCeti.WittVector.ker_fontaineThetaShifted_eq_span_frobeniusEquiv_pow_iff,
    isDistinguished_frobeniusEquiv_pow_iff,
    ker_fontaineTheta_eq_span_iff_isDistinguished hξ]

/-- $`\ker \theta_n` has a distinguished generator, namely $`\varphi^n(\xi)` for a distinguished
generator $`\xi` of $`\ker \theta`. -/
theorem exists_isDistinguished_ker_fontaineThetaShifted_eq_span (n : ℕ) :
    ∃ g : WittVector p (PreTilt A p),
      g.IsDistinguished ∧
        RingHom.ker (TauCeti.WittVector.fontaineThetaShifted A p n) = span {g} := by
  obtain ⟨g, hg, hker⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  exact ⟨(frobeniusEquiv p (PreTilt A p) ^ n) g,
    (isDistinguished_frobeniusEquiv_pow_iff n).mpr hg,
    TauCeti.WittVector.ker_fontaineThetaShifted_eq_span_frobeniusEquiv_pow hker n⟩

/-- The kernel of the {lean}`n`-fold Frobenius-shifted Fontaine map of an integral perfectoid ring
is principal. -/
theorem isPrincipal_ker_fontaineThetaShifted (n : ℕ) :
    (RingHom.ker (TauCeti.WittVector.fontaineThetaShifted A p n)).IsPrincipal :=
  have ⟨g, _, hg⟩ := exists_isDistinguished_ker_fontaineThetaShifted_eq_span (p := p) (A := A) n
  ⟨⟨g, hg⟩⟩

/-- *The zeroth Witt coordinate of a generator of $`\ker \theta` is divisible by {lean}`t`* whenever
$`t^\sharp \mid p`. For instance $`(\varpi^\flat)^p \mid \xi_0` for a generator $`\xi` of
$`\ker \theta` when $`((\varpi^\flat)^\sharp)^p \mid p`. The generator $`g = [g_0] + p u` is
distinguished ({name}`ker_fontaineTheta_eq_span_iff_isDistinguished`). Writing $`p = z g + [t] w`
gives $`p (1 - u z) = [g_0] z + [t] w`; modulo {lean}`t` the zeroth and first Witt coordinates give
$`t \mid g_0 z_0` and $`t \mid (1 - u_0 z_0)^p - g_0^p z_1`, hence $`t \mid g_0 (1 - g_0^p z_1)`,
and $`1 - g_0^p z_1` is a unit as $`g_0` lies in the Jacobson radical. -/
theorem dvd_coeff_zero_of_ker_fontaineTheta_eq_span {g : WittVector p (PreTilt A p)}
    (hg : RingHom.ker (fontaineTheta A p) = span {g}) {t : PreTilt A p}
    (ht : t.untilt ∣ (p : A)) : t ∣ g.coeff 0 := by
  have hgk : g ∈ RingHom.ker (fontaineTheta A p) := hg ▸ mem_span_singleton_self g
  have hg₀ := coeff_zero_mem_jacobson_of_mem_ker_fontaineTheta hgk
  obtain ⟨u, hu⟩ :=
    isDistinguished_iff_exists_unit.mp (isDistinguished_of_ker_fontaineTheta_eq_span hg)
  obtain ⟨c, hc⟩ := ht
  obtain ⟨w, rfl⟩ := surjective_fontaineTheta (p := p) c
  have hmem : (p : WittVector p (PreTilt A p)) - teichmuller p t * w ∈ span {g} := by
    rw [← hg, RingHom.mem_ker, map_sub, map_mul, map_natCast, fontaineTheta_teichmuller, hc,
      sub_self]
  obtain ⟨z, hz⟩ := mem_span_singleton'.mp hmem
  generalize g.coeff 0 = g₀ at hu hg₀ ⊢
  have heq : (p : WittVector p (PreTilt A p)) * (1 - ↑u * z) =
      teichmuller p g₀ * z + teichmuller p t * w := by
    linear_combination -hz + z * hu
  -- Modulo `t`, the Witt coordinates of `p (1 - u z)` and `[g₀] z` agree.
  have hmod (n : ℕ) :
      t ∣ ((p : WittVector p (PreTilt A p)) * (1 - ↑u * z)).coeff n -
        (teichmuller p g₀ * z).coeff n := by
    have h := congrArg (fun x ↦ (WittVector.map (Ideal.Quotient.mk (span {t})) x).coeff n) heq
    simp only [map_add, map_mul (WittVector.map _) (teichmuller p t), map_teichmuller,
      Ideal.Quotient.mk_singleton_self, teichmuller_zero, zero_mul, add_zero, map_coeff] at h
    rw [← mem_span_singleton, ← Ideal.Quotient.eq]
    exact h
  have h₀ : t ∣ g₀ * z.coeff 0 := by
    simpa [mul_coeff_zero, coeff_p_zero] using hmod 0
  -- The first Witt coordinates of `p (1 - u z)` and of `[g₀] z`.
  have hp₁ : ((p : WittVector p (PreTilt A p)) * (1 - ↑u * z)).coeff 1 =
      1 - (u : WittVector p (PreTilt A p)).coeff 0 ^ p * z.coeff 0 ^ p := by
    rw [mul_comm, mul_charP_coeff_succ, sub_coeff_zero, one_coeff_zero, mul_coeff_zero,
      sub_pow_char, one_pow, mul_pow]
  have hg₁ : (teichmuller p g₀ * z).coeff 1 = g₀ ^ p * z.coeff 1 := by
    rw [mul_coeff_one_charP, teichmuller_coeff_pos p g₀ 1 one_pos, teichmuller_coeff_zero,
      mul_zero, add_zero]
  have h₁ := hmod 1
  rw [hp₁, hg₁] at h₁
  have hz₀ : z.coeff 0 ^ p = z.coeff 0 ^ (p - 1) * z.coeff 0 := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  have hunit : IsUnit (1 - g₀ ^ p * z.coeff 1) := by
    have h := Ring.mem_jacobson_iff.mp
      (mul_mem_right (z.coeff 1) _ (pow_mem_of_mem _ hg₀ p hp.out.pos)) (-1)
    rwa [mul_neg_one, neg_add_eq_sub] at h
  refine (hunit.dvd_mul_right).mp ?_
  have h := dvd_add (h₁.mul_left g₀)
    (h₀.mul_right ((u : WittVector p (PreTilt A p)).coeff 0 ^ p * z.coeff 0 ^ (p - 1)))
  convert h using 1
  linear_combination g₀ * (u : WittVector p (PreTilt A p)).coeff 0 ^ p * hz₀

/-- *$`\ker \theta + ([t]) = (p, [t])`* for $`t : A^\flat` with $`t^\sharp \mid p`. Thus
$`A / t^\sharp = W(A^\flat) / (\ker \theta, [t])` is $`W(A^\flat) / (p, [t]) = A^\flat / t`. -/
theorem ker_fontaineTheta_sup_span_teichmuller {t : PreTilt A p} (ht : t.untilt ∣ (p : A)) :
    RingHom.ker (fontaineTheta A p) ⊔ span {teichmuller p t} =
      span {(p : WittVector p (PreTilt A p)), teichmuller p t} := by
  obtain ⟨g, hgd, hg⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  rw [hg, ← span_insert]
  exact hgd.span_pair_teichmuller_eq (dvd_coeff_zero_of_ker_fontaineTheta_eq_span hg ht)

/-- *A generator of $`\ker \theta` of the form $`p + [t] \alpha`* (Bhatt–Morrow–Scholze, *Integral
{lean}`p`-adic Hodge theory*, proof of Lemma 3.10). If $`t : A^\flat` has $`t^\sharp \mid p`, then
$`\ker \theta` is generated by $`p + [t] \alpha` for some $`\alpha : W(A^\flat)`. -/
theorem exists_ker_fontaineTheta_eq_span_p_add_teichmuller_mul {t : PreTilt A p}
    (ht : t.untilt ∣ (p : A)) :
    ∃ α : WittVector p (PreTilt A p),
      RingHom.ker (fontaineTheta A p) =
        span {(p : WittVector p (PreTilt A p)) + teichmuller p t * α} := by
  obtain ⟨g, hgd, hg⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  obtain ⟨h, hh⟩ := dvd_coeff_zero_of_ker_fontaineTheta_eq_span hg ht
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hgd
  -- `g = [t h] + p u = u (p + [t] [h] u⁻¹)`.
  have hgu : g = ↑u * ((p : WittVector p (PreTilt A p)) +
      teichmuller p t * (teichmuller p h * ↑u⁻¹)) := by
    rw [hu, hh, map_mul]
    linear_combination -(teichmuller p t * teichmuller p h) * u.mul_inv
  exact ⟨_, by rw [hg, hgu, span_singleton_mul_left_unit u.isUnit]⟩

/-- *Divisibility in the tilt is detected by the sharp map.* If $`t : A^\flat` has
$`t^\sharp \mid p`, then $`t \mid x` in $`A^\flat` if and only if $`t^\sharp \mid x^\sharp` in
{lean}`A` (Česnavičius–Scholze, *Purity for flat cohomology*, (2.1.2.2)). For instance
$`(\varpi^\flat)^p \mid p^\flat` whenever $`((\varpi^\flat)^\sharp)^p \mid p` and
$`(p^\flat)^\sharp` is a unit multiple of {lean}`p`. -/
theorem dvd_iff_untilt_dvd {t : PreTilt A p} (ht : t.untilt ∣ (p : A)) {x : PreTilt A p} :
    t ∣ x ↔ t.untilt ∣ x.untilt := by
  refine ⟨map_dvd PreTilt.untilt, fun ⟨a, ha⟩ ↦ ?_⟩
  obtain ⟨b, rfl⟩ := surjective_fontaineTheta (p := p) a
  -- `[x] = ([x] - [t] b) + [t] b` with `θ([x] - [t] b) = x♯ - t♯ θ(b) = 0`.
  have hker : teichmuller p x - teichmuller p t * b ∈ RingHom.ker (fontaineTheta A p) := by
    rw [RingHom.mem_ker, map_sub, map_mul, fontaineTheta_teichmuller, fontaineTheta_teichmuller,
      ha, sub_self]
  have hmem := Submodule.add_mem_sup (T := span {teichmuller p t}) hker
    (mem_span_singleton.mpr (dvd_mul_right (teichmuller p t) b))
  rw [sub_add_cancel, ker_fontaineTheta_sup_span_teichmuller ht, mem_span_p_teichmuller_iff,
    teichmuller_coeff_zero] at hmem
  exact hmem

/-- *The ideal $`(t)` of the tilt depends only on $`(t^\sharp)`* (Česnavičius–Scholze, *Purity for
flat cohomology*, (2.1.2.2)). If $`s, t : A^\flat` have $`s^\sharp \mid p` and $`t^\sharp \mid p`,
then $`(s) = (t)` in $`A^\flat` if and only if $`(s^\sharp) = (t^\sharp)` in {lean}`A`. -/
theorem span_singleton_eq_span_singleton_iff_untilt {s t : PreTilt A p}
    (hs : s.untilt ∣ (p : A)) (ht : t.untilt ∣ (p : A)) :
    span {s} = span {t} ↔ span {s.untilt} = span {t.untilt} := by
  simp only [le_antisymm_iff, span_singleton_le_span_singleton, dvd_iff_untilt_dvd hs,
    dvd_iff_untilt_dvd ht]

/-- *The sharp of $`p^\flat` is a unit multiple of {lean}`p`.* If {lean}`g` generates
$`\ker \theta`, then $`(g_0)^\sharp` is associated to {lean}`p`: writing the distinguished generator
as $`g = [g_0] + p u` with $`u` a unit, $`0 = \theta(g) = (g_0)^\sharp + p\,\theta(u)`. So $`g_0` is
a choice of $`p^\flat`. -/
theorem associated_untilt_coeff_zero {g : WittVector p (PreTilt A p)}
    (hg : RingHom.ker (fontaineTheta A p) = span {g}) :
    Associated (g.coeff 0).untilt (p : A) :=
  associated_untilt_coeff_zero_of_isDistinguished (hg ▸ mem_span_singleton_self g)
    (isDistinguished_of_ker_fontaineTheta_eq_span hg)

/-- *Some sharp is a unit multiple of {lean}`p`.* The tilt of an integral perfectoid ring {lean}`A`
contains an element $`t` whose sharp $`t^\sharp` is associated to {lean}`p`; for instance
$`t = p^\flat` ({name}`associated_untilt_coeff_zero`). -/
theorem exists_associated_untilt_natCast : ∃ t : PreTilt A p, Associated t.untilt (p : A) :=
  let ⟨_, _, hg⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  ⟨_, associated_untilt_coeff_zero hg⟩

/-- *The sharp map preserves the Jacobson radical.* If {lean}`e` lies in the Jacobson radical of the
tilt of an integral perfectoid ring {lean}`A`, then $`e^\sharp` lies in the Jacobson radical of
{lean}`A`.
-/
theorem untilt_mem_ringJacobson {e : PreTilt A p} (he : e ∈ Ring.jacobson (PreTilt A p)) :
    e.untilt ∈ Ring.jacobson A := by
  rw [Ring.mem_jacobson_iff]
  intro y
  have : IsLocalHom (Ideal.Quotient.mk (span {(p : A)})) :=
    isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson _)
  refine IsUnit.of_map (Ideal.Quotient.mk (span {(p : A)})) _ ?_
  obtain ⟨y', hy'⟩ := coeff_surjective (p := p) 0 (Ideal.Quotient.mk (span {(p : A)}) y)
  simpa only [map_add, map_mul, map_one, hy', ← PreTilt.mk_untilt_eq_coeff_zero] using
    (Ring.mem_jacobson_iff.mp he y').map (PreTilt.coeff 0)

/-- *The tilt is complete for the zeroth Witt coordinate of a generator of $`\ker \theta`.* If
{lean}`g` generates $`\ker \theta`, then $`A^\flat` is $`(g_0)`-adically complete and separated:
$`(g_0)^\sharp` is a unit multiple of {lean}`p` ({name}`associated_untilt_coeff_zero`;
Česnavičius–Scholze, _Purity for flat cohomology_, §2.1.2). -/
theorem isAdicComplete_span_coeff_zero {g : WittVector p (PreTilt A p)}
    (hg : RingHom.ker (fontaineTheta A p) = span {g}) :
    IsAdicComplete (span {g.coeff 0}) (PreTilt A p) := by
  have h := associated_untilt_coeff_zero hg
  have : IsAdicComplete (span {(g.coeff 0).untilt}) A := by
    obtain ⟨u, hu⟩ := h
    rw [← span_singleton_mul_right_unit u.isUnit, hu]
    infer_instance
  exact PreTilt.isAdicComplete_span_singleton h.dvd

/-- For {lean}`t` in the tilt of an integral perfectoid ring with $`t^\sharp \mid p`, the tilt is
{lean}`t`-adically complete if and only if the ring is $`t^\sharp`-adically complete. -/
theorem isAdicComplete_preTilt_iff {t : PreTilt A p} (ht : t.untilt ∣ (p : A)) :
    IsAdicComplete (span {t}) (PreTilt A p) ↔ IsAdicComplete (span {t.untilt}) A := by
  refine ⟨fun h ↦ ?_, fun h ↦ PreTilt.isAdicComplete_span_singleton ht⟩
  have : IsAdicComplete (span {t}) (PreTilt A p) := h
  obtain ⟨ξ, hdist, hker⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  let x := Ideal.Quotient.mk (span {ξ}) (teichmuller p t)
  have hx : IsAdicComplete (span {x}) (WittVector p (PreTilt A p) ⧸ span {ξ}) :=
    hdist.isAdicComplete_quotient
      (Ideal.le_radical (Ideal.mem_span_singleton.mpr
        (dvd_coeff_zero_of_ker_fontaineTheta_eq_span hker ht)))
  let e : (WittVector p (PreTilt A p) ⧸ span {ξ}) ≃+* A :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (surjective_fontaineTheta (p := p) (A := A)))
  have he : e x = t.untilt := by
    simp [e, x, fontaineTheta_teichmuller]
  have hmap : (span {x}).map (e : _ →+* A) = span {t.untilt} := by
    rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe, he]
  exact hmap ▸ (IsAdicComplete.congr_ringEquiv (span {x}) e).mpr hx

/-- *Generators of $`\ker \theta` are nonzerodivisors* (Bhatt–Morrow–Scholze, *Integral
{lean}`p`-adic Hodge theory*, Lemma 3.10 and Remark 3.11). For an integral perfectoid ring
{lean}`A`, possibly with {lean}`p`-torsion, every generator of $`\ker \theta` is a nonzerodivisor of
$`W(A^\flat)`. -/
theorem mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span {g : WittVector p (PreTilt A p)}
    (hg : RingHom.ker (fontaineTheta A p) = span {g}) : g ∈ (WittVector p (PreTilt A p))⁰ := by
  have := isAdicComplete_span_coeff_zero hg
  exact (isDistinguished_of_ker_fontaineTheta_eq_span hg).mem_nonZeroDivisors
    (le_radical (mem_span_singleton_self _))

end Tilt

/-- *Relative Frobenius of an integral perfectoid ring is injective* (Bhatt–Morrow–Scholze,
_Integral {lean}`p`-adic Hodge theory_, Lemma 3.10(i)). If $`\pi^p \mid p` and {lean}`A` is
{lean}`π`-adically complete, then Frobenius $`A / (\pi) \to A / (\pi^p)` is injective:
$`\pi^p \mid y^p` implies $`\pi \mid y`. No nonzerodivisor hypothesis on {lean}`π` is needed. -/
theorem frobeniusModPow_injective {π : A} (h : π ^ p ∣ (p : A)) [IsAdicComplete (span {π}) A] :
    Function.Injective (frobeniusModPow p h) := by
  rw [frobeniusModPow_injective_iff]
  intro y hy
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : Fact ¬IsUnit (p : A) := ⟨not_isUnit_natCast⟩
  -- Replace `π` by an associated sharp `ϖ♯`.
  obtain ⟨ϖ, -, hassoc⟩ := exists_associated_untilt h
  have hϖp : ϖ.untilt ^ p ∣ (p : A) := (pow_dvd_pow_of_dvd hassoc.symm.dvd p).trans h
  have hϖy : ϖ.untilt ^ p ∣ y ^ p := (pow_dvd_pow_of_dvd hassoc.symm.dvd p).trans hy
  refine hassoc.dvd.trans ?_
  -- Write `y = x♯ + p z`; then `ϖ♯ ^ p ∣ (x ^ p)♯`, so `ϖ ^ p ∣ x ^ p` and `ϖ ∣ x` in `A♭`.
  obtain ⟨x, hpy⟩ := exists_natCast_dvd_sub_untilt (p := p) y
  have hxp : (ϖ ^ p).untilt ∣ (x ^ p).untilt := by
    rw [map_pow, map_pow, ← sub_sub_cancel (y ^ p) (x.untilt ^ p)]
    exact dvd_sub hϖy (hϖp.trans (hpy.trans (sub_dvd_pow_sub_pow _ _ p)))
  obtain ⟨c, hc⟩ := (dvd_iff_untilt_dvd (by rwa [map_pow]) (x := x ^ p)).mpr hxp
  have hϖx : ϖ ∣ x :=
    (FrobeniusSplitting.ofPerfect (R := PreTilt A p) (p := p)).dvd_of_pow_dvd_pow ⟨c, hc⟩
  simpa using dvd_add (map_dvd PreTilt.untilt hϖx)
    (((dvd_pow_self _ hp.out.ne_zero).trans hϖp).trans hpy)

/-- *Relative Frobenius of an integral perfectoid ring is bijective* (Bhatt–Morrow–Scholze,
_Integral {lean}`p`-adic Hodge theory_, Lemma 3.10(i)). If $`\pi^p \mid p` and {lean}`A` is
{lean}`π`-adically complete, then Frobenius $`A / (\pi) \to A / (\pi^p)` is bijective. -/
theorem frobeniusModPow_bijective {π : A} (h : π ^ p ∣ (p : A)) [IsAdicComplete (span {π}) A] :
    Function.Bijective (frobeniusModPow p h) :=
  ⟨frobeniusModPow_injective h, frobeniusModPow_surjective h⟩

/-- *An integral perfectoid ring is {lean}`p`-root closed away from a regular divisor of {lean}`p`*
(Česnavičius–Scholze, _Purity for flat cohomology_, §2.1.7). If $`\pi^p \mid p`, {lean}`A` is
{lean}`π`-adically complete and {lean}`π` is a nonzerodivisor, then {lean}`A` is {lean}`p`-root
closed in $`B = A[1/\pi]`: every $`s \in B` with $`s^p \in A` already lies in {lean}`A`. -/
theorem isPRootClosed_bot {π : A} (h : π ^ p ∣ (p : A)) [IsAdicComplete (span {π}) A]
    (hπ : π ∈ A⁰) (B : Type*) [CommRing B] [Algebra A B] [IsLocalization.Away π B] :
    (⊥ : Subalgebra A B).IsPRootClosed p :=
  (frobeniusModPow_injective_iff_isPRootClosed h B hπ).mp (frobeniusModPow_injective h)

end TauCeti.Perfectoid.IsIntegralPerfectoid

namespace PreTilt

open TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

/-- *The tilt and the ring agree modulo {lean}`t`* (Česnavičius–Scholze, *Purity for flat
cohomology*, (2.1.2.2); Bhatt–Morrow–Scholze, _Integral {lean}`p`-adic Hodge theory_, proof of Lemma
3.10(i)). For an integral perfectoid ring {lean}`A` and {lean}`t : PreTilt A p` with
$`t^\sharp \mid p`, the sharp map induces a ring isomorphism
{lean}`PreTilt A p ⧸ span {t} ≃+* A ⧸ span {t.untilt}` ({forward}`PreTilt.quotientSpanEquiv_mk`).
With $`t = (\varpi^\flat)^p` and $`((\varpi^\flat)^\sharp)^p \mid p` this is
$`A^\flat / (\varpi^\flat)^p \cong A / ((\varpi^\flat)^\sharp)^p`, and with $`t = p^\flat` and
$`(p^\flat)^\sharp` a unit multiple of {lean}`p` it is $`A^\flat / p^\flat \cong A / p`. -/
noncomputable def quotientSpanEquiv {t : PreTilt A p} (ht : t.untilt ∣ (p : A)) :
    PreTilt A p ⧸ span {t} ≃+* A ⧸ span {t.untilt} := by
  have hle : span {(p : A)} ≤ span {t.untilt} :=
    span_le.mpr <| Set.singleton_subset_iff.mpr <| mem_span_singleton.mpr ht
  set ψ : PreTilt A p →+* A ⧸ span {t.untilt} := (Ideal.Quotient.factor hle).comp (coeff 0)
  have hψ (x : PreTilt A p) : ψ x = Ideal.Quotient.mk (span {t.untilt}) x.untilt := by
    simp [ψ, ← mk_untilt_eq_coeff_zero]
  have hker : RingHom.ker ψ = span {t} := by
    ext x
    rw [RingHom.mem_ker, hψ, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton,
      mem_span_singleton, IsIntegralPerfectoid.dvd_iff_untilt_dvd ht]
  have hsurj : Function.Surjective ψ :=
    (Ideal.Quotient.factor_surjective hle).comp (IsIntegralPerfectoid.coeff_surjective 0)
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

/-- {name}`PreTilt.quotientSpanEquiv` sends the class of {lean}`x` to the class of $`x^\sharp`. -/
@[simp]
theorem quotientSpanEquiv_mk {t : PreTilt A p} (ht : t.untilt ∣ (p : A)) (x : PreTilt A p) :
    quotientSpanEquiv ht (Ideal.Quotient.mk (span {t}) x) =
      Ideal.Quotient.mk (span {t.untilt}) x.untilt := by
  simp [quotientSpanEquiv, ← mk_untilt_eq_coeff_zero]

end PreTilt
