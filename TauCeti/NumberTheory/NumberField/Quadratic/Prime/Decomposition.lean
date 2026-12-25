/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.QuadraticOrder.PrimeIdeal
public import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.Algebra.Squarefree
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Explicit prime ideals of the ring of integers of $`\mathbb{Q}(\sqrt{d})`

Let $`d` be a squarefree nonsquare integer and {forward_lean}`K = QuadraticAlgebra ℚ d 0` the model
of $`\mathbb{Q}(\sqrt{d})`. Through the coordinate equivalences
{name}`QuadraticAlgebra.ringOfIntegersEquiv` ($`\mathcal{O} K \cong \mathbb{Z}[\sqrt{d}]` for
$`d \not\equiv 1 \pmod{4}`) and {name}`QuadraticAlgebra.ringOfIntegersEquivHalf`
($`\mathcal{O} K \cong \mathbb{Z}[(1 + \sqrt{d})/2]` for $`d \equiv 1 (\operatorname{mod}(4))`),
this file transports the explicit prime ideals of an integral quadratic algebra
({module}`TauCeti.NumberTheory.QuadraticOrder.PrimeIdeal`) to $`\mathcal{O} K`. Write
$`\sqrt{d} \in \mathcal{O} K` for {name}`NumberField.integralSqrt` and $`\eta = (1 + \sqrt{d})/2`
for {name}`NumberField.halfGen`. For every rational prime $`p`, the prime $`2` included:

* if $`d \not\equiv 1 \pmod{4}` and $`r^2 \equiv d(\operatorname{mod}(p))`, then
  $`(p, \sqrt{d} - r)` is a maximal ideal of norm $`p` and
  $`(p) = (p, \sqrt{d} - r) (p, \sqrt{d} + r)`;
* if $`d \equiv 1 (\operatorname{mod}(4))` and $`r^2 - r \equiv (d - 1)/4 (\operatorname{mod}(p))`,
  then $`(p, \eta - r)` is a maximal ideal of norm $`p` and
  $`(p) = (p, \eta - r) (p, \eta - (1 - r))`;
* otherwise, when the relevant polynomial has no root modulo $`p`, the ideal $`(p)` is maximal:
  $`p` is inert.

Every prime of $`\mathcal{O} K` above $`p` is one of these ideals. The two factors coincide exactly
when $`p` divides the discriminant of $`K`, which is $`4d`, respectively $`d`; then $`(p)` is the
square of the single prime above $`p`. So these statements cover split, ramified and inert primes.
The ramified primes are explicit: $`(p) = (p, \sqrt{d})^2` for every prime $`p \mid d`, and
$`(2) = (2, \sqrt{d} - 1)^2` for $`d \equiv 3 (\operatorname{mod}(4))`. The factorization needs no
case distinction at $`2`, because Dedekind's criterion holds at every $`p` in the maximal order. By
contrast, in the order $`\mathbb{Z}[\sqrt{d}]` of conductor $`2` with
$`d \equiv 1 (\operatorname{mod}(4))` the criterion fails at $`2`: $`(2, \sqrt{d} - 1)^2 \ne (2)`
({name}`QuadraticAlgebra.span_two_omega_sub_one_sq_ne_span_two`).

## Main results

* {forward}`QuadraticAlgebra.map_ringOfIntegersEquiv_symm_span`,
  {forward (full := QuadraticAlgebra.map_ringOfIntegersEquivHalf_symm_span)}`map_ringOfIntegersEquivHalf_symm_span`:
  the ideal $`(p, \omega - r)` of the integral model corresponds to $`(p, \sqrt{d} - r)`,
  respectively $`(p, \eta - r)`, in $`\mathcal{O} K`.
* {forward}`QuadraticAlgebra.isMaximal_span_natCast_integralSqrt_sub`,
  {forward (full := QuadraticAlgebra.absNorm_span_natCast_integralSqrt_sub)}`absNorm_span_natCast_integralSqrt_sub`,
  {forward (full := QuadraticAlgebra.span_natCast_integralSqrt_sub_mul_span_natCast_integralSqrt_add)}`span_natCast_integralSqrt_sub_mul_span_natCast_integralSqrt_add`,
  {forward (full := QuadraticAlgebra.isMaximal_span_natCast_iff_of_mod_four_ne_one)}`isMaximal_span_natCast_iff_of_mod_four_ne_one`:
  the case $`d \not\equiv 1 \pmod{4}`.
* {forward}`QuadraticAlgebra.isMaximal_span_natCast_halfGen_sub`,
  {forward (full := QuadraticAlgebra.absNorm_span_natCast_halfGen_sub)}`absNorm_span_natCast_halfGen_sub`,
  {forward (full := QuadraticAlgebra.span_natCast_halfGen_sub_mul_span_natCast_halfGen_sub)}`span_natCast_halfGen_sub_mul_span_natCast_halfGen_sub`,
  {forward (full := QuadraticAlgebra.isMaximal_span_natCast_iff_of_mod_four_eq_one)}`isMaximal_span_natCast_iff_of_mod_four_eq_one`:
  the case $`d \equiv 1 (\operatorname{mod}(4))`.
* {forward}`QuadraticAlgebra.isPrime_and_natCast_mem_iff_of_mod_four_ne_one`,
  {forward (full := QuadraticAlgebra.isPrime_and_natCast_mem_iff_of_mod_four_eq_one)}`isPrime_and_natCast_mem_iff_of_mod_four_eq_one`:
  the complete list of primes above $`p`.
* {forward}`QuadraticAlgebra.span_natCast_integralSqrt_sub_sq_eq_iff`,
  {forward (full := QuadraticAlgebra.span_natCast_halfGen_sub_sq_eq_iff)}`span_natCast_halfGen_sub_sq_eq_iff`:
  $`(p)` is the square of the prime above $`p` exactly when $`p` divides the discriminant, and the
  companion criteria for the two factors to coincide.
* {forward}`QuadraticAlgebra.span_natCast_integralSqrt_sq_eq_span_natCast`,
  {forward (full := QuadraticAlgebra.span_two_integralSqrt_sub_one_sq_eq_span_two)}`span_two_integralSqrt_sub_one_sq_eq_span_two`:
  the explicit ramified primes.

## References

* D. A. Marcus, _Number Fields_, Chapter 3, Theorem 25.
* D. A. Cox, _Primes of the Form x² + ny²_, §5.B.
-/

public section

open NumberField

namespace QuadraticAlgebra

variable {d : ℤ} [Fact (¬ IsSquare d)] {p : ℕ} {r : ℤ}

/-! ### Transport along a coordinate equivalence -/

section Transport

variable {a b : ℤ} (e : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ a b)

private theorem map_symm_span_pair (r : ℤ) :
    (Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)}).map
        (e.symm : QuadraticAlgebra ℤ a b →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)), e.symm ω - r} := by
  rw [Ideal.map_span, Set.image_pair, map_natCast, map_sub, map_intCast, RingHom.coe_coe]

private theorem map_symm_span_natCast :
    (Ideal.span {(p : QuadraticAlgebra ℤ a b)}).map
        (e.symm : QuadraticAlgebra ℤ a b →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

private theorem isMaximal_map_symm_iff (I : Ideal (QuadraticAlgebra ℤ a b)) :
    (I.map (e.symm : QuadraticAlgebra ℤ a b →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))).IsMaximal ↔
      I.IsMaximal :=
  Ideal.isMaximal_map_iff_of_bijective _ e.symm.bijective

private theorem map_symm_injective :
    Function.Injective
      (Ideal.map (e.symm : QuadraticAlgebra ℤ a b →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) :=
  (Ideal.relIsoOfBijective _ e.symm.bijective).symm.injective

/-- The primes of $`\mathcal{O} \mathbb{Q}(\sqrt{d})` above {lean}`p`, read off from those of an
integral model. -/
private theorem isPrime_and_natCast_mem_iff_of_equiv [Fact p.Prime]
    {P : Ideal (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} :
    P.IsPrime ∧ (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∈ P ↔
      (P = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} ∧
          ∀ r : ℤ, ¬ (p : ℤ) ∣ r ^ 2 - b * r - a) ∨
        ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - b * r - a ∧
          P = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)), e.symm ω - r} := by
  obtain ⟨Q, rfl⟩ : ∃ Q : Ideal (QuadraticAlgebra ℤ a b),
      P = Q.map (e.symm : QuadraticAlgebra ℤ a b →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :=
    ⟨_, (Ideal.map_comap_of_surjective _ e.symm.surjective P).symm⟩
  have hmem : (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∈
      Q.map (e.symm : QuadraticAlgebra ℤ a b →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ↔
      (p : QuadraticAlgebra ℤ a b) ∈ Q := by
    conv_rhs => rw [← Ideal.comap_map_of_bijective
      (e.symm : QuadraticAlgebra ℤ a b →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) e.symm.bijective
      (I := Q), Ideal.mem_comap, map_natCast]
  simp_rw [Ideal.isPrime_map_iff_of_bijective e.symm e.symm.bijective, hmem,
    isPrime_and_natCast_mem_iff, ← map_symm_span_natCast e, ← map_symm_span_pair e,
    (map_symm_injective e).eq_iff]

end Transport

/-! ### The case $`d \not\equiv 1 \pmod{4}` -/

section ModFourNeOne

variable (hsf : Squarefree d) (hd4 : d % 4 ≠ 1)
include hsf hd4

/-- *Ideal transport for $`d \not\equiv 1 \pmod{4}`.* The ideal $`(p, \omega - r)` of
$`\mathbb{Z}[\sqrt{d}]` corresponds to the ideal $`(p, \sqrt{d} - r)` of
$`\mathcal{O} \mathbb{Q}(\sqrt{d})`. -/
theorem map_ringOfIntegersEquiv_symm_span (r : ℤ) :
    (Ideal.span {(p : QuadraticAlgebra ℤ d 0), ω - (r : QuadraticAlgebra ℤ d 0)}).map
        ((ringOfIntegersEquiv hsf hd4).symm : QuadraticAlgebra ℤ d 0 →+*
          𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - r} := by
  rw [map_symm_span_pair, ringOfIntegersEquiv_symm_omega]

/-- *The norm of $`(p, \sqrt{d} - r)` is {lean}`p`.* -/
@[simp]
theorem absNorm_span_natCast_integralSqrt_sub (hr : (p : ℤ) ∣ r ^ 2 - d) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
      integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - r}) = p := by
  rw [← map_ringOfIntegersEquiv_symm_span hsf hd4, Ideal.absNorm_map_of_ringEquiv_eq_natCard]
  exact card_quotient_span_natCast_omega_sub (by simpa using hr)

variable [Fact p.Prime]

/-- *The prime $`(p, \sqrt{d} - r)`.* For $`d \not\equiv 1 \pmod{4}` and a square root {lean}`r` of
{lean}`d` modulo {lean}`p`, the ideal $`(p, \sqrt{d} - r)` of $`\mathcal{O} \mathbb{Q}(\sqrt{d})` is
maximal. -/
theorem isMaximal_span_natCast_integralSqrt_sub (hr : (p : ℤ) ∣ r ^ 2 - d) :
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
      integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - r}).IsMaximal := by
  rw [← map_ringOfIntegersEquiv_symm_span hsf hd4, isMaximal_map_symm_iff]
  exact isMaximal_span_natCast_omega_sub (by simpa using hr)

/-- *The factorization of {lean}`p` for $`d \not\equiv 1 \pmod{4}`.* For a square root {lean}`r` of
{lean}`d` modulo a prime {lean}`p`, the ideal $`p \mathcal{O} \mathbb{Q}(\sqrt{d})` is the product
$`(p, \sqrt{d} - r) (p, \sqrt{d} + r)` of two maximal ideals of norm {lean}`p`. The two factors
coincide exactly when $`p \mid 2r` ({name}`span_natCast_omega_sub_eq_iff`), which is the ramified
case. -/
theorem span_natCast_integralSqrt_sub_mul_span_natCast_integralSqrt_add
    (hr : (p : ℤ) ∣ r ^ 2 - d) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - r} *
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d)) + r} =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} := by
  have hr' : (p : ℤ) ∣ r ^ 2 - 0 * r - d := by simpa using hr
  have h := (span_natCast_omega_sub_mul_span_natCast_omega_sub_eq_iff hr').mpr <| by
    simpa using TauCeti.Int.not_dvd_two_mul_and_sq_dvd_sq_sub_of_squarefree
      (Nat.prime_iff_prime_int.mp Fact.out).not_isUnit hsf hd4 r
  have h' := congrArg (Ideal.map ((ringOfIntegersEquiv hsf hd4).symm : QuadraticAlgebra ℤ d 0 →+*
    𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) h
  rw [Ideal.map_mul, map_ringOfIntegersEquiv_symm_span, map_ringOfIntegersEquiv_symm_span,
    map_symm_span_natCast] at h'
  simpa [sub_eq_add_neg] using h'

/-- *Inert primes for $`d \not\equiv 1 \pmod{4}`.* The ideal
$`p \mathcal{O} \mathbb{Q}(\sqrt{d})` is maximal exactly when {lean}`d` is not a square
modulo {lean}`p`. -/
theorem isMaximal_span_natCast_iff_of_mod_four_ne_one :
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal ↔
      ∀ r : ℤ, ¬ (p : ℤ) ∣ r ^ 2 - d := by
  rw [← map_symm_span_natCast (ringOfIntegersEquiv hsf hd4), isMaximal_map_symm_iff,
    isMaximal_span_natCast_iff]
  simp

/-- *The primes above {lean}`p` for $`d \not\equiv 1 \pmod{4}`.* A prime ideal {lean}`P` of
$`\mathcal{O} \mathbb{Q}(\sqrt{d})` contains {lean}`p` exactly when either {lean}`d` is not a square
modulo {lean}`p` and $`P = (p)`, or $`P = (p, \sqrt{d} - r)` for a square root $`r` of {lean}`d`
modulo {lean}`p`. -/
theorem isPrime_and_natCast_mem_iff_of_mod_four_ne_one
    {P : Ideal (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} :
    P.IsPrime ∧ (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∈ P ↔
      (P = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} ∧
          ∀ r : ℤ, ¬ (p : ℤ) ∣ r ^ 2 - d) ∨
        ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - d ∧
          P = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
            integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - r} := by
  rw [isPrime_and_natCast_mem_iff_of_equiv (ringOfIntegersEquiv hsf hd4),
    ringOfIntegersEquiv_symm_omega]
  simp

/-- *Ramification for $`d \not\equiv 1 \pmod{4}`.* For a square root {lean}`r` of {lean}`d` modulo
{lean}`p`, the two primes $`(p, \sqrt{d} - r)` and $`(p, \sqrt{d} + r)` above {lean}`p` coincide
exactly when {lean}`p` divides the discriminant $`4d` of $`\mathbb{Q}(\sqrt{d})`. -/
theorem span_natCast_integralSqrt_sub_eq_span_natCast_integralSqrt_add_iff
    (hr : (p : ℤ) ∣ r ^ 2 - d) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - r} =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d)) + r} ↔
      (p : ℤ) ∣ NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  have hadd : integralSqrt (omega_sq_eq_algebraMap_int (d := d)) + (r : 𝓞 _) =
      integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - ((0 - r : ℤ) : 𝓞 _) := by
    push_cast; ring
  rw [hadd, ← map_ringOfIntegersEquiv_symm_span hsf hd4,
    ← map_ringOfIntegersEquiv_symm_span hsf hd4,
    (map_symm_injective (ringOfIntegersEquiv hsf hd4)).eq_iff,
    span_natCast_omega_sub_eq_span_natCast_omega_sub_iff (by simpa using hr),
    discr_eq_four_mul_of_mod_four_ne_one hsf hd4]
  simp

/-- *Ramified primes for $`d \not\equiv 1 \pmod{4}`.* For a square root {lean}`r` of {lean}`d`
modulo {lean}`p`, the factorization $`p \mathcal{O} \mathbb{Q}(\sqrt{d}) = (p, \sqrt{d} - r)^2`
holds exactly when {lean}`p` divides the discriminant $`4d` of $`\mathbb{Q}(\sqrt{d})`. Otherwise
{lean}`p` splits into the two distinct primes $`(p, \sqrt{d} \mp r)`. -/
theorem span_natCast_integralSqrt_sub_sq_eq_iff (hr : (p : ℤ) ∣ r ^ 2 - d) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - r} ^ 2 =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} ↔
      (p : ℤ) ∣ NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  rw [← span_natCast_integralSqrt_sub_eq_span_natCast_integralSqrt_add_iff hsf hd4 hr, sq,
    ← span_natCast_integralSqrt_sub_mul_span_natCast_integralSqrt_add hsf hd4 hr]
  exact mul_right_inj' (isMaximal_span_natCast_integralSqrt_sub hsf hd4 hr).ne_bot_of_isIntegral_int

end ModFourNeOne

/-- *The ramified prime above $`2` for $`d \equiv 3 (\operatorname{mod}(4))`.* Then
$`2 \mathcal{O} \mathbb{Q}(\sqrt{d}) = (2, \sqrt{d} - 1)^2`. -/
theorem span_two_integralSqrt_sub_one_sq_eq_span_two (hd : d % 4 = 3) :
    Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - 1} ^ 2 = Ideal.span {2} := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, d = 4 * k + 3 := ⟨d / 4, by omega⟩
  set s := integralSqrt (omega_sq_eq_algebraMap_int (d := d))
  have hs : s ^ 2 = 4 * k + 3 := by
    rw [integralSqrt_sq, eq_intCast]
    simpa using congrArg (Int.cast : ℤ → 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) hk
  exact Ideal.span_pair_sq_eq_span_singleton_of_isCoprime (m := 2 * k + 2 - s)
    (by linear_combination hs) ⟨2 * k + 2 - (k + 1) * s, s, by linear_combination -hs⟩

/-! ### The case $`d \equiv 1 (\operatorname{mod}(4))` -/

section ModFourEqOne

variable (hsf : Squarefree d) (hd4 : d % 4 = 1)
include hsf hd4

/-- *Ideal transport for $`d \equiv 1 (\operatorname{mod}(4))`.* The ideal $`(p, \omega - r)` of
$`\mathbb{Z}[(1 + \sqrt{d})/2]` corresponds to the ideal $`(p, \eta - r)` of
$`\mathcal{O} \mathbb{Q}(\sqrt{d})`, where $`\eta = (1 + \sqrt{d})/2`. -/
theorem map_ringOfIntegersEquivHalf_symm_span (r : ℤ) :
    (Ideal.span {(p : QuadraticAlgebra ℤ ((d - 1) / 4) 1),
      ω - (r : QuadraticAlgebra ℤ ((d - 1) / 4) 1)}).map
        ((ringOfIntegersEquivHalf hsf hd4).symm : QuadraticAlgebra ℤ ((d - 1) / 4) 1 →+*
          𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        halfGen minpoly_integralSqrt_omega hd4 - r} := by
  rw [map_symm_span_pair, ringOfIntegersEquivHalf_symm_omega]

/-- *The norm of $`(p, \eta - r)` is {lean}`p`.* -/
@[simp]
theorem absNorm_span_natCast_halfGen_sub (hr : (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
      halfGen minpoly_integralSqrt_omega hd4 - r}) = p := by
  rw [← map_ringOfIntegersEquivHalf_symm_span hsf hd4, Ideal.absNorm_map_of_ringEquiv_eq_natCard]
  exact card_quotient_span_natCast_omega_sub (by simpa using hr)

variable [Fact p.Prime]

/-- *The prime $`(p, \eta - r)`.* For $`d \equiv 1 (\operatorname{mod}(4))` and a root {lean}`r` of
$`X^2 - X - (d - 1)/4` modulo {lean}`p`, the ideal $`(p, \eta - r)` of
$`\mathcal{O} \mathbb{Q}(\sqrt{d})`, $`\eta = (1 + \sqrt{d})/2`, is maximal. -/
theorem isMaximal_span_natCast_halfGen_sub (hr : (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4) :
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
      halfGen minpoly_integralSqrt_omega hd4 - r}).IsMaximal := by
  rw [← map_ringOfIntegersEquivHalf_symm_span hsf hd4, isMaximal_map_symm_iff]
  exact isMaximal_span_natCast_omega_sub (by simpa using hr)

/-- *The conjugate prime $`(p, \eta - (1 - r))`.* For $`d \equiv 1 (\operatorname{mod}(4))` and a
root {lean}`r` of $`X^2 - X - (d - 1)/4` modulo {lean}`p`, the ideal $`(p, \eta - (1 - r))` is
maximal: $`1 - r` is the other root. -/
theorem isMaximal_span_natCast_halfGen_sub_one_sub (hr : (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4) :
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
      halfGen minpoly_integralSqrt_omega hd4 - (1 - r : ℤ)}).IsMaximal := by
  have hroot : (1 - r) ^ 2 - (1 - r) - (d - 1) / 4 = r ^ 2 - r - (d - 1) / 4 := by ring
  exact isMaximal_span_natCast_halfGen_sub hsf hd4 (hroot ▸ hr)

/-- *The factorization of {lean}`p` for $`d \equiv 1 (\operatorname{mod}(4))`.* For a root {lean}`r`
of $`X^2 - X - (d - 1)/4` modulo a prime {lean}`p`, the ideal $`p \mathcal{O} \mathbb{Q}(\sqrt{d})`
is the product $`(p, \eta - r) (p, \eta - (1 - r))` of two maximal ideals of norm {lean}`p`, where
$`\eta = (1 + \sqrt{d})/2`. The two factors coincide exactly when $`p \mid 2r - 1`
({name}`span_natCast_omega_sub_eq_iff`), which is the ramified case. -/
theorem span_natCast_halfGen_sub_mul_span_natCast_halfGen_sub
    (hr : (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        halfGen minpoly_integralSqrt_omega hd4 - r} *
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        halfGen minpoly_integralSqrt_omega hd4 - (1 - r : ℤ)} =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} := by
  have hr' : (p : ℤ) ∣ r ^ 2 - 1 * r - (d - 1) / 4 := by simpa using hr
  have h := (span_natCast_omega_sub_mul_span_natCast_omega_sub_eq_iff hr').mpr <| by
    simpa using TauCeti.Int.not_dvd_two_mul_sub_one_and_sq_dvd_sq_sub_sub_of_squarefree
      (Nat.prime_iff_prime_int.mp Fact.out).not_isUnit hsf hd4 r
  have h' := congrArg (Ideal.map ((ringOfIntegersEquivHalf hsf hd4).symm :
    QuadraticAlgebra ℤ ((d - 1) / 4) 1 →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) h
  rwa [Ideal.map_mul, map_ringOfIntegersEquivHalf_symm_span,
    map_ringOfIntegersEquivHalf_symm_span, map_symm_span_natCast] at h'

/-- *Inert primes for $`d \equiv 1 (\operatorname{mod}(4))`.* The ideal
$`p \mathcal{O} \mathbb{Q}(\sqrt{d})` is maximal exactly when $`X^2 - X - (d - 1)/4` has no root
modulo {lean}`p`. -/
theorem isMaximal_span_natCast_iff_of_mod_four_eq_one :
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal ↔
      ∀ r : ℤ, ¬ (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4 := by
  rw [← map_symm_span_natCast (ringOfIntegersEquivHalf hsf hd4), isMaximal_map_symm_iff,
    isMaximal_span_natCast_iff]
  simp

/-- *The primes above {lean}`p` for $`d \equiv 1 (\operatorname{mod}(4))`.* A prime ideal {lean}`P`
of $`\mathcal{O} \mathbb{Q}(\sqrt{d})` contains {lean}`p` exactly when either $`X^2 - X - (d - 1)/4`
has no root modulo {lean}`p` and $`P = (p)`, or $`P = (p, \eta - r)` for a root $`r` of it modulo
{lean}`p`, where $`\eta = (1 + \sqrt{d})/2`. -/
theorem isPrime_and_natCast_mem_iff_of_mod_four_eq_one
    {P : Ideal (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} :
    P.IsPrime ∧ (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∈ P ↔
      (P = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} ∧
          ∀ r : ℤ, ¬ (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4) ∨
        ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4 ∧
          P = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
            halfGen minpoly_integralSqrt_omega hd4 - r} := by
  rw [isPrime_and_natCast_mem_iff_of_equiv (ringOfIntegersEquivHalf hsf hd4),
    ringOfIntegersEquivHalf_symm_omega]
  simp

/-- *Ramification for $`d \equiv 1 (\operatorname{mod}(4))`.* For a root {lean}`r` of
$`X^2 - X - (d - 1)/4` modulo {lean}`p`, the two primes $`(p, \eta - r)` and $`(p, \eta - (1 - r))`
above {lean}`p` coincide exactly when {lean}`p` divides the discriminant {lean}`d` of
$`\mathbb{Q}(\sqrt{d})`, where $`\eta = (1 + \sqrt{d})/2`. -/
theorem span_natCast_halfGen_sub_eq_span_natCast_halfGen_sub_iff
    (hr : (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        halfGen minpoly_integralSqrt_omega hd4 - r} =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        halfGen minpoly_integralSqrt_omega hd4 - (1 - r : ℤ)} ↔
      (p : ℤ) ∣ NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  rw [← map_ringOfIntegersEquivHalf_symm_span hsf hd4,
    ← map_ringOfIntegersEquivHalf_symm_span hsf hd4,
    (map_symm_injective (ringOfIntegersEquivHalf hsf hd4)).eq_iff,
    span_natCast_omega_sub_eq_span_natCast_omega_sub_iff (by simpa using hr),
    discr_eq_of_mod_four_eq_one hsf hd4]
  -- The discriminant of `X² - X - (d - 1)/4` is `1 + 4 ((d - 1)/4) = d`.
  rw [show (1 : ℤ) ^ 2 + 4 * ((d - 1) / 4) = d by omega]

/-- *Ramified primes for $`d \equiv 1 (\operatorname{mod}(4))`.* For a root {lean}`r` of
$`X^2 - X - (d - 1)/4` modulo {lean}`p`, the factorization
$`p \mathcal{O} \mathbb{Q}(\sqrt{d}) = (p, \eta - r)^2` holds exactly when {lean}`p` divides the
discriminant {lean}`d` of $`\mathbb{Q}(\sqrt{d})`, where $`\eta = (1 + \sqrt{d})/2`. Otherwise
{lean}`p` splits into the two distinct primes $`(p, \eta - r)` and $`(p, \eta - (1 - r))`. -/
theorem span_natCast_halfGen_sub_sq_eq_iff (hr : (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        halfGen minpoly_integralSqrt_omega hd4 - r} ^ 2 =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} ↔
      (p : ℤ) ∣ NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  rw [← span_natCast_halfGen_sub_eq_span_natCast_halfGen_sub_iff hsf hd4 hr, sq,
    ← span_natCast_halfGen_sub_mul_span_natCast_halfGen_sub hsf hd4 hr]
  exact mul_right_inj' (isMaximal_span_natCast_halfGen_sub hsf hd4 hr).ne_bot_of_isIntegral_int

end ModFourEqOne

/-! ### The ramified primes dividing $`d` -/

/-- *The ramified prime above a prime divisor of {lean}`d`.* For a prime $`p \mid d` with
$`p^2 \nmid d` (in particular for squarefree {lean}`d`),
$`p \mathcal{O} \mathbb{Q}(\sqrt{d}) = (p, \sqrt{d})^2`, whatever the residue of {lean}`d` modulo
$`4`. -/
theorem span_natCast_integralSqrt_sq_eq_span_natCast [Fact p.Prime] (hp2 : ¬ (p : ℤ) ^ 2 ∣ d)
    (hp : (p : ℤ) ∣ d) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d))} ^ 2 =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  obtain ⟨m, hm⟩ := hp
  -- `p ∤ m`, since `p ^ 2 ∤ d`.
  have hpm : IsCoprime (p : ℤ) m := hp'.coprime_iff_not_dvd.mpr fun ⟨k, hk⟩ =>
    hp2 ⟨k, by rw [hm, hk]; ring⟩
  refine Ideal.span_pair_sq_eq_span_singleton_of_isCoprime (m := (m : 𝓞 _)) ?_
    (by simpa using hpm.intCast (R := 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))
  rw [integralSqrt_sq]
  exact (congrArg (algebraMap ℤ _) hm).trans (by simp)

end QuadraticAlgebra
