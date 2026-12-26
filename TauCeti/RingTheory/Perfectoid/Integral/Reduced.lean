/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Quotient
public import TauCeti.RingTheory.Perfectoid.Integral.Torsion
import TauCeti.Algebra.CharP.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral perfectoid rings are reduced, and their torsion-free quotients

Let $`A` be an integral perfectoid ring ({name}`TauCeti.Perfectoid.IsIntegralPerfectoid`), with tilt
$`A^\flat = \operatorname{PreTilt}(A, p)` and sharp map $`x \mapsto x^\sharp`, given by
{name}`PreTilt.untilt` of $`x`. This file shows that $`A` is reduced
({forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.isReduced`), with no torsion-freeness assumption,
and that removing the $`\varpi`-torsion of $`A`, for $`\varpi^p \mid p` with $`A` complete for
$`\varpi`, gives again an integral perfectoid ring
({forward}`TauCeti.Perfectoid.isIntegralPerfectoid_quotient_torsionBy`) (Česnavičius–Scholze,
_Purity for flat cohomology_, §2.1.3).

Reducedness is what makes torsion in $`A` well behaved. In a reduced ring an element killed by a
power of $`\varpi` is killed by $`\varpi`, so $`A[\varpi^{\infty}] = A[\varpi]`
({name}`Submodule.torsion'_powers_eq_torsionBy_of_isReduced`), and all roots of a compatible system
of $`p`-power roots of $`\varpi` have the same annihilator
({name}`Submodule.torsionBy_eq_of_succ_pow_eq`).

The argument uses two facts about $`A`: for $`t^\sharp` associated to a divisor $`\pi` of $`p`, the
sharp map is an isomorphism $`A^\flat[t] \cong A[\pi]` ({name}`PreTilt.torsionByEquiv`); and
relative Frobenius $`A / (\pi) \to A / (\pi^p)` is injective when $`\pi^p \mid p` and $`A` is
$`\pi`-adically complete
({name}`TauCeti.Perfectoid.IsIntegralPerfectoid.frobeniusModPow_injective`).

* *Torsion consists of $`p`-th powers of torsion.* If $`\pi y = 0`, write $`y = \sigma^\sharp` with
  $`t \sigma = 0`. As $`A^\flat` is perfect, $`\sigma = \tau^p` with $`t \tau = 0`, since
  $`(t \tau)^p = t^{p - 1} t \sigma = 0` and $`A^\flat` is reduced. So $`y = w^p` with
  $`w = \tau^\sharp` killed by $`\pi`.
* *$`A / A[p]` has no nonzero element with vanishing $`p`-th power.* Choose $`\pi` with $`\pi^p`
  associated to $`p`, a sharp of a $`p`-th root in $`A^\flat`. If $`p x^p = 0`, write $`x^p = w^p`
  with $`p w = 0`. As $`p` kills $`w`, $`(x - w)^p = x^p - w^p = 0`, so $`\pi \mid x - w`; writing
  $`x - w = \pi z` gives $`p z^p = 0`. Iterating, $`p x` is divisible by every power of $`\pi`,
  hence $`p x = 0`.
* *Reducedness.* If $`x^p = 0`, then $`p x = 0` by the previous step, so $`x = \sigma^\sharp` with
  $`t \sigma = 0`, and $`(\sigma^p)^\sharp = x^p = 0`. The sharp map is injective on $`t`-torsion,
  so $`\sigma^p = 0`, hence $`\sigma = 0` and $`x = 0`.
* *Removing $`\varpi`-torsion.* The quotient $`A / A[\varpi]` is $`\varpi`-adically complete
  ({name}`IsAdicComplete.quotient_torsionBy`), and the class of $`\varpi` is a nonzerodivisor there
  since $`A` is reduced ({name}`Submodule.mk_mem_nonZeroDivisors_quotient_torsionBy`). Relative
  Frobenius of the quotient is surjective because that of $`A` is. It is injective: if
  $`y^p - \varpi^p c` is killed by $`\varpi`, it is $`w^p` with $`\varpi w = 0`, so
  $`\varpi^p \mid (y - w)^p` and $`\varpi \mid y - w`. The relative Frobenius criterion
  ({name}`TauCeti.Perfectoid.IsIntegralPerfectoid.of_bijective_frobeniusModPow`) concludes.

## Main results

* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_pow_eq_of_mul_eq_zero`: if $`t^\sharp` is
  associated to a divisor $`\pi` of $`p`, every element killed by $`\pi` is the $`p`-th power of one
  killed by $`\pi`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_pow_eq_of_mul_eq_zero_of_pow_dvd`: if
  $`\varpi^p \mid p` and $`A` is $`\varpi`-adically complete, every element killed by $`\varpi` is
  the $`p`-th power of one killed by $`\varpi` and $`p`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.isReduced`: an integral perfectoid ring is
  reduced.
* {forward}`TauCeti.Perfectoid.isIntegralPerfectoid_quotient_torsionBy`: if $`\varpi^p \mid p` and
  $`A` is $`\varpi`-adically complete, then $`A / A[\varpi]` is integral perfectoid.
* {forward}`TauCeti.Perfectoid.isIntegralPerfectoid_quotient_torsion'_powers`: under the same
  hypotheses, the $`\varpi`-torsion-free quotient $`A / A[\varpi^{\infty}]` is integral perfectoid.
  The class of $`\varpi` is a nonzerodivisor there
  ({name}`Submodule.mk_mem_nonZeroDivisors_quotient_torsion'_powers`), and
  $`A[\varpi^{\infty}] = A[\varpi]` because $`A` is reduced
  ({name}`Submodule.torsion'_powers_eq_torsionBy_of_isReduced` with
  {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.isReduced`).

## References

* K. Česnavičius, P. Scholze, _Purity for flat cohomology_, §2.1.3.
* B. Bhatt, M. Morrow, P. Scholze, _Integral p-adic Hodge theory_, Lemma 3.10.
-/

public section

open Ideal

namespace TauCeti.Perfectoid

namespace IsIntegralPerfectoid

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]

/-- *Torsion consists of {lean}`p`-th powers of torsion.* In an integral perfectoid ring {lean}`A`,
let {lean}`(t : PreTilt A p)` have $`t^\sharp` associated to a divisor {lean}`π` of {lean}`p`. Every
element of {lean}`A` killed by {lean}`π` is the {lean}`p`-th power of an element killed by
{lean}`π`. -/
theorem exists_pow_eq_of_mul_eq_zero [Fact ¬IsUnit (p : A)] {t : PreTilt A p} {π : A}
    (ht : Associated t.untilt π) (hπ : π ∣ (p : A)) {y : A} (hy : π * y = 0) :
    ∃ w : A, π * w = 0 ∧ w ^ p = y := by
  -- Write `y = σ♯` with `t σ = 0`, and take the `p`-th root `τ` of `σ` in the perfect ring `A♭`.
  obtain ⟨σ, hσ, rfl⟩ := PreTilt.exists_mul_eq_zero_untilt_eq_of_associated ht hπ hy
  set τ := (frobeniusEquiv (PreTilt A p) p).symm σ
  have hτ : t * τ = 0 := TauCeti.mul_eq_zero_of_mul_pow_eq_zero_of_perfectRing (p := p)
    (by rw [frobeniusEquiv_symm_pow_p]; exact hσ)
  obtain ⟨u, rfl⟩ := ht
  refine ⟨τ.untilt, ?_, ?_⟩
  · rw [mul_right_comm, ← map_mul, hτ, PreTilt.untilt_zero, zero_mul]
  · rw [← map_pow, frobeniusEquiv_symm_pow_p]

/-- *{lean}`ϖ`-torsion consists of {lean}`p`-th powers of {lean}`p`-torsion.* In an integral
perfectoid ring {lean}`A` that is {lean}`ϖ`-adically complete with $`\varpi^p \mid p`, every element
killed by {lean}`ϖ` is the {lean}`p`-th power of an element killed by both {lean}`ϖ` and {lean}`p`.
-/
theorem exists_pow_eq_of_mul_eq_zero_of_pow_dvd {ϖ : A} (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] {w : A} (hw : ϖ * w = 0) :
    ∃ v : A, ϖ * v = 0 ∧ (p : A) * v = 0 ∧ v ^ p = w := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨w, hw, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have : Fact ¬IsUnit (p : A) := ⟨not_isUnit_natCast⟩
  obtain ⟨t, -, ht⟩ := exists_associated_untilt hϖ
  have hϖp : ϖ ∣ (p : A) := (dvd_pow_self ϖ hp.out.ne_zero).trans hϖ
  obtain ⟨v, hv, rfl⟩ := exists_pow_eq_of_mul_eq_zero ht.symm hϖp hw
  obtain ⟨d, hd⟩ := hϖp
  exact ⟨v, hv, by rw [hd, mul_right_comm, hv, zero_mul], rfl⟩

/-- *$`A / A[p]` has no nonzero element with vanishing {lean}`p`-th power.* In an integral
perfectoid ring, if {lean}`p` kills $`x^p`, then {lean}`p` kills {lean}`x`. -/
private theorem natCast_mul_eq_zero_of_natCast_mul_pow_eq_zero {x : A} (hx : (p : A) * x ^ p = 0) :
    (p : A) * x = 0 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : Fact ¬IsUnit (p : A) := ⟨not_isUnit_natCast⟩
  obtain ⟨t, ht⟩ := exists_associated_untilt_natCast (p := p) (A := A)
  -- `π`, the sharp of a `p`-th root of `t`, has `π ^ p` associated to `p`.
  set π := ((frobeniusEquiv (PreTilt A p) p).symm t).untilt
  have hπ : Associated (π ^ p) (p : A) := by
    rw [← map_pow, frobeniusEquiv_symm_pow_p]
    exact ht
  have : IsAdicComplete (span {π}) A :=
    .of_pow_le_of_pow_le (I := span {(p : A)}) (k := p) (l := 1)
      (by rw [span_singleton_pow, span_singleton_le_span_singleton]; exact hπ.symm.dvd)
      (by
        rw [pow_one, span_singleton_le_span_singleton]
        exact (dvd_pow_self π hp.out.ne_zero).trans hπ.dvd)
  -- One step: `y = π z + w` with `p z ^ p = 0` and `p w = 0`.
  have step (y : A) (hy : (p : A) * y ^ p = 0) :
      ∃ z w : A, (p : A) * z ^ p = 0 ∧ (p : A) * w = 0 ∧ y = π * z + w := by
    obtain ⟨w, hw, hwy⟩ := exists_pow_eq_of_mul_eq_zero ht dvd_rfl hy
    have h0 : (y - w) ^ p = 0 := by
      rw [sub_pow_eq_pow_sub_pow_of_natCast_mul_eq_zero hp.out hw, hwy, sub_self]
    obtain ⟨z, hz⟩ := (frobeniusModPow_injective_iff hπ.dvd).mp
      (frobeniusModPow_injective hπ.dvd) (y - w) (h0 ▸ dvd_zero _)
    refine ⟨z, w, ?_, hw, by rw [← hz, sub_add_cancel]⟩
    obtain ⟨u, hu⟩ := hπ
    rw [← hu, mul_right_comm, ← mul_pow, ← hz, h0, zero_mul]
  -- Iterating, every power of `π` divides `p y`.
  have key (n : ℕ) : ∀ y : A, (p : A) * y ^ p = 0 → π ^ n ∣ (p : A) * y := by
    induction n with
    | zero => exact fun _ _ ↦ (pow_zero π).symm ▸ one_dvd _
    | succ n ih =>
      intro y hy
      obtain ⟨z, w, hz, hw, rfl⟩ := step y hy
      rw [mul_add, hw, add_zero, mul_left_comm, pow_succ']
      exact mul_dvd_mul_left π (ih z hz)
  exact IsHausdorff.eq_zero_of_forall_pow_dvd π fun n ↦ key n x hx

variable (p) in
include p in
/-- *Integral perfectoid rings are reduced* (Česnavičius–Scholze, _Purity for flat cohomology_,
§2.1.3). No torsion-freeness is assumed. This is not an instance, as {lean}`p` cannot be inferred
from {lean}`IsReduced A`. -/
theorem isReduced : IsReduced A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · infer_instance
  have : Fact ¬IsUnit (p : A) := ⟨not_isUnit_natCast⟩
  have := TauCeti.isReduced_of_perfectRing (PreTilt A p) p
  refine (isReduced_iff_pow_one_lt p hp.out.one_lt).mpr fun x hx ↦ ?_
  have hpx : (p : A) * x = 0 :=
    natCast_mul_eq_zero_of_natCast_mul_pow_eq_zero (by rw [hx, mul_zero])
  obtain ⟨t, ht⟩ := exists_associated_untilt_natCast (p := p) (A := A)
  -- Write `x = σ♯` with `t σ = 0`; then `(σ ^ p)♯ = x ^ p = 0`, so `σ ^ p = 0`.
  let e := PreTilt.torsionByEquiv ht dvd_rfl
  obtain ⟨σ, hσ, rfl⟩ := PreTilt.exists_mul_eq_zero_untilt_eq_of_associated ht dvd_rfl hpx
  have hσp : t * σ ^ p = 0 := by
    rw [← pow_sub_one_mul hp.out.ne_zero, mul_left_comm, hσ, mul_zero]
  have h0 : e ⟨σ ^ p, Submodule.mem_torsionBy_self_iff.mpr hσp⟩ = 0 :=
    Subtype.ext (by simp only [e, PreTilt.coe_torsionByEquiv_apply, ZeroMemClass.coe_zero,
      map_pow, hx])
  have hσ0 : σ ^ p = 0 := congrArg Subtype.val ((map_eq_zero_iff e e.injective).mp h0)
  rw [IsReduced.eq_zero σ ⟨p, hσ0⟩, PreTilt.untilt_zero]

end IsIntegralPerfectoid

open IsIntegralPerfectoid

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]

/-- *Removing {lean}`ϖ`-torsion from an integral perfectoid ring* (Česnavičius–Scholze, *Purity for
flat cohomology*, §2.1.3). Let {lean}`A` be integral perfectoid and {lean}`ϖ`-adically complete with
$`\varpi^p \mid p`. Then the quotient $`A / A[\varpi]` of {lean}`A` by its {lean}`ϖ`-torsion is
integral perfectoid. As {lean}`A` is reduced, $`A[\varpi]` is all of the {lean}`ϖ`-power torsion
({name}`Submodule.torsion'_powers_eq_torsionBy_of_isReduced`), and the class of {lean}`ϖ` is a
nonzerodivisor of $`A / A[\varpi]` ({name}`Submodule.mk_mem_nonZeroDivisors_quotient_torsionBy`). -/
theorem isIntegralPerfectoid_quotient_torsionBy {ϖ : A} (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] :
    IsIntegralPerfectoid p (A ⧸ Submodule.torsionBy A A ϖ) := by
  set T := Submodule.torsionBy A A ϖ
  have hdvd : Ideal.Quotient.mk T ϖ ^ p ∣ (p : A ⧸ T) := by
    simpa only [map_pow, map_natCast] using map_dvd (Ideal.Quotient.mk T) hϖ
  have := IsAdicComplete.quotient_torsionBy (ϖ := ϖ)
  have := isReduced p (A := A)
  refine of_bijective_frobeniusModPow (hdvd := hdvd)
    (Submodule.mk_mem_nonZeroDivisors_quotient_torsionBy ϖ) ⟨?_, ?_⟩
  · rw [frobeniusModPow_injective_iff]
    intro y hy
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := hy
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    -- `ϖ` kills `y ^ p - ϖ ^ p c`, which is therefore `w ^ p` for some `w` killed by `ϖ`.
    have hmem : ϖ * (y ^ p - ϖ ^ p * c) = 0 := by
      rwa [← map_pow, ← map_pow, ← map_mul, ← sub_eq_zero, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_torsionBy_self_iff] at hc
    obtain ⟨w, hw, hpw, hwy⟩ := exists_pow_eq_of_mul_eq_zero_of_pow_dvd hϖ hmem
    -- As `p` kills `w`, `(y - w) ^ p = y ^ p - w ^ p = ϖ ^ p c`, so `ϖ ∣ y - w`.
    obtain ⟨d, hd⟩ := (frobeniusModPow_injective_iff hϖ).mp
      (IsIntegralPerfectoid.frobeniusModPow_injective hϖ) (y - w)
      ⟨c, by rw [sub_pow_eq_pow_sub_pow_of_natCast_mul_eq_zero hp.out hpw, hwy, sub_sub_cancel]⟩
    refine ⟨Ideal.Quotient.mk T d, ?_⟩
    rw [← map_mul, ← hd, map_sub,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_torsionBy_self_iff.mpr hw), sub_zero]
  · rw [frobeniusModPow_surjective_iff]
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := (frobeniusModPow_surjective_iff hϖ).mp
      (IsIntegralPerfectoid.frobeniusModPow_surjective hϖ) x
    exact ⟨Ideal.Quotient.mk T y, by
      simpa only [map_pow, map_sub] using map_dvd (Ideal.Quotient.mk T) hy⟩

/-- *The {lean}`ϖ`-torsion-free quotient of an integral perfectoid ring* (Česnavičius–Scholze,
*Purity for flat cohomology*, §2.1.3). Let {lean}`A` be integral perfectoid and {lean}`ϖ`-adically
complete with $`\varpi^p \mid p`. Then the quotient $`A / A[\varpi^{\infty}]` of {lean}`A` by its
{lean}`ϖ`-power torsion is integral perfectoid, and the class of {lean}`ϖ` is a nonzerodivisor there
({name}`Submodule.mk_mem_nonZeroDivisors_quotient_torsion'_powers`). As {lean}`A` is reduced, this
is the quotient $`A / A[\varpi]` of
{name}`TauCeti.Perfectoid.isIntegralPerfectoid_quotient_torsionBy`. -/
theorem isIntegralPerfectoid_quotient_torsion'_powers {ϖ : A} (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] :
    IsIntegralPerfectoid p (A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ)) := by
  have := isReduced p (A := A)
  rw [Submodule.torsion'_powers_eq_torsionBy_of_isReduced]
  exact isIntegralPerfectoid_quotient_torsionBy hϖ

end TauCeti.Perfectoid
