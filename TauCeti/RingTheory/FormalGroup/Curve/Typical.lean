/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Log
public import TauCeti.RingTheory.FormalGroup.Curve.Projector
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Data.Nat.Pow
import TauCeti.RingTheory.PowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# Typical curves and Cartier's $`p`-typicalization projector

Let $`F(X, Y)` be a one-dimensional commutative formal group law over a commutative ring $`R`, and
fix a natural number $`p` (in applications a prime). Following Cartier (1967), a curve
$`\gamma(T) \in R[[T]]` on $`F` is *$`p`-typical* ({forward}`FormalGroup.Curve.IsPTypical`) if
Cartier's Frobenius operator $`f_q` kills $`\gamma` for every prime $`q \ne p`. By Cartier's
composition law $`f_{m n} = f_m \circ f_n` on curves, a $`p`-typical curve is automatically killed
by $`f_n` for every composite index $`n` divisible by a prime $`q \ne p`, and in particular for
every $`n > 1` coprime to $`p` (without assuming $`p` is prime); when $`p` is prime, the prime and
coprime formulations are equivalent.

$`p`-typical curves form an additive subgroup {forward}`FormalGroup.pTypicalCurveSubgroup` of $`F`
and $`p` of {name}`FormalGroup.Curve` of $`F`, stable under all Frobenius operators $`f_n`, under
Verschiebung $`V_{p^k}` when $`p` is prime, under every elementary Cartier projector, under
Cartier's homothety operators $`[r]`, and under base change and homomorphisms of formal group laws.
Over a $`\mathbb{Q}`-algebra, $`\gamma` is $`p`-typical precisely when $`\log_F(\gamma(T))` has zero
coefficients in every nonzero degree divisible by a prime $`q \ne p` (equivalently, when $`p` is
prime, in every degree outside the powers $`p^n`).

When every prime $`q \ne p` is invertible in $`R`, iterating the commuting elementary Cartier
projectors $`1 - V_q [q]^{-1} f_q` from {name}`FormalGroup.cartierProjectorCurve` across primes
$`q \ne p` stabilizes in each power-series degree $`k` as soon as all primes $`q \le k` have been
applied, because $`V_q` vanishes below degree $`q`. Taking the stabilized coefficient in each degree
constructs *Cartier's $`p`-typicalization projector* {forward}`FormalGroup.pTypicalProjectorCurve`:
an idempotent additive endomorphism of {name}`FormalGroup.Curve` of $`F` with image
{forward}`FormalGroup.pTypicalCurveSubgroup` of $`F` and $`p` that preserves linear coefficients,
annihilates $`V_n` whenever a prime $`q \ne p` divides $`n`, and commutes with base change,
homomorphisms of formal group laws, elementary Cartier projectors, homotheties $`[r]`, and $`f_m`,
$`V_m` for every nonzero $`m` coprime to all primes $`q \ne p` (in particular $`f_{p^r}` and
$`V_{p^r}` when $`p` is prime). See {module -checked}`TauCeti.RingTheory.FormalGroup.Typical` for
$`p`-typical formal group laws, the Hazewinkel classification, and Cartier–Quillen's canonical
strict $`p`-typicalization.

## Main definitions

* {forward}`FormalGroup.Curve.IsPTypical`: predicate that a curve $`\gamma` on $`F` satisfies
  $`f_q \gamma = 0` for every prime $`q \ne p`.
* {forward}`FormalGroup.pTypicalCurveSubgroup`: the additive subgroup of $`p`-typical curves in
  {name}`FormalGroup.Curve` of $`F`.
* {forward}`FormalGroup.pTypicalProjectorCurve`: Cartier's idempotent $`p`-typicalization projector
  (an additive endomorphism of {name}`FormalGroup.Curve` of $`F`) when every prime $`q \ne p` is a
  unit in $`R`.
* {forward}`FormalGroup.pTypicalCurveEquiv`: the direct-sum decomposition, as an additive
  equivalence, of {name}`FormalGroup.Curve` of $`F` into the product of
  {forward}`FormalGroup.pTypicalCurveSubgroup` and the kernel of
  {forward}`FormalGroup.pTypicalProjectorCurve`.
* {forward}`TauCeti.FormalGroupIso.pTypicalCurveSubgroupEquiv`: the equivalence of $`p`-typical
  curve subgroups induced by an isomorphism of formal group laws.

## Main results

* {forward}`FormalGroup.Curve.IsPTypical.frobeniusCurve_eq_zero_of_coprime` and
  {forward}`FormalGroup.Curve.isPTypical_iff_forall_coprime`: vanishing at coprime indices $`n > 1`,
  and equivalence when $`p` is prime.
* {forward}`FormalGroup.Curve.isPTypical_iff_forall_ne_pow`: $`p`-typicality as vanishing of $`f_n`
  at every nonzero $`n` that is not a power of $`p`.
* {forward}`FormalGroup.Curve.isPTypical_iff_coeff_subst_log_eq_zero_of_prime`: rational logarithm
  characterization of $`p`-typical curves.
* {forward}`FormalGroup.isPTypical_pTypicalProjectorCurve`,
  {forward}`FormalGroup.pTypicalProjectorCurve_eq_self_iff`,
  {forward}`FormalGroup.pTypicalProjectorCurve_pTypicalProjectorCurve`, and
  {forward}`FormalGroup.range_pTypicalProjectorCurve`: Cartier's projector lands in $`p`-typical
  curves, fixes precisely the $`p`-typical curves, and is idempotent with image
  {forward}`FormalGroup.pTypicalCurveSubgroup` of $`F` and $`p`.
* {forward}`FormalGroup.Curve.IsPTypical.coeff_eq_zero_of_forall_lt`: over a ring in which all other
  primes are units, the leading degree of a nonzero typical curve is a power of $`p`.
* {forward}`FormalGroup.frobeniusCurve_pTypicalProjectorCurve_of_forall_coprime` and
  {forward}`FormalGroup.pTypicalProjectorCurve_verschiebungCurve_of_forall_coprime`: commutation of
  Cartier's projector with $`f_m` and $`V_m` for $`m \ne 0` coprime to every prime $`q \ne p`
  (specializing to $`f_{p^r}` and $`V_{p^r}` when $`p` is prime).
* {forward}`FormalGroup.pTypicalProjectorCurve_cartierProjectorCurve_of_prime` and
  {forward}`FormalGroup.cartierProjectorCurve_pTypicalProjectorCurve_of_prime`: Cartier's projector
  absorbs every elementary Cartier projector $`1 - V_q [q]^{-1} f_q` at a prime $`q \ne p`.

## References

* P. Cartier, _Modules associés à un groupe formel commutatif. Courbes typiques_, C. R. Acad. Sci.
  Paris Sér. A-B 265 (1967), A129–A132.
* D. Quillen, _On the formal group laws of unoriented and complex cobordism theory_, Bull. Amer.
  Math. Soc. 75 (1969), 1293–1298.
* {cite "hazewinkel1978"}[M. Hazewinkel, _Formal Groups and Applications_], Chapter III, §16.
* D. C. Ravenel, _Complex Cobordism and Stable Homotopy Groups of Spheres_, Academic Press (1986),
  Appendix A2.1.20–A2.1.26.
-/

public section

namespace FormalGroup

variable {R S : Type*} [CommRing R] [CommRing S]

/-! ### $`p`-typical curves -/

namespace Curve

section IsPTypical

variable {F G : FormalGroup R} [F.IsComm] [G.IsComm]

/-- A curve {lean}`γ` on a commutative formal group law {lean}`F` is *{lean}`p`-typical* if
Cartier's Frobenius operator $`f_q` kills {lean}`γ` for every prime $`q \ne p`. -/
def IsPTypical (p : ℕ) (γ : F.Curve) : Prop :=
  ∀ q : ℕ, (hq : q.Prime) → q ≠ p → F.frobeniusCurve q hq.ne_zero γ = 0

/-- Unfold {name}`FormalGroup.Curve.IsPTypical`. -/
theorem isPTypical_def (p : ℕ) (γ : F.Curve) :
    γ.IsPTypical p ↔ ∀ q : ℕ, (hq : q.Prime) → q ≠ p → F.frobeniusCurve q hq.ne_zero γ = 0 :=
  ⟨id, id⟩

/-- A {lean}`p`-typical curve is killed by $`f_q` for every prime $`q \ne p`. -/
theorem IsPTypical.frobeniusCurve_eq_zero {p q : ℕ} {γ : F.Curve} (hγ : γ.IsPTypical p)
    (hq : q.Prime) (hqp : q ≠ p) : F.frobeniusCurve q hq.ne_zero γ = 0 :=
  hγ q hq hqp

/-- A {lean}`p`-typical curve is killed by $`f_n` whenever $`n \ne 0` has a prime divisor
$`q \ne p`. -/
theorem IsPTypical.frobeniusCurve_eq_zero_of_dvd {p q n : ℕ} {γ : F.Curve} (hγ : γ.IsPTypical p)
    (hq : q.Prime) (hqp : q ≠ p) (hqn : q ∣ n) (hn : n ≠ 0) :
    F.frobeniusCurve n hn γ = 0 := by
  have hdiv : n / q ≠ 0 := fun h0 ↦ hn <| by
    have := Nat.div_mul_cancel hqn
    rw [h0, zero_mul] at this
    exact this.symm
  rw [F.frobeniusCurve_congr (Nat.div_mul_cancel hqn).symm hn (mul_ne_zero hdiv hq.ne_zero),
    ← F.frobeniusCurve_frobeniusCurve hdiv hq.ne_zero, hγ q hq hqp, map_zero]

/-- A {lean}`p`-typical curve is killed by $`f_n` for every $`n > 1` coprime to {lean}`p`, without
assuming {lean}`p` is prime. -/
theorem IsPTypical.frobeniusCurve_eq_zero_of_coprime {p n : ℕ} {γ : F.Curve} (hγ : γ.IsPTypical p)
    (hn : 1 < n) (hcop : n.Coprime p) :
    F.frobeniusCurve n (Nat.ne_zero_of_lt hn) γ = 0 := by
  have hq : n.minFac.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hqp : n.minFac ≠ p := fun heq ↦
    hq.not_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.minFac_dvd n) (heq ▸ dvd_rfl))
  exact hγ.frobeniusCurve_eq_zero_of_dvd hq hqp (Nat.minFac_dvd n) (Nat.ne_zero_of_lt hn)

/-- When {lean}`p` is prime, a curve is {lean}`p`-typical if and only if it is killed by $`f_n` for
every $`n > 1` coprime to {lean}`p`. -/
theorem isPTypical_iff_forall_coprime {p : ℕ} (hp : p.Prime) (γ : F.Curve) :
    γ.IsPTypical p ↔
      ∀ n : ℕ, (hn : 1 < n) → n.Coprime p → F.frobeniusCurve n (Nat.ne_zero_of_lt hn) γ = 0 :=
  ⟨fun hγ _ hn hcop ↦ hγ.frobeniusCurve_eq_zero_of_coprime hn hcop,
    fun h q hq hqp ↦ h q hq.one_lt ((Nat.coprime_primes hq hp).mpr hqp)⟩

/-- A {lean}`p`-typical curve is killed by $`f_n` at every nonzero {lean}`n` that is not a power of
{lean}`p`. -/
theorem IsPTypical.frobeniusCurve_eq_zero_of_forall_ne_pow {p n : ℕ} {γ : F.Curve}
    (hγ : γ.IsPTypical p) (hn : n ≠ 0) (hpow : ∀ k, n ≠ p ^ k) :
    F.frobeniusCurve n hn γ = 0 := by
  obtain ⟨q, hq, hqn, hqp⟩ := Nat.exists_prime_dvd_ne_of_forall_ne_pow hpow
  exact hγ.frobeniusCurve_eq_zero_of_dvd hq hqp hqn hn

/-- A curve is {lean}`p`-typical if and only if $`f_n \gamma = 0` for all nonzero $`n` not of the
form $`p^k`. -/
theorem isPTypical_iff_forall_ne_pow (p : ℕ) (γ : F.Curve) :
    γ.IsPTypical p ↔ ∀ n : ℕ, (hn : n ≠ 0) → (∀ k, n ≠ p ^ k) → F.frobeniusCurve n hn γ = 0 := by
  refine ⟨fun hγ _ hn hpow ↦ hγ.frobeniusCurve_eq_zero_of_forall_ne_pow hn hpow, fun h q hq hqp ↦
    h q hq.ne_zero fun k hqk ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · exact hq.ne_one hqk
  · rcases hq.eq_one_or_self_of_dvd p (hqk ▸ dvd_pow_self p hk) with rfl | rfl
    · exact hq.ne_one (hqk.trans (one_pow k))
    · exact hqp rfl

/-- Division by an invertible natural number preserves {lean}`p`-typicality of curves. -/
theorem IsPTypical.nsmulCurveEquiv_symm {p : ℕ} {γ : F.Curve} (hγ : γ.IsPTypical p)
    (n : ℕ) (hunit : IsUnit (n : R)) :
    ((F.nsmulCurveEquiv n hunit).symm γ).IsPTypical p :=
  fun q hq hqp ↦ by
    rw [F.map_nsmulCurveEquiv_symm (F.frobeniusCurve q hq.ne_zero) n hunit hunit,
      hγ q hq hqp, map_zero]

/-- Every Frobenius operator $`f_n` preserves {lean}`p`-typicality of curves. -/
theorem IsPTypical.frobeniusCurve {p : ℕ} {γ : F.Curve} (hγ : γ.IsPTypical p)
    (n : ℕ) (hn : n ≠ 0) : (F.frobeniusCurve n hn γ).IsPTypical p :=
  fun q hq hqp ↦ by
    rw [F.frobeniusCurve_frobeniusCurve hq.ne_zero hn,
      F.frobeniusCurve_congr (Nat.mul_comm q n) _ (mul_ne_zero hn hq.ne_zero),
      ← F.frobeniusCurve_frobeniusCurve hn hq.ne_zero, hγ q hq hqp, map_zero]

/-- Verschiebung $`V_m` preserves {lean}`p`-typicality whenever {lean}`m` is coprime to every prime
$`q \ne p`. -/
theorem IsPTypical.verschiebungCurve_of_forall_coprime {p m : ℕ} {γ : F.Curve}
    (hγ : γ.IsPTypical p) (hm : m ≠ 0) (hcop : ∀ q : ℕ, q.Prime → q ≠ p → q.Coprime m) :
    (F.verschiebungCurve m hm γ).IsPTypical p :=
  fun q hq hqp ↦ by
    rw [F.frobeniusCurve_verschiebungCurve_of_coprime hq.ne_zero hm (hcop q hq hqp),
      hγ q hq hqp, map_zero]

/-- Verschiebung $`V_m` preserves and reflects {lean}`p`-typicality whenever {lean}`m` is coprime to
every prime $`q \ne p`. -/
theorem isPTypical_verschiebungCurve_iff_of_forall_coprime {p m : ℕ} {γ : F.Curve} (hm : m ≠ 0)
    (hcop : ∀ q : ℕ, q.Prime → q ≠ p → q.Coprime m) :
    (F.verschiebungCurve m hm γ).IsPTypical p ↔ γ.IsPTypical p := by
  refine ⟨fun h q hq hqp ↦ F.verschiebungCurve_injective m hm ?_,
    fun h ↦ h.verschiebungCurve_of_forall_coprime hm hcop⟩
  rw [← F.frobeniusCurve_verschiebungCurve_of_coprime hq.ne_zero hm (hcop q hq hqp), h q hq hqp,
    map_zero]

/-- When {lean}`p` is prime, Verschiebung $`V_{p^k}` of any {lean}`p`-power index preserves
{lean}`p`-typicality. -/
theorem IsPTypical.verschiebungCurve_pow {p : ℕ} (hp : p.Prime) {γ : F.Curve}
    (hγ : γ.IsPTypical p) (k : ℕ) :
    (F.verschiebungCurve (p ^ k) (pow_ne_zero k hp.ne_zero) γ).IsPTypical p :=
  hγ.verschiebungCurve_of_forall_coprime (pow_ne_zero k hp.ne_zero) fun _ hq hqp ↦
    ((Nat.coprime_primes hq hp).mpr hqp).pow_right k

/-- When {lean}`p` is prime, Verschiebung $`V_{p^k}` preserves and reflects {lean}`p`-typicality. -/
@[simp]
theorem isPTypical_verschiebungCurve_pow_iff {p : ℕ} (hp : p.Prime) (k : ℕ) (γ : F.Curve) :
    (F.verschiebungCurve (p ^ k) (pow_ne_zero k hp.ne_zero) γ).IsPTypical p ↔ γ.IsPTypical p :=
  isPTypical_verschiebungCurve_iff_of_forall_coprime (pow_ne_zero k hp.ne_zero) fun _ hq hqp ↦
    ((Nat.coprime_primes hq hp).mpr hqp).pow_right k

/-- Every elementary Cartier projector preserves {lean}`p`-typicality of curves. -/
theorem IsPTypical.cartierProjectorCurve {p : ℕ} {γ : F.Curve} (hγ : γ.IsPTypical p)
    (n : ℕ) (hn : n ≠ 0) (hunit : IsUnit (n : R)) :
    (F.cartierProjectorCurve n hn hunit γ).IsPTypical p :=
  fun q hq hqp ↦ by
    by_cases hqn : q ∣ n
    · rw [F.cartierProjectorCurve_eq_self n hn hunit
        (hγ.frobeniusCurve_eq_zero_of_dvd hq hqp hqn hn), hγ q hq hqp]
    · rw [F.frobeniusCurve_cartierProjectorCurve_of_coprime hq.ne_zero hn hunit
        (hq.coprime_iff_not_dvd.mpr hqn), hγ q hq hqp, map_zero]

/-- Cartier's homothety operator $`[r]` preserves {lean}`p`-typicality of curves. -/
theorem IsPTypical.homothetyCurve {p : ℕ} {γ : F.Curve} (hγ : γ.IsPTypical p) (r : R) :
    (F.homothetyCurve r γ).IsPTypical p :=
  fun q hq hqp ↦ by rw [F.frobeniusCurve_homothetyCurve, hγ q hq hqp, map_zero]

/-- Base change along a ring homomorphism preserves {lean}`p`-typicality of curves. -/
theorem IsPTypical.map {p : ℕ} {γ : F.Curve} (hγ : γ.IsPTypical p) (φ : R →+* S) :
    (Curve.map φ γ).IsPTypical p :=
  fun q hq hqp ↦ by rw [← F.map_frobeniusCurve φ q hq.ne_zero, hγ q hq hqp, map_zero]

/-- Base change along an injective ring homomorphism preserves and reflects {lean}`p`-typicality. -/
theorem isPTypical_map_iff {φ : R →+* S} (hφ : Function.Injective φ) (p : ℕ) (γ : F.Curve) :
    (Curve.map φ γ).IsPTypical p ↔ γ.IsPTypical p := by
  refine ⟨fun h q hq hqp ↦ Curve.map_injective hφ ?_, fun h ↦ h.map φ⟩
  rw [F.map_frobeniusCurve φ q hq.ne_zero, h q hq hqp, map_zero]

/-- Pushing forward along a homomorphism of formal group laws preserves {lean}`p`-typicality. -/
theorem IsPTypical.mapCurve {p : ℕ} {γ : F.Curve} (hγ : γ.IsPTypical p)
    (f : TauCeti.FormalGroupHom F G) : (f.mapCurve γ).IsPTypical p :=
  fun q hq hqp ↦ by rw [← f.mapCurve_frobeniusCurve q hq.ne_zero, hγ q hq hqp, map_zero]

/-- Pushing forward along the forward homomorphism of a formal-group isomorphism preserves and
reflects {lean}`p`-typicality of curves. -/
@[simp]
theorem isPTypical_toHom_mapCurve_iff (e : TauCeti.FormalGroupIso F G) (p : ℕ) (γ : F.Curve) :
    (e.toHom.mapCurve γ).IsPTypical p ↔ γ.IsPTypical p :=
  ⟨fun h ↦ by simpa [← TauCeti.FormalGroupHom.comp_mapCurve] using h.mapCurve e.invHom,
    fun h ↦ h.mapCurve e.toHom⟩

/-- Pushing forward along the inverse homomorphism of a formal-group isomorphism preserves and
reflects {lean}`p`-typicality of curves. -/
@[simp]
theorem isPTypical_invHom_mapCurve_iff (e : TauCeti.FormalGroupIso F G) (p : ℕ) (γ : G.Curve) :
    (e.invHom.mapCurve γ).IsPTypical p ↔ γ.IsPTypical p := by
  simpa only [TauCeti.FormalGroupIso.symm_toHom] using isPTypical_toHom_mapCurve_iff e.symm p γ

/-- Transporting along the curve equivalence of a formal-group isomorphism preserves and reflects
{lean}`p`-typicality of curves. -/
theorem isPTypical_curveEquiv_iff (e : TauCeti.FormalGroupIso F G) (p : ℕ) (γ : F.Curve) :
    (e.curveEquiv γ).IsPTypical p ↔ γ.IsPTypical p := by
  rw [TauCeti.FormalGroupIso.curveEquiv_apply, isPTypical_toHom_mapCurve_iff]

/-- On the additive formal group law over any commutative ring, a curve {lean}`γ` is
{lean}`p`-typical if and only if
{lean}`∀ q k : ℕ, (q : R) * PowerSeries.coeff k γ.toPowerSeries = 0` for every prime $`q \ne p` and
every nonzero multiple $`k` of $`q`. -/
theorem isPTypical_𝔾ₐ_iff (p : ℕ) (γ : (𝔾ₐ (R := R)).Curve) :
    γ.IsPTypical p ↔
      ∀ q : ℕ, q.Prime → q ≠ p → ∀ k : ℕ, k ≠ 0 → q ∣ k →
        (q : R) * PowerSeries.coeff k γ.toPowerSeries = 0 := by
  constructor
  · rintro hγ q hq hqp _ _ ⟨m, rfl⟩
    have h0 := congrArg (fun δ : (𝔾ₐ (R := R)).Curve ↦ PowerSeries.coeff m δ.toPowerSeries)
      (hγ q hq hqp)
    simpa only [toPowerSeries_frobeniusCurve_𝔾ₐ, toPowerSeries_zero, map_zero,
      PowerSeries.coeff_smul, PowerSeries.coeff_cartier, Nat.add_zero, smul_eq_mul] using h0
  · intro hγ q hq hqp
    ext m
    rw [toPowerSeries_frobeniusCurve_𝔾ₐ, toPowerSeries_zero, map_zero, PowerSeries.coeff_smul,
      PowerSeries.coeff_cartier, Nat.add_zero, smul_eq_mul]
    rcases eq_or_ne m 0 with rfl | hm
    · rw [mul_zero, γ.coeff_zero_toPowerSeries, mul_zero]
    · exact hγ q hq hqp (q * m) (mul_ne_zero hq.ne_zero hm) ⟨m, rfl⟩

/-- On the additive formal group law over any commutative ring, a curve whose nonzero-degree
coefficients vanish at all multiples of primes $`q \ne p` is {lean}`p`-typical. -/
theorem isPTypical_𝔾ₐ_of_coeff_eq_zero (p : ℕ) {γ : (𝔾ₐ (R := R)).Curve}
    (hγ : ∀ q : ℕ, q.Prime → q ≠ p → ∀ k : ℕ, k ≠ 0 → q ∣ k →
      PowerSeries.coeff k γ.toPowerSeries = 0) :
    γ.IsPTypical p :=
  (isPTypical_𝔾ₐ_iff p γ).mpr fun q hq hqp k hk hqk ↦ by rw [hγ q hq hqp k hk hqk, mul_zero]

/-- On the additive formal group law over any commutative ring, the monomial curve $`T^{p^m}` is
{lean}`p`-typical for every prime {lean}`p` and $`m : \mathbb{N}`. -/
theorem isPTypical_𝔾ₐ_X_pow_prime_pow {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (⟨PowerSeries.X ^ p ^ m, by simp [hp.ne_zero]⟩ : (𝔾ₐ (R := R)).Curve).IsPTypical p := by
  refine isPTypical_𝔾ₐ_of_coeff_eq_zero p fun q hq hqp k _ hqk ↦ ?_
  rw [PowerSeries.coeff_X_pow]
  refine ite_eq_right fun hkp ↦ ?_
  exact hp.forall_prime_ne_not_dvd_iff_exists_pow_eq.mpr ⟨m, hkp.symm⟩ q hq hqp hqk

/-- On the additive formal group law, when every prime $`q \ne p` is regular in {lean}`R`, a curve
is {lean}`p`-typical if and only if its nonzero-degree coefficients vanish at all multiples of
primes $`q \ne p`. -/
theorem isPTypical_𝔾ₐ_iff_of_forall_isRegular (p : ℕ)
    (hreg : ∀ q : ℕ, q.Prime → q ≠ p → IsRegular (q : R)) (γ : (𝔾ₐ (R := R)).Curve) :
    γ.IsPTypical p ↔
      ∀ q : ℕ, q.Prime → q ≠ p → ∀ k : ℕ, k ≠ 0 → q ∣ k →
        PowerSeries.coeff k γ.toPowerSeries = 0 :=
  ⟨fun hγ q hq hqp k hk hqk ↦
    (hreg q hq hqp).left (by
      simpa only [mul_zero] using (isPTypical_𝔾ₐ_iff p γ).mp hγ q hq hqp k hk hqk),
    isPTypical_𝔾ₐ_of_coeff_eq_zero p⟩

/-- When every prime $`q \ne p` is a unit in {lean}`R`, every {lean}`p`-typical curve on {name}`𝔾ₐ`
has zero coefficients outside the degrees $`p^n`. -/
theorem IsPTypical.coeff_𝔾ₐ_eq_zero {p : ℕ} (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R))
    {γ : (𝔾ₐ (R := R)).Curve} (hγ : γ.IsPTypical p) {k : ℕ} (hk : ∀ n, p ^ n ≠ k) :
    PowerSeries.coeff k γ.toPowerSeries = 0 := by
  obtain ⟨q, hq, hqk, hqp⟩ := Nat.exists_prime_dvd_ne_of_forall_ne_pow fun n hkn ↦ hk n hkn.symm
  rcases eq_or_ne k 0 with rfl | hk0
  · exact γ.coeff_zero_toPowerSeries
  · exact (hunit q hq hqp).isRegular.left <| by
      simpa only [mul_zero] using (isPTypical_𝔾ₐ_iff p γ).mp hγ q hq hqp k hk0 hqk

/-- For {lean}`p` prime and every prime $`q \ne p` a unit in {lean}`R`, a curve on {name}`𝔾ₐ` is
{lean}`p`-typical if and only if its coefficients vanish outside the degrees $`p^n`. -/
theorem isPTypical_𝔾ₐ_iff_of_prime {p : ℕ} (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (γ : (𝔾ₐ (R := R)).Curve) :
    γ.IsPTypical p ↔ ∀ k, (∀ n, p ^ n ≠ k) → PowerSeries.coeff k γ.toPowerSeries = 0 :=
  ⟨fun hγ _ hk ↦ hγ.coeff_𝔾ₐ_eq_zero hunit hk, fun h ↦
    isPTypical_𝔾ₐ_of_coeff_eq_zero p fun q hq hqp k _ hqk ↦ h k fun n hn ↦
      hp.forall_prime_ne_not_dvd_iff_exists_pow_eq.mpr ⟨n, hn⟩ q hq hqp hqk⟩

/-- Over a $`\mathbb{Q}`-algebra, a curve {lean}`γ` on {lean}`F` is {lean}`p`-typical if and only if
$`\log_F(\gamma(T))` has zero coefficient in every nonzero degree divisible by a prime $`q \ne p`.
-/
theorem isPTypical_iff_coeff_subst_log_eq_zero [Algebra ℚ R] (p : ℕ) (γ : F.Curve) :
    γ.IsPTypical p ↔
      ∀ q : ℕ, q.Prime → q ≠ p → ∀ k : ℕ, k ≠ 0 → q ∣ k →
        PowerSeries.coeff k (PowerSeries.subst γ.toPowerSeries F.log) = 0 := by
  have hreg : ∀ q : ℕ, q.Prime → q ≠ p → IsRegular (q : R) := fun q hq _ ↦
    IsUnit.isRegular <| by
      simpa only [map_natCast] using
        (Ne.isUnit (Nat.cast_ne_zero.mpr hq.ne_zero) : IsUnit (q : ℚ)).map (algebraMap ℚ R)
  rw [← isPTypical_toHom_mapCurve_iff F.logIso p γ,
    isPTypical_𝔾ₐ_iff_of_forall_isRegular p hreg (F.logIso.toHom.mapCurve γ)]
  simp only [logIso_toHom, TauCeti.FormalGroupHom.toPowerSeries_mapCurve, logHom_toPowerSeries]

/-- Over a $`\mathbb{Q}`-algebra and for {lean}`p` prime, a curve {lean}`γ` on {lean}`F` is
{lean}`p`-typical if and only if $`\log_F(\gamma(T))` vanishes outside the degrees $`p^n`. -/
theorem isPTypical_iff_coeff_subst_log_eq_zero_of_prime [Algebra ℚ R] {p : ℕ} (hp : p.Prime)
    (γ : F.Curve) :
    γ.IsPTypical p ↔
      ∀ k : ℕ, (∀ n : ℕ, p ^ n ≠ k) →
        PowerSeries.coeff k (PowerSeries.subst γ.toPowerSeries F.log) = 0 := by
  rw [isPTypical_iff_coeff_subst_log_eq_zero p γ]
  constructor
  · intro h k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact PowerSeries.constantCoeff_subst_eq_zero γ.constantCoeff_toPowerSeries F.log
        F.constantCoeff_log
    · have hnot : ¬ ∀ q : ℕ, q.Prime → q ≠ p → ¬ q ∣ k :=
        mt hp.forall_prime_ne_not_dvd_iff_exists_pow_eq.mp (by push Not; exact hk)
      push Not at hnot
      obtain ⟨q, hq, hqp, hqk⟩ := hnot
      exact h q hq hqp k hk0 hqk
  · intro h q hq hqp k _ hqk
    refine h k fun n hpn ↦ ?_
    exact hp.forall_prime_ne_not_dvd_iff_exists_pow_eq.mpr ⟨n, hpn⟩ q hq hqp hqk

/-- Over a $`\mathbb{Q}`-algebra, the formal logarithm of a {lean}`p`-typical curve vanishes outside
the degrees $`p^n`. -/
theorem IsPTypical.coeff_subst_log_eq_zero [Algebra ℚ R] {p : ℕ} {γ : F.Curve}
    (hγ : γ.IsPTypical p) {k : ℕ} (hk : ∀ n, p ^ n ≠ k) :
    PowerSeries.coeff k (PowerSeries.subst γ.toPowerSeries F.log) = 0 := by
  simpa only [TauCeti.FormalGroupHom.toPowerSeries_mapCurve, logIso_toHom,
    logHom_toPowerSeries] using
    (hγ.mapCurve F.logIso.toHom).coeff_𝔾ₐ_eq_zero
      (fun _ hq _ ↦ TauCeti.isUnit_natCast_of_ne_zero ℚ hq.ne_zero) hk

end IsPTypical

end Curve

/-- The additive subgroup of {lean}`p`-typical curves on a commutative formal group law {lean}`F`:
the intersection of the kernels of $`f_q` over all primes $`q \ne p`. -/
noncomputable def pTypicalCurveSubgroup (F : FormalGroup R) [F.IsComm] (p : ℕ) :
    AddSubgroup F.Curve :=
  ⨅ (q : ℕ) (hq : q.Prime) (_ : q ≠ p), (F.frobeniusCurve q hq.ne_zero).ker

/-- Membership in {lean}`F.pTypicalCurveSubgroup p` is {lean}`p`-typicality. -/
@[simp]
theorem mem_pTypicalCurveSubgroup (F : FormalGroup R) [F.IsComm] (p : ℕ) (γ : F.Curve) :
    γ ∈ F.pTypicalCurveSubgroup p ↔ γ.IsPTypical p := by
  simp [pTypicalCurveSubgroup, Curve.isPTypical_def]

/-- The defining equation of {lean}`F.pTypicalCurveSubgroup p`: the intersection of the kernels of
$`f_q` over all primes $`q \ne p`. -/
theorem pTypicalCurveSubgroup_def (F : FormalGroup R) [F.IsComm] (p : ℕ) :
    F.pTypicalCurveSubgroup p =
      ⨅ (q : ℕ) (hq : q.Prime) (_ : q ≠ p), (F.frobeniusCurve q hq.ne_zero).ker :=
  (rfl)

/-- The zero curve is {lean}`p`-typical. -/
@[simp]
theorem Curve.IsPTypical.zero {F : FormalGroup R} [F.IsComm] (p : ℕ) :
    (0 : F.Curve).IsPTypical p :=
  (F.mem_pTypicalCurveSubgroup p 0).mp (zero_mem _)

/-- Negation preserves and reflects {lean}`p`-typicality of curves. -/
@[simp]
theorem Curve.isPTypical_neg_iff {F : FormalGroup R} [F.IsComm] (p : ℕ) (γ : F.Curve) :
    (-γ).IsPTypical p ↔ γ.IsPTypical p := by
  simp only [← mem_pTypicalCurveSubgroup, neg_mem_iff]

section Iso

variable {F G : FormalGroup R} [F.IsComm] [G.IsComm]

/-- An isomorphism of commutative formal group laws induces an additive equivalence between their
subgroups of {lean}`p`-typical curves. -/
noncomputable def _root_.TauCeti.FormalGroupIso.pTypicalCurveSubgroupEquiv
    (e : TauCeti.FormalGroupIso F G) (p : ℕ) :
    F.pTypicalCurveSubgroup p ≃+ G.pTypicalCurveSubgroup p where
  toFun γ :=
    ⟨e.curveEquiv γ.val, (G.mem_pTypicalCurveSubgroup p _).mpr
      ((Curve.isPTypical_curveEquiv_iff e p _).mpr
        ((F.mem_pTypicalCurveSubgroup p _).mp γ.property))⟩
  invFun γ :=
    ⟨e.curveEquiv.symm γ.val, (F.mem_pTypicalCurveSubgroup p _).mpr <| by
      rw [← e.curveEquiv_symm]
      exact (Curve.isPTypical_curveEquiv_iff e.symm p _).mpr
        ((G.mem_pTypicalCurveSubgroup p _).mp γ.property)⟩
  left_inv γ := Subtype.ext (e.curveEquiv.symm_apply_apply γ.val)
  right_inv γ := Subtype.ext (e.curveEquiv.apply_symm_apply γ.val)
  map_add' γ₁ γ₂ := Subtype.ext (map_add e.curveEquiv γ₁.val γ₂.val)

@[simp]
theorem _root_.TauCeti.FormalGroupIso.coe_pTypicalCurveSubgroupEquiv
    (e : TauCeti.FormalGroupIso F G) (p : ℕ) (γ : F.pTypicalCurveSubgroup p) :
    (e.pTypicalCurveSubgroupEquiv p γ : G.Curve) = e.curveEquiv γ.val :=
  (rfl)

theorem _root_.TauCeti.FormalGroupIso.coe_pTypicalCurveSubgroupEquiv_symm
    (e : TauCeti.FormalGroupIso F G) (p : ℕ) (γ : G.pTypicalCurveSubgroup p) :
    ((e.pTypicalCurveSubgroupEquiv p).symm γ : F.Curve) = e.curveEquiv.symm γ.val :=
  (rfl)

@[simp]
theorem _root_.TauCeti.FormalGroupIso.pTypicalCurveSubgroupEquiv_symm
    (e : TauCeti.FormalGroupIso F G) (p : ℕ) :
    (e.pTypicalCurveSubgroupEquiv p).symm = e.symm.pTypicalCurveSubgroupEquiv p :=
  AddEquiv.ext fun _ ↦ Subtype.ext (by
    simp [TauCeti.FormalGroupIso.coe_pTypicalCurveSubgroupEquiv_symm])

end Iso

/-! ### Cartier's infinite $`p`-typicalization projector -/

section Projector

variable (F : FormalGroup R) [F.IsComm]

/-- Finite-stage approximation to Cartier's {lean}`p`-typicalization projector, applying the
elementary Cartier projectors $`1 - V_q [q]^{-1} f_q` at all primes $`q \le N` with $`q \ne p`. -/
private noncomputable def pTypicalProjectorStage (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) : ℕ → (F.Curve →+ F.Curve)
  | 0 => AddMonoidHom.id F.Curve
  | N + 1 =>
    if h : (N + 1).Prime ∧ N + 1 ≠ p then
      (F.cartierProjectorCurve (N + 1) h.1.ne_zero (hunit (N + 1) h.1 h.2)).comp
        (pTypicalProjectorStage p hunit N)
    else
      pTypicalProjectorStage p hunit N

private theorem coeff_pTypicalProjectorStage_succ_of_le (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {k N : ℕ} (hk : k ≤ N) (γ : F.Curve) :
    PowerSeries.coeff k (pTypicalProjectorStage F p hunit (N + 1) γ).toPowerSeries =
      PowerSeries.coeff k (pTypicalProjectorStage F p hunit N γ).toPowerSeries := by
  rw [pTypicalProjectorStage]
  split_ifs with h
  · exact F.coeff_cartierProjectorCurve_of_lt (N + 1) h.1.ne_zero (hunit (N + 1) h.1 h.2)
      (Nat.lt_succ_of_le hk) _
  · rfl

private theorem coeff_pTypicalProjectorStage_eq_of_le (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {k N M : ℕ} (hk : k ≤ N) (hNM : N ≤ M)
    (γ : F.Curve) :
    PowerSeries.coeff k (pTypicalProjectorStage F p hunit M γ).toPowerSeries =
      PowerSeries.coeff k (pTypicalProjectorStage F p hunit N γ).toPowerSeries := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ m hNm ih =>
    rw [coeff_pTypicalProjectorStage_succ_of_le F p hunit (hk.trans hNm), ih]

private theorem pTypicalProjectorStage_eq_self_of_forall_frobeniusCurve_eq_zero (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {N : ℕ} {γ : F.Curve}
    (hγ : ∀ q : ℕ, (hq : q.Prime) → q ≠ p → q ≤ N → F.frobeniusCurve q hq.ne_zero γ = 0) :
    pTypicalProjectorStage F p hunit N γ = γ := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [pTypicalProjectorStage]
    split_ifs with h
    · rw [AddMonoidHom.comp_apply, ih fun q hq hqp hqn ↦ hγ q hq hqp (Nat.le_succ_of_le hqn)]
      exact F.cartierProjectorCurve_eq_self (n + 1) h.1.ne_zero (hunit (n + 1) h.1 h.2)
        (hγ (n + 1) h.1 h.2 le_rfl)
    · exact ih fun q hq hqp hqn ↦ hγ q hq hqp (Nat.le_succ_of_le hqn)

private theorem map_pTypicalProjectorStage (φ : R →+* S) (p : ℕ)
    (hR : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R))
    (hS : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : S)) (N : ℕ) (γ : F.Curve) :
    Curve.map φ (pTypicalProjectorStage F p hR N γ) =
      pTypicalProjectorStage (F.map φ) p hS N (Curve.map φ γ) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [pTypicalProjectorStage]
    split_ifs with h
    · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, F.map_cartierProjectorCurve, ih]
    · exact ih

private theorem mapCurve_pTypicalProjectorStage {G : FormalGroup R} [G.IsComm]
    (f : TauCeti.FormalGroupHom F G) (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (N : ℕ) (γ : F.Curve) :
    f.mapCurve (pTypicalProjectorStage F p hunit N γ) =
      pTypicalProjectorStage G p hunit N (f.mapCurve γ) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [pTypicalProjectorStage]
    split_ifs with h
    · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, f.mapCurve_cartierProjectorCurve, ih]
    · exact ih

private theorem pTypicalProjectorStage_verschiebungCurve_of_forall_coprime (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {m : ℕ} (hm : m ≠ 0)
    (hcop : ∀ q : ℕ, q.Prime → q ≠ p → q.Coprime m) (N : ℕ) (γ : F.Curve) :
    pTypicalProjectorStage F p hunit N (F.verschiebungCurve m hm γ) =
      F.verschiebungCurve m hm (pTypicalProjectorStage F p hunit N γ) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [pTypicalProjectorStage]
    split_ifs with h
    · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ih,
        F.cartierProjectorCurve_verschiebungCurve_of_coprime h.1.ne_zero hm _ (hcop _ h.1 h.2)]
    · exact ih

private theorem pTypicalProjectorStage_homothetyCurve (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (r : R) (N : ℕ) (γ : F.Curve) :
    pTypicalProjectorStage F p hunit N (F.homothetyCurve r γ) =
      F.homothetyCurve r (pTypicalProjectorStage F p hunit N γ) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [pTypicalProjectorStage]
    split_ifs with h
    · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ih,
        F.cartierProjectorCurve_homothetyCurve]
    · exact ih

open scoped Classical in
private theorem coeff_pTypicalProjectorStage_𝔾ₐ (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (N k : ℕ) (γ : (𝔾ₐ (R := R)).Curve) :
    PowerSeries.coeff k (pTypicalProjectorStage (𝔾ₐ (R := R)) p hunit N γ).toPowerSeries =
      if ∃ q : ℕ, q ≤ N ∧ q.Prime ∧ q ≠ p ∧ q ∣ k then 0
      else PowerSeries.coeff k γ.toPowerSeries := by
  induction N with
  | zero =>
    have hno : ¬ ∃ q : ℕ, q ≤ 0 ∧ q.Prime ∧ q ≠ p ∧ q ∣ k := by
      rintro ⟨q, hq0, hq, -⟩
      exact absurd (hq.two_le.trans hq0) (by omega)
    rw [ite_eq_right hno]
    rfl
  | succ n ih =>
    have hiff : (∃ q : ℕ, q ≤ n + 1 ∧ q.Prime ∧ q ≠ p ∧ q ∣ k) ↔
        (∃ q : ℕ, q ≤ n ∧ q.Prime ∧ q ≠ p ∧ q ∣ k) ∨
          ((n + 1).Prime ∧ n + 1 ≠ p ∧ n + 1 ∣ k) := by
      simp only [Nat.le_succ_iff, or_and_right, exists_or, exists_eq_left]
    rw [pTypicalProjectorStage, if_congr hiff rfl rfl]
    by_cases h : (n + 1).Prime ∧ n + 1 ≠ p
    · rw [dite_eq_left h, AddMonoidHom.comp_apply, toPowerSeries_cartierProjectorCurve_𝔾ₐ, map_sub,
        PowerSeries.coeff_expand]
      by_cases hdvd : n + 1 ∣ k
      · simp [hdvd, h, Nat.mul_div_cancel' hdvd]
      · simp [hdvd, ih]
    · rw [dite_eq_right h, ih]
      simp [← and_assoc, h]

/-- *Cartier's {lean}`p`-typicalization projector* on curves of a commutative formal group law
{lean}`F`, when every prime $`q \ne p` is invertible in {lean}`R`. Defined coefficientwise by the
stabilizing finite products of elementary Cartier projectors $`1 - V_q [q]^{-1} f_q` over primes
$`q \ne p`, it is an idempotent additive endomorphism projecting {lean}`F.Curve` onto the
{lean}`p`-typical curves. -/
noncomputable def pTypicalProjectorCurve (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) : F.Curve →+ F.Curve where
  toFun γ :=
    { toPowerSeries := PowerSeries.mk fun k ↦
        PowerSeries.coeff k (pTypicalProjectorStage F p hunit k γ).toPowerSeries
      constantCoeff_toPowerSeries := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
        exact γ.coeff_zero_toPowerSeries }
  map_zero' := Curve.ext <| PowerSeries.ext fun k ↦ by
    simp [map_zero]
  map_add' γ₁ γ₂ := Curve.ext <| PowerSeries.ext fun k ↦ by
    simp only [PowerSeries.coeff_mk]
    rw [map_add (pTypicalProjectorStage F p hunit k)]
    exact Curve.coeff_add_congr
      (fun i hi ↦ by
        dsimp only
        rw [PowerSeries.coeff_mk, coeff_pTypicalProjectorStage_eq_of_le F p hunit le_rfl hi])
      (fun i hi ↦ by
        dsimp only
        rw [PowerSeries.coeff_mk, coeff_pTypicalProjectorStage_eq_of_le F p hunit le_rfl hi])

private theorem coeff_pTypicalProjectorCurve_eq_stage (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {k N : ℕ} (hk : k ≤ N) (γ : F.Curve) :
    PowerSeries.coeff k (F.pTypicalProjectorCurve p hunit γ).toPowerSeries =
      PowerSeries.coeff k (pTypicalProjectorStage F p hunit N γ).toPowerSeries := by
  dsimp only [pTypicalProjectorCurve, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [PowerSeries.coeff_mk, ← coeff_pTypicalProjectorStage_eq_of_le F p hunit le_rfl hk γ]

/-- If $`f_q \gamma = 0` for every prime $`q \le k` with $`q \ne p`, then Cartier's
{lean}`p`-typicalization projector leaves the degree-{lean}`k` coefficient of {lean}`γ` unchanged.
-/
theorem coeff_pTypicalProjectorCurve_of_forall_frobeniusCurve_eq_zero (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {k : ℕ} {γ : F.Curve}
    (hγ : ∀ q : ℕ, (hq : q.Prime) → q ≠ p → q ≤ k → F.frobeniusCurve q hq.ne_zero γ = 0) :
    PowerSeries.coeff k (F.pTypicalProjectorCurve p hunit γ).toPowerSeries =
      PowerSeries.coeff k γ.toPowerSeries := by
  rw [coeff_pTypicalProjectorCurve_eq_stage F p hunit le_rfl,
    pTypicalProjectorStage_eq_self_of_forall_frobeniusCurve_eq_zero F p hunit hγ]

/-- Below every prime $`q \ne p`, Cartier's {lean}`p`-typicalization projector leaves power-series
coefficients unchanged. -/
theorem coeff_pTypicalProjectorCurve_of_forall_prime_gt (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {k : ℕ}
    (hgt : ∀ q : ℕ, q.Prime → q ≠ p → k < q) (γ : F.Curve) :
    PowerSeries.coeff k (F.pTypicalProjectorCurve p hunit γ).toPowerSeries =
      PowerSeries.coeff k γ.toPowerSeries :=
  F.coeff_pTypicalProjectorCurve_of_forall_frobeniusCurve_eq_zero p hunit fun q hq hqp hqk ↦
    absurd (hgt q hq hqp) (Nat.not_lt.mpr hqk)

/-- Cartier's {lean}`p`-typicalization projector preserves the linear coefficient of every curve. -/
@[simp]
theorem coeff_one_pTypicalProjectorCurve (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (γ : F.Curve) :
    PowerSeries.coeff 1 (F.pTypicalProjectorCurve p hunit γ).toPowerSeries =
      PowerSeries.coeff 1 γ.toPowerSeries :=
  F.coeff_pTypicalProjectorCurve_of_forall_prime_gt p hunit (fun _ hq _ ↦ hq.one_lt) γ

/-- The degree-{lean}`k` coefficient of
{lean}`fun γ : F.Curve => F.pTypicalProjectorCurve p hunit γ` depends only on the coefficients of
$`\gamma` in degrees $`\le k`. -/
theorem coeff_pTypicalProjectorCurve_congr (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {k : ℕ} {γ₁ γ₂ : F.Curve}
    (h : ∀ i ≤ k, PowerSeries.coeff i γ₁.toPowerSeries = PowerSeries.coeff i γ₂.toPowerSeries) :
    PowerSeries.coeff k (F.pTypicalProjectorCurve p hunit γ₁).toPowerSeries =
      PowerSeries.coeff k (F.pTypicalProjectorCurve p hunit γ₂).toPowerSeries := by
  have hstage : ∀ N, ∀ i ≤ k,
      PowerSeries.coeff i (pTypicalProjectorStage F p hunit N γ₁).toPowerSeries =
        PowerSeries.coeff i (pTypicalProjectorStage F p hunit N γ₂).toPowerSeries := fun N ↦ by
    induction N with
    | zero => exact h
    | succ n ih =>
      intro i hi
      simp only [pTypicalProjectorStage]
      split_ifs with hn
      · exact F.coeff_cartierProjectorCurve_congr hn.1.ne_zero (hunit (n + 1) hn.1 hn.2)
          fun j hj ↦ ih j (hj.trans hi)
      · exact ih i hi
  rw [coeff_pTypicalProjectorCurve_eq_stage F p hunit le_rfl,
    coeff_pTypicalProjectorCurve_eq_stage F p hunit le_rfl]
  exact hstage k k le_rfl

/-- Base change along a ring homomorphism commutes with Cartier's {lean}`p`-typicalization
projector. -/
theorem map_pTypicalProjectorCurve (φ : R →+* S) (p : ℕ)
    (hR : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (γ : F.Curve) :
    Curve.map φ (F.pTypicalProjectorCurve p hR γ) =
      (F.map φ).pTypicalProjectorCurve p
        (fun q hq hqp ↦ by simpa only [map_natCast] using (hR q hq hqp).map φ)
        (Curve.map φ γ) := by
  ext k
  rw [Curve.toPowerSeries_map, PowerSeries.coeff_map,
    coeff_pTypicalProjectorCurve_eq_stage F p hR le_rfl,
    coeff_pTypicalProjectorCurve_eq_stage (F.map φ) p _ le_rfl,
    ← map_pTypicalProjectorStage F φ p hR _ k γ, Curve.toPowerSeries_map, PowerSeries.coeff_map]

/-- Formal-group homomorphisms commute with Cartier's {lean}`p`-typicalization projector. -/
theorem _root_.TauCeti.FormalGroupHom.mapCurve_pTypicalProjectorCurve
    {F G : FormalGroup R} [F.IsComm] [G.IsComm] (f : TauCeti.FormalGroupHom F G) (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (γ : F.Curve) :
    f.mapCurve (F.pTypicalProjectorCurve p hunit γ) =
      G.pTypicalProjectorCurve p hunit (f.mapCurve γ) := by
  ext k
  have hdvd : PowerSeries.X ^ (k + 1) ∣
      (F.pTypicalProjectorCurve p hunit γ).toPowerSeries -
        (pTypicalProjectorStage F p hunit k γ).toPowerSeries :=
    PowerSeries.X_pow_dvd_iff.mpr fun i hi ↦ by
      rw [map_sub, coeff_pTypicalProjectorCurve_eq_stage F p hunit (Nat.le_of_lt_succ hi),
        sub_self]
  have hsub := PowerSeries.X_pow_dvd_iff.mp
    (PowerSeries.X_pow_dvd_subst_sub_subst
      (F.pTypicalProjectorCurve p hunit γ).constantCoeff_toPowerSeries hdvd f.toPowerSeries)
    k (Nat.lt_succ_self k)
  have heq : PowerSeries.coeff k
      (PowerSeries.subst (F.pTypicalProjectorCurve p hunit γ).toPowerSeries f.toPowerSeries) =
      PowerSeries.coeff k
        (PowerSeries.subst (pTypicalProjectorStage F p hunit k γ).toPowerSeries f.toPowerSeries) :=
    sub_eq_zero.mp (by simpa only [map_sub] using hsub)
  rw [TauCeti.FormalGroupHom.toPowerSeries_mapCurve, heq,
    ← TauCeti.FormalGroupHom.toPowerSeries_mapCurve,
    mapCurve_pTypicalProjectorStage F f p hunit k γ,
    coeff_pTypicalProjectorCurve_eq_stage G p hunit le_rfl]

/-- Cartier's {lean}`p`-typicalization projector commutes with Cartier's homothety operator $`[r]`.
-/
theorem pTypicalProjectorCurve_homothetyCurve (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (r : R) (γ : F.Curve) :
    F.pTypicalProjectorCurve p hunit (F.homothetyCurve r γ) =
      F.homothetyCurve r (F.pTypicalProjectorCurve p hunit γ) := by
  ext k
  rw [coeff_pTypicalProjectorCurve_eq_stage F p hunit le_rfl,
    pTypicalProjectorStage_homothetyCurve, toPowerSeries_homothetyCurve,
    toPowerSeries_homothetyCurve, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    coeff_pTypicalProjectorCurve_eq_stage F p hunit le_rfl]

open scoped Classical in
/-- On the additive formal group law, Cartier's {lean}`p`-typicalization projector deletes precisely
the coefficients whose degrees are divisible by a prime $`q \ne p`. -/
theorem coeff_pTypicalProjectorCurve_𝔾ₐ (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (k : ℕ) (γ : (𝔾ₐ (R := R)).Curve) :
    PowerSeries.coeff k ((𝔾ₐ (R := R)).pTypicalProjectorCurve p hunit γ).toPowerSeries =
      if ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ k then 0 else PowerSeries.coeff k γ.toPowerSeries := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [((𝔾ₐ (R := R)).pTypicalProjectorCurve p hunit γ).coeff_zero_toPowerSeries,
      γ.coeff_zero_toPowerSeries, ite_self]
  · rw [coeff_pTypicalProjectorCurve_eq_stage (𝔾ₐ (R := R)) p hunit le_rfl,
      coeff_pTypicalProjectorStage_𝔾ₐ]
    exact if_congr ⟨fun ⟨q, _, hq, hqp, hqk⟩ ↦ ⟨q, hq, hqp, hqk⟩,
      fun ⟨q, hq, hqp, hqk⟩ ↦ ⟨q, Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hqk, hq, hqp, hqk⟩⟩
      rfl rfl

/-- On the additive formal group law, Cartier's {lean}`p`-typicalization projector deletes every
coefficient outside the degrees $`p^n`. -/
theorem coeff_pTypicalProjectorCurve_𝔾ₐ_eq_zero (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {k : ℕ} (hk : ∀ n, p ^ n ≠ k)
    (γ : (𝔾ₐ (R := R)).Curve) :
    PowerSeries.coeff k ((𝔾ₐ (R := R)).pTypicalProjectorCurve p hunit γ).toPowerSeries = 0 := by
  obtain ⟨q, hq, hqk, hqp⟩ := Nat.exists_prime_dvd_ne_of_forall_ne_pow fun n hkn ↦ hk n hkn.symm
  rw [coeff_pTypicalProjectorCurve_𝔾ₐ, ite_eq_left ⟨q, hq, hqp, hqk⟩]

/-- On the additive formal group law and for {lean}`p` prime, Cartier's {lean}`p`-typicalization
projector leaves every degree-$`p^n` coefficient unchanged. -/
@[simp]
theorem coeff_pTypicalProjectorCurve_𝔾ₐ_pow {p : ℕ} (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (n : ℕ) (γ : (𝔾ₐ (R := R)).Curve) :
    PowerSeries.coeff (p ^ n) ((𝔾ₐ (R := R)).pTypicalProjectorCurve p hunit γ).toPowerSeries =
      PowerSeries.coeff (p ^ n) γ.toPowerSeries := by
  refine (coeff_pTypicalProjectorCurve_𝔾ₐ p hunit (p ^ n) γ).trans (ite_eq_right ?_)
  rintro ⟨q, hq, hqp, hqk⟩
  exact hp.forall_prime_ne_not_dvd_iff_exists_pow_eq.mpr ⟨n, rfl⟩ q hq hqp hqk

/-- On the additive formal group law, Cartier's {lean}`p`-typicalization projector deletes every
coefficient whose degree is divisible by a prime $`q \ne p`. -/
theorem coeff_pTypicalProjectorCurve_𝔾ₐ_eq_zero_of_dvd (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {q k : ℕ} (hq : q.Prime) (hqp : q ≠ p)
    (hqk : q ∣ k) (γ : (𝔾ₐ (R := R)).Curve) :
    PowerSeries.coeff k ((𝔾ₐ (R := R)).pTypicalProjectorCurve p hunit γ).toPowerSeries = 0 := by
  rw [coeff_pTypicalProjectorCurve_𝔾ₐ, ite_eq_left ⟨q, hq, hqp, hqk⟩]

/-- On the additive formal group law, Cartier's {lean}`p`-typicalization projector preserves every
coefficient whose degree has no prime factor distinct from {lean}`p`. -/
theorem coeff_pTypicalProjectorCurve_𝔾ₐ_of_forall_not_dvd (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {k : ℕ}
    (hk : ∀ q : ℕ, q.Prime → q ≠ p → ¬ q ∣ k) (γ : (𝔾ₐ (R := R)).Curve) :
    PowerSeries.coeff k ((𝔾ₐ (R := R)).pTypicalProjectorCurve p hunit γ).toPowerSeries =
      PowerSeries.coeff k γ.toPowerSeries := by
  rw [coeff_pTypicalProjectorCurve_𝔾ₐ, ite_eq_right fun ⟨q, hq, hqp, hqk⟩ ↦ hk q hq hqp hqk]

/-- On the additive formal group law and for {lean}`p` prime, Cartier's {lean}`p`-typicalization
projector keeps precisely the coefficients in the degrees $`p^n` and deletes all others. -/
theorem coeff_pTypicalProjectorCurve_𝔾ₐ_of_prime {p : ℕ} (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (k : ℕ) (γ : (𝔾ₐ (R := R)).Curve) :
    PowerSeries.coeff k ((𝔾ₐ (R := R)).pTypicalProjectorCurve p hunit γ).toPowerSeries =
      if p ^ Nat.log p k = k then PowerSeries.coeff k γ.toPowerSeries else 0 := by
  split_ifs with hpow
  · exact coeff_pTypicalProjectorCurve_𝔾ₐ_of_forall_not_dvd p hunit
      (hp.forall_prime_ne_not_dvd_iff_exists_pow_eq.mpr ⟨Nat.log p k, hpow⟩) γ
  · exact coeff_pTypicalProjectorCurve_𝔾ₐ_eq_zero p hunit
      (fun n hn ↦ hpow (by rw [← hn, Nat.log_pow hp.one_lt])) γ

open scoped Classical in
/-- Over a $`\mathbb{Q}`-algebra, Cartier's {lean}`p`-typicalization projector acts on the formal
logarithm by deleting precisely the degrees divisible by a prime $`q \ne p`. -/
theorem coeff_subst_pTypicalProjectorCurve_log [Algebra ℚ R] (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (k : ℕ) (γ : F.Curve) :
    PowerSeries.coeff k (PowerSeries.subst
      (F.pTypicalProjectorCurve p hunit γ).toPowerSeries F.log) =
      if ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ k then 0
      else PowerSeries.coeff k (PowerSeries.subst γ.toPowerSeries F.log) := by
  have h := congrArg (fun δ : (𝔾ₐ (R := R)).Curve ↦ PowerSeries.coeff k δ.toPowerSeries)
    (F.logHom.mapCurve_pTypicalProjectorCurve p hunit γ)
  simpa only [TauCeti.FormalGroupHom.toPowerSeries_mapCurve, logHom_toPowerSeries,
    coeff_pTypicalProjectorCurve_𝔾ₐ] using h

/-- Over a $`\mathbb{Q}`-algebra and for {lean}`p` prime, Cartier's {lean}`p`-typicalization
projector acts on the formal logarithm by keeping precisely the $`p^n`-th degree terms. -/
theorem coeff_subst_pTypicalProjectorCurve_log_of_prime [Algebra ℚ R] {p : ℕ} (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (k : ℕ) (γ : F.Curve) :
    PowerSeries.coeff k (PowerSeries.subst
      (F.pTypicalProjectorCurve p hunit γ).toPowerSeries F.log) =
      if p ^ Nat.log p k = k then PowerSeries.coeff k (PowerSeries.subst γ.toPowerSeries F.log)
      else 0 := by
  rw [F.coeff_subst_pTypicalProjectorCurve_log p hunit k γ]
  by_cases hpow : p ^ Nat.log p k = k
  · have hno : ¬ ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ k := by
      rintro ⟨q, hq, hqp, hqk⟩
      exact hp.forall_prime_ne_not_dvd_iff_exists_pow_eq.mpr ⟨Nat.log p k, hpow⟩ q hq hqp hqk
    rw [ite_eq_right hno, ite_eq_left hpow]
  · have hex : ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ k := by
      by_contra hno
      push Not at hno
      obtain ⟨n, rfl⟩ := hp.forall_prime_ne_not_dvd_iff_exists_pow_eq.mp hno
      exact hpow (by rw [Nat.log_pow hp.one_lt])
    rw [ite_eq_left hex, ite_eq_right hpow]

/-- Over a $`\mathbb{Q}`-algebra and for {lean}`p` prime, Cartier's {lean}`p`-typicalization
projector leaves the $`p^n`-th logarithm coefficients unchanged. -/
@[simp]
theorem coeff_pow_subst_pTypicalProjectorCurve_log [Algebra ℚ R] {p : ℕ} (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (n : ℕ) (γ : F.Curve) :
    PowerSeries.coeff (p ^ n) (PowerSeries.subst
      (F.pTypicalProjectorCurve p hunit γ).toPowerSeries F.log) =
      PowerSeries.coeff (p ^ n) (PowerSeries.subst γ.toPowerSeries F.log) := by
  rw [F.coeff_subst_pTypicalProjectorCurve_log_of_prime hp hunit (p ^ n) γ,
    ite_eq_left (by rw [Nat.log_pow hp.one_lt])]

/-- Over a $`\mathbb{Q}`-algebra, the formal logarithm turns Cartier's {lean}`p`-typicalization
projector on {lean}`F` into Cartier's {lean}`p`-typicalization projector on {name}`𝔾ₐ`. -/
theorem subst_pTypicalProjectorCurve_log [Algebra ℚ R] (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (γ : F.Curve) :
    PowerSeries.subst (F.pTypicalProjectorCurve p hunit γ).toPowerSeries F.log =
      ((𝔾ₐ (R := R)).pTypicalProjectorCurve p hunit (F.logHom.mapCurve γ)).toPowerSeries := by
  simpa only [TauCeti.FormalGroupHom.toPowerSeries_mapCurve, logHom_toPowerSeries] using
    congrArg Curve.toPowerSeries (F.logHom.mapCurve_pTypicalProjectorCurve p hunit γ)

/-- Over a $`\mathbb{Q}`-algebra, Cartier's {lean}`p`-typicalization projector deletes from
$`\log_F(\gamma(T))` every degree divisible by a prime $`q \ne p`. -/
theorem coeff_subst_pTypicalProjectorCurve_log_eq_zero_of_dvd [Algebra ℚ R] (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {q k : ℕ} (hq : q.Prime) (hqp : q ≠ p)
    (hqk : q ∣ k) (γ : F.Curve) :
    PowerSeries.coeff k
      (PowerSeries.subst (F.pTypicalProjectorCurve p hunit γ).toPowerSeries F.log) = 0 := by
  rw [F.coeff_subst_pTypicalProjectorCurve_log p hunit k γ, ite_eq_left ⟨q, hq, hqp, hqk⟩]

/-- Over a $`\mathbb{Q}`-algebra, Cartier's {lean}`p`-typicalization projector preserves every
coefficient of $`\log_F(\gamma(T))` whose degree has no prime factor distinct from {lean}`p`. -/
theorem coeff_subst_pTypicalProjectorCurve_log_of_forall_not_dvd [Algebra ℚ R] (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {k : ℕ}
    (hk : ∀ q : ℕ, q.Prime → q ≠ p → ¬ q ∣ k) (γ : F.Curve) :
    PowerSeries.coeff k
      (PowerSeries.subst (F.pTypicalProjectorCurve p hunit γ).toPowerSeries F.log) =
      PowerSeries.coeff k (PowerSeries.subst γ.toPowerSeries F.log) := by
  rw [F.coeff_subst_pTypicalProjectorCurve_log p hunit k γ,
    ite_eq_right fun ⟨q, hq, hqp, hqk⟩ ↦ hk q hq hqp hqk]

/-- Every prime Frobenius operator $`f_q` with $`q \ne p` kills the image of Cartier's
{lean}`p`-typicalization projector. -/
@[simp]
theorem frobeniusCurve_pTypicalProjectorCurve (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {q : ℕ} (hq : q.Prime) (hqp : q ≠ p)
    (γ : F.Curve) :
    F.frobeniusCurve q hq.ne_zero (F.pTypicalProjectorCurve p hunit γ) = 0 :=
  Curve.eq_of_forall_ratAlgebra F γ {r : ℕ | r.Prime ∧ r ≠ p}
    (fun r hr ↦ hunit r hr.1 hr.2)
    (fun G _ h δ ↦ G.frobeniusCurve q hq.ne_zero
      (G.pTypicalProjectorCurve p (fun r hr hrp ↦ h r ⟨hr, hrp⟩) δ))
    (fun _ _ _ _ ↦ 0)
    (fun G _ _ δ ↦ by
      apply G.logIso.curveEquiv.injective
      ext k
      simp only [TauCeti.FormalGroupIso.curveEquiv_apply, logIso_toHom,
        TauCeti.FormalGroupHom.toPowerSeries_mapCurve, logHom_toPowerSeries, map_zero,
        Curve.toPowerSeries_zero, G.subst_frobeniusCurve_log q hq.ne_zero,
        PowerSeries.coeff_smul, PowerSeries.coeff_cartier, Nat.add_zero, smul_eq_mul,
        G.coeff_subst_pTypicalProjectorCurve_log p _ (q * k)]
      have hex : ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ r ∣ q * k := ⟨q, hq, hqp, ⟨k, rfl⟩⟩
      rw [ite_eq_left hex, mul_zero])
    (fun G _ _ _ φ δ ↦ by rw [G.map_frobeniusCurve, G.map_pTypicalProjectorCurve])
    (fun _ _ _ _ φ _ ↦ map_zero (Curve.map φ))
    (fun _ f δ ↦ by rw [f.mapCurve_frobeniusCurve, f.mapCurve_pTypicalProjectorCurve])
    (fun _ f _ ↦ map_zero f.mapCurve)

/-- The image of any curve under Cartier's {lean}`p`-typicalization projector is {lean}`p`-typical.
-/
@[simp]
theorem isPTypical_pTypicalProjectorCurve (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (γ : F.Curve) :
    (F.pTypicalProjectorCurve p hunit γ).IsPTypical p :=
  fun _ hq hqp ↦ F.frobeniusCurve_pTypicalProjectorCurve p hunit hq hqp γ

/-- Over a $`\mathbb{Q}`-algebra, Cartier's {lean}`p`-typicalization projector deletes every
formal-logarithm coefficient outside the degrees $`p^n`. -/
theorem coeff_subst_pTypicalProjectorCurve_log_eq_zero [Algebra ℚ R] (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {k : ℕ} (hk : ∀ n, p ^ n ≠ k)
    (γ : F.Curve) :
    PowerSeries.coeff k
      (PowerSeries.subst (F.pTypicalProjectorCurve p hunit γ).toPowerSeries F.log) = 0 :=
  (F.isPTypical_pTypicalProjectorCurve p hunit γ).coeff_subst_log_eq_zero hk

/-- Cartier's {lean}`p`-typicalization projector fixes every {lean}`p`-typical curve. -/
theorem pTypicalProjectorCurve_eq_self (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {γ : F.Curve} (hγ : γ.IsPTypical p) :
    F.pTypicalProjectorCurve p hunit γ = γ := by
  ext k
  exact F.coeff_pTypicalProjectorCurve_of_forall_frobeniusCurve_eq_zero p hunit
    fun q hq hqp _ ↦ hγ q hq hqp

/-- A curve is fixed by Cartier's {lean}`p`-typicalization projector if and only if it is
{lean}`p`-typical. -/
@[simp]
theorem pTypicalProjectorCurve_eq_self_iff (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (γ : F.Curve) :
    F.pTypicalProjectorCurve p hunit γ = γ ↔ γ.IsPTypical p :=
  ⟨fun h ↦ h ▸ F.isPTypical_pTypicalProjectorCurve p hunit γ,
    F.pTypicalProjectorCurve_eq_self p hunit⟩

/-- Cartier's {lean}`p`-typicalization projector is idempotent. -/
@[simp]
theorem pTypicalProjectorCurve_pTypicalProjectorCurve (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (γ : F.Curve) :
    F.pTypicalProjectorCurve p hunit (F.pTypicalProjectorCurve p hunit γ) =
      F.pTypicalProjectorCurve p hunit γ :=
  F.pTypicalProjectorCurve_eq_self p hunit (F.isPTypical_pTypicalProjectorCurve p hunit γ)

/-- Cartier's {lean}`p`-typicalization projector is an idempotent in the endomorphism ring of
curves. -/
@[simp]
theorem isIdempotentElem_pTypicalProjectorCurve (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    IsIdempotentElem (M := AddMonoid.End F.Curve) (F.pTypicalProjectorCurve p hunit) :=
  AddMonoidHom.ext (F.pTypicalProjectorCurve_pTypicalProjectorCurve p hunit)

/-- The image of Cartier's {lean}`p`-typicalization projector is precisely the subgroup of
{lean}`p`-typical curves. -/
@[simp]
theorem range_pTypicalProjectorCurve (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    (F.pTypicalProjectorCurve p hunit).range = F.pTypicalCurveSubgroup p := by
  ext γ
  simp only [AddMonoidHom.mem_range, mem_pTypicalCurveSubgroup]
  exact ⟨fun ⟨δ, hδ⟩ ↦ hδ ▸ F.isPTypical_pTypicalProjectorCurve p hunit δ,
    fun hγ ↦ ⟨γ, F.pTypicalProjectorCurve_eq_self p hunit hγ⟩⟩

/-- A curve {lean}`δ` is the {lean}`p`-typical projection of {lean}`γ` if and only if {lean}`δ` is
{lean}`p`-typical and $`\gamma - \delta` lies in the kernel of Cartier's {lean}`p`-typicalization
projector. -/
theorem pTypicalProjectorCurve_eq_iff (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {γ δ : F.Curve} :
    F.pTypicalProjectorCurve p hunit γ = δ ↔
      δ.IsPTypical p ∧ γ - δ ∈ (F.pTypicalProjectorCurve p hunit).ker := by
  rw [AddMonoidHom.mem_ker, map_sub]
  exact ⟨by rintro rfl; exact ⟨F.isPTypical_pTypicalProjectorCurve p hunit γ,
      by rw [F.pTypicalProjectorCurve_pTypicalProjectorCurve, sub_self]⟩,
    fun ⟨hδ, hker⟩ ↦ sub_eq_zero.mp (F.pTypicalProjectorCurve_eq_self p hunit hδ ▸ hker)⟩

/-- When every prime $`q \ne p` is invertible in {lean}`R`, every curve on {lean}`F` decomposes
uniquely as the sum of a {lean}`p`-typical curve and a curve in the kernel of Cartier's
{lean}`p`-typicalization projector. -/
noncomputable def pTypicalCurveEquiv (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    F.Curve ≃+ F.pTypicalCurveSubgroup p × (F.pTypicalProjectorCurve p hunit).ker where
  toFun γ :=
    (⟨F.pTypicalProjectorCurve p hunit γ,
        (F.mem_pTypicalCurveSubgroup p _).mpr (F.isPTypical_pTypicalProjectorCurve p hunit γ)⟩,
      ⟨γ - F.pTypicalProjectorCurve p hunit γ, by
        rw [AddMonoidHom.mem_ker, map_sub, pTypicalProjectorCurve_pTypicalProjectorCurve,
          sub_self]⟩)
  invFun δ := δ.fst.val + δ.snd.val
  left_inv γ := add_sub_cancel _ _
  right_inv := by
    rintro ⟨⟨δ₁, h₁⟩, ⟨δ₂, h₂⟩⟩
    rw [AddMonoidHom.mem_ker] at h₂
    have hproj : F.pTypicalProjectorCurve p hunit (δ₁ + δ₂) = δ₁ := by
      rw [map_add, F.pTypicalProjectorCurve_eq_self p hunit
        ((F.mem_pTypicalCurveSubgroup p _).mp h₁), h₂, _root_.add_zero]
    apply Prod.ext
    · exact Subtype.ext hproj
    · exact Subtype.ext (by dsimp only; rw [hproj, add_sub_cancel_left])
  map_add' γ₁ γ₂ := by
    apply Prod.ext
    · exact Subtype.ext (map_add _ γ₁ γ₂)
    · apply Subtype.ext
      simp only [Prod.snd_add, AddSubgroup.coe_add, map_add]
      abel

@[simp]
theorem coe_pTypicalCurveEquiv_fst (p : ℕ) (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R))
    (γ : F.Curve) :
    ((F.pTypicalCurveEquiv p hunit γ).fst : F.Curve) = F.pTypicalProjectorCurve p hunit γ :=
  (rfl)

@[simp]
theorem coe_pTypicalCurveEquiv_snd (p : ℕ) (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R))
    (γ : F.Curve) :
    ((F.pTypicalCurveEquiv p hunit γ).snd : F.Curve) = γ - F.pTypicalProjectorCurve p hunit γ :=
  (rfl)

theorem pTypicalCurveEquiv_symm_apply (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R))
    (δ : F.pTypicalCurveSubgroup p × (F.pTypicalProjectorCurve p hunit).ker) :
    (F.pTypicalCurveEquiv p hunit).symm δ = δ.fst.val + δ.snd.val :=
  (rfl)

/-- Cartier's {lean}`p`-typicalization projector kills $`V_n \gamma` whenever $`n \ne 0` is
divisible by a prime $`q \ne p`. -/
theorem pTypicalProjectorCurve_verschiebungCurve_of_dvd (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {q n : ℕ} (hq : q.Prime) (hqp : q ≠ p)
    (hqn : q ∣ n) (hn : n ≠ 0) (γ : F.Curve) :
    F.pTypicalProjectorCurve p hunit (F.verschiebungCurve n hn γ) = 0 :=
  Curve.eq_of_forall_ratAlgebra F γ {r : ℕ | r.Prime ∧ r ≠ p}
    (fun r hr ↦ hunit r hr.1 hr.2)
    (fun G _ h δ ↦ G.pTypicalProjectorCurve p (fun r hr hrp ↦ h r ⟨hr, hrp⟩)
      (G.verschiebungCurve n hn δ))
    (fun _ _ _ _ ↦ 0)
    (fun G _ _ δ ↦ by
      apply G.logIso.curveEquiv.injective
      ext k
      simp only [TauCeti.FormalGroupIso.curveEquiv_apply, logIso_toHom,
        TauCeti.FormalGroupHom.toPowerSeries_mapCurve, logHom_toPowerSeries, map_zero,
        Curve.toPowerSeries_zero]
      rw [G.coeff_subst_pTypicalProjectorCurve_log p _ k, G.subst_verschiebungCurve_log n hn,
        PowerSeries.coeff_expand]
      split_ifs with hex hdvd
      · rfl
      · exact (hex ⟨q, hq, hqp, hqn.trans hdvd⟩).elim
      · rfl)
    (fun G _ _ _ φ δ ↦ by rw [G.map_pTypicalProjectorCurve, G.map_verschiebungCurve])
    (fun _ _ _ _ φ _ ↦ map_zero (Curve.map φ))
    (fun _ f δ ↦ by rw [f.mapCurve_pTypicalProjectorCurve, f.mapCurve_verschiebungCurve])
    (fun _ f _ ↦ map_zero f.mapCurve)

/-- Cartier's {lean}`p`-typicalization projector kills $`V_q \gamma` for every prime $`q \ne p`. -/
@[simp]
theorem pTypicalProjectorCurve_verschiebungCurve (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {q : ℕ} (hq : q.Prime) (hqp : q ≠ p)
    (γ : F.Curve) :
    F.pTypicalProjectorCurve p hunit (F.verschiebungCurve q hq.ne_zero γ) = 0 :=
  F.pTypicalProjectorCurve_verschiebungCurve_of_dvd p hunit hq hqp dvd_rfl hq.ne_zero γ

/-- Cartier's {lean}`p`-typicalization projector kills $`V_n \gamma` for every nonzero {lean}`n`
that is not a power of {lean}`p`. -/
theorem pTypicalProjectorCurve_verschiebungCurve_eq_zero_of_forall_ne_pow (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {n : ℕ} (hn : n ≠ 0)
    (hpow : ∀ k, n ≠ p ^ k) (γ : F.Curve) :
    F.pTypicalProjectorCurve p hunit (F.verschiebungCurve n hn γ) = 0 := by
  obtain ⟨q, hq, hqn, hqp⟩ := Nat.exists_prime_dvd_ne_of_forall_ne_pow hpow
  exact F.pTypicalProjectorCurve_verschiebungCurve_of_dvd p hunit hq hqp hqn hn γ

/-- If a typical curve vanishes below a degree which is not a power of {lean}`p`, it
also vanishes in that degree, provided every other prime is invertible. -/
theorem Curve.IsPTypical.coeff_eq_zero_of_forall_lt {F : FormalGroup R} [F.IsComm]
    {p : ℕ} {γ : F.Curve} (hγ : γ.IsPTypical p)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {k : ℕ}
    (hpow : ∀ n, k ≠ p ^ n) (hzero : ∀ i < k, PowerSeries.coeff i γ.toPowerSeries = 0) :
    PowerSeries.coeff k γ.toPowerSeries = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact γ.coeff_zero_toPowerSeries
  have h := F.coeff_pTypicalProjectorCurve_congr p hunit (k := k)
    (γ₁ := γ) (γ₂ := F.monomialCurve k hk (PowerSeries.coeff k γ.toPowerSeries))
    (fun i hi ↦ by
      rcases hi.eq_or_lt with rfl | hi
      · simp
      · simp [hzero i hi, PowerSeries.coeff_X_pow, hi.ne])
  rw [F.pTypicalProjectorCurve_eq_self p hunit hγ,
    monomialCurve_eq_verschiebungCurve_homothetyCurve,
    F.pTypicalProjectorCurve_verschiebungCurve_eq_zero_of_forall_ne_pow p hunit hk hpow] at h
  simpa using h

/-- Cartier's {lean}`p`-typicalization projector commutes with every elementary Cartier projector.
-/
theorem cartierProjectorCurve_pTypicalProjectorCurve (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (n : ℕ) (hn : n ≠ 0)
    (hn_unit : IsUnit (n : R)) (γ : F.Curve) :
    F.cartierProjectorCurve n hn hn_unit (F.pTypicalProjectorCurve p hunit γ) =
      F.pTypicalProjectorCurve p hunit (F.cartierProjectorCurve n hn hn_unit γ) :=
  Curve.eq_of_forall_ratAlgebra F γ (insert n {r : ℕ | r.Prime ∧ r ≠ p})
    (by
      rintro m (rfl | ⟨hm, hmp⟩)
      · exact hn_unit
      · exact hunit m hm hmp)
    (fun G _ h δ ↦ G.cartierProjectorCurve n hn (h n (Set.mem_insert _ _))
      (G.pTypicalProjectorCurve p (fun r hr hrp ↦ h r (Set.mem_insert_of_mem _ ⟨hr, hrp⟩)) δ))
    (fun G _ h δ ↦ G.pTypicalProjectorCurve p
      (fun r hr hrp ↦ h r (Set.mem_insert_of_mem _ ⟨hr, hrp⟩))
      (G.cartierProjectorCurve n hn (h n (Set.mem_insert _ _)) δ))
    (fun G _ _ δ ↦ by
      apply G.logIso.curveEquiv.injective
      ext k
      simp only [TauCeti.FormalGroupIso.curveEquiv_apply, logIso_toHom,
        TauCeti.FormalGroupHom.toPowerSeries_mapCurve, logHom_toPowerSeries,
        G.coeff_subst_cartierProjectorCurve_log n hn, G.coeff_subst_pTypicalProjectorCurve_log]
      split_ifs <;> rfl)
    (fun G _ _ _ φ δ ↦ by rw [G.map_cartierProjectorCurve, G.map_pTypicalProjectorCurve])
    (fun G _ _ _ φ δ ↦ by rw [G.map_pTypicalProjectorCurve, G.map_cartierProjectorCurve])
    (fun _ f δ ↦ by rw [f.mapCurve_cartierProjectorCurve, f.mapCurve_pTypicalProjectorCurve])
    (fun _ f δ ↦ by rw [f.mapCurve_pTypicalProjectorCurve, f.mapCurve_cartierProjectorCurve])

/-- Every elementary Cartier projector $`1 - V_n [n]^{-1} f_n` whose index $`n \ne 0` is divisible
by a prime $`q \ne p` fixes the image of Cartier's {lean}`p`-typicalization projector. -/
theorem cartierProjectorCurve_pTypicalProjectorCurve_of_dvd (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {q n : ℕ} (hq : q.Prime) (hqp : q ≠ p)
    (hqn : q ∣ n) (hn : n ≠ 0) (hn_unit : IsUnit (n : R)) (γ : F.Curve) :
    F.cartierProjectorCurve n hn hn_unit (F.pTypicalProjectorCurve p hunit γ) =
      F.pTypicalProjectorCurve p hunit γ :=
  F.cartierProjectorCurve_eq_self n hn hn_unit
    ((F.isPTypical_pTypicalProjectorCurve p hunit γ).frobeniusCurve_eq_zero_of_dvd hq hqp hqn hn)

/-- For every prime $`q \ne p`, the elementary Cartier projector at {lean}`q` fixes the image of
Cartier's {lean}`p`-typicalization projector. -/
@[simp]
theorem cartierProjectorCurve_pTypicalProjectorCurve_of_prime (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {q : ℕ} (hq : q.Prime) (hqp : q ≠ p)
    (hq_unit : IsUnit (q : R)) (γ : F.Curve) :
    F.cartierProjectorCurve q hq.ne_zero hq_unit (F.pTypicalProjectorCurve p hunit γ) =
      F.pTypicalProjectorCurve p hunit γ :=
  F.cartierProjectorCurve_pTypicalProjectorCurve_of_dvd p hunit hq hqp dvd_rfl hq.ne_zero
    hq_unit γ

/-- Cartier's {lean}`p`-typicalization projector absorbs every precomposed elementary Cartier
projector whose index $`n \ne 0` is divisible by a prime $`q \ne p`. -/
theorem pTypicalProjectorCurve_cartierProjectorCurve_of_dvd (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {q n : ℕ} (hq : q.Prime) (hqp : q ≠ p)
    (hqn : q ∣ n) (hn : n ≠ 0) (hn_unit : IsUnit (n : R)) (γ : F.Curve) :
    F.pTypicalProjectorCurve p hunit (F.cartierProjectorCurve n hn hn_unit γ) =
      F.pTypicalProjectorCurve p hunit γ := by
  rw [cartierProjectorCurve_apply, map_sub,
    F.pTypicalProjectorCurve_verschiebungCurve_of_dvd p hunit hq hqp hqn hn, sub_zero]

/-- For every prime $`q \ne p`, Cartier's {lean}`p`-typicalization projector absorbs the precomposed
elementary Cartier projector at {lean}`q`. -/
@[simp]
theorem pTypicalProjectorCurve_cartierProjectorCurve_of_prime (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {q : ℕ} (hq : q.Prime) (hqp : q ≠ p)
    (hq_unit : IsUnit (q : R)) (γ : F.Curve) :
    F.pTypicalProjectorCurve p hunit (F.cartierProjectorCurve q hq.ne_zero hq_unit γ) =
      F.pTypicalProjectorCurve p hunit γ :=
  F.pTypicalProjectorCurve_cartierProjectorCurve_of_dvd p hunit hq hqp dvd_rfl hq.ne_zero
    hq_unit γ

/-- Frobenius $`f_m` commutes with Cartier's {lean}`p`-typicalization projector whenever $`m \ne 0`
is coprime to every prime $`q \ne p`. -/
theorem frobeniusCurve_pTypicalProjectorCurve_of_forall_coprime (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {m : ℕ} (hm : m ≠ 0)
    (hcop : ∀ q : ℕ, q.Prime → q ≠ p → q.Coprime m) (γ : F.Curve) :
    F.frobeniusCurve m hm (F.pTypicalProjectorCurve p hunit γ) =
      F.pTypicalProjectorCurve p hunit (F.frobeniusCurve m hm γ) :=
  Curve.eq_of_forall_ratAlgebra F γ {q : ℕ | q.Prime ∧ q ≠ p}
    (fun q hq ↦ hunit q hq.1 hq.2)
    (fun G _ h δ ↦ G.frobeniusCurve m hm
      (G.pTypicalProjectorCurve p (fun q hq hqp ↦ h q ⟨hq, hqp⟩) δ))
    (fun G _ h δ ↦ G.pTypicalProjectorCurve p (fun q hq hqp ↦ h q ⟨hq, hqp⟩)
      (G.frobeniusCurve m hm δ))
    (fun G _ _ δ ↦ by
      classical
      apply G.logIso.curveEquiv.injective
      ext k
      simp only [TauCeti.FormalGroupIso.curveEquiv_apply, logIso_toHom,
        TauCeti.FormalGroupHom.toPowerSeries_mapCurve, logHom_toPowerSeries,
        G.subst_frobeniusCurve_log, G.coeff_subst_pTypicalProjectorCurve_log,
        PowerSeries.coeff_smul, PowerSeries.coeff_cartier, Nat.add_zero, smul_eq_mul]
      have hiff : (∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ m * k) ↔
          ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ k :=
        exists_congr fun q ↦ and_congr_right fun hq ↦ and_congr_right fun hqp ↦
          (hcop q hq hqp).dvd_mul_left
      rw [if_congr hiff rfl rfl]
      split_ifs <;> simp)
    (fun G _ _ _ φ δ ↦ by rw [G.map_frobeniusCurve, G.map_pTypicalProjectorCurve])
    (fun G _ _ _ φ δ ↦ by rw [G.map_pTypicalProjectorCurve, G.map_frobeniusCurve])
    (fun _ f δ ↦ by rw [f.mapCurve_frobeniusCurve, f.mapCurve_pTypicalProjectorCurve])
    (fun _ f δ ↦ by rw [f.mapCurve_pTypicalProjectorCurve, f.mapCurve_frobeniusCurve])

/-- When {lean}`p` is prime, Frobenius $`f_{p^r}` of any {lean}`p`-power index commutes with
Cartier's {lean}`p`-typicalization projector. -/
theorem frobeniusCurve_pow_pTypicalProjectorCurve {p : ℕ} (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (r : ℕ) (γ : F.Curve) :
    F.frobeniusCurve (p ^ r) (pow_ne_zero r hp.ne_zero) (F.pTypicalProjectorCurve p hunit γ) =
      F.pTypicalProjectorCurve p hunit (F.frobeniusCurve (p ^ r) (pow_ne_zero r hp.ne_zero) γ) :=
  F.frobeniusCurve_pTypicalProjectorCurve_of_forall_coprime p hunit (pow_ne_zero r hp.ne_zero)
    (fun _ hq hqp ↦ ((Nat.coprime_primes hq hp).mpr hqp).pow_right r) γ

/-- Verschiebung $`V_m` commutes with Cartier's {lean}`p`-typicalization projector whenever
$`m \ne 0` is coprime to every prime $`q \ne p`. -/
theorem pTypicalProjectorCurve_verschiebungCurve_of_forall_coprime (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {m : ℕ} (hm : m ≠ 0)
    (hcop : ∀ q : ℕ, q.Prime → q ≠ p → q.Coprime m) (γ : F.Curve) :
    F.pTypicalProjectorCurve p hunit (F.verschiebungCurve m hm γ) =
      F.verschiebungCurve m hm (F.pTypicalProjectorCurve p hunit γ) := by
  ext k
  rw [coeff_pTypicalProjectorCurve_eq_stage F p hunit le_rfl,
    pTypicalProjectorStage_verschiebungCurve_of_forall_coprime F p hunit hm hcop,
    toPowerSeries_verschiebungCurve, toPowerSeries_verschiebungCurve, PowerSeries.coeff_expand,
    PowerSeries.coeff_expand]
  split_ifs
  · exact (coeff_pTypicalProjectorCurve_eq_stage F p hunit (Nat.div_le_self k m) γ).symm
  · rfl

/-- When {lean}`p` is prime, Verschiebung $`V_{p^r}` of any {lean}`p`-power index commutes with
Cartier's {lean}`p`-typicalization projector. -/
theorem pTypicalProjectorCurve_verschiebungCurve_pow {p : ℕ} (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (r : ℕ) (γ : F.Curve) :
    F.pTypicalProjectorCurve p hunit (F.verschiebungCurve (p ^ r) (pow_ne_zero r hp.ne_zero) γ) =
      F.verschiebungCurve (p ^ r) (pow_ne_zero r hp.ne_zero)
        (F.pTypicalProjectorCurve p hunit γ) :=
  F.pTypicalProjectorCurve_verschiebungCurve_of_forall_coprime p hunit (pow_ne_zero r hp.ne_zero)
    (fun _ hq hqp ↦ ((Nat.coprime_primes hq hp).mpr hqp).pow_right r) γ

end Projector

end FormalGroup
