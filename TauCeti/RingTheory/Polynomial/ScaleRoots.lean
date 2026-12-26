/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.ScaleRoots

import TauCeti.Algebra.Polynomial.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# Root scaling of finite products, derivatives and separability

Scaling roots commutes with finite products over a commutative semiring without zero
divisors, and with finite products of monic polynomials over any commutative semiring.
This transports factorizations into linear factors through integral normalization.
Over any semiring, scaling the roots by $`s` also multiplies the subleading coefficient by $`s`
on the right, so it preserves the vanishing of that coefficient; over any ring, subtracting two
same-degree polynomials after scaling roots by $`s` multiplies each difference coefficient by
$`s^{n - i}` ({forward}`Polynomial.coeff_scaleRoots_sub_scaleRoots`).

The derivative of $`\operatorname{scaleRoots}(p, s)` is
$`\operatorname{scaleRoots}(\operatorname{derivative}(p), s)` up to the factor
$`s^{\operatorname{natDegree}(p) - 1 - \operatorname{natDegree}(p')}`, so scaling the roots by a
unit preserves separability. This is how a separable polynomial over a valued field is given
integral coefficients without losing separability. Over a commutative semiring without zero
divisors, scaling the roots by a unit defines a multiplicative automorphism
{forward}`Polynomial.scaleRootsMulEquiv` of $`R[X]`, and hence preserves irreducibility
({forward}`Irreducible.scaleRoots`).

For an algebra $`K` over $`F` that is a domain, scaling the roots of $`p : F[X]` by $`u` multiplies
the roots of $`p` in $`K` by $`\operatorname{algebraMap}(F, K, u)` when that is a unit, even if
$`\operatorname{algebraMap}(F, K)` is not injective ({forward}`Polynomial.aroots_scaleRoots`). So
for a monoid homomorphism $`\varphi` from $`K` to $`L` and
$`c := \varphi(\operatorname{algebraMap}(F, K, u))`, substituting $`C(c) \cdot X` into the product
of the linear factors $`X - C(\varphi(x))` over the roots $`x` of $`\operatorname{scaleRoots}(p, u)`
gives $`C (c^n)` times the product of the linear factors over the roots of $`p`, where $`n` is the
number of roots of $`p` in $`K` counted with multiplicity
({forward}`Polynomial.multiset_prod_X_sub_C_aroots_scaleRoots_comp`). The latter product therefore
divides the former
({forward}`Polynomial.multiset_prod_X_sub_C_aroots_dvd_multiset_prod_X_sub_C_aroots_scaleRoots_comp`).
These three declarations are adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file
[src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean][AttachedRepresentations],
porting the approach of @weiwensangsang in [Tau Ceti PR
#47705](https://github.com/TauCetiProject/TauCeti/pull/47705).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[AttachedRepresentations]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean
-/

public section

namespace Polynomial

variable {R ι : Type*}

/-- Scaling the roots by {lean}`s` multiplies the subleading coefficient by {lean}`s`. -/
@[simp]
theorem nextCoeff_scaleRoots [Semiring R] (p : R[X]) (s : R) :
    (p.scaleRoots s).nextCoeff = p.nextCoeff * s := by
  rcases Nat.eq_zero_or_pos p.natDegree with h | h
  · simp [nextCoeff, h]
  · simp [nextCoeff_of_natDegree_pos, h, Nat.sub_sub_self h]

/-- For polynomials of the same degree {lean}`n`, subtracting after scaling roots multiplies each
difference coefficient by $`s^{n - i}`. -/
theorem coeff_scaleRoots_sub_scaleRoots [Ring R] {p q : R[X]} {n : ℕ}
    (hp : p.natDegree = n) (hq : q.natDegree = n) (s : R) (i : ℕ) :
    (p.scaleRoots s - q.scaleRoots s).coeff i = (p - q).coeff i * s ^ (n - i) := by
  rw [coeff_sub, coeff_scaleRoots, coeff_scaleRoots, hp, hq, coeff_sub, sub_mul]

variable [CommSemiring R]

/-- Scaling roots commutes with a finite product of monic polynomials, even when the
coefficient semiring has zero divisors. -/
theorem prod_scaleRoots_of_monic (s : Finset ι) (f : ι → R[X]) (a : R)
    (hf : ∀ i ∈ s, (f i).Monic) :
    (∏ i ∈ s, f i).scaleRoots a = ∏ i ∈ s, (f i).scaleRoots a := by
  classical
  nontriviality R
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.prod_insert hi, mul_scaleRoots', ih hf.2, Finset.prod_insert hi]
    simp [hf.1.leadingCoeff, (monic_prod_of_monic s f hf.2).leadingCoeff]

/-- Scaling all roots of a finite product scales the roots of every factor. -/
@[simp]
theorem prod_scaleRoots [NoZeroDivisors R] (s : Finset ι) (f : ι → R[X]) (a : R) :
    (∏ i ∈ s, f i).scaleRoots a = ∏ i ∈ s, (f i).scaleRoots a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, mul_scaleRoots_of_noZeroDivisors, ih]

/-- A ring map {lean}`φ` that preserves the degree of {lean}`p` sends the evaluation of
{lean}`p.scaleRoots b` at {lean}`a` to the evaluation of {lean}`(p.map φ).scaleRoots (φ b)` at
{lean}`φ a`. -/
theorem map_eval_scaleRoots {S T : Type*} [Semiring S] [Semiring T]
    (φ : S →+* T) {p : S[X]} (hp : (p.map φ).natDegree = p.natDegree) (a b : S) :
    φ ((p.scaleRoots b).eval a) = ((p.map φ).scaleRoots (φ b)).eval (φ a) := by
  have hmap : (p.scaleRoots b).map φ = (p.map φ).scaleRoots (φ b) := by
    ext n
    simp [hp]
  rw [← hmap, eval_map, eval₂_at_apply]

/-- *The derivative of a root scaling.* Scaling the roots of {lean}`p` by {lean}`s` and
differentiating agrees with scaling the roots of $`p'` by {lean}`s`, up to the factor
$`s^{d - 1 - d'}` accounting for the drop from $`d = \operatorname{natDegree}(p)` to
$`d' = \operatorname{natDegree}(p')`. -/
theorem derivative_scaleRoots (p : R[X]) (s : R) :
    derivative (p.scaleRoots s) =
      C (s ^ (p.natDegree - 1 - (derivative p).natDegree)) * (derivative p).scaleRoots s := by
  ext i
  rw [coeff_derivative, coeff_C_mul, coeff_scaleRoots, coeff_scaleRoots, coeff_derivative]
  rcases le_or_gt i (derivative p).natDegree with hi | hi
  · -- the exponents agree, as `i ≤ natDegree p' ≤ natDegree p - 1`
    have hd := natDegree_derivative_le p
    rw [show p.natDegree - (i + 1) = p.natDegree - 1 - (derivative p).natDegree +
      ((derivative p).natDegree - i) by omega, pow_add]
    ring
  · -- both coefficients vanish above the degree of `p'`
    have h0 : p.coeff (i + 1) * (i + 1 : R) = 0 := by
      rw [← coeff_derivative]
      exact coeff_eq_zero_of_natDegree_lt hi
    rw [mul_right_comm, h0]
    simp

/-- *Scaling the roots by a unit preserves separability.* -/
theorem Separable.scaleRoots {p : R[X]} (hp : p.Separable) {s : R} (hs : IsUnit s) :
    (p.scaleRoots s).Separable := by
  rw [Separable, derivative_scaleRoots, isCoprime_mul_unit_left_right (isUnit_C.mpr (hs.pow _))]
  exact isCoprime_scaleRoots _ _ s hs hp

/-- Scaling the roots of polynomials over a commutative semiring without zero divisors by a unit
$`a : R^x` is a multiplicative automorphism of $`R[X]`. -/
noncomputable def scaleRootsMulEquiv [NoZeroDivisors R] (a : Rˣ) : R[X] ≃* R[X] where
  toFun p := p.scaleRoots (a : R)
  invFun p := p.scaleRoots (a⁻¹ : Rˣ)
  left_inv p := by simp [← scaleRoots_mul]
  right_inv p := by simp [← scaleRoots_mul]
  map_mul' p q := mul_scaleRoots_of_noZeroDivisors p q a

@[simp]
theorem scaleRootsMulEquiv_apply [NoZeroDivisors R] (a : Rˣ) (p : R[X]) :
    scaleRootsMulEquiv a p = p.scaleRoots (a : R) := by rfl

@[simp]
theorem scaleRootsMulEquiv_symm_apply [NoZeroDivisors R] (a : Rˣ) (p : R[X]) :
    (scaleRootsMulEquiv a).symm p = p.scaleRoots (a⁻¹ : Rˣ) := by rfl

/-- *Scaling the roots by a unit preserves irreducibility.* -/
theorem _root_.Irreducible.scaleRoots [NoZeroDivisors R] {p : R[X]} (hp : Irreducible p)
    {s : R} (hs : IsUnit s) : Irreducible (p.scaleRoots s) := by
  obtain ⟨a, rfl⟩ := hs
  exact hp.map (scaleRootsMulEquiv a)

/-- When {lean}`algebraMap F K u` is a unit of {lean}`K`, scaling the roots of {lean}`p` by
{lean}`u` multiplies every root of {lean}`p` in {lean}`K` by {lean}`algebraMap F K u`, even when
{lean}`algebraMap F K` is not injective. -/
theorem aroots_scaleRoots {F K : Type*} [CommRing F] [CommRing K] [IsDomain K] [Algebra F K]
    (p : F[X]) {u : F} (hu : IsUnit (algebraMap F K u)) :
    (p.scaleRoots u).aroots K = (p.aroots K).map fun x ↦ algebraMap F K u * x := by
  obtain ⟨q, hq⟩ : ∃ q, p.map (algebraMap F K) = q := ⟨_, rfl⟩
  have hdeg : q.natDegree ≤ p.natDegree := hq ▸ natDegree_map_le
  have hmap : (p.scaleRoots u).map (algebraMap F K) =
      C (algebraMap F K u ^ (p.natDegree - q.natDegree)) * q.scaleRoots (algebraMap F K u) := by
    ext i
    have hc : q.coeff i = algebraMap F K (p.coeff i) := by rw [← hq, coeff_map]
    rw [coeff_map, coeff_scaleRoots, coeff_C_mul, coeff_scaleRoots, hc, map_mul, map_pow]
    by_cases hi : i ≤ q.natDegree
    · rw [show p.natDegree - i = (p.natDegree - q.natDegree) + (q.natDegree - i) by omega, pow_add]
      ring
    · simp [← hc, coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
  rw [aroots, aroots, hmap, roots_C_mul _ (hu.pow _).ne_zero, roots_scaleRoots _ hu, ← hq]

/-- When {lean}`algebraMap F K u` is a unit of {lean}`K`, substituting
{lean}`C (φ (algebraMap F K u)) * X` into the linear-factor product over
{lean}`(p.scaleRoots u).aroots K` pulls out {lean}`C (φ (algebraMap F K u) ^ (p.aroots K).card)`
times the linear-factor product over {lean}`p.aroots K`. -/
theorem multiset_prod_X_sub_C_aroots_scaleRoots_comp {F K L : Type*} [CommRing F] [CommRing K]
    [IsDomain K] [Algebra F K] [CommRing L] (φ : K →* L) (p : F[X]) {u : F}
    (hu : IsUnit (algebraMap F K u)) :
    (((p.scaleRoots u).aroots K).map fun x ↦ X - C (φ x)).prod.comp
        (C (φ (algebraMap F K u)) * X) =
      C (φ (algebraMap F K u) ^ (p.aroots K).card) *
        ((p.aroots K).map fun x ↦ X - C (φ x)).prod := by
  simpa [aroots_scaleRoots p hu, Multiset.map_map, Function.comp_def] using
    multiset_prod_X_sub_C_map_mul_comp ((p.aroots K).map φ) (φ (algebraMap F K u))

/-- When {lean}`algebraMap F K u` is a unit of {lean}`K`, the linear-factor product over
{lean}`p.aroots K` divides the linear-factor product over {lean}`(p.scaleRoots u).aroots K`
evaluated at {lean}`C (φ (algebraMap F K u)) * X`. -/
theorem multiset_prod_X_sub_C_aroots_dvd_multiset_prod_X_sub_C_aroots_scaleRoots_comp
    {F K L : Type*} [CommRing F] [CommRing K] [IsDomain K] [Algebra F K] [CommRing L]
    (φ : K →* L) (p : F[X]) {u : F}
    (hu : IsUnit (algebraMap F K u)) :
    ((p.aroots K).map fun x ↦ X - C (φ x)).prod ∣
      (((p.scaleRoots u).aroots K).map fun x ↦ X - C (φ x)).prod.comp
        (C (φ (algebraMap F K u)) * X) :=
  multiset_prod_X_sub_C_aroots_scaleRoots_comp φ p hu ▸ dvd_mul_left _ _

end Polynomial
