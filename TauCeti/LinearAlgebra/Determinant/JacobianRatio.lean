/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Charpoly.Projective
import scripts.DocRoles

set_option doc.verso true

/-!
# Jacobian ratios of two maps whose differentials differ by an endomorphism

Let $`T` and $`V` be vector spaces of the same finite dimension over a field $`k`, let $`c`, a
$`k`-linear map from $`T` to $`V`, be injective and let $`A` be an endomorphism of $`T`. Put
$`u = c \circ A`. In the holomorphic Lefschetz fixed point formula, $`c` and $`u` are the
differentials of two maps at a coincidence, and the local terms there are read from the determinant
of the map $`N` with $`N \circ (u - c) = t \cdot u - c`, the _Jacobian ratio_
$`\det(1 - t(A)) / \det(1 - A)`. This file proves the linear algebra behind that: if
$`\det (1 - A) \ne 0`, then $`u - c` is injective, such an $`N` exists and is unique, and its
determinant is $`\det(1 - t(A)) / \det(1 - A)`. If $`P` is a polynomial with
$`P(s) = P(0) \cdot \det(1 - s(A))` for all $`s` and $`P (1) \ne 0`, the ratio is $`P(t) / P(1)`;
over an infinite field such a $`P` is $`P(0)` times the reversed characteristic polynomial
{name}`LinearMap.projectiveCharpolyRev` $`A = \det(1 - X A)`, so the coefficients of $`P / P(1)` are
those of $`\det(1 - X(A)) / \det(1 - A)`.

## Main results

* {forward}`LinearMap.det_mul_det_one_sub_eq_det_one_sub_smul`: for an $`R`-linear equivalence
  $`e` from $`T` to $`V` over a commutative ring $`R`, if
  $`N \circ (e \circ A - e) = t \cdot (e \circ A) - e`, then
  $`\det N \cdot \det (1 - A) = \det (1 - t \cdot A)`.
* {forward}`LinearMap.injective_comp_sub`: if $`c` is injective, $`T` is finite-dimensional and
  $`\det (1 - A) \ne 0`, then $`c \circ A - c` is injective.
* {forward}`LinearMap.existsUnique_comp_comp_sub_eq`: if moreover $`V` is finite-dimensional of the
  same dimension, every $`k`-linear map $`g` from $`T` to $`V` is $`N \circ (c \circ A - c)` for a
  unique endomorphism $`N` of $`V`.
* {forward}`LinearMap.det_eq_eval_div_eval_one`: if $`c` is injective,
  $`\operatorname{finrank}(k, T) = \operatorname{finrank}(k, V)`,
  $`P(s) = P(0) \cdot \det(1 - s \cdot A)` for all $`s`, $`P (1) \ne 0` and
  $`N \circ (c \circ A - c) = t \cdot (c \circ A) - c`, then $`\det N = P(t) / P(1)`.
* {forward}`Polynomial.eq_C_eval_zero_mul_projectiveCharpolyRev`,
  {forward}`Polynomial.coeff_div_eval_one_eq_coeff_projectiveCharpolyRev_div`: over an infinite
  domain (for a finite free module) such a $`P` is $`C(P(0)) \cdot \det(1 - X(A))`, and over an
  infinite field $`\operatorname{coeff}(P, h) / P(1)` is
  $`\operatorname{coeff}(\det(1 - X A), h) / \det(1 - A)` when $`P (1) \ne 0`.

## References

* M. F. Atiyah and R. Bott, *A Lefschetz fixed point formula for elliptic complexes. II.
  Applications*, Ann. of Math. *88* (1968), 451–491.
* SGA 5, Exposé III, 6.12.
* Compare the source's Jacobian-ratio evaluation lemma for tangent polynomials and the source's
  lemma constIfCoincident for tangent polynomials (the file Lib/Cohomology/Hodge/FixedPointFormula,
  in the folder grh of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public section

open Function Module Polynomial

namespace LinearMap

/-- *The Jacobian ratio is $`\det(1 - t(A)) / \det(1 - A)`*, in multiplied-out form: for a linear
equivalence {lean}`e : T ≃ₗ[R] V` over a commutative ring, if
$`N \circ (e \circ A - e) = t \cdot (e \circ A) - e`, then
$`\det N \cdot \det (1 - A) = \det (1 - t \cdot A)`. -/
theorem det_mul_det_one_sub_eq_det_one_sub_smul {R T V : Type*} [CommRing R] [AddCommGroup T]
    [Module R T] [AddCommGroup V] [Module R V] (e : T ≃ₗ[R] V) {A : Module.End R T} {t : R}
    {N : Module.End R V}
    (hN : N ∘ₗ (e.toLinearMap ∘ₗ A - e.toLinearMap) = t • (e.toLinearMap ∘ₗ A) - e.toLinearMap) :
    N.det * (1 - A).det = (1 - t • A).det := by
  rw [← det_conj N e.symm, ← det_comp, LinearEquiv.symm_symm]
  congr 1
  calc _ = e.symm.toLinearMap ∘ₗ (-(N ∘ₗ (e.toLinearMap ∘ₗ A - e.toLinearMap))) := by
        ext; simp
    _ = 1 - t • A := by rw [hN]; ext; simp

variable {k T V : Type*} [Field k] [AddCommGroup T] [Module k T] [AddCommGroup V] [Module k V]

/-- If {lean}`c` is injective, {lean}`T` is finite-dimensional and $`\det (1 - A) \ne 0`, then
{lean}`c ∘ₗ A - c` is injective. -/
theorem injective_comp_sub [FiniteDimensional k T] {c : T →ₗ[k] V} (hc : Injective c)
    {A : Module.End k T} (hA : (1 - A).det ≠ 0) : Injective (c ∘ₗ A - c) := by
  have hu : IsUnit (A - 1) := by
    simpa using ((isUnit_iff_isUnit_det (1 - A)).2 hA.isUnit).neg
  have hcA : c ∘ₗ A - c = c ∘ₗ (A - 1) := by
    rw [comp_sub, Module.End.one_eq_id, comp_id]
  rw [hcA]
  exact hc.comp (ker_eq_bot.1 ((isUnit_iff_ker_eq_bot _).1 hu))

/-- If {lean}`c : T →ₗ[k] V` is injective, {lean}`T` and {lean}`V` are finite-dimensional of the
same dimension and $`\det (1 - A) \ne 0`, then every {lean}`g : T →ₗ[k] V` is
$`N \circ (c \circ A - c)` for a unique endomorphism $`N` of {lean}`V`. The Jacobian ratio is the
determinant of $`N` for $`g = t \cdot (c \circ A) - c`. -/
theorem existsUnique_comp_comp_sub_eq [FiniteDimensional k V] {c : T →ₗ[k] V}
    (hc : Injective c) (hdim : finrank k T = finrank k V) {A : Module.End k T}
    (hA : (1 - A).det ≠ 0) (g : T →ₗ[k] V) : ∃! N : Module.End k V, N ∘ₗ (c ∘ₗ A - c) = g := by
  have : FiniteDimensional k T := .of_injective c hc
  let e := (c ∘ₗ A - c).linearEquivOfInjective (injective_comp_sub hc hA) hdim
  have he : e.toLinearMap = c ∘ₗ A - c := LinearMap.ext (linearEquivOfInjective_apply _ hdim)
  rw [← he]
  exact ⟨g ∘ₗ e.symm.toLinearMap, (e.eq_comp_toLinearMap_symm _ _).1 rfl,
    fun N hN ↦ (e.eq_comp_toLinearMap_symm _ _).2 hN⟩

/-- *Jacobian ratio of a tangent polynomial.* Let {lean}`c : T →ₗ[k] V` be injective with
{lean}`finrank k T = finrank k V`, let {lean}`P` be a polynomial with
$`P(s) = P(0) \cdot \det(1 - s \cdot A)` for all $`s` and $`P (1) \ne 0`. If
{lean}`N ∘ₗ (c ∘ₗ A - c) = t • (c ∘ₗ A) - c`, then $`\det N = P(t) / P(1)`. No finiteness is
assumed: if {lean}`finrank k V = 0`, both sides are $`1`. -/
theorem det_eq_eval_div_eval_one {c : T →ₗ[k] V} (hc : Injective c)
    (hdim : finrank k T = finrank k V) {A : Module.End k T} {P : k[X]}
    (hP : ∀ s, P.eval s = P.eval 0 * (1 - s • A).det) (hP1 : P.eval 1 ≠ 0) {t : k}
    {N : Module.End k V} (hN : N ∘ₗ (c ∘ₗ A - c) = t • (c ∘ₗ A) - c) :
    N.det = P.eval t / P.eval 1 := by
  rw [eq_div_iff hP1, hP 1, hP t, one_smul]
  rcases (finrank k V).eq_zero_or_pos with h0 | hpos
  · simp [det_eq_one_of_finrank_eq_zero h0, det_eq_one_of_finrank_eq_zero (hdim.trans h0)]
  have : FiniteDimensional k V := Module.finite_of_finrank_pos hpos
  have : FiniteDimensional k T := .of_injective c hc
  let e := c.linearEquivOfInjective hc hdim
  have he : e.toLinearMap = c := LinearMap.ext (linearEquivOfInjective_apply hc hdim)
  rw [← he] at hN
  rw [← det_mul_det_one_sub_eq_det_one_sub_smul e hN]
  ring

end LinearMap

namespace Polynomial

/-- Over an infinite domain {lean}`R`, for an endomorphism {lean}`A` of a finite free
{lean}`R`-module, a polynomial {lean}`P` with $`P(s) = P(0) \cdot \det(1 - s \cdot A)` for all $`s`
is $`P(0)` times the reversed characteristic polynomial $`\det(1 - X(A))` of {lean}`A`. -/
theorem eq_C_eval_zero_mul_projectiveCharpolyRev {R M : Type*} [CommRing R] [IsDomain R]
    [Infinite R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {A : Module.End R M} {P : R[X]} (hP : ∀ s, P.eval s = P.eval 0 * (1 - s • A).det) :
    P = C (P.eval 0) * A.projectiveCharpolyRev := by
  refine funext fun s ↦ ?_
  rw [eval_mul, eval_C, LinearMap.eval_projectiveCharpolyRev, LinearMap.projectiveDet_eq_det,
    hP s]

variable {k T : Type*} [Field k] [Infinite k] [AddCommGroup T] [Module k T]
  [FiniteDimensional k T] {A : Module.End k T} {P : k[X]}

/-- Over an infinite field, if $`P(s) = P(0) \cdot \det(1 - s \cdot A)` for all $`s` and
$`P (1) \ne 0`, the coefficient of $`X^h` in $`P / P(1)` is that of $`\det(1 - X(A)) / \det(1 - A)`.
-/
theorem coeff_div_eval_one_eq_coeff_projectiveCharpolyRev_div
    (hP : ∀ s, P.eval s = P.eval 0 * (1 - s • A).det) (hP1 : P.eval 1 ≠ 0) (h : ℕ) :
    P.coeff h / P.eval 1 = A.projectiveCharpolyRev.coeff h / (1 - A).det := by
  have h0 : P.eval 0 ≠ 0 := fun h0 ↦ hP1 (by rw [hP 1, h0, zero_mul])
  have hcoeff : P.coeff h = P.eval 0 * A.projectiveCharpolyRev.coeff h := by
    rw [← coeff_C_mul, ← eq_C_eval_zero_mul_projectiveCharpolyRev hP]
  rw [hcoeff, hP 1, one_smul, mul_div_mul_left _ _ h0]

end Polynomial
