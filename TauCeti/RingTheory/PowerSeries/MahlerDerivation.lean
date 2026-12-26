/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mahler derivation of power series

The _Mahler derivation_ of $`R[[X]]` is the derivation $`\partial = (1 + X) \frac{d}{dX}`. Writing
$`Y = 1 + X`, it is the derivation $`Y \frac{d}{dY}`, so it acts on the powers $`Y^a` by
$`\partial (Y^a) = a Y^a`. Under the Amice transform, which sends the Dirac measure at
$`a \in \mathbb{Z}_p` to $`(1 + X)^a`, the derivation $`\partial` is therefore the transform of
multiplying a measure by the coordinate function $`x`; this is proved in
{module -checked}`TauCeti.NumberTheory.Padics.Measure.Moments`, where it turns integrals of $`x^k`
into constant coefficients of iterated Mahler derivatives.

Over a $`\mathbb{Q}`-algebra, substituting $`\exp X - 1` for $`X` conjugates $`\partial` to the
ordinary derivative, because $`d/\operatorname{dX}(\exp X) = \exp X = 1 + (\exp X - 1)`.
Consequently the constant coefficient of $`\partial^k F` is $`k!` times the $`k`-th coefficient of
$`F(\exp X - 1)`, which is how the moments of a measure are read off from the exponential
substitution in its Amice transform.

For $`r` in a binomial ring acting on $`R` as a module, the series $`F` with coefficients
{name}`Ring.choose` $`(r, n)` acting on $`(1 : R)` is an eigenvector: $`\partial F = r \cdot F`. For
an algebra action, this is the usual binomial series interpreted as $`(1 + X)^r`.

The logarithmic derivative of $`\partial` is the weighted logarithmic derivative
$`\Delta f = (1 + X) f' f^{-1}` of a unit $`f` of $`R[[X]]`, over any commutative ring $`R`. It is a
homomorphism from the multiplicative group of units to the additive group of $`R[[X]]`, it kills the
constant units, and when $`R` has no additive torsion it kills nothing else. Under a substitution
$`g` it satisfies the chain rule
$`(1 + g) \Delta (f \circ g) = \partial g \cdot (\Delta f) \circ g`, so that substituting
$`(1 + X)^r - 1` multiplies $`\Delta` by $`r`. This is the logarithmic derivative through which
Coleman power series of norm-compatible units are turned into measures.

## Main definitions

* {forward}`PowerSeries.mahlerDerivation` $`R`: the derivation $`(1 + X) \frac{d}{dX}` of $`R[[X]]`.
* {forward}`PowerSeries.mahlerLogDeriv`: the logarithmic derivative $`\Delta f = (1 + X) f' f^{-1}`
  of a unit.

## Main results

* {forward}`PowerSeries.coeff_mahlerDerivation`: the $`n`-th coefficient of $`\partial F` is
  $`(n + 1) a_{n + 1} + n a_n`.
* {forward}`PowerSeries.map_iterate_mahlerDerivation`: iterates of $`\partial` commute with
  coefficient maps.
* {forward}`PowerSeries.derivative_subst_exp_sub_one`:
  $`d/\operatorname{dX}(F(\exp X - 1)) = (\partial F)(\exp X - 1)`.
* {forward}`PowerSeries.constantCoeff_iterate_mahlerDerivation`: the constant coefficient of
  $`\partial^k F` is $`k!` times the $`k`-th coefficient of $`F(\exp X - 1)`.
* {forward}`PowerSeries.mahlerDerivation_binomialSeries`: $`\partial F = r \cdot F` for the series
  with coefficients {name}`Ring.choose` $`(r, n)` acting on $`(1 : R)`.
* {forward}`PowerSeries.mahlerLogDeriv_mul`, {forward}`PowerSeries.mahlerLogDeriv_zpow`:
  $`\Delta (f g) = \Delta f + \Delta g` and $`\Delta (f^n) = n \Delta f`.
* {forward}`PowerSeries.mahlerLogDeriv_eq_zero_iff`: without additive torsion, $`\Delta f = 0`
  exactly for constant $`f`.
* {forward}`PowerSeries.map_mahlerLogDeriv`: $`\Delta` commutes with change of coefficients.
* {forward}`PowerSeries.one_add_mul_mahlerLogDeriv_of_coe_eq_subst`: the weighted chain rule.
* {forward}`PowerSeries.mahlerLogDeriv_eq_smul_subst_binomialSeries`:
  $`\Delta (f ((1 + X)^r - 1)) = r (\Delta f) ((1 + X)^r - 1)`.

## References

* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, §3.5.1,
  Lemma 3.29 and Corollary 3.30; Proposition 12.5 and Definition 12.8 for the logarithmic
  derivative $`\Delta` and its behaviour under $`(1 + X)^a - 1`.
* P. Colmez, _Fonctions d'une variable p-adique_, §II.2.
-/

public section

namespace PowerSeries

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The Mahler derivation $`(1 + X) \frac{d}{dX}` of {lean}`R⟦X⟧`. It is $`Y \frac{d}{dY}` in the
variable $`Y = 1 + X`, and under the Amice transform it corresponds to multiplying a measure on
$`\mathbb{Z}_p` by the coordinate function. -/
noncomputable def mahlerDerivation : Derivation R R⟦X⟧ R⟦X⟧ := (1 + X : R⟦X⟧) • derivative

variable {R}

theorem mahlerDerivation_apply (f : R⟦X⟧) :
    mahlerDerivation R f = (1 + X) * d⁄dX f := (rfl)

/-- The coefficients of the Mahler derivation:
$`\operatorname{coeff}(n, \partial f) = (n + 1) a_{n + 1} + n a_n`. -/
theorem coeff_mahlerDerivation (f : R⟦X⟧) (n : ℕ) :
    coeff n (mahlerDerivation R f) = (n + 1) * coeff (n + 1) f + n * coeff n f := by
  rw [mahlerDerivation_apply, add_mul, one_mul, map_add, coeff_derivative]
  rcases n with _ | n
  · simp [mul_comm]
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

@[simp]
theorem mahlerDerivation_C (r : R) : mahlerDerivation R (C r) = 0 := by
  simp [mahlerDerivation_apply]

@[simp]
theorem mahlerDerivation_X : mahlerDerivation R X = 1 + X := by
  simp [mahlerDerivation_apply]

/-- The Mahler derivation commutes with change of coefficients. -/
theorem map_mahlerDerivation {S : Type*} [CommSemiring S] (f : R →+* S) (F : R⟦X⟧) :
    map f (mahlerDerivation R F) = mahlerDerivation S (map f F) := by
  simp [mahlerDerivation_apply]

/-- Iterates of the Mahler derivation commute with change of coefficients. -/
theorem map_iterate_mahlerDerivation {S : Type*} [CommSemiring S] (f : R →+* S) (F : R⟦X⟧)
    (k : ℕ) : map f ((mahlerDerivation R)^[k] F) = (mahlerDerivation S)^[k] (map f F) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, map_mahlerDerivation]

-- `∂X = 1 + X` rejects both `d/dX` and `X d/dX`.
example : mahlerDerivation ℤ X = 1 + X := by simp

example : mahlerDerivation ℤ ((1 + X) ^ 2) = C 2 * (1 + X) ^ 2 := by
  rw [mahlerDerivation_apply, derivative_pow]
  simp
  ring

end CommSemiring

section Exp

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Substituting $`\exp X - 1` conjugates the Mahler derivation to the ordinary derivative:
$`d/\operatorname{dX}(F(\exp X - 1)) = (\partial F)(\exp X - 1)`. -/
theorem derivative_subst_exp_sub_one (F : A⟦X⟧) :
    d⁄dX (F.subst (exp A - 1)) = (mahlerDerivation A F).subst (exp A - 1) := by
  have h := HasSubst.exp_sub_one (A := A)
  rw [mahlerDerivation_apply]
  apply derivative_subst_of_derivative_eq_subst h
  rw [subst_add h, subst_X h, ← coe_substAlgHom h, map_one]
  simp only [map_sub, derivative_exp, derivative_one, sub_zero, add_sub_cancel]

/-- The iterated form of {name}`derivative_subst_exp_sub_one`. -/
theorem iterate_derivative_subst_exp_sub_one (F : A⟦X⟧) (k : ℕ) :
    d⁄dX^[k] (F.subst (exp A - 1)) = ((mahlerDerivation A)^[k] F).subst (exp A - 1) := by
  exact iterate_derivative_subst derivative_subst_exp_sub_one F k

/-- The constant coefficient of $`\partial^k F` is $`k!` times the {lean}`k`-th coefficient of
$`F(\exp X - 1)`. -/
theorem constantCoeff_iterate_mahlerDerivation (F : A⟦X⟧) (k : ℕ) :
    constantCoeff ((mahlerDerivation A)^[k] F) = k.factorial * coeff k (F.subst (exp A - 1)) := by
  exact constantCoeff_iterate_of_derivative_subst (by simp [constantCoeff_exp])
    derivative_subst_exp_sub_one F k

end Exp

section Binomial

variable {R : Type*} [CommSemiring R] {S : Type*} [CommRing S] [BinomialRing S] [Module S R]

/-- The series with coefficients {name}`Ring.choose` $`(r, n)` acting on $`(1 : R)` is an
eigenvector of the Mahler derivation for the scalar action of {lean}`r`. For an algebra action, it
is the binomial series interpreted as $`(1 + X)^r`. -/
@[simp]
theorem mahlerDerivation_binomialSeries (r : S) :
    mahlerDerivation R (binomialSeries R r) = r • binomialSeries R r := by
  ext n
  -- Apply the binomial recurrence in `S` to the vector `1 : R`.
  simp only [coeff_mahlerDerivation, binomialSeries_coeff, coeff_smul]
  have hrec := _root_.Ring.choose_smul_choose r (n := n + 1) (k := n) (Nat.le_succ n)
  simp only [Nat.choose_succ_self_right, _root_.Ring.choose_one_right,
    Nat.add_sub_cancel_left] at hrec
  have h : (n + 1) • _root_.Ring.choose r (n + 1) +
      n • _root_.Ring.choose r n = r * _root_.Ring.choose r n := by
    rw [hrec]
    rw [nsmul_eq_mul]
    ring
  have h' := congrArg ((smulAddHom S R).flip 1) h
  simp only [map_add, map_nsmul, AddMonoidHom.flip_apply, smulAddHom_apply] at h'
  rw [mul_smul] at h'
  simpa only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using h'

end Binomial

section BinomialNat

variable {R : Type*} [CommSemiring R]

/-- The Mahler derivation of $`(1 + X)^m` is $`m (1 + X)^m`, including for $`m = 0`. -/
theorem mahlerDerivation_one_add_X_pow (m : ℕ) :
    mahlerDerivation R ((1 + X) ^ m) = m • (1 + X : R⟦X⟧) ^ m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [mahlerDerivation_apply, derivative_pow]
    simp only [map_add, derivative_one, derivative_X, zero_add, Nat.succ_sub_one,
      mul_one, nsmul_eq_mul]
    rw [pow_succ]
    ring

end BinomialNat

/-! ## The logarithmic derivative of units -/

section LogDeriv

variable {R : Type*} [CommRing R]

/-- The *Mahler logarithmic derivative* $`\Delta f = (1 + X) f' f^{-1}` of a unit {lean}`f` of
{lean}`R⟦X⟧`: the logarithmic derivative for the Mahler derivation $`(1 + X) \frac{d}{dX}`. The
inverse is the inverse of the unit {lean}`f`, so no division is needed and {lean}`R` is an arbitrary
commutative ring. It turns products of units into sums ({forward}`PowerSeries.mahlerLogDeriv_mul`).
-/
noncomputable def mahlerLogDeriv (f : R⟦X⟧ˣ) : R⟦X⟧ :=
  mahlerDerivation R f * ↑f⁻¹

theorem mahlerLogDeriv_def (f : R⟦X⟧ˣ) : mahlerLogDeriv f = mahlerDerivation R f * ↑f⁻¹ :=
  (rfl)

/-- The weighted formula $`\Delta f = (1 + X) f' f^{-1}`. -/
theorem mahlerLogDeriv_eq (f : R⟦X⟧ˣ) :
    mahlerLogDeriv f = (1 + X) * d⁄dX (f : R⟦X⟧) * ((f⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  rw [mahlerLogDeriv_def, mahlerDerivation_apply]

/-- $`\Delta f` is the unique series {lean}`g` with $`\partial f = g f`. -/
theorem mahlerLogDeriv_eq_iff {f : R⟦X⟧ˣ} {g : R⟦X⟧} :
    mahlerLogDeriv f = g ↔ mahlerDerivation R f = g * f := by
  rw [mahlerLogDeriv_def, Units.mul_inv_eq_iff_eq_mul]

/-- The defining identity $`\Delta f \cdot f = \partial f`. -/
theorem mahlerLogDeriv_mul_coe (f : R⟦X⟧ˣ) : mahlerLogDeriv f * f = mahlerDerivation R f :=
  (mahlerLogDeriv_eq_iff.mp rfl).symm

@[simp]
theorem mahlerLogDeriv_one : mahlerLogDeriv (1 : R⟦X⟧ˣ) = 0 := by
  simp [mahlerLogDeriv_def]

/-- The Mahler logarithmic derivative turns products into sums. -/
@[simp]
theorem mahlerLogDeriv_mul (f g : R⟦X⟧ˣ) :
    mahlerLogDeriv (f * g) = mahlerLogDeriv f + mahlerLogDeriv g := by
  rw [mahlerLogDeriv_eq_iff, Units.val_mul, Derivation.leibniz, ← mahlerLogDeriv_mul_coe f,
    ← mahlerLogDeriv_mul_coe g, smul_eq_mul, smul_eq_mul]
  ring

@[simp]
theorem mahlerLogDeriv_inv (f : R⟦X⟧ˣ) : mahlerLogDeriv f⁻¹ = -mahlerLogDeriv f := by
  rw [eq_neg_iff_add_eq_zero, ← mahlerLogDeriv_mul, inv_mul_cancel, mahlerLogDeriv_one]

@[simp]
theorem mahlerLogDeriv_pow (f : R⟦X⟧ˣ) (n : ℕ) : mahlerLogDeriv (f ^ n) = n • mahlerLogDeriv f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mahlerLogDeriv_mul, ih, succ_nsmul]

@[simp]
theorem mahlerLogDeriv_zpow (f : R⟦X⟧ˣ) (n : ℤ) :
    mahlerLogDeriv (f ^ n) = n • mahlerLogDeriv f := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, mahlerLogDeriv_inv, mahlerLogDeriv_pow, negSucc_zsmul]

/-- Constant units have vanishing Mahler logarithmic derivative. -/
@[simp]
theorem mahlerLogDeriv_map_C (c : Rˣ) :
    mahlerLogDeriv (Units.map ((C : R →+* R⟦X⟧) : R →* R⟦X⟧) c) = 0 := by
  simp [mahlerLogDeriv_def]

/-- Over a ring without additive torsion, the units with vanishing Mahler logarithmic derivative are
exactly the constant units. Over {lean}`ZMod 3` the nonconstant unit $`1 + X^3` has $`\Delta = 0`.
-/
theorem mahlerLogDeriv_eq_zero_iff [HasUniqueDiv R] {f : R⟦X⟧ˣ} :
    mahlerLogDeriv f = 0 ↔ (f : R⟦X⟧) = C (constantCoeff (f : R⟦X⟧)) := by
  refine ⟨fun h ↦ derivative.ext ?_ (by simp), fun h ↦ ?_⟩
  · have hY : IsUnit (1 + X : R⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
    rw [mahlerLogDeriv_eq_iff, zero_mul, mahlerDerivation_apply] at h
    rw [hY.mul_right_eq_zero.mp h, derivative_C]
  · rw [mahlerLogDeriv_eq_iff, zero_mul, h, mahlerDerivation_C]

/-- Change of coefficients commutes with the Mahler logarithmic derivative. -/
theorem map_mahlerLogDeriv {S : Type*} [CommRing S] (φ : R →+* S) (f : R⟦X⟧ˣ) :
    map φ (mahlerLogDeriv f) = mahlerLogDeriv (Units.map (map φ : R⟦X⟧ →* S⟦X⟧) f) := by
  simp [mahlerLogDeriv_def, map_mahlerDerivation]

/-- The weighted chain rule: if the unit {lean}`u` is the substitution $`f \circ g` of a unit
{lean}`f`, then $`(1 + g) \Delta u = \partial g \cdot (\Delta f) \circ g`. No division by {lean}`g`
or $`1 + g` is involved. -/
theorem one_add_mul_mahlerLogDeriv_of_coe_eq_subst {g : R⟦X⟧} (hg : HasSubst g) {f u : R⟦X⟧ˣ}
    (hu : (u : R⟦X⟧) = (f : R⟦X⟧).subst g) :
    (1 + g) * mahlerLogDeriv u = mahlerDerivation R g * (mahlerLogDeriv f).subst g := by
  simp only [mahlerLogDeriv_def, coe_inv_eq_subst_of_coe_eq_subst hg hu, hu,
    mahlerDerivation_apply, derivative_subst hg, subst_mul hg, subst_add hg, subst_X hg,
    subst_one]
  ring

/-- If $`\partial g = a (1 + g)` and the unit {lean}`u` is the substitution $`f \circ g` of a unit
{lean}`f`, then $`\Delta u = a \cdot (\Delta f) \circ g`. -/
theorem mahlerLogDeriv_eq_mul_subst {g a : R⟦X⟧} (hg : HasSubst g)
    (h : mahlerDerivation R g = a * (1 + g)) {f u : R⟦X⟧ˣ}
    (hu : (u : R⟦X⟧) = (f : R⟦X⟧).subst g) :
    mahlerLogDeriv u = a * (mahlerLogDeriv f).subst g := by
  have hunit : IsUnit (1 + g) := by
    rw [isUnit_iff_constantCoeff, map_add, map_one, constantCoeff_eq]
    exact hg.isUnit_one_add
  apply hunit.mul_left_cancel
  rw [one_add_mul_mahlerLogDeriv_of_coe_eq_subst hg hu, h]
  ring

/-- Substituting $`(1 + X)^r - 1` multiplies the Mahler logarithmic derivative by {lean}`r`, for an
exponent {lean}`r` in any binomial ring such as $`\mathbb{Z}` or $`\mathbb{Z}_p`: if
$`u = f ((1 + X)^r - 1)`, then $`\Delta u = r \cdot (\Delta f) ((1 + X)^r - 1)`. -/
theorem mahlerLogDeriv_eq_smul_subst_binomialSeries {S : Type*} [CommRing S] [BinomialRing S]
    [Algebra S R] (r : S) {f u : R⟦X⟧ˣ}
    (hu : (u : R⟦X⟧) = (f : R⟦X⟧).subst (binomialSeries R r - 1)) :
    mahlerLogDeriv u = r • (mahlerLogDeriv f).subst (binomialSeries R r - 1) := by
  rw [Algebra.smul_def]
  refine mahlerLogDeriv_eq_mul_subst (TauCeti.hasSubst_binomialSeries_sub_one r) ?_ hu
  rw [map_sub, Derivation.map_one_eq_zero, sub_zero, mahlerDerivation_binomialSeries,
    add_sub_cancel, Algebra.smul_def]

/-- Substituting $`(1 + X)^m - 1` multiplies the Mahler logarithmic derivative by {lean}`m`: if
$`u = f ((1 + X)^m - 1)`, then $`\Delta u = m \cdot (\Delta f) ((1 + X)^m - 1)`. -/
theorem mahlerLogDeriv_eq_nsmul_subst_one_add_X_pow (m : ℕ) {f u : R⟦X⟧ˣ}
    (hu : (u : R⟦X⟧) = (f : R⟦X⟧).subst ((1 + X : R⟦X⟧) ^ m - 1)) :
    mahlerLogDeriv u = m • (mahlerLogDeriv f).subst ((1 + X : R⟦X⟧) ^ m - 1) := by
  rw [nsmul_eq_mul]
  refine mahlerLogDeriv_eq_mul_subst (.of_constantCoeff_zero' (by simp)) ?_ hu
  rw [map_sub, Derivation.map_one_eq_zero, sub_zero, mahlerDerivation_one_add_X_pow,
    add_sub_cancel, nsmul_eq_mul]

-- The weight `1 + X` is visible: `Δ (1 + X) = 1`, whereas `f' f⁻¹` would be `(1 + X)⁻¹`.
example (f : ℤ⟦X⟧ˣ) (hf : (f : ℤ⟦X⟧) = 1 + X) : mahlerLogDeriv f = 1 := by
  simp [mahlerLogDeriv_eq_iff, hf]

-- The inverse carries the sign: `Δ ((1 + X)⁻¹) = -1`.
example (f : ℤ⟦X⟧ˣ) (hf : (f : ℤ⟦X⟧) = 1 + X) : mahlerLogDeriv f⁻¹ = -1 := by
  simp [mahlerLogDeriv_eq_iff, hf]

-- Without additive torsion-freeness the kernel is larger: over `ZMod 3` the nonconstant unit
-- `1 + X ^ 3` has vanishing Mahler logarithmic derivative.
example (f : (ZMod 3)⟦X⟧ˣ) (hf : (f : (ZMod 3)⟦X⟧) = 1 + X ^ 3) :
    mahlerLogDeriv f = 0 ∧ (f : (ZMod 3)⟦X⟧) ≠ C (constantCoeff (f : (ZMod 3)⟦X⟧)) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · have h3 : (3 : (ZMod 3)⟦X⟧) = 0 := by
      rw [← map_ofNat C, CharP.ofNat_eq_zero (ZMod 3) 3, map_zero]
    simp [mahlerLogDeriv_eq_iff, hf, mahlerDerivation_apply, h3]
  · have h3 := congrArg (coeff 3) h
    rw [hf] at h3
    simp at h3

end LogDeriv

end PowerSeries
