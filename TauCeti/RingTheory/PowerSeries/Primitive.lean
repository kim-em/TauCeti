/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.MvPowerSeries.Primitive.Basic
import scripts.DocRoles

set_option doc.verso true


/-!
# The normalised formal primitive of a power series

Over a $`\mathbb{Q}`-algebra $`R`, the normalised formal primitive of $`f = \sum a_n X^n` is

```
∫ f dX = ∑ aₙ Xⁿ⁺¹ / (n + 1),
```

the unique power series with derivative $`f` and constant coefficient zero. It is the univariate
case of {name}`MvPowerSeries.primitive`, in the same way as {name}`PowerSeries.derivative` is the
univariate case of {name}`MvPowerSeries.pderiv`. Termwise integration of power series is the formal
step in building primitives of analytic functions on p-adic discs, and hence in p-adic (Coleman)
integration and the p-adic polylogarithms.

Rational scalars are needed to divide by $`n + 1`: over {forward_lean}`ZMod p` the monomial
$`X^{p - 1}` is not a derivative, since the derivative of $`X^p` vanishes.

## Main definitions

* {forward}`PowerSeries.primitive`: the normalised formal primitive, as an $`R`-linear map.

## Main results

* {forward}`PowerSeries.primitive_def`: the primitive is the univariate case of
  {name}`MvPowerSeries.primitive`.
* {forward}`PowerSeries.coeff_primitive`, {forward}`PowerSeries.coeff_succ_primitive`,
  {forward}`PowerSeries.constantCoeff_primitive`: its coefficients.
* {forward}`PowerSeries.derivative_primitive`: $`\frac{d}{dX} \left(\int f \, dX\right) = f`.
* {forward}`PowerSeries.primitive_derivative`, {forward}`PowerSeries.coeff_primitive_derivative`:
  $`\int \left(\frac{d}{dX} f\right) dX = f - C(\operatorname{constantCoeff}(f))`.
* {forward}`PowerSeries.eq_C_add_primitive_iff`: $`g = C(c) + \int f \, dX` iff
  $`d/\operatorname{dX}(g) = f` and $`\operatorname{constantCoeff}(g) = c`.
* {forward}`PowerSeries.primitive_monomial`, {forward}`PowerSeries.primitive_X_pow`,
  {forward}`PowerSeries.primitive_X`: $`\int X^n \, dX = X^{n+1} / (n + 1)`.
* {forward}`PowerSeries.map_primitive`: the primitive commutes with change of coefficients.
* {forward}`PowerSeries.primitive_mk_neg_one_pow`: the primitive of $`\sum (-1)^n X^n = 1 / (1 + X)`
  is the formal logarithm $`\log (1 + X)`.

## References

* J. S. Balakrishnan, R. W. Bradshaw, K. S. Kedlaya, *Explicit Coleman integration for
  hyperelliptic curves*, ANTS IX, LNCS 6197 (2010), §3.2, Algorithm 8: termwise integration of
  local expansions in the computation of Coleman integrals.
* A. Besser, _Heidelberg lectures on Coleman integration_, §1.3.2.
-/

public section

namespace PowerSeries

section Semiring

variable {R : Type*} [Semiring R] [Algebra ℚ R]

/-- The *normalised formal primitive* $`\sum a_n X^n \mapsto \sum a_n X^{n+1} / (n + 1)` of a power
series over a $`\mathbb{Q}`-algebra. Its coefficient at $`n` is $`a_{n-1} / n`, which is zero for
$`n = 0`. -/
noncomputable def primitive : R⟦X⟧ →ₗ[R] R⟦X⟧ :=
  MvPowerSeries.primitive ()

/-- The primitive is the univariate case of {name}`MvPowerSeries.primitive`. -/
theorem primitive_def : primitive (R := R) = MvPowerSeries.primitive () :=
  (rfl)

/-- The coefficient of the primitive at {lean}`n` is $`a_{n-1} / n`. -/
theorem coeff_primitive (f : R⟦X⟧) (n : ℕ) :
    coeff n (primitive f) = (n : ℚ)⁻¹ • coeff (n - 1) f := by
  simp [primitive, coeff, MvPowerSeries.coeff_primitive]

/-- The coefficient of the primitive at $`0` vanishes. -/
@[simp]
theorem coeff_zero_primitive (f : R⟦X⟧) : coeff 0 (primitive f) = 0 := by
  simp [coeff_primitive]

/-- The primitive has constant coefficient zero. -/
@[simp]
theorem constantCoeff_primitive (f : R⟦X⟧) : constantCoeff (primitive f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_primitive]

/-- The coefficient of the primitive at $`n + 1` is $`a_n / (n + 1)`. -/
@[simp]
theorem coeff_succ_primitive (f : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (primitive f) = ((n : ℚ) + 1)⁻¹ • coeff n f := by
  simp [coeff_primitive]

/-- The primitive of a monomial: $`\int a X^n \, dX = a X^{n+1} / (n + 1)`. -/
@[simp]
theorem primitive_monomial (n : ℕ) (a : R) :
    primitive (monomial n a) = monomial (n + 1) (((n : ℚ) + 1)⁻¹ • a) := by
  simp [primitive, monomial, ← Finsupp.single_add]

/-- The primitive of a constant: $`\int a \, dX = a X`. -/
@[simp]
theorem primitive_C (a : R) : primitive (C a) = monomial 1 a := by
  simpa using primitive_monomial 0 a

/-- The primitive of $`1` is {name}`X`. -/
@[simp]
theorem primitive_one : primitive (1 : R⟦X⟧) = X := by
  rw [← map_one C, primitive_C, X_eq]

/-- The primitive of a power of {name}`X`: $`\int X^n \, dX = X^{n+1} / (n + 1)`. -/
@[simp]
theorem primitive_X_pow (n : ℕ) :
    primitive (X ^ n : R⟦X⟧) = ((n : ℚ) + 1)⁻¹ • X ^ (n + 1) := by
  rw [X_pow_eq, primitive_monomial, X_pow_eq, ← LinearMap.map_smul_of_tower]

/-- The primitive of {name}`X` is $`X^2 / 2`. -/
@[simp]
theorem primitive_X : primitive (X : R⟦X⟧) = (2 : ℚ)⁻¹ • X ^ 2 := by
  simpa [one_add_one_eq_two] using primitive_X_pow (R := R) 1

/-- The primitive commutes with change of coefficients along a ring homomorphism of
$`\mathbb{Q}`-algebras. -/
@[simp]
theorem map_primitive {S : Type*} [Semiring S] [Algebra ℚ S] (φ : R →+* S) (f : R⟦X⟧) :
    map φ (primitive f) = primitive (map φ f) := by
  ext n
  simp only [coeff_map, coeff_primitive, Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap]

/-- The primitive is injective. -/
theorem primitive_injective : Function.Injective (primitive (R := R)) :=
  MvPowerSeries.primitive_injective ()

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R] [Algebra ℚ R]

/-- *The primitive is a right inverse of the derivative*:
$`\frac{d}{dX} \left(\int f \, dX\right) = f`. -/
@[simp]
theorem derivative_primitive (f : R⟦X⟧) : d⁄dX (primitive f) = f :=
  MvPowerSeries.pderiv_primitive () f

/-- *The primitive of a derivative*: $`\int \left(\frac{d}{dX} f\right) dX` is {lean}`f` with its
constant term removed. -/
theorem coeff_primitive_derivative (f : R⟦X⟧) (n : ℕ) :
    coeff n (primitive (d⁄dX f)) = if n = 0 then 0 else coeff n f :=
  (MvPowerSeries.coeff_primitive_pderiv () f (Finsupp.single () n)).trans (by simp)

/-- *Characterisation of the primitive*: $`g = C(c) + \int f \, dX` iff
$`d/\operatorname{dX}(g) = f` and {lean}`constantCoeff g = c`. -/
theorem eq_C_add_primitive_iff {f g : R⟦X⟧} {c : R} :
    g = C c + primitive f ↔ d⁄dX g = f ∧ constantCoeff g = c := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨rfl, rfl⟩
    ext n
    rcases n with _ | n
    · simp
    · simp [coeff_primitive_derivative, -coeff_succ_primitive]

/-- *Characterisation of the primitive*: $`g = \int f \, dX` iff $`d/\operatorname{dX}(g) = f` and
{lean}`g` has constant coefficient zero. -/
theorem eq_primitive_iff {f g : R⟦X⟧} :
    g = primitive f ↔ d⁄dX g = f ∧ constantCoeff g = 0 := by
  simpa using eq_C_add_primitive_iff (f := f) (g := g) (c := 0)

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- *The primitive of a derivative*:
$`\int \left(\frac{d}{dX} f\right) dX = f - C(\operatorname{constantCoeff}(f))`. -/
@[simp]
theorem primitive_derivative (f : R⟦X⟧) : primitive (d⁄dX f) = f - C (constantCoeff f) := by
  rw [eq_sub_iff_add_eq, add_comm, eq_comm, eq_C_add_primitive_iff]
  exact ⟨rfl, rfl⟩

/-- The primitive of the geometric series $`\sum (-1)^n X^n = 1 / (1 + X)` is the formal logarithm
$`\log(1 + X) = \sum (-1)^{n+1} X^n / n`. -/
theorem primitive_mk_neg_one_pow : primitive (mk fun n ↦ (-1 : R) ^ n) = log R := by
  rw [← derivative_log, primitive_derivative, constantCoeff_log, map_zero, sub_zero]

end CommRing

end PowerSeries
