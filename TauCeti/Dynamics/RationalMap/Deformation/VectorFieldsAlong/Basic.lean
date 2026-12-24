/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.Polynomial.FieldDivision
import TauCeti.FieldTheory.RatFunc.NumDenom
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphic vector fields along a rational map

Let $`f = P / Q` be a rational function in lowest terms and $`d = \max(\deg P, \deg Q)` its degree.
The space of _holomorphic vector fields along $`f`_ is

```
T_f = { N / Q² : N ∈ K[X], deg N ≤ 2 d } ⊆ K(X).
```

Over $`\mathbb{C}`, an element $`w` of $`T_f` stands for the section
$`z \mapsto w(z) \partial/\partial\zeta`, at the point $`\zeta = f(z)`, of the pullback by $`f` of
the tangent bundle of the Riemann sphere, a line bundle of degree $`2 d`; this is the space of
infinitesimal deformations of $`f` among rational maps of degree $`d`. A family $`P_t / Q_t` of
rational maps of degree $`d` with $`P_0 = P` and $`Q_0 = Q` has derivative $`(a Q - P b) / Q^2` at
$`t = 0`, where $`a` and $`b` are the derivatives of $`P_t` and $`Q_t` with respect to $`t`, taken
coefficientwise. This file shows that the fractions $`(a Q - P b) / Q^2` with $`\deg a \le d` and
$`\deg b \le d` are exactly the elements of $`T_f`. The derivatives of families themselves, and the
description of $`T_f` by growth conditions over $`\mathbb{C}`, are in
{module -checked}`TauCeti.Dynamics.RationalMap.Deformation.VectorFieldsAlong.Analytic`.

The definition uses the normalized numerator and denominator of $`f`, but the space only depends on
$`f`: for every representation $`f = P / Q` by coprime polynomials,
$`T_f = \{N / Q^2 : \deg N \le 2 \max(\deg P, \deg Q)\}`, because such a pair differs from the
normalized one by a nonzero constant.

## Main definitions

* {name}`RatFunc.vectorFieldsAlong` $`f`: the space $`T_f`, a $`K`-subspace of $`K(X)`.

## Main results

* {forward}`RatFunc.mem_vectorFieldsAlong_iff`: membership through the normalized pair
  $`(\operatorname{num}(f), \operatorname{denom}(f))`.
* {forward}`RatFunc.mem_vectorFieldsAlong_div_iff`: the same description through any coprime pair
  $`(P, Q)` with $`f = P / Q`.
* {forward}`RatFunc.finrank_vectorFieldsAlong`, {forward}`RatFunc.finrank_vectorFieldsAlong_div`:
  $`\dim T_f = 2 d + 1`, with $`d` computed from the normalized pair or from any coprime pair.
* {forward}`RatFunc.mem_vectorFieldsAlong_div_iff_exists_mul_sub_mul`: the elements of $`T_f` are
  the fractions $`(a Q - P b) / Q^2` with $`\deg a \le d` and $`\deg b \le d`, the first-order
  variations of $`P / Q` among rational functions of degree at most $`d`.

## References

* C. T. McMullen, _Riemann Surfaces, Dynamics and Geometry_, course notes, Harvard University,
  §5.10.
-/

public section

open Polynomial

namespace RatFunc

variable {K : Type*} [Field K]

/-- The space $`T_f` of holomorphic vector fields along a rational function {lean}`f`: the fractions
$`N / Q^2` with $`\deg N \le 2 d`, where $`f = P / Q` in lowest terms and
$`d = \max(\deg P, \deg Q)`. -/
noncomputable def vectorFieldsAlong (f : RatFunc K) : Submodule K (RatFunc K) :=
  (degreeLE K ↑(2 * max f.num.natDegree f.denom.natDegree)).map
    ((LinearMap.mulRight K (algebraMap K[X] (RatFunc K) (f.denom ^ 2))⁻¹).comp
      (IsScalarTower.toAlgHom K K[X] (RatFunc K)).toLinearMap)

/-- An element of $`T_f` is $`N / \operatorname{denom}(f)^2` for a polynomial $`N` of degree at most
$`2 d`. -/
theorem mem_vectorFieldsAlong_iff {f w : RatFunc K} :
    w ∈ f.vectorFieldsAlong ↔ ∃ N : K[X],
      N.natDegree ≤ 2 * max f.num.natDegree f.denom.natDegree ∧
        w = algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) (f.denom ^ 2) := by
  simp only [vectorFieldsAlong, Submodule.mem_map, mem_degreeLE, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', LinearMap.mulRight_apply,
    ← div_eq_mul_inv, ← natDegree_le_iff_degree_le, eq_comm (a := w)]

/-- *The space $`T_f` does not depend on the coprime pair.* If $`f = P / Q` with {lean}`P` and
{lean}`Q` coprime and $`Q \ne 0`, then $`T_f` consists of the fractions $`N / Q^2` with
$`\deg N \le 2 \max (\deg P) (\deg Q)`. -/
theorem mem_vectorFieldsAlong_div_iff {P Q : K[X]} (hPQ : IsCoprime P Q) (hQ : Q ≠ 0)
    {w : RatFunc K} :
    w ∈ (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q).vectorFieldsAlong ↔
      ∃ N : K[X], N.natDegree ≤ 2 * max P.natDegree Q.natDegree ∧
        w = algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) (Q ^ 2) := by
  set f := algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q
  obtain ⟨c, hc, hP, hQc⟩ :=
    TauCeti.RatFunc.exists_ne_zero_eq_C_mul_num_and_eq_C_mul_denom hPQ hQ rfl (z := f)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  -- `N / Q² = (c⁻² N) / denom(f)²`, and scaling by a nonzero constant preserves degrees.
  have hden : algebraMap K[X] (RatFunc K) (Q ^ 2) =
      RatFunc.C (c ^ 2) * algebraMap K[X] (RatFunc K) (f.denom ^ 2) := by
    rw [hQc, mul_pow, ← map_pow, map_mul, algebraMap_C]
  have hCne : (RatFunc.C (c ^ 2) : RatFunc K) ≠ 0 := by simpa using hc2
  rw [mem_vectorFieldsAlong_iff, hP, hQc, natDegree_C_mul hc, natDegree_C_mul hc, ← hQc]
  constructor
  · rintro ⟨N, hN, rfl⟩
    refine ⟨Polynomial.C (c ^ 2) * N, (natDegree_C_mul hc2).le.trans hN, ?_⟩
    rw [hden, map_mul, algebraMap_C, mul_div_mul_left _ _ hCne]
  · rintro ⟨N, hN, rfl⟩
    refine ⟨Polynomial.C (c ^ 2)⁻¹ * N, (natDegree_C_mul (inv_ne_zero hc2)).le.trans hN, ?_⟩
    rw [hden, map_mul, algebraMap_C, map_inv₀, div_mul_eq_div_div, inv_mul_eq_div]

/-- The space $`T_f` has dimension $`2 d + 1`, where
$`d = \max(\deg(\operatorname{num}(f)), \deg(\operatorname{denom}(f)))`. -/
@[simp]
theorem finrank_vectorFieldsAlong (f : RatFunc K) :
    Module.finrank K f.vectorFieldsAlong = 2 * max f.num.natDegree f.denom.natDegree + 1 := by
  -- The map `N ↦ N / denom(f)²` from the polynomials of degree at most `2 d` onto `T_f` is
  -- injective.
  have hinj : Function.Injective
      ((LinearMap.mulRight K (algebraMap K[X] (RatFunc K) (f.denom ^ 2))⁻¹).comp
        (IsScalarTower.toAlgHom K K[X] (RatFunc K)).toLinearMap) := by
    intro N₁ N₂ h
    simpa [f.denom_ne_zero] using h
  rw [vectorFieldsAlong, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq,
    ← degreeLT_succ_eq_degreeLE,
    (degreeLTEquiv K _).finrank_eq, Module.finrank_fin_fun]

/-- If $`f = P / Q` with {lean}`P` and {lean}`Q` coprime and $`Q \ne 0`, then $`T_f` has dimension
$`2 \max(\deg P, \deg Q) + 1`. -/
theorem finrank_vectorFieldsAlong_div {P Q : K[X]} (hPQ : IsCoprime P Q) (hQ : Q ≠ 0) :
    Module.finrank K
        (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q).vectorFieldsAlong =
      2 * max P.natDegree Q.natDegree + 1 := by
  set f := algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q
  obtain ⟨c, hc, hP, hQc⟩ :=
    TauCeti.RatFunc.exists_ne_zero_eq_C_mul_num_and_eq_C_mul_denom hPQ hQ rfl (z := f)
  rw [finrank_vectorFieldsAlong, hP, hQc, natDegree_C_mul hc, natDegree_C_mul hc]

/-- The space $`T_f` is finite-dimensional, of dimension $`2 d + 1`. -/
instance (f : RatFunc K) : FiniteDimensional K f.vectorFieldsAlong :=
  Module.finite_of_finrank_pos (by rw [finrank_vectorFieldsAlong]; omega)

/-- *First-order variations of a rational function.* For $`f = P / Q` with {lean}`P` and {lean}`Q`
coprime, $`Q \ne 0` and $`d = \max(\deg P, \deg Q)`, the elements of $`T_f` are the fractions
$`(a Q - P b) / Q^2` with $`\deg a \le d` and $`\deg b \le d`: the derivatives at $`t = 0` of the
families $`(P + t a) / (Q + t b)`. -/
theorem mem_vectorFieldsAlong_div_iff_exists_mul_sub_mul {P Q : K[X]} (hPQ : IsCoprime P Q)
    (hQ : Q ≠ 0) {w : RatFunc K} :
    w ∈ (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q).vectorFieldsAlong ↔
      ∃ a b : K[X], a.natDegree ≤ max P.natDegree Q.natDegree ∧
        b.natDegree ≤ max P.natDegree Q.natDegree ∧
          w = algebraMap K[X] (RatFunc K) (a * Q - P * b) /
            algebraMap K[X] (RatFunc K) (Q ^ 2) := by
  rw [mem_vectorFieldsAlong_div_iff hPQ hQ]
  constructor
  · rintro ⟨N, hN, rfl⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_mul_sub_mul_eq_of_isCoprime hPQ hN
    exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨a * Q - P * b, (natDegree_sub_le _ _).trans (max_le ?_ ?_), rfl⟩ <;>
      refine natDegree_mul_le.trans ?_ <;> omega

end RatFunc
