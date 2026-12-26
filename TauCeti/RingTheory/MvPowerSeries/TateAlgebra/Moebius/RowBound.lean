/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.NormCoeff
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Moebius.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The row estimate for Möbius slash operators

Let $`R` be a complete ultrametric normed commutative ring with $`\|1\| = 1`, and let
{forward_lean}`g = !![a, b; c, d]` lie in {name}`TauCeti.MvPowerSeries.moebiusSubmonoid` $`R`. In
the variable $`X_i` of the unit Tate algebra $`R\langle X_1, \ldots, X_k\rangle` the Möbius series
of $`g` expands as

```
(a Xᵢ + b) / (c Xᵢ + d) = b / d + (det g / d) Xᵢ (c Xᵢ + d)⁻¹,
(c Xᵢ + d)⁻¹ = d⁻¹ ∑ₙ (-c Xᵢ / d) ^ n,
```

so if $`\|c\| \le s_i` and $`\|\det g\| \le s_i`, its coefficient of $`X_i^n` has norm at most
$`s_i^n` ({forward}`TauCeti.MvPowerSeries.norm_coeff_moebius_le`). Geometric coefficient bounds are
multiplicative ({name}`MvPowerSeries.norm_coeff_mul_le_mul_prod_pow`) and survive analytic
substitution ({name}`TauCeti.MvPowerSeries.norm_coeff_restrictedAnalyticSubst_le`). Hence, for a
restricted automorphy factor whose substitution at $`\gamma` is the Möbius series of matrices $`g_i`
with $`\|c_i\|, \|\det g_i\| \le s_i` and whose factor $`j \gamma` has coefficients of norm at most
$`\prod_i s_i^{m_i}`, the slash operator satisfies the *row estimate*

```
‖coeff_m (f | γ)‖ ≤ ‖f‖ ∏ᵢ sᵢ ^ mᵢ
```

({forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.norm_coeff_slash_le`). Taking
$`f = X^r`, the coefficient $`a_{m,r}(\gamma)` of $`X^m` in $`X^r | \gamma` has norm at most
$`\prod_i s_i^{m_i}` for every $`r`. When every $`s_i < 1`, these bounds on the rows of the matrix
of the slash operator decay geometrically; bounds of this kind are what make the operator $`U_p`
compact on overconvergent automorphic forms. The algebraic weight-$`n` factor
$`\prod_i (c_i X_i + d_i)^{n_i}` meets the hypothesis on $`j \gamma` as soon as $`\|c_i\| \le s_i`
({forward}`TauCeti.MvPowerSeries.norm_coeff_moebiusAutomorphyFactor_slash_le`).

For example, in weight zero $`\operatorname{diag}(p, 1)` acts on $`X_i^r` by $`p^r X_i^r` and meets
the estimate with $`s_i = \|p\|`. The matrix {forward_lean}`!![1, 0; p, 1]` has determinant $`1`, so
it is not covered: its Möbius series $`X_i / (p X_i + 1)` has coefficient $`(-p)^{n - 1}` at
$`X_i^n`, which exceeds $`\|p\|^n` when $`0 < \|p\| < 1`.

## Main results

* {forward}`TauCeti.MvPowerSeries.norm_coeff_moebiusDenom_le`: the coefficient bound of
  $`c X_i + d`.
* {forward}`TauCeti.MvPowerSeries.norm_coeff_ringInverse_moebiusDenom_le`: the coefficient bound of
  $`(c X_i + d)^{-1}`.
* {forward}`TauCeti.MvPowerSeries.norm_coeff_moebius_le`: the coefficient bound of the Möbius
  series.
* {forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.norm_coeff_slash_le`: the row estimate
  for the slash operators of an automorphy factor with Möbius substitutions.
* {forward}`TauCeti.MvPowerSeries.norm_coeff_moebiusAutomorphyFactor_slash_le`: the row estimate for
  the weight-$`n` slash operators.

## References

* D. Jacobs, _Slopes of compact Hecke operators_, PhD thesis, Imperial College London (2003),
  §1.5.
* K. Buzzard, _Eigenvarieties_, in _L-functions and Galois representations_, LMS Lecture Note
  Ser. 320 (2007), 59–120, §§9–10.
-/

public section

open MvPowerSeries MulOpposite

namespace TauCeti.MvPowerSeries

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] {k : ℕ} {s : Fin k → ℝ} {i : Fin k}
  {g : Matrix (Fin 2) (Fin 2) R}

/-- If $`\|c\| \le s_i` and $`\|d\| \le 1`, the denominator $`c X_i + d` of
{forward_lean}`g = !![a, b; c, d]` has coefficients bounded by $`\prod_j s_j^{t_j}`. -/
theorem norm_coeff_moebiusDenom_le (hs : ∀ j, 0 ≤ s j) (hc : ‖g 1 0‖ ≤ s i) (hd : ‖g 1 1‖ ≤ 1)
    (t : Fin k →₀ ℕ) :
    ‖coeff t (moebiusDenom i g : _root_.MvPowerSeries (Fin k) R)‖ ≤ t.prod (s · ^ ·) := by
  rw [coe_moebiusDenom, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le
    (norm_coeff_monomial_le_prod_pow hs (by rwa [prod_pow_single, pow_one]) t)
    (norm_coeff_monomial_le_prod_pow hs (by simpa using hd) t)

variable [CompleteSpace R] [NormOneClass R]

/-- The lower right entry $`d` of a matrix in {lean}`moebiusSubmonoid R` has an inverse of norm one.
-/
private theorem norm_inv_lowerRight_unit (hg : g ∈ moebiusSubmonoid R) :
    ‖(↑(isNormMulUnit_lowerRight_of_mem_moebiusSubmonoid hg).isUnit.unit⁻¹ : R)‖ = 1 := by
  rw [NormedRing.norm_units_inv_of_norm_mul
    (isNormMulUnit_lowerRight_of_mem_moebiusSubmonoid hg).norm_mul, IsUnit.unit_spec,
    norm_lowerRight_eq_one_of_mem_moebiusSubmonoid hg, inv_one]

/-- *The coefficients of $`(c X_i + d)^{-1}`.* For
$`g = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{moebiusSubmonoid}(R)` with
$`\|c\| \le s_i`, the inverse $`d^{-1} \sum_n (-c X_i / d)^n` of the denominator has coefficients
bounded by $`\prod_j s_j^{t_j}`. -/
theorem norm_coeff_ringInverse_moebiusDenom_le (hs : ∀ j, 0 ≤ s j) (hg : g ∈ moebiusSubmonoid R)
    (hc : ‖g 1 0‖ ≤ s i) (t : Fin k →₀ ℕ) :
    ‖coeff t (↑(Ring.inverse (moebiusDenom i g)) : _root_.MvPowerSeries (Fin k) R)‖ ≤
      t.prod (s · ^ ·) := by
  classical
  set u := (isNormMulUnit_lowerRight_of_mem_moebiusSubmonoid hg).isUnit.unit
  -- The inverse in the Tate algebra is Mathlib's formal inverse `invOfUnit _ u`.
  have hinv : (↑(Ring.inverse (moebiusDenom i g)) : _root_.MvPowerSeries (Fin k) R) =
      invOfUnit (moebiusDenom i g : _root_.MvPowerSeries (Fin k) R) u := by
    refine left_inv_eq_right_inv ?_ (mul_invOfUnit _ _ ?_)
    · rw [← Subring.coe_mul, Ring.inverse_mul_cancel _ (isUnit_moebiusDenom hg), Subring.coe_one]
    · rw [constantCoeff_moebiusDenom, IsUnit.unit_spec]
  rw [hinv]
  refine norm_coeff_invOfUnit_le_prod_pow hs (norm_inv_lowerRight_unit hg).le (fun t ht ↦ ?_) t
  rw [coe_moebiusDenom, map_add]
  simp only [coeff_monomial t (0 : Fin k →₀ ℕ), ht, ↓reduceIte, add_zero]
  exact norm_coeff_monomial_le_prod_pow hs (by rwa [prod_pow_single, pow_one]) t

/-- *The coefficients of a Möbius series.* For
$`g = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{moebiusSubmonoid}(R)` with
$`\|c\| \le s_i` and $`\|\det g\| \le s_i`, the Möbius series $`(a X_i + b) / (c X_i + d)` has
coefficients bounded by $`\prod_j s_j^{t_j}`: its constant term $`b / d` has norm at most one, and
its coefficient of $`X_i^n` for $`n \ge 1` is $`(\det g / d^2) (-c / d)^{n - 1}`. -/
theorem norm_coeff_moebius_le (hs : ∀ j, 0 ≤ s j) (hg : g ∈ moebiusSubmonoid R)
    (hc : ‖g 1 0‖ ≤ s i) (hdet : ‖g.det‖ ≤ s i) (t : Fin k →₀ ℕ) :
    ‖coeff t (moebius i g : _root_.MvPowerSeries (Fin k) R)‖ ≤ t.prod (s · ^ ·) := by
  classical
  set u := (isNormMulUnit_lowerRight_of_mem_moebiusSubmonoid hg).isUnit.unit
  have hu : ‖(↑u⁻¹ : R)‖ = 1 := norm_inv_lowerRight_unit hg
  have hdu : g 1 1 * ↑u⁻¹ = 1 := by
    rw [← IsUnit.unit_spec (isNormMulUnit_lowerRight_of_mem_moebiusSubmonoid hg).isUnit]
    exact u.mul_inv
  -- `a Xᵢ + b = (b / d) (c Xᵢ + d) + (det g / d) Xᵢ`
  have hnum : (moebiusNum i g : _root_.MvPowerSeries (Fin k) R) =
      C (g 0 1 * ↑u⁻¹) * (moebiusDenom i g : _root_.MvPowerSeries (Fin k) R) +
        monomial (Finsupp.single i 1) (g.det * ↑u⁻¹) := by
    ext t
    rw [map_add, coeff_C_mul, coe_moebiusNum, coe_moebiusDenom, Matrix.det_fin_two]
    simp only [map_add, coeff_monomial]
    split_ifs with h₁ h₂
    · exact absurd (h₂ ▸ h₁).symm (Finsupp.single_ne_zero.mpr one_ne_zero)
    · linear_combination (-(g 0 0)) * hdu
    · linear_combination (-(g 0 1)) * hdu
    · ring
  -- hence `(a Xᵢ + b) / (c Xᵢ + d) = b / d + (det g / d) Xᵢ (c Xᵢ + d)⁻¹`
  have hW : (moebius i g : _root_.MvPowerSeries (Fin k) R) =
      monomial 0 (g 0 1 * ↑u⁻¹) +
        monomial (Finsupp.single i 1) (g.det * ↑u⁻¹) *
          (↑(Ring.inverse (moebiusDenom i g)) : _root_.MvPowerSeries (Fin k) R) := by
    rw [moebius_def, Subring.coe_mul, hnum, add_mul, mul_assoc, ← Subring.coe_mul,
      Ring.mul_inverse_cancel _ (isUnit_moebiusDenom hg), Subring.coe_one, mul_one,
      monomial_zero_eq_C_apply]
  rw [hW, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine norm_coeff_monomial_le_prod_pow hs ?_ t
    simpa [hu] using norm_mul_le_of_le (norm_upperRight_le_one_of_mem_moebiusSubmonoid hg) hu.le
  · have hm := norm_coeff_monomial_le_prod_pow (x := g.det * ↑u⁻¹) hs (by
      rw [prod_pow_single, pow_one]
      simpa [hu] using norm_mul_le_of_le hdet hu.le)
    exact norm_coeff_mul_le_prod_pow hm (norm_coeff_ringInverse_moebiusDenom_le hs hg hc) t

/-- *The row estimate.* Let {lean}`A` be a restricted automorphy factor whose substitution at
{lean}`γ` is the Möbius series of matrices
$`g_i = \begin{pmatrix} a_i & b_i \\ c_i & d_i \end{pmatrix} \in \operatorname{moebiusSubmonoid}(R)`
with $`\|c_i\| \le s_i` and $`\|\det g_i\| \le s_i`, and whose factor $`j \gamma` has coefficients
bounded by $`\prod_i s_i^{t_i}`. Then every coefficient of
$`f | \gamma = j \gamma \cdot f(w_{\gamma})` satisfies
$`\|\operatorname{coeff}_t(f | \gamma)\| \le \|f\| \prod_i s_i^{t_i}`. For $`f = X^r` this bounds
the coefficient of $`X^t` in $`X^r | \gamma` by $`\prod_i s_i^{t_i}`, uniformly in $`r`. -/
theorem RestrictedAutomorphyFactor.norm_coeff_slash_le {M : Type*} [Monoid M]
    (A : RestrictedAutomorphyFactor M R k) {γ : M} {g : Fin k → Matrix (Fin 2) (Fin 2) R}
    (hsubst : ∀ i, A.subst γ i = moebius i (g i)) (hg : ∀ i, g i ∈ moebiusSubmonoid R)
    (hc : ∀ i, ‖g i 1 0‖ ≤ s i) (hdet : ∀ i, ‖(g i).det‖ ≤ s i)
    (hj : ∀ t, ‖coeff t (A.factor γ : _root_.MvPowerSeries (Fin k) R)‖ ≤ t.prod (s · ^ ·))
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) (t : Fin k →₀ ℕ) :
    ‖coeff t (A.slash (op γ) f : _root_.MvPowerSeries (Fin k) R)‖ ≤ ‖f‖ * t.prod (s · ^ ·) := by
  have hs (i : Fin k) : 0 ≤ s i := (norm_nonneg _).trans (hc i)
  rw [RestrictedAutomorphyFactor.slash_apply, Subring.coe_mul, ← one_mul ‖f‖]
  refine norm_coeff_mul_le_mul_prod_pow (fun t ↦ (one_mul _).trans_ge (hj t))
    (norm_coeff_restrictedAnalyticSubst_le _ _ hs (fun i e ↦ ?_) f) t
  rw [hsubst, one_mul]
  exact norm_coeff_moebius_le hs (hg i) (hc i) (hdet i) e

/-- *The row estimate in weight {lean}`n`.* For {lean}`k`-tuples {lean}`γ` of matrices
$`\begin{pmatrix} a_i & b_i \\ c_i & d_i \end{pmatrix}` in
{name}`TauCeti.MvPowerSeries.moebiusSubmonoid` $`R` with $`\|c_i\| \le s_i` and
$`\|\det \gamma_i\| \le s_i`, the weight-{lean}`n` slash operator
$`f \mapsto \prod_i (c_i X_i + d_i)^{n_i} \cdot f(w_{\gamma})` satisfies
$`\|\operatorname{coeff}_t(f | \gamma)\| \le \|f\| \prod_i s_i^{t_i}`. -/
theorem norm_coeff_moebiusAutomorphyFactor_slash_le (n : Fin k → ℕ)
    (γ : Fin k → moebiusSubmonoid R) (hc : ∀ i, ‖(γ i : Matrix (Fin 2) (Fin 2) R) 1 0‖ ≤ s i)
    (hdet : ∀ i, ‖(γ i : Matrix (Fin 2) (Fin 2) R).det‖ ≤ s i)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) (t : Fin k →₀ ℕ) :
    ‖coeff t ((moebiusAutomorphyFactor R n).slash (op γ) f : _root_.MvPowerSeries (Fin k) R)‖ ≤
      ‖f‖ * t.prod (s · ^ ·) := by
  have hs (i : Fin k) : 0 ≤ s i := (norm_nonneg _).trans (hc i)
  refine (moebiusAutomorphyFactor R n).norm_coeff_slash_le (moebiusAutomorphyFactor_subst n γ)
    (fun i ↦ (γ i).property) hc hdet (fun t ↦ ?_) f t
  rw [moebiusAutomorphyFactor_factor]
  push_cast
  exact norm_coeff_prod_le_prod_pow hs Finset.univ (fun i _ ↦ norm_coeff_pow_le_prod_pow hs
    (norm_coeff_moebiusDenom_le hs (hc i)
      (norm_lowerRight_eq_one_of_mem_moebiusSubmonoid (γ i).property).le) (n i)) t

end TauCeti.MvPowerSeries
