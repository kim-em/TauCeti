/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.DiscriminantIdeal
public import TauCeti.AlgebraicGeometry.EllipticCurve.Periods.Local
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The global period of an elliptic curve over a number field

Let $`W` be an elliptic Weierstrass equation over a number field $`K`, with minimal discriminant
ideal $`\mathfrak{D}_{E/K}` ({name}`WeierstrassCurve.minimalDiscriminantIdeal`). The *global period*
is

$`\Omega(E/K) = |N_{K/\mathbb{Q}}(\Delta_W) / N(\mathfrak{D}_{E/K})|^{1/12} \cdot \prod_v \Omega_v(W)`,

the product over all infinite places $`v` of $`K` (each complex place once) of the local periods
{name}`WeierstrassCurve.localPeriod`, corrected by the twelfth root of the norm of the discriminant
of the equation over that of the minimal discriminant ideal. It is the period entering the
Birch–Swinnerton-Dyer formula over $`K`.

The individual local periods depend on the equation, and so does their product: a change of
variables with scaling factor $`u` multiplies it by $`|N_{K/\mathbb{Q}} u|`
({name}`WeierstrassCurve.prod_localPeriod_smul`). It multiplies $`\Delta_W` by $`u^{-12}`, so the
norm of $`\Delta_W` by $`N_{K/\mathbb{Q}}(u)^{-12}`, and leaves $`\mathfrak{D}_{E/K}` alone
({name}`WeierstrassCurve.minimalDiscriminantIdeal_smul`); the correction factor thus changes by
$`|N_{K/\mathbb{Q}} u|^{-1}`, and the global period is an invariant of the curve
({forward}`WeierstrassCurve.globalPeriod_smul`). For a globally minimal equation
$`\mathfrak{D}_{E/K} = (\Delta_W)`
({name}`WeierstrassCurve.minimalDiscriminantIdeal_eq_span_of_isGlobalMinimal`), whose ideal norm is
$`|N_{K/\mathbb{Q}}(\Delta_W)|`
({name}`WeierstrassCurve.absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal`), so there the
correction is $`1` and the global period is the product of the local periods
({forward}`WeierstrassCurve.globalPeriod_eq_prod_of_isGlobalMinimal`).

## Main definitions

* {forward}`WeierstrassCurve.globalPeriod`: the global period $`\Omega(E/K)`.

## Main results

* {forward}`WeierstrassCurve.globalPeriod_pos`: the global period is positive.
* {forward}`WeierstrassCurve.abs_norm_Δ_smul_rpow`: a change of variables with scaling factor $`u`
  multiplies $`|N_{K/\mathbb{Q}}(\Delta_W)|^{1/12}` by $`|N_{K/\mathbb{Q}} u|^{-1}`.
* {forward}`WeierstrassCurve.globalPeriod_smul`: it is invariant under a change of variables.
* {forward}`WeierstrassCurve.globalPeriod_eq_prod_of_isGlobalMinimal`: for a globally minimal
  equation it is the product of the local periods.

## References

* The LMFDB Collaboration, _The L-functions and modular forms database_, https://www.lmfdb.org:
  the global period of an elliptic curve over a number field and its correction by the minimal
  discriminant.
* J. H. Silverman, _The Arithmetic of Elliptic Curves_, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VIII.8: the minimal discriminant ideal.
-/

public section

open NumberField

namespace WeierstrassCurve

variable {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- The *global period* $`\Omega(E/K)` of an elliptic equation {lean}`W` over a number field
{lean}`K`: the product of the local periods at all infinite places, multiplied by the twelfth root
of $`|N_{K/\mathbb{Q}}(\Delta_W)| / N(\mathfrak{D}_{E/K})`, where $`\mathfrak{D}_{E/K}` is the
minimal discriminant ideal. It does not depend on the equation
({forward}`WeierstrassCurve.globalPeriod_smul`). -/
noncomputable def globalPeriod : ℝ :=
  (|(Algebra.norm ℚ W.Δ : ℝ)| / (Ideal.absNorm (minimalDiscriminantIdeal (𝓞 K) W) : ℝ)) ^
      (1 / 12 : ℝ) *
    ∏ v : InfinitePlace K, W.localPeriod v

/-- The defining formula of the global period. -/
theorem globalPeriod_def :
    W.globalPeriod =
      (|(Algebra.norm ℚ W.Δ : ℝ)| / (Ideal.absNorm (minimalDiscriminantIdeal (𝓞 K) W) : ℝ)) ^
          (1 / 12 : ℝ) *
        ∏ v : InfinitePlace K, W.localPeriod v :=
  (rfl)

/-- *The global period is positive.* -/
theorem globalPeriod_pos : 0 < W.globalPeriod := by
  have hΔ : (Algebra.norm ℚ W.Δ : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr W.isUnit_Δ.ne_zero)
  have hN : (0 : ℝ) < Ideal.absNorm (minimalDiscriminantIdeal (𝓞 K) W) :=
    Nat.cast_pos.mpr (absNorm_minimalDiscriminantIdeal_pos (𝓞 K) W)
  rw [globalPeriod_def]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hΔ) hN) _)
    (Finset.prod_pos fun v _ ↦ W.localPeriod_pos v)

omit [W.IsElliptic] in
/-- *The twelfth root of the norm of the discriminant under a change of variables*: since
$`\Delta(C \cdot W) = u^{-12} \Delta(W)`, a change of variables with scaling factor $`u` multiplies
$`|N_{K/\mathbb{Q}}(\Delta_W)|^{1/12}` by $`|N_{K/\mathbb{Q}} u|^{-1}`. -/
theorem abs_norm_Δ_smul_rpow (C : VariableChange K) :
    |(Algebra.norm ℚ (C • W).Δ : ℝ)| ^ (1 / 12 : ℝ) =
      |(Algebra.norm ℚ (C.u : K) : ℝ)|⁻¹ * |(Algebra.norm ℚ W.Δ : ℝ)| ^ (1 / 12 : ℝ) := by
  have hΔ : |(Algebra.norm ℚ (C • W).Δ : ℝ)| =
      |(Algebra.norm ℚ (C.u : K) : ℝ)|⁻¹ ^ 12 * |(Algebra.norm ℚ W.Δ : ℝ)| := by
    simp [variableChange_Δ, Algebra.norm_inv, abs_mul, abs_pow, abs_inv]
  rw [hΔ, Real.mul_rpow (by positivity) (abs_nonneg _), one_div,
    ← Nat.cast_ofNat (R := ℝ) (n := 12), Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]

/-- *The global period is invariant under a change of variables*, so it is an invariant of the
curve and not of the equation presenting it. -/
@[simp]
theorem globalPeriod_smul (C : VariableChange K) : (C • W).globalPeriod = W.globalPeriod := by
  simp only [globalPeriod_def, prod_localPeriod_smul, minimalDiscriminantIdeal_smul,
    Real.div_rpow (abs_nonneg _) (Nat.cast_nonneg _), abs_norm_Δ_smul_rpow]
  field_simp

/-- *For a globally minimal equation the global period is the product of the local periods*: the
minimal discriminant ideal then has ideal norm $`|N_{K/\mathbb{Q}}(\Delta_W)|`
({name}`WeierstrassCurve.absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal`), so the correction
factor is $`1`. -/
theorem globalPeriod_eq_prod_of_isGlobalMinimal (h : IsGlobalMinimal (𝓞 K) W) :
    W.globalPeriod = ∏ v : InfinitePlace K, W.localPeriod v := by
  have hnorm : (Ideal.absNorm (minimalDiscriminantIdeal (𝓞 K) W) : ℝ) =
      |(Algebra.norm ℚ W.Δ : ℝ)| := by
    exact_mod_cast congrArg ((↑) : ℚ → ℝ) (absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal h)
  have hpos : 0 < |(Algebra.norm ℚ W.Δ : ℝ)| := by
    rw [← hnorm]
    exact Nat.cast_pos.mpr (absNorm_minimalDiscriminantIdeal_pos (𝓞 K) W)
  rw [globalPeriod_def, hnorm, div_self hpos.ne', Real.one_rpow, one_mul]

end WeierstrassCurve
