/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HigherColeman.Slope
public import TauCeti.NumberTheory.HigherColeman.SplitUnitary
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Dominance
import scripts.DocRoles

set_option doc.verso true

/-!
# The small-slope region of $`\operatorname{GL}_2`

This file computes the small-slope region {name}`TauCeti.plusSmallSlopeRegion` of higher Coleman
theory for $`\operatorname{GL}_2` and the weights $`\kappa = (\kappa_0, \kappa_1)` with
$`\kappa_1 - \kappa_0 \ge 2`, in the conventions of
{module}`TauCeti.NumberTheory.HigherColeman.SplitUnitary`: the rational root pairing
{lean}`TauCeti.GeneralLinear.rationalRootPairing 1`, with the simple root $`e_0 - e_1` and the Weyl
vector $`\rho = (1/2, -1/2)`, on which the Weyl group $`W = \{1, s\}` acts by permuting the
coordinates. The Levi subgroup $`M` is the torus, so $`W_M` is trivial and $`w_0,M = 1`. Kostant's
representatives are $`w_0 = 1`, the identity, of length $`0`, and $`w_1 = s`, the simple reflection,
of length $`1`, which is the longest element of $`W`.

A slope is a rational weight $`\lambda`. Its slope along a cocharacter $`\mu` is the pairing
$`\langle \lambda, \mu \rangle`: the cocharacter $`(1, 1)` of the scalar matrices vanishes on the
simple root and reads off the central component of $`\lambda`, and the cocharacter $`(1, 0)`,
$`t \mapsto \operatorname{diag}(t, 1)`, is nonnegative on it. By
{name}`TauCeti.GeneralLinear.rootConeLE_one_iff`, slopes are compared in cone dominance by comparing
these two pairings: $`\lambda \le \lambda'` exactly when the central components agree and
$`\langle \lambda, (1, 0) \rangle \le \langle \lambda', (1, 0) \rangle`.

On the stratum $`w`, the small-slope region is bounded by
$`A_w = w^{-1} w_0,M (\kappa + \rho) + \rho`, which is
$`A_{w_0} = \kappa + 2\rho = (\kappa_0 + 1, \kappa_1 - 1)` and
$`A_{w_1} = s(\kappa + \rho) + \rho = (\kappa_1, \kappa_0)`. For $`\kappa_1 - \kappa_0 \ge 2` the
stratum compatible with $`\kappa` is $`w_0`
({name}`TauCeti.SplitUnitary.plusCompatibleStrata_one_of_two_le`), so $`A_{w_1}` alone bounds the
region: $`\lambda` lies in it exactly when $`\lambda \ge (\kappa_1, \kappa_0)` fails, that is, when
a central component $`\kappa_0 + \kappa_1` forces $`\langle \lambda, (1, 0) \rangle < \kappa_1`.

For $`\kappa = (0, k)` with $`k \ge 2`, among the slopes of central component $`k`, the slope $`k`
along $`(1, 0)` is excluded and the slope $`k - 1` is admitted. For slopes shifted by $`1`, as for
an operator renormalized by $`p^{-1}`, the endpoint is $`k - 1`; for $`k = 2` the two endpoints are
$`2` and $`1`.

## Main results

* {forward}`TauCeti.SplitUnitary.inv_kostantRep_one_one_mul_leviLongestElement_smul_add_weylVector`:
  $`A_{w_1} = (\kappa_1, \kappa_0)` for $`\kappa = (\kappa_0, \kappa_1)`.
* {forward}`TauCeti.SplitUnitary.mem_plusSmallSlopeRegion_one_iff_not_rootConeLE`: for
  $`\kappa_1 - \kappa_0 \ge 2` the small-slope region of $`\kappa` consists of the $`\lambda` with
  $`\lambda \ge (\kappa_1, \kappa_0)` false, and
  {forward}`TauCeti.SplitUnitary.mem_plusSmallSlopeRegion_one_iff`: of the $`\lambda` for which a
  central component $`\kappa_0 + \kappa_1` forces $`\langle \lambda, (1, 0) \rangle < \kappa_1`.
* {forward}`TauCeti.SplitUnitary.mem_plusSmallSlopeRegion_one_zero_iff`: for $`\kappa = (0, k)` with
  $`k \ge 2`, a central component $`k` forces $`\langle \lambda, (1, 0) \rangle < k`.
* {forward}`TauCeti.SplitUnitary.integralWeight_notMem_plusSmallSlopeRegion_one`,
  {forward}`TauCeti.SplitUnitary.integralWeight_sub_one_mem_plusSmallSlopeRegion_one`: the weight
  $`(k, 0)` of slope $`k` is excluded, and the weight $`(k - 1, 1)` of slope $`k - 1` is admitted.
* {forward}`TauCeti.SplitUnitary.mem_plusSmallSlopeRegion_one_zero_iff_sub_one`: for slopes shifted
  by $`1` the endpoint is $`k - 1`, and
  {forward}`TauCeti.SplitUnitary.mem_plusSmallSlopeRegion_one_zero_two_iff`,
  {forward}`TauCeti.SplitUnitary.mem_plusSmallSlopeRegion_one_zero_two_iff_sub_one`: for $`k = 2`
  the endpoints are $`2` and $`1`.

## References

* G. Boxer and V. Pilloni, _Higher Coleman theory_, §5.9 and §5.14.2.
-/

public section

open RootPairing
open scoped TensorProduct

namespace TauCeti.SplitUnitary

open TauCeti.GeneralLinear TauCeti.GeneralLinear.MaximalParabolic

universe u

/-- *The bound of the stratum $`w_1` for $`\operatorname{GL}_2`*: for
$`\kappa = (\kappa_0, \kappa_1)`, with $`w_1` the simple reflection and $`w_0,M = 1`, the weight
$`A_{w_1} = w_1^{-1} w_0,M (\kappa + \rho) + \rho` is $`(\kappa_1, \kappa_0)`. -/
theorem inv_kostantRep_one_one_mul_leviLongestElement_smul_add_weylVector (x : Fin 2 → ℤ) :
    ((kostantRep.{u} 1 1)⁻¹ * leviLongestElement 1) •
        (integralWeight x + weylVector _ (rationalRootBase 1)) +
          weylVector _ (rationalRootBase 1) =
      integralWeight ![x 1, x 0] := by
  -- `w_1⁻¹ (κ + ρ) + ρ = w_1⁻¹ κ + (w_1⁻¹ ρ + ρ)`, a sum of two integral weights,
  rw [leviLongestElement_one, mul_one, smul_add, add_assoc, smul_weylVector_add_weylVector,
    smul_integralWeight, ← map_add]
  -- and `w_1⁻¹ = w_1` transposes the two coordinates.
  rw [map_inv, rationalWeylGroupEquiv_kostantRep_one_one, Equiv.swap_inv, Equiv.symm_swap]
  congr 1
  funext a
  fin_cases a <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- *The small-slope region of a weight $`\kappa = (\kappa_0, \kappa_1)` of $`\operatorname{GL}_2`
with $`\kappa_1 - \kappa_0 \ge 2`*: as the stratum $`w_0 = 1` is compatible with $`\kappa`, the
region is bounded by the stratum $`w_1`, the simple reflection, alone, and consists of the slopes
$`\lambda` for which $`\lambda \ge A_{w_1} = (\kappa_1, \kappa_0)` fails. -/
theorem mem_plusSmallSlopeRegion_one_iff_not_rootConeLE {x : Fin 2 → ℤ} (hx : 2 ≤ x 1 - x 0)
    (s : ℚ ⊗[ℤ] (ULift.{u} (Fin 2) →₀ ℤ)) :
    s ∈ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
        (integralWeight x) ↔
      ¬ (rationalRootPairing.{u} 1).rootConeLE (rationalRootBase 1)
        (integralWeight ![x 1, x 0]) s := by
  have hA := inv_kostantRep_one_one_mul_leviLongestElement_smul_add_weylVector.{u} x
  rw [mem_plusSmallSlopeRegion, plusCompatibleStrata_one_of_two_le hx]
  refine ⟨fun hs ↦ ?_, fun hs w hw hwC ↦ ?_⟩
  · -- The stratum `w_1` is not compatible with `κ`, and its bound is `(κ₁, κ₀)`.
    rw [← hA]
    exact hs _ ((isMinimalCosetRep_inv_iff _).2 ⟨1, rfl⟩) (kostantRep_injective.ne (by decide))
  · -- The strata are `w_0` and `w_1`, and `w_0` is compatible with `κ`.
    obtain ⟨r, rfl⟩ := (isMinimalCosetRep_inv_iff w).1 hw
    rw [Set.mem_singleton_iff] at hwC
    fin_cases r
    · exact absurd rfl hwC
    · -- After `fin_cases`, `r` is the literal `⟨1, _⟩`, which is `1`.
      exact hA ▸ hs

/-- *The small-slope region of a weight $`\kappa = (\kappa_0, \kappa_1)` of $`\operatorname{GL}_2`
with $`\kappa_1 - \kappa_0 \ge 2`, in terms of slopes*: a slope $`\lambda` lies in it exactly when,
if its central component $`\langle \lambda, (1, 1) \rangle` is $`\kappa_0 + \kappa_1`, that of
$`A_{w_1} = (\kappa_1, \kappa_0)`, then its slope $`\langle \lambda, (1, 0) \rangle` along
$`t \mapsto \operatorname{diag}(t, 1)` is less than $`\kappa_1`, that of $`A_{w_1}`. -/
theorem mem_plusSmallSlopeRegion_one_iff {x : Fin 2 → ℤ} (hx : 2 ≤ x 1 - x 0)
    (s : ℚ ⊗[ℤ] (ULift.{u} (Fin 2) →₀ ℤ)) :
    s ∈ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
        (integralWeight x) ↔
      ((rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ 1) = x 0 + x 1 →
        (rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ Pi.single (ULift.up 0) 1) < x 1) := by
  rw [mem_plusSmallSlopeRegion_one_iff_not_rootConeLE hx, rootConeLE_one_iff,
    toLinearMap_integralWeight_one_tmul_one, toLinearMap_integralWeight_one_tmul_single_zero,
    not_and, not_le]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [add_comm (x 1 : ℚ)]
  exact imp_congr_left eq_comm

/-- *The small-slope region of $`\kappa = (0, k)` for $`\operatorname{GL}_2` in terms of slopes*,
for $`k \ge 2`: a slope $`\lambda` lies in it exactly when, if its central component
$`\langle \lambda, (1, 1) \rangle` is {lean}`k`, then its slope $`\langle \lambda, (1, 0) \rangle`
along $`t \mapsto \operatorname{diag}(t, 1)` is less than {lean}`k`. -/
theorem mem_plusSmallSlopeRegion_one_zero_iff {k : ℤ} (hk : 2 ≤ k)
    (s : ℚ ⊗[ℤ] (ULift.{u} (Fin 2) →₀ ℤ)) :
    s ∈ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
        (integralWeight ![0, k]) ↔
      ((rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ 1) = k →
        (rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ Pi.single (ULift.up 0) 1) < k) := by
  have h := mem_plusSmallSlopeRegion_one_iff.{u} (x := ![0, k]) (by simpa using hk) s
  simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, zero_add] using h

/-- *The small-slope region of $`\kappa = (0, k)` for slopes shifted by $`1`*, as for an operator
renormalized by $`p^{-1}`: for $`k \ge 2`, a slope $`\lambda` lies in it exactly when, if its
central component is {lean}`k`, then $`\langle \lambda, (1, 0) \rangle - 1 < k - 1`. The endpoint is
$`k - 1`. -/
theorem mem_plusSmallSlopeRegion_one_zero_iff_sub_one {k : ℤ} (hk : 2 ≤ k)
    (s : ℚ ⊗[ℤ] (ULift.{u} (Fin 2) →₀ ℤ)) :
    s ∈ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
        (integralWeight ![0, k]) ↔
      ((rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ 1) = k →
        (rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ Pi.single (ULift.up 0) 1) - 1 <
          k - 1) := by
  rw [mem_plusSmallSlopeRegion_one_zero_iff hk, sub_lt_sub_iff_right]

/-- *The slope {lean}`k` is excluded*: for $`k \ge 2`, the weight $`(k, 0)`, of central component
{lean}`k` and of slope {lean}`k` along $`(1, 0)`, is not in the small-slope region of
$`\kappa = (0, k)`, being the bound $`A_{w_1}` itself. -/
theorem integralWeight_notMem_plusSmallSlopeRegion_one {k : ℤ} (hk : 2 ≤ k) :
    integralWeight ![k, 0] ∉ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1)
      (leviLongestElement 1) (integralWeight ![0, k]) := by
  rw [mem_plusSmallSlopeRegion_one_iff_not_rootConeLE (x := ![0, k]) (by simpa using hk),
    not_not]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  exact rootConeLE_refl _ _ _

/-- *The slope $`k - 1` is admitted*: for $`k \ge 2`, the weight $`(k - 1, 1)`, of central component
{lean}`k` and of slope $`k - 1` along $`(1, 0)`, lies in the small-slope region of
$`\kappa = (0, k)`. -/
theorem integralWeight_sub_one_mem_plusSmallSlopeRegion_one {k : ℤ} (hk : 2 ≤ k) :
    integralWeight ![k - 1, 1] ∈ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1)
      (leviLongestElement 1) (integralWeight ![0, k]) := by
  rw [mem_plusSmallSlopeRegion_one_zero_iff hk, toLinearMap_integralWeight_one_tmul_one,
    toLinearMap_integralWeight_one_tmul_single_zero]
  norm_num

/-- *The small-slope region of $`\kappa = (0, 2)`*: a slope $`\lambda` of central component $`2`
lies in it exactly when $`\langle \lambda, (1, 0) \rangle < 2`. -/
theorem mem_plusSmallSlopeRegion_one_zero_two_iff (s : ℚ ⊗[ℤ] (ULift.{u} (Fin 2) →₀ ℤ)) :
    s ∈ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
        (integralWeight ![0, 2]) ↔
      ((rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ 1) = 2 →
        (rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ Pi.single (ULift.up 0) 1) < 2) := by
  simpa only [Int.cast_ofNat] using mem_plusSmallSlopeRegion_one_zero_iff (k := 2) le_rfl s

/-- *The small-slope region of $`\kappa = (0, 2)` for slopes shifted by $`1`*, as for an operator
renormalized by $`p^{-1}`: a slope $`\lambda` of central component $`2` lies in it exactly when
$`\langle \lambda, (1, 0) \rangle - 1 < 1`. The endpoint is $`1`. -/
theorem mem_plusSmallSlopeRegion_one_zero_two_iff_sub_one
    (s : ℚ ⊗[ℤ] (ULift.{u} (Fin 2) →₀ ℤ)) :
    s ∈ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
        (integralWeight ![0, 2]) ↔
      ((rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ 1) = 2 →
        (rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ Pi.single (ULift.up 0) 1) - 1 < 1) := by
  have h := mem_plusSmallSlopeRegion_one_zero_iff_sub_one (k := 2) le_rfl s
  rwa [Int.cast_ofNat, show (2 : ℚ) - 1 = 1 by norm_num] at h

end TauCeti.SplitUnitary
