/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
-- Proof-only: where `Ψ₂Sq` is positive with one real root, the one-or-three-real-roots
-- dichotomy, the discriminant with three roots, and the points of order two.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.OneRealRoot
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# The number of real components of a real Weierstrass curve

The real points of an elliptic curve $`W` over $`\mathbb{R}` form one circle when $`\Delta < 0` and
two circles when $`\Delta > 0` (Silverman, _Advanced Topics_, Corollary V.2.3.1). This file defines
the count {forward}`WeierstrassCurve.realComponentCount` as the total function $`2` if $`0 < \Delta`
and $`1` otherwise, and relates it to the real period integral
$`\int_{\Psi_2\mathrm{Sq}(x) > 0} dx / \sqrt{\Psi_2\mathrm{Sq}(x)}`.

On the real-root side, the cubic $`\Psi_2\mathrm{Sq}(x) = 4x^3 + b_2x^2 + 2b_4x + b_6` has a largest
real root $`e`, beyond which it is positive. With three real roots $`e_1 < e_2 < e`, its
discriminant $`16 \Delta` is $`4^4 ((e_1 - e_2) (e_1 - e) (e_2 - e))^2`, so $`\Delta > 0`; with one
real root, $`\Delta < 0`. In the first case the two components lie over $`[e_1, e_2]` and
$`[e, \infty)` and carry equal parts of the integral; in the second case the only component lies
over $`[e, \infty)`. So in both cases the real period integral is
{forward_lean (ns := WeierstrassCurve)}`realComponentCount W` times the integral over $`(e, \infty)`
({forward}`WeierstrassCurve.realPeriodLIntegral_eq_realComponentCount_mul`). The integral over
$`(e, \infty)` is half the least positive real period of the period lattice, which is how the real
period becomes {forward_lean (ns := WeierstrassCurve)}`realComponentCount W` times the least
positive real period.

The same dichotomy counts the real points of order dividing two: they are $`O` and the points over
the real roots of {name}`WeierstrassCurve.Ψ₂Sq`, so there are
$`2 \cdot \operatorname{realComponentCount}(W)` of them
({forward}`WeierstrassCurve.natCard_torsionBy_two_eq_two_mul_realComponentCount`).

## Main definitions

* {forward}`WeierstrassCurve.realComponentCount`: $`2` if $`0 < \Delta`, and $`1` otherwise.

## Main results

* {forward}`WeierstrassCurve.realComponentCount_eq_two_iff`,
  {forward}`WeierstrassCurve.realComponentCount_eq_one_iff`: the count is $`2` exactly when
  $`0 < \Delta`, and $`1` exactly when $`\Delta \le 0`.
* {forward}`WeierstrassCurve.realComponentCount_pos`: the count is positive.
* {forward}`WeierstrassCurve.realComponentCount_variableChange`: the count is invariant under a
  change of variables.
* {forward}`WeierstrassCurve.Δ_pos_of_three_real_roots`: if {name}`WeierstrassCurve.Ψ₂Sq` has three
  distinct real roots, then $`0 < \Delta`.
* {forward}`WeierstrassCurve.realPeriodLIntegral_eq_realComponentCount_mul`: with $`e` the largest
  real root of {name}`WeierstrassCurve.Ψ₂Sq`, the real period integral is
  {forward_lean (ns := WeierstrassCurve)}`realComponentCount W` times the integral over
  $`(e, \infty)`.
* {forward}`WeierstrassCurve.natCard_torsionBy_two_eq_two_mul_realComponentCount`: an elliptic curve
  over $`\mathbb{R}` has $`\#E(\mathbb{R})[2] = 2 \cdot`
  {forward_lean (ns := WeierstrassCurve)}`realComponentCount W`.

## References

* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, Graduate Texts in
  Mathematics 151, Springer, 1994, §V.2.
* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], Appendix C, §16.
-/

public section

open MeasureTheory Polynomial Set

namespace WeierstrassCurve

variable (W : WeierstrassCurve ℝ)

/-- The *number of real components* of a Weierstrass curve over $`\mathbb{R}`: $`2` if
$`0 < \Delta`, and $`1` otherwise. Classically, for an elliptic curve this is the number of
connected components of its real points, one circle when $`\Delta < 0` and two when $`\Delta > 0`
(Silverman, _Advanced Topics_, Corollary V.2.3.1); the definition is the discriminant test only. The
function is total, and also returns $`1` on a singular curve. -/
noncomputable def realComponentCount : ℕ :=
  if 0 < W.Δ then 2 else 1

variable {W}

/-- {name}`realComponentCount` is $`2` when $`0 < \Delta`. -/
theorem realComponentCount_of_pos (h : 0 < W.Δ) : W.realComponentCount = 2 :=
  by simp [realComponentCount, h]

/-- {name}`realComponentCount` is $`1` when $`\Delta \le 0`. -/
theorem realComponentCount_of_nonpos (h : W.Δ ≤ 0) : W.realComponentCount = 1 :=
  by simp [realComponentCount, h.not_gt]

/-- {name}`realComponentCount` is $`2` exactly when $`0 < \Delta`. -/
theorem realComponentCount_eq_two_iff : W.realComponentCount = 2 ↔ 0 < W.Δ := by
  by_cases h : 0 < W.Δ <;> simp [realComponentCount, h]

/-- {name}`realComponentCount` is $`1` exactly when $`\Delta \le 0`. -/
theorem realComponentCount_eq_one_iff : W.realComponentCount = 1 ↔ W.Δ ≤ 0 := by
  rw [realComponentCount, ← not_lt]
  split_ifs with h <;> simp [h]

/-- {name}`realComponentCount` is positive. -/
theorem realComponentCount_pos : 0 < W.realComponentCount := by
  unfold realComponentCount
  split_ifs <;> norm_num

/-- {name}`realComponentCount` is nonzero. -/
@[simp]
theorem realComponentCount_ne_zero : W.realComponentCount ≠ 0 :=
  realComponentCount_pos.ne'

variable (W)

/-- The number of real components is invariant under a change of variables, which multiplies
{name}`Δ` by the positive number $`u^{-12}`. -/
@[simp]
theorem realComponentCount_variableChange (C : VariableChange ℝ) :
    (C • W).realComponentCount = W.realComponentCount := by
  have hu : (0 : ℝ) < (C.u⁻¹ : ℝˣ) ^ 12 := Even.pow_pos (by decide) (Units.ne_zero _)
  simp only [realComponentCount, variableChange_Δ, mul_pos_iff_of_pos_left hu]

/-- A real Weierstrass curve whose two-division cubic {name}`Ψ₂Sq` has three distinct real roots has
positive discriminant: $`\Delta = 16 ((e_1 - e_2)(e_1 - e_3)(e_2 - e_3))^2` with nonzero factors. -/
theorem Δ_pos_of_three_real_roots {e₁ e₂ e₃ : ℝ} (h₁₂ : e₁ < e₂) (h₂₃ : e₂ < e₃)
    (h : W.Ψ₂Sq = C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃)) : 0 < W.Δ := by
  have : (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
  rw [W.Δ_eq_of_eq_prod_three_roots h]
  positivity

/-- *The real period integral counts the real components*: on an elliptic curve over $`\mathbb{R}`,
if {lean}`e` is a root of {name}`Ψ₂Sq` beyond which it is positive (its largest real root), then
$`\int_{\Psi_2\mathrm{Sq}(x) > 0} dx / \sqrt{\Psi_2\mathrm{Sq}(x)}` is {lean}`W.realComponentCount`
times $`\int_e^\infty dx / \sqrt{\Psi_2\mathrm{Sq}(x)}`. -/
theorem realPeriodLIntegral_eq_realComponentCount_mul [W.IsElliptic] {e : ℝ}
    (he : W.Ψ₂Sq.IsRoot e) (hpos : ∀ ⦃x⦄, e < x → 0 < W.Ψ₂Sq.eval x) :
    W.realPeriodLIntegral =
      W.realComponentCount * ∫⁻ x in Ioi e, ENNReal.ofReal (√(W.Ψ₂Sq.eval x))⁻¹ := by
  rcases Affine.one_real_root_or_three_real_roots (W := W.toAffine) he hpos with
    ⟨a, b, hb, hW⟩ | ⟨e₁, e₂, h₁₂, h₂₃, h⟩
  · -- One real root: `Δ < 0`, and `Ψ₂Sq` is positive exactly on `(e, ∞)`.
    have hset : {x | 0 < W.Ψ₂Sq.eval x} = Ioi e :=
      ext (W.eval_Ψ₂Sq_pos_iff_of_one_real_root hb hW)
    rw [realComponentCount_of_nonpos (W.Δ_neg_of_one_real_root hb hW).le, Nat.cast_one, one_mul,
      realPeriodLIntegral_def, hset]
  · -- Three real roots: `Δ > 0`, and the two components carry equal integrals.
    rw [realComponentCount_of_pos (W.Δ_pos_of_three_real_roots h₁₂ h₂₃ h),
      W.realPeriodLIntegral_eq_two_mul_setLIntegral_Ioi h₁₂ h₂₃ h, Nat.cast_ofNat]

/-- *The real points of order dividing two*: an elliptic curve over $`\mathbb{R}` has
$`\#E(\mathbb{R})[2] = 2 \cdot` {lean}`W.realComponentCount`, that is, four points of order dividing
two when $`\Delta > 0` and two when $`\Delta < 0`. The nonzero ones lie over the real roots of the
two-division cubic {name}`Ψ₂Sq`, which has three real roots when $`\Delta > 0` and one when
$`\Delta < 0`. -/
theorem natCard_torsionBy_two_eq_two_mul_realComponentCount [W.IsElliptic] :
    Nat.card (Submodule.torsionBy ℤ W.toAffine.Point 2) = 2 * W.realComponentCount := by
  classical
  obtain ⟨e, he, hpos⟩ := Affine.exists_isRoot_Ψ₂Sq_and_forall_lt_pos_eval W.toAffine
  have hroots (x : ℝ) : x ∈ W.twoTorsionPolynomial.roots.toFinset ↔ W.Ψ₂Sq.eval x = 0 := by
    have hne : W.Ψ₂Sq ≠ 0 := fun h ↦ (hpos (lt_add_one e)).ne' (by rw [h, eval_zero])
    rw [Multiset.mem_toFinset, Cubic.roots, ← Ψ₂Sq_eq, mem_roots hne, IsRoot.def]
  -- Mathlib defines `AddSubgroup.torsionBy A 2` as `(Submodule.torsionBy ℤ A 2).toAddSubgroup`,
  -- so the two subtypes have the same carrier.
  rw [show Nat.card (Submodule.torsionBy ℤ W.toAffine.Point 2) =
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) from rfl, W.natCard_torsionBy_two]
  rcases Affine.one_real_root_or_three_real_roots (W := W.toAffine) he hpos with
    ⟨a, b, hb, hW⟩ | ⟨e₁, e₂, h₁₂, h₂₃, h⟩
  · -- One real root: `e` is the only root and `Δ < 0`.
    have hroot : W.twoTorsionPolynomial.roots.toFinset = {e} := by
      ext x
      have hq : 0 < (x - a) ^ 2 + b ^ 2 := by positivity
      rw [hroots, hW, Finset.mem_singleton]
      constructor
      · intro hx
        simpa [sub_eq_zero, hq.ne'] using hx
      · rintro rfl
        ring
    rw [hroot, Finset.card_singleton,
      realComponentCount_of_nonpos (W.Δ_neg_of_one_real_root hb hW).le]
  · -- Three real roots `e₁ < e₂ < e`, and `Δ > 0`.
    have hroot : W.twoTorsionPolynomial.roots.toFinset = {e₁, e₂, e} := by
      ext x
      simp [hroots, h, sub_eq_zero, or_assoc]
    rw [hroot, Finset.card_eq_three.mpr ⟨e₁, e₂, e, h₁₂.ne, (h₁₂.trans h₂₃).ne, h₂₃.ne, rfl⟩,
      realComponentCount_of_pos (W.Δ_pos_of_three_real_roots h₁₂ h₂₃ h)]

end WeierstrassCurve
