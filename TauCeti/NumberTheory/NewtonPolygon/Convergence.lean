/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.Radius
public import TauCeti.RingTheory.PowerSeries.Convergence
import TauCeti.Analysis.Normed.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointwise convergence radius from the Newton polygon

Fix a real additive valuation $`v` on a normed division ring $`K` and a base $`b > 1` recovering the
norm via $`\|x\| = b^{-\operatorname{untop}_0(v(x))}` for $`x \ne 0`. By
{name}`PowerSeries.radius_eq_exp_linearGrowthInf`, the intrinsic coefficient radius of
$`f = \sum a_n X^n` is $`b^{\lambda}`, where $`\lambda = \liminf_{n \to \infty} v(a_n) / n` is
{name}`LinearGrowth.linearGrowthInf`.

This file relates $`\lambda` and the Newton slopes of $`f` to the pointwise convergence radius
$`\operatorname{convergenceRadius}(f, L)` in complete extensions $`L` of $`K`:

* Over _any_ complete nontrivially normed field extension $`L` (even discretely normed, such as
  $`\mathbb{Q}_p`), $`\operatorname{convergenceRadius}(f, L) = 0` if and only if the coefficient
  heights fail to be admissible (not {name}`TauCeti.IsAdmissible`), and
  $`\operatorname{convergenceRadius}(f, L) = \top` if and only if $`\lambda = \top` (for admissible
  infinitely supported $`f`, if and only if the finite Newton slopes are unbounded).
* When $`L` is complete and densely normed (such as $`\mathbb{C}_p`),
  $`\operatorname{convergenceRadius}(f, L)` equals $`b^{\lambda}`, and for admissible infinitely
  supported $`f` it equals $`b` raised to the supremum of the finite unit slopes of the Newton
  polygon {name}`PowerSeries.newtonPolygon` of $`f` with respect to $`v`.
* Over a discretely normed extension $`A` whose nonzero norms are integer powers $`b^m`, whenever
  $`\lambda = t \in \mathbb{R}` is not an integer, the pointwise convergence radius is strictly
  smaller than {name}`PowerSeries.radius` of $`f`, and when $`A` is complete and
  $`b^{\lfloor t \rfloor}` is attained in $`A`, it equals $`b^{\lfloor t \rfloor}`.

## Main results

* {forward}`PowerSeries.convergenceRadius_eq_zero_iff_not_isAdmissible`,
  {forward}`PowerSeries.convergenceRadius_eq_top_iff_linearGrowthInf_eq_top` and
  {forward}`PowerSeries.convergenceRadius_eq_top_iff_iSup_unitSlope_newtonPolygon_eq_top`: vanishing
  and finiteness/infinite pointwise convergence radius in any complete nontrivially normed
  extension.
* {forward}`PowerSeries.convergenceRadius_eq_exp_linearGrowthInf`,
  {forward}`PowerSeries.convergenceRadius_eq_ofReal_rpow` and
  {forward}`PowerSeries.convergenceRadius_eq_exp_iSup_unitSlope_newtonPolygon`: Newton-polygon
  formulas for $`\operatorname{convergenceRadius}(f, L)` in complete densely normed extensions $`L`.
* {forward}`PowerSeries.convergenceRadius_eq_ofReal_zpow_floor` and
  {forward}`PowerSeries.convergenceRadius_lt_radius_of_linearGrowthInf`: rounding down to
  $`b^{\lfloor t \rfloor}` in complete extensions and strict inequality
  $`\operatorname{convergenceRadius}(f, A) < \operatorname{radius}(f)` for non-integral limiting
  slope $`t` when nonzero norms are integer powers of $`b`.

## References

* N. Koblitz, _p-adic Numbers, p-adic Analysis, and Zeta-Functions_, second edition, Graduate
  Texts in Mathematics 58, Springer, 1984, Chapter IV §4.
* M. Lazard, _Les zéros d'une fonction analytique d'une variable sur un corps valué complet_,
  Publications Mathématiques de l'IHÉS 14 (1962), §1.
-/

public section

open TauCeti LinearGrowth
open scoped NNReal ENNReal

namespace PowerSeries

variable {K : Type*} [NormedDivisionRing K] (f : K⟦X⟧)
  (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
  (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))

include hb hv

/-- *The vertical case in extensions.* Over any complete nontrivially normed field {lean}`L` with
isometric {lean}`K`-action, {lean}`f.convergenceRadius L = 0` if and only if the coefficient heights
of {lean}`f` have no real affine lower bound. -/
theorem convergenceRadius_eq_zero_iff_not_isAdmissible (L : Type*) [NontriviallyNormedField L]
    [SMul K L] [NormSMulClass K L] [CompleteSpace L] :
    f.convergenceRadius L = 0 ↔ ¬IsAdmissible fun n ↦ v (coeff n f) := by
  rw [convergenceRadius_eq_zero_iff_radius_eq_zero, radius_eq_zero_iff_not_isAdmissible f v hb hv]

/-- Over any complete nontrivially normed field {lean}`L` with isometric {lean}`K`-action,
{lean}`f.convergenceRadius L = ⊤` if and only if the lower linear growth of the coefficient heights
is $`\top`. -/
theorem convergenceRadius_eq_top_iff_linearGrowthInf_eq_top (L : Type*) [NontriviallyNormedField L]
    [SMul K L] [NormSMulClass K L] [CompleteSpace L] :
    f.convergenceRadius L = ⊤ ↔ (linearGrowthInf fun n ↦ (v (coeff n f)).toEReal) = ⊤ := by
  rw [convergenceRadius_eq_top_iff, isEntire_iff_linearGrowthInf_eq_top f v hb hv]

/-- For admissible, infinitely supported {lean}`f`, its pointwise convergence radius in any complete
nontrivially normed extension {lean}`L` is $`\top` if and only if the finite unit slopes of
{lean}`f.newtonPolygon v` are unbounded. -/
theorem convergenceRadius_eq_top_iff_iSup_unitSlope_newtonPolygon_eq_top (L : Type*)
    [NontriviallyNormedField L] [SMul K L] [NormSMulClass K L] [CompleteSpace L]
    (hf : IsAdmissible fun n ↦ v (coeff n f)) (hinf : {n | coeff n f ≠ 0}.Infinite) :
    f.convergenceRadius L = ⊤ ↔ ⨆ i : finiteEdges (f.newtonPolygon v),
      (unitSlope (f.newtonPolygon v) i : EReal) = ⊤ := by
  rw [convergenceRadius_eq_top_iff, isEntire_iff_iSup_unitSlope_newtonPolygon_eq_top f v hb hv
    hf hinf]

/-- *Pointwise convergence radius from coefficient growth* in a complete densely normed extension
{lean}`L` (such as $`\mathbb{C}_p`): $`\operatorname{convergenceRadius}(f, L) = b^{\lambda}` where
$`\lambda = \liminf v(a_n) / n`.
-/
theorem convergenceRadius_eq_exp_linearGrowthInf (L : Type*) [DenselyNormedField L]
    [SMul K L] [NormSMulClass K L] [CompleteSpace L] :
    f.convergenceRadius L =
      EReal.exp ((linearGrowthInf fun n ↦ (v (coeff n f)).toEReal) * Real.log b) := by
  rw [f.convergenceRadius_eq_radius L, radius_eq_exp_linearGrowthInf f v hb hv]

/-- When the lower linear growth of the coefficient heights is a finite real number {lean}`t`, the
pointwise convergence radius in a complete densely normed extension {lean}`L` is $`b^t`. -/
theorem convergenceRadius_eq_ofReal_rpow (L : Type*) [DenselyNormedField L]
    [SMul K L] [NormSMulClass K L] [CompleteSpace L] {t : ℝ}
    (ht : (linearGrowthInf fun n ↦ (v (coeff n f)).toEReal) = t) :
    f.convergenceRadius L = ENNReal.ofReal (b ^ t) := by
  rw [f.convergenceRadius_eq_radius L, radius_eq_ofReal_rpow f v hb hv ht]

/-- *Pointwise convergence radius from Newton slopes.* For admissible, infinitely supported
{lean}`f`, its pointwise convergence radius in a complete densely normed extension {lean}`L` is
{lean}`b` raised to the supremum of the finite unit slopes of {lean}`f.newtonPolygon v`. -/
theorem convergenceRadius_eq_exp_iSup_unitSlope_newtonPolygon (L : Type*) [DenselyNormedField L]
    [SMul K L] [NormSMulClass K L] [CompleteSpace L]
    (hf : IsAdmissible fun n ↦ v (coeff n f)) (hinf : {n | coeff n f ≠ 0}.Infinite) :
    f.convergenceRadius L = EReal.exp ((⨆ i : finiteEdges (f.newtonPolygon v),
      (unitSlope (f.newtonPolygon v) i : EReal)) * Real.log b) := by
  rw [f.convergenceRadius_eq_radius L, radius_eq_exp_iSup_unitSlope_newtonPolygon f v hb hv hf hinf]

private theorem ofReal_zpow_lt_radius_of_linearGrowthInf {t : ℝ}
    (ht : (linearGrowthInf fun n ↦ (v (coeff n f)).toEReal) = t) {k : ℤ} (hk : (k : ℝ) < t) :
    ENNReal.ofReal (b ^ k) < f.radius := by
  rw [radius_eq_ofReal_rpow f v hb hv ht, ← Real.rpow_intCast]
  exact ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hb) t) |>.mpr
    (Real.rpow_lt_rpow_left_iff hb |>.mpr hk)

private theorem not_isRestricted_zpow_floor_add_one {t : ℝ}
    (ht : (linearGrowthInf fun n ↦ (v (coeff n f)).toEReal) = t) :
    ¬f.IsRestricted (b ^ (⌊t⌋ + 1)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  refine not_isRestricted_of_radius_lt ?_
  rw [Real.eNorm_eq_ofReal (zpow_pos hb0 (⌊t⌋ + 1)).le,
    radius_eq_ofReal_rpow f v hb hv ht, ← Real.rpow_intCast]
  exact ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hb0 _) |>.mpr
    (Real.rpow_lt_rpow_left_iff hb |>.mpr (by exact_mod_cast Int.lt_floor_add_one t))

/-- *Discretely normed extensions round non-integral limiting slopes down.* Let {lean}`A` be a
complete extension whose nonzero norms are integer powers of {lean}`b`. If the lower linear growth
of $`v (a_n)` is a non-integral real number {lean}`t` ($`(\lfloor t\rfloor : \mathbb{R}) < t`) and
{lean}`b ^ ⌊t⌋` is attained as a norm in {lean}`A`, then
{lean}`f.convergenceRadius A = ENNReal.ofReal (b ^ ⌊t⌋)`. -/
theorem convergenceRadius_eq_ofReal_zpow_floor (A : Type*) [SeminormedRing A] [SMul K A]
    [NormSMulClass K A] [NormMulClass A] [CompleteSpace A]
    (hdisc : ∀ y : A, ‖y‖ ≠ 0 → ∃ m : ℤ, ‖y‖ = b ^ m) {t : ℝ}
    (ht : (linearGrowthInf fun n ↦ (v (coeff n f)).toEReal) = t) (hfloor : (⌊t⌋ : ℝ) < t)
    (hatt : ∃ x : A, ‖x‖ = b ^ ⌊t⌋) :
    f.convergenceRadius A = ENNReal.ofReal (b ^ ⌊t⌋) :=
  convergenceRadius_eq_ofReal_of_norm_le_or_le_of_lt_radius
    (zpow_pos (zero_lt_one.trans hb) _).le
    (ofReal_zpow_lt_radius_of_linearGrowthInf f v hb hv ht hfloor) hatt
    (TauCeti.norm_le_zpow_or_zpow_succ_le_of_disc hb hdisc ⌊t⌋)
    (not_isRestricted_zpow_floor_add_one f v hb hv ht)

/-- If every nonzero norm in {lean}`A` is an integer power of {lean}`b` and the lower linear growth
of $`v (a_n)` is a non-integral real number {lean}`t` ($`(\lfloor t\rfloor : \mathbb{R}) < t`), then
{lean}`f.convergenceRadius A < f.radius`. Neither completeness, ultrametricity, nor norm attainment
in {lean}`A` is needed. -/
theorem convergenceRadius_lt_radius_of_linearGrowthInf (A : Type*) [SeminormedRing A] [SMul K A]
    [NormSMulClass K A] [NormMulClass A] (hdisc : ∀ y : A, ‖y‖ ≠ 0 → ∃ m : ℤ, ‖y‖ = b ^ m) {t : ℝ}
    (ht : (linearGrowthInf fun n ↦ (v (coeff n f)).toEReal) = t) (hfloor : (⌊t⌋ : ℝ) < t) :
    f.convergenceRadius A < f.radius :=
  convergenceRadius_lt_radius_of_norm_le_or_le
    (zpow_pos (zero_lt_one.trans hb) _).le
    (TauCeti.norm_le_zpow_or_zpow_succ_le_of_disc hb hdisc ⌊t⌋)
    (ofReal_zpow_lt_radius_of_linearGrowthInf f v hb hv ht hfloor)
    (not_isRestricted_zpow_floor_add_one f v hb hv ht)

end PowerSeries
