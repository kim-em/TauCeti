/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import scripts.DocRoles

set_option doc.verso true

/-!
# Translated Weierstrass coordinates

For a lattice $`\Lambda` ({name}`PeriodPair`) and complex parameters $`t` and $`a_1`, this file
defines the translated Weierstrass coordinates

  $`x(z) = \mathcal{P}(z + t) - \mathcal{P}(t)` ({forward}`PeriodPair.translatedX`),
  $`y(z) = (\mathcal{P}'(z + t) - a_1 x(z)) / 2` ({forward}`PeriodPair.translatedY`),

and proves their basic properties: periodicity, basepoint values, parity/reflection identities at a
half-period $`2 \cdot t \in \Lambda`, analyticity off $`-t + \Lambda`, the differential relation
$`x'(z) = 2 y(z) + a_1 x(z)` for $`z + t \notin \Lambda`, and (at a half-period
$`2 \cdot t \in \Lambda`, for $`z + t, w + t \notin \Lambda`) value separation
$`x(z) = x(w) \leftrightarrow z - w \in \Lambda \lor z + w \in \Lambda`.

## Main definitions

* {forward}`PeriodPair.translatedX`: $`x(z) = \mathcal{P}(z + t) - \mathcal{P}(t)`.
* {forward}`PeriodPair.translatedY`: $`y(z) = (\mathcal{P}'(z + t) - a_1 x(z)) / 2`.

## Main results

* {forward}`PeriodPair.translatedX_zero`, {forward}`PeriodPair.translatedY_zero`: $`x(0) = 0` and
  (for $`2 \cdot t \in \Lambda`) $`y(0) = 0`.
* {forward}`PeriodPair.isOpen_setOf_add_notMem_lattice`: the domain
  $`\{w \mid w + t \notin \Lambda\}` is open.
* {forward}`PeriodPair.translatedX_add_coe`, {forward}`PeriodPair.translatedY_add_coe`:
  $`\Lambda`-periodicity of $`x` and $`y`.
* {forward}`PeriodPair.weierstrassP_neg_add_of_two_mul_mem`,
  {forward}`PeriodPair.derivWeierstrassP_neg_add_of_two_mul_mem`: for $`2 \cdot t \in \Lambda`,
  $`\mathcal{P}(-z + t) = \mathcal{P}(z + t)` and $`\mathcal{P}'(-z + t) = -\mathcal{P}'(z + t)`.
* {forward}`PeriodPair.exists_translatedX_eq`: $`x` takes every value off $`-t + \Lambda`.
* {forward}`PeriodPair.translatedX_neg`, {forward}`PeriodPair.translatedY_add_translatedY_neg`,
  {forward}`PeriodPair.translatedY_sub_translatedY_neg`: for $`2 \cdot t \in \Lambda`,
  $`x(-z) = x(z)`, $`y(z) + y(-z) = -a_1 x(z)`, and (for $`z + t \notin \Lambda`)
  $`y(z) - y(-z) = x'(z)`.
* {forward}`PeriodPair.analyticAt_translatedX`, {forward}`PeriodPair.analyticAt_translatedY`:
  analyticity off $`-t + \Lambda`.
* {forward}`PeriodPair.hasDerivAt_translatedX`, {forward}`PeriodPair.deriv_translatedX`,
  {forward}`PeriodPair.deriv_translatedX_zero`: $`x'(z) = 2 y(z) + a_1 x(z)` for
  $`z + t \notin \Lambda`, and $`x'(0) = 0` when $`t \notin \Lambda` and $`2 \cdot t \in \Lambda`.
* {forward}`PeriodPair.hasDerivAt_translatedY`: $`y' = 1 + 3x^2 - a_1y` under the two normalization
  equations.
* {forward}`PeriodPair.hasDerivAt_translatedY_zero`: $`y'(0) = 1` at a half-period with
  $`\mathcal{P}''(t) = 2`, for any $`a_1`.
* {forward}`PeriodPair.translatedX_eq_translatedX_iff`,
  {forward}`PeriodPair.translatedX_eq_zero_iff`: value separation and zero set of $`x` at a
  half-period $`2 \cdot t \in \Lambda` off $`-t + \Lambda`.

## Provenance

Parity and reflection identities adapted from the source's parity lemma for the translated
$`x`-coordinate and the source's reflection lemma for $`y(z) - y(-z)` in
[grh/src/Lib/CM/Integrality/IntegralSections.lean][IntegralSections] and
[grh/src/Lib/CM/FormalGroup/IntegralParameter.lean][IntegralParameter] of the
[grh-lean](https://github.com/lsernau/grh-lean) repository (commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from the source's CM lattices
$`\operatorname{CMLattice}(d)` to an arbitrary {name}`PeriodPair`. The differential equation for
$`y` follows the source's differential equation lemma for the translated $`y`-coordinate in
[grh/src/Lib/CM/Sigma/ThetaSections.lean][ThetaSections] at the same revision.
{forward}`PeriodPair.exists_translatedX_eq` follows the source's surjectivity lemma for the
translated $`x`-coordinate in [grh/src/Lib/CM/Integrality/IntegralSections.lean][IntegralSections]
at the same revision.

[IntegralSections]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/IntegralSections.lean
[IntegralParameter]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/IntegralParameter.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ThetaSections]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean
-/

public section

namespace PeriodPair

/-- The translated $`x`-coordinate $`x(z) = \mathcal{P}(z + t) - \mathcal{P}(t)` of a pointed
lattice. -/
noncomputable def translatedX (L : PeriodPair) (t z : ℂ) : ℂ :=
  ℘[L] (z + t) - ℘[L] t

/-- Entry formula for {name}`PeriodPair.translatedX`. -/
@[simp]
theorem translatedX_apply (L : PeriodPair) (t z : ℂ) :
    L.translatedX t z = ℘[L] (z + t) - ℘[L] t := by
  rfl

/-- The translated $`y`-coordinate $`y(z) = (\mathcal{P}'(z + t) - a_1 x(z)) / 2` of a pointed
lattice. -/
noncomputable def translatedY (L : PeriodPair) (t a₁ z : ℂ) : ℂ :=
  (℘'[L] (z + t) - a₁ * L.translatedX t z) / 2

/-- Entry formula for {name}`PeriodPair.translatedY`. -/
@[simp]
theorem translatedY_apply (L : PeriodPair) (t a₁ z : ℂ) :
    L.translatedY t a₁ z = (℘'[L] (z + t) - a₁ * L.translatedX t z) / 2 := by
  rfl

/-- For $`z + t \notin \Lambda`, $`x` = {lean}`L.translatedX t` has derivative $`2 y + a_1 x` at
{lean}`z`.
-/
theorem hasDerivAt_translatedX (L : PeriodPair) {t z : ℂ} (a₁ : ℂ) (hzt : z + t ∉ L.lattice) :
    HasDerivAt (L.translatedX t) (2 * L.translatedY t a₁ z + a₁ * L.translatedX t z) z := by
  have hderiv : HasDerivAt (L.translatedX t) (℘'[L] (z + t)) z :=
    L.hasDerivAt_weierstrassP_add_sub hzt
  convert hderiv using 1
  simp only [translatedY_apply]
  ring

/-- For $`z + t \notin \Lambda`, $`x` = {lean}`L.translatedX t` satisfies $`x' = 2 y + a_1 x`. -/
theorem deriv_translatedX (L : PeriodPair) {t z : ℂ} (a₁ : ℂ) (hzt : z + t ∉ L.lattice) :
    deriv (L.translatedX t) z = 2 * L.translatedY t a₁ z + a₁ * L.translatedX t z :=
  (L.hasDerivAt_translatedX a₁ hzt).deriv

/-- Under the two normalization equations, $`y` = {lean}`L.translatedY t a₁` has derivative
$`1 + 3x^2 - a_1y` off the translated lattice. The point {lean}`t` need not be a half-period. -/
theorem hasDerivAt_translatedY (L : PeriodPair) {t z a₁ : ℂ}
    (hg₂ : L.g₂ = 12 * ℘[L] t ^ 2 - 4) (ha₁ : a₁ ^ 2 = 12 * ℘[L] t)
    (hzt : z + t ∉ L.lattice) :
    HasDerivAt (L.translatedY t a₁)
      (1 + 3 * L.translatedX t z ^ 2 - a₁ * L.translatedY t a₁ z) z := by
  have hy := ((L.hasDerivAt_derivWeierstrassP hzt).comp_add_const z t).fun_sub
    ((L.hasDerivAt_translatedX a₁ hzt).const_mul a₁)
  rw [funext (L.translatedY_apply t a₁)]
  convert hy.div_const 2 using 1
  simp only [translatedY_apply, translatedX_apply]
  linear_combination hg₂ / 4 + (℘[L] (z + t) - ℘[L] t) * ha₁ / 2

/-- {lean}`L.translatedX t` vanishes at $`0`. -/
theorem translatedX_zero (L : PeriodPair) (t : ℂ) : L.translatedX t 0 = 0 := by
  simp

/-- {lean}`L.translatedX t` is periodic with respect to {lean}`L.lattice`. -/
theorem translatedX_add_coe (L : PeriodPair) (t z : ℂ) (l : L.lattice) :
    L.translatedX t (z + l) = L.translatedX t z := by
  rw [translatedX_apply, translatedX_apply, add_right_comm, L.weierstrassP_add_coe]

/-- {lean}`L.translatedY t a₁` is periodic with respect to {lean}`L.lattice`. -/
theorem translatedY_add_coe (L : PeriodPair) (t a₁ z : ℂ) (l : L.lattice) :
    L.translatedY t a₁ (z + l) = L.translatedY t a₁ z := by
  rw [translatedY_apply, translatedY_apply, add_right_comm, L.derivWeierstrassP_add_coe,
    L.translatedX_add_coe]

/-- At a half-period $`2 \cdot t \in \Lambda`, $`\mathcal{P}(-z + t) = \mathcal{P}(z + t)`. -/
theorem weierstrassP_neg_add_of_two_mul_mem (L : PeriodPair) {t : ℂ}
    (h2t : 2 * t ∈ L.lattice) (z : ℂ) : ℘[L] (-z + t) = ℘[L] (z + t) := by
  rw [show -z + t = -(z + t) + (⟨2 * t, h2t⟩ : L.lattice) by ring,
    L.weierstrassP_add_coe, L.weierstrassP_neg]

/-- At a half-period $`2 \cdot t \in \Lambda`, $`\mathcal{P}'(-z + t) = -\mathcal{P}'(z + t)`. -/
theorem derivWeierstrassP_neg_add_of_two_mul_mem (L : PeriodPair) {t : ℂ}
    (h2t : 2 * t ∈ L.lattice) (z : ℂ) : ℘'[L] (-z + t) = -℘'[L] (z + t) := by
  rw [show -z + t = -(z + t) + (⟨2 * t, h2t⟩ : L.lattice) by ring,
    L.derivWeierstrassP_add_coe, L.derivWeierstrassP_neg]

/-- The translated coordinate $`x` = {lean}`L.translatedX t` takes every value at a point $`z` with
$`z + t \notin \Lambda`. -/
theorem exists_translatedX_eq (L : PeriodPair) (t c : ℂ) :
    ∃ z, z + t ∉ L.lattice ∧ L.translatedX t z = c := by
  obtain ⟨w, hw, hw_eq⟩ := L.exists_weierstrassP_eq (c + ℘[L] t)
  exact ⟨w - t, by simpa using hw, by simp [hw_eq]⟩

/-- At a half-period $`2 \cdot t \in \Lambda`, {lean}`L.translatedX t` is an even function. -/
theorem translatedX_neg (L : PeriodPair) {t : ℂ} (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.translatedX t (-z) = L.translatedX t z := by
  rw [translatedX_apply, translatedX_apply, L.weierstrassP_neg_add_of_two_mul_mem h2t]

/-- At a half-period $`2 \cdot t \in \Lambda`, $`y(z) + y(-z) = -a_1 x(z)`. -/
theorem translatedY_add_translatedY_neg (L : PeriodPair) {t : ℂ} (a₁ : ℂ)
    (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.translatedY t a₁ z + L.translatedY t a₁ (-z) = -a₁ * L.translatedX t z := by
  rw [translatedY_apply, translatedY_apply, L.translatedX_neg h2t,
    L.derivWeierstrassP_neg_add_of_two_mul_mem h2t]
  ring

/-- At a half-period $`2 \cdot t \in \Lambda`, {lean}`L.translatedY t a₁` vanishes at $`0`. -/
theorem translatedY_zero (L : PeriodPair) {t : ℂ} (a₁ : ℂ) (h2t : 2 * t ∈ L.lattice) :
    L.translatedY t a₁ 0 = 0 := by
  have h := L.translatedY_add_translatedY_neg a₁ h2t 0
  rw [neg_zero, L.translatedX_zero] at h
  linear_combination h / 2

/-- At a half-period $`2 \cdot t \in \Lambda` and $`z + t \notin \Lambda`, $`y(z) - y(-z) = x'(z)`.
-/
theorem translatedY_sub_translatedY_neg (L : PeriodPair) {t z : ℂ} (a₁ : ℂ)
    (h2t : 2 * t ∈ L.lattice) (hzt : z + t ∉ L.lattice) :
    L.translatedY t a₁ z - L.translatedY t a₁ (-z) = deriv (L.translatedX t) z := by
  rw [L.deriv_translatedX a₁ hzt]
  linear_combination -L.translatedY_add_translatedY_neg a₁ h2t z

/-- The set of points $`w` with $`w + t \notin \Lambda`, where the translated coordinates are
analytic, is open. -/
theorem isOpen_setOf_add_notMem_lattice (L : PeriodPair) (t : ℂ) :
    IsOpen {w : ℂ | w + t ∉ L.lattice} :=
  L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)

/-- {lean}`L.translatedX t` is analytic at every {lean}`z` with $`z + t \notin \Lambda`. -/
theorem analyticAt_translatedX (L : PeriodPair) {t z : ℂ} (hzt : z + t ∉ L.lattice) :
    AnalyticAt ℂ (L.translatedX t) z := by
  have hadd : AnalyticAt ℂ (fun w ↦ w + t) z := analyticAt_id.add analyticAt_const
  exact (AnalyticAt.comp (f := fun w ↦ w + t) (L.analyticOnNhd_weierstrassP (z + t) hzt) hadd).sub
    analyticAt_const

/-- {lean}`L.translatedY t a₁` is analytic at every {lean}`z` with $`z + t \notin \Lambda`. -/
theorem analyticAt_translatedY (L : PeriodPair) {t z : ℂ} (a₁ : ℂ) (hzt : z + t ∉ L.lattice) :
    AnalyticAt ℂ (L.translatedY t a₁) z := by
  have hadd : AnalyticAt ℂ (fun w ↦ w + t) z := analyticAt_id.add analyticAt_const
  have h1 : AnalyticAt ℂ (fun w ↦ ℘'[L] (w + t)) z :=
    AnalyticAt.comp (f := fun w ↦ w + t) (L.analyticOnNhd_derivWeierstrassP (z + t) hzt) hadd
  exact (h1.sub (analyticAt_const.mul (L.analyticAt_translatedX hzt))).div_const

/-- For a point {lean}`t` of exact order two ($`t \notin \Lambda`, $`2 \cdot t \in \Lambda`),
{lean}`deriv (L.translatedX t) 0 = 0`. -/
theorem deriv_translatedX_zero (L : PeriodPair) {t : ℂ} (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) : deriv (L.translatedX t) 0 = 0 := by
  rw [L.deriv_translatedX 0 (by simpa using ht), L.translatedY_zero 0 h2t]
  ring

/-- At a half-period normalized by $`\mathcal{P}''(t) = 2`, the translated $`y`-coordinate has
derivative $`1` at $`0` for any choice of {lean}`a₁`. -/
theorem hasDerivAt_translatedY_zero (L : PeriodPair) {t a₁ : ℂ} (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) (hg₂ : L.g₂ = 12 * ℘[L] t ^ 2 - 4) :
    HasDerivAt (L.translatedY t a₁) 1 0 := by
  have hp : HasDerivAt ℘'[L] 2 (0 + t) := by
    rw [zero_add, ← L.deriv_derivWeierstrassP_eq_two ht hg₂]
    exact (L.hasDerivAt_derivWeierstrassP ht).differentiableAt.hasDerivAt
  have hx := (L.analyticAt_translatedX (z := 0) (by simpa using ht)).differentiableAt.hasDerivAt
  rw [L.deriv_translatedX_zero ht h2t] at hx
  rw [funext (L.translatedY_apply t a₁)]
  convert (((hp.comp_add_const 0 t).fun_sub (hx.const_mul a₁)).div_const 2) using 1
  norm_num

/-- At a half-period $`2 \cdot t \in \Lambda`, $`x(z) = x(w)` holds off $`-t + \Lambda` if and only
if $`z - w \in \Lambda` or $`z + w \in \Lambda`. -/
theorem translatedX_eq_translatedX_iff (L : PeriodPair) {t z w : ℂ} (h2t : 2 * t ∈ L.lattice)
    (hz : z + t ∉ L.lattice) (hw : w + t ∉ L.lattice) :
    L.translatedX t z = L.translatedX t w ↔ z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
  rw [translatedX_apply, translatedX_apply, sub_left_inj, L.weierstrassP_eq_weierstrassP_iff hz hw]
  have hsub : z + t - (w + t) = z - w := by ring
  have hadd : z + t + (w + t) = (z + w) + 2 * t := by ring
  rw [hsub, hadd, L.lattice.add_mem_iff_left h2t]

/-- For a point {lean}`t` of exact order two ($`t \notin \Lambda`, $`2 \cdot t \in \Lambda`),
$`x(z) = 0` holds off $`-t + \Lambda` if and only if $`z \in \Lambda`. -/
theorem translatedX_eq_zero_iff (L : PeriodPair) {t z : ℂ} (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) (hz : z + t ∉ L.lattice) :
    L.translatedX t z = 0 ↔ z ∈ L.lattice := by
  rw [← L.translatedX_zero t, L.translatedX_eq_translatedX_iff h2t hz (by simpa using ht)]
  simp

end PeriodPair
