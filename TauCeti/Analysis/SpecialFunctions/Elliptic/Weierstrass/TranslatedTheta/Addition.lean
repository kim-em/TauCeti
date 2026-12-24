/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod
import scripts.DocRoles

set_option doc.verso true

/-!
# Addition and duplication of the translated theta function at a half-period

Let $`\Lambda` be the lattice of a period pair $`L`, $`\sigma` = {name}`PeriodPair.reducedSigma` of
$`L` its reduced sigma function and $`t` a point of order two of $`\mathbb{C} / \Lambda`
($`t \notin \Lambda`, $`2 t \in \Lambda`). The translated theta function $`\theta` =
{name}`PeriodPair.translatedTheta` of $`L` at $`t`,
$`\theta(z) = \exp(-(\pi / A) \operatorname{conj}(t) z) \sigma(z + t) / \sigma(t)`, is the
normalised twisted translate of $`\sigma` by $`t`. Write $`e = \mathcal{P} (t)` and
$`c = 3 e^2 - g_2 / 4`, which is $`\mathcal{P}'' (t) / 2`. This file transfers the addition and
duplication formulas of $`\sigma` to the pair $`(\theta, \sigma)`:

* $`\theta (z)^2 = (\mathcal{P} (z) - e) \sigma (z)^2` for $`z \notin \Lambda`
  ({forward}`PeriodPair.translatedTheta_sq`), and
  $`(\mathcal{P} (z + t) - e) \theta (z)^2 = c \sigma (z)^2` for $`z + t \notin \Lambda`
  ({forward}`PeriodPair.weierstrassP_add_sub_mul_translatedTheta_sq`); so the coordinate
  $`x (z) = \mathcal{P} (z + t) - e` is $`c \sigma^2 / \theta^2`;
* the *addition formula*
  $`\theta (z + w) \theta (z - w) = \theta (z)^2 \theta (w)^2 - c \sigma (z)^2 \sigma (w)^2`
  ({forward}`PeriodPair.translatedTheta_add_mul_translatedTheta_sub`), for all $`z`, $`w`;
* the *duplication formulas* $`\theta (2 z) = \theta (z)^4 - c \sigma (z)^4`
  ({forward}`PeriodPair.translatedTheta_two_mul`) and
  $`\sigma (2 z)^2 = 4 \theta (z)^2 \sigma (z)^2 (\theta (z)^4 + 3 e \theta (z)^2 \sigma (z)^2 + c \sigma (z)^4)`
  ({forward}`PeriodPair.reducedSigma_two_mul_sq`), for all $`z`; and $`\sigma (2 z)` itself, not
  only its square: $`\sigma (2 z) = c_0^4 \mathcal{P}' (z + t) \theta (z)^4`
  ({forward}`PeriodPair.reducedSigma_two_mul_eq_mul_translatedTheta_pow_four`, the duplication
  formula $`\sigma (2 z) = -\mathcal{P}' (z) \sigma (z)^4` read at $`z + t`) and
  $`c \sigma (2 z) = \mathcal{P}' (z + t) \theta (z)^4`
  ({forward}`PeriodPair.mul_reducedSigma_two_mul`), with $`c_0` as below;
* for $`c_0 = (T_t \sigma) (0)`, the twisted translate of $`\sigma` at $`0`, so that
  $`T_t \sigma = c_0 \theta`
  ({name}`PeriodPair.twistedTranslate_reducedSigma_eq_smul_translatedTheta`):
  $`c_0 T_t \theta = -\sigma` ({forward}`PeriodPair.smul_twistedTranslate_translatedTheta`) and
  $`c_0^4 c = 1` ({forward}`PeriodPair.twistedTranslate_reducedSigma_zero_pow_four_mul_eq_one`).

So doubling $`z \mapsto 2 z` acts on the pair $`(\theta (z)^2, \sigma (z)^2)` by binary quartic
forms: these are the homogenised duplication formulas of $`\mathbb{C} / \Lambda`, with its origin
$`0`, in the coordinate $`X = \theta^2 / \sigma^2 = \mathcal{P} - e`, whose pole is at $`0`. For a
lattice scaled so that $`\mathcal{P}'' (t) = 2`, $`c = 1` and $`(X, \mathcal{P}' / 2 - a_1 X / 2)`
lies on the curve $`y^2 + a_1 x y = x^3 + x` with $`a_1^2 = 12 e`. The coordinate
$`x = c / X = c \sigma^2 / \theta^2 = \mathcal{P} (z + t) - e` is a different function, with its
pole at $`t`; $`X \mapsto c / X` is the translation by $`t`, not a change of origin, so in $`x` the
forms describe $`x (z) \mapsto x (2 z)` rather than doubling for the origin $`t`. At torsion points
the forms drive the integrality of the values of $`\theta` and $`\sigma`.

The constant $`c` is identified through a second point of order two $`u`: evaluating the second
identity at $`u` gives $`c = (e - \mathcal{P} (u)) (e - \mathcal{P} (u + t))`, which is
$`3 e^2 - g_2 / 4` because the three values of {forward_lean}`℘` at the points of order two are the
roots of $`4 X^3 - g_2 X - g_3`.

## References

* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, Graduate Texts in
  Mathematics 151, Springer, 1994, §I.5 (the sigma function and its addition formula).
* NIST Digital Library of Mathematical Functions, §23.10 (addition and duplication formulas for
  $`\sigma` and {forward_lean}`℘`).
* The statements follow the source's lemma on the square of theta, its lemma on the product of theta
  at a sum and at a difference, its duplication lemma for theta, its lemma on the square of sigma at
  a double, its duplication lemma for sigma and its lemma on the fourth power of the twisted
  translate of sigma at zero in [Lib/CM/Sigma/ThetaSections.lean][ThetaSections] and
  [Lib/CM/Integrality/Doubling.lean][Doubling] of the folder grh of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, there for
  a lattice normalised by $`\mathcal{P}'' (t) = 2`.

[ThetaSections]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean
[Doubling]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/Doubling.lean
-/

public section

open Complex TauCeti

namespace PeriodPair

variable (L : PeriodPair) {t : ℂ}

/-! ### Translation by a half-period -/

/-- Translating $`\sigma` by the period {lean}`2 * t` of a half-period $`t \notin \Lambda`. -/
private theorem reducedSigma_add_two_mul (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.reducedSigma (z + 2 * t) =
      -(exp ((ZLattice.sigmaSignData L.lattice).form t z) *
        exp ((ZLattice.sigmaSignData L.lattice).form t t)) ^ 2 * L.reducedSigma z := by
  have h := L.reducedSigma_add_coe_of_div_two_notMem z (l := ⟨2 * t, h2t⟩) (by simpa using ht)
  rw [h, ← exp_add, ← exp_natCast_mul]
  simp only [ZLattice.form_sigmaSignData_apply, map_mul, map_ofNat]
  congr 3
  push_cast
  ring

/-- $`\sigma(z + t) = \exp((\pi / A) \operatorname{conj}(t) z) \sigma(t) \theta(z)` for
$`t \notin \Lambda`. -/
private theorem reducedSigma_add_eq_mul_translatedTheta (ht : t ∉ L.lattice) (z : ℂ) :
    L.reducedSigma (z + t) = exp ((ZLattice.sigmaSignData L.lattice).form t z) *
      L.reducedSigma t * L.translatedTheta t z := by
  have hσ : L.reducedSigma t ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp ht
  rw [translatedTheta_def, exp_neg]
  field_simp

/-- At a half-period $`t \notin \Lambda`,
$`\theta(z + t) = -\exp((\pi / A) \overline{t} z) \exp((\pi / A) |t|^2) \sigma(z) / \sigma(t)`. -/
private theorem translatedTheta_add_self (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.translatedTheta t (z + t) =
      -(exp ((ZLattice.sigmaSignData L.lattice).form t z) *
        exp ((ZLattice.sigmaSignData L.lattice).form t t) * L.reducedSigma z /
          L.reducedSigma t) := by
  have hσ : L.reducedSigma t ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp ht
  rw [translatedTheta_def, add_assoc, ← two_mul, L.reducedSigma_add_two_mul ht h2t, map_add,
    exp_neg, exp_add]
  field_simp

/-- *$`c_0 T_t \theta = -\sigma`.* At a half-period $`t \notin \Lambda`, the twisted translate by
{lean}`t` of the translated theta function is $`-\sigma`, up to the factor
$`c_0 = (T_t \sigma) (0)`: indeed $`c_0 T_t \theta = T_t (T_t \sigma)` is the twisted translate of
$`\sigma` by the period {lean}`2 * t`, on which $`\sigma` has the sign $`-1`. -/
theorem smul_twistedTranslate_translatedTheta (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0 •
        (ZLattice.sigmaSignData L.lattice).twistedTranslate t (L.translatedTheta t) =
      -L.reducedSigma := by
  have hsign : (ZLattice.sigmaSignData L.lattice).semichar ⟨2 * t, h2t⟩ = -1 := by
    rw [ZLattice.semichar_sigmaSignData]
    exact ZLattice.sigmaSign_of_div_two_notMem (by simpa using ht)
  have h := AppellHumbertData.twistedTranslate_eq_smul_of_mem_thetaSpace
    L.reducedSigma_mem_thetaSpace_sigmaSignData ⟨2 * t, h2t⟩
  rw [hsign] at h
  rw [← map_smul, ← L.twistedTranslate_reducedSigma_eq_smul_translatedTheta ht,
    AppellHumbertData.twistedTranslate_twistedTranslate, AppellHumbertData.riemannForm_self,
    ← two_mul]
  simpa using h

/-- At a half-period $`t \notin \Lambda`,
$`T_u(\sigma) = -((T_t(\sigma))(0) \cdot \exp(-\pi(i, E, (u, t)))) \cdot T_{u + t}(\theta)` for all
$`u : \mathbb{C}`. -/
theorem twistedTranslate_reducedSigma (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (u : ℂ) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate u L.reducedSigma =
      -((ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0 *
          exp (-(Real.pi * I * (ZLattice.sigmaSignData L.lattice).riemannForm u t))) •
        (ZLattice.sigmaSignData L.lattice).twistedTranslate (u + t) (L.translatedTheta t) := by
  have h := congrArg ((ZLattice.sigmaSignData L.lattice).twistedTranslate u)
    (L.smul_twistedTranslate_translatedTheta ht h2t)
  rw [map_neg, map_smul, AppellHumbertData.twistedTranslate_twistedTranslate, smul_smul] at h
  rw [← neg_neg ((ZLattice.sigmaSignData L.lattice).twistedTranslate u L.reducedSigma), ← h,
    neg_smul]

/-! ### The squares of $`\theta` and $`\sigma` -/

/-- *$`\theta^2 = (\mathcal{P} - \mathcal{P} (t)) \sigma^2`.* At a half-period $`t \notin \Lambda`,
$`\theta (z)^2 = (\mathcal{P} (z) - \mathcal{P} (t)) \sigma (z)^2` for every $`z \notin \Lambda`.
This is the addition formula of $`\sigma` at the pair $`(z, t)`. -/
theorem translatedTheta_sq (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) {z : ℂ}
    (hz : z ∉ L.lattice) :
    L.translatedTheta t z ^ 2 = (℘[L] z - ℘[L] t) * L.reducedSigma z ^ 2 := by
  have hσ : L.reducedSigma t ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp ht
  have hadd := L.reducedSigma_add_mul_reducedSigma_sub hz ht
  have hshift := L.reducedSigma_add_two_mul ht h2t (z - t)
  rw [two_mul, sub_add_add_cancel, map_sub, exp_sub,
    div_mul_cancel₀ _ (exp_ne_zero _)] at hshift
  rw [translatedTheta_def, exp_neg]
  field_simp
  linear_combination L.reducedSigma (z + t) * hshift -
    exp ((ZLattice.sigmaSignData L.lattice).form t z) ^ 2 * hadd

/-- The relation
$`(\mathcal{P}(z + t) - \mathcal{P}(t)) \theta(z)^2 \sigma(t)^4 = \exp((\pi / A) |t|^2)^2 \sigma(z)^2`,
the square of $`\theta` at $`z + t` rewritten through the translation by {lean}`t`. -/
private theorem weierstrassP_add_sub_mul_translatedTheta_sq_mul (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) {z : ℂ} (hzt : z + t ∉ L.lattice) :
    (℘[L] (z + t) - ℘[L] t) * L.translatedTheta t z ^ 2 * L.reducedSigma t ^ 4 =
      exp ((ZLattice.sigmaSignData L.lattice).form t t) ^ 2 * L.reducedSigma z ^ 2 := by
  have hσ : L.reducedSigma t ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp ht
  have h := L.translatedTheta_sq ht h2t hzt
  rw [L.translatedTheta_add_self ht h2t, L.reducedSigma_add_eq_mul_translatedTheta ht] at h
  field_simp at h
  linear_combination -h

/-- The constant $`\exp((\pi / A) |t|^2)^2` is $`(3 \mathcal{P} (t)^2 - g_2 / 4) \sigma (t)^4`:
evaluate the previous relation at a second point of order two $`u`, where $`\mathcal{P} (u + t)` is
the third root of $`4 X^3 - g_2 X - g_3`. -/
private theorem exp_form_self_sq (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) :
    exp ((ZLattice.sigmaSignData L.lattice).form t t) ^ 2 =
      (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma t ^ 4 := by
  obtain ⟨u, hu, h2u, hut⟩ := L.exists_notMem_two_mul_mem_sub_notMem t
  have hσu : L.reducedSigma u ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp hu
  have hut' : u + t ∉ L.lattice := L.add_notMem_lattice_of_sub_notMem h2t hut
  have htu : t - u ∉ L.lattice := fun h ↦ hut (by simpa using neg_mem h)
  have h2ut : 2 * (u + t) ∈ L.lattice := by rw [mul_add]; exact add_mem h2u h2t
  have h₁₃ : t - (u + t) ∉ L.lattice := fun h ↦ hu (by simpa using neg_mem h)
  have h₂₃ : u - (u + t) ∉ L.lattice := fun h ↦ ht (by simpa using neg_mem h)
  have hc := L.deriv_derivWeierstrassP_eq_mul ht hu hut' h2t h2u h2ut htu h₁₃ h₂₃
  rw [L.deriv_derivWeierstrassP ht] at hc
  have h := L.weierstrassP_add_sub_mul_translatedTheta_sq_mul ht h2t hut'
  rw [L.translatedTheta_sq ht h2t hu] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hσu)
  linear_combination -h - L.reducedSigma u ^ 2 * L.reducedSigma t ^ 4 * hc / 2

/-- *$`c_0^4 (3 \mathcal{P} (t)^2 - g_2 / 4) = 1`.* At a half-period $`t \notin \Lambda`, the fourth
power of $`c_0 = (T_t \sigma) (0)` is the inverse of
$`3 \mathcal{P} (t)^2 - g_2 / 4 = \mathcal{P}'' (t) / 2`. -/
theorem twistedTranslate_reducedSigma_zero_pow_four_mul_eq_one (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0 ^ 4 *
      (3 * ℘[L] t ^ 2 - L.g₂ / 4) = 1 := by
  have h := L.exp_form_self_sq ht h2t
  rw [← add_halves ((ZLattice.sigmaSignData L.lattice).form t t), exp_add] at h
  simp only [AppellHumbertData.twistedTranslate_apply, map_zero, zero_add, exp_neg]
  field_simp
  linear_combination -4 * h

/-- *$`(\mathcal{P}(z + t) - \mathcal{P}(t)) \theta^2 = (3 \mathcal{P}(t)^2 - g_2 / 4) \sigma^2`.*
At a half-period $`t \notin \Lambda`, the coordinate
$`x (z) = \mathcal{P} (z + t) - \mathcal{P} (t)` satisfies
$`x (z) \theta (z)^2 = (3 \mathcal{P} (t)^2 - g_2 / 4) \sigma (z)^2` for every {lean}`z` with
$`z + t \notin \Lambda`. -/
theorem weierstrassP_add_sub_mul_translatedTheta_sq (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice)
    {z : ℂ} (hzt : z + t ∉ L.lattice) :
    (℘[L] (z + t) - ℘[L] t) * L.translatedTheta t z ^ 2 =
      (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma z ^ 2 := by
  have hσ : L.reducedSigma t ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp ht
  apply mul_left_cancel₀ (pow_ne_zero 4 hσ)
  linear_combination L.weierstrassP_add_sub_mul_translatedTheta_sq_mul ht h2t hzt +
    L.reducedSigma z ^ 2 * L.exp_form_self_sq ht h2t

/-! ### Addition and duplication -/

/-- The addition formula off the exceptional sets, from the addition formula of $`\sigma` at
$`(z + t, w)`. -/
private theorem translatedTheta_add_mul_translatedTheta_sub_of_notMem (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) {z w : ℂ} (hzt : z + t ∉ L.lattice) (hw : w ∉ L.lattice) :
    L.translatedTheta t (z + w) * L.translatedTheta t (z - w) =
      L.translatedTheta t z ^ 2 * L.translatedTheta t w ^ 2 -
        (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma z ^ 2 * L.reducedSigma w ^ 2 := by
  have hσ : L.reducedSigma t ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp ht
  have hadd := L.reducedSigma_add_mul_reducedSigma_sub hzt hw
  rw [L.reducedSigma_add_eq_mul_translatedTheta ht] at hadd
  have hθw := L.translatedTheta_sq ht h2t hw
  have hx := L.weierstrassP_add_sub_mul_translatedTheta_sq ht h2t hzt
  rw [translatedTheta_def, translatedTheta_def, add_right_comm, sub_add_eq_add_sub, map_add,
    map_sub, exp_neg, exp_neg, exp_add, exp_sub]
  field_simp
  linear_combination 4 * hadd - 4 *
    exp ((ZLattice.sigmaSignData L.lattice).form t z) ^ 2 * L.reducedSigma t ^ 2 *
      (L.translatedTheta t z ^ 2 * hθw + L.reducedSigma w ^ 2 * hx)

/-- *The addition formula of the translated theta function.* At a half-period $`t \notin \Lambda`,
$`\theta (z + w) \theta (z - w) = \theta (z)^2 \theta (w)^2 - (3 \mathcal{P} (t)^2 - g_2 / 4) \sigma (z)^2 \sigma (w)^2`
for all {lean}`z`, {lean}`w`. -/
theorem translatedTheta_add_mul_translatedTheta_sub (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) (z w : ℂ) :
    L.translatedTheta t (z + w) * L.translatedTheta t (z - w) =
      L.translatedTheta t z ^ 2 * L.translatedTheta t w ^ 2 -
        (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma z ^ 2 * L.reducedSigma w ^ 2 := by
  have hθ := (L.differentiable_translatedTheta t).continuous
  have hσ := L.differentiable_reducedSigma.continuous
  -- first for `z + t ∉ Λ` and all `w`, by continuity in `w`
  have hz {z : ℂ} (hzt : z + t ∉ L.lattice) (w : ℂ) :
      L.translatedTheta t (z + w) * L.translatedTheta t (z - w) =
        L.translatedTheta t z ^ 2 * L.translatedTheta t w ^ 2 -
          (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma z ^ 2 * L.reducedSigma w ^ 2 :=
    congrFun (L.eq_of_eqOn_compl_lattice (by fun_prop) (by fun_prop)
      fun _ hw ↦ L.translatedTheta_add_mul_translatedTheta_sub_of_notMem ht h2t hzt hw) w
  -- then for all `z`, by continuity in `z`
  have h := congrFun (L.eq_of_eqOn_compl_lattice
    (f := fun x ↦ L.translatedTheta t (x - t + w) * L.translatedTheta t (x - t - w))
    (g := fun x ↦ L.translatedTheta t (x - t) ^ 2 * L.translatedTheta t w ^ 2 -
      (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma (x - t) ^ 2 * L.reducedSigma w ^ 2)
    (by fun_prop) (by fun_prop) fun x hx ↦ hz (by simpa using hx) w) (z + t)
  simpa using h

/-- *The duplication formula of the translated theta function.* At a half-period
$`t \notin \Lambda`, $`\theta (2 z) = \theta (z)^4 - (3 \mathcal{P} (t)^2 - g_2 / 4) \sigma (z)^4`
for every {lean}`z`. -/
theorem translatedTheta_two_mul (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.translatedTheta t (2 * z) =
      L.translatedTheta t z ^ 4 - (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma z ^ 4 := by
  have h := L.translatedTheta_add_mul_translatedTheta_sub ht h2t z z
  rw [sub_self, L.translatedTheta_zero ht, mul_one, ← two_mul] at h
  linear_combination h

/-- *The duplication formula of $`\sigma` in terms of $`\theta`.* At a half-period
$`t \notin \Lambda`,
$`\sigma (2 z)^2 = 4 \theta (z)^2 \sigma (z)^2 (\theta (z)^4 + 3 \mathcal{P} (t) \theta (z)^2 \sigma (z)^2 + (3 \mathcal{P} (t)^2 - g_2 / 4) \sigma (z)^4)`
for every {lean}`z`. -/
theorem reducedSigma_two_mul_sq (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.reducedSigma (2 * z) ^ 2 =
      4 * L.translatedTheta t z ^ 2 * L.reducedSigma z ^ 2 *
        (L.translatedTheta t z ^ 4 + 3 * ℘[L] t * L.translatedTheta t z ^ 2 * L.reducedSigma z ^ 2 +
          (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma z ^ 4) := by
  rw [L.reducedSigma_two_mul]
  by_cases hz : z ∈ L.lattice
  · simp [L.reducedSigma_eq_zero_iff.mpr hz]
  have hθ := L.translatedTheta_sq ht h2t hz
  have hθ4 : L.translatedTheta t z ^ 4 = ((℘[L] z - ℘[L] t) * L.reducedSigma z ^ 2) ^ 2 := by
    rw [← hθ, ← pow_mul]
  rw [hθ4, hθ]
  linear_combination L.reducedSigma z ^ 8 * (L.derivWeierstrassP_sq z hz +
    L.weierstrassP_cubic_eq_zero ht h2t)

/-- *The duplication formula of $`\sigma` in terms of $`\theta`.* At a half-period
$`t \notin \Lambda`, with $`c_0 = (T_t \sigma) (0)`,
$`\sigma (2 z) = c_0^4 \mathcal{P}' (z + t) \theta (z)^4` for every {lean}`z`. -/
theorem reducedSigma_two_mul_eq_mul_translatedTheta_pow_four (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.reducedSigma (2 * z) =
      (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0 ^ 4 *
        ℘'[L] (z + t) * L.translatedTheta t z ^ 4 := by
  -- the transformation law of `σ` for the period `2 t`, at the point `2 z`
  have hper := L.reducedSigma_add_two_mul ht h2t (2 * z)
  have hF : (ZLattice.sigmaSignData L.lattice).form t (2 * z) =
      2 * (ZLattice.sigmaSignData L.lattice).form t z := by
    simp only [ZLattice.form_sigmaSignData_apply]
    ring
  rw [hF, two_mul ((ZLattice.sigmaSignData L.lattice).form t z), exp_add] at hper
  -- `exp (G)² = (3 ℘ (t)² - g₂ / 4) σ (t)⁴` and `c₀⁴ (3 ℘ (t)² - g₂ / 4) = 1`
  have hG := L.exp_form_self_sq ht h2t
  have hc := L.twistedTranslate_reducedSigma_zero_pow_four_mul_eq_one ht h2t
  -- the duplication formula of `σ` at `z + t`
  have hdup := L.reducedSigma_two_mul (z + t)
  rw [mul_add, hper, L.reducedSigma_add_eq_mul_translatedTheta ht z] at hdup
  set F := (ZLattice.sigmaSignData L.lattice).form t z
  set G := (ZLattice.sigmaSignData L.lattice).form t t
  set c₀ := (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 (exp_ne_zero F))
    (pow_ne_zero 2 (exp_ne_zero G)))
  linear_combination -hdup - exp F ^ 4 * ℘'[L] (z + t) * L.translatedTheta t z ^ 4 *
    (c₀ ^ 4 * hG + L.reducedSigma t ^ 4 * hc)

/-- *The duplication formula of $`\sigma` without $`c_0`.* At a half-period $`t \notin \Lambda`,
$`(3 \mathcal{P} (t)^2 - g_2 / 4) \sigma (2 z) = \mathcal{P}' (z + t) \theta (z)^4` for every
{lean}`z`. -/
theorem mul_reducedSigma_two_mul (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.reducedSigma (2 * z) =
      ℘'[L] (z + t) * L.translatedTheta t z ^ 4 := by
  rw [L.reducedSigma_two_mul_eq_mul_translatedTheta_pow_four ht h2t]
  linear_combination ℘'[L] (z + t) * L.translatedTheta t z ^ 4 *
    L.twistedTranslate_reducedSigma_zero_pow_four_mul_eq_one ht h2t

end PeriodPair
