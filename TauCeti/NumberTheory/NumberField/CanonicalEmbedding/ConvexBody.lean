/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed-ball boxes and the closed unit ball in the mixed space

Mathlib's {name}`NumberField.mixedEmbedding.convexBodyLT` cuts out the open product of balls
$`\|x w\| < f w` in $`\operatorname{mixedSpace}(K)` and computes its volume in
{name (full := NumberField.mixedEmbedding.convexBodyLT_volume)}`convexBodyLT_volume`.
Geometry-of-numbers arguments on compact bodies, such as the archimedean halves of approximation
domains, instead impose closed inequalities $`\operatorname{normAtPlace}(w, x) \le f(w)` at the
infinite places.

Because closed and open balls in $`\mathbb{R}` and $`\mathbb{C}` have the same Lebesgue measure at
nonnegative radii, the closed box
$`\{x \in \operatorname{mixedSpace}(K) \mid \forall w, \operatorname{normAtPlace}(w, x) \le f(w)\}`
has the same volume formula
$`\operatorname{convexBodyLTFactor}(K) \cdot \prod_w f(w)^{\operatorname{mult}(w)}` whenever $`f` is
nonnegative, and is empty if $`f` takes a negative value at some infinite place. The proof of
{forward (full := NumberField.mixedEmbedding.volume_setOf_forall_normAtPlace_le)}`volume_setOf_forall_normAtPlace_le`
is adapted from Mathlib's {name}`NumberField.mixedEmbedding.convexBodyLT_volume` (Xavier Roblot,
Apache 2.0), replacing {name}`Real.volume_ball` and {name}`Complex.volume_ball` with
{name}`Real.volume_closedBall` and {name}`Complex.volume_closedBall`.

When $`f` is the constant radius $`r`, the box coincides with the closed ball
$`\operatorname{closedBall}(0, r)` of $`\operatorname{mixedSpace}(K)`
({forward}`TauCeti.NumberField.mixedEmbedding.closedBall_zero_eq_setOf_forall_normAtPlace_le`).
Specializing $`r = 1` and using $`2 \le \pi` yields the signature lower bound
$`2^{r_1} \cdot 2^{r_2} \le \operatorname{volume}(\operatorname{closedBall}(0, 1))` (real-valued
volume, in $`\operatorname{mixedSpace}(K)`).

## Main results

* {forward}`NumberField.mixedEmbedding.setOf_forall_normAtPlace_le_eq_prod`: the set
  $`\{x \in \operatorname{mixedSpace}(K) \mid \forall w \in \operatorname{InfinitePlace}(K), \operatorname{normAtPlace}(w, x) \le f(w)\}`
  is the product of the closed balls of radii $`f(w)` at the real and complex places.
* {forward}`NumberField.mixedEmbedding.coe_convexBodyLTFactor`: the coercion of
  $`\operatorname{convexBodyLTFactor}(K)` to $`\mathbb{R}` is
  $`2^{\operatorname{nrRealPlaces}(K)} \cdot \pi^{\operatorname{nrComplexPlaces}(K)}`.
* {forward}`NumberField.mixedEmbedding.two_le_convexBodyLTFactor`:
  $`\operatorname{convexBodyLTFactor}(K)` is at least $`2`.
* {forward}`NumberField.mixedEmbedding.volume_setOf_forall_normAtPlace_le` and
  {forward}`NumberField.mixedEmbedding.volume_real_setOf_forall_normAtPlace_le`: its
  $`\mathbb{R}\ge0\infty`-valued volume (unconditionally, since {name}`ENNReal.ofReal` vanishes on
  negative radii) and its $`\mathbb{R}`-valued volume for nonnegative $`f`.
* {forward}`NumberField.mixedEmbedding.setOf_forall_normAtPlace_le_eq_empty_of_neg`: if $`f(w) < 0`
  at some infinite place $`w`, the box is empty.
* {forward}`TauCeti.NumberField.mixedEmbedding.closedBall_zero_eq_setOf_forall_normAtPlace_le`: the
  closed ball $`\operatorname{closedBall}(0, r)` of $`\operatorname{mixedSpace}(K)` equals
  $`\{x \mid \forall w, \operatorname{normAtPlace}(w, x) \le r\}`.
* {forward}`TauCeti.NumberField.mixedEmbedding.two_pow_mul_two_pow_le_volume_real_closedBall`:
  $`2^{\operatorname{nrRealPlaces}(K)} \cdot 2^{\operatorname{nrComplexPlaces}(K)}` is at most
  the real-valued volume of $`\operatorname{closedBall}(0, 1)` in $`\operatorname{mixedSpace}(K)`.
-/

public section

open ENNReal MeasureTheory Metric NNReal NumberField NumberField.InfinitePlace

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K]

/-- The set of points of {lean}`mixedSpace K` bounded at every infinite place $`w` by $`f(w)` is the
product of the closed balls of radii $`f(w)` at the real and complex places. -/
theorem setOf_forall_normAtPlace_le_eq_prod (f : InfinitePlace K → ℝ) :
    {x : mixedSpace K | ∀ w : InfinitePlace K, normAtPlace w x ≤ f w} =
      (Set.univ.pi fun w : {w : InfinitePlace K // IsReal w} ↦ closedBall 0 (f w.val)) ×ˢ
      (Set.univ.pi fun w : {w : InfinitePlace K // IsComplex w} ↦ closedBall 0 (f w.val)) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
    mem_closedBall_zero_iff]
  refine ⟨fun hx ↦ ⟨fun w ↦ ?_, fun w ↦ ?_⟩, fun ⟨h₁, h₂⟩ w ↦ ?_⟩
  · simpa only [normAtPlace_apply_of_isReal w.property, Real.norm_eq_abs] using hx w.val
  · simpa only [normAtPlace_apply_of_isComplex w.property] using hx w.val
  · by_cases hw : IsReal w
    · simpa only [normAtPlace_apply_of_isReal hw, Real.norm_eq_abs] using h₁ ⟨w, hw⟩
    · have hwc : IsComplex w := not_isReal_iff_isComplex.mp hw
      simpa only [normAtPlace_apply_of_isComplex hwc] using h₂ ⟨w, hwc⟩

/-- If {lean}`f w < 0` at some infinite place {lean}`w`, the closed-ball box
$`\{x \mid \forall u, \operatorname{normAtPlace}(u, x) \le f(u)\}` is empty. -/
theorem setOf_forall_normAtPlace_le_eq_empty_of_neg {f : InfinitePlace K → ℝ}
    {w : InfinitePlace K} (hw : f w < 0) :
    {x : mixedSpace K | ∀ u : InfinitePlace K, normAtPlace u x ≤ f u} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    ((normAtPlace_nonneg w x).trans (hx w)).not_gt hw

variable [NumberField K]

/-- The coercion of {lean}`convexBodyLTFactor K` to $`\mathbb{R}` is
$`2^{\operatorname{nrRealPlaces}(K)} \cdot \pi^{\operatorname{nrComplexPlaces}(K)}`. -/
theorem coe_convexBodyLTFactor :
    (convexBodyLTFactor K : ℝ) = 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K := by
  simp [convexBodyLTFactor]

variable (K) in
/-- {lean}`convexBodyLTFactor K` is at least $`2`, because {lean}`K` has an infinite place and
$`2 \le \pi`. -/
theorem two_le_convexBodyLTFactor : 2 ≤ convexBodyLTFactor K := by
  rw [← NNReal.coe_le_coe, coe_convexBodyLTFactor, NNReal.coe_ofNat]
  have hcard : 1 ≤ nrRealPlaces K + nrComplexPlaces K := by
    rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]
    exact Fintype.card_pos
  calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
    _ ≤ 2 ^ (nrRealPlaces K + nrComplexPlaces K) := pow_le_pow_right₀ one_le_two hcard
    _ = 2 ^ nrRealPlaces K * 2 ^ nrComplexPlaces K := pow_add _ _ _
    _ ≤ 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K := by
      gcongr
      exact Real.two_le_pi

-- Adapted from `NumberField.mixedEmbedding.convexBodyLT_volume` in Mathlib.
open scoped Classical in
/-- *Volume of a closed-ball box in the mixed space.* The set of points
$`x : \operatorname{mixedSpace}(K)` with $`\operatorname{normAtPlace}(w, x) \le f(w)` at every
infinite place has volume {lean}`convexBodyLTFactor K * ∏ w, ENNReal.ofReal (f w) ^ mult w`
(vanishing automatically via {name}`ENNReal.ofReal` if $`f(w) < 0` at some place). -/
theorem volume_setOf_forall_normAtPlace_le (f : InfinitePlace K → ℝ) :
    volume {x : mixedSpace K | ∀ w : InfinitePlace K, normAtPlace w x ≤ f w} =
      convexBodyLTFactor K * ∏ w, ENNReal.ofReal (f w) ^ mult w := by
  rw [setOf_forall_normAtPlace_le_eq_prod]
  calc
    _ = (∏ x : {w // IsReal w}, ENNReal.ofReal (2 * f x.val)) *
          ∏ x : {w // IsComplex w}, ENNReal.ofReal (f x.val) ^ 2 * NNReal.pi := by
      simp_rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi,
        Real.volume_closedBall, Complex.volume_closedBall]
    _ = ((2 : ℝ≥0) ^ nrRealPlaces K *
          ∏ x : {w // IsReal w}, ENNReal.ofReal (f x.val)) *
          ((∏ x : {w // IsComplex w}, ENNReal.ofReal (f x.val) ^ 2) *
            NNReal.pi ^ nrComplexPlaces K) := by
      simp_rw [ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, ofReal_ofNat, coe_ofNat]
    _ = convexBodyLTFactor K * ((∏ x : {w // IsReal w}, ENNReal.ofReal (f x.val)) *
          ∏ x : {w // IsComplex w}, ENNReal.ofReal (f x.val) ^ 2) := by
      simp_rw [convexBodyLTFactor, coe_mul, ENNReal.coe_pow]
      ring
    _ = convexBodyLTFactor K * ∏ w, ENNReal.ofReal (f w) ^ mult w := by
      simp_rw [prod_eq_prod_mul_prod, mult_isReal, mult_isComplex, pow_one]

open scoped Classical in
/-- *Real-valued volume of a closed-ball box in the mixed space.* For nonnegative radii $`f(w)`, the
real volume of {lean}`{x : mixedSpace K | ∀ w, normAtPlace w x ≤ f w}` is
$`2^{\operatorname{nrRealPlaces}(K)} \cdot \pi^{\operatorname{nrComplexPlaces}(K)} \cdot \prod_w f(w)^{\operatorname{mult}(w)}`.
-/
theorem volume_real_setOf_forall_normAtPlace_le {f : InfinitePlace K → ℝ} (hf : ∀ w, 0 ≤ f w) :
    volume.real {x : mixedSpace K | ∀ w : InfinitePlace K, normAtPlace w x ≤ f w} =
      2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K * ∏ w, f w ^ mult w := by
  rw [measureReal_def, volume_setOf_forall_normAtPlace_le, ENNReal.toReal_mul, coe_toReal,
    coe_convexBodyLTFactor, ENNReal.toReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun w _ ↦ by rw [ENNReal.toReal_pow, toReal_ofReal (hf w)]

end NumberField.mixedEmbedding

open NumberField.mixedEmbedding

namespace TauCeti.NumberField.mixedEmbedding

open scoped Classical in
/-- In {lean}`mixedSpace K`, the closed ball of radius {lean}`r` around $`0` is the uniform
closed-ball box $`\{x \mid \forall w, \operatorname{normAtPlace}(w, x) \le r\}`. -/
theorem closedBall_zero_eq_setOf_forall_normAtPlace_le {K : Type*} [Field K] [NumberField K]
    (r : ℝ) :
    closedBall (0 : mixedSpace K) r =
      {x : mixedSpace K | ∀ w : InfinitePlace K, normAtPlace w x ≤ r} := by
  ext x
  simp [norm_eq_sup'_normAtPlace]

open scoped Classical in
/-- The real volume of the closed unit ball of {lean}`mixedSpace K` is at least
$`2^r_1 \cdot 2^r_2`, where $`(r_1, r_2)` is the signature of {lean}`K`. -/
theorem two_pow_mul_two_pow_le_volume_real_closedBall (K : Type*) [Field K] [NumberField K] :
    (2 : ℝ) ^ nrRealPlaces K * 2 ^ nrComplexPlaces K ≤
      volume.real (closedBall (0 : mixedSpace K) 1) := by
  rw [closedBall_zero_eq_setOf_forall_normAtPlace_le,
    volume_real_setOf_forall_normAtPlace_le fun _ ↦ zero_le_one]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  gcongr
  exact Real.two_le_pi

end TauCeti.NumberField.mixedEmbedding
