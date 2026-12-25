/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.CompoundPoisson.Intensity
public import TauCeti.Probability.InfinitelyDivisible.Exponent
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lévy–Khintchine triplets of Poisson and compound Poisson laws

The Poisson law of mean $`r`, pushed to $`\mathbb{R}`, has the triplet $`(r, 0, r \delta_1)`. The
drift is $`r`, not $`0`, because the jump $`1` lies inside the truncation $`|x| \le 1`: the exponent
is $`\psi(u) = i r u + r (e^{iu} - 1 - i u) = r (e^{iu} - 1)`. A law on $`\mathbb{R}` has this
triplet exactly when it is the Poisson law of mean $`r`.

More generally, the compound Poisson law with finite jump measure $`\lambda` has the triplet
$`(\int x 1_{|x| \le 1} \, d\lambda, 0, \lambda|_{\mathbb{R} \setminus \{0\}})`, with exponent
$`\psi(t) = \int (e^{itx} - 1) \, d\lambda(x)`.

## Main definitions

* {forward_lean}`TauCeti.LevyTriplet.poisson r`: the triplet $`(r, 0, r \delta_1)`.
* {forward}`TauCeti.LevyTriplet.compoundPoisson` applied to $`l`: the triplet
  $`(\int x 1_{|x| \le 1} \, d\lambda, 0, \lambda|_{\mathbb{R} \setminus \{0\}})`.

## Main results

* {forward}`TauCeti.LevyTriplet.exponent_poisson`: its exponent is $`r (e^{iu} - 1)`.
* {forward}`TauCeti.hasLevyTriplet_map_cast_poissonMeasure`: the Poisson law of mean $`r` has
  triplet $`(r, 0, r \delta_1)`.
* {forward}`TauCeti.hasLevyTriplet_poisson_iff`: a law has triplet $`(r, 0, r \delta_1)` iff it is
  the Poisson law of mean $`r`.
* {forward}`TauCeti.LevyTriplet.smul_poisson`:
  $`c \cdot (r, 0, r \delta_1) = (c r, 0, c r \delta_1)`.
* {forward}`TauCeti.LevyTriplet.exponent_compoundPoisson`: the exponent of the compound Poisson
  triplet with jump measure $`\lambda` is $`\int (e^{itx} - 1) \, d\lambda(x)`.
* {forward}`TauCeti.hasLevyTriplet_compoundPoissonMeasure`: the compound Poisson law with jump
  measure $`\lambda` has the triplet
  $`(\int x 1_{|x| \le 1} \, d\lambda, 0, \lambda|_{\mathbb{R} \setminus \{0\}})`.

## References

* A. Klenke, _Probability Theory_, 2nd ed., Springer, 2014, Theorem 15.12(xi) for the Poisson
  characteristic function $`\exp (r (e^{iu} - 1))`, and Remark 16.18 for the change of truncation.
  Klenke truncates with $`1_{|x| < 1}`, for which the drift of the Poisson law is $`0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal

namespace TauCeti

namespace LevyTriplet

/-- The triplet $`(r, 0, r \delta_1)`, the triplet of the Poisson law of mean {lean}`r`. The drift
is {lean}`r` because the jump $`1` lies inside the truncation $`|x| \le 1`. -/
def poisson (r : ℝ≥0) : LevyTriplet where
  drift := r
  gaussVar := 0
  levyMeasure := r • Measure.dirac 1
  measure_zero := by simp
  lintegral_min_lt_top := by simp [lintegral_smul_measure]

variable (r : ℝ≥0)

/-- The drift of $`(r, 0, r \delta_1)` is {lean}`r`. -/
@[simp]
theorem poisson_drift : (poisson r).drift = r :=
  (rfl)

/-- The Gaussian variance of $`(r, 0, r \delta_1)` is $`0`. -/
@[simp]
theorem poisson_gaussVar : (poisson r).gaussVar = 0 :=
  (rfl)

/-- The Lévy measure of $`(r, 0, r \delta_1)` is $`r \delta_1`. -/
@[simp]
theorem poisson_levyMeasure : (poisson r).levyMeasure = r • Measure.dirac 1 :=
  (rfl)

/-- The exponent of $`(r, 0, r \delta_1)` is $`\psi(u) = r (e^{iu} - 1)`. -/
@[simp]
theorem exponent_poisson (u : ℝ) : (poisson r).exponent u = r * (cexp (u * I) - 1) := by
  simp only [exponent_def, poisson_drift, poisson_gaussVar, poisson_levyMeasure,
    integral_smul_nnreal_measure, integral_dirac, levyIntegrand_def, Real.truncate_apply, abs_one,
    le_refl, ↓reduceIte, NNReal.smul_def, Complex.real_smul]
  push_cast [mul_one]
  ring

/-- Scaling $`(r, 0, r \delta_1)` by {lean}`c` gives $`(c r, 0, c r \delta_1)`. -/
@[simp]
theorem smul_poisson (c : ℝ≥0) : c • poisson r = poisson (c * r) := by
  ext <;> simp [smul_smul]

/-- The triplet $`(\int x 1_{|x| \le 1} \, d\lambda, 0, \lambda|_{\mathbb{R} \setminus \{0\}})` of
the compound Poisson law with finite jump measure $`\lambda`. -/
def compoundPoisson (l : Measure ℝ) [IsFiniteMeasure l] : LevyTriplet where
  drift := ∫ x, Real.truncate 1 x ∂l
  gaussVar := 0
  levyMeasure := l.restrict {0}ᶜ
  measure_zero := by simp
  lintegral_min_lt_top := by
    refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (min_le_left 1 (x ^ 2))).trans_lt ?_
    simp [measure_lt_top]

variable (l : Measure ℝ) [IsFiniteMeasure l]

/-- The drift of the compound Poisson triplet with jump measure $`\lambda` is
$`\int x 1_{|x| \le 1} \, d\lambda`. -/
@[simp]
theorem compoundPoisson_drift : (compoundPoisson l).drift = ∫ x, Real.truncate 1 x ∂l :=
  (rfl)

/-- The Gaussian variance of a compound Poisson triplet is $`0`. -/
@[simp]
theorem compoundPoisson_gaussVar : (compoundPoisson l).gaussVar = 0 :=
  (rfl)

/-- The Lévy measure of the compound Poisson triplet with jump measure $`\lambda` is
$`\lambda|_{\mathbb{R} \setminus \{0\}}`. -/
@[simp]
theorem compoundPoisson_levyMeasure : (compoundPoisson l).levyMeasure = l.restrict {0}ᶜ :=
  (rfl)

instance : IsFiniteMeasure (compoundPoisson l).levyMeasure := by
  rw [compoundPoisson_levyMeasure]
  infer_instance

/-- The exponent of the compound Poisson triplet with jump measure $`\lambda` is
$`\psi(t) = \int (e^{itx} - 1) \, d\lambda(x)`. -/
@[simp]
theorem exponent_compoundPoisson (t : ℝ) :
    (compoundPoisson l).exponent t = ∫ x, (cexp (t * x * I) - 1) ∂l := by
  -- Both integrands vanish at `0`, so restricting `λ` to `ℝ ∖ {0}` does not change them.
  have htrunc : ∫ x in {0}ᶜ, Real.truncate 1 x ∂l = ∫ x, Real.truncate 1 x ∂l :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [Set.mem_singleton_iff.1 (Set.notMem_compl_iff.1 hx), Real.truncate_of_abs_le]
  have hexp : ∫ x in {0}ᶜ, (cexp (t * x * I) - 1) ∂l = ∫ x, (cexp (t * x * I) - 1) ∂l :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [Set.mem_singleton_iff.1 (Set.notMem_compl_iff.1 hx)]
  rw [exponent_eq_of_isFiniteMeasure, compoundPoisson_drift, compoundPoisson_gaussVar,
    compoundPoisson_levyMeasure, htrunc, hexp]
  simp

end LevyTriplet

/-- The Poisson law of mean {lean}`r`, pushed to $`\mathbb{R}`, has the triplet
$`(r, 0, r \delta_1)`. -/
theorem hasLevyTriplet_map_cast_poissonMeasure (r : ℝ≥0) :
    HasLevyTriplet ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) (LevyTriplet.poisson r) :=
  hasLevyTriplet_iff.2 fun u ↦ by
    rw [charFun_map_cast_poissonMeasure, LevyTriplet.exponent_poisson]

/-- A measure on $`\mathbb{R}` has the triplet $`(r, 0, r \delta_1)` iff it is the Poisson law of
mean {lean}`r`, pushed to $`\mathbb{R}`. -/
@[simp]
theorem hasLevyTriplet_poisson_iff {μ : Measure ℝ} {r : ℝ≥0} :
    HasLevyTriplet μ (LevyTriplet.poisson r) ↔ μ = (poissonMeasure r).map (Nat.cast : ℕ → ℝ) :=
  ⟨fun h ↦ h.measure_eq (hasLevyTriplet_map_cast_poissonMeasure r),
    fun h ↦ h ▸ hasLevyTriplet_map_cast_poissonMeasure r⟩

/-- The compound Poisson law with finite jump measure $`\lambda`, that is, with rate
$`\lambda(\mathbb{R})` and jump law $`\lambda / \lambda(\mathbb{R})`, has the triplet
$`(\int x 1_{|x| \le 1} \, d\lambda, 0, \lambda|_{\mathbb{R} \setminus \{0\}})`. -/
theorem hasLevyTriplet_compoundPoissonMeasure (l : Measure ℝ) [IsFiniteMeasure l] :
    HasLevyTriplet (Probability.compoundPoissonMeasure (l Set.univ).toNNReal (cond l Set.univ))
      (LevyTriplet.compoundPoisson l) :=
  hasLevyTriplet_iff.2 fun t ↦ by
    rw [Probability.charFun_compoundPoissonMeasure_cond, LevyTriplet.exponent_compoundPoisson]
    simp only [RCLike.inner_apply, conj_trivial, ofReal_mul]

end TauCeti
