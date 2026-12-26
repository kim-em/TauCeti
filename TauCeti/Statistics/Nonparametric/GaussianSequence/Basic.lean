/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Decision.Risk.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gaussian sequence model

The Gaussian sequence model observes $`Y = \theta + \varepsilon \xi` on
$`\mathbb{N} \to \mathbb{R}`, where $`\theta : \mathbb{N} \to \mathbb{R}` is the unknown parameter,
$`\varepsilon` the noise level and $`\xi` a sequence of independent standard Gaussian variables. Its
law {forward_lean (ns := TauCeti)}`gaussSeqLaw θ ε` is the countable product of the Gaussian laws of
mean $`\theta j` and variance $`\varepsilon^2`, for every $`\theta`, without a summability
condition. Estimators are Markov kernels, and the squared-error risk
{forward_lean (ns := TauCeti)}`gaussSeqRisk κ θ ε` is the lower Lebesgue integral of
$`\sum_j (y(j) - \theta(j))^2` in $`\mathbb{R}\ge0\infty`, so that an estimate with a nonsummable
error has infinite loss. The minimax risk over a parameter set $`\Theta` is the infimum over Markov
kernels of the supremum over $`\Theta` of the risk, and the linear minimax risk is the same infimum
over the diagonal estimators $`y \mapsto (c(j) \, y(j))_j`, written with their risk
$`\sum_j \left(c(j)^2 \varepsilon^2 + (1 - c(j))^2 \theta(j)^2\right)`. The usual parameter sets are
the ellipsoids $`\sum_j a(j)^2 \theta(j)^2 \le C^2`.

## Main definitions

* {forward_lean}`TauCeti.gaussSeqLaw θ ε`: the law of $`Y = \theta + \varepsilon \xi`.
* {forward_lean}`TauCeti.gaussSeqKernel ε`: the Markov observation kernel
  {forward_lean (ns := TauCeti)}`fun θ ↦ gaussSeqLaw θ ε`.
* {forward_lean}`TauCeti.ellipsoid a C`: the ellipsoid $`\sum_j a(j)^2 \theta(j)^2 \le C^2`, the sum
  taken in $`\mathbb{R}\ge0\infty`.
* {forward_lean}`TauCeti.gaussSeqLoss θ y`: the squared sequence loss $`\sum_j (y(j) - \theta(j))^2`
  in $`\mathbb{R}\ge0\infty`.
* {forward_lean}`TauCeti.gaussSeqRisk κ θ ε`: the squared-error risk of a randomized estimator
  $`\kappa`.
* {forward_lean}`TauCeti.gaussSeqMinimax Θ ε`: the minimax risk over $`\Theta`.
* {forward_lean}`TauCeti.gaussSeqLinearMinimax Θ ε`: the minimax risk over $`\Theta` among diagonal
  linear estimators.

## Main results

* {forward}`TauCeti.gaussSeqRisk_deterministic_diagonal_mul`,
  {forward}`TauCeti.gaussSeqRisk_diagonal`: the risk of the diagonal estimator
  $`y \mapsto c \odot y` is $`\sum_j \left(c(j)^2 \varepsilon^2 + (1 - c(j))^2 \theta(j)^2\right)`.
* {forward}`TauCeti.gaussSeqMinimax_eq_minimaxRisk`: the minimax risk over $`\Theta` is Mathlib's
  {name}`ProbabilityTheory.minimaxRisk` for the squared sequence loss and the observation kernel
  restricted to $`\Theta`.
* {forward}`TauCeti.map_restrict_gaussSeqLaw_eq`: if $`\theta` and $`\theta'` agree outside a finite
  set $`S`, the coordinates outside $`S` have the same law under
  {forward_lean (ns := TauCeti)}`gaussSeqLaw θ ε` and
  {forward_lean (ns := TauCeti)}`gaussSeqLaw θ' ε`.
* {forward}`TauCeti.ellipsoid_mono`: lowering the squared weights and raising the squared radius
  enlarges an ellipsoid.
* {forward}`TauCeti.gaussSeqLaw_map_restrict`: the coordinates in any set of indices have the
  product law.
* {forward}`TauCeti.gaussSeqMinimax_le_gaussSeqLinearMinimax`: the minimax risk is at most the
  linear minimax risk.
* {forward}`TauCeti.le_gaussSeqMinimax`, {forward}`TauCeti.le_gaussSeqLinearMinimax`: lower bounds
  on the two minimax risks from lower bounds on the largest risk of every estimator.

The definitions follow CKSD.gaussianSequenceLaw, CKSD.sequenceEllipsoid,
CKSD.gaussianSequenceMinimaxRisk and CKSD.gaussianSequenceLinearMinimaxRisk of lean-CKSD
([CKSD/Nonparametric/Models.lean][CKSD-Models]), with three changes: estimators are Markov
kernels, the ellipsoid is bounded by $`C^2`, and the linear minimax risk is written with the
closed-form risk
$`\sum_j \left(c(j)^2 \varepsilon^2 + (1 - c(j))^2 \theta(j)^2\right)` of the diagonal estimators.

## References

* I. M. Johnstone, _Gaussian Estimation: Sequence and Wavelet Models_, draft, 2019.
* A. B. Tsybakov, _Introduction to Nonparametric Estimation_, Springer, 2009, Section 3.1.

[CKSD-Models]: https://github.com/bjbraams/lean-CKSD/blob/4034e126378848c007a8e5b13d6ddc269a1f0bae/CKSD/Nonparametric/Models.lean
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

/-! ### The law of the observation -/

/-- The law of the observation $`Y = \theta + \varepsilon \xi` of the Gaussian sequence model on
$`\mathbb{N} \to \mathbb{R}`: the product of the Gaussian laws of mean $`\theta j` and variance
$`\varepsilon^2`. -/
def gaussSeqLaw (θ : ℕ → ℝ) (ε : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun j ↦ gaussianReal (θ j) (ε ^ 2).toNNReal

theorem gaussSeqLaw_def (θ : ℕ → ℝ) (ε : ℝ) :
    gaussSeqLaw θ ε = Measure.infinitePi fun j ↦ gaussianReal (θ j) (ε ^ 2).toNNReal :=
  (rfl)

instance (θ : ℕ → ℝ) (ε : ℝ) : IsProbabilityMeasure (gaussSeqLaw θ ε) := by
  rw [gaussSeqLaw_def]
  infer_instance

/-- Only $`\varepsilon^2` enters the law of the sequence model. -/
@[simp]
theorem gaussSeqLaw_neg (θ : ℕ → ℝ) (ε : ℝ) : gaussSeqLaw θ (-ε) = gaussSeqLaw θ ε := by
  simp [gaussSeqLaw_def]

/-- Without noise the observation is the parameter itself. -/
@[simp]
theorem gaussSeqLaw_zero_right (θ : ℕ → ℝ) : gaussSeqLaw θ 0 = Measure.dirac θ := by
  simp [gaussSeqLaw_def, gaussianReal_zero_var]

/-- The {lean}`j`-th coordinate of the observation has the Gaussian law of mean {lean}`θ j` and
variance $`\varepsilon^2`. -/
theorem measurePreserving_eval_gaussSeqLaw (θ : ℕ → ℝ) (ε : ℝ) (j : ℕ) :
    MeasurePreserving (Function.eval j) (gaussSeqLaw θ ε)
      (gaussianReal (θ j) (ε ^ 2).toNNReal) := by
  rw [gaussSeqLaw_def]
  exact measurePreserving_eval_infinitePi _ j

/-- The observation with parameter {lean}`θ` is the noise $`\varepsilon \xi` translated by
{lean}`θ`. -/
theorem gaussSeqLaw_eq_map_add (θ : ℕ → ℝ) (ε : ℝ) :
    gaussSeqLaw θ ε = (gaussSeqLaw 0 ε).map (θ + ·) := by
  refine Eq.trans ?_ (Measure.infinitePi_map_pi (μ := fun _ ↦ gaussianReal 0 (ε ^ 2).toNNReal)
    (f := fun j x ↦ θ j + x) fun j ↦ measurable_const_add (θ j)).symm
  simp [gaussSeqLaw_def, gaussianReal_map_const_add]

/-- The observation kernel {forward_lean (ns := TauCeti)}`fun θ ↦ gaussSeqLaw θ ε` of the Gaussian
sequence model. -/
def gaussSeqKernel (ε : ℝ) : Kernel (ℕ → ℝ) (ℕ → ℝ) :=
  (Kernel.id ×ₖ Kernel.const _ (gaussSeqLaw 0 ε)).map fun p ↦ p.1 + p.2

@[simp]
theorem gaussSeqKernel_apply (ε : ℝ) (θ : ℕ → ℝ) : gaussSeqKernel ε θ = gaussSeqLaw θ ε := by
  rw [gaussSeqKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop),
    gaussSeqLaw_eq_map_add θ]
  rfl

instance (ε : ℝ) : IsMarkovKernel (gaussSeqKernel ε) :=
  ⟨fun θ ↦ by rw [gaussSeqKernel_apply]; infer_instance⟩

/-- Only $`\varepsilon^2` enters the observation kernel. -/
@[simp]
theorem gaussSeqKernel_neg (ε : ℝ) : gaussSeqKernel (-ε) = gaussSeqKernel ε := by
  ext1 θ
  simp

/-- Without noise the observation kernel is the identity kernel. -/
@[simp]
theorem gaussSeqKernel_zero : gaussSeqKernel 0 = Kernel.id := by
  ext1 θ
  simp [Kernel.id_apply]

/-- The coordinates of the observation with index in a set {lean}`{j | p j}` have the product of the
Gaussian laws of mean $`\theta j` and variance $`\varepsilon^2` over that set. -/
theorem gaussSeqLaw_map_restrict (θ : ℕ → ℝ) (ε : ℝ) (p : ℕ → Prop) :
    (gaussSeqLaw θ ε).map (fun y (j : {j // p j}) ↦ y j) =
      Measure.infinitePi fun j : {j // p j} ↦ gaussianReal (θ j) (ε ^ 2).toNNReal := by
  rw [gaussSeqLaw_def]
  exact Measure.infinitePi_map_restrict' (μ := fun j ↦ gaussianReal (θ j) (ε ^ 2).toNNReal)
    (I := {j | p j})

/-- *Finite-coordinate reduction.* If {lean}`θ` and {lean}`θ'` agree outside a finite set {lean}`S`,
the coordinates outside {lean}`S` have the same law under {lean}`gaussSeqLaw θ ε` and
{lean}`gaussSeqLaw θ' ε`. -/
theorem map_restrict_gaussSeqLaw_eq {θ θ' : ℕ → ℝ} (S : Finset ℕ) (h : ∀ j ∉ S, θ j = θ' j)
    (ε : ℝ) :
    (gaussSeqLaw θ ε).map (fun y (j : {j // j ∉ S}) ↦ y j) =
      (gaussSeqLaw θ' ε).map (fun y (j : {j // j ∉ S}) ↦ y j) := by
  simp only [gaussSeqLaw_map_restrict]
  congr with j : 1
  rw [h j j.property]

/-! ### Ellipsoids -/

/-- The ellipsoid $`\sum_j a(j)^2 \theta(j)^2 \le C^2` in $`\mathbb{N} \to \mathbb{R}`, the sum
taken in $`\mathbb{R}\ge0\infty`, so that a parameter with a nonsummable weighted square is outside
every ellipsoid. -/
def ellipsoid (a : ℕ → ℝ) (C : ℝ) : Set (ℕ → ℝ) :=
  {θ | ∑' j, ENNReal.ofReal (a j ^ 2 * θ j ^ 2) ≤ ENNReal.ofReal (C ^ 2)}

@[simp]
theorem mem_ellipsoid {a θ : ℕ → ℝ} {C : ℝ} :
    θ ∈ ellipsoid a C ↔ ∑' j, ENNReal.ofReal (a j ^ 2 * θ j ^ 2) ≤ ENNReal.ofReal (C ^ 2) :=
  Iff.rfl

/-- An ellipsoid is measurable. -/
@[measurability]
theorem measurableSet_ellipsoid (a : ℕ → ℝ) (C : ℝ) : MeasurableSet (ellipsoid a C) :=
  measurableSet_le (Measurable.tsum fun j ↦ by fun_prop) measurable_const

/-- Only $`C^2` enters an ellipsoid. -/
@[simp]
theorem ellipsoid_neg_right (a : ℕ → ℝ) (C : ℝ) : ellipsoid a (-C) = ellipsoid a C := by
  ext θ
  simp

/-- Only the squares $`a j^2` enter an ellipsoid. -/
@[simp]
theorem ellipsoid_neg_left (a : ℕ → ℝ) (C : ℝ) : ellipsoid (-a) C = ellipsoid a C := by
  ext θ
  simp

/-- With zero weights the ellipsoid is the whole space. -/
@[simp]
theorem ellipsoid_zero_left (C : ℝ) : ellipsoid 0 C = univ := by
  ext θ
  simp

/-- *Inclusion of ellipsoids.* Lowering the squared weights and raising the squared radius
enlarges an ellipsoid. -/
theorem ellipsoid_mono {a a' : ℕ → ℝ} {C C' : ℝ} (ha : ∀ j, a' j ^ 2 ≤ a j ^ 2)
    (hC : C ^ 2 ≤ C' ^ 2) : ellipsoid a C ⊆ ellipsoid a' C' := fun θ hθ ↦
  calc ∑' j, ENNReal.ofReal (a' j ^ 2 * θ j ^ 2)
      ≤ ∑' j, ENNReal.ofReal (a j ^ 2 * θ j ^ 2) := tsum_le_tsum fun j ↦
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (ha j) (sq_nonneg _))
    _ ≤ ENNReal.ofReal (C ^ 2) := hθ
    _ ≤ ENNReal.ofReal (C' ^ 2) := ENNReal.ofReal_le_ofReal hC

/-- Lowering the squared weights enlarges an ellipsoid. -/
theorem ellipsoid_mono_left {a a' : ℕ → ℝ} (ha : ∀ j, a' j ^ 2 ≤ a j ^ 2) (C : ℝ) :
    ellipsoid a C ⊆ ellipsoid a' C :=
  ellipsoid_mono ha le_rfl

/-- Raising the squared radius enlarges an ellipsoid. -/
theorem ellipsoid_mono_right (a : ℕ → ℝ) {C C' : ℝ} (hC : C ^ 2 ≤ C' ^ 2) :
    ellipsoid a C ⊆ ellipsoid a C' :=
  ellipsoid_mono (fun _ ↦ le_rfl) hC

/-- The zero parameter lies in every ellipsoid. -/
theorem zero_mem_ellipsoid (a : ℕ → ℝ) (C : ℝ) : (0 : ℕ → ℝ) ∈ ellipsoid a C := by
  simp

/-! ### Risks -/

/-- The squared sequence loss $`\sum_j (y(j) - \theta(j))^2` of an estimate {lean}`y` of the
parameter {lean}`θ`, a sum in $`\mathbb{R}\ge0\infty`, so that an estimate with a nonsummable error
has infinite loss. -/
def gaussSeqLoss (θ y : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal ((y j - θ j) ^ 2)

theorem gaussSeqLoss_def (θ y : ℕ → ℝ) :
    gaussSeqLoss θ y = ∑' j, ENNReal.ofReal ((y j - θ j) ^ 2) :=
  (rfl)

/-- The squared sequence loss is jointly measurable in the parameter and the estimate. -/
@[fun_prop]
theorem measurable_gaussSeqLoss : Measurable (Function.uncurry gaussSeqLoss) := by
  have h : Function.uncurry gaussSeqLoss =
      fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ ∑' j, ENNReal.ofReal ((p.2 j - p.1 j) ^ 2) := rfl
  rw [h]
  exact Measurable.tsum fun j ↦ by fun_prop

/-- For a fixed parameter the squared sequence loss is measurable in the estimate. -/
@[fun_prop]
theorem measurable_gaussSeqLoss_right (θ : ℕ → ℝ) : Measurable (gaussSeqLoss θ) :=
  measurable_gaussSeqLoss.comp measurable_prodMk_left

/-- The squared-error risk $`\int^{-} \sum_j (y(j) - \theta(j))^2` of a randomized estimator
{lean}`κ` in the Gaussian sequence model, a lower Lebesgue integral in $`\mathbb{R}\ge0\infty` of
the squared sequence loss. -/
def gaussSeqRisk (κ : Kernel (ℕ → ℝ) (ℕ → ℝ)) (θ : ℕ → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, gaussSeqLoss θ y ∂(κ ∘ₘ gaussSeqLaw θ ε)

theorem gaussSeqRisk_def (κ : Kernel (ℕ → ℝ) (ℕ → ℝ)) (θ : ℕ → ℝ) (ε : ℝ) :
    gaussSeqRisk κ θ ε = ∫⁻ y, gaussSeqLoss θ y ∂(κ ∘ₘ gaussSeqLaw θ ε) :=
  (rfl)

/-- The risk at {lean}`θ` is the integral of the squared sequence loss against the composite kernel
{lean}`κ ∘ₖ gaussSeqKernel ε` at {lean}`θ`, the form of the risk in
{name}`ProbabilityTheory.minimaxRisk`. -/
theorem gaussSeqRisk_eq_lintegral_comp (κ : Kernel (ℕ → ℝ) (ℕ → ℝ)) (θ : ℕ → ℝ) (ε : ℝ) :
    gaussSeqRisk κ θ ε = ∫⁻ y, gaussSeqLoss θ y ∂((κ ∘ₖ gaussSeqKernel ε) θ) := by
  rw [gaussSeqRisk_def, Kernel.comp_apply, gaussSeqKernel_apply]

/-- Only $`\varepsilon^2` enters the risk. -/
@[simp]
theorem gaussSeqRisk_neg (κ : Kernel (ℕ → ℝ) (ℕ → ℝ)) (θ : ℕ → ℝ) (ε : ℝ) :
    gaussSeqRisk κ θ (-ε) = gaussSeqRisk κ θ ε := by
  simp [gaussSeqRisk_def]

/-- The risk of a deterministic estimator {lean}`T` is the expected squared error of $`T(Y)`. -/
theorem gaussSeqRisk_deterministic {T : (ℕ → ℝ) → ℕ → ℝ} (hT : Measurable T) (θ : ℕ → ℝ)
    (ε : ℝ) :
    gaussSeqRisk (Kernel.deterministic T hT) θ ε =
      ∫⁻ y, ∑' j, ENNReal.ofReal ((T y j - θ j) ^ 2) ∂gaussSeqLaw θ ε := by
  rw [gaussSeqRisk_def, Measure.deterministic_comp_eq_map,
    lintegral_map (measurable_gaussSeqLoss_right θ) hT]
  rfl

/-- The diagonal estimator $`y \mapsto c \odot y` is measurable. -/
theorem measurable_diagonal_mul (c : ℕ → ℝ) : Measurable fun y : ℕ → ℝ ↦ fun j ↦ c j * y j := by
  fun_prop

/-- *Risk of a diagonal estimator.* The risk of the diagonal estimator $`y \mapsto c \odot y` is
$`\sum_j \left(c(j)^2 \varepsilon^2 + (1 - c(j))^2 \theta(j)^2\right)`. -/
theorem gaussSeqRisk_deterministic_diagonal_mul (c θ : ℕ → ℝ) (ε : ℝ) :
    gaussSeqRisk (Kernel.deterministic _ (measurable_diagonal_mul c)) θ ε =
      ∑' j, ENNReal.ofReal (c j ^ 2 * ε ^ 2 + (1 - c j) ^ 2 * θ j ^ 2) := by
  have hmeas (j : ℕ) : Measurable fun y : ℕ → ℝ ↦ ENNReal.ofReal ((c j * y j - θ j) ^ 2) := by
    fun_prop
  rw [gaussSeqRisk_deterministic, lintegral_tsum fun j ↦ (hmeas j).aemeasurable]
  refine tsum_congr fun j ↦ ?_
  rw [(measurePreserving_eval_gaussSeqLaw θ ε j).lintegral_comp
    (f := fun x ↦ ENNReal.ofReal ((c j * x - θ j) ^ 2)) (by fun_prop)]
  -- The estimation error `c j * Y j - θ j` is Gaussian with mean `(c j - 1) θ j` and variance
  -- `c j² ε²`; its second moment is the claimed term.
  have hmap : (gaussianReal (θ j) (ε ^ 2).toNNReal).map (fun x ↦ c j * x - θ j) =
      gaussianReal (c j * θ j - θ j) (.mk (c j ^ 2) (sq_nonneg _) * (ε ^ 2).toNNReal) := by
    have h := Probability.gaussianReal_map_const_add_const_mul (θ j) (ε ^ 2).toNNReal (-θ j) (c j)
    simp only [neg_add_eq_sub] at h
    exact h
  rw [← lintegral_map (f := fun x ↦ ENNReal.ofReal (x ^ 2)) (by fun_prop) (by fun_prop), hmap,
    Probability.lintegral_ofReal_sq_gaussianReal]
  congr 1
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg ε)]
  ring

/-- *Risk of a diagonal estimator.* The diagonal estimator $`y \mapsto c \odot y` is measurable and
its risk is $`\sum_j \left(c(j)^2 \varepsilon^2 + (1 - c(j))^2 \theta(j)^2\right)`. -/
theorem gaussSeqRisk_diagonal (c θ : ℕ → ℝ) (ε : ℝ) :
    ∃ hc : Measurable fun y : ℕ → ℝ ↦ fun j ↦ c j * y j,
      gaussSeqRisk (Kernel.deterministic _ hc) θ ε =
        ∑' j, ENNReal.ofReal (c j ^ 2 * ε ^ 2 + (1 - c j) ^ 2 * θ j ^ 2) :=
  ⟨measurable_diagonal_mul c, gaussSeqRisk_deterministic_diagonal_mul c θ ε⟩

/-! ### Minimax risks -/

/-- The minimax risk over {lean}`Θ` in the Gaussian sequence model: the infimum over randomized
estimators of the largest risk over {lean}`Θ`. -/
def gaussSeqMinimax (Θ : Set (ℕ → ℝ)) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ κ : {κ : Kernel (ℕ → ℝ) (ℕ → ℝ) // IsMarkovKernel κ}, ⨆ θ ∈ Θ, gaussSeqRisk κ.val θ ε

theorem gaussSeqMinimax_def (Θ : Set (ℕ → ℝ)) (ε : ℝ) :
    gaussSeqMinimax Θ ε =
      ⨅ κ : {κ : Kernel (ℕ → ℝ) (ℕ → ℝ) // IsMarkovKernel κ}, ⨆ θ ∈ Θ, gaussSeqRisk κ.val θ ε :=
  (rfl)

/-- The minimax risk over {lean}`Θ` is Mathlib's {name}`ProbabilityTheory.minimaxRisk` for the
squared sequence loss and the observation kernel restricted to {lean}`Θ`. -/
theorem gaussSeqMinimax_eq_minimaxRisk (Θ : Set (ℕ → ℝ)) (ε : ℝ) :
    gaussSeqMinimax Θ ε =
      minimaxRisk (fun θ : Θ ↦ gaussSeqLoss θ.val)
        ((gaussSeqKernel ε).comap Subtype.val measurable_subtypeVal) := by
  simp only [gaussSeqMinimax_def, minimaxRisk, iInf_subtype', iSup_subtype', Kernel.comp_apply,
    Kernel.comap_apply, gaussSeqKernel_apply, gaussSeqRisk_def]

/-- Only $`\varepsilon^2` enters the minimax risk. -/
@[simp]
theorem gaussSeqMinimax_neg (Θ : Set (ℕ → ℝ)) (ε : ℝ) :
    gaussSeqMinimax Θ (-ε) = gaussSeqMinimax Θ ε := by
  simp [gaussSeqMinimax_def]

/-- The minimax risk is at most the largest risk over {lean}`Θ` of any randomized estimator. -/
theorem gaussSeqMinimax_le (κ : Kernel (ℕ → ℝ) (ℕ → ℝ)) [IsMarkovKernel κ] (Θ : Set (ℕ → ℝ))
    (ε : ℝ) : gaussSeqMinimax Θ ε ≤ ⨆ θ ∈ Θ, gaussSeqRisk κ θ ε :=
  iInf_le (fun κ : {κ : Kernel (ℕ → ℝ) (ℕ → ℝ) // IsMarkovKernel κ} ↦
    ⨆ θ ∈ Θ, gaussSeqRisk κ.val θ ε) ⟨κ, inferInstance⟩

/-- A lower bound on the largest risk over {lean}`Θ` of every randomized estimator is a lower bound
on the minimax risk. -/
theorem le_gaussSeqMinimax {Θ : Set (ℕ → ℝ)} {ε : ℝ} {b : ℝ≥0∞}
    (h : ∀ κ : Kernel (ℕ → ℝ) (ℕ → ℝ), IsMarkovKernel κ → b ≤ ⨆ θ ∈ Θ, gaussSeqRisk κ θ ε) :
    b ≤ gaussSeqMinimax Θ ε :=
  le_iInf fun κ ↦ h κ.val κ.property

/-- The minimax risk is monotone in the parameter set. -/
theorem gaussSeqMinimax_mono {Θ Θ' : Set (ℕ → ℝ)} (h : Θ ⊆ Θ') (ε : ℝ) :
    gaussSeqMinimax Θ ε ≤ gaussSeqMinimax Θ' ε :=
  iInf_mono fun _ ↦ biSup_mono h

/-- The minimax risk over a single parameter vanishes: the constant estimator has risk zero. -/
@[simp]
theorem gaussSeqMinimax_singleton (θ₀ : ℕ → ℝ) (ε : ℝ) : gaussSeqMinimax {θ₀} ε = 0 := by
  refine le_antisymm ((gaussSeqMinimax_le (Kernel.deterministic (fun _ ↦ θ₀)
    measurable_const) _ ε).trans_eq ?_) zero_le
  simp [gaussSeqRisk_deterministic]

/-- The minimax risk over the empty set vanishes. -/
@[simp]
theorem gaussSeqMinimax_empty (ε : ℝ) : gaussSeqMinimax ∅ ε = 0 :=
  le_antisymm ((gaussSeqMinimax_mono (empty_subset {0}) ε).trans_eq
    (gaussSeqMinimax_singleton 0 ε)) zero_le

/-- The linear minimax risk over {lean}`Θ`: the infimum over the diagonal estimators
$`y \mapsto c \odot y` of the largest over {lean}`Θ` of their risk
$`\sum_j \left(c(j)^2 \varepsilon^2 + (1 - c(j))^2 \theta(j)^2\right)`. -/
def gaussSeqLinearMinimax (Θ : Set (ℕ → ℝ)) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ c : ℕ → ℝ, ⨆ θ ∈ Θ, ∑' j, ENNReal.ofReal (c j ^ 2 * ε ^ 2 + (1 - c j) ^ 2 * θ j ^ 2)

theorem gaussSeqLinearMinimax_def (Θ : Set (ℕ → ℝ)) (ε : ℝ) :
    gaussSeqLinearMinimax Θ ε =
      ⨅ c : ℕ → ℝ, ⨆ θ ∈ Θ, ∑' j, ENNReal.ofReal (c j ^ 2 * ε ^ 2 + (1 - c j) ^ 2 * θ j ^ 2) :=
  (rfl)

/-- Only $`\varepsilon^2` enters the linear minimax risk. -/
@[simp]
theorem gaussSeqLinearMinimax_neg (Θ : Set (ℕ → ℝ)) (ε : ℝ) :
    gaussSeqLinearMinimax Θ (-ε) = gaussSeqLinearMinimax Θ ε := by
  simp [gaussSeqLinearMinimax_def]

/-- The linear minimax risk is at most the largest risk over {lean}`Θ` of any diagonal estimator. -/
theorem gaussSeqLinearMinimax_le (c : ℕ → ℝ) (Θ : Set (ℕ → ℝ)) (ε : ℝ) :
    gaussSeqLinearMinimax Θ ε ≤
      ⨆ θ ∈ Θ, ∑' j, ENNReal.ofReal (c j ^ 2 * ε ^ 2 + (1 - c j) ^ 2 * θ j ^ 2) :=
  iInf_le (fun c : ℕ → ℝ ↦
    ⨆ θ ∈ Θ, ∑' j, ENNReal.ofReal (c j ^ 2 * ε ^ 2 + (1 - c j) ^ 2 * θ j ^ 2)) c

/-- A lower bound on the largest risk over {lean}`Θ` of every diagonal estimator is a lower bound on
the linear minimax risk. -/
theorem le_gaussSeqLinearMinimax {Θ : Set (ℕ → ℝ)} {ε : ℝ} {b : ℝ≥0∞}
    (h : ∀ c : ℕ → ℝ,
      b ≤ ⨆ θ ∈ Θ, ∑' j, ENNReal.ofReal (c j ^ 2 * ε ^ 2 + (1 - c j) ^ 2 * θ j ^ 2)) :
    b ≤ gaussSeqLinearMinimax Θ ε :=
  le_iInf h

/-- The linear minimax risk is monotone in the parameter set. -/
theorem gaussSeqLinearMinimax_mono {Θ Θ' : Set (ℕ → ℝ)} (h : Θ ⊆ Θ') (ε : ℝ) :
    gaussSeqLinearMinimax Θ ε ≤ gaussSeqLinearMinimax Θ' ε :=
  iInf_mono fun _ ↦ biSup_mono h

/-- The linear minimax risk over the zero parameter vanishes, attained by $`c = 0`. -/
@[simp]
theorem gaussSeqLinearMinimax_singleton_zero (ε : ℝ) : gaussSeqLinearMinimax {0} ε = 0 :=
  le_antisymm ((gaussSeqLinearMinimax_le 0 _ ε).trans_eq (by simp)) zero_le

/-- The linear minimax risk over the empty set vanishes. -/
@[simp]
theorem gaussSeqLinearMinimax_empty (ε : ℝ) : gaussSeqLinearMinimax ∅ ε = 0 :=
  le_antisymm ((gaussSeqLinearMinimax_mono (empty_subset {0}) ε).trans_eq
    (gaussSeqLinearMinimax_singleton_zero ε)) zero_le

/-- The minimax risk is at most the linear minimax risk, since every diagonal estimator is a
deterministic estimator. -/
theorem gaussSeqMinimax_le_gaussSeqLinearMinimax (Θ : Set (ℕ → ℝ)) (ε : ℝ) :
    gaussSeqMinimax Θ ε ≤ gaussSeqLinearMinimax Θ ε := by
  refine le_gaussSeqLinearMinimax fun c ↦ ?_
  refine (gaussSeqMinimax_le (Kernel.deterministic _ (measurable_diagonal_mul c)) Θ ε).trans_eq ?_
  exact biSup_congr fun θ _ ↦ gaussSeqRisk_deterministic_diagonal_mul c θ ε

end TauCeti
