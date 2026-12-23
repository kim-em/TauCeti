/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
import TauCeti.Analysis.InnerProductSpace.UnitVector
import scripts.DocRoles

set_option doc.verso true

/-!
# The maximum mean discrepancy

Let $`k : X \to X \to \mathbb{R}` be a positive-definite kernel with canonical feature map $`\Phi`,
given by {name}`Matrix.PosSemidef.kolmogorovFeature` into its Kolmogorov space $`H` and kernel mean
embedding $`m \mu = \int \Phi \, d\mu`. The _maximum mean discrepancy_ of two measures is the
distance of their mean embeddings, $`\operatorname{MMD}(\mu, \nu) = \|m \mu - m \nu\|`. It is a
pseudometric on measures, and it vanishes exactly when the two mean embeddings agree. It need not
separate probability measures: for the constant kernel $`1` all their mean embeddings coincide.

When $`\Phi` is integrable for $`\mu` and $`\nu`, every $`f \in H` integrates against $`\mu` through
the embedding, $`\langle f, m \mu \rangle = \int \langle f, \Phi(x) \rangle \, d\mu`
({name}`Matrix.PosSemidef.inner_kernelMeanEmbedding_eq_integral_inner`), so the MMD is the integral
probability metric of the unit ball of $`H`:

$`\operatorname{MMD}(\mu, \nu) = \sup_{\|f\| \le 1} \left(\int \langle f, \Phi(x) \rangle \, d\mu - \int \langle f, \Phi(x) \rangle \, d\nu\right)`.

The _witness function_ $`m \mu - m \nu` is the function
$`x \mapsto \int k(x, y) \, d\mu - \int k(x, y) \, d\nu`, in the sense that
$`\langle \Phi(x), m \mu - m \nu \rangle = \int k(x, y) \, d\mu - \int k(x, y) \, d\nu`
({name}`Matrix.PosSemidef.inner_kolmogorovFeature_kernelMeanEmbedding_sub`), and the supremum is
attained at the normalized witness $`\operatorname{MMD}(\mu, \nu)^{-1} \cdot (m \mu - m \nu)`. Since
$`\operatorname{MMD}(\mu, \nu)^2` unfolds to $`\|m \mu - m \nu\|^2`, its double integral form
$`\iint k \, d\mu \, d\mu - 2 \iint k \, d\mu \, d\nu + \iint k \, d\nu \, d\nu` is
{name}`Matrix.PosSemidef.norm_kernelMeanEmbedding_sub_sq`.

Without integrability the Bochner integral defining $`m \mu` is the junk value $`0`, so the
statements that relate the MMD to integrals carry $`\operatorname{Integrable}(\Phi, \mu)`; the
metric properties need no hypothesis.

## Main definitions

* {forward}`Matrix.PosSemidef.mmd`: the maximum mean discrepancy $`\|m \mu - m \nu\|`.

## Main results

* {forward}`Matrix.PosSemidef.mmd_eq_dist`:
  $`\operatorname{MMD}(\mu, \nu) = \operatorname{dist}(m \mu, m \nu)`; hence
  {forward (full := Matrix.PosSemidef.mmd_nonneg)}`mmd_nonneg`,
  {forward (full := Matrix.PosSemidef.mmd_self)}`mmd_self`,
  {forward (full := Matrix.PosSemidef.mmd_comm)}`mmd_comm`,
  {forward (full := Matrix.PosSemidef.mmd_triangle)}`mmd_triangle` and
  {forward (full := Matrix.PosSemidef.mmd_eq_zero_iff)}`mmd_eq_zero_iff`.
* {forward}`Matrix.PosSemidef.mmd_dirac_dirac`:
  $`\operatorname{MMD}(\delta_x, \delta_y) = \|\Phi(x) - \Phi(y)\|`; with the simp set of the
  Kolmogorov space, {tactic}`simp` evaluates $`\operatorname{MMD}(\delta_x, \delta_y)^2` to
  $`k(x, x) - 2 \cdot k(x, y) + k(y, y)`.
* {forward}`Matrix.PosSemidef.abs_integral_inner_sub_integral_inner_le`: the unit-ball bound
  $`\left|\int \langle f, \Phi \rangle \, d\mu - \int \langle f, \Phi \rangle \, d\nu\right| \le \|f\| \cdot \operatorname{MMD}(\mu, \nu)`.
* {forward}`Matrix.PosSemidef.mmd_eq_iSup_integral_inner_sub`: the MMD is the supremum over the unit
  ball.
* {forward}`Matrix.PosSemidef.integral_inner_normalize_sub_integral_inner_normalize_eq_mmd`: the
  normalized witness $`\operatorname{normalize}(m \mu - m \nu)` attains the supremum.
* {forward}`Matrix.PosSemidef.mmd_eq_iSup`: the integral form of the mean embedding, the unit-ball
  supremum, the witness function and the normalized witness, bundled in one statement.

## References

* A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Kluwer, 2004, §4.6, p. 210.
* A. Gretton, K. M. Borgwardt, M. J. Rasch, B. Schölkopf and A. Smola, _A kernel two-sample test_,
  J. Mach. Learn. Res. 13 (2012), 723--773, Lemmas 4 and 6.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Matrix.PosSemidef

variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}

/-- The _maximum mean discrepancy_ $`\|m \mu - m \nu\|` of two measures, the distance of their
kernel mean embeddings. It is meaningful when the feature map is integrable for both measures
(otherwise the embedding of that measure is the junk value $`0`). -/
def mmd (hk : Matrix.PosSemidef k) (μ ν : Measure X) : ℝ :=
  ‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖

/-- The defining formula of the MMD. -/
theorem mmd_def (hk : Matrix.PosSemidef k) (μ ν : Measure X) :
    hk.mmd μ ν = ‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖ :=
  (rfl)

/-! ### Metric properties -/

/-- The MMD is the distance of the mean embeddings in the Kolmogorov space. -/
theorem mmd_eq_dist (hk : Matrix.PosSemidef k) (μ ν : Measure X) :
    hk.mmd μ ν = dist (hk.kernelMeanEmbedding μ) (hk.kernelMeanEmbedding ν) := by
  rw [mmd_def, dist_eq_norm]

/-- The MMD is nonnegative. -/
@[simp]
theorem mmd_nonneg (hk : Matrix.PosSemidef k) (μ ν : Measure X) : 0 ≤ hk.mmd μ ν := by
  rw [mmd_def]
  exact norm_nonneg _

/-- The MMD of a measure with itself is $`0`. -/
@[simp]
theorem mmd_self (hk : Matrix.PosSemidef k) (μ : Measure X) : hk.mmd μ μ = 0 := by
  simp [mmd]

/-- The MMD is symmetric. -/
theorem mmd_comm (hk : Matrix.PosSemidef k) (μ ν : Measure X) : hk.mmd μ ν = hk.mmd ν μ := by
  rw [mmd_def, mmd_def, norm_sub_rev]

/-- The triangle inequality for the MMD. -/
theorem mmd_triangle (hk : Matrix.PosSemidef k) (μ ν ρ : Measure X) :
    hk.mmd μ ρ ≤ hk.mmd μ ν + hk.mmd ν ρ := by
  simpa only [mmd_eq_dist] using dist_triangle _ _ _

/-- The MMD vanishes exactly when the two mean embeddings agree. -/
@[simp]
theorem mmd_eq_zero_iff (hk : Matrix.PosSemidef k) {μ ν : Measure X} :
    hk.mmd μ ν = 0 ↔ hk.kernelMeanEmbedding μ = hk.kernelMeanEmbedding ν := by
  rw [mmd, norm_sub_eq_zero_iff]

/-- The MMD from the zero measure is the norm of the mean embedding. -/
@[simp]
theorem mmd_zero_right (hk : Matrix.PosSemidef k) (μ : Measure X) :
    hk.mmd μ 0 = ‖hk.kernelMeanEmbedding μ‖ := by
  simp [mmd]

/-- The MMD from the zero measure is the norm of the mean embedding. -/
@[simp]
theorem mmd_zero_left (hk : Matrix.PosSemidef k) (ν : Measure X) :
    hk.mmd 0 ν = ‖hk.kernelMeanEmbedding ν‖ := by
  simp [mmd]

/-- Scaling both measures by {lean}`c` scales the MMD by {lean}`c.toReal`. -/
@[simp]
theorem mmd_smul_measure (hk : Matrix.PosSemidef k) (c : ENNReal) (μ ν : Measure X) :
    hk.mmd (c • μ) (c • ν) = c.toReal * hk.mmd μ ν := by
  simp [mmd, ← smul_sub, norm_smul]

/-! ### Closed forms -/

/-- The MMD of two Dirac masses is the distance of the feature vectors of their points. -/
@[simp]
theorem mmd_dirac_dirac [MeasurableSingletonClass X] (hk : Matrix.PosSemidef k) (x y : X) :
    hk.mmd (Measure.dirac x) (Measure.dirac y) =
      ‖hk.kolmogorovFeature x - hk.kolmogorovFeature y‖ := by
  simp [mmd]

/-! ### The unit-ball supremum and the witness function -/

/-- *The unit-ball bound.* The integrals of $`x \mapsto \langle f, \Phi(x) \rangle` against
{lean}`μ` and {lean}`ν` differ by at most $`\|f\| \cdot \operatorname{MMD}(\mu, \nu)`. -/
theorem abs_integral_inner_sub_integral_inner_le (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν)
    (f : hk.KolmogorovSpace) :
    |∫ x, ⟪f, hk.kolmogorovFeature x⟫_ℝ ∂μ - ∫ x, ⟪f, hk.kolmogorovFeature x⟫_ℝ ∂ν| ≤
      ‖f‖ * hk.mmd μ ν := by
  rw [hk.integral_inner_sub_integral_inner hμ hν, mmd_def]
  exact abs_real_inner_le_norm _ _

/-- *The MMD is an integral probability metric*: it is the supremum, over the closed unit ball of
the Kolmogorov space, of the differences
$`\int \langle f, \Phi(x) \rangle \, d\mu - \int \langle f, \Phi(x) \rangle \, d\nu`. -/
theorem mmd_eq_iSup_integral_inner_sub (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    hk.mmd μ ν = ⨆ f : {f : hk.KolmogorovSpace // ‖f‖ ≤ 1},
      (∫ x, ⟪f.val, hk.kolmogorovFeature x⟫_ℝ ∂μ - ∫ x, ⟪f.val, hk.kolmogorovFeature x⟫_ℝ ∂ν) := by
  simp only [hk.integral_inner_sub_integral_inner hμ hν, mmd_def]
  exact TauCeti.norm_eq_iSup_real_inner _

/-- *The normalized witness attains the supremum*: integrated against {lean}`μ` and {lean}`ν`, the
normalized witness $`w`, the {name}`NormedSpace.normalize` of $`m \mu - m \nu`, that is
$`w = \operatorname{MMD}(\mu, \nu)^{-1} \cdot (m \mu - m \nu)` gives
$`\int \langle w, \Phi \rangle \, d\mu - \int \langle w, \Phi \rangle \, d\nu = \operatorname{MMD}(\mu, \nu)`.
When the MMD is $`0` both sides vanish, since then $`w = 0`. -/
theorem integral_inner_normalize_sub_integral_inner_normalize_eq_mmd (hk : Matrix.PosSemidef k)
    {μ ν : Measure X} (hμ : Integrable hk.kolmogorovFeature μ)
    (hν : Integrable hk.kolmogorovFeature ν) :
    ∫ x, ⟪NormedSpace.normalize (hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν),
        hk.kolmogorovFeature x⟫_ℝ ∂μ -
      ∫ x, ⟪NormedSpace.normalize (hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν),
        hk.kolmogorovFeature x⟫_ℝ ∂ν = hk.mmd μ ν := by
  rw [hk.integral_inner_sub_integral_inner hμ hν, mmd_def, NormedSpace.normalize]
  exact TauCeti.real_inner_inv_norm_smul_self _

/-- *The MMD and its witness*: the integral form of the mean embedding, the unit-ball
supremum form of the MMD, the witness function, and, when the MMD is nonzero, the normalized
witness, a unit vector attaining the supremum. -/
theorem mmd_eq_iSup (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    (∀ f : hk.KolmogorovSpace,
      ⟪f, hk.kernelMeanEmbedding μ⟫_ℝ = ∫ x, ⟪f, hk.kolmogorovFeature x⟫_ℝ ∂μ) ∧
    hk.mmd μ ν = ⨆ f : {f : hk.KolmogorovSpace // ‖f‖ ≤ 1},
      (∫ x, ⟪f.val, hk.kolmogorovFeature x⟫_ℝ ∂μ - ∫ x, ⟪f.val, hk.kolmogorovFeature x⟫_ℝ ∂ν) ∧
    (∀ x, ⟪hk.kolmogorovFeature x, hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν⟫_ℝ =
      ∫ y, k x y ∂μ - ∫ y, k x y ∂ν) ∧
    (hk.mmd μ ν ≠ 0 →
      ‖(hk.mmd μ ν)⁻¹ • (hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν)‖ = 1 ∧
      ∫ x, ⟪(hk.mmd μ ν)⁻¹ • (hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν),
          hk.kolmogorovFeature x⟫_ℝ ∂μ -
        ∫ x, ⟪(hk.mmd μ ν)⁻¹ • (hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν),
          hk.kolmogorovFeature x⟫_ℝ ∂ν = hk.mmd μ ν) :=
  ⟨hk.inner_kernelMeanEmbedding_eq_integral_inner hμ, hk.mmd_eq_iSup_integral_inner_sub hμ hν,
    hk.inner_kolmogorovFeature_kernelMeanEmbedding_sub hμ hν,
    fun h ↦ by
      have h₁ := NormedSpace.norm_normalize (sub_ne_zero.mpr (hk.mmd_eq_zero_iff.not.mp h))
      have h₂ := hk.integral_inner_normalize_sub_integral_inner_normalize_eq_mmd hμ hν
      rw [NormedSpace.normalize, ← mmd_def] at h₁ h₂
      exact ⟨h₁, h₂⟩⟩

end Matrix.PosSemidef
