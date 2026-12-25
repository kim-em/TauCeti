/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
public import TauCeti.MeasureTheory.Integral.Kernel.ContinuousMap
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.MeasureTheory.Integral.Kernel.WeaklySingular
import scripts.DocRoles

set_option doc.verso true

/-!
# Weakly singular kernels on a boundary

Let $`\Omega \subseteq \mathbb{R} \times E` be a Lipschitz domain, for instance a domain of class
$`C^2`, with compact boundary $`\Gamma = \partial\Omega` of dimension $`m = \dim E` and surface
measure $`\sigma` = {name}`TauCeti.boundaryMeasure` of $`\Omega`, seen on the subtype $`\Gamma` as
$`\operatorname{surfaceMeasure}(\Omega)`. Small balls centred on $`\Gamma` carry surface measure at
most a constant times $`r^m`, so every ball does, with another constant. Two consequences are the
tools of the classical theory of boundary integral equations:

* the *surface estimate*: for $`\alpha > 0` the integral of $`|x - y|^{\alpha - m}` over the
  boundary points $`y` with $`|x - y| < r` is at most $`C r^{\alpha}`, for every point $`x` of the
  ambient space and every radius $`r`;
* *weakly singular kernels are compact*: a kernel $`k` on $`\Gamma` continuous off the diagonal with
  $`|k(x, y)| \le M |x - y|^{\alpha - m}`, $`\alpha > 0`, is the kernel of a compact integral
  operator on the continuous functions on $`\Gamma` (Kress, Theorem 2.30), when $`m \ge 1`.

Kress states the compactness for $`\alpha \le m`; for $`\alpha > m` the kernel is bounded and the
theorem holds as well.

## Main results

* {forward}`Set.IsLipschitzDomainWith.exists_isKernelOperator_isCompactOperator_of_weaklySingular`:
  compactness of weakly singular kernels on the boundary of a Lipschitz domain.
* {forward}`TauCeti.exists_isKernelOperator_isCompactOperator_of_weaklySingular`: the same on a
  $`C^2` boundary.
* {forward}`TauCeti.lintegral_rpow_le_of_isC2Domain`: the surface estimate on a $`C^2` boundary.

## References

* R. Kress, _Linear Integral Equations_, 3rd ed., Springer, 2014, (2.9) and Theorem 2.30.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped ENNReal NNReal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}

namespace Set

open TauCeti

/-- *Weakly singular kernels on a Lipschitz boundary are compact.* Let
$`\Omega \subseteq \mathbb{R} \times E` be a Lipschitz domain with compact frontier, where
$`m = \dim E \ge 1` is the dimension of the boundary. A kernel {lean}`k` on the frontier that is
continuous off the diagonal and satisfies $`|k(x, y)| \le M |x - y|^{\alpha - m}` for $`x \ne y`,
with $`\alpha > 0`, is the kernel of a compact integral operator on the continuous functions on the
frontier, for the surface measure. Each kernel section multiplied by a continuous density is
integrable. -/
theorem IsLipschitzDomainWith.exists_isKernelOperator_isCompactOperator_of_weaklySingular
    [Nontrivial E] {L : ℝ≥0} (hΩ : Ω.IsLipschitzDomainWith L) [CompactSpace (frontier Ω)]
    (k : frontier Ω → frontier Ω → 𝕜) (hk : ContinuousOn (Function.uncurry k) {p | p.1 ≠ p.2})
    {M α : ℝ} (hα : 0 < α)
    (hkM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * ‖(x : WithLp 2 (ℝ × E)) - y‖ ^ (α - finrank ℝ E)) :
    (∀ (φ : C(frontier Ω, 𝕜)) (x : frontier Ω),
      Integrable (fun y ↦ k x y * φ y) (surfaceMeasure Ω)) ∧
      ∃ A : C(frontier Ω, 𝕜) →L[𝕜] C(frontier Ω, 𝕜),
        IsKernelOperator (surfaceMeasure Ω) k A ∧ IsCompactOperator A := by
  obtain ⟨C, hC⟩ :=
    hΩ.exists_forall_boundaryMeasure_closedBall_le (isCompact_iff_compactSpace.2 ‹_›)
  refine exists_isCompactOperator_of_weaklySingular_of_measure_closedBall_le (C := C)
    (M := M) (d := finrank ℝ E) (fun x r hr ↦ ?_) (Nat.cast_pos.2 finrank_pos) hk hα
    fun x y hxy ↦ ?_
  · -- A ball of the frontier is the trace of the ball of the ambient space.
    rw [surfaceMeasure_apply]
    refine (measure_mono ?_).trans (hC x r hr)
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  · rw [Subtype.dist_eq, dist_eq_norm]
    exact hkM x y hxy

end Set

namespace TauCeti

/-- *Weakly singular kernels on a $`C^2` boundary are compact* (Kress, Theorem 2.30). Let
$`\Omega \subseteq \mathbb{R} \times E` be a domain of class $`C^2` with compact frontier, where
$`m = \dim E \ge 1` is the dimension of the boundary. A kernel {lean}`k` on the frontier that is
continuous off the diagonal and satisfies $`|k(x, y)| \le M |x - y|^{\alpha - m}` for $`x \ne y`,
with $`\alpha > 0`, is the kernel of a compact integral operator on the continuous functions on the
frontier, for the surface measure. -/
theorem exists_isKernelOperator_isCompactOperator_of_weaklySingular [Nontrivial E]
    (hΩ : Ω.IsC2Domain) [CompactSpace (frontier Ω)] (k : frontier Ω → frontier Ω → 𝕜)
    (hk : ContinuousOn (Function.uncurry k) {p | p.1 ≠ p.2}) {M α : ℝ} (hα : 0 < α)
    (hkM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * ‖(x : WithLp 2 (ℝ × E)) - y‖ ^ (α - finrank ℝ E)) :
    ∃ A : C(frontier Ω, 𝕜) →L[𝕜] C(frontier Ω, 𝕜),
      IsKernelOperator (surfaceMeasure Ω) k A ∧ IsCompactOperator A :=
  ((hΩ.isLipschitzDomainWith one_pos).exists_isKernelOperator_isCompactOperator_of_weaklySingular
    k hk hα hkM).2

/-- *The surface estimate* on a $`C^2` boundary. Let $`\Omega \subseteq \mathbb{R} \times E` be a
domain of class $`C^2` with compact frontier, $`m = \dim E` the dimension of the boundary and
$`\alpha > 0`. There is a constant $`C` such that for every point $`x` of the ambient space and
every radius $`r` the integral of $`|x - y|^{\alpha - m}` over the boundary points $`y` with
$`|x - y| < r` is at most $`C r^{\alpha}`. -/
theorem lintegral_rpow_le_of_isC2Domain (hΩ : Ω.IsC2Domain) [CompactSpace (frontier Ω)] {α : ℝ}
    (hα : 0 < α) :
    ∃ C : ℝ, ∀ (x : WithLp 2 (ℝ × E)) (r : ℝ),
      ∫⁻ y in ball x r, ENNReal.ofReal (‖x - y‖ ^ (α - finrank ℝ E)) ∂boundaryMeasure Ω ≤
        ENNReal.ofReal (C * r ^ α) :=
  (hΩ.isLipschitzDomainWith one_pos).exists_lintegral_ball_rpow_le
    (isCompact_iff_compactSpace.2 ‹_›) hα

end TauCeti
