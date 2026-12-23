/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Basic
import TauCeti.Analysis.Sobolev.Local.MeanOscillation
import scripts.DocRoles

set_option doc.verso true

/-!
# Averages of critical gauge transformations over small balls lie near $`G`

Let $`G` be a closed subgroup of $`U(n)` and let $`O \in G^{1,d}_{\mathrm{loc}}(\Omega)` on an open
subset $`\Omega` of a $`d`-dimensional real inner product space. Such an $`O` need not be
continuous, and its mollifications need not take values in $`G`. They do lie close to $`G`: for a
compact $`S \subseteq \Omega` and $`\varepsilon > 0`, every weighted average $`\int \rho O` over a
small enough ball $`B` centred in $`S`, with a weight $`\rho` of integral one vanishing off $`B` and
bounded by a fixed multiple of $`1 / \mu(B)`, lies within $`\varepsilon` of $`G`
({forward}`ClosedSubgroup.MemWkpLoc.exists_pos_forall_integral_smul_mem_thickening`). The
mollification $`O_\delta(x) = \int \zeta(y) O(x - \delta h(x) y) \, dy` at a point $`x` with
$`\delta h(x) > 0` is such an average over $`B(x, \delta h(x))` when the mollifier $`\zeta` vanishes
off the unit ball.

The bound behind this is the scale-invariant mean oscillation estimate
{name}`TauCeti.exists_infEDist_integral_smul_le`,
$`\operatorname{dist}(\int \rho O, G) \lesssim \|\partial O\|_{L^d(B)}`, together with the uniform
smallness of $`\|\partial O\|_{L^d(B)}` on small balls. Taking $`\varepsilon` such that the
nearest-point retraction
{name (scope := "TauCeti.Geometry.Lie.Subgroup.Unitary.NearestPoint")}`TauCeti.ClosedSubgroup.matrixNearestPoint`
is smooth on the $`\varepsilon`-neighbourhood of $`G`
({name (scope := "TauCeti.Geometry.Lie.Subgroup.Unitary.NearestPoint")}`TauCeti.ClosedSubgroup.exists_pos_contDiffOn_matrixNearestPoint`),
mollifications of $`O` at small enough scales take values in that neighbourhood, so composing them
with the retraction gives $`G`-valued maps, the candidate smooth approximations of $`O`. Their
smoothness and convergence to $`O` are not proved here.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemma 3.2.
* R. Schoen and K. Uhlenbeck, _Boundary regularity and the Dirichlet problem for harmonic maps_,
  J. Differential Geom. 18 (1983), 253–268, §4.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Matrix.Norms.Frobenius

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
  {Ω : Opens E} {O : E → Matrix n n 𝕜}

/-- *Averages of a critical gauge transformation over small balls lie near {lean}`G`.* Let
$`O \in G^{1,d}_{\mathrm{loc}}(\Omega)`, where $`d` is the dimension, and let $`S \subseteq \Omega`
be compact. For every $`c \ge 0` and $`\varepsilon > 0` there is $`r_0 > 0` such that, for every
ball $`B = B(x, r)` with centre $`x \in S` and radius $`r \le r_0`, every average $`\int \rho O`
with a weight $`\rho` of integral $`1` that vanishes off $`B` and satisfies $`|\rho| \le c / \mu(B)`
on $`B` lies in the {lean}`ε`-neighbourhood of {lean}`G` in the matrices. -/
theorem MemWkpLoc.exists_pos_forall_integral_smul_mem_thickening
    (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ) {S : Set E} (hS : IsCompact S) (hSΩ : S ⊆ Ω)
    (c : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ x ∈ S, ∀ r ≤ r₀, ∀ ρ : E → ℝ, (∀ y ∉ ball x r, ρ y = 0) →
      (∀ y ∈ ball x r, ‖ρ y‖ ≤ c / μ.real (ball x r)) → ∫ y, ρ y ∂μ = 1 →
        ∫ y, ρ y • O y ∂μ ∈ thickening ε (((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) := by
  obtain ⟨r₀, hr₀, hr₀ε⟩ := (h.memW1pLoc le_rfl).exists_pos_forall_infEDist_integral_smul_lt
    h.ae_mem hS hSΩ c (ENNReal.ofReal_pos.2 hε)
  exact ⟨r₀, hr₀, fun x hx r hrr₀ ρ hρs hρc hρ1 =>
    mem_thickening_iff_infEDist_lt.2 (hr₀ε x hx r hrr₀ ρ hρs hρc hρ1)⟩

end ClosedSubgroup
