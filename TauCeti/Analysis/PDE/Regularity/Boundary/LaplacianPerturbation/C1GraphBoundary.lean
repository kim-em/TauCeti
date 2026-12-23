/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Graph.Patch
public import TauCeti.Analysis.PDE.Regularity.Boundary.LaplacianPerturbation
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.MeasureDensity
import TauCeti.Analysis.Sobolev.W1p.Hardy
import TauCeti.Topology.MetricSpace.Bounded
import scripts.DocRoles

set_option doc.verso true

/-!
# The Laplacian is $`W^{1,q}`-regular on a bounded $`C^1` domain

Meyers' perturbation argument
({module}`TauCeti.Analysis.PDE.Regularity.Boundary.LaplacianPerturbation`) proves the $`W^{1,p}`
theory of $`-\operatorname{div}(a \nabla u) = \operatorname{div}(F)` near $`p = 2`, for measurable
uniformly elliptic $`a`, on every domain $`\Omega` of finite measure on which the Laplacian is
$`W^{1,q}`-regular for some $`q > 2`: every $`w \in H^1_0(\Omega)` solving
$`-\Delta w = -\operatorname{div} H` with $`H \in L^q(\Omega)` has $`\|\nabla w\|_q \le K \|H\|_q`
({name}`TauCeti.PDE.LaplacianW1qRegular`). The range of exponents and the constants are explicit in
$`K` and the ellipticity ratio. For the solutions of the Dirichlet problem below $`2` in the usual
weak sense, the argument also asks that such a $`w` have the gradient of an element of
$`W^{1,q}_0(\Omega)` ({name}`TauCeti.PDE.LaplacianW1q0Regular`).

This file proves that both hypotheses hold on every bounded open set
$`\Omega \subseteq \mathbb{R}^{n+1}` with $`C^1` graph boundary ({name}`Set.HasC1GraphBoundary`),
for every finite $`q > 2`:

* {forward}`TauCeti.PDE.exists_laplacianW1qRegular_of_hasC1GraphBoundary`: there is $`K` with
  {name}`TauCeti.PDE.LaplacianW1qRegular` for Lebesgue measure, $`\Omega`, $`q` and $`K`. This is
  the global $`W^{1,q}` estimate up to a $`C^1` boundary
  ({name}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`)
  for the identity coefficient field.
* {forward}`TauCeti.PDE.exists_laplacianW1q0Regular_of_hasC1GraphBoundary`: there is $`K` with
  {name}`TauCeti.PDE.LaplacianW1q0Regular` for Lebesgue measure, $`\Omega`, $`q` and $`K`. A
  bounded $`C^1` domain is a Lipschitz domain, and on a bounded Lipschitz domain
  $`W^{1,q}`-regularity implies $`W^{1,q}_0`-regularity with the same constant
  ({forward}`TauCeti.PDE.laplacianW1q0Regular_of_isLipschitzDomain`): the complement has positive
  density at its points up to a fixed scale
  ({name}`Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`), and on
  such a set an element of $`H^1_0(\Omega)` whose gradient lies in $`L^q(\Omega)` lies in
  $`W^{1,q}_0(\Omega)`
  ({name}`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff`).

So the explicit-constant form of Meyers' Theorem 1 applies on bounded $`C^1` domains. Some
regularity of the boundary is needed for the second hypothesis: on the punctured disc it fails (see
{name}`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_laplacianW1q0Regular`).

## References

* N. G. Meyers, *An $`L^p`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa *17* (1963), 189–206, Theorem 1.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient

namespace TauCeti

namespace PDE

/-- *$`W^{1,q}`-regularity implies $`W^{1,q}_0`-regularity on a bounded Lipschitz domain.* Let
{lean}`Ω` be a bounded Lipschitz domain and $`1 \le q < \infty`. If the Laplacian is
$`W^{1,q}`-regular on {lean}`Ω` with constant {lean}`K` ({name}`TauCeti.PDE.LaplacianW1qRegular`),
it is $`W^{1,q}_0`-regular on {lean}`Ω` with the same constant
({name}`TauCeti.PDE.LaplacianW1q0Regular`). The complement of {lean}`Ω` has positive density at its
points up to a fixed scale
({name}`Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`), so an
element of $`H^1_0(\Omega)` whose gradient lies in $`L^q(\Omega)` lies in $`W^{1,q}_0(\Omega)`
({name}`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff`). -/
theorem laplacianW1q0Regular_of_isLipschitzDomain {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ ι)}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {K : ℝ≥0} (hq_top : q ≠ ⊤)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hLip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain F)
    (hlap : LaplacianW1qRegular mu Ω q K) : LaplacianW1q0Regular mu Ω q K := by
  -- The complement of the Lipschitz domain `Ω` has positive density up to the scale `1`.
  obtain ⟨θ, hθ, hdens⟩ := hLip.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff
    (μ := mu) hΩ.isCompact_frontier one_pos
  refine laplacianW1q0Regular_iff.2 ⟨hlap, fun w hw H hwH hH => ?_⟩
  have hwq : MemLp (W1p.gradient w) q (mu.restrict Ω) :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2 <|
      (hlap.eLpNorm_gradient_le hw hwH hH).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hH.eLpNorm_lt_top)
  obtain ⟨u, hu0, -, hug⟩ :=
    W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff hq_top hΩ hθ
      one_pos hdens hw hwq
  exact ⟨⟨u, hu0⟩, hug⟩

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- *The Laplacian is $`W^{1,q}`-regular on a bounded $`C^1` domain.* Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1` graph boundary
({name}`Set.HasC1GraphBoundary`) and let $`2 < q < \infty`. There is a constant $`K` such that every
$`w \in H^1_0(\Omega)` solving $`-\Delta w = -\operatorname{div} H` against test functions, with
$`H \in L^q(\Omega; \mathbb{R}^{n+1})`, has $`\|\nabla w\|_{L^q(\Omega)} \le K \|H\|_{L^q(\Omega)}`
({name}`TauCeti.PDE.LaplacianW1qRegular`). So Meyers' perturbation theorems, such as
{name}`TauCeti.PDE.memLp_gradient_and_eLpNorm_gradient_le_of_laplacianW1qRegular`, hold on
{lean}`Ω`. -/
theorem exists_laplacianW1qRegular_of_hasC1GraphBoundary {q : ℝ≥0∞} (hq : 2 < q)
    (hq_top : q ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary) :
    ∃ K : ℝ≥0, LaplacianW1qRegular volume Ω q K := by
  -- The case `a = 1` of the global `W^{1,q}` estimate up to a `C¹` boundary.
  obtain ⟨K, hK⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph hq hq_top hΩ hbdry
      aestronglyMeasurable_const (fun _ _ => continuousWithinAt_const)
      (uniformlyEllipticOn_const_one_one _)
  exact ⟨K, laplacianW1qRegular_iff.2 fun w hw H hwH hH => (hK w H hw hwH hH).2⟩

/-- *The Laplacian is $`W^{1,q}_0`-regular on a bounded $`C^1` domain.* Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1` graph boundary
({name}`Set.HasC1GraphBoundary`) and let $`2 < q < \infty`. There is a constant $`K` such that every
$`w \in H^1_0(\Omega)` solving $`-\Delta w = -\operatorname{div} H` against test functions, with
$`H \in L^q(\Omega; \mathbb{R}^{n+1})`, has $`\|\nabla w\|_{L^q(\Omega)} \le K \|H\|_{L^q(\Omega)}`
and the gradient of an element of $`W^{1,q}_0(\Omega)` ({name}`TauCeti.PDE.LaplacianW1q0Regular`).
So Meyers' well-posedness below $`2` for the usual weak solutions,
{name}`existsUnique_forall_energyFormIntegral_eq_divergence_of_laplacianW1q0Regular` in the
TauCeti.PDE namespace, holds on {lean}`Ω`. -/
theorem exists_laplacianW1q0Regular_of_hasC1GraphBoundary {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 2 < q) (hq_top : q ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary) :
    ∃ K : ℝ≥0, LaplacianW1q0Regular volume Ω q K := by
  obtain ⟨K, hK⟩ := exists_laplacianW1qRegular_of_hasC1GraphBoundary hq hq_top hΩ hbdry
  exact ⟨K, laplacianW1q0Regular_of_isLipschitzDomain (F := EuclideanSpace ℝ (Fin n)) hq_top hΩ
    (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain (n := n) (by simp)) hK⟩

end PDE

end TauCeti
