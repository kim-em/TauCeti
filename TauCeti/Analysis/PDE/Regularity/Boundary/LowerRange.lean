/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp
import TauCeti.Analysis.PDE.EnergyForm.HolderConjugate
public import TauCeti.Analysis.PDE.Regularity.Boundary.Meyers
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.MeasureDensity
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.Hardy
import TauCeti.Data.ENNReal.Holder
import TauCeti.Topology.MetricSpace.Bounded
import scripts.DocRoles

set_option doc.verso true

/-!
# Well-posedness of the $`W^{1,p}` Dirichlet problem below the exponent $`2`

Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1` graph boundary
({name}`Set.HasC1GraphBoundary`): near each frontier point, $`\Omega` is the region above the graph
of a $`C^1` function with bounded derivative. Let $`a` be measurable on $`\Omega`, uniformly
elliptic with constants $`\lambda, \Lambda` on $`\operatorname{closure}(\Omega)`, not necessarily
symmetric, and continuous within $`\Omega` at every point of $`\operatorname{closure}(\Omega)`. Let
$`1 < p \le 2`, and let $`q \ge 2` be the conjugate exponent. This file proves the $`W^{1,p}`
estimate, existence and uniqueness for the Dirichlet problem

$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in $`\Omega`, $`u = 0` on $`\partial\Omega`,

with $`F \in L^p(\Omega; \mathbb{R}^{n+1})`, which need not be square integrable.

* *The estimate.* There is a constant $`C` such that every $`u \in W^{1,p}_0(\Omega)` with
  $`\int_\Omega \langle \nabla v, a \nabla u \rangle = -\int_\Omega \langle F, \nabla v \rangle` for
  every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)` satisfies
  $`\|\nabla u\|_{L^p(\Omega)} \le C \|F\|_{L^p(\Omega)}`
  ({forward}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_continuousWithinAt_of_contDiff_graph_of_le_two`).
  These test functions include $`C_c^{\infty}(\Omega)`, and every solution $`u \in H^1_0(\Omega)` of
  the problem with $`F \in L^2(\Omega)`, tested against all of $`H^1_0(\Omega)`, is such a solution
  ({name}`TauCeti.W1p0.ofExponentLEL`). The right-hand side involves only $`\|F\|_{L^p}`, a weaker
  norm than $`\|F\|_{L^2}`.
* *Existence.* For every $`F \in L^p(\Omega; \mathbb{R}^{n+1})` there is $`u \in W^{1,p}_0(\Omega)`
  with $`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`
  and $`\|\nabla u\|_{L^p(\Omega)} \le C \|F\|_{L^p(\Omega)}`
  ({forward (full := TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le_of_contDiff_graph)}`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le_of_contDiff_graph`,
  in the TauCeti.PDE namespace).
* *The two solution classes agree.* On a bounded open set whose complement has density at least
  $`\theta > 0` at its points up to a scale $`r_0 > 0`, such as a bounded Lipschitz domain, every
  $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)` is an element of $`W^{1,q}_0(\Omega)`, and
  conversely, so the two weak formulations above are the same
  ({forward}`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_measureReal_ball_diff`,
  {forward}`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_isLipschitzDomain`). Hence every
  solution in the second class obeys the estimate
  ({forward (full := TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_contDiff_graph)}`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_contDiff_graph`,
  in the TauCeti.PDE namespace).
* *Well-posedness.* Two solutions in the second class with the same datum $`F` are equal
  ({forward}`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_contDiff_graph`): their
  difference solves the problem with datum $`0`, so its gradient vanishes by the estimate, and an
  element of $`W^{1,p}_0(\Omega)` with vanishing gradient is zero. So for every
  $`F \in L^p(\Omega; \mathbb{R}^{n+1})` the problem has exactly one solution in the second class
  ({forward (full := TauCeti.PDE.existsUnique_forall_energyFormIntegral_eq_divergence_of_contDiff_graph)}`existsUnique_forall_energyFormIntegral_eq_divergence_of_contDiff_graph`,
  in the TauCeti.PDE namespace).

Together with global $`W^{1,p}` regularity for $`2 < p < \infty`
({name}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`),
this gives the gradient estimate for the Dirichlet problem on a bounded $`C^1` domain at every
exponent $`1 < p < \infty`. Unlike Meyers' estimate below $`2` on general domains
({name}`TauCeti.PDE.exists_eLpNorm_gradient_conjExponent_le_divergence`), which holds only for
exponents close to $`2`, the range here is the whole interval $`1 < p \le 2`, at the price of a
$`C^1` boundary and coefficients continuous up to the boundary.

For coefficients that are only measurable, the same conclusions hold in Meyers' range
$`(2+\varepsilon)/(1+\varepsilon) \le p < 2`, for the exponent $`\varepsilon > 0` of Meyers'
estimate, and for the usual weak solutions, on every bounded open set whose complement has density
at least $`\theta > 0` at its points up to a scale $`r_0 > 0`, the setting of Meyers' estimates: no
further regularity of the boundary is needed. A solution $`u \in W^{1,p}(\Omega)` tested against
$`C_c^{\infty}(\Omega)` is tested against all of $`W^{1,q}_0(\Omega)`
({name}`TauCeti.PDE.UniformlyEllipticOn.forall_energyFormIntegral_eq_iff_forall_testFunction`), so
on such a set the usual weak solutions are the solutions of both classes above. Meyers' estimate
below $`2` therefore holds for every weak solution
({forward}`TauCeti.PDE.exists_eLpNorm_gradient_conjExponent_le_divergence_of_forall_testFunction`),
and for every $`F \in L^p(\Omega; \mathbb{R}^n)` the problem has exactly one weak solution in
$`W^{1,p}_0(\Omega)`
({forward (full := TauCeti.PDE.exists_existsUnique_forall_testFunction_setIntegral_matrixBilinearForm_eq_divergence)}`exists_existsUnique_forall_testFunction_setIntegral_matrixBilinearForm_eq_divergence`,
in the TauCeti.PDE namespace).

## The argument

The estimate is the dual of the regularity statement above $`2`, applied to the adjoint problem. For
a bounded field $`g` vanishing off a set of finite measure, let $`v \in H^1_0(\Omega)` solve
$`-\partial_j(a^{ij} \partial_i v) = \partial_i g^i`. Its coefficient $`a^T` satisfies the same
hypotheses as $`a`, so for $`q > 2` the regularity statement gives $`\nabla v \in L^q(\Omega)` with
$`\|\nabla v\|_{L^q} \le C \|g\|_{L^q}`; for $`q = 2` this is the energy estimate. So $`v` is an
admissible test function for $`u`, and the equation of $`v` holds against $`u`, which gives
$`\int_\Omega \langle \nabla u, g \rangle = \int_\Omega \langle F, \nabla v \rangle`. Hölder's
inequality bounds this by $`C \|F\|_{L^p} \|g\|_{L^q}`, and such fields $`g` norm $`L^p`. This
duality argument is {name}`TauCeti.PDE.eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose`,
shared with Meyers' estimate below $`2` on general domains. On any domain of finite measure, it
turns regularity of the adjoint problem above $`2` into the estimate below $`2`
({name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_le_two_of_forall_memLp_gradient_transpose`), and
the estimate gives uniqueness
({name}`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le`); these
serve every class of coefficients whose adjoint problem is regular, such as those of vanishing mean
oscillation
({module -checked}`TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.LowerRange`).

Existence follows by density
({name}`TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le`): the
estimate applies to the $`H^1_0(\Omega)` solutions for square integrable data, and these converge in
$`W^{1,p}_0(\Omega)` when the data converge in $`L^p(\Omega)`.

## References

* N. G. Meyers, *An $`L^p`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa *17* (1963), 189–206, Theorem 1 (the
  duality argument below $`2`).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Matrix Distributions Gradient

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- *The global $`W^{1,p}` estimate on a bounded $`C^1` domain for $`1 < p \le 2`.* Let
$`1 < p \le 2` with conjugate exponent {lean}`q`, and let $`\Omega \subseteq \mathbb{R}^{n+1}` be a
bounded open set with $`C^1` graph boundary ({name}`Set.HasC1GraphBoundary`). Let {lean}`a` be
measurable on {lean}`Ω`, uniformly elliptic with constants $`\lambda, \Lambda` on
$`\operatorname{closure}(\Omega)`, not necessarily symmetric, and continuous within {lean}`Ω` at
every point of $`\operatorname{closure}(\Omega)`. There is a constant $`C` such that every
$`u \in W^{1,p}_0(\Omega)` solving $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in the sense
that $`\int_\Omega \langle \nabla v, a \nabla u \rangle = -\int_\Omega \langle F, \nabla v \rangle`
for every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)` satisfies

$`\|\nabla u\|_{L^p(\Omega)} \le C \|F\|_{L^p(\Omega)}`.

The constant depends on {lean}`Ω`, its boundary charts, {lean}`p`, $`\lambda`, $`\Lambda` and
{lean}`a`, but not on $`u` or $`F`. The test functions include $`C_c^{\infty}(\Omega)`, and every
$`u \in H^1_0(\Omega)` solving the equation against all of $`H^1_0(\Omega)` is such a solution
({name}`TauCeti.W1p0.ofExponentLEL`). -/
theorem exists_eLpNorm_gradient_le_of_continuousWithinAt_of_contDiff_graph_of_le_two
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p0 volume Ω p) (F : E → E),
      (∀ v : W1p0 volume Ω 2,
        MemLp (W1p.gradient (v : W1p volume Ω 2)) q (volume.restrict Ω) →
        ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Ω 2) x)
          (W1p.gradient (u : W1p volume Ω p) x) =
            -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
      eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
        C * eLpNorm F p (volume.restrict Ω) := by
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  exact exists_eLpNorm_gradient_le_of_le_two_of_forall_memLp_gradient_transpose hp2
    hΩ.measure_lt_top.ne (hell.mono_set subset_closure) ha fun hq2 =>
      exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph hq2 hq_top hΩ
        hbdry (continuous_id.matrix_transpose.comp_aestronglyMeasurable ha)
        (fun x hx => continuous_id.matrix_transpose.continuousAt.comp_continuousWithinAt
          (hcont x hx)) hell.transpose

/-- *The Dirichlet problem on a bounded $`C^1` domain with $`L^p` divergence data, $`1 < p \le 2`.*
Let $`1 < p \le 2` with conjugate exponent {lean}`q`, and let $`\Omega \subseteq \mathbb{R}^{n+1}`
be a bounded open set with $`C^1` graph boundary ({name}`Set.HasC1GraphBoundary`). Let {lean}`a` be
measurable on {lean}`Ω`, uniformly elliptic with constants $`\lambda, \Lambda` on
$`\operatorname{closure}(\Omega)`, not necessarily symmetric, and continuous within {lean}`Ω` at
every point of $`\operatorname{closure}(\Omega)`. There is a constant $`C` such that for every
$`F \in L^p(\Omega; \mathbb{R}^{n+1})`, which need not be square integrable, the problem
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in {lean}`Ω`, $`u = 0` on $`\partial\Omega`,
has a solution $`u \in W^{1,p}_0(\Omega)` in the sense that
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`, with

$`\|\nabla u\|_{L^p(\Omega)} \le C \|F\|_{L^p(\Omega)}`. -/
theorem exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) :
    ∃ C : ℝ≥0, ∀ F : E → E, MemLp F p (volume.restrict Ω) →
      ∃ u : W1p0 volume Ω p,
        (∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
            (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
          -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) ∧
        eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
          C * eLpNorm F p (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_gradient_le_of_continuousWithinAt_of_contDiff_graph_of_le_two
    (q := q) hp hp2 hΩ hbdry ha hcont hell
  exact ⟨C, fun F hF => exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le hp2
    hΩ.measure_lt_top.ne (hell.mono_set subset_closure) ha ENNReal.coe_ne_top hC hF⟩

/-! ### The $`W^{1,q}_0` test class -/

section TestClass

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

/-- *The $`W^{1,q}_0(\Omega)` test class under an exterior measure density condition.* Let {lean}`Ω`
be a bounded open subset of $`\mathbb{R}^n`, $`n \ge 1`, with an additive Haar measure, whose
complement has density at least $`\theta > 0` at its points up to a scale $`r_0 > 0`, and let
$`2 \le q < \infty`. A function $`u \in W^{1,p}(\Omega)` satisfies
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)` exactly
when it satisfies
$`\int_\Omega \langle \nabla v, a \nabla u \rangle = -\int_\Omega \langle F, \nabla v \rangle` for
every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)`: the two classes of test functions are
the same
({name}`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff`). Below
the exponent $`2`, the first is the weak formulation in which solutions are constructed by density,
the second the one in which the duality argument estimates them. -/
theorem forall_energyFormIntegral_eq_iff_of_measureReal_ball_diff [Nonempty ι]
    {Ω : Opens (EuclideanSpace ℝ ι)} (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    {θ r₀ : ℝ} (hθ : 0 < θ) (hr₀ : 0 < r₀)
    (hdens : ∀ z ∉ (Ω : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
      θ * mu.real (Metric.ball z r) ≤ mu.real (Metric.ball z r \ (Ω : Set (EuclideanSpace ℝ ι))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h2q : 2 ≤ q) (hq : q ≠ ∞)
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (u : W1p mu Ω p) :
    (∀ v : W1p0 mu Ω q, energyFormIntegral (mu.restrict Ω) a 0 0 (jetField u)
        (jetField (v : W1p mu Ω q)) = -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p mu Ω q) x⟫_ℝ ∂mu) ↔
      ∀ v : W1p0 mu Ω 2, MemLp (W1p.gradient (v : W1p mu Ω 2)) q (mu.restrict Ω) →
        ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Ω 2) x)
          (W1p.gradient u x) ∂mu = -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu :=
  -- `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)` is an element of `W^{1,q}_0(Ω)`.
  forall_energyFormIntegral_eq_iff_of_forall_exists_gradient_ae_eq hb.measure_lt_top.ne h2q
    (fun v hvq => by
      obtain ⟨w, hw0, -, hwg⟩ :=
        W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff hq hb hθ hr₀
          hdens v.property hvq
      exact ⟨⟨w, hw0⟩, hwg⟩) a F u

/-- *The $`W^{1,q}_0(\Omega)` test class on a bounded Lipschitz domain.* Let {lean}`Ω` be a bounded
Lipschitz domain of $`\mathbb{R}^n`, $`n \ge 1`, with an additive Haar measure, and let
$`2 \le q < \infty`. A function $`u \in W^{1,p}(\Omega)` satisfies
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)` exactly
when it satisfies
$`\int_\Omega \langle \nabla v, a \nabla u \rangle = -\int_\Omega \langle F, \nabla v \rangle` for
every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)`. This is
{name}`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_measureReal_ball_diff`, since the complement
of a bounded Lipschitz domain has density at least $`\theta > 0` at its points up to a scale
$`r_0 > 0` ({name}`Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`).
-/
theorem forall_energyFormIntegral_eq_iff_of_isLipschitzDomain [Nonempty ι] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {Ω : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (h2q : 2 ≤ q) (hq : q ≠ ∞) (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : W1p mu Ω p) :
    (∀ v : W1p0 mu Ω q, energyFormIntegral (mu.restrict Ω) a 0 0 (jetField u)
        (jetField (v : W1p mu Ω q)) = -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p mu Ω q) x⟫_ℝ ∂mu) ↔
      ∀ v : W1p0 mu Ω 2, MemLp (W1p.gradient (v : W1p mu Ω 2)) q (mu.restrict Ω) →
        ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Ω 2) x)
          (W1p.gradient u x) ∂mu = -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu := by
  obtain ⟨θ, hθ, hdens⟩ := hΩ.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff (μ := mu)
    hb.isCompact_frontier one_pos
  exact forall_energyFormIntegral_eq_iff_of_measureReal_ball_diff hb hθ one_pos hdens h2q hq a F u

end TestClass

/-- *The global $`W^{1,p}` estimate on a bounded $`C^1` domain for $`1 < p \le 2`, against
$`W^{1,q}_0` test functions.* Let $`1 < p \le 2` with conjugate exponent {lean}`q`, and let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1` graph boundary
({name}`Set.HasC1GraphBoundary`). Let {lean}`a` be measurable on {lean}`Ω`, uniformly elliptic with
constants $`\lambda, \Lambda` on $`\operatorname{closure}(\Omega)`, not necessarily symmetric, and
continuous within {lean}`Ω` at every point of $`\operatorname{closure}(\Omega)`. There is a constant
$`C` such that every $`u \in W^{1,p}_0(\Omega)` solving
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in the sense that
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)` satisfies
$`\|\nabla u\|_{L^p(\Omega)} \le C \|F\|_{L^p(\Omega)}`. This is the solution class in which the
solutions are constructed, and its test functions are those of the estimate
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_continuousWithinAt_of_contDiff_graph_of_le_two`
({name}`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_isLipschitzDomain`). -/
theorem exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p0 volume Ω p) (F : E → E),
      (∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
          (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
        -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) →
      eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
        C * eLpNorm F p (volume.restrict Ω) := by
  have hq : 2 ≤ q := ENNReal.HolderConjugate.two_le hp2
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  obtain ⟨C, hC⟩ := exists_eLpNorm_gradient_le_of_continuousWithinAt_of_contDiff_graph_of_le_two
    (q := q) hp hp2 hΩ hbdry ha hcont hell
  exact ⟨C, fun u F hu => hC u F ((forall_energyFormIntegral_eq_iff_of_isLipschitzDomain
    (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain (n := n) (by simp)) hΩ hq hq_top a F _).1
      hu)⟩

/-- *Uniqueness for the Dirichlet problem on a bounded $`C^1` domain with divergence data,
$`1 < p \le 2`.* Let $`1 < p \le 2` with conjugate exponent {lean}`q`, and let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1` graph boundary
({name}`Set.HasC1GraphBoundary`). Let {lean}`a` be measurable on {lean}`Ω`, uniformly elliptic on
$`\operatorname{closure}(\Omega)`, not necessarily symmetric, and continuous within {lean}`Ω` at
every point of $`\operatorname{closure}(\Omega)`. If $`u_1, u_2 \in W^{1,p}_0(\Omega)` both solve
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in the sense that
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`, then
$`u_1 = u_2`. -/
theorem eq_of_forall_energyFormIntegral_eq_divergence_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) {F : E → E}
    {u₁ u₂ : W1p0 volume Ω p}
    (hu₁ : ∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u₁ : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
      -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ)
    (hu₂ : ∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u₂ : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
      -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) :
    u₁ = u₂ := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_contDiff_graph (q := q) hp hp2 hΩ
      hbdry ha hcont hell
  exact eq_of_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le
    (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2) (hell.mono_set subset_closure) ha hC hu₁ hu₂

/-- *Well-posedness of the Dirichlet problem on a bounded $`C^1` domain with $`L^p` divergence data,
$`1 < p \le 2`.* Let $`1 < p \le 2` with conjugate exponent {lean}`q`, and let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1` graph boundary
({name}`Set.HasC1GraphBoundary`). Let {lean}`a` be measurable on {lean}`Ω`, uniformly elliptic with
constants $`\lambda, \Lambda` on $`\operatorname{closure}(\Omega)`, not necessarily symmetric, and
continuous within {lean}`Ω` at every point of $`\operatorname{closure}(\Omega)`. For every
$`F \in L^p(\Omega; \mathbb{R}^{n+1})`, which need not be square integrable, the problem
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in {lean}`Ω`, $`u = 0` on $`\partial\Omega`,
has exactly one solution $`u \in W^{1,p}_0(\Omega)` in the sense that
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`. It obeys
the estimate
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_contDiff_graph`. -/
theorem existsUnique_forall_energyFormIntegral_eq_divergence_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) {F : E → E}
    (hF : MemLp F p (volume.restrict Ω)) :
    ∃! u : W1p0 volume Ω p, ∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
      -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ := by
  obtain ⟨_, hex⟩ :=
    exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le_of_contDiff_graph
      (q := q) hp hp2 hΩ hbdry ha hcont hell
  obtain ⟨u, hu, -⟩ := hex F hF
  exact ⟨u, hu, fun w hw =>
    eq_of_forall_energyFormIntegral_eq_divergence_of_contDiff_graph hp hp2 hΩ hbdry ha hcont hell
      hw hu⟩

/-! ### Meyers' range under an exterior measure density condition -/

section MeyersDensity

open Metric Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- On a bounded open set whose complement has density at least $`\theta > 0` at its points up to a
scale $`r_0 > 0`, for $`\varepsilon > 0` and the conjugate exponent {lean}`p` of $`2 + \varepsilon`,
a weak solution $`u \in W^{1,p}(\Omega)` of $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i`
tested against $`C_c^{\infty}(\Omega)` is one tested against every $`v \in H^1_0(\Omega)` with
$`\nabla v \in L^{2+\varepsilon}(\Omega)`, the solution class of Meyers' estimates below $`2`, and
conversely. -/
private theorem forall_setIntegral_matrixBilinearForm_eq_iff_forall_testFunction [Nonempty ι]
    {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate (ENNReal.ofReal (2 + ε))]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {θ r₀ : ℝ} (hθ : 0 < θ)
    (hr₀ : 0 < r₀) (hdens : ∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
      θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι))))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF : MemLp F p (mu.restrict Omega)) (u : W1p mu Omega p) :
    (∀ v : W1p0 mu Omega 2,
      MemLp (W1p.gradient (v : W1p mu Omega 2)) (ENNReal.ofReal (2 + ε)) (mu.restrict Omega) →
      ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
        (W1p.gradient u x) ∂mu = -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) ↔
      ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient u x) ∂mu =
        -∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + ε) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have : Fact (1 ≤ ENNReal.ofReal (2 + ε)) := ⟨one_le_two.trans h2⟩
  exact (forall_energyFormIntegral_eq_iff_of_measureReal_ball_diff hb hθ hr₀ hdens h2
    ENNReal.ofReal_ne_top a F u).symm.trans
      (h.forall_energyFormIntegral_eq_iff_forall_testFunction ha hF u)

/-- *Meyers' global estimate below $`2` on a bounded open set, for weak solutions.* Let $`K` bound
the ellipticity ratio and let $`\theta > 0`. There is a constant $`A`, depending only on the
dimension and the normalization of {lean}`mu`, and for each
$`0 < \varepsilon \le \operatorname{meyersGain}(n, A(1 + K^2, 1 + \theta^{-1}))` a constant $`C`,
depending only on the dimension, $`K`, $`\theta` and $`\varepsilon`, with the following property for
the exponent $`p = (2+\varepsilon)/(1+\varepsilon)`, the conjugate of $`2 + \varepsilon`. Let
$`\Omega \subseteq \mathbb{R}^n` be a bounded open set whose complement has density at least
$`\theta` at its points up to a scale $`r_0 > 0`, as every bounded Lipschitz domain does for some
$`\theta` and $`r_0`
({name}`Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`). Let $`a`
be measurable and uniformly elliptic on $`\Omega` with constants
$`0 < \lambda \le \Lambda \le K \lambda`, let $`F \in L^p(\Omega; \mathbb{R}^n)`, and let
$`u \in W^{1,p}_0(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in the usual sense:
$`\int_\Omega \langle \nabla \varphi, a \nabla u \rangle = -\int_\Omega \langle F, \nabla \varphi \rangle`
for every $`\varphi \in C_c^{\infty}(\Omega)`. Then

$`\|\nabla u\|_{L^p(\Omega)} \le \left(C\left(1 + (|\Omega| / |B_{r_0}|)^{\varepsilon/2}\right)\right)^{1/(2+\varepsilon)} \|F\|_{L^p(\Omega)} / \lambda`,

where $`B_{r_0}` is a ball of radius $`r_0`. This is
{name}`TauCeti.PDE.exists_eLpNorm_gradient_conjExponent_le_divergence` for every weak solution:
under the density condition the solutions tested against $`C_c^{\infty}(\Omega)` are those tested
against every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^{2+\varepsilon}(\Omega)`
({name}`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff`). -/
theorem exists_eLpNorm_gradient_conjExponent_le_divergence_of_forall_testFunction [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) → ∃ C : ℝ≥0,
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate (ENNReal.ofReal (2 + ε))]
        {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega p}
        {r₀ : ℝ},
      Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)) →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F p (mu.restrict Omega) →
      (∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient (u : W1p mu Omega p) x) ∂mu =
        -∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ →
      eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) ≤
        (C * (1 + (mu Omega / mu (ball 0 r₀)) ^ (ε / 2))) ^ (2 + ε)⁻¹ *
          eLpNorm F p (mu.restrict Omega) / ENNReal.ofReal lam := by
  obtain ⟨A, hM⟩ := exists_eLpNorm_gradient_conjExponent_le_divergence (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle => ?_⟩
  obtain ⟨C, hC⟩ := hM K hθ ε hε hεle
  exact ⟨C, fun hb h hK ha hF hu hdens hr₀ => hC h hK ha
    ((forall_setIntegral_matrixBilinearForm_eq_iff_forall_testFunction hε hb hθ hr₀ hdens h ha hF
      _).2 hu) hdens hr₀ hb.measure_lt_top.ne⟩

/-- *Well-posedness of the Dirichlet problem in $`W^{1,p}_0` below $`2` on a bounded open set.* Let
$`K` bound the ellipticity ratio and let $`\theta > 0`. There is a constant $`A`, depending only on
the dimension and the normalization of {lean}`mu`, with the following property for every
$`0 < \varepsilon \le \operatorname{meyersGain}(n, A(1 + K^2, 1 + \theta^{-1}))` and the conjugate
exponent $`p = (2+\varepsilon)/(1+\varepsilon)` of $`2 + \varepsilon`. Let
$`\Omega \subseteq \mathbb{R}^n` be a bounded open set whose complement has density at least
$`\theta` at its points up to a scale $`r_0 > 0`, as every bounded Lipschitz domain does for some
$`\theta` and $`r_0`
({name}`Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`). Let $`a`
be measurable and uniformly elliptic on $`\Omega` with constants
$`0 < \lambda \le \Lambda \le K \lambda`. Then for every $`F \in L^p(\Omega; \mathbb{R}^n)` the
Dirichlet problem

$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in $`\Omega`, $`u = 0` on $`\partial\Omega`

has exactly one weak solution $`u \in W^{1,p}_0(\Omega)` in the usual sense:
$`\int_\Omega \langle \nabla \varphi, a \nabla u \rangle = -\int_\Omega \langle F, \nabla \varphi \rangle`
for every $`\varphi \in C_c^{\infty}(\Omega)`. Its gradient obeys
{name}`TauCeti.PDE.exists_eLpNorm_gradient_conjExponent_le_divergence_of_forall_testFunction`. For
$`F \in L^2(\Omega)` it is the $`H^1_0(\Omega)` solution, read in $`W^{1,p}_0(\Omega)` by
{name}`TauCeti.W1p0.ofExponentLEL`. Uniqueness is a property of exponents near $`2`: far below $`2`
it fails in general, by Serrin's pathological solutions. -/
theorem exists_existsUnique_forall_testFunction_setIntegral_matrixBilinearForm_eq_divergence
    [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate (ENNReal.ofReal (2 + ε))]
        {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {r₀ : ℝ},
      Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)) →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F p (mu.restrict Omega) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ →
      ∃! u : W1p0 mu Omega p, ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient (u : W1p mu Omega p) x) ∂mu =
        -∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  obtain ⟨A, hM⟩ := exists_existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence
    (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle {p _ _ Omega a lam Lam F r₀} hb h hK ha hF hdens hr₀ => ?_⟩
  exact (existsUnique_congr fun u =>
    forall_setIntegral_matrixBilinearForm_eq_iff_forall_testFunction hε hb hθ hr₀ hdens h ha hF
      _).1 (hM K hθ ε hε hεle h hK ha hF hdens hr₀ hb.measure_lt_top.ne)

end MeyersDensity

end PDE

end TauCeti
