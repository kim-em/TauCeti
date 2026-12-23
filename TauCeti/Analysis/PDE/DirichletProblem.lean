/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.EnergyForm.InverseCoercive
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space.Pairing
import TauCeti.MeasureTheory.Function.Lp.Duality
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dirichlet problem: existence and uniqueness of a weak solution

For a divergence-form operator

$`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u`

whose energy form is coercive on $`H^1_0(\Omega)`, the homogeneous Dirichlet problem $`L u = f` in
$`\Omega`, $`u = 0` on $`\partial\Omega`, has a unique weak solution. This file assembles that
theorem out of pieces that are already in place: the bundled energy form
{name}`TauCeti.PDE.energyFormH1L0` from {module}`TauCeti.Analysis.PDE.EnergyForm.Sobolev`, its lower
bounds from {module}`TauCeti.Analysis.PDE.EnergyForm.Garding`, and the variational form of
Lax--Milgram {name}`IsCoercive.existsUnique_forall_eq` from
{module}`TauCeti.Analysis.InnerProductSpace.LaxMilgram`.

## The weak formulation

A weak solution is a function $`u \in H^1_0(\Omega)` satisfying

$`a(u, v) = \int_{\Omega} f v` for every $`v \in H^1_0(\Omega)`,

which is {forward}`TauCeti.PDE.IsWeakSolutionDirichlet`. Two hypotheses are hidden in that sentence
and neither is a boundary-regularity assumption. The homogeneous boundary condition is carried by
membership in $`H^1_0(\Omega) = W^{1,2}_0(\Omega)`, the closure of $`C_c^{\infty}(\Omega)`, so no
trace operator and no regularity of $`\partial\Omega` is needed to state it. The right-hand side is
an $`L^2(\Omega)` function paired against the _value_ component of the test function, which is what
makes it a continuous linear functional on $`H^1_0(\Omega)`:
{forward}`TauCeti.PDE.dirichletForcing`, of norm at most $`\|f\|_{L^2}` because the value component
of a Sobolev jet is dominated by the graph norm.

## Where coercivity comes from

Lax--Milgram needs {name}`IsCoercive`, that is $`\exists C > 0, \forall u, C\|u\|\|u\| \le a(u, u)`,
and the energy-form file supplies exactly such diagonal lower bounds without packaging them.
{forward}`TauCeti.PDE.isCoercive_energyFormH1L0` packages such a bound as coercivity.

On any open domain, a lower bound $`\delta` on the potential can absorb the drift. When the drift
bound $`\beta` satisfies $`\beta^2 < 4\lambda\delta`, one can choose $`0 < \varepsilon < \lambda`
with $`\beta^2 < 4\varepsilon\delta`. This gives the coercivity constant
$`\min(\lambda - \varepsilon, \delta - \beta^2/(4\varepsilon))`, even on all of Euclidean space, in
{forward}`TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound`.

When the domain is a ball $`B(x_0, \rho)`, its radius gives the Poincaré bound
$`\|v\|_{L^2} \le \rho \|\nabla v\|_{L^2}` on $`H^1_0(B(x_0, \rho))`. For nonnegative potential and
$`2\beta\rho \le \lambda`,
{forward}`TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_ball` uses this bound
to solve the problem for every $`H^{-1}` forcing.

For domains contained in a slab or a ball, and for the bounded-domain and Poisson applications, see
{module -checked}`TauCeti.Analysis.PDE.DirichletProblem.Poincare`. When coercivity is unavailable,
see {module -checked}`TauCeti.Analysis.PDE.FredholmAlternative` for the Fredholm alternative.

## Prescribed boundary values

The inhomogeneous boundary condition $`u = g` on $`\partial\Omega`, for boundary values given by a
function $`g \in H^1(\Omega)`, is again carried by $`H^1_0(\Omega)`: it means
$`u - g \in H^1_0(\Omega)`.
{forward}`TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq` solves the
resulting problem for a forcing $`\mathcal{l} \in H^{-1}(\Omega) = (H^1_0(\Omega))^*` by applying
Lax--Milgram to $`u - g`, with right-hand side $`v \mapsto \mathcal{l} v - a(g, v)`. The reduction
itself, for existence and for unique existence, holds for every bounded form and is, in the
namespace TauCeti.PDE,
{forward (full := TauCeti.PDE.exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_iff_exists_w1p0)}`exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_iff_exists_w1p0`
and
{forward (full := TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_iff_existsUnique_w1p0)}`existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_iff_existsUnique_w1p0`.
The solution obeys the estimate $`\|u - g\| \le (\|\mathcal{l}\| + \|a\| \|g\|) / C`, and for a
symmetric form it minimizes the Dirichlet energy $`a(v, v) / 2 - \mathcal{l} (v - g)` over
$`g + H^1_0(\Omega)`. For $`L = -\Delta` and $`\mathcal{l} = 0` the solution is the _harmonic
replacement_ of $`g`, the comparison function of the Campanato approach to regularity
({module -checked}`TauCeti.Analysis.PDE.Regularity.HarmonicReplacement`). On a bounded Lipschitz
domain the condition $`u - g \in H^1_0(\Omega)` is the trace condition $`u = g` on $`\partial\Omega`
({module -checked}`TauCeti.Analysis.PDE.DirichletProblem.Trace`).

## A priori bound

{forward}`TauCeti.PDE.norm_le_of_isWeakSolutionDirichlet` records the energy estimate
$`\|u\|_{H^1} \le \|f\|/C` attached to a coercivity constant $`C`. It is proved for _every_ weak
solution rather than for the constructed one, so it is available before, and independently of,
uniqueness.

## Main declarations

* {forward}`TauCeti.PDE.dirichletForcing`: the $`L^2` right-hand side as a continuous linear
  functional on $`H^1_0(\Omega)`, with {forward}`TauCeti.PDE.norm_dirichletForcing_le`.
* {forward}`TauCeti.PDE.divergenceForcing`: the divergence-form right-hand side $`\partial_i F^i`,
  $`F \in L^2(\Omega; \mathbb{R}^n)`, as the continuous linear functional
  $`v \mapsto -\int_\Omega \langle F, \nabla v \rangle` on $`H^1_0(\Omega)`, with
  {forward}`TauCeti.PDE.norm_divergenceForcing_le`.
* {forward}`TauCeti.PDE.IsWeakSolutionDirichlet`: the weak formulation of $`L u = f` in $`\Omega`,
  $`u = 0` on $`\partial\Omega`.
* {forward}`TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction` and
  {forward}`TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction`: for bounded coefficients
  it is enough to test the weak formulation against $`C_c^{\infty}(\Omega)`; conversely
  {forward}`TauCeti.PDE.IsWeakSolutionDirichlet.energyFormH1_ofTestFunctionₗ` tests a weak solution
  against $`C_c^{\infty}(\Omega)` with no hypothesis on the coefficients.
* {forward}`TauCeti.PDE.isCoercive_energyFormH1L0`: a diagonal lower bound packaged as
  {name}`IsCoercive`, and
  {forward}`TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_mass_lower_bound`:
  coercivity when the potential absorbs the drift.
* {forward}`TauCeti.PDE.weakSolutionDirichlet` and
  {forward}`TauCeti.PDE.existsUnique_isWeakSolutionDirichlet`: the Lax--Milgram solution and the
  existence-and-uniqueness theorem.
* {forward}`TauCeti.PDE.norm_le_of_isWeakSolutionDirichlet`: the energy estimate
  $`\|u\| \le \|f\|/C`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.norm_le_of_isWeakSolutionDirichlet_of_norm_le`: the
  energy estimate $`\|u\|_{H^1} \le (2/\lambda) (\|f\| + \kappa \|u\|_{L^2})` from Gårding's
  inequality, with no coercivity.
* {forward}`TauCeti.PDE.weakEquationGraph` and {forward}`TauCeti.PDE.isClosed_weakEquationGraph`:
  the pairs $`(u, f)` with $`L u = f` weakly and no boundary condition form a closed subspace of
  $`H^1(\Omega) \times L^2(\Omega)`.
* {forward}`TauCeti.PDE.dirichletGraph` and {forward}`TauCeti.PDE.isClosed_dirichletGraph`: the
  pairs $`(u, f)` of a weak solution and its datum form a closed subspace of
  $`H^1(\Omega) \times L^2(\Omega)`; {forward}`TauCeti.PDE.mk_mem_dirichletGraph_iff` identifies
  membership with {forward}`TauCeti.PDE.IsWeakSolutionDirichlet`.
* {forward}`TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq`: existence and
  uniqueness for prescribed boundary values $`u = g` on $`\partial\Omega`, $`g \in H^1(\Omega)`, and
  forcing $`\mathcal{l} \in H^{-1}(\Omega)`.
* {forward}`TauCeti.PDE.norm_sub_sub_le_of_sub_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq`: the
  energy estimate comparing two problems with different coefficients, data and boundary values, and
  its case {forward}`TauCeti.PDE.norm_sub_le_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq`,
  the energy estimate with boundary values.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound`:
  existence and uniqueness on an arbitrary open domain when the potential absorbs the drift.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_measure_ne_top`: coercivity
  on a domain of finite measure with no drift and $`c \ge 0`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_measure_ne_top`:
  existence and uniqueness for $`-\partial_i(a^{ij} \partial_j u) + c u = \mathcal{l}`, $`c \ge 0`,
  on a domain of finite measure for every $`\mathcal{l} \in H^{-1}(\Omega)`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top`:
  a weak solution in $`H^1_0(\Omega)` of $`-\partial_i(a^{ij} \partial_j v) = \partial_i H^i`,
  $`H \in L^2(\Omega; \mathbb{R}^n)`, on a domain of finite measure.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_ball`: existence and
  uniqueness for $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = \mathcal{l}`,
  $`c \ge 0`, on a ball $`B(x_0, \rho)` with $`2\beta\rho \le \lambda`, for every
  $`\mathcal{l} \in H^{-1}`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_setIntegral_of_memLp`:
  existence and uniqueness for $`-\partial_i(a^{ij} \partial_j u) + c u = f`, $`c \ge 0`, on a
  domain of finite measure with data $`f \in L^r(\Omega)`, $`r > \max(1, 2n/(n+2))`, which need not
  be square integrable.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.forall_energyFormH1_sub_eq_divergence`: the difference
  of the weak solutions in $`H^1_0(\Omega)` for divergence data $`G_1, G_2` is the weak solution for
  $`G_1 - G_2`.
* {forward}`TauCeti.PDE.energyFormIntegral_jetField_ofExponentLEL_eq_divergence`: such a weak
  solution, read in $`W^{1,p}_0(\Omega)` for $`p \le 2`, satisfies the equation against
  $`W^{1,q}_0(\Omega)` for $`q \ge 2`.
* {forward}`TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le`: an
  estimate $`\|\nabla u\|_{L^p} \le D \|G\|_{L^p}` for square integrable divergence data $`G`,
  $`p \le 2`, gives solutions in $`W^{1,p}_0(\Omega)` with the same estimate for all data
  $`F \in L^p(\Omega; \mathbb{R}^n)`.
## References

L. C. Evans, _Partial Differential Equations_, Section 6.2.2 (existence of weak solutions);
D. Gilbarg and N. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
Chapter 8, Theorem 8.3.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix NNReal

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {C : ℝ}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
-- The shortcut instances of the energy-form file, so that the operator norm of the bundled
-- energy form `TauCeti.PDE.energyFormH1L` is found by instance search.
attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

/-! ### The forcing functional -/

/-- The *right-hand side of the Dirichlet problem* as a continuous linear functional on
$`H^1_0(\Omega)`: an $`L^2(\Omega)` function {lean}`f` acts by $`v \mapsto \int_{\Omega} f v`,
pairing against the value component of the Sobolev jet. Continuity is automatic from the
construction, the value map {name}`TauCeti.W1p0.valueL` being continuous and the pairing
{name}`MeasureTheory.Lp.pairingL` being the $`L^2` inner product. -/
def dirichletForcing (f : Lp ℝ 2 (mu.restrict Omega)) : StrongDual ℝ (W1p0 mu Omega 2) :=
  Lp.pairingL f W1p0.valueL

/-- The forcing functional written as the integral $`\int_{\Omega} f v` it names. -/
theorem dirichletForcing_apply_eq_setIntegral (f : Lp ℝ 2 (mu.restrict Omega))
    (v : W1p0 mu Omega 2) :
    dirichletForcing f v = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  rw [dirichletForcing, Lp.pairingL_apply, W1p0.valueL_apply]

/-- The forcing functional is the $`L^2` inner product against the value component. -/
@[simp] theorem dirichletForcing_apply (f : Lp ℝ 2 (mu.restrict Omega)) (v : W1p0 mu Omega 2) :
    dirichletForcing f v = ⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
  rw [dirichletForcing_apply_eq_setIntegral, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp [RCLike.inner_apply, mul_comm])

/-- The forcing functional is bounded by the $`L^2` norm of its density, because the value
component of a Sobolev jet is dominated by the graph norm. -/
theorem norm_dirichletForcing_apply_le (f : Lp ℝ 2 (mu.restrict Omega))
    (v : W1p0 mu Omega 2) : ‖dirichletForcing f v‖ ≤ ‖f‖ * ‖v‖ := by
  rw [dirichletForcing_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (W1p.norm_value_le (v : W1p mu Omega 2)) (norm_nonneg f)

/-- The operator norm of the forcing functional is at most $`\|f\|_{L^2(\Omega)}`. -/
theorem norm_dirichletForcing_le (f : Lp ℝ 2 (mu.restrict Omega)) :
    ‖dirichletForcing f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) (norm_dirichletForcing_apply_le f)

/-- The *divergence-form right-hand side of the Dirichlet problem* as a continuous linear functional
on $`H^1_0(\Omega)`: a vector field $`F \in L^2(\Omega; \mathbb{R}^n)` acts by
$`v \mapsto -\int_\Omega \langle F, \nabla v \rangle`, the weak form of the datum $`\partial_i F^i`,
pairing against the gradient component of the Sobolev jet. -/
def divergenceForcing (F : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    StrongDual ℝ (W1p0 mu Omega 2) :=
  -((innerSL ℝ F).comp (W1p.gradient.comp (w1p0Submodule mu Omega 2).toSubmodule.subtypeL))

/-- The divergence-form forcing functional is minus the $`L^2` inner product against the gradient
component. -/
@[simp] theorem divergenceForcing_apply (F : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega))
    (v : W1p0 mu Omega 2) :
    divergenceForcing F v = -⟪F, W1p.gradient (v : W1p mu Omega 2)⟫_ℝ := by
  rw [divergenceForcing, neg_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

/-- The divergence-form forcing functional written as the integral
$`-\int_\Omega \langle F, \nabla v \rangle` it names. -/
theorem divergenceForcing_apply_eq_neg_setIntegral
    (F : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) (v : W1p0 mu Omega 2) :
    divergenceForcing F v = -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  rw [divergenceForcing_apply, L2.inner_def]

/-- The divergence-form forcing functional of a vector field $`F \in L^2(\Omega; \mathbb{R}^n)`,
given as a function, is $`v \mapsto -\int_\Omega \langle F, \nabla v \rangle`. -/
theorem divergenceForcing_toLp_apply {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF : MemLp F 2 (mu.restrict Omega)) (v : W1p0 mu Omega 2) :
    divergenceForcing (hF.toLp F) v =
      -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  rw [divergenceForcing_apply_eq_neg_setIntegral, neg_inj]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx]

/-- The divergence-form forcing functional is bounded by the $`L^2` norm of its vector field,
because the gradient component of a Sobolev jet is dominated by the graph norm. -/
theorem norm_divergenceForcing_apply_le (F : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega))
    (v : W1p0 mu Omega 2) : ‖divergenceForcing F v‖ ≤ ‖F‖ * ‖v‖ := by
  rw [divergenceForcing_apply, norm_neg]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (W1p.norm_gradient_le (v : W1p mu Omega 2)) (norm_nonneg F)

/-- The operator norm of the divergence-form forcing functional is at most $`\|F\|_{L^2(\Omega)}`.
-/
theorem norm_divergenceForcing_le (F : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    ‖divergenceForcing F‖ ≤ ‖F‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) (norm_divergenceForcing_apply_le F)

/-! ### The weak formulation -/

/-- *The weak formulation of the homogeneous Dirichlet problem.* $`u \in H^1_0(\Omega)` is a weak
solution of $`L u = f` in $`\Omega`, $`u = 0` on $`\partial\Omega`, for
$`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u`, when

$`a(u, v) = \int_{\Omega} f v` for every test function $`v \in H^1_0(\Omega)`.

The boundary condition is not a side condition here: it is membership of {lean}`u` in
$`H^1_0(\Omega)`, the closure of $`C_c^{\infty}(\Omega)`, so no regularity of $`\partial\Omega` and
no trace operator enters the statement. Nothing is assumed about the coefficients; each theorem
below names the hypotheses it uses. -/
def IsWeakSolutionDirichlet (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p0 mu Omega 2) : Prop :=
  ∀ v : W1p0 mu Omega 2,
    energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) = dirichletForcing f v

/-- Being a weak solution, written out as the integral identity $`a(u, v) = \int_{\Omega} f v`. -/
@[simp] theorem isWeakSolutionDirichlet_iff (f : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p0 mu Omega 2) :
    IsWeakSolutionDirichlet a b c f u ↔
      ∀ v : W1p0 mu Omega 2,
        energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2)
          = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  simp only [IsWeakSolutionDirichlet, dirichletForcing_apply_eq_setIntegral]

/-- Being a weak solution, written with the $`L^2(\Omega)` inner product:
$`a(u, v) = \langle f, v \rangle_{L^2(\Omega)}` for every $`v \in H^1_0(\Omega)`. -/
theorem isWeakSolutionDirichlet_iff_inner (f : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p0 mu Omega 2) :
    IsWeakSolutionDirichlet a b c f u ↔
      ∀ v : W1p0 mu Omega 2,
        energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
          ⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
  simp only [IsWeakSolutionDirichlet, dirichletForcing_apply]

/-- A weak solution satisfies its weak equation against every $`v \in H^1_0(\Omega)`, with the
right-hand side read as the forcing functional. -/
theorem IsWeakSolutionDirichlet.energyFormH1_eq_dirichletForcing {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (hu : IsWeakSolutionDirichlet a b c f u) (v : W1p0 mu Omega 2) :
    energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) = dirichletForcing f v :=
  hu v

/-- *Testing against test functions suffices.* When the energy density is essentially bounded, so
that the energy form is continuous on $`H^1(\Omega)`, a function $`u \in H^1(\Omega)` satisfies the
weak equation $`a(u, v) = \int_{\Omega} f v` for every $`v \in H^1_0(\Omega)` as soon as it does for
every test function $`v \in C_c^{\infty}(\Omega)`: both sides are continuous in $`v`, and
$`H^1_0(\Omega)` is the closure of $`C_c^{\infty}(\Omega)`. No boundary condition is imposed on
{lean}`u`. -/
theorem forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2) :
    (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2)
        = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ↔
      ∀ φ : 𝓓(Omega, ℝ),
        energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ)
          = ∫ x in Omega, f x * φ x ∂mu := by
  -- On `H¹₀(Ω)`, the integral against `f` is the `L²` inner product with `f`.
  have hforce : ∀ v : W1p0 mu Omega 2, ⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ
      = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := fun v =>
    (dirichletForcing_apply f v).symm.trans (dirichletForcing_apply_eq_setIntegral f v)
  have htest : ∀ φ : 𝓓(Omega, ℝ),
      ∫ x in Omega, f x * W1p.value (W1p.ofTestFunctionₗ mu Omega 2 φ) x ∂mu
        = ∫ x in Omega, f x * φ x ∂mu := fun φ =>
    integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (p := 2) φ).mono fun x hx =>
      congrArg (f x * ·) hx)
  refine ⟨fun h φ => (h ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).trans (htest φ),
    fun h v => ?_⟩
  have hclosed : IsClosed {v : W1p mu Omega 2 |
      energyFormH1L hcoeff u v = ⟪f, W1p.value v⟫_ℝ} :=
    isClosed_eq (energyFormH1L hcoeff u).continuous
      (((innerSL ℝ f).continuous.comp W1p.value.continuous).congr fun v => by
        simp only [Function.comp_apply, innerSL_apply_apply])
  have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun φ =>
    ((energyFormH1L_apply hcoeff _ _).trans ((h φ).trans (htest φ).symm)).trans
      (hforce ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).symm) v.property
  rw [← energyFormH1L_apply hcoeff, ← hforce v]
  exact hmem

/-- *Testing against test functions suffices, for $`L^r` data.* Let $`n \ge 1` be the dimension, let
$`\Omega` have finite measure, and let $`r > 1` with $`n (2 - r) < 2 r`, that is $`r > 2n/(n + 2)`.
When the energy density is essentially bounded, a function $`u \in H^1(\Omega)` satisfies the weak
equation $`a(u, v) = \int_{\Omega} f v` for every $`v \in H^1_0(\Omega)`, with a datum
$`f \in L^r(\Omega)` that need not be square integrable, as soon as it does for every test function
$`v \in C_c^{\infty}(\Omega)`: both sides are continuous in $`v \in H^1_0(\Omega)`
({name}`TauCeti.W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp`), and $`H^1_0(\Omega)` is the
closure of $`C_c^{\infty}(\Omega)`. No boundary condition is imposed on {lean}`u`. For
$`f \in L^2(\Omega)` and every domain see
{name}`TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction`. -/
theorem forall_energyFormH1_eq_setIntegral_iff_forall_testFunction_of_memLp [Nonempty ι]
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hOmega : mu Omega ≠ ∞) {r : ℝ≥0} (hr : 1 < r)
    (hrn : (Fintype.card ι : ℝ) * (2 - r) < 2 * r) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f r (mu.restrict Omega)) (u : W1p mu Omega 2) :
    (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2)
        = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ↔
      ∀ φ : 𝓓(Omega, ℝ),
        energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ)
          = ∫ x in Omega, f x * φ x ∂mu := by
  obtain ⟨ℓ, hℓ⟩ := W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp hOmega hr
    (by rwa [finrank_euclideanSpace]) hf
  -- The test functions, as elements of `H¹₀(Ω)`.
  set T : 𝓓(Omega, ℝ) → W1p0 mu Omega 2 :=
    fun φ => ⟨W1p.ofTestFunctionₗ mu Omega 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have htest : ∀ φ : 𝓓(Omega, ℝ), ℓ (T φ) = ∫ x in Omega, f x * φ x ∂mu := fun φ =>
    (hℓ (T φ)).trans (integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (p := 2) φ).mono
      fun x hx => congrArg (f x * ·) hx))
  simp only [← hℓ, ← htest]
  refine ⟨fun h φ => h (T φ), fun h v => ?_⟩
  -- The set where the two functionals agree is closed in `H¹₀(Ω)`, hence in `H¹(Ω)`, and
  -- contains the test functions.
  have hclosed : IsClosed {w : W1p0 mu Omega 2 | energyFormH1L hcoeff u w = ℓ w} :=
    isClosed_eq ((energyFormH1L hcoeff u).continuous.comp continuous_subtypeVal) ℓ.continuous
  obtain ⟨w, hw, hwv⟩ := w1p0Submodule_subset_of_isClosed
    (hclosed.trans (w1p0Submodule mu Omega 2).isClosed)
    (fun φ => ⟨T φ, (energyFormH1L_apply hcoeff u _).trans (h φ), rfl⟩) v.property
  rw [← energyFormH1L_apply hcoeff, ← Subtype.ext hwv]
  exact hw

/-- A homogeneous weak equation holding for smooth compactly supported tests holds for every
$`H^1_0` test when the energy density is essentially bounded. No boundary condition is imposed on
the solution. -/
theorem forall_energyFormH1_eq_zero_of_forall_testFunction
    {U : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {u : W1p mu U 2}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict U))
    (htest : ∀ φ : 𝓓(U, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ mu U 2 φ) = 0) :
    ∀ w : W1p0 mu U 2, energyFormH1 a b c u (w : W1p mu U 2) = 0 := by
  have hzero (f : EuclideanSpace ℝ ι → ℝ) :
      ∫ x in U, (0 : Lp ℝ 2 (mu.restrict U)) x * f x ∂mu = 0 :=
    integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 (mu.restrict U)).mono fun _ hx ↦ by
      simp only [hx, Pi.zero_apply, zero_mul])
  have h := forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff 0 u
  simp only [hzero] at h
  exact h.mpr htest

/-- A weak solution satisfies the weak equation $`a(u, \varphi) = \int_{\Omega} f \varphi` against
every test function $`\varphi \in C_c^{\infty}(\Omega)`. Unlike the converse in
{forward}`TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction`, this needs no bound on the
coefficients. -/
theorem IsWeakSolutionDirichlet.energyFormH1_ofTestFunctionₗ {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (hu : IsWeakSolutionDirichlet a b c f u) (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a b c (u : W1p mu Omega 2) (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu :=
  ((isWeakSolutionDirichlet_iff f u).1 hu ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).trans
    (integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (p := 2) φ).mono fun x hx =>
      congrArg (f x * ·) hx))

/-- *Testing against test functions suffices.* When the energy density is essentially bounded, so
that the energy form is continuous on $`H^1(\Omega)`, {lean}`u` is a weak solution as soon as the
weak equation $`a(u, \varphi) = \int_{\Omega} f \varphi` holds for every test function
$`\varphi \in C_c^{\infty}(\Omega)`: both sides are continuous in the test function, and
$`H^1_0(\Omega)` is the closure of $`C_c^{\infty}(\Omega)`. -/
theorem isWeakSolutionDirichlet_iff_forall_testFunction
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p0 mu Omega 2) :
    IsWeakSolutionDirichlet a b c f u ↔
      ∀ φ : 𝓓(Omega, ℝ),
        energyFormH1 a b c (u : W1p mu Omega 2) (W1p.ofTestFunctionₗ mu Omega 2 φ)
          = ∫ x in Omega, f x * φ x ∂mu :=
  (isWeakSolutionDirichlet_iff f u).trans
    (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff f u)

/-- *The energy estimate.* Any weak solution is bounded in $`H^1` by the $`L^2` norm of the data,
with the coercivity constant as the only other ingredient. The estimate is stated for every
weak solution, so it does not presuppose uniqueness. -/
theorem norm_le_of_isWeakSolutionDirichlet (hC : 0 < C)
    (hlower : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a b c f u) : ‖u‖ ≤ ‖f‖ / C :=
  le_div_of_mul_sq_le_mul hC (norm_nonneg f) (norm_nonneg u)
    (((hlower u).trans_eq (hu u)).trans
      ((le_abs_self _).trans (norm_dirichletForcing_apply_le f u)))

/-- *The energy estimate without coercivity.* Let {lean}`a` be uniformly elliptic with lower
constant $`\lambda`, and let $`\|b\| \le \beta` and $`|c| \le \gamma` almost everywhere on
$`\Omega`, with no sign condition on {lean}`c`. Gårding's inequality and the equation tested against
a weak solution {lean}`u` itself give

$`\|u\|_{H^1} \le (2/\lambda) (\|f\|_{L^2} + (\lambda/2 + |\gamma| + \beta^2/2\lambda) \|u\|_{L^2})`.

No boundedness or regularity of $`\Omega` is assumed, and {lean}`u` need not be unique. -/
theorem UniformlyEllipticOn.norm_le_of_isWeakSolutionDirichlet_of_norm_le [DecidableEq ι]
    {lam Lam beta gamma : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a b c f u) :
    ‖(u : W1p mu Omega 2)‖ ≤ 2 / lam *
      (‖f‖ + (lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) * ‖W1p.value (u : W1p mu Omega 2)‖) := by
  classical
  have hlam : 0 < lam := h.pos
  set κ := lam / 2 + |gamma| + beta ^ 2 / (2 * lam) with hκ_def
  have hκ : 0 ≤ κ := by positivity
  -- Redefining `b` and `c` as `0` off the full-measure set where the bounds hold changes neither
  -- the energy form nor measurability, and gives the bounds `max β 0` and `max γ 0` everywhere.
  have hbb : b =ᵐ[mu.restrict Omega] fun x => if ‖b x‖ ≤ beta then b x else 0 :=
    hb_bound.mono fun x hx => (ite_eq_left hx).symm
  have hcc : c =ᵐ[mu.restrict Omega] fun x => if ‖c x‖ ≤ gamma then c x else 0 :=
    hc_bound.mono fun x hx => (ite_eq_left hx).symm
  have hβ : (max beta 0) ^ 2 ≤ beta ^ 2 := by
    rcases le_total beta 0 with hb0 | hb0 <;> simp [hb0, sq_nonneg]
  have hγ : lam / 2 + max gamma 0 + (max beta 0) ^ 2 / (2 * lam) ≤ κ := by
    rw [hκ_def]
    linarith [max_le (le_abs_self gamma) (abs_nonneg gamma),
      div_le_div_of_nonneg_right hβ (by positivity : (0 : ℝ) ≤ 2 * lam)]
  have hgar := h.garding_energyFormH1_self_norm_of_norm_le (beta := max beta 0)
    (gamma := max gamma 0) ha (hb.congr hbb) (hc.congr hcc)
    (fun x _ => by
      split_ifs with hx
      exacts [hx.trans (le_max_left _ _), norm_zero.trans_le (le_max_right _ _)])
    (fun x _ => by
      split_ifs with hx
      exacts [hx.trans (le_max_left _ _), norm_zero.trans_le (le_max_right _ _)])
    (u : W1p mu Omega 2)
  rw [← energyFormH1_congr_ae .rfl hbb hcc] at hgar
  have hV := W1p.norm_value_le (u : W1p mu Omega 2)
  have heq : energyFormH1 a b c (u : W1p mu Omega 2) (u : W1p mu Omega 2) ≤
      ‖f‖ * ‖(u : W1p mu Omega 2)‖ := by
    rw [hu u, dirichletForcing_apply]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg f))
  -- Since `‖u‖_{L²} ≤ ‖u‖_{H¹}`, this is `λ ‖u‖² / 2 ≤ (‖f‖ + κ ‖u‖_{L²}) ‖u‖`; divide by `‖u‖`.
  have hkey : lam / 2 * ‖(u : W1p mu Omega 2)‖ ^ 2 ≤
      (‖f‖ + κ * ‖W1p.value (u : W1p mu Omega 2)‖) * ‖(u : W1p mu Omega 2)‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hV
      (mul_nonneg hκ (norm_nonneg (W1p.value (u : W1p mu Omega 2)))),
      sq_nonneg ‖W1p.value (u : W1p mu Omega 2)‖]
  rcases (norm_nonneg (u : W1p mu Omega 2)).eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
    nlinarith

/-! ### The graph of the Dirichlet problem -/

/-- The *graph of the weak equation*: the pairs $`(u, f)` with $`u \in H^1(\Omega)` a weak solution
of $`L u = f` for $`f \in L^2(\Omega)`, tested against $`H^1_0(\Omega)`, with no boundary condition
on $`u`, as a subspace of $`H^1(\Omega) \times L^2(\Omega)`. For essentially bounded coefficients it
is closed ({forward}`TauCeti.PDE.isClosed_weakEquationGraph`); its intersection with the boundary
condition $`u \in H^1_0(\Omega)` is {forward}`TauCeti.PDE.dirichletGraph`. -/
def weakEquationGraph
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    Submodule ℝ (W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega)) where
  carrier := {p | ∀ v : W1p0 mu Omega 2, energyFormH1L hcoeff p.1 v = dirichletForcing p.2 v}
  add_mem' {p q} hp hq v := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_apply, hp v, hq v,
      dirichletForcing_apply, inner_add_left]
  zero_mem' v := by simp
  smul_mem' r p hp v := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply, hp v,
      dirichletForcing_apply, real_inner_smul_left, smul_eq_mul]

/-- The graph of the weak equation as a set: the pairs $`(u, f)` with
$`a(u, v) = \langle f, v \rangle_{L^2(\Omega)}` for every $`v \in H^1_0(\Omega)`. -/
theorem coe_weakEquationGraph
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    (weakEquationGraph hcoeff : Set (W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega))) =
      {p | ∀ v : W1p0 mu Omega 2, energyFormH1L hcoeff p.1 v = dirichletForcing p.2 v} :=
  (rfl)

/-- A pair $`(u, f)` lies in the graph of the weak equation exactly when
$`a(u, v) = \langle f, v \rangle_{L^2(\Omega)}` for every $`v \in H^1_0(\Omega)`. -/
@[simp] theorem mem_weakEquationGraph_iff
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    {p : W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega)} :
    p ∈ weakEquationGraph hcoeff ↔ ∀ v : W1p0 mu Omega 2,
      energyFormH1 a b c p.1 (v : W1p mu Omega 2) = dirichletForcing p.2 v := by
  rw [← SetLike.mem_coe, coe_weakEquationGraph, Set.mem_ofPred_eq]
  simp only [energyFormH1L_apply]

/-- The graph of the weak equation is closed in $`H^1(\Omega) \times L^2(\Omega)`. -/
theorem isClosed_weakEquationGraph
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    IsClosed (weakEquationGraph hcoeff : Set (W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega))) := by
  rw [coe_weakEquationGraph]
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun v => isClosed_eq ?_ ?_
  · exact ((energyFormH1L hcoeff).continuous.comp continuous_fst).clm_apply continuous_const
  · simp only [dirichletForcing_apply]
    exact continuous_snd.inner continuous_const

/-- The *graph of the weak Dirichlet problem*: the pairs $`(u, f)` with $`u \in H^1_0(\Omega)` a
weak solution of $`L u = f` for $`f \in L^2(\Omega)`, as a subspace of
$`H^1(\Omega) \times L^2(\Omega)`: the graph of the weak equation cut down by the boundary
condition. For essentially bounded coefficients it is closed
({forward}`TauCeti.PDE.isClosed_dirichletGraph`), hence a Banach space, the setting of open-mapping
arguments for a priori estimates. -/
def dirichletGraph
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    Submodule ℝ (W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega)) :=
  (w1p0Submodule mu Omega 2).toSubmodule.comap (LinearMap.fst ℝ _ _) ⊓ weakEquationGraph hcoeff

/-- A pair $`(u, f)` lies in the graph of the weak Dirichlet problem exactly when
$`u \in H^1_0(\Omega)` and $`a(u, v) = \langle f, v \rangle_{L^2(\Omega)}` for every
$`v \in H^1_0(\Omega)`. -/
@[simp] theorem mem_dirichletGraph_iff
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    {p : W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega)} :
    p ∈ dirichletGraph hcoeff ↔ p.1 ∈ w1p0Submodule mu Omega 2 ∧
      ∀ v : W1p0 mu Omega 2,
        energyFormH1 a b c p.1 (v : W1p mu Omega 2) = dirichletForcing p.2 v := by
  simp [dirichletGraph]

/-- The graph of the weak Dirichlet problem as a set: the boundary condition $`u \in H^1_0(\Omega)`
and the weak equation, each a closed condition. -/
theorem coe_dirichletGraph
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    (dirichletGraph hcoeff : Set (W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega))) =
      {p | p.1 ∈ w1p0Submodule mu Omega 2} ∩ weakEquationGraph hcoeff := by
  ext p
  simp [mem_dirichletGraph_iff]

/-- For $`u \in H^1_0(\Omega)`, the pair $`(u, f)` lies in the graph of the weak Dirichlet problem
exactly when {lean}`u` is a weak solution of $`L u = f`. -/
theorem mk_mem_dirichletGraph_iff
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u : W1p0 mu Omega 2) (f : Lp ℝ 2 (mu.restrict Omega)) :
    ((u : W1p mu Omega 2), f) ∈ dirichletGraph hcoeff ↔ IsWeakSolutionDirichlet a b c f u :=
  (mem_dirichletGraph_iff hcoeff).trans (and_iff_right u.property)

/-- The graph of the weak Dirichlet problem is closed in $`H^1(\Omega) \times L^2(\Omega)`. -/
theorem isClosed_dirichletGraph
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    IsClosed (dirichletGraph hcoeff : Set (W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega))) := by
  rw [coe_dirichletGraph]
  exact ((w1p0Submodule mu Omega 2).isClosed.preimage
    (continuous_fst (X := W1p mu Omega 2) (Y := Lp ℝ 2 (mu.restrict Omega)))).inter
    (isClosed_weakEquationGraph hcoeff)

/-! ### Coercivity and Lax--Milgram -/

/-- *A diagonal lower bound is coercivity.* The energy-form file proves bounds of the shape
$`C\|u\|^2 \le a(u, u)`; this packages one, together with positivity of its constant, as the
{name}`IsCoercive` hypothesis of Mathlib's Lax--Milgram theorem. -/
theorem isCoercive_energyFormH1L0
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hC : 0 < C)
    (hlower : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2)) :
    IsCoercive (energyFormH1L0 hcoeff) := by
  refine ⟨C, hC, fun w => ?_⟩
  rw [energyFormH1L0_apply]
  calc C * ‖w‖ * ‖w‖ = C * ‖w‖ ^ 2 := by ring
    _ ≤ _ := hlower w

/-- *The weak solution of the Dirichlet problem*, produced by Lax--Milgram from coercivity of
the energy form. It is characterised by
{forward}`TauCeti.PDE.isWeakSolutionDirichlet_weakSolutionDirichlet` together with
{forward}`TauCeti.PDE.eq_weakSolutionDirichlet`. -/
def weakSolutionDirichlet
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (f : Lp ℝ 2 (mu.restrict Omega)) :
    W1p0 mu Omega 2 :=
  hcoercive.solutionOfFunctional (dirichletForcing f)

/-- The Lax--Milgram solution is a weak solution of the Dirichlet problem. -/
theorem isWeakSolutionDirichlet_weakSolutionDirichlet
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (f : Lp ℝ 2 (mu.restrict Omega)) :
    IsWeakSolutionDirichlet a b c f (weakSolutionDirichlet hcoeff hcoercive f) := by
  intro v
  rw [← energyFormH1L0_apply hcoeff]
  exact hcoercive.apply_solutionOfFunctional_eq (dirichletForcing f) v

/-- A weak solution of the Dirichlet problem is _the_ Lax--Milgram solution. -/
theorem eq_weakSolutionDirichlet
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (hu : IsWeakSolutionDirichlet a b c f u) :
    u = weakSolutionDirichlet hcoeff hcoercive f :=
  hcoercive.eq_solutionOfFunctional fun v => by
    rw [energyFormH1L0_apply hcoeff]; exact hu v

/-- *Existence and uniqueness of the weak solution of the Dirichlet problem.* For a divergence-form
operator whose energy form is bounded and coercive on $`H^1_0(\Omega)`, and for every
$`f \in L^2(\Omega)`, there is exactly one $`u \in H^1_0(\Omega)` with

$`a(u, v) = \int_{\Omega} f v` for all $`v \in H^1_0(\Omega)`.

This is the energy method's existence theorem, obtained by consuming Mathlib's Lax--Milgram
theorem through the variational interface. -/
theorem existsUnique_isWeakSolutionDirichlet
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega 2, IsWeakSolutionDirichlet a b c f u :=
  ⟨weakSolutionDirichlet hcoeff hcoercive f,
    isWeakSolutionDirichlet_weakSolutionDirichlet hcoeff hcoercive f,
    fun _ hu => eq_weakSolutionDirichlet hcoeff hcoercive hu⟩

/-- Existence and uniqueness of the weak solution, stated from a diagonal lower bound on the
energy form instead of a packaged {name}`IsCoercive` hypothesis. -/
theorem existsUnique_isWeakSolutionDirichlet_of_mul_norm_sq_le
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hC : 0 < C)
    (hlower : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega 2, IsWeakSolutionDirichlet a b c f u :=
  existsUnique_isWeakSolutionDirichlet hcoeff (isCoercive_energyFormH1L0 hcoeff hC hlower) f

/-! ### Prescribed boundary values -/

/-- *Reduction to zero boundary values.* For $`u, g \in H^1(\Omega)` and
$`\mathcal{l} \in H^{-1}(\Omega)`, the function {lean}`u` satisfies $`a(u, v) = \mathcal{l} v` for
every $`v \in H^1_0(\Omega)` exactly when $`u - g` satisfies
$`a(u - g, v) = \mathcal{l} v - a(g, v)` for every $`v \in H^1_0(\Omega)`. -/
theorem forall_energyFormH1_eq_iff_forall_energyFormH1_sub_eq
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v) ↔
      ∀ v : W1p0 mu Omega 2, energyFormH1 a b c (u - g) (v : W1p mu Omega 2) =
        ℓ v - energyFormH1 a b c g (v : W1p mu Omega 2) :=
  forall_congr' fun v => by rw [energyFormH1_sub_left hcoeff, sub_left_inj]

/-- For $`w \in H^1_0(\Omega)`, the function $`g + w` has boundary values {lean}`g`. -/
private theorem add_coe_sub_mem_w1p0Submodule (g : W1p mu Omega 2) (w : W1p0 mu Omega 2) :
    g + (w : W1p mu Omega 2) - g ∈ w1p0Submodule mu Omega 2 := by
  rw [add_sub_cancel_left, ← ClosedSubmodule.mem_toSubmodule_iff]
  exact w.property

/-- *The Dirichlet problem with boundary values {lean}`g` as a problem in $`H^1_0(\Omega)`.* For
$`g \in H^1(\Omega)` and $`\mathcal{l} \in H^{-1}(\Omega)`, the problem $`a(u, \cdot) = \mathcal{l}`
on $`H^1_0(\Omega)` with $`u - g \in H^1_0(\Omega)` has a solution $`u` exactly when the problem
$`a(w, \cdot) = \mathcal{l} - a(g, \cdot)` has a solution $`w \in H^1_0(\Omega)`; the two are
related by $`u = g + w`. -/
theorem exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_iff_exists_w1p0
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    (∃ u : W1p mu Omega 2, u - g ∈ w1p0Submodule mu Omega 2 ∧
        ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v) ↔
      ∃ w : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
        energyFormH1L0 hcoeff w v = ℓ v - energyFormH1 a b c g (v : W1p mu Omega 2) := by
  constructor
  · rintro ⟨u, hu, hu'⟩
    refine ⟨⟨u - g, hu⟩, fun v => ?_⟩
    rw [energyFormH1L0_apply]
    exact (forall_energyFormH1_eq_iff_forall_energyFormH1_sub_eq hcoeff u g ℓ).1 hu' v
  · rintro ⟨w, hw⟩
    refine ⟨g + w, ?_, (forall_energyFormH1_eq_iff_forall_energyFormH1_sub_eq hcoeff _ g ℓ).2
      fun v => ?_⟩
    · exact add_coe_sub_mem_w1p0Submodule g w
    · rw [add_sub_cancel_left, ← hw v, energyFormH1L0_apply]

/-- *Unique solvability with boundary values {lean}`g`, reduced to $`H^1_0(\Omega)`.* For
$`g \in H^1(\Omega)` and $`\mathcal{l} \in H^{-1}(\Omega)`, the problem $`a(u, \cdot) = \mathcal{l}`
on $`H^1_0(\Omega)` with $`u - g \in H^1_0(\Omega)` has exactly one solution $`u` exactly when the
problem $`a(w, \cdot) = \mathcal{l} - a(g, \cdot)` has exactly one solution $`w \in H^1_0(\Omega)`.
-/
theorem existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_iff_existsUnique_w1p0
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    (∃! u : W1p mu Omega 2, u - g ∈ w1p0Submodule mu Omega 2 ∧
        ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v) ↔
      ∃! w : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
        energyFormH1L0 hcoeff w v = ℓ v - energyFormH1 a b c g (v : W1p mu Omega 2) := by
  have hsol := fun u => forall_energyFormH1_eq_iff_forall_energyFormH1_sub_eq hcoeff u g ℓ
  -- `u ↦ u - g` is a bijection from the functions with boundary values `g` onto `H¹₀(Ω)`.
  constructor
  · rintro ⟨u, ⟨hu, hu'⟩, huniq⟩
    refine ⟨⟨u - g, hu⟩, fun v => (energyFormH1L0_apply hcoeff _ v).trans ((hsol u).1 hu' v),
      fun w hw => Subtype.ext ?_⟩
    have hgw : g + (w : W1p mu Omega 2) - g = w := add_sub_cancel_left g _
    exact eq_sub_of_add_eq' <| huniq (g + w) ⟨add_coe_sub_mem_w1p0Submodule g w,
      (hsol _).2 fun v => by rw [hgw, ← energyFormH1L0_apply hcoeff]; exact hw v⟩
  · rintro ⟨w, hw, hwuniq⟩
    have hgw : g + (w : W1p mu Omega 2) - g = w := add_sub_cancel_left g _
    refine ⟨g + w, ⟨add_coe_sub_mem_w1p0Submodule g w, (hsol _).2 fun v => by
      rw [hgw, ← energyFormH1L0_apply hcoeff]; exact hw v⟩, fun u ⟨hu, hu'⟩ => ?_⟩
    have := hwuniq ⟨u - g, hu⟩
      fun v => (energyFormH1L0_apply hcoeff _ v).trans ((hsol u).1 hu' v)
    rw [← this, Submodule.coe_mk, add_sub_cancel]

/-- *The Dirichlet problem with boundary values in $`H^1(\Omega)` and forcing in $`H^{-1}(\Omega)`.*
For a divergence-form operator whose energy form is bounded and coercive on $`H^1_0(\Omega)`, every
$`g \in H^1(\Omega)` and every $`\mathcal{l} \in H^{-1}(\Omega) = (H^1_0(\Omega))^*`, there is
exactly one $`u \in H^1(\Omega)` with $`u - g \in H^1_0(\Omega)` and

$`a(u, v) = \mathcal{l} v` for all $`v \in H^1_0(\Omega)`.

This is the weak form of $`L u = \mathcal{l}` in $`\Omega`, $`u = g` on $`\partial\Omega`: the
boundary condition is carried by membership of $`u - g` in $`H^1_0(\Omega)`, so neither a trace
operator nor any regularity of $`\partial\Omega` enters. For $`g = 0` it is Lax--Milgram on
$`H^1_0(\Omega)`, and the general case reduces to it: $`u - g` is the Lax--Milgram solution for the
functional $`v \mapsto \mathcal{l} v - a(g, v)`. -/
theorem existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (g : W1p mu Omega 2)
    (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    ∃! u : W1p mu Omega 2, u - g ∈ w1p0Submodule mu Omega 2 ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v :=
  (existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_iff_existsUnique_w1p0
    hcoeff g ℓ).2 <| by
    simpa using hcoercive.existsUnique_forall_eq
      (ℓ - (energyFormH1L hcoeff g).comp (w1p0Submodule mu Omega 2).toSubmodule.subtypeL)

/-- *The energy estimate for two problems.* Let $`u \in H^1(\Omega)` satisfy
$`B(u, v) = \mathcal{l}(v)` for every $`v \in H^1_0(\Omega)`, where $`B` is the energy form of the
coefficients $`(a, b, c)` and satisfies $`C \|w\|^2 \le B(w, w)` on $`H^1_0(\Omega)` with $`0 < C`,
and let $`u' \in H^1(\Omega)` satisfy $`B'(u', v) = \mathcal{l}'(v)` for the energy form $`B'` of
$`(a', b', c')`. Let $`u - u' - h \in H^1_0(\Omega)` for some $`h \in H^1(\Omega)`. If $`N \ge 0`
bounds the functional $`B(h, \cdot)` and $`D \ge 0` bounds the functional
$`B(u', \cdot) - B'(u', \cdot)` on $`H^1_0(\Omega)`, then

$`\|u - u' - h\| \le (\|\mathcal{l} - \mathcal{l}'\| + N + D) / C`.

One may take $`N = \|B\| \|h\|` ({name}`TauCeti.PDE.abs_energyFormH1_le_norm_energyFormH1L_mul`).
The second energy form need not be coercive. With $`u' = 0`, $`\mathcal{l}' = 0` and $`B' = B` this
is the energy estimate with boundary values
{forward}`norm_sub_le_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq`; for perturbed
coefficients, data and boundary values see
{module -checked}`TauCeti.Analysis.PDE.DirichletProblem.ContinuousDependence`. -/
theorem norm_sub_sub_le_of_sub_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq
    {a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c' : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hC : 0 < C)
    (hlower : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    {ℓ ℓ' : StrongDual ℝ (W1p0 mu Omega 2)} {u u' h : W1p mu Omega 2} {N D : ℝ} (hN0 : 0 ≤ N)
    (hN : ∀ w : W1p0 mu Omega 2, |energyFormH1 a b c h (w : W1p mu Omega 2)| ≤ N * ‖w‖)
    (hD0 : 0 ≤ D)
    (hD : ∀ w : W1p0 mu Omega 2, |energyFormH1 a b c u' (w : W1p mu Omega 2) -
      energyFormH1 a' b' c' u' (w : W1p mu Omega 2)| ≤ D * ‖w‖)
    (huh : u - u' - h ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v)
    (hu' : ∀ v : W1p0 mu Omega 2, energyFormH1 a' b' c' u' (v : W1p mu Omega 2) = ℓ' v) :
    ‖u - u' - h‖ ≤ (‖ℓ - ℓ'‖ + N + D) / C := by
  -- Test both equations against `w = u - u' - h ∈ H¹₀(Ω)`:
  -- `B(w, w) = (ℓ - ℓ') w - (B(u', w) - B'(u', w)) - B(h, w)`.
  obtain ⟨w, hwu⟩ : ∃ w : W1p0 mu Omega 2, (w : W1p mu Omega 2) = u - u' - h :=
    ⟨⟨u - u' - h, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 huh⟩, rfl⟩
  have hw : energyFormH1 a b c (w : W1p mu Omega 2) w =
      (ℓ - ℓ') w - (energyFormH1 a b c u' w - energyFormH1 a' b' c' u' w) -
        energyFormH1 a b c h w := by
    rw [congrArg (fun z => energyFormH1 a b c z (w : W1p mu Omega 2)) hwu,
      energyFormH1_sub_left hcoeff, energyFormH1_sub_left hcoeff, sub_apply, ← hu w, ← hu' w]
    ring
  have hkey : C * ‖w‖ ^ 2 ≤ (‖ℓ - ℓ'‖ + N + D) * ‖w‖ := by
    have h₁ := hlower w
    rw [hw] at h₁
    linarith [(le_abs_self _).trans ((ℓ - ℓ').le_opNorm w), neg_abs_le
      (energyFormH1 a b c u' w - energyFormH1 a' b' c' u' w), hD w,
      neg_abs_le (energyFormH1 a b c h w), hN w]
  -- `C ‖w‖² ≤ K ‖w‖` with `0 ≤ K` gives `‖w‖ ≤ K / C`. The norm of `w` is taken through its
  -- coercion to `H¹(Ω)`, since `norm_nonneg w` at the `H¹₀(Ω)` instance is slow to unify.
  have hdiv : ∀ x K : ℝ, 0 ≤ x → 0 ≤ K → C * x ^ 2 ≤ K * x → x ≤ K / C := fun x K hx hK hxK =>
    (le_div_iff₀ hC).2 (by nlinarith only [hxK, hC, hK, hx])
  have hnorm : ‖(w : W1p mu Omega 2)‖ = ‖w‖ := Submodule.norm_coe w
  have hw0 : 0 ≤ ‖w‖ := by
    rw [← hnorm]
    exact norm_nonneg _
  have hK0 : 0 ≤ ‖ℓ - ℓ'‖ + N + D := add_nonneg (add_nonneg ((ℓ - ℓ').opNorm_nonneg) hN0) hD0
  calc ‖u - u' - h‖ = ‖w‖ := by rw [← hwu, hnorm]
    _ ≤ (‖ℓ - ℓ'‖ + N + D) / C := hdiv _ _ hw0 hK0 hkey

/-- *The energy estimate with boundary values.* Let the energy form satisfy $`C \|w\|^2 \le a(w, w)`
on $`H^1_0(\Omega)` with $`C > 0`. If $`u - g \in H^1_0(\Omega)` and $`a(u, v) = \mathcal{l} v` for
every $`v \in H^1_0(\Omega)`, then

$`\|u - g\| \le (\|\mathcal{l}\| + \|a\| \|g\|) / C`,

where $`\|a\|` is the norm of the energy form as a bounded bilinear form on $`H^1(\Omega)`. Hence
$`\|u\| \le \|g\| + (\|\mathcal{l}\| + \|a\| \|g\|) / C`: the solution depends boundedly on the
boundary values and the forcing, with a constant depending only on {lean}`C` and $`\|a\|`. The
estimate is stated for every solution, so it does not presuppose uniqueness. It is the case
$`u' = 0` of {name}`norm_sub_sub_le_of_sub_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq`. -/
theorem norm_sub_le_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hC : 0 < C)
    (hlower : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    {ℓ : StrongDual ℝ (W1p0 mu Omega 2)} {g u : W1p mu Omega 2}
    (hug : u - g ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v) :
    ‖u - g‖ ≤ (‖ℓ‖ + ‖energyFormH1L hcoeff‖ * ‖g‖) / C := by
  have hN (w : W1p0 mu Omega 2) :
      |energyFormH1 a b c g (w : W1p mu Omega 2)| ≤ ‖energyFormH1L hcoeff‖ * ‖g‖ * ‖w‖ := by
    rw [← Submodule.norm_coe w]
    exact abs_energyFormH1_le_norm_energyFormH1L_mul hcoeff g w
  have h := norm_sub_sub_le_of_sub_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq
    (a' := a) (b' := b) (c' := c) (u' := 0) (ℓ' := 0) hcoeff hC hlower
    (mul_nonneg (energyFormH1L hcoeff).opNorm_nonneg (norm_nonneg g)) hN le_rfl
    (fun w => by rw [sub_self, abs_zero, zero_mul]) (by rwa [sub_zero]) hu
    (fun v => by rw [energyFormH1_zero_left, zero_apply])
  -- Stated separately: `rw [sub_zero]` does not find the zero of the dual space in `‖ℓ - 0‖`.
  have hℓ : ℓ - 0 = ℓ := sub_zero ℓ
  rwa [sub_zero, hℓ, add_zero] at h

/-- *Coercivity under the mass-floor condition* $`\beta^2 < 4\lambda\delta`. A Young parameter
between $`\beta^2/(4\delta)` and $`\lambda` makes the gradient and value coefficients of Gårding's
inequality positive, so the energy form of a uniformly elliptic operator whose potential is at least
$`\delta` is coercive on $`H^1_0(\Omega)`. No domain boundedness, Poincaré inequality, or symmetry
of the principal coefficient is required. -/
theorem UniformlyEllipticOn.isCoercive_energyFormH1L0_of_mass_lower_bound
    [DecidableEq ι] {lam Lam beta gamma delta : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), delta ≤ c x)
    (hmass : beta ^ 2 < 4 * lam * delta)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    IsCoercive (energyFormH1L0 hcoeff) := by
  have hdelta : 0 < delta := by
    have : 0 < 4 * lam * delta := lt_of_le_of_lt (sq_nonneg beta) hmass
    exact (mul_pos_iff_of_pos_left (mul_pos (by norm_num) h.pos)).mp this
  have hquot : beta ^ 2 / (4 * delta) < lam := by
    apply (div_lt_iff₀ (mul_pos (by norm_num) hdelta)).mpr
    nlinarith [hmass]
  obtain ⟨eps, hlo, hhi⟩ := exists_between hquot
  have heps : 0 < eps := lt_of_le_of_lt (by positivity) hlo
  have hdefect : beta ^ 2 / (4 * eps) < delta := by
    apply (div_lt_iff₀ (mul_pos (by norm_num) heps)).mpr
    have hmul := (div_lt_iff₀ (mul_pos (by norm_num) hdelta)).mp hlo
    nlinarith [hmul]
  exact isCoercive_energyFormH1L0 hcoeff (lt_min (sub_pos.mpr hhi) (sub_pos.mpr hdefect))
    (fun w => h.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound_with_parameter ha hb hc
      hb_bound hc_bound hc_lower heps w)

/-- Existence and uniqueness on an arbitrary open domain under the mass-floor condition
$`\beta^2 < 4\lambda\delta`, which makes the energy form coercive
({name}`TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_mass_lower_bound`). No domain
boundedness, Poincaré inequality, or symmetry of the principal coefficient is required. -/
theorem UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound
    [DecidableEq ι] {lam Lam beta gamma delta : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), delta ≤ c x)
    (hmass : beta ^ 2 < 4 * lam * delta) (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega 2, IsWeakSolutionDirichlet a b c f u := by
  have hcoeff := memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
    (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound
  exact existsUnique_isWeakSolutionDirichlet hcoeff
    (h.isCoercive_energyFormH1L0_of_mass_lower_bound ha hb hc hb_bound hc_bound hc_lower hmass
      hcoeff) f

/-! ### Domains of finite measure -/

/-- *Coercivity on a domain of finite measure.* On a domain $`\Omega` of finite measure, let
{lean}`a` be measurable and uniformly elliptic, let the drift {lean}`b` vanish on $`\Omega`, and let
{lean}`c` be measurable, bounded and nonnegative. Then the energy form of
$`-\partial_i(a^{ij} \partial_j u) + c u` is coercive on $`H^1_0(\Omega)`, by the Poincaré
inequality. -/
theorem UniformlyEllipticOn.isCoercive_energyFormH1L0_of_measure_ne_top
    [DecidableEq ι] [Nonempty ι] {lam Lam gamma : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_zero : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), b x = 0)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (hOmega : mu Omega ≠ ∞)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    IsCoercive (energyFormH1L0 hcoeff) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  set ν := mu.restrict (Omega : Set (EuclideanSpace ℝ ι))
  obtain ⟨P, hPfin, hP⟩ : ∃ P : ℝ≥0∞, P ≠ ∞ ∧ ∀ v : W1p0 mu Omega 2,
      eLpNorm (W1p.value (v : W1p mu Omega 2)) 2 ν ≤ P * ‖W1p.gradient (v : W1p mu Omega 2)‖ₑ :=
    ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by rw [hfin, sub_zero]; positivity) hOmega), fun v =>
      W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt (mu := mu) (p := 2) (q := 2)
        hOmega le_rfl (δ := 0) (by simp) (by rw [hfin]; positivity) v.property⟩
  have hPR : ∀ v : W1p0 mu Omega 2,
      ‖W1p.value (v : W1p mu Omega 2)‖ ≤ P.toReal * ‖W1p.gradient (v : W1p mu Omega 2)‖ :=
    fun v => by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top hPfin eNorm_ne_top) (hP v)
      rwa [ENNReal.toReal_mul, toReal_eNorm, ← Lp.norm_def] at this
  exact isCoercive_energyFormH1L0 hcoeff (by have := h.pos; positivity) fun w =>
    h.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift ha hc hb_zero hc_bound hc_nonneg (hPR w)

/-- *Weak solvability of the Dirichlet problem on a domain of finite measure.* On a domain $`\Omega`
of finite measure, let {lean}`a` be measurable and uniformly elliptic, and let {lean}`c` be
measurable, bounded and nonnegative. For every $`\mathcal{l} \in H^{-1}(\Omega)` there is exactly
one $`w \in H^1_0(\Omega)` with

$`a(w, v) = \mathcal{l} v` for every $`v \in H^1_0(\Omega)`,

the weak solution of $`-\partial_i(a^{ij} \partial_j w) + c w = \mathcal{l}` in $`\Omega`, $`w = 0`
on $`\partial\Omega`. The energy form is coercive on $`H^1_0(\Omega)` by the Poincaré inequality
({name}`TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_measure_ne_top`), so this is
Lax--Milgram. For example {lean}`ℓ` may be the divergence-form datum
{name}`TauCeti.PDE.divergenceForcing` of a vector field $`F`. -/
theorem UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_measure_ne_top
    [DecidableEq ι] [Nonempty ι] {lam Lam gamma : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (hOmega : mu Omega ≠ ∞)
    (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    ∃! w : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 c (w : W1p mu Omega 2) (v : W1p mu Omega 2) = ℓ v := by
  have hcoeff := h.memLp_energyIntegrand_zero_drift ha hc hc_bound
  simpa only [energyFormH1L0_apply] using
    (h.isCoercive_energyFormH1L0_of_measure_ne_top ha hc (b := 0) (fun _ _ => rfl) hc_bound
      hc_nonneg hOmega hcoeff).existsUnique_forall_eq ℓ

/-- *The Dirichlet problem with a divergence datum on a domain of finite measure.* Let {lean}`a` be
measurable and uniformly elliptic on a domain $`\Omega` of finite measure. For every
$`H \in L^2(\Omega; \mathbb{R}^n)` the problem $`-\partial_i(a^{ij} \partial_j v) = \partial_i H^i`
in $`\Omega`, $`v = 0` on $`\partial\Omega`, has a weak solution $`v \in H^1_0(\Omega)`:
$`a(v, w) = -\int_\Omega \langle H, \nabla w \rangle` for every $`w \in H^1_0(\Omega)`. This is the
case $`\mathcal{l}` given by {name}`TauCeti.PDE.divergenceForcing` applied to $`H` of
{name}`TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_measure_ne_top`. -/
theorem UniformlyEllipticOn.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top
    [DecidableEq ι] [Nonempty ι] {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (hOmega : mu Omega ≠ ∞)
    {H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hH : MemLp H 2 (mu.restrict Omega)) :
    ∃ v : W1p0 mu Omega 2, ∀ w : W1p0 mu Omega 2,
      energyFormH1 a 0 0 (v : W1p mu Omega 2) (w : W1p mu Omega 2) =
        -∫ x in Omega, ⟪H x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  obtain ⟨v, hv, -⟩ := h.existsUnique_forall_energyFormH1_eq_of_measure_ne_top (c := 0)
    (gamma := 0) ha aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => le_rfl) hOmega
    (divergenceForcing (hH.toLp H))
  exact ⟨v, fun w => (hv w).trans (divergenceForcing_toLp_apply hH w)⟩

open Metric in
/-- *The Dirichlet problem with a small drift on a ball.* Let {lean}`a` be measurable and uniformly
elliptic on $`B = B(x_0, \rho)` with constants $`\lambda, \Lambda`, let {lean}`b` be measurable with
$`\|b\| \le \beta` on $`B` and $`2\beta\rho \le \lambda`, and let {lean}`c` be measurable, bounded
and nonnegative on $`B`. For every $`\mathcal{l} \in H^{-1}(B)` there is exactly one
$`w \in H^1_0(B)` with $`a(w, v) = \mathcal{l} v` for every $`v \in H^1_0(B)`, the weak solution of
$`-\partial_i(a^{ij} \partial_j w) + b^i \partial_i w + c w = \mathcal{l}` in $`B`, $`w = 0` on
$`\partial B`.

The Poincaré inequality $`\|v\|_{L^2} \le \rho \|\nabla v\|_{L^2}` on $`H^1_0(B)`
({name}`TauCeti.W1p.norm_value_le_mul_norm_gradient_of_eq_ball`) makes the drift small, so the
energy form is coercive on $`H^1_0(B)`
({name}`TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_poincare`), and this is
Lax--Milgram. For example {lean}`ℓ` may be $`v \mapsto \int_B f v` for $`f \in L^r(B)`
({name}`TauCeti.W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp`) or the divergence-form datum
{name}`TauCeti.PDE.divergenceForcing` of a vector field $`F`. -/
theorem UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_ball [DecidableEq ι] [Nonempty ι]
    {lam Lam beta gamma : ℝ} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ}
    (h : UniformlyEllipticOn (ball x₀ ρ) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict (ball x₀ ρ)))
    (hb : AEStronglyMeasurable b (mu.restrict (ball x₀ ρ)))
    (hc : AEStronglyMeasurable c (mu.restrict (ball x₀ ρ)))
    (hb_bound : ∀ x ∈ ball x₀ ρ, ‖b x‖ ≤ beta) (hc_bound : ∀ x ∈ ball x₀ ρ, ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ ball x₀ ρ, 0 ≤ c x) (hsmall : 2 * beta * ρ ≤ lam) (hρ : 0 < ρ)
    (ℓ : StrongDual ℝ (W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)) :
    ∃! w : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2, ∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
      energyFormH1 a b c (w : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)
        (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) = ℓ v := by
  have hbeta : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₀ (mem_ball_self hρ))
  have hcoeff := memLp_energyIntegrand_of_bounds (Omega := ⟨ball x₀ ρ, isOpen_ball⟩)
    h.upper_nonneg ha hb hc (fun x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound
  have hcoer : IsCoercive (energyFormH1L0 hcoeff) :=
    isCoercive_energyFormH1L0 hcoeff
      (energyFormH1_poincare_constant_pos hbeta hρ.le (by linarith [h.pos])) fun w =>
        h.mul_norm_sq_le_energyFormH1_self_of_poincare (Omega := ⟨ball x₀ ρ, isOpen_ball⟩) ha hb
          hc hb_bound hc_bound hc_nonneg
          (W1p.norm_value_le_mul_norm_gradient_of_eq_ball hρ rfl w.property)
  simpa only [energyFormH1L0_apply] using hcoer.existsUnique_forall_eq ℓ

/-- *Weak solvability of the Dirichlet problem with $`L^r` data.* Let $`n \ge 1` be the dimension
and let $`r > 1` with $`n (2 - r) < 2 r`, that is $`r > 2n/(n + 2)`. On a domain $`\Omega` of finite
measure, let {lean}`a` be measurable and uniformly elliptic, and let {lean}`c` be measurable,
bounded and nonnegative. For every $`f \in L^r(\Omega)` there is exactly one $`w \in H^1_0(\Omega)`
with

$`a(w, v) = \int_{\Omega} f v` for every $`v \in H^1_0(\Omega)`,

the weak solution of $`-\partial_i(a^{ij} \partial_j w) + c w = f` in $`\Omega`, $`w = 0` on
$`\partial\Omega`. Unlike {name}`TauCeti.PDE.existsUnique_isWeakSolutionDirichlet`, the data need
not be square integrable. The range $`r > \max(1, 2n/(n + 2))` is the one in which
$`v \mapsto \int_{\Omega} f v` is continuous on $`H^1_0(\Omega)`
({name}`TauCeti.W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp`). -/
theorem UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_setIntegral_of_memLp
    [DecidableEq ι] [Nonempty ι] {lam Lam gamma : ℝ} {r : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (hOmega : mu Omega ≠ ∞)
    (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) * (2 - r) < 2 * r)
    (hf : MemLp f r (mu.restrict Omega)) :
    ∃! w : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 c (w : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  obtain ⟨ℓ, hℓ⟩ := W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp hOmega hr
    (by rwa [finrank_euclideanSpace]) hf
  simpa only [hℓ] using
    h.existsUnique_forall_energyFormH1_eq_of_measure_ne_top ha hc hc_bound hc_nonneg hOmega ℓ

/-! ### Solutions for $`L^p` divergence data -/

/-- The difference of two weak solutions in $`H^1_0(\Omega)` of
$`-\partial_i(a^{ij} \partial_j u) = \partial_i G^i` with data
$`G_1, G_2 \in L^2(\Omega; \mathbb{R}^n)` is the weak solution with datum $`G_1 - G_2`. -/
theorem UniformlyEllipticOn.forall_energyFormH1_sub_eq_divergence [DecidableEq ι] {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {G₁ G₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hG₁ : MemLp G₁ 2 (mu.restrict Omega))
    (hG₂ : MemLp G₂ 2 (mu.restrict Omega)) {u₁ u₂ : W1p0 mu Omega 2}
    (hu₁ : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u₁ : W1p mu Omega 2) (v : W1p mu Omega 2) =
      -∫ x in Omega, ⟪G₁ x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu)
    (hu₂ : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u₂ : W1p mu Omega 2) (v : W1p mu Omega 2) =
      -∫ x in Omega, ⟪G₂ x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) :
    ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 ((u₁ - u₂ : W1p0 mu Omega 2) : W1p mu Omega 2) (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪(G₁ - G₂) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := fun v => by
  have hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega) := by
    simpa using memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
      h.upper_nonneg ha aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx eta xi => h.upper_bound hx eta xi) (fun _ _ => by simp) (fun _ _ => by simp)
  rw [Submodule.coe_sub, energyFormH1_sub_left (b := 0) (c := 0) hcoeff, hu₁ v, hu₂ v,
    neg_sub_neg, ← integral_sub (hG₂.integrable_inner_of_holderConjugate (Lp.memLp _))
      (hG₁.integrable_inner_of_holderConjugate (Lp.memLp _)), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply, inner_sub_left, neg_sub]

/-- A weak solution in $`H^1_0(\Omega)` of $`-\partial_i(a^{ij} \partial_j u) = \partial_i G^i`,
read in $`W^{1,p}_0(\Omega)` for $`p \le 2`, satisfies the equation against every
$`v \in W^{1,q}_0(\Omega)` with $`q \ge 2`. -/
theorem energyFormIntegral_jetField_ofExponentLEL_eq_divergence
    [IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))]
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp2 : p ≤ 2) (h2q : 2 ≤ q) {u : W1p0 mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      -∫ x in Omega, ⟪G x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu)
    (v : W1p0 mu Omega q) :
    energyFormIntegral (mu.restrict Omega) a 0 0
        (jetField (W1p.ofExponentLEL hp2 (u : W1p mu Omega 2))) (jetField (v : W1p mu Omega q)) =
      -∫ x in Omega, ⟪G x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu := by
  have huv := hu ⟨_, W1p.ofExponentLE_mem_w1p0Submodule h2q v.property⟩
  have hjv : jetField (W1p.ofExponentLE h2q (v : W1p mu Omega q)) =
      jetField (v : W1p mu Omega q) := funext fun x => by
    simp only [jetField_apply, W1p.coeFn_value_ofExponentLE, W1p.coeFn_gradient_ofExponentLE]
  have hju : jetField (W1p.ofExponentLEL hp2 (u : W1p mu Omega 2)) =
      jetField (u : W1p mu Omega 2) := funext fun x => by
    simp only [jetField_apply, W1p.ofExponentLEL_apply, W1p.coeFn_value_ofExponentLE,
      W1p.coeFn_gradient_ofExponentLE]
  rw [energyFormH1_def, ← energyFormIntegral_def, W1p.coeFn_gradient_ofExponentLE] at huv
  rw [hju, ← hjv]
  exact huv

open Filter Topology in
/-- *Extension of an $`L^p` estimate from square integrable data.* Let $`p \le 2` and {lean}`q` be
Hölder conjugate exponents, so that $`q \ge 2`, and let $`\Omega` have finite measure. If every weak
solution in $`H^1_0(\Omega)` of $`-\partial_i(a^{ij} \partial_j u) = \partial_i G^i` with
$`G \in L^2(\Omega; \mathbb{R}^n)` satisfies $`\|\nabla u\|_{L^p} \le D \|G\|_{L^p}`, then for every
$`F \in L^p(\Omega; \mathbb{R}^n)` there is $`u \in W^{1,p}_0(\Omega)` with
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)` and
$`\|\nabla u\|_{L^p} \le D \|F\|_{L^p}`: the limit of the solutions for simple data $`G_n \to F`. -/
theorem exists_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le
    [DecidableEq ι] [Nonempty ι] {lam Lam : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp2 : p ≤ 2)
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (hOmega : mu Omega ≠ ∞) {D : ℝ≥0∞}
    (hD : D ≠ ∞)
    (hest : ∀ {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega 2},
      MemLp G 2 (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪G x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      eLpNorm (W1p.gradient (u : W1p mu Omega 2)) p (mu.restrict Omega) ≤
        D * eLpNorm G p (mu.restrict Omega))
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hF : MemLp F p (mu.restrict Omega)) :
    ∃ u : W1p0 mu Omega p,
      (∀ v : W1p0 mu Omega q, energyFormIntegral (mu.restrict Omega) a 0 0
          (jetField (u : W1p mu Omega p)) (jetField (v : W1p mu Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu) ∧
      eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) ≤
        D * eLpNorm F p (mu.restrict Omega) := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set _)) := isFiniteMeasure_restrict.2 hOmega
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  have h2q : 2 ≤ q := ENNReal.inv_le_inv.1 <| ENNReal.HolderConjugate.one_sub_inv p q ▸
    ENNReal.one_sub_inv_two ▸ tsub_le_tsub_left (ENNReal.inv_le_inv.2 hp2) 1
  -- Solve for simple, hence square integrable, data `Gₙ → F`; read the solutions in `W^{1,p}`.
  choose G hGF hGp using fun n : ℕ => hF.exists_simpleFunc_eLpNorm_sub_lt hp_top
    (ε := (n : ℝ≥0∞)⁻¹) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  have hG2 : ∀ n, MemLp (G n) 2 (mu.restrict Omega) := fun n => (G n).memLp_of_isFiniteMeasure ..
  have hGF' : ∀ {n N : ℕ}, N ≤ n → eLpNorm (F - ⇑(G n)) p (mu.restrict Omega) ≤ (N : ℝ≥0∞)⁻¹ :=
    fun hn => (hGF _).le.trans (ENNReal.inv_le_inv.2 (Nat.cast_le.2 hn))
  have hinv : Tendsto (fun N : ℕ => (N : ℝ≥0∞)⁻¹) atTop (𝓝 0) := ENNReal.tendsto_inv_nat_nhds_zero
  choose U hU using fun n => h.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top ha hOmega
    (hG2 n)
  set W : ℕ → W1p mu Omega p := fun n => W1p.ofExponentLEL hp2 (U n : W1p mu Omega 2)
  have hWgrad : ∀ u : W1p mu Omega 2, eLpNorm (W1p.gradient (W1p.ofExponentLEL hp2 u)) p
      (mu.restrict Omega) = eLpNorm (W1p.gradient u) p (mu.restrict Omega) := fun u => by
    rw [W1p.ofExponentLEL_apply, W1p.coeFn_gradient_ofExponentLE]
  -- The gradients of the `Wₙ` are Cauchy in `Lᵖ(Ω)`, so the `Wₙ` converge in `W^{1,p}_0(Ω)`.
  have hcau : CauchySeq fun n => W1p.gradient (W n) := by
    refine EMetric.cauchySeq_iff_le_tendsto_0.2 ⟨_, fun n m N hn hm => ?_, by
      simpa only [add_zero, mul_zero] using ENNReal.Tendsto.const_mul (hinv.add hinv) (Or.inr hD)⟩
    rw [eDist_eq_eNorm_sub, ← map_sub, ← map_sub, ← Submodule.coe_sub, Lp.eNorm_def,
      hWgrad]
    refine (hest ((hG2 n).sub (hG2 m)) (h.forall_energyFormH1_sub_eq_divergence ha (hG2 n) (hG2 m)
      (hU n) (hU m))).trans ?_
    rw [← sub_sub_sub_cancel_left _ _ F]
    gcongr
    exact (eLpNorm_sub_le Fact.out).trans (add_le_add (hGF' hm) (hGF' hn))
  obtain ⟨w, hwmem, hw⟩ := W1p.exists_mem_w1p0Submodule_tendsto_of_cauchySeq_gradient hp_top hOmega
    (fun n => by simpa only [W, W1p.ofExponentLEL_apply] using
      W1p.ofExponentLE_mem_w1p0Submodule hp2 (U n).property) hcau
  refine ⟨⟨w, hwmem⟩, fun v => ?_, ?_⟩
  · -- The equation holds for each `Wₙ` with datum `Gₙ`; pass to the limit on both sides.
    refine tendsto_nhds_unique ?_ (TauCeti.tendsto_integral_inner_of_tendsto_eLpNorm_sub hF hGp
      (Lp.memLp _) (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
        (fun _ => zero_le) fun _ => hGF' le_rfl)).neg
    simpa only [W, Function.comp_def,
      energyFormIntegral_jetField_ofExponentLEL_eq_divergence hp2 h2q (hU _) v] using
      ((h.continuous_energyFormIntegral_jetField_left ha (v : W1p mu Omega q)).tendsto w).comp hw
  · -- Pass the bound `‖∇Wₙ‖ ≤ D ‖Gₙ‖ ≤ D (‖F‖ + 1 / n)` to the limit.
    have hgrad := (((W1p.gradient (p := p)).continuous.tendsto w).comp hw).eNorm
    simp only [Function.comp_def, Lp.eNorm_def] at hgrad
    have h0 := ENNReal.Tendsto.const_mul (hinv.const_add (eLpNorm F p (mu.restrict Omega)))
      (Or.inr hD)
    refine le_of_tendsto_of_tendsto' hgrad (by rwa [add_zero] at h0) fun n => ?_
    rw [hWgrad]
    refine (hest (hG2 n) (hU n)).trans ?_
    rw [← sub_sub_cancel F (G n)]
    gcongr
    exact (eLpNorm_sub_le Fact.out).trans (add_le_add le_rfl (hGF' le_rfl))

/-! ### The Laplacian model -/

/-- The energy form of the Laplacian model $`-\Delta` ($`a = 1`, no drift, no mass) is the Dirichlet
form $`\int_{\Omega} \nabla v \cdot \nabla u`. -/
@[simp] theorem energyFormH1_one_zero_zero_apply [DecidableEq ι] (u v : W1p mu Omega 2) :
    energyFormH1 (fun _ => 1) 0 0 u v =
      ∫ x in Omega, W1p.gradient v x ⬝ᵥ W1p.gradient u x ∂mu := by
  rw [energyFormH1_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp)

open scoped InnerProductSpace in
/-- The energy form of the Laplacian model $`-\Delta` is the $`L^2` inner product of the gradients,
$`\langle \nabla u, \nabla v \rangle_{L^2(\Omega)}`. -/
theorem energyFormH1_one_zero_zero_eq_inner [DecidableEq ι] (u v : W1p mu Omega 2) :
    energyFormH1 (fun _ => 1) 0 0 u v = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  rw [energyFormH1_one_zero_zero_apply, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp [EuclideanSpace.inner_eq_star_dotProduct])

/-- A weak solution of $`-\Delta u = f` satisfies
$`\langle \nabla u, \nabla v \rangle = \langle f, v \rangle` for every $`v \in H^1_0(\Omega)`. -/
theorem IsWeakSolutionDirichlet.inner_gradient_eq [DecidableEq ι]
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) (v : W1p0 mu Omega 2) :
    ⟪W1p.gradient (u : W1p mu Omega 2), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ =
      ⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
  simpa only [energyFormH1_one_zero_zero_eq_inner] using
    (isWeakSolutionDirichlet_iff_inner f u).mp hu v

/-- The energy form of the Laplacian model $`-\Delta` is symmetric. -/
theorem energyFormH1_one_zero_zero_comm [DecidableEq ι] (u v : W1p mu Omega 2) :
    energyFormH1 (fun _ => 1) 0 0 u v = energyFormH1 (fun _ => 1) 0 0 v u := by
  rw [energyFormH1_one_zero_zero_eq_inner, energyFormH1_one_zero_zero_eq_inner, real_inner_comm]

/-- The Gårding inequality of the Laplacian model $`-\Delta`:
$`\min(1, \omega) \|v\|^2_{H^1} \le \int_\Omega |\nabla v|^2 + \omega \|v\|^2_{L^2}` for every
$`\omega`. -/
theorem min_mul_norm_sq_le_energyFormH1_one_zero_zero_add [DecidableEq ι] (omega : ℝ)
    (v : W1p mu Omega 2) :
    min 1 omega * ‖v‖ ^ 2 ≤
      energyFormH1 (fun _ => 1) 0 0 v v + omega * ‖W1p.value v‖ ^ 2 := by
  rw [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  nlinarith [min_le_left 1 omega, min_le_right 1 omega, sq_nonneg ‖W1p.value v‖,
    sq_nonneg ‖W1p.gradient v‖]

open scoped InnerProductSpace in
/-- The energy form of $`-\Delta + c` ($`a = 1`, no drift, constant mass {lean}`c`) is the Dirichlet
form of $`-\Delta` plus {lean}`c` times the $`L^2` inner product of the values. -/
theorem energyFormH1_one_zero_const [DecidableEq ι] (c : ℝ) (u v : W1p mu Omega 2) :
    energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 (fun _ => c) u v =
      energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 u v + c * ⟪W1p.value u, W1p.value v⟫_ℝ := by
  simpa only [Pi.zero_apply, neg_mul, sub_neg_eq_add, zero_add] using
    energyFormH1_mass_sub_const (c := 0)
      (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega) 1) (-c) u v

/-- The weak formulation of the Laplacian model $`-\Delta` is the classical one:
$`u \in H^1_0(\Omega)` solves $`-\Delta u = f` weakly exactly when
$`\int_{\Omega} \nabla v \cdot \nabla u = \int_{\Omega} f v` for every $`v \in H^1_0(\Omega)`. -/
theorem isWeakSolutionDirichlet_one_zero_zero_iff [DecidableEq ι]
    (f : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p0 mu Omega 2) :
    IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u ↔
      ∀ v : W1p0 mu Omega 2,
        ∫ x in Omega, W1p.gradient (v : W1p mu Omega 2) x ⬝ᵥ
            W1p.gradient (u : W1p mu Omega 2) x ∂mu
          = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  simp only [isWeakSolutionDirichlet_iff, energyFormH1_one_zero_zero_apply]

end Domain

end PDE

end TauCeti
