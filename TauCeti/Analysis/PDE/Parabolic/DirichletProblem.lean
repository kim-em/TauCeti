/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.LowerOrder
public import TauCeti.Analysis.PDE.Parabolic.Existence
import TauCeti.Analysis.InnerProductSpace.Renorming
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.EnergyForm.InverseCoercive
import TauCeti.Analysis.PDE.Parabolic.EnergyEstimate.Basic
import TauCeti.Analysis.PDE.Parabolic.Rothe
import TauCeti.Analysis.PDE.Parabolic.TimeRegularity
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# Existence and uniqueness for the parabolic Dirichlet problem in divergence form

Let $`\Omega \subseteq \mathbb{R}^n` be open and let $`L(t)` be the divergence-form operator

$`L(t) u = -\partial_i(a^{ij}(t, \cdot) \partial_j u) + b^i(t, \cdot) \partial_i u + c(t, \cdot) u`

with bounded measurable coefficients depending on time, uniformly elliptic with constants
$`\lambda, \Lambda` for almost every $`t`. This file solves the initial-boundary value problem

$`\partial_t u + L(t) u = f` in $`(t_0, t_1) \times \Omega`, $`u = 0` on
$`(t_0, t_1) \times \partial\Omega`, $`u(t_0) = u_0`,

in its variational form: there is $`u \in L^2(t_0, t_1; H^1_0(\Omega))` with

$`\int_{t_0}^{t_1} (a_t(u(t), \varphi(t)) - \int_\Omega u(t) \partial_t\varphi(t))\, dt = \int_{t_0}^{t_1} f(t)(\varphi(t))\, dt + \int_\Omega u_0 \varphi(t_0)`

for every $`C^1` curve $`\varphi : \mathbb{R} \to H^1_0(\Omega)` with $`\varphi(t_1) = 0`, where
$`a_t` is the energy form {name}`TauCeti.PDE.energyFormH1` of $`L(t)`. The initial value enters only
through the term $`\int_{\Omega} u_0 \varphi(t_0)`; since the values of $`H^1_0(\Omega)` functions
are dense in $`L^2(\Omega)` ({name}`TauCeti.W1p0.denseRange_valueL_two`), this term determines
$`u_0`. As for the stationary problem ({module -checked}`TauCeti.Analysis.PDE.DirichletProblem`),
the boundary condition is membership in $`H^1_0(\Omega)`, so no regularity of $`\partial\Omega` is
assumed, and $`\Omega` need not be bounded.

The proof instantiates the abstract existence theorem
{name}`TauCeti.exists_memLp_forall_setIntegral_eq_add_inner`, in the form
{name}`TauCeti.exists_memLp_forall_setIntegral_eq_add_inner_of_ae_eq`, for $`V = H^1_0(\Omega)`,
$`H = L^2(\Omega)`, with the value map {name}`TauCeti.W1p0.valueL` as $`V \to H` and the bundled
energy form {name}`TauCeti.PDE.energyFormH1L0` of $`L(t)` as $`A(t)`. Three hypotheses of that
theorem have to be checked.

* *Weak measurability in time.* For fixed $`u, v \in H^1_0(\Omega)`, the map $`t \mapsto a_t(u, v)`
  is the integral over $`\Omega` of a function of $`(t, x)` that is jointly a.e. strongly measurable
  as soon as the coefficients are, so it is a.e. strongly measurable by Fubini's measurability
  statement {name}`MeasureTheory.AEStronglyMeasurable.integral_prod_right'`
  ({name}`TauCeti.PDE.aestronglyMeasurable_energyFormH1`). This is why the coefficients are assumed
  jointly measurable in $`(t, x)` rather than measurable in $`x` for each $`t`; no strong
  measurability of $`t \mapsto A(t)` in operator norm is needed, and in general it fails for
  $`L^{\infty}` coefficients.
* *Boundedness.* $`\|a_t(u, v)\| \le (\Lambda + |\beta| + |\gamma|) \|u\| \|v\|`, from
  {name}`TauCeti.PDE.UniformlyEllipticOn.norm_energyFormH1_le`.
* *Gårding's inequality.* With $`-|\gamma| \le c`, the mass-floor form of Gårding's inequality,
  {name}`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_of_mass_lower_bound`, gives
  {name}`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_norm_of_norm_le`:

  $`(\lambda/2) \|u\|^2_{H^1} - (\lambda/2 + |\gamma| + \beta^2/(2\lambda)) \|u\|^2_{L^2} \le a_t(u, u)`.

  No sign condition on $`c` and no Poincaré inequality is needed: the abstract theorem absorbs
  the negative $`L^2` term by the substitution $`u = e^{\mu(t - t_0)} w`.

The forcing term may be any $`f \in L^2(t_0, t_1; H^{-1}(\Omega))`, written as a square-integrable
curve in the dual of $`H^1_0(\Omega)`, and the initial value any $`u_0 \in L^2(\Omega)`.

The variational solution is a *weak solution* in the sense of Evans, §7.1.1: its image in
$`H^{-1}(\Omega)` has a weak time derivative $`u' \in L^2(t_0, t_1; H^{-1}(\Omega))` with

$`u'(t)(v) + a_t(u(t), v) = f(t)(v)` for all $`v \in H^1_0(\Omega)` and almost every $`t`,

and $`t \mapsto u(t) \in L^2(\Omega)` has a representative continuous on $`[t_0, t_1]` taking the
value $`u_0` at $`t_0`. This is the abstract theorem
{name}`TauCeti.exists_hasWeakLineDerivOn_gelfandDual_of_ae_eq` for the Gelfand triple
$`H^1_0(\Omega) \hookrightarrow L^2(\Omega) \hookrightarrow H^{-1}(\Omega)`. It needs two further
facts: $`H^1_0(\Omega)` is separable, as a subspace of the second-countable space of $`L^2`
value-gradient jets ({name}`MeasureTheory.Lp.SecondCountableTopology`), and the value map has dense
range ({name}`TauCeti.W1p0.denseRange_valueL_two`), so that the initial value is attained exactly.
The weak solution is *unique*: Gårding's inequality above holds with a nonnegative $`L^2` constant,
so the energy estimate {name}`TauCeti.HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_gelfandDual`
applies to the difference of two weak solutions with the same initial value.

## Time regularity

When the coefficients do not depend on time and $`a` is symmetric, a forcing in
$`L^2(t_0, t_1; L^2(\Omega))` and an initial value in $`H^1_0(\Omega)` give a solution with
$`\partial_t u \in L^2(t_0, t_1; L^2(\Omega))` that is continuous on $`[t_0, t_1]` with values in
$`H^1_0(\Omega)`, so in particular essentially bounded there; Evans, §7.1.3, Theorem 5, proves the
bounds on $`\partial_t u` and $`\sup_t \|u(t)\|_{H^1_0}`. This is the abstract theorem
{name}`TauCeti.HasWeakLineDerivOn.exists_memLp_hasWeakLineDerivOn_of_gelfandDual_of_symm` for the
symmetric coercive part $`-\partial_i(a^{ij} \partial_j \cdot) + \lambda/2`; the lower-order terms
$`\langle b, \nabla u\rangle + c u`, a bounded operator $`H^1_0(\Omega) \to L^2(\Omega)`
({name}`TauCeti.PDE.lowerOrderL`), and the mass shift $`\lambda/2 \, u` are moved into the $`L^2`
forcing.

When the principal coefficient depends on time, is symmetric, and is Lipschitz in time,
$`|\eta^T (a(t, x) - a(s, x)) \xi| \le L |t - s| \|\eta\| \|\xi\|` (as when $`\partial_t a` is
bounded), the same data give $`\partial_t u \in L^2(t_0, t_1; L^2(\Omega))` and
$`u \in L^\infty(t_0, t_1; H^1_0(\Omega))`. This is the abstract theorem
{name}`TauCeti.HasWeakLineDerivOn.exists_memLp_hasWeakLineDerivOn_of_gelfandDual_of_lipschitz`,
proved by Rothe's method, for the symmetric coercive parts
$`-\partial_i(a^{ij}(t, \cdot) \partial_j \cdot) + \lambda/2`, which inherit the Lipschitz bound
from $`a` ({name}`TauCeti.PDE.abs_energyFormH1_sub_energyFormH1_le`). The drift and mass may depend
on time, jointly measurably in $`(t, x)`; their contribution
$`\langle b(t), \nabla u(t)\rangle + c(t) u(t)` to the $`L^2` forcing is square integrable in time
by Pettis' theorem ({name}`MeasureTheory.MemLp.clm_apply_of_forall_aestronglyMeasurable`).

The same argument is quantitative. The abstract theorem bounds $`(\lambda/2) \|u(t)\|^2_{H^1}` and
$`\int \|\partial_t u\|^2_{L^2}` by $`e^{2 L_+ (t_1 - t_0)/\lambda}`, with $`L_+ = \max L 0`, times
the initial energy $`A(t_0)(u_0, u_0) \le (\Lambda + \lambda/2) \|u_0\|^2_{H^1}` plus the squared
$`L^2` norm of the forcing. The lower-order part of the forcing has norm at most
$`(|\beta| + |\gamma| + \lambda/2) \|u\|_{H^1}`, and $`\int \|u\|^2_{H^1}` is bounded by the energy
estimate {name}`TauCeti.HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_gelfandDual` for the full
operator ({forward}`TauCeti.PDE.integral_norm_sq_le_of_ae_add_energyFormH1_eq`). This gives the
estimate of Evans, §7.1.3, Theorem 5,
$`\operatorname{ess\,sup} \|u(t)\|^2_{H^1_0} + \|\partial_t u\|^2_{L^2(L^2)} \le C (\|u_0\|^2_{H^1_0} + \|F\|^2_{L^2(L^2)})`,
with an explicit constant depending only on $`\lambda, \Lambda, \beta, \gamma, L` and $`t_1 - t_0`.

## Main declarations

* {forward}`TauCeti.PDE.exists_memLp_forall_setIntegral_energyFormH1_eq_add_inner`: existence of a
  variational solution of the parabolic Dirichlet problem.
* {forward}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`: existence of a weak
  solution.
* {forward}`TauCeti.PDE.eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1` and
  {forward}`TauCeti.PDE.ae_eq_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`: uniqueness of weak
  solutions, for the continuous $`L^2(\Omega)`-valued representative at every time and for the
  $`H^1_0(\Omega)`-valued solution almost everywhere.
* {forward}`TauCeti.PDE.memLp_of_ae_add_energyFormH1_eq`: the forcing $`f = u' + A u` of a weak
  solution lies in $`L^2(t_0, t_1; H^{-1}(\Omega))`.
* {forward}`TauCeti.PDE.exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm`: time
  regularity, $`\partial_t u \in L^2(t_0, t_1; L^2(\Omega))` and
  $`u \in C([t_0, t_1]; H^1_0(\Omega))`, for time-independent coefficients with symmetric principal
  part.
* {forward}`TauCeti.PDE.exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm_of_lipschitz`:
  time regularity, $`\partial_t u \in L^2(t_0, t_1; L^2(\Omega))` and
  $`u \in L^\infty(t_0, t_1; H^1_0(\Omega))`, for a symmetric principal part Lipschitz in time.
* {forward (full := TauCeti.PDE.exists_hasWeakLineDerivOn_valueL_and_ae_mul_norm_sq_add_integral_le_of_isSymm_of_lipschitz)}`exists_hasWeakLineDerivOn_valueL_and_ae_mul_norm_sq_add_integral_le_of_isSymm_of_lipschitz`
  in the TauCeti.PDE namespace: the time-regularity estimate, bounding
  $`(\lambda/2) \|u(t)\|^2_{H^1}` plus $`\int \|\partial_t u\|^2_{L^2}` by $`\|u_0\|^2_{H^1}` and
  $`\int \|F\|^2_{L^2}` with an explicit constant.
* {forward}`TauCeti.PDE.integral_norm_sq_le_of_ae_add_energyFormH1_eq`: the energy estimate
  $`\int \|u\|^2_{H^1} \le (\lambda/2)^{-1} e^{2\kappa (t_1 - t_0)} (\|u_0\|^2_{H^1} + (\lambda/2)^{-1} \int \|F\|^2_{L^2})`
  for a weak solution with forcing $`F \in L^2(t_0, t_1; L^2(\Omega))`, where
  $`\kappa = \lambda/2 + |\gamma| + \beta^2/(2\lambda)`.
* {forward}`TauCeti.PDE.norm_sq_add_two_mul_integral_energyFormH1_eq_of_hasWeakLineDerivOn_gelfandDual`:
  the energy identity $`\|u(t)\|^2 + 2 \int_s^t a_r(u, u) = \|u(s)\|^2 + 2 \int_s^t f(u)` for weak
  solutions, and its unforced case
  {forward (full := TauCeti.PDE.norm_sq_add_two_mul_integral_energyFormH1_eq_norm_sq_of_hasWeakLineDerivOn_gelfandDual)}`norm_sq_add_two_mul_integral_energyFormH1_eq_norm_sq_of_hasWeakLineDerivOn_gelfandDual`,
  $`\|u(t)\|^2 + 2 \int_s^t a_r(u, u) = \|u(s)\|^2`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §7.1.1 and §7.1.2, Theorems 3 and 4,
  which prove existence of weak solutions of this problem by the Galerkin method, and uniqueness
  by the energy estimate; §7.1.3, Theorem 5, for the time regularity.
* J. Kačur, _Method of Rothe in Evolution Equations_, Teubner-Texte zur Mathematik *80*, Teubner,
  Leipzig, 1985, Chapter 2, for time-dependent coefficients.
* J.-L. Lions, _Équations différentielles opérationnelles et problèmes aux limites_,
  Grundlehren *111*, Springer, 1961, whose representation theorem underlies the abstract
  existence theorem consumed here.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : ℝ → EuclideanSpace ℝ ι → ℝ}
  {t₀ t₁ lam Lam beta gamma : ℝ}

/-- Wherever the energy densities of $`L(t)` are essentially bounded, the energy forms of $`L(t)`
are the values of a single family of bounded operators $`H^1_0(\Omega) \to H^{-1}(\Omega)`. -/
private theorem exists_ae_apply_eq_energyFormH1 {ν : Measure ℝ} (hcoeff : ∀ᵐ t ∂ν,
      MemLp (fun x => energyIntegrand (a t x) (b t x) (c t x)) ⊤ (mu.restrict Omega)) :
    ∃ A : ℝ → W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (W1p0 mu Omega 2),
      ∀ᵐ t ∂ν, ∀ u v : W1p0 mu Omega 2,
        A t u v = energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2) := by
  classical
  refine ⟨fun t => if h : MemLp (fun x => energyIntegrand (a t x) (b t x) (c t x)) ⊤
    (mu.restrict Omega) then energyFormH1L0 h else 0, ?_⟩
  filter_upwards [hcoeff] with t h u v
  simp only [h, ↓reduceDIte, energyFormH1L0_apply]

/-- If the operators $`A(t)` represent the energy forms of $`L(t)` for almost every $`t`, then the
weak form $`u'(t)(v) + a_t(u(t), v) = f(t)(v)` of $`\partial_t u + L(t) u = f` is the operator
equation $`u'(t) + A(t) u(t) = f(t)` for almost every $`t`. -/
theorem ae_add_apply_eq_of_energyFormH1 {ν : Measure ℝ}
    {A : ℝ → W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (W1p0 mu Omega 2)}
    {f u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {u : ℝ → W1p0 mu Omega 2}
    (hA : ∀ᵐ t ∂ν, ∀ u v : W1p0 mu Omega 2,
      A t u v = energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2))
    (heq : ∀ᵐ t ∂ν, ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v) :
    ∀ᵐ t ∂ν, u' t + A t (u t) = f t := by
  filter_upwards [hA, heq] with t hAt heqt
  ext v
  rw [add_apply, hAt, heqt]

section StandingHypotheses

attribute [local instance] W1p0.instStrongDualNormedAddCommGroup W1p0.instStrongDualNormedSpace

variable [DecidableEq ι] (ht : t₀ < t₁)
  (ha : AEStronglyMeasurable (Function.uncurry a)
    ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
  (hb : AEStronglyMeasurable (Function.uncurry b)
    ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
  (hc : AEStronglyMeasurable (Function.uncurry c)
    ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
  (hell : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
    UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
  (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
    ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b t x‖ ≤ beta)
  (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
    ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c t x‖ ≤ gamma)

include ha hb hc hell hb_bound hc_bound

omit ha in
/-- Under the standing hypotheses on the coefficients, the energy densities of $`L(t)` are
essentially bounded for almost every $`t`. Of the principal coefficient only measurability in $`x`
for almost every $`t` is used. -/
theorem ae_memLp_energyIntegrand
    (ha : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), AEStronglyMeasurable (a t) (mu.restrict Omega)) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      MemLp (fun x => energyIntegrand (a t x) (b t x) (c t x)) ⊤ (mu.restrict Omega) := by
  filter_upwards [ha, hb.prodMk_left, hc.prodMk_left, hell, hb_bound, hc_bound]
    with t hat hbt hct hellt hbt' hct'
  exact memLp_energyIntegrand_of_bounds hellt.upper_nonneg hat hbt hct
    (fun _x hx eta xi => hellt.upper_bound hx eta xi) hbt' hct'

omit ha hb hc in
/-- Under the standing hypotheses on the coefficients, the energy forms of $`L(t)` are bounded on
$`H^1_0(\Omega)` by $`\Lambda + |\beta| + |\gamma|` for almost every $`t`. -/
private theorem ae_norm_energyFormH1_le :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ u v : W1p0 mu Omega 2,
      ‖energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2)‖ ≤
        (Lam + |beta| + |gamma|) * (‖u‖ * ‖v‖) := by
  filter_upwards [hell, hb_bound, hc_bound] with t hellt hbt hct u v
  exact hellt.norm_energyFormH1_le
    (fun x hx => (hbt x hx).trans (le_abs_self _))
    (fun x hx => (hct x hx).trans (le_abs_self _)) (u : W1p mu Omega 2) (v : W1p mu Omega 2)

omit ha in
/-- Under the standing hypotheses on the coefficients, the energy forms of $`L(t)` satisfy Gårding's
inequality on $`H^1_0(\Omega)` with the constants $`\lambda/2` and
$`\lambda/2 + |\gamma| + \beta^2/(2\lambda)` for almost every $`t`. Of the principal coefficient
only measurability in $`x` for almost every $`t` is used. -/
theorem ae_garding_energyFormH1
    (ha : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), AEStronglyMeasurable (a t) (mu.restrict Omega)) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      lam / 2 * ‖v‖ ^ 2 - (lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) * ‖W1p0.valueL v‖ ^ 2 ≤
        energyFormH1 (a t) (b t) (c t) (v : W1p mu Omega 2) (v : W1p mu Omega 2) := by
  filter_upwards [ha, hb.prodMk_left, hc.prodMk_left, hell, hb_bound, hc_bound]
    with t hat hbt hct hellt hbt' hct' v
  rw [W1p0.valueL_apply]
  exact hellt.garding_energyFormH1_self_norm_of_norm_le hat hbt hct hbt'
    (fun x hx => (hct' x hx).trans (le_abs_self _)) _

include ht in
/-- Under the standing hypotheses on the coefficients on a nondegenerate interval, the ellipticity
constants satisfy $`0 < \lambda` and $`0 \le \Lambda`, and the energy forms of $`L(t)` are the
values of a single family of bounded operators $`H^1_0(\Omega) \to H^{-1}(\Omega)` for almost every
$`t`. -/
theorem exists_ae_apply_eq_energyFormH1_of_lt :
    0 < lam ∧ 0 ≤ Lam ∧ ∃ A : ℝ → W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (W1p0 mu Omega 2),
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ u v : W1p0 mu Omega 2,
        A t u v = energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2) := by
  have : (ae (volume.restrict (Ioo t₀ t₁))).NeBot := ae_restrict_neBot.2 (by simpa using ht)
  refine ⟨hell.exists.elim fun _ h => h.pos, hell.exists.elim fun _ h => h.upper_nonneg, ?_⟩
  exact exists_ae_apply_eq_energyFormH1 (mu := mu) (Omega := Omega) (a := a) (b := b) (c := c)
    (ae_memLp_energyIntegrand hb hc hell hb_bound hc_bound ha.prodMk_left)

include ht in
/-- *Existence for the parabolic Dirichlet problem.* Let the coefficients $`a, b, c` of
$`L(t) u = -\partial_i(a^{ij}(t, \cdot) \partial_j u) + b^i(t, \cdot) \partial_i u + c(t, \cdot) u`
be jointly a.e. strongly measurable on $`(t_0, t_1) \times \Omega`, and for almost every
$`t \in (t_0, t_1)` let $`a(t, \cdot)` be uniformly elliptic on $`\Omega` with constants
$`\lambda, \Lambda`, $`\|b(t, \cdot)\| \le \beta` and $`\|c(t, \cdot)\| \le \gamma` on $`\Omega`.
Then for every forcing term $`f \in L^2(t_0, t_1; H^{-1}(\Omega))` and initial value
$`u_0 \in L^2(\Omega)` there is $`u \in L^2(t_0, t_1; H^1_0(\Omega))` with

$`\int_{t_0}^{t_1} (a_t(u(t), \varphi(t)) - \langle u(t), \partial_t\varphi(t)\rangle_{L^2(\Omega)})\, dt = \int_{t_0}^{t_1} f(t)(\varphi(t))\, dt + \langle u_0, \varphi(t_0)\rangle_{L^2(\Omega)}`

for every $`C^1` curve $`\varphi` in $`H^1_0(\Omega)` with $`\varphi(t_1) = 0`. This is the
variational form of $`\partial_t u + L(t) u = f` in $`(t_0, t_1) \times \Omega`, $`u = 0` on
$`(t_0, t_1) \times \partial\Omega`, $`u(t_0) = u_0`. No sign condition on {lean}`c` and no
regularity or boundedness of $`\Omega` is assumed. -/
theorem exists_memLp_forall_setIntegral_energyFormH1_eq_add_inner
    {f : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} (hf : MemLp f 2 (volume.restrict (Ioo t₀ t₁)))
    (u₀ : Lp ℝ 2 (mu.restrict Omega)) :
    ∃ u : ℝ → W1p0 mu Omega 2, MemLp u 2 (volume.restrict (Ioo t₀ t₁)) ∧
      ∀ φ : ℝ → W1p0 mu Omega 2, ContDiff ℝ 1 φ → φ t₁ = 0 →
        ∫ t in Ioo t₀ t₁, (energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2)
            (φ t : W1p mu Omega 2) -
          ⟪W1p0.valueL (u t), W1p0.valueL (deriv φ t)⟫_ℝ) =
        (∫ t in Ioo t₀ t₁, f t (φ t)) + ⟪u₀, W1p0.valueL (φ t₀)⟫_ℝ := by
  -- The energy form of `L(t)`, as a bounded operator `H¹₀(Ω) → H⁻¹(Ω)` for almost every `t`.
  -- `have` then `obtain`: destructuring the application directly times out in elaboration.
  have hA := exists_ae_apply_eq_energyFormH1_of_lt ht ha hb hc hell hb_bound hc_bound
  obtain ⟨hlam, -, A, hA_apply⟩ := hA
  -- `by exact` postpones Gårding's inequality until the other arguments have fixed `B`, `α`
  -- and `ι`; elaborated eagerly as a plain term, it times out in unification.
  exact exists_memLp_forall_setIntegral_eq_add_inner_of_ae_eq W1p0.valueL ht.le hA_apply
    (fun u v => aestronglyMeasurable_energyFormH1 ha hb hc _ _)
    (ae_norm_energyFormH1_le (mu := mu) hell hb_bound hc_bound)
    (half_pos hlam) (by exact ae_garding_energyFormH1 hb hc hell hb_bound hc_bound ha.prodMk_left)
    hf u₀

include ht in
/-- *Weak solutions of the parabolic Dirichlet problem.* Under the hypotheses of
{name}`TauCeti.PDE.exists_memLp_forall_setIntegral_energyFormH1_eq_add_inner`, for every forcing
term $`f \in L^2(t_0, t_1; H^{-1}(\Omega))` and initial value $`u_0 \in L^2(\Omega)` there is a weak
solution of $`\partial_t u + L(t) u = f` in $`(t_0, t_1) \times \Omega`, $`u = 0` on
$`(t_0, t_1) \times \partial\Omega`, $`u(t_0) = u_0`: a function
$`u \in L^2(t_0, t_1; H^1_0(\Omega))` whose image in $`H^{-1}(\Omega)` has a weak time derivative
$`u' \in L^2(t_0, t_1; H^{-1}(\Omega))` with

$`u'(t)(v) + a_t(u(t), v) = f(t)(v)` for all $`v \in H^1_0(\Omega)`, for almost every $`t`,

and such that $`t \mapsto u(t) \in L^2(\Omega)` has a representative $`w` continuous on
$`[t_0, t_1]` with $`w(t_0) = u_0`. By
{forward}`TauCeti.PDE.ae_eq_of_hasWeakLineDerivOn_gelfandDual_energyFormH1` this weak solution is
unique. -/
theorem exists_hasWeakLineDerivOn_gelfandDual_energyFormH1
    {f : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} (hf : MemLp f 2 (volume.restrict (Ioo t₀ t₁)))
    (u₀ : Lp ℝ 2 (mu.restrict Omega)) :
    ∃ u : ℝ → W1p0 mu Omega 2, ∃ u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2),
      ∃ w : ℝ → Lp ℝ 2 (mu.restrict Omega),
      MemLp u 2 (volume.restrict (Ioo t₀ t₁)) ∧ MemLp u' 2 (volume.restrict (Ioo t₀ t₁)) ∧
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
        (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
          (W1p0.valueL (u t))) u' 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
          f t v) ∧
      ContinuousOn w (Icc t₀ t₁) ∧
      (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w ∧ w t₀ = u₀ := by
  -- `have` then `obtain`: destructuring the application directly times out in elaboration.
  have hA := exists_ae_apply_eq_energyFormH1_of_lt ht ha hb hc hell hb_bound hc_bound
  obtain ⟨hlam, -, A, hA_apply⟩ := hA
  -- With `2 ≠ ∞` registered, instance search finds that `H¹₀(Ω)` is separable, as a subspace
  -- of a second-countable `L²` space; this makes `t ↦ A(t) u(t)` strongly measurable.
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact exists_hasWeakLineDerivOn_gelfandDual_of_ae_eq W1p0.denseRange_valueL_two ht.le hA_apply
    (fun u v => aestronglyMeasurable_energyFormH1 ha hb hc _ _)
    (ae_norm_energyFormH1_le (mu := mu) hell hb_bound hc_bound)
    (half_pos hlam)
    (ae_garding_energyFormH1 hb hc hell hb_bound hc_bound ha.prodMk_left) hf u₀

include ht in
/-- Under the standing hypotheses on the coefficients on a nondegenerate interval, the energy forms
of $`L(t)` are represented by operators $`A(t)` satisfying the hypotheses of the abstract theorems
on $`u' + A(t) u = f`, such as the uniqueness theorems
{name}`TauCeti.HasWeakLineDerivOn.eqOn_of_gelfandDual` and
{name}`TauCeti.HasWeakLineDerivOn.ae_eq_of_gelfandDual`: $`t \mapsto A(t) u v` is a.e. strongly
measurable for all $`u, v`, and for almost every $`t`, $`\|A(t)\| \le \Lambda + |\beta| + |\gamma|`
and Gårding's inequality holds with the constants $`\lambda/2 > 0` and
$`\lambda/2 + |\gamma| + \beta^2/(2\lambda) \ge 0`. A weak solution satisfies $`u' + A(t) u = f` by
{name}`TauCeti.PDE.ae_add_apply_eq_of_energyFormH1`. -/
theorem exists_garding_energyFormH1_of_lt :
    ∃ A : ℝ → W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (W1p0 mu Omega 2),
      0 < lam / 2 ∧ 0 ≤ lam / 2 + |gamma| + beta ^ 2 / (2 * lam) ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ u v : W1p0 mu Omega 2,
        A t u v = energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2)) ∧
      (∀ u v : W1p0 mu Omega 2,
        AEStronglyMeasurable (fun t ↦ A t u v) (volume.restrict (Ioo t₀ t₁))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ‖A t‖ ≤ Lam + |beta| + |gamma|) ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        lam / 2 * ‖v‖ ^ 2 - (lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) * ‖W1p0.valueL v‖ ^ 2 ≤
          A t v v) := by
  -- `have` then `obtain`: destructuring the application directly times out in elaboration.
  have hA := exists_ae_apply_eq_energyFormH1_of_lt ht ha hb hc hell hb_bound hc_bound
  obtain ⟨hlam, hLam, A, hA_apply⟩ := hA
  refine ⟨A, half_pos hlam, by positivity, hA_apply, fun u v ↦ ?_, ?_, ?_⟩
  · exact (aestronglyMeasurable_energyFormH1 ha hb hc _ _).congr
      (by filter_upwards [hA_apply] with t hAt using (hAt u v).symm)
  · filter_upwards [hA_apply, ae_norm_energyFormH1_le (mu := mu) hell hb_bound hc_bound]
      with t hAt hbd
    refine (A t).opNorm_le_bound₂ (add_nonneg (add_nonneg hLam (abs_nonneg _)) (abs_nonneg _))
      fun u v ↦ ?_
    rw [hAt, mul_assoc]
    exact hbd u v
  · filter_upwards [hA_apply, ae_garding_energyFormH1 hb hc hell hb_bound hc_bound ha.prodMk_left]
      with t hAt hGt v
    rw [hAt]
    exact hGt v

/-- *The forcing of a weak solution is square integrable.* Under the hypotheses on the
coefficients of {name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, let
$`u \in L^2(t_0, t_1; H^1_0(\Omega))` and $`u' \in L^2(t_0, t_1; H^{-1}(\Omega))` satisfy

$`u'(t)(v) + a_t(u(t), v) = f(t)(v)` for every $`v \in H^1_0(\Omega)`, for almost every $`t`,

where $`a_t` is the energy form of $`L(t)`. Then $`f \in L^2(t_0, t_1; H^{-1}(\Omega))`:
$`f = u' + A u` with $`A(t)` the operators of {name}`TauCeti.PDE.exists_garding_energyFormH1_of_lt`,
and $`t \mapsto A(t) u(t)` is strongly measurable because $`H^{-1}(\Omega)` is separable. -/
theorem memLp_of_ae_add_energyFormH1_eq {f u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {u : ℝ → W1p0 mu Omega 2} (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v) :
    MemLp f 2 (volume.restrict (Ioo t₀ t₁)) := by
  rcases le_or_gt t₁ t₀ with h | ht
  · simp [Ioo_eq_empty_of_le h]
  -- `have` then `obtain`: destructuring the application directly times out in elaboration.
  have hA := exists_garding_energyFormH1_of_lt ht ha hb hc hell hb_bound hc_bound
  obtain ⟨A, hα, -, hA_apply, hmeas, hΛ, hG⟩ := hA
  -- Gårding's inequality makes `H¹₀(Ω)` isomorphic to a Hilbert space, so its dual is separable.
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨B, hB⟩ := exists_isCoercive_of_ae_garding ht hα hG
  have := IsCoercive.separableSpace_strongDual hB
  have hAu : MemLp (fun t ↦ A t (u t)) 2 (volume.restrict (Ioo t₀ t₁)) :=
    hu.clm_apply_of_forall_aestronglyMeasurable hmeas hΛ
  exact (hu'.add hAu).ae_eq (ae_add_apply_eq_of_energyFormH1 hA_apply heq)

/-- *Uniqueness for the parabolic Dirichlet problem, at every time.* Under the hypotheses on the
coefficients of {name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, two weak
solutions of $`\partial_t u + L(t) u = f`, $`u = 0` on $`(t_0, t_1) \times \partial\Omega`, whose
continuous $`L^2(\Omega)`-valued representatives agree at {lean}`t₀` have the same continuous
representative on all of $`[t_0, t_1]`. No sign condition on {lean}`c` is needed. -/
theorem eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
    {f : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {u₁ u₂ : ℝ → W1p0 mu Omega 2}
    {u₁' u₂' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w₁ w₂ : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u₁' t v + energyFormH1 (a t) (b t) (c t) (u₁ t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u₂' t v + energyFormH1 (a t) (b t) (c t) (u₂ t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v)
    (hw₁ : ContinuousOn w₁ (Icc t₀ t₁))
    (hae₁ : (fun t => W1p0.valueL (u₁ t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc t₀ t₁))
    (hae₂ : (fun t => W1p0.valueL (u₂ t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w₂)
    (h₀ : w₁ t₀ = w₂ t₀) :
    EqOn w₁ w₂ (Icc t₀ t₁) := by
  rcases le_or_gt t₁ t₀ with h | ht
  · intro t hst
    rw [le_antisymm (hst.2.trans h) hst.1, h₀]
  obtain ⟨A, hα, hβ, hA_apply, -, -, hA⟩ :=
    exists_garding_energyFormH1_of_lt ht ha hb hc hell hb_bound hc_bound
  have hA₁ := ae_add_apply_eq_of_energyFormH1 hA_apply heq₁
  have hA₂ := ae_add_apply_eq_of_energyFormH1 hA_apply heq₂
  exact HasWeakLineDerivOn.eqOn_of_gelfandDual h₁ h₂ hu₁ hu₁' hu₂ hu₂' hα hβ hA hA₁ hA₂ hw₁ hae₁
    hw₂ hae₂ h₀

/-- *Uniqueness for the parabolic Dirichlet problem.* Under the hypotheses on the coefficients of
{name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, two weak solutions of
$`\partial_t u + L(t) u = f`, $`u = 0` on $`(t_0, t_1) \times \partial\Omega`, whose continuous
$`L^2(\Omega)`-valued representatives agree at {lean}`t₀` agree as elements of $`H^1_0(\Omega)` for
almost every $`t \in (t_0, t_1)`. No sign condition on {lean}`c` is needed. -/
theorem ae_eq_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
    {f : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {u₁ u₂ : ℝ → W1p0 mu Omega 2}
    {u₁' u₂' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w₁ w₂ : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u₁' t v + energyFormH1 (a t) (b t) (c t) (u₁ t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u₂' t v + energyFormH1 (a t) (b t) (c t) (u₂ t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v)
    (hw₁ : ContinuousOn w₁ (Icc t₀ t₁))
    (hae₁ : (fun t => W1p0.valueL (u₁ t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc t₀ t₁))
    (hae₂ : (fun t => W1p0.valueL (u₂ t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w₂)
    (h₀ : w₁ t₀ = w₂ t₀) :
    u₁ =ᵐ[volume.restrict (Ioo t₀ t₁)] u₂ := by
  rcases le_or_gt t₁ t₀ with h | ht
  · simp [Ioo_eq_empty_of_le h, Filter.EventuallyEq]
  obtain ⟨A, hα, hβ, hA_apply, -, -, hA⟩ :=
    exists_garding_energyFormH1_of_lt ht ha hb hc hell hb_bound hc_bound
  have hA₁ := ae_add_apply_eq_of_energyFormH1 hA_apply heq₁
  have hA₂ := ae_add_apply_eq_of_energyFormH1 hA_apply heq₂
  exact HasWeakLineDerivOn.ae_eq_of_gelfandDual h₁ h₂ hu₁ hu₁' hu₂ hu₂' hα hβ hA hA₁ hA₂ hw₁ hae₁
    hw₂ hae₂ h₀

end StandingHypotheses

/-- *The energy identity for the parabolic Dirichlet problem.* Let {lean}`u` be a weak solution of
$`\partial_t u + L(t) u = f` in $`(t_0, t_1) \times \Omega`, $`u = 0` on
$`(t_0, t_1) \times \partial\Omega`, in the sense of
{name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, with forcing
$`f \in L^2(t_0, t_1; H^{-1}(\Omega))`, and let {lean}`w` be its continuous $`L^2(\Omega)`-valued
representative. Then for all $`s, t \in [t_0, t_1]`,

$`\|w(t)\|^2 + 2 \int_s^t a_r(u(r), u(r))\, dr = \|w(s)\|^2 + 2 \int_s^t f(r)(u(r))\, dr`,

where $`a_r` is the energy form of $`L(r)`. No hypothesis on the coefficients is needed beyond the
equation itself. This is the abstract energy identity
{name}`TauCeti.HasWeakLineDerivOn.norm_sq_add_two_mul_integral_eq_of_gelfandDual` for the equation
tested with $`u(r)`. -/
theorem norm_sq_add_two_mul_integral_energyFormH1_eq_of_hasWeakLineDerivOn_gelfandDual
    {f : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {u : ℝ → W1p0 mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (hd : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hf : MemLp f 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    {s t : ℝ} (hs : s ∈ Icc t₀ t₁) (ht : t ∈ Icc t₀ t₁) :
    ‖w t‖ ^ 2 + 2 * ∫ r in s..t,
        energyFormH1 (a r) (b r) (c r) (u r : W1p mu Omega 2) (u r : W1p mu Omega 2) =
      ‖w s‖ ^ 2 + 2 * ∫ r in s..t, f r (u r) := by
  refine hd.norm_sq_add_two_mul_integral_eq_of_gelfandDual hu hu' (hf.integrable_apply hu) ?_ hw
    hae hs ht
  -- Testing the equation with `u(r)` itself.
  filter_upwards [heq] with r hr using hr (u r)

/-- *The energy identity for the unforced parabolic Dirichlet problem.* Every weak solution of
$`\partial_t u + L(t) u = 0` in $`(t_0, t_1) \times \Omega`, $`u = 0` on
$`(t_0, t_1) \times \partial\Omega`, with continuous $`L^2(\Omega)`-valued representative {lean}`w`,
satisfies $`\|w(t)\|^2 + 2 \int_s^t a_r(u(r), u(r))\, dr = \|w(s)\|^2` for all
$`s, t \in [t_0, t_1]`. This is
{name}`TauCeti.PDE.norm_sq_add_two_mul_integral_energyFormH1_eq_of_hasWeakLineDerivOn_gelfandDual`
with $`f = 0`. -/
theorem norm_sq_add_two_mul_integral_energyFormH1_eq_norm_sq_of_hasWeakLineDerivOn_gelfandDual
    {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (hd : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) = 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    {s t : ℝ} (hs : s ∈ Icc t₀ t₁) (ht : t ∈ Icc t₀ t₁) :
    ‖w t‖ ^ 2 + 2 * ∫ r in s..t,
        energyFormH1 (a r) (b r) (c r) (u r : W1p mu Omega 2) (u r : W1p mu Omega 2) =
      ‖w s‖ ^ 2 := by
  have h := norm_sq_add_two_mul_integral_energyFormH1_eq_of_hasWeakLineDerivOn_gelfandDual
    (a := a) (b := b) (c := c) (f := fun _ => 0) hd hu hu'
    (memLp_const (0 : StrongDual ℝ (W1p0 mu Omega 2))) heq hw hae hs ht
  simpa using h

/-! ### Time regularity for time-independent symmetric principal coefficients -/

section TimeRegularity

variable {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

/-- Gårding's inequality for the symmetric part $`-\partial_i(a^{ij} \partial_j \cdot) + \lambda/2`:
$`\lambda/2 \|v\|^2_{H^1} \le \int \langle a \nabla v, \nabla v\rangle + \lambda/2 \|v\|^2_{L^2}` on
$`H^1_0(\Omega)`. -/
private theorem le_energyFormH1_add_inner [DecidableEq ι]
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (v : W1p0 mu Omega 2) :
    lam / 2 * ‖v‖ ^ 2 ≤ energyFormH1 a 0 0 (v : W1p mu Omega 2) (v : W1p mu Omega 2) +
      lam / 2 * ⟪W1p0.valueL v, W1p0.valueL v⟫_ℝ := by
  have hG := hell.garding_energyFormH1_self ha aestronglyMeasurable_const
    aestronglyMeasurable_const (b := 0) (c := 0) (beta := 0) (gamma := 0)
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => le_rfl) (v : W1p mu Omega 2)
  have hn := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (v : W1p mu Omega 2)
  have hi : ⟪W1p0.valueL v, W1p0.valueL v⟫_ℝ = ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, W1p0.valueL_apply]
  simp only [zero_pow two_ne_zero, zero_div, zero_mul, sub_zero] at hG
  rw [← Submodule.norm_coe v, hn, hi]
  linarith

/-- For a measurable principal coefficient, uniformly elliptic on $`\Omega` and symmetric almost
everywhere, the shifted principal part $`A_0 = -\partial_i(a^{ij} \partial_j \cdot) + \lambda/2` is
a bounded operator $`H^1_0(\Omega) \to H^{-1}(\Omega)` that is symmetric and coercive with constant
$`\lambda/2`. -/
private theorem exists_principal_symm_coercive [DecidableEq ι]
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hsymm : ∀ᵐ x ∂mu.restrict Omega, (a x).IsSymm) :
    ∃ A₀ : W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (W1p0 mu Omega 2),
      (∀ v w : W1p0 mu Omega 2, A₀ v w = energyFormH1 a 0 0 (v : W1p mu Omega 2)
        (w : W1p mu Omega 2) + lam / 2 * ⟪W1p0.valueL v, W1p0.valueL w⟫_ℝ) ∧
      (∀ v w : W1p0 mu Omega 2, A₀ v w = A₀ w v) ∧
      ∀ v : W1p0 mu Omega 2, lam / 2 * ‖v‖ ^ 2 ≤ A₀ v v := by
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (W1p0 mu Omega 2),
      ∀ v w : W1p0 mu Omega 2, A₀ v w = energyFormH1 a 0 0 (v : W1p mu Omega 2)
        (w : W1p mu Omega 2) + lam / 2 * ⟪W1p0.valueL v, W1p0.valueL w⟫_ℝ :=
    ⟨(lam / 2) • ((W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual ∘L
      W1p0.valueL) + energyFormH1L0 (hell.memLp_energyIntegrand_zero_zero ha), fun v w => by
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.gelfandDual_apply, energyFormH1L0_apply, smul_eq_mul, Pi.zero_def]
        ring⟩
  refine ⟨A₀, hA₀, fun v w => ?_, fun v => (le_energyFormH1_add_inner ha hell v).trans_eq
    (hA₀ v v).symm⟩
  exact (hA₀ v w).trans <| (congrArg₂ (· + ·)
    (energyFormH1_comm_of_isSymm_ae (c := 0) hsymm (v : W1p mu Omega 2) (w : W1p mu Omega 2))
    (congrArg (lam / 2 * ·) (real_inner_comm _ _))).trans (hA₀ w v).symm

/-- On $`H^1_0(\Omega)`, pointwise bounded measurable lower-order coefficients contribute the $`L^2`
pairing of {name}`TauCeti.PDE.lowerOrderL`, restricted to $`H^1_0(\Omega)`, with the value. -/
private theorem exists_energyFormH1_eq_principal_add_inner
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) :
    ∃ M : W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega), ∀ v w : W1p0 mu Omega 2,
      energyFormH1 a b c (v : W1p mu Omega 2) (w : W1p mu Omega 2) =
        energyFormH1 a 0 0 (v : W1p mu Omega 2) (w : W1p mu Omega 2) +
          ⟪M v, W1p0.valueL w⟫_ℝ := by
  have hbm : MemLp b ⊤ (mu.restrict Omega) := memLp_top_of_bound hb beta
    (ae_restrict_of_forall_mem Omega.isOpen.measurableSet hb_bound)
  have hcm : MemLp c ⊤ (mu.restrict Omega) := memLp_top_of_bound hc gamma
    (ae_restrict_of_forall_mem Omega.isOpen.measurableSet hc_bound)
  exact ⟨(lowerOrderL hbm hcm).comp (w1p0Submodule mu Omega 2).toSubmodule.subtypeL,
    fun v w => energyFormH1_eq_principal_add_inner_lowerOrderL ha hbm hcm _ w⟩

/-- *Time regularity for the parabolic Dirichlet problem* (Evans, §7.1.3, Theorem 5). Let the
coefficients of $`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` be independent of
time, with {lean}`a` uniformly elliptic on $`\Omega` and symmetric almost everywhere, and {lean}`b`,
{lean}`c` bounded and measurable. Let {lean}`u` be a weak solution of $`\partial_t u + L u = F` in
$`(t_0, t_1) \times \Omega`, $`u = 0` on $`(t_0, t_1) \times \partial\Omega`, with forcing
$`F \in L^2(t_0, t_1; L^2(\Omega))`, whose continuous $`L^2(\Omega)`-valued representative starts at
$`u_0 \in H^1_0(\Omega)`. Then $`\partial_t u \in L^2(t_0, t_1; L^2(\Omega))`: the
$`L^2(\Omega)`-valued map $`t \mapsto u(t)` has a weak time derivative
$`d \in L^2(t_0, t_1; L^2(\Omega))`, which represents {lean}`u'` through the $`L^2(\Omega)` pairing,
and {lean}`u` has a representative continuous on $`[t_0, t_1]` with values in $`H^1_0(\Omega)` that
starts at {lean}`u₀`; in particular $`u \in L^\infty(t_0, t_1; H^1_0(\Omega))`. No regularity of
$`\partial\Omega`, no continuity of {lean}`a`, no boundedness of $`\Omega` and no sign condition on
{lean}`c` is needed. -/
theorem exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm [DecidableEq ι]
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hsymm : ∀ᵐ x ∂mu.restrict Omega, (a x).IsSymm)
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 a b c (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀) :
    ∃ d : ℝ → Lp ℝ 2 (mu.restrict Omega), MemLp d 2 (volume.restrict (Ioo t₀ t₁)) ∧
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ (fun t => W1p0.valueL (u t)) d 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        u' t v = ⟪d t, W1p0.valueL v⟫_ℝ) ∧
      ∃ v : ℝ → W1p0 mu Omega 2, ContinuousOn v (Icc t₀ t₁) ∧
        u =ᵐ[volume.restrict (Ioo t₀ t₁)] v ∧ v t₀ = u₀ := by
  have hlam : 0 < lam := hell.pos
  have hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega) :=
    hell.memLp_energyIntegrand_zero_zero ha
  -- The symmetric coercive part `A₀ = -div(a ∇ ·) + λ/2`; the rest goes into the forcing.
  obtain ⟨A₀, hA₀, hsymm₀, hcoer⟩ := exists_principal_symm_coercive ha hell hsymm
  -- The lower-order terms, moved into the `L²` forcing `g = F - (⟪b, ∇u⟫ + c u) + (λ/2) u`.
  obtain ⟨M, hM⟩ := exists_energyFormH1_eq_principal_add_inner hcoeff hb hc hb_bound hc_bound
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hg : MemLp (fun t => F t - M (u t) + (lam / 2) • W1p0.valueL (u t)) 2
      (volume.restrict (Ioo t₀ t₁)) :=
    (hF.sub (M.comp_memLp' hu)).add
      (((W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).comp_memLp' hu).const_smul (lam / 2))
  -- The equation for the symmetric part, with the lower-order terms in the forcing.
  have heq₀ : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), u' t + A₀ (u t) =
      (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (F t - M (u t) + (lam / 2) • W1p0.valueL (u t)) := by
    filter_upwards [heq] with t ht
    ext v
    simp only [add_apply, ContinuousLinearMap.gelfandDual_apply, inner_add_left, inner_sub_left,
      real_inner_smul_left, hA₀]
    linarith [ht v, hM (u t) v]
  obtain ⟨d, v, hd, hdd, hu'd, hv, huv, hv₀, -⟩ :=
    HasWeakLineDerivOn.exists_memLp_hasWeakLineDerivOn_of_gelfandDual_of_symm (β := 0)
      (W1p0.valueL_injective (mu := mu) (Omega := Omega) (p := 2)) hsymm₀ (half_pos hlam)
      (fun v ↦ by simpa using hcoer v) hg h hu hu' heq₀ hw hae h₀
  refine ⟨d, hd, hdd, ?_, v, hv, huv, hv₀⟩
  filter_upwards [hu'd] with t ht φ
  exact (DFunLike.congr_fun ht φ).trans (ContinuousLinearMap.gelfandDual_apply _ _ _)

end TimeRegularity

/-! ### Time regularity for time-dependent symmetric principal coefficients -/

section TimeDependent

open scoped Matrix

attribute [local instance] W1p0.instStrongDualNormedAddCommGroup W1p0.instStrongDualNormedSpace

/-- With drift and mass jointly measurable in $`(t, x)` and bounded by $`\beta` and $`\gamma`, the
lower-order parts of the energy forms of $`L(t)` are, for almost every $`t`, the $`L^2(\Omega)`
pairings with the value of a single family of bounded operators
$`M(t) : H^1_0(\Omega) \to L^2(\Omega)` of norm at most $`|\beta| + |\gamma|`, and
$`t \mapsto M(t) u(t)` is square integrable whenever {lean}`u` is. -/
private theorem exists_lowerOrder_memLp_apply {ν : Measure ℝ}
    (ha : ∀ᵐ t ∂ν, MemLp (fun x => energyIntegrand (a t x) 0 0) ⊤ (mu.restrict Omega))
    (hb : AEStronglyMeasurable (Function.uncurry b) (ν.prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c) (ν.prod (mu.restrict Omega)))
    (hb_bound : ∀ᵐ t ∂ν, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b t x‖ ≤ beta)
    (hc_bound : ∀ᵐ t ∂ν, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c t x‖ ≤ gamma)
    {u : ℝ → W1p0 mu Omega 2} (hu : MemLp u 2 ν) :
    ∃ M : ℝ → W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega),
      (∀ᵐ t ∂ν, ∀ v w : W1p0 mu Omega 2,
        energyFormH1 (a t) (b t) (c t) (v : W1p mu Omega 2) (w : W1p mu Omega 2) =
          energyFormH1 (a t) 0 0 (v : W1p mu Omega 2) (w : W1p mu Omega 2) +
            ⟪M t v, W1p0.valueL w⟫_ℝ) ∧
      (∀ᵐ t ∂ν, ‖M t‖ ≤ |beta| + |gamma|) ∧ MemLp (fun t => M t (u t)) 2 ν := by
  classical
  have hΩ := Omega.isOpen.measurableSet
  -- For almost every `t`, the drift and the mass are essentially bounded on `Ω`.
  have hbc : ∀ᵐ t ∂ν, MemLp (b t) ⊤ (mu.restrict Omega) ∧ MemLp (c t) ⊤ (mu.restrict Omega) := by
    filter_upwards [hb.prodMk_left, hc.prodMk_left, hb_bound, hc_bound] with t hbt hct hbt' hct'
    exact ⟨memLp_top_of_bound hbt beta (ae_restrict_of_forall_mem hΩ hbt'),
      memLp_top_of_bound hct gamma (ae_restrict_of_forall_mem hΩ hct')⟩
  set M : ℝ → W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega) := fun t =>
    if h : MemLp (b t) ⊤ (mu.restrict Omega) ∧ MemLp (c t) ⊤ (mu.restrict Omega) then
      (lowerOrderL h.1 h.2).comp (w1p0Submodule mu Omega 2).toSubmodule.subtypeL
    else 0 with hM
  -- The operators are bounded uniformly in time.
  set Λ := |beta| + |gamma|
  have hMΛ : ∀ᵐ t ∂ν, ‖M t‖ ≤ Λ := by
    filter_upwards [hbc, hb_bound, hc_bound] with t h hbt hct
    simp only [hM, h]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le _)).trans ?_
    exact norm_lowerOrderL_le h.1 h.2 (ae_restrict_of_forall_mem hΩ hbt)
      (ae_restrict_of_forall_mem hΩ hct)
  refine ⟨M, ?_, hMΛ, ?_⟩
  · filter_upwards [ha, hbc] with t hat h v w
    simp only [hM, h]
    exact energyFormH1_eq_principal_add_inner_lowerOrderL hat h.1 h.2 _ w
  -- Measurability in time: `t ↦ ⟪M(t) v, y⟫` is the integral over `Ω` of a function jointly
  -- measurable in `(t, x)`, and Pettis' theorem passes to `t ↦ M(t) u(t)`.
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hB : MemLp (fun t => (innerSL ℝ).comp (M t) (u t)) 2 ν := by
    refine hu.clm_apply_of_forall_aestronglyMeasurable (Λ := Λ) (fun v y => ?_) ?_
    · have hint := (((hb.inner (Lp.aestronglyMeasurable
          (W1p.gradient (v : W1p mu Omega 2))).comp_snd).add
        (hc.mul (Lp.aestronglyMeasurable (W1p.value (v : W1p mu Omega 2))).comp_snd)).mul
          (Lp.aestronglyMeasurable y).comp_snd).integral_prod_right'
      refine hint.congr ?_
      filter_upwards [hbc] with t h
      simp only [hM, h, and_self, ↓reduceDIte, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, innerSL_apply_apply, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [lowerOrderL_apply_ae h.1 h.2 (v : W1p mu Omega 2)] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]
      simp only [Pi.mul_apply, Pi.add_apply, Function.uncurry_apply_pair]
      ring
    · filter_upwards [hMΛ] with t ht
      refine ContinuousLinearMap.opNorm_le_bound _ ((M t).opNorm_nonneg.trans ht) fun v => ?_
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_norm]
      exact ((M t).le_opNorm v).trans (by gcongr)
  refine hu.of_le_mul (c := Λ) ((aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)).2 fun y => ?_) ?_
  · refine (hB.aestronglyMeasurable.apply_continuousLinearMap y).congr (ae_of_all _ fun t => ?_)
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
  · exact hMΛ.mono fun t ht => ((M t).le_opNorm (u t)).trans (by gcongr)

/-- For a principal coefficient that is, at every $`t \in [t_0, t_1]`, measurable, uniformly
elliptic and symmetric, and that is Lipschitz in time with constant {lean}`L`, the symmetric
coercive parts $`A(t) = -\partial_i(a^{ij}(t, \cdot) \partial_j \cdot) + \lambda/2` of the energy
forms are bounded operators $`H^1_0(\Omega) \to H^{-1}(\Omega)` that are symmetric, coercive with
constant $`\lambda/2` and Lipschitz in time with constant {lean}`max L 0`. -/
private theorem exists_principal_symm_coercive_lipschitz [DecidableEq ι] {L : ℝ}
    (ha : ∀ t ∈ Icc t₀ t₁, AEStronglyMeasurable (a t) (mu.restrict Omega))
    (hell : ∀ t ∈ Icc t₀ t₁, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hsymm : ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega, (a t x).IsSymm)
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖) :
    ∃ A : ℝ → W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (W1p0 mu Omega 2),
      (∀ t ∈ Icc t₀ t₁, ∀ v w : W1p0 mu Omega 2, A t v w = energyFormH1 (a t) 0 0
        (v : W1p mu Omega 2) (w : W1p mu Omega 2) + lam / 2 * ⟪W1p0.valueL v, W1p0.valueL w⟫_ℝ) ∧
      (∀ t ∈ Icc t₀ t₁, ∀ v w : W1p0 mu Omega 2, A t v w = A t w v) ∧
      (∀ t ∈ Icc t₀ t₁, ∀ v : W1p0 mu Omega 2, lam / 2 * ‖v‖ ^ 2 ≤ A t v v) ∧
      ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ‖A t - A s‖ ≤ max L 0 * |t - s| := by
  have hcoeff (t : ℝ) (ht : t ∈ Icc t₀ t₁) := (hell t ht).memLp_energyIntegrand_zero_zero (ha t ht)
  -- At each `t ∈ [t₀, t₁]`, `A(t)` is the symmetric coercive part of the time-independent case.
  have hex (t : ℝ) : ∃ A₀ : W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (W1p0 mu Omega 2), t ∈ Icc t₀ t₁ →
      (∀ v w : W1p0 mu Omega 2, A₀ v w = energyFormH1 (a t) 0 0 (v : W1p mu Omega 2)
        (w : W1p mu Omega 2) + lam / 2 * ⟪W1p0.valueL v, W1p0.valueL w⟫_ℝ) ∧
      (∀ v w : W1p0 mu Omega 2, A₀ v w = A₀ w v) ∧
      ∀ v : W1p0 mu Omega 2, lam / 2 * ‖v‖ ^ 2 ≤ A₀ v v := by
    by_cases ht : t ∈ Icc t₀ t₁
    · exact (exists_principal_symm_coercive (ha t ht) (hell t ht) (hsymm t ht)).imp
        fun _ h _ => h
    · exact ⟨0, fun h => absurd h ht⟩
  choose A hA using hex
  refine ⟨A, fun t ht => (hA t ht).1, fun t ht => (hA t ht).2.1, fun t ht => (hA t ht).2.2,
    fun s hs t ht => ?_⟩
  -- The difference `A(t) - A(s)` is the energy form of `a(t, ·) - a(s, ·)`.
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v v' => ?_
  rw [sub_apply, sub_apply, (hA t ht).1 v v', (hA s hs).1 v v', add_sub_add_right_eq_sub,
    Real.norm_eq_abs, ← Submodule.norm_coe v, ← Submodule.norm_coe v']
  have hL : L * |t - s| ≤ max L 0 * |t - s| :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have := abs_energyFormH1_sub_energyFormH1_le (hcoeff t ht) (hcoeff s hs)
    (by positivity : 0 ≤ max L 0 * |t - s|) (b := 0) (b' := 0) (c := 0) (c' := 0)
    (beta := 0) (gamma := 0) ?_ (ae_of_all _ fun _ => by simp) (ae_of_all _ fun _ => by simp)
    (v : W1p mu Omega 2) (v' : W1p mu Omega 2)
  · simpa using this
  · filter_upwards [hLip s hs t ht] with x hx η ξ
    exact (hx η ξ).trans (by gcongr)

/-- The energy of the shifted principal part,
$`\int \langle a \nabla v, \nabla v\rangle + (\lambda/2) \|v\|^2_{L^2}`, is at most
$`(\Lambda + \lambda/2) \|v\|^2_{H^1}` on $`H^1_0(\Omega)`. -/
private theorem energyFormH1_add_inner_le [DecidableEq ι] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (v : W1p0 mu Omega 2) :
    energyFormH1 a 0 0 (v : W1p mu Omega 2) (v : W1p mu Omega 2) +
        lam / 2 * ⟪W1p0.valueL v, W1p0.valueL v⟫_ℝ ≤ (Lam + lam / 2) * ‖v‖ ^ 2 := by
  have h1 := (Real.le_norm_self _).trans (hell.norm_energyFormH1_le (b := 0) (c := 0)
    (beta := 0) (gamma := 0) (fun _ _ => by simp) (fun _ _ => by simp) (v : W1p mu Omega 2)
    (v : W1p mu Omega 2))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (W1p0.norm_valueL_apply_le v) 2
  rw [real_inner_self_eq_norm_sq]
  rw [Submodule.norm_coe, add_zero, add_zero] at h1
  nlinarith [hell.pos]

/-- The energy estimate for a weak solution {lean}`u` of the parabolic Dirichlet problem
$`\partial_t u + L(t) u = F`, $`u(t_0) = u_0`, with forcing $`F \in L^2(t_0, t_1; L^2(\Omega))`:
$`\int \|u\|^2_{H^1} \le (\lambda/2)^{-1} e^{2\kappa (t_1 - t_0)} (\|u_0\|^2_{H^1} + (\lambda/2)^{-1} \int \|F\|^2_{L^2})`,
where $`\kappa = \lambda/2 + |\gamma| + \beta^2/(2\lambda)` is the shift in Gårding's inequality.
The principal coefficient $`a(t, \cdot)` need only be measurable and uniformly elliptic for almost
every $`t \in (t_0, t_1)`; no symmetry or regularity in time is required. -/
theorem integral_norm_sq_le_of_ae_add_energyFormH1_eq [DecidableEq ι] (ht : t₀ ≤ t₁)
    (hlam : 0 < lam)
    (ha : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), AEStronglyMeasurable (a t) (mu.restrict Omega))
    (hell : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hb : AEStronglyMeasurable (Function.uncurry b)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b t x‖ ≤ beta)
    (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c t x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀) :
    ∫ t in Ioo t₀ t₁, ‖u t‖ ^ 2 ≤ (lam / 2)⁻¹ *
      Real.exp (2 * (lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) * (t₁ - t₀)) *
        (‖u₀‖ ^ 2 + (lam / 2)⁻¹ * ∫ t in Ioo t₀ t₁, ‖F t‖ ^ 2) := by
  -- The energy forms are the values of bounded operators `B(t)`, satisfying Gårding's inequality.
  obtain ⟨B, hB⟩ := exists_ae_apply_eq_energyFormH1 (mu := mu) (Omega := Omega) (a := a) (b := b)
    (c := c) (ae_memLp_energyIntegrand hb hc hell hb_bound hc_bound ha)
  have hG : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      lam / 2 * ‖v‖ ^ 2 - (lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) * ‖W1p0.valueL v‖ ^ 2 ≤
        B t v v := by
    filter_upwards [hB, ae_garding_energyFormH1 hb hc hell hb_bound hc_bound ha] with t hBt hGt v
    rw [hBt]
    exact hGt v
  -- The weak form tested with `u` itself, for the forcing `ι* F ∈ L²(t₀, t₁; H⁻¹(Ω))`.
  have hle : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), u' t (u t) + B t (u t) (u t) ≤
      (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual (F t) (u t) := by
    filter_upwards [heq, hB] with t heqt hBt
    rw [hBt, heqt, ContinuousLinearMap.gelfandDual_apply]
  have hf := (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual.comp_memLp' hF
  have hE := h.norm_sq_add_mul_integral_le_of_gelfandDual hu hu' hf (half_pos hlam)
    (by positivity) hG hle hw hae (right_mem_Icc.2 ht)
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hE
  -- The value map has norm at most one, so `‖ι* F‖ ≤ ‖F‖` and `‖u(t₀)‖_{L²} ≤ ‖u₀‖_{H¹}`.
  have hι : ∀ y, ‖(W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual y‖ ≤ ‖y‖ :=
    fun y => ((ContinuousLinearMap.le_opNorm _ y).trans_eq (by
      rw [ContinuousLinearMap.norm_gelfandDual])).trans
        (mul_le_of_le_one_left (norm_nonneg y) W1p0.norm_valueL_le_one)
  have hfF : ∫ t in Ioo t₀ t₁,
      ‖(W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual (F t)‖ ^ 2 ≤
        ∫ t in Ioo t₀ t₁, ‖F t‖ ^ 2 :=
    integral_mono ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
      ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF)
      fun t => pow_le_pow_left₀ (norm_nonneg _) (hι _) 2
  have hw₀ : ‖w t₀‖ ≤ ‖u₀‖ := h₀ ▸ W1p0.norm_valueL_apply_le u₀
  rw [mul_assoc, le_inv_mul_iff₀ (half_pos hlam)]
  calc lam / 2 * ∫ t in Ioo t₀ t₁, ‖u t‖ ^ 2
      ≤ ‖w t₁‖ ^ 2 + lam / 2 * ∫ t in Ioo t₀ t₁, ‖u t‖ ^ 2 := le_add_of_nonneg_left (by positivity)
    _ ≤ _ := hE
    _ ≤ _ := by
      gcongr _ * (?_ + _ * ?_)
      exacts [pow_le_pow_left₀ (norm_nonneg _) hw₀ 2, hfF]

/-- The $`L^2` forcing $`F - M u + (\lambda/2) u` of the symmetric part of the equation, with
operators $`\|M(t)\| \le |\beta| + |\gamma|`, satisfies
$`\int \|F - M u + (\lambda/2) u\|^2 \le 2 \int \|F\|^2 + 2 (|\beta| + |\gamma| + \lambda/2)^2 \int \|u\|^2_{H^1}`.
-/
private theorem integral_norm_sub_add_smul_sq_le {ν : Measure ℝ} (hlam : 0 ≤ lam)
    {M : ℝ → W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega)}
    (hM : ∀ᵐ t ∂ν, ‖M t‖ ≤ |beta| + |gamma|) {F : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (hF : MemLp F 2 ν) {u : ℝ → W1p0 mu Omega 2} (hu : MemLp u 2 ν)
    (hg : MemLp (fun t => F t - M t (u t) + (lam / 2) • W1p0.valueL (u t)) 2 ν) :
    ∫ t, ‖F t - M t (u t) + (lam / 2) • W1p0.valueL (u t)‖ ^ 2 ∂ν ≤
      2 * ∫ t, ‖F t‖ ^ 2 ∂ν + 2 * (|beta| + |gamma| + lam / 2) ^ 2 * ∫ t, ‖u t‖ ^ 2 ∂ν := by
  have hF2 := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hu2 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hF2.const_mul _)
    (hu2.const_mul _)]
  refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg)
    ((hF2.const_mul _).add (hu2.const_mul _)) ?_
  filter_upwards [hM] with t hMt
  -- `‖F - M u + (λ/2) u‖ ≤ ‖F‖ + (|β| + |γ| + λ/2) ‖u‖`, then `(x + y)² ≤ 2 x² + 2 y²`.
  have hv := W1p0.norm_valueL_apply_le (u t)
  have hMu : ‖M t (u t)‖ ≤ (|beta| + |gamma|) * ‖u t‖ := (M t).le_of_opNorm_le hMt _
  have hle : ‖F t - M t (u t) + (lam / 2) • W1p0.valueL (u t)‖ ≤
      ‖F t‖ + (|beta| + |gamma| + lam / 2) * ‖u t‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_sub_le (F t) (M t (u t)), norm_nonneg (u t)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  nlinarith [sq_nonneg (‖F t‖ - (|beta| + |gamma| + lam / 2) * ‖u t‖)]

/-- *The time-regularity estimate for the parabolic Dirichlet problem with time-dependent
coefficients* (Evans, §7.1.3, Theorem 5, there for time-independent coefficients). Let
$`L(t) u = -\partial_i(a^{ij}(t, \cdot) \partial_j u) + b^i(t, \cdot) \partial_i u + c(t, \cdot) u`
on $`[t_0, t_1]`, $`t_0 \le t_1`, where for every $`t \in [t_0, t_1]` the principal coefficient
$`a(t, \cdot)` is measurable, uniformly elliptic on $`\Omega` with constants $`\lambda, \Lambda` and
symmetric almost everywhere, and {lean}`a` is Lipschitz in time with constant {lean}`L`:
$`|\eta^T (a(t, x) - a(s, x)) \xi| \le L |t - s| \|\eta\| \|\xi\|` for almost every $`x \in \Omega`.
Let {lean}`b` and {lean}`c` be jointly measurable on $`(t_0, t_1) \times \Omega`, with
$`\|b(t, \cdot)\| \le \beta` and $`|c(t, \cdot)| \le \gamma` on $`\Omega` for almost every $`t`. Let
{lean}`u` be a weak solution of $`\partial_t u + L(t) u = F` in $`(t_0, t_1) \times \Omega`,
$`u = 0` on $`(t_0, t_1) \times \partial\Omega`, with forcing $`F \in L^2(t_0, t_1; L^2(\Omega))`,
whose continuous $`L^2(\Omega)`-valued representative starts at $`u_0 \in H^1_0(\Omega)`. Then the
$`L^2(\Omega)`-valued map $`t \mapsto u(t)` has a weak time derivative
$`d = \partial_t u \in L^2(t_0, t_1; L^2(\Omega))`, which represents {lean}`u'` through the
$`L^2(\Omega)` pairing, and for almost every $`t \in (t_0, t_1)`

$`(\lambda/2) \|u(t)\|^2_{H^1} + \int_{t_0}^{t_1} \|\partial_t u\|^2_{L^2}`
$`\le 2 e^{2 L_+ T / \lambda} ((\Lambda + \lambda/2) \|u_0\|^2_{H^1} + 2 \|F\|^2 + 2 K^2 I)`,

where $`T = t_1 - t_0`, $`L_+ = \max L 0`, $`\|F\|^2 = \int_{t_0}^{t_1} \|F\|^2_{L^2}`,
$`K = |\beta| + |\gamma| + \lambda/2`, and
$`I = (\lambda/2)^{-1} e^{2\kappa T} (\|u_0\|^2_{H^1} + (\lambda/2)^{-1} \|F\|^2)` with
$`\kappa = \lambda/2 + |\gamma| + \beta^2/(2\lambda)` bounds $`\int_{t_0}^{t_1} \|u\|^2_{H^1}` by
the energy estimate. So the constant depends only on $`\lambda, \Lambda, \beta, \gamma, L` and $`T`.
No regularity of $`\partial\Omega`, no continuity of {lean}`a` in space, no boundedness of $`\Omega`
and no sign condition on {lean}`c` is needed. -/
theorem exists_hasWeakLineDerivOn_valueL_and_ae_mul_norm_sq_add_integral_le_of_isSymm_of_lipschitz
    [DecidableEq ι] {L : ℝ} (ht : t₀ ≤ t₁)
    (ha : ∀ t ∈ Icc t₀ t₁, AEStronglyMeasurable (a t) (mu.restrict Omega))
    (hell : ∀ t ∈ Icc t₀ t₁, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hsymm : ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega, (a t x).IsSymm)
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖)
    (hb : AEStronglyMeasurable (Function.uncurry b)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b t x‖ ≤ beta)
    (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c t x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀) :
    ∃ d : ℝ → Lp ℝ 2 (mu.restrict Omega), MemLp d 2 (volume.restrict (Ioo t₀ t₁)) ∧
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ (fun t => W1p0.valueL (u t)) d 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        u' t v = ⟪d t, W1p0.valueL v⟫_ℝ) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
        lam / 2 * ‖u t‖ ^ 2 + (∫ s in Ioo t₀ t₁, ‖d s‖ ^ 2) ≤
          2 * Real.exp (2 * max L 0 * (t₁ - t₀) / lam) *
            ((Lam + lam / 2) * ‖u₀‖ ^ 2 + 2 * (∫ s in Ioo t₀ t₁, ‖F s‖ ^ 2) +
              2 * (|beta| + |gamma| + lam / 2) ^ 2 * ((lam / 2)⁻¹ *
                Real.exp (2 * (lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) * (t₁ - t₀)) *
                  (‖u₀‖ ^ 2 + (lam / 2)⁻¹ * ∫ s in Ioo t₀ t₁, ‖F s‖ ^ 2))) := by
  have hI : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), t ∈ Icc t₀ t₁ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => Ioo_subset_Icc_self ht
  have ht₀ : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 ht
  have hlam : 0 < lam := (hell t₀ ht₀).pos
  -- The symmetric coercive parts `A(t) = -div(a(t, ·) ∇ ·) + λ/2`; the rest goes into the forcing.
  obtain ⟨A, hA, hsymm₀, hcoer, hLipA⟩ :=
    exists_principal_symm_coercive_lipschitz (L := L) ha hell hsymm hLip
  -- The lower-order terms and the mass shift, moved into the `L²` forcing.
  obtain ⟨M, hMsplit, hMb, hMu⟩ := exists_lowerOrder_memLp_apply
    (hI.mono fun t ht => (hell t ht).memLp_energyIntegrand_zero_zero (ha t ht)) hb hc hb_bound
    hc_bound hu
  have hg : MemLp (fun t => F t - M t (u t) + (lam / 2) • W1p0.valueL (u t)) 2
      (volume.restrict (Ioo t₀ t₁)) :=
    (hF.sub hMu).add
      (((W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).comp_memLp' hu).const_smul (lam / 2))
  have heq₀ : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), u' t + A t (u t) =
      (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (F t - M t (u t) + (lam / 2) • W1p0.valueL (u t)) := by
    filter_upwards [heq, hMsplit, hI] with t ht hsplit htI
    ext v
    simp only [add_apply, ContinuousLinearMap.gelfandDual_apply, inner_add_left, inner_sub_left,
      real_inner_smul_left, hA t htI]
    linarith [ht v, hsplit (u t) v]
  obtain ⟨d, hd, hdd, hu'd, hE, hdE⟩ :=
    HasWeakLineDerivOn.exists_memLp_hasWeakLineDerivOn_of_gelfandDual_of_lipschitz
      ht hsymm₀ (half_pos hlam) hcoer hLipA hg h hu hu' heq₀ hw hae h₀
  refine ⟨d, hd, hdd, ?_, ?_⟩
  · filter_upwards [hu'd] with t ht φ
    exact (DFunLike.congr_fun ht φ).trans (ContinuousLinearMap.gelfandDual_apply _ _ _)
  -- The initial energy: `A(t₀) u₀ u₀ ≤ (Λ + λ/2) ‖u₀‖²`.
  have hA₀ : A t₀ u₀ u₀ ≤ (Lam + lam / 2) * ‖u₀‖ ^ 2 :=
    (hA t₀ ht₀ u₀ u₀).trans_le (energyFormH1_add_inner_le (hell t₀ ht₀) u₀)
  -- The forcing, whose `H¹` part is bounded by the energy estimate.
  have hg2 := integral_norm_sub_add_smul_sq_le hlam.le hMb hF hu hg
  have hu2 := integral_norm_sq_le_of_ae_add_energyFormH1_eq ht hlam
    (hI.mono fun t ht => ha t ht) (hI.mono fun t ht => hell t ht) hb hc hb_bound hc_bound hF h hu
    hu' heq hw hae h₀
  have hexp : max L 0 * (t₁ - t₀) / (lam / 2) = 2 * max L 0 * (t₁ - t₀) / lam := by
    field_simp
  have hbound : Real.exp (max L 0 * (t₁ - t₀) / (lam / 2)) *
      (A t₀ u₀ u₀ + ∫ t in Ioo t₀ t₁, ‖F t - M t (u t) + (lam / 2) • W1p0.valueL (u t)‖ ^ 2) ≤
        Real.exp (2 * max L 0 * (t₁ - t₀) / lam) *
          ((Lam + lam / 2) * ‖u₀‖ ^ 2 + 2 * (∫ s in Ioo t₀ t₁, ‖F s‖ ^ 2) +
            2 * (|beta| + |gamma| + lam / 2) ^ 2 * ((lam / 2)⁻¹ *
              Real.exp (2 * (lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) * (t₁ - t₀)) *
                (‖u₀‖ ^ 2 + (lam / 2)⁻¹ * ∫ s in Ioo t₀ t₁, ‖F s‖ ^ 2))) := by
    rw [hexp, add_assoc]
    gcongr
    exact hg2.trans (by gcongr)
  filter_upwards [hE, hI] with t hEt htI
  linarith [hcoer t htI (u t)]

/-- *Time regularity for the parabolic Dirichlet problem with time-dependent coefficients* (Evans,
§7.1.3, Theorem 5, there for time-independent coefficients). Let
$`L(t) u = -\partial_i(a^{ij}(t, \cdot) \partial_j u) + b^i(t, \cdot) \partial_i u + c(t, \cdot) u`,
where for every $`t \in [t_0, t_1]` the principal coefficient $`a(t, \cdot)` is measurable,
uniformly elliptic on $`\Omega` with constants $`\lambda, \Lambda` and symmetric almost everywhere,
and {lean}`a` is Lipschitz in time with constant {lean}`L`:
$`|\eta^T (a(t, x) - a(s, x)) \xi| \le L |t - s| \|\eta\| \|\xi\|` for almost every $`x \in \Omega`,
as when $`\partial_t a` is bounded by {lean}`L`. Let {lean}`b` and {lean}`c` be jointly measurable
on $`(t_0, t_1) \times \Omega`, with $`\|b(t, \cdot)\| \le \beta` and $`|c(t, \cdot)| \le \gamma` on
$`\Omega` for almost every $`t`. Let {lean}`u` be a weak solution of $`\partial_t u + L(t) u = F` in
$`(t_0, t_1) \times \Omega`, $`u = 0` on $`(t_0, t_1) \times \partial\Omega`, with forcing
$`F \in L^2(t_0, t_1; L^2(\Omega))`, whose continuous $`L^2(\Omega)`-valued representative starts at
$`u_0 \in H^1_0(\Omega)`. Then $`\partial_t u \in L^2(t_0, t_1; L^2(\Omega))`: the
$`L^2(\Omega)`-valued map $`t \mapsto u(t)` has a weak time derivative
$`d \in L^2(t_0, t_1; L^2(\Omega))`, which represents {lean}`u'` through the $`L^2(\Omega)` pairing;
and $`u \in L^\infty(t_0, t_1; H^1_0(\Omega))`. No regularity of $`\partial\Omega`, no continuity of
{lean}`a` in space, no boundedness of $`\Omega` and no sign condition on {lean}`c` is needed. The
quantitative form, the time-regularity estimate
{name}`exists_hasWeakLineDerivOn_valueL_and_ae_mul_norm_sq_add_integral_le_of_isSymm_of_lipschitz`
in the TauCeti.PDE namespace, bounds $`(\lambda/2) \|u(t)\|^2_{H^1} + \int \|\partial_t u\|^2_{L^2}`
explicitly by $`\|u_0\|^2_{H^1}` and $`\int \|F\|^2_{L^2}`. For coefficients independent of time,
{name}`TauCeti.PDE.exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm` moreover gives a
representative continuous with values in $`H^1_0(\Omega)`. -/
theorem exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm_of_lipschitz
    [DecidableEq ι] {L : ℝ}
    (ha : ∀ t ∈ Icc t₀ t₁, AEStronglyMeasurable (a t) (mu.restrict Omega))
    (hell : ∀ t ∈ Icc t₀ t₁, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hsymm : ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega, (a t x).IsSymm)
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖)
    (hb : AEStronglyMeasurable (Function.uncurry b)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b t x‖ ≤ beta)
    (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c t x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀) :
    ∃ d : ℝ → Lp ℝ 2 (mu.restrict Omega), MemLp d 2 (volume.restrict (Ioo t₀ t₁)) ∧
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ (fun t => W1p0.valueL (u t)) d 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        u' t v = ⟪d t, W1p0.valueL v⟫_ℝ) ∧
      MemLp u ⊤ (volume.restrict (Ioo t₀ t₁)) := by
  rcases lt_or_ge t₁ t₀ with ht | ht
  · -- On an empty interval of times every statement is vacuous.
    have h0 : volume.restrict (Ioo t₀ t₁) = 0 := by
      rw [Ioo_eq_empty_of_le ht.le, Measure.restrict_empty]
    refine ⟨0, MemLp.zero, hasWeakLineDerivOn_iff_locally.2 fun x hx => ?_, by simp [h0],
      by simp [h0]⟩
    exact absurd (hx.1.trans hx.2) ht.not_gt
  have hlam : 0 < lam := (hell t₀ (left_mem_Icc.2 ht)).pos
  obtain ⟨d, hd, hdd, hu'd, hE⟩ :=
    exists_hasWeakLineDerivOn_valueL_and_ae_mul_norm_sq_add_integral_le_of_isSymm_of_lipschitz ht
      ha hell hsymm hLip hb hc hb_bound hc_bound hF h hu hu' heq hw hae h₀
  refine ⟨d, hd, hdd, hu'd, ?_⟩
  -- The energy bound `λ/2 ‖u(t)‖² ≤ K` makes `u` essentially bounded.
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), lam / 2 * ‖u t‖ ^ 2 ≤ K :=
    ⟨_, hE.mono fun t ht => (le_add_of_nonneg_right
      (setIntegral_nonneg measurableSet_Ioo fun _ _ => by positivity)).trans ht⟩
  refine memLp_top_of_bound hu.aestronglyMeasurable (√(K / (lam / 2))) ?_
  filter_upwards [hK] with t hKt
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ (half_pos hlam), mul_comm]
  exact hKt

end TimeDependent

end PDE

end TauCeti
