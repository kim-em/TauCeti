/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Graph.Patch
public import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.PDE.Ellipticity.Perturbation
import TauCeti.Analysis.PDE.Regularity.Boundary.GradientLp
import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp.Coefficients
import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp.Flattening
import TauCeti.Analysis.PDE.Regularity.Boundary.SmallMeanOscillation
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Regularity
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`W^{1,p}` estimate and regularity up to a differentiable graph

Let $`\nu` be a unit vector of $`\mathbb{R}^{n+1}` and let
$`\gamma : \mathbb{R}^{n+1} \to \mathbb{R}` be differentiable, invariant under translation along
$`\nu`, with $`\|D\gamma\| \le K`. Then $`\Omega = \{x \mid \gamma(x) < \langle x, \nu\rangle\}` is
the region above the graph of a differentiable Lipschitz function over the hyperplane $`\nu^\perp`,
a $`C^1` graph when $`D\gamma` is continuous. Let $`u \in H^1(\mathbb{R}^{n+1})` vanish off
$`\Omega` and solve

$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in $`\Omega`,

that is
$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle = \int_{\Omega} \langle G, \nabla v\rangle` for
every $`v \in H^1_0(\Omega)`, with $`G \in L^p(\Omega)`. This file proves the $`W^{1,p}` estimate up
to the curved boundary,

$`\|\nabla u\|_{L^p} \le C \|G\|_{L^p(\Omega)}`, $`2 < p < \infty`,

for every such $`u` whose gradient lies in $`L^p` and vanishes off a set $`s` on which the
coefficients are close to a constant elliptic matrix $`A` and $`D\gamma` is close to a constant
({forward}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph`). The constant $`C` and
the tolerance $`\delta` depend only on $`n`, $`p`, the ellipticity constants $`\lambda, \Lambda` of
$`A` and the bound $`K`. For $`D\gamma` continuous at a point $`x_0` of the graph (for instance a
$`C^1` graph) and coefficients continuous up to the boundary at $`x_0`, $`s` can be a small ball
centred at $`x_0` and $`A = a(x_0)`: this is the estimate for solutions supported near a boundary
point, the local piece that a partition of unity can assemble into a global $`W^{1,p}` estimate on a
domain with $`C^1` boundary. Only the oscillation of $`D\gamma` on $`s` enters, not a modulus of
continuity of $`D\gamma`, so beyond this continuity no Hölder or Dini condition on the boundary is
needed. It is the curved counterpart of the flat-boundary estimate
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_ae_gradient_eq_zero`. The same
estimate holds for coefficients of small mean oscillation on the parts in $`\Omega` of the balls
centred in $`\operatorname{closure}(\Omega)`, with frozen matrices that may change from ball to
ball, neither continuity nor symmetry of $`a` being assumed
({forward}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_inter_le_of_graph`).

For local solutions near a curved boundary portion the integrability of the gradient is a conclusion
rather than an assumption
({forward}`TauCeti.PDE.exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph`): if
an open set $`\Omega` agrees with the region above the graph inside a ball $`B(x_0, \rho)` centred
on the graph, $`u \in H^1(\Omega)` solves the equation in $`\Omega` and vanishes on
$`\partial\Omega \cap B(x_0, \rho)`, and $`G \in L^p`, then
$`\nabla u \in L^p(\Omega \cap B(x_0, \theta\rho))` and

$`\|\nabla u\|_{L^p(\Omega \cap B(x_0, \theta\rho))} \le`
$`C (\|G\|_{L^p(\Omega \cap B(x_0, \rho))} + |B(x_0, \rho)|^{1/p - 1/2} \|\nabla u\|_{L^2(\Omega \cap B(x_0, \rho))})`,

with $`C`, $`\theta` and the tolerance $`\delta` depending only on $`n`, $`p`, $`\lambda, \Lambda`
and $`K`. Nothing is assumed about $`\Omega` or $`a` away from $`B(x_0, \rho)`.

These three estimates also hold with constants depending on $`\lambda` and $`\Lambda` only through a
bound $`\mathrm{ratio}` for $`\Lambda / \lambda`: dividing $`a`, the frozen matrices and $`G` by
$`\lambda` does not change the solutions, turns the ellipticity constants of the frozen matrices
into $`1, \Lambda / \lambda` and a deviation $`\delta \lambda` of $`a` from them into $`\delta`. In
these forms the deviation of the coefficients is measured as $`\delta \lambda`, the oscillation of
$`D\gamma` still as $`\delta`, and the datum enters as $`\|G\|_{L^p} / \lambda` (in the TauCeti.PDE
namespace,
{forward (full := TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph_of_le_mul)}`exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph_of_le_mul`,
{forward (full := TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_inter_le_of_graph_of_le_mul)}`exists_eLpNorm_gradient_le_of_setAverage_inter_le_of_graph_of_le_mul`
and
{forward (full := TauCeti.PDE.exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph_of_le_mul)}`exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph_of_le_mul`).

A covering of $`\operatorname{closure}(\Omega)` by such balls assembles these local statements into
global regularity on a bounded domain with $`C^1` boundary
({forward}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`):
if near each frontier point $`\Omega` is the region above the graph of a $`C^1` function with
bounded derivative ({name}`Set.HasC1GraphBoundary`), and $`a` is uniformly elliptic on
$`\operatorname{closure}(\Omega)` and continuous within $`\Omega` at its points, then every
$`u \in H^1_0(\Omega)` solving the equation with $`G \in L^p(\Omega)` has
$`\nabla u \in L^p(\Omega)` and

$`\|\nabla u\|_{L^p(\Omega)} \le C \|G\|_{L^p(\Omega)}`,

with $`C` depending on $`\Omega`, $`p` and $`a`. This is the global $`W^{1,p}` regularity of the
Dirichlet problem for $`2 < p < \infty` on a $`C^1` domain with coefficients continuous up to the
boundary.

## The argument

The coefficient-pullback and Sobolev-flattening transfer lemmas for the shear
$`\Phi` = {name}`TauCeti.shearAlong` applied to $`\gamma` and $`\nu` live in
{module}`TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp.Coefficients` and
{module}`TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp.Flattening`.

The shear $`\Phi` = {name}`TauCeti.shearAlong` applied to $`\gamma` and $`\nu`,
$`\Phi y = y + \gamma y \nu`, maps the half-space $`H = \{0 < \langle y, \nu\rangle\}` onto
$`\Omega`, with inverse the shear $`\Psi` by $`-\gamma`. Its derivative is a transvection, of
Jacobian determinant one ({name}`TauCeti.det_fderiv_shearAlong`), so $`\Phi` preserves volume
({name}`TauCeti.measurePreserving_shearAlong`), and $`D\Psi(\Phi(y))` is the inverse of $`D\Phi(y)`,
of norm at most $`1 + K`. The flattened function $`v = u \circ \Phi` vanishes off $`H`, and solves
$`-\partial_i(a'^{ij} \partial_j v) = -\operatorname{div} G'` weakly in $`H`
({name}`TauCeti.PDE.energyFormH1_compL_eq_setIntegral_add_setIntegral_inner`), with
$`a'(y) = D\Psi(\Phi(y))\, a(\Phi(y))\, D\Psi(\Phi(y))^T` and
$`G'(y) = D\Psi(\Phi(y))\, G(\Phi(y))`. Where $`\nabla v` does not vanish, $`a'` is close to the
constant matrix $`A' = D\Psi(x_0)\, A\, D\Psi(x_0)^T`, which is uniformly elliptic with constants
depending on $`\lambda, \Lambda, K`, so the flat estimate bounds $`\|\nabla v\|_{L^p}` by
$`\|G'\|_{L^p(H)}` ({name}`TauCeti.PDE.eLpNorm_gradient_le_of_shearAlong`). Since $`\Phi` preserves
volume and $`D\Phi`, $`D\Psi` are bounded by $`1 + K`, the norms of $`\nabla u` and $`\nabla v`, and
of $`G` and $`G'`, agree up to factors $`1 + K`. For coefficients of small mean oscillation, $`a'`
is replaced off $`\Phi^{-1}(s)`, where $`\nabla v` vanishes, by $`a \circ \Phi` transformed with
$`D\Psi` frozen at $`x_0` ({name}`TauCeti.PDE.exists_eqOn_pullbackPrincipal_and_norm_sub_le`). On a
half-ball $`B(c, r) \cap H` this deviates in mean from $`D\Psi(x_0)\, A\, D\Psi(x_0)^T`, for the
matrix $`A` frozen on $`B(\Phi c, (1 + K) r) \cap \Omega`, by a multiple of the tolerance
({name}`TauCeti.PDE.uniformlyEllipticOn_pullbackPrincipal_and_setAverage_le_of_shearAlong`): $`\Phi`
maps the half-ball into that set and preserves volume, and the half-ball has at least half the
measure of the ball.

For the local estimate the shear carries $`\Omega \cap B(x_0, \rho)` to an open set $`U'` that
agrees with $`H` inside the ball of radius $`2R`, $`R = \rho / (4 (1 + K))`, about the point
$`\Psi x_0` of the hyperplane, since $`\Phi` and $`\Psi` are $`(1 + K)`-Lipschitz
({name}`TauCeti.preimage_shearAlong_inter_ball_inter_ball_eq`). The restriction of $`u` to
$`\Omega \cap B(x_0, \rho)` solves the equation tested against $`H^1_0`, so the flattened function
$`v = u \circ \Phi` solves the transformed equation in $`U'`
({name}`TauCeti.PDE.exists_w1p_value_gradient_and_energyFormH1_eq_of_shearAlong`), and it vanishes
on the flat boundary portion ({name}`TauCeti.PDE.exists_w1p0_value_ae_eq_mul_of_shearAlong`): for a
cutoff $`\psi` equal to one on $`B(x_0, \rho / 2)`, $`\psi u \in H^1_0(\Omega)` restricts to
$`H^1_0(\Omega \cap B(x_0, \rho))` and is carried to $`H^1_0(U')`. The local statement near a flat
boundary portion {name}`TauCeti.PDE.exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le`
then applies to $`v` on the ball of radius $`R`, and the norms are carried back by the shear
({name}`TauCeti.PDE.eLpNorm_gradient_inter_ball_le_of_shearAlong`).

For the global estimate, around each point $`x` of $`\operatorname{closure}(\Omega)` the coefficient
$`a` is within the tolerance $`\delta` of the elliptic matrix $`a(x)` on $`\Omega \cap B(x, \rho)`
for small $`\rho`. At a frontier point the local statement near a curved boundary portion applies,
with $`D\gamma` within $`\delta` of $`D\gamma(x)`; at an interior point interior regularity for
coefficients close to a constant elliptic matrix
({name}`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_norm_sub_le`) applies. Finitely
many of these balls cover the compact set $`\operatorname{closure}(\Omega)`, and the $`L^p` norm on
$`\Omega` is at most the sum of those on the pieces. This bounds $`\|\nabla u\|_{L^p(\Omega)}` by
$`C (\|G\|_{L^p(\Omega)} + \|\nabla u\|_{L^2(\Omega)})`, and the energy estimate
$`\lambda \|\nabla u\|_{L^2(\Omega)} \le \|G\|_{L^2(\Omega)} \le |\Omega|^{1/2 - 1/p} \|G\|_{L^p(\Omega)}`
removes the last term. The resulting bound is finite, so $`\nabla u \in L^p(\Omega)`.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 6.2 (flattening the boundary) and Section 9.5 (the $`W^{2,p}` estimate near the boundary,
  by flattening and freezing the coefficients).
* N. V. Krylov, _Lectures on Elliptic and Parabolic Equations in Sobolev Spaces_, Graduate Studies
  in Mathematics 96, American Mathematical Society, 2008 ($`L^p` estimates for divergence-form
  equations near the boundary).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### The a priori estimate up to a differentiable graph -/

/-- *The $`W^{1,p}` estimate up to a differentiable graph, near an elliptic matrix.* Let
$`2 < p < \infty`, $`0 < \lambda \le \Lambda` and $`K \ge 0`. There are constants $`C` and
$`\delta > 0`, depending only on {lean}`n`, {lean}`p`, $`\lambda`, $`\Lambda` and {lean}`K`, with
the following property. Let $`\nu` be a unit vector, let $`\gamma` be differentiable, invariant
under translation along $`\nu`, with $`\|D\gamma\| \le K`, and let
$`\Omega = \{x \mid \gamma(x) < \langle x, \nu\rangle\}` be the region above its graph. Let $`A` be
a constant matrix, uniformly elliptic with constants $`\lambda, \Lambda` and not necessarily
symmetric, and let $`s` be a measurable set on which $`D\gamma` is within $`\delta` of
$`D\gamma(x_0)` and on whose part in $`\Omega` the bilinear form of $`a`, measurable on $`\Omega`,
is within $`\delta` of that of $`A`, in operator norm. Let $`u \in H^1(\mathbb{R}^{n+1})` vanish off
$`\Omega`, let $`\nabla u` vanish off $`s`, and let $`u` solve
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in $`\Omega`, that is
$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle = \int_{\Omega} \langle G, \nabla v\rangle` for
every $`v \in H^1_0(\Omega)`, with $`G \in L^p(\Omega)`. If $`\nabla u` lies in $`L^p`, then

$`\|\nabla u\|_{L^p} \le C \|G\|_{L^p(\Omega)}`.

No continuity of $`a` or of $`D\gamma`, and no bound on $`a` off $`s`, are assumed. For
$`\gamma = 0` the region $`\Omega` is a half-space and this is the flat estimate
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_ae_gradient_eq_zero`. -/
theorem exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ∞) (lam Lam : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Opens E} {ν : E} {γ : E → ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {s : Set E} {x₀ : E},
        ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
        (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → (∀ x, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) → MeasurableSet s →
        AEStronglyMeasurable a (volume.restrict Ω) →
        UniformlyEllipticOn univ (fun _ : E => A) lam Lam →
        (∀ x ∈ s, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        (∀ x ∈ s, x ∈ Ω → ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : W1p volume (⊤ : Opens E) 2) (G : E → E),
          (∀ᵐ x, x ∉ Ω → W1p.value u x = 0) → (∀ᵐ x, x ∉ s → W1p.gradient u x = 0) →
          (∀ v : W1p0 volume Ω 2,
            energyFormH1 a 0 0 (W1p.restrictL (le_top : Ω ≤ ⊤) u) (v : W1p volume Ω 2) =
              ∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
          MemLp (W1p.gradient u : E → E) p volume → MemLp G p (volume.restrict Ω) →
          eLpNorm (W1p.gradient u : E → E) p volume ≤ C * eLpNorm G p (volume.restrict Ω) := by
  obtain ⟨C₀, δ₀, hδ₀, hflat⟩ := exists_eLpNorm_gradient_le_of_norm_sub_le_of_ae_gradient_eq_zero
    (n := n) hp hp_top (1 * lam / (1 + K) ^ 2)
    ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam)
  set D : ℝ := (1 + K) ^ 2 + 2 * |Lam| * (1 + K)
  have hD : 0 < D := by positivity
  refine ⟨(1 + K) ^ 2 * C₀, δ₀ / D, div_pos hδ₀ hD, ?_⟩
  intro Ω ν γ a A s x₀ hν hγd hγν hK hΩ hs ha hA hγs has u G hu0 hus hu hgp hGp
  -- The half-space `H = {0 < ⟪y, ν⟫}`, carried onto `Ω` by the shear `Φ = shearAlong γ ν`.
  let H : Opens E := ⟨{y | 0 < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  have hΩ' : (Ω : Set E) = {x | γ x < ⟪x, ν⟫_ℝ} := Set.ext hΩ
  have hpre : shearAlong γ ν ⁻¹' (Ω : Set E) = H := hΩ' ▸ preimage_shearAlong_setOf_lt_inner hν hγν
  have hmpH : MeasurePreserving (shearAlong γ ν) (volume.restrict H) (volume.restrict Ω) :=
    hΩ' ▸ measurePreserving_shearAlong_restrict volume hν hγd.continuous.measurable hγν
  -- The flat estimate for the transformed coefficient, with the constant matrix
  -- `A' = DΨ(x₀) A DΨ(x₀)ᵀ`.
  exact eLpNorm_gradient_le_of_shearAlong hν hγd hγν hK hΩ (H := H) (fun _ => Iff.rfl)
    (fun _ _ => rfl) (fun v G' hv0 hvs hvb hvp hG'p => hflat (H := H) (ν := ν) (c₀ := 0)
      (A := pullbackPrincipal (shearAlong γ ν) (fun _ => A) (shearAlong (-γ) ν x₀))
      (s := shearAlong γ ν ⁻¹' s) (fun h => by simp [h] at hν) (fun _ => Iff.rfl)
      (hs.preimage (differentiable_shearAlong hγd).continuous.measurable)
      (aestronglyMeasurable_pullbackPrincipal_shearAlong hγd hγν hmpH ha)
      (uniformlyEllipticOn_pullbackPrincipal_shearAlong_const hν.le hγd hγν hK hA _)
      (fun y hys hyH => (norm_matrixBilinearForm_pullbackPrincipal_sub_le hν.le hγd hγν hK
        ((hA.opNorm_matrixBilinearForm_le (mem_univ x₀)).trans (le_abs_self Lam))
        (has _ hys (by rw [← SetLike.mem_coe, ← hpre] at hyH; exact hyH)) (hγs _ hys)).trans
        (div_mul_cancel₀ δ₀ hD.ne').le)
      v G' hv0 hvs hvb hvp hG'p) hu0 hus hu hgp hGp

/-- *The $`W^{1,p}` estimate up to a differentiable graph, near an elliptic matrix, normalized by
the ellipticity constant.* Let $`2 < p < \infty`, fix {lean}`ratio` and $`K \ge 0`. There are
constants $`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p`, {lean}`ratio` and
{lean}`K`, with the following property. Let $`\nu` be a unit vector, let $`\gamma` be
differentiable, invariant under translation along $`\nu`, with $`\|D\gamma\| \le K`, and let
$`\Omega = \{x \mid \gamma(x) < \langle x, \nu\rangle\}`. Let $`A` be a constant matrix, uniformly
elliptic with constants $`\lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, and let $`s` be a
measurable set on which $`D\gamma` is within $`\delta` of $`D\gamma(x_0)` and the bilinear form of
$`a` is within $`\delta \lambda` of that of $`A` on $`s \cap \Omega`. Let
$`u \in H^1(\mathbb{R}^{n+1})` vanish off $`\Omega`, let $`\nabla u` vanish off $`s`, and let $`u`
solve $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in $`\Omega`, with
$`G \in L^p(\Omega)`. If $`\nabla u` lies in $`L^p`, then

$`\|\nabla u\|_{L^p} \le C \|G\|_{L^p(\Omega)} / \lambda`.

Compare {name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph`, whose constant and
tolerance depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph_of_le_mul {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ∞) (ratio : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Opens E} {ν : E} {γ : E → ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {s : Set E} {x₀ : E} {lam Lam : ℝ},
        ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
        (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → (∀ x, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) → MeasurableSet s →
        AEStronglyMeasurable a (volume.restrict Ω) →
        UniformlyEllipticOn univ (fun _ : E => A) lam Lam → Lam ≤ ratio * lam →
        (∀ x ∈ s, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        (∀ x ∈ s, x ∈ Ω → ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ * lam) →
        ∀ (u : W1p volume (⊤ : Opens E) 2) (G : E → E),
          (∀ᵐ x, x ∉ Ω → W1p.value u x = 0) → (∀ᵐ x, x ∉ s → W1p.gradient u x = 0) →
          (∀ v : W1p0 volume Ω 2,
            energyFormH1 a 0 0 (W1p.restrictL (le_top : Ω ≤ ⊤) u) (v : W1p volume Ω 2) =
              ∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
          MemLp (W1p.gradient u : E → E) p volume → MemLp G p (volume.restrict Ω) →
          eLpNorm (W1p.gradient u : E → E) p volume ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p (volume.restrict Ω)) := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph (n := n) hp hp_top 1 ratio K
  refine ⟨C, δ, hδ, fun {Ω ν γ a A s x₀ lam Lam} hν hγd hγν hK hΩ hs ham hA hratio hγs has u G hu0
    hus hu hgp hGp => ?_⟩
  have hlam := hA.pos
  -- The estimate at the constants `1, ratio`, applied to `λ⁻¹ a`, `λ⁻¹ A` and `λ⁻¹ G`.
  have key := h (A := lam⁻¹ • A) hν hγd hγν hK hΩ hs (ham.const_smul lam⁻¹)
    (hA.inv_smul_of_le_mul hratio) hγs
    (fun x hxs hxΩ => norm_matrixBilinearForm_inv_smul_sub_inv_smul_le hlam (has x hxs hxΩ))
    u (lam⁻¹ • G) hu0 hus
    (fun v => by
      simpa only [smul_zero] using
        energyFormH1_smul_coefficients_eq_integral_inner_of_eq lam⁻¹ (hu v))
    hgp (hGp.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at key

open Metric in
/-- *The $`W^{1,p}` estimate up to a differentiable graph, for coefficients of small mean
oscillation.* Let $`2 < p < \infty`, $`0 < \lambda \le \Lambda` and $`K \ge 0`. There are constants
$`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p`, $`\lambda`, $`\Lambda` and
{lean}`K`, with the following property. Let $`\nu` be a unit vector, let $`\gamma` be
differentiable, invariant under translation along $`\nu`, with $`\|D\gamma\| \le K`, and let
$`\Omega = \{x \mid \gamma(x) < \langle x, \nu\rangle\}` be the region above its graph. Let $`a` be
a coefficient matrix, measurable on $`\Omega` and bounded by $`\Lambda` there, of small mean
oscillation on the parts in $`\Omega` of the balls centred in
$`\{x \mid \gamma(x) \le \langle x, \nu\rangle\}`: for every such ball $`B` some constant matrix
$`A`, uniformly elliptic with constants $`\lambda, \Lambda`, has
$`\frac{1}{|B \cap \Omega|} \int_{B \cap \Omega} \|a - A\| \le \delta`, in the operator norm of the
attached bilinear forms. Let $`s` be a measurable set on which $`D\gamma` is within $`\delta` of
$`D\gamma(x_0)`. Let $`u \in H^1(\mathbb{R}^{n+1})` vanish off $`\Omega`, let $`\nabla u` vanish off
$`s`, and let $`u` solve $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in
$`\Omega`, that is
$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle = \int_{\Omega} \langle G, \nabla v\rangle` for
every $`v \in H^1_0(\Omega)`, with $`G \in L^p(\Omega)`. If $`\nabla u` lies in $`L^p`, then

$`\|\nabla u\|_{L^p} \le C \|G\|_{L^p(\Omega)}`.

Neither continuity nor symmetry of $`a` is assumed, and the frozen matrices $`A` may change from
ball to ball. For $`\gamma = 0` this is the flat estimate
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_inter_le`; for coefficients close to a
single matrix on $`s` see {name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph`. -/
theorem exists_eLpNorm_gradient_le_of_setAverage_inter_le_of_graph {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ∞) (lam Lam : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Opens E} {ν : E} {γ : E → ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {s : Set E} {x₀ : E},
        ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
        (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → (∀ x, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) → MeasurableSet s →
        AEStronglyMeasurable a (volume.restrict Ω) →
        (∀ x ∈ Ω, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        (∀ x ∈ s, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        (∀ (c : E) (r : ℝ), γ c ≤ ⟪c, ν⟫_ℝ → 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r ∩ Ω, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : W1p volume (⊤ : Opens E) 2) (G : E → E),
          (∀ᵐ x, x ∉ Ω → W1p.value u x = 0) → (∀ᵐ x, x ∉ s → W1p.gradient u x = 0) →
          (∀ v : W1p0 volume Ω 2,
            energyFormH1 a 0 0 (W1p.restrictL (le_top : Ω ≤ ⊤) u) (v : W1p volume Ω 2) =
              ∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
          MemLp (W1p.gradient u : E → E) p volume → MemLp G p (volume.restrict Ω) →
          eLpNorm (W1p.gradient u : E → E) p volume ≤ C * eLpNorm G p (volume.restrict Ω) := by
  obtain ⟨C₀, δ₀, hδ₀, hflat⟩ := exists_eLpNorm_gradient_le_of_setAverage_inter_le (n := n) hp
    hp_top (1 * lam / (1 + K) ^ 2) ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam)
  set D : ℝ := 2 * (1 + K) ^ 2 * (1 + K) ^ (n + 1) + 2 * |Lam| * (1 + K)
  have hD : 0 < D := by positivity
  refine ⟨(1 + K) ^ 2 * C₀, δ₀ / D, div_pos hδ₀ hD, ?_⟩
  intro Ω ν γ a s x₀ hν hγd hγν hK hΩ hs ha hbd hγs hosc u G hu0 hus hu hgp hGp
  -- The half-space `H = {0 < ⟪y, ν⟫}`, carried onto `Ω` by the shear `Φ = shearAlong γ ν`.
  let H : Opens E := ⟨{y | 0 < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  have hΩ' : (Ω : Set E) = {x | γ x < ⟪x, ν⟫_ℝ} := Set.ext hΩ
  have hpre : shearAlong γ ν ⁻¹' (Ω : Set E) = H := hΩ' ▸ preimage_shearAlong_setOf_lt_inner hν hγν
  have hmpH : MeasurePreserving (shearAlong γ ν) (volume.restrict H) (volume.restrict Ω) :=
    hΩ' ▸ measurePreserving_shearAlong_restrict volume hν hγd.continuous.measurable hγν
  -- The flattened coefficient, with the derivative of the chart frozen at `x₀` off `Φ⁻¹(s)`,
  -- has small mean oscillation on the half-balls.
  obtain ⟨b, hbeq, hbm, hbbd, hbA⟩ := exists_eqOn_pullbackPrincipal_and_norm_sub_le hν.le hγd hγν hK
    hpre.symm.le hmpH ha hbd hs (div_pos hδ₀ hD).le hγs
  have hbosc (c : E) (r : ℝ) (hc : (0 : ℝ) ≤ ⟪c, ν⟫_ℝ) (hr : 0 < r) :
      ∃ A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (ball c r) (fun _ => A') (1 * lam / (1 + K) ^ 2)
          ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam) ∧
        ⨍ y in ball c r ∩ (H : Set E), ‖matrixBilinearForm (b y) - matrixBilinearForm A'‖ ≤
          δ₀ := by
    -- Freeze `a` on the ball about the image of the centre, which lies in `{γ ≤ ⟪·, ν⟫}`.
    obtain ⟨A, hA, havgA⟩ := hosc (shearAlong γ ν c) ((1 + K) * r)
      (by linarith [real_inner_shearAlong_sub hν hγν c]) (by positivity)
    obtain ⟨hA', havg⟩ := uniformlyEllipticOn_pullbackPrincipal_and_setAverage_le_of_shearAlong
      hν.le hγd hγν hK (H := (H : Set E)) hpre.symm.le Ω.isOpen.measurableSet ha hbd hbA hr
      (volume.addHaar_real_ball_le_two_mul_addHaar_real_ball_inter_setOf_lt_inner
        (fun h => by simp [h] at hν) hc) hA havgA
    refine ⟨_, hA', havg.trans_eq ?_⟩
    rw [← add_mul]
    exact mul_div_cancel₀ δ₀ hD.ne'
  -- The flat estimate for small mean oscillation, applied to `b`.
  exact eLpNorm_gradient_le_of_shearAlong hν hγd hγν hK hΩ (H := H) (fun _ => Iff.rfl) hbeq
    (fun v G' hv0 _ hvb hvp hG'p => hflat (H := H) (ν := ν) (c₀ := 0) (a := b)
      (fun h => by simp [h] at hν) (fun _ => Iff.rfl) hbm hbbd hbosc v G' hv0
      (energyFormH1_ofTestFunctionₗ_eq_setIntegral_inner_of_forall_w1p0 hvb) hvp hG'p)
    hu0 hus hu hgp hGp

open Metric in
/-- *The $`W^{1,p}` estimate up to a differentiable graph, for coefficients of small mean
oscillation, normalized by the ellipticity constant.* Let $`2 < p < \infty`, fix {lean}`ratio` and
$`K \ge 0`. There are constants $`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p`,
{lean}`ratio` and {lean}`K`, with the following property. Let $`\nu` be a unit vector, let $`\gamma`
be differentiable, invariant under translation along $`\nu`, with $`\|D\gamma\| \le K`, and let
$`\Omega = \{x \mid \gamma(x) < \langle x, \nu\rangle\}`. Let $`a` be a coefficient matrix,
measurable on $`\Omega` and bounded by $`\Lambda \le \mathrm{ratio} \cdot \lambda` there, such that
for every ball $`B` centred in $`\{x \mid \gamma(x) \le \langle x, \nu\rangle\}` some constant
matrix $`A`, uniformly elliptic with constants $`\lambda, \Lambda`, has
$`\frac{1}{|B \cap \Omega|} \int_{B \cap \Omega} \|a - A\| \le \delta \lambda`. Let $`s` be a
measurable set on which $`D\gamma` is within $`\delta` of $`D\gamma(x_0)`. Let
$`u \in H^1(\mathbb{R}^{n+1})` vanish off $`\Omega`, let $`\nabla u` vanish off $`s`, and let $`u`
solve $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in $`\Omega`, with
$`G \in L^p(\Omega)`. If $`\nabla u` lies in $`L^p`, then

$`\|\nabla u\|_{L^p} \le C \|G\|_{L^p(\Omega)} / \lambda`.

Compare {name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_inter_le_of_graph`, whose
constant and threshold depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_eLpNorm_gradient_le_of_setAverage_inter_le_of_graph_of_le_mul {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ∞) (ratio : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Opens E} {ν : E} {γ : E → ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {s : Set E} {x₀ : E} {lam Lam : ℝ},
        ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
        (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → (∀ x, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) → MeasurableSet s →
        AEStronglyMeasurable a (volume.restrict Ω) →
        (∀ x ∈ Ω, ‖matrixBilinearForm (a x)‖ ≤ Lam) → Lam ≤ ratio * lam →
        (∀ x ∈ s, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        (∀ (c : E) (r : ℝ), γ c ≤ ⟪c, ν⟫_ℝ → 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r ∩ Ω, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤
                δ * lam) →
        ∀ (u : W1p volume (⊤ : Opens E) 2) (G : E → E),
          (∀ᵐ x, x ∉ Ω → W1p.value u x = 0) → (∀ᵐ x, x ∉ s → W1p.gradient u x = 0) →
          (∀ v : W1p0 volume Ω 2,
            energyFormH1 a 0 0 (W1p.restrictL (le_top : Ω ≤ ⊤) u) (v : W1p volume Ω 2) =
              ∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
          MemLp (W1p.gradient u : E → E) p volume → MemLp G p (volume.restrict Ω) →
          eLpNorm (W1p.gradient u : E → E) p volume ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p (volume.restrict Ω)) := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_eLpNorm_gradient_le_of_setAverage_inter_le_of_graph (n := n) hp hp_top 1 ratio K
  refine ⟨C, δ, hδ, fun {Ω ν γ a s x₀ lam Lam} hν hγd hγν hK hΩ hs ham hbd hratio hγs hosc u G
    hu0 hus hu hgp hGp => ?_⟩
  -- `λ > 0`: a frozen matrix exists on a ball centred at the point `γ(0) ν` of the graph.
  have hγ0 : γ (γ 0 • ν) = γ 0 := by simpa using hγν 0 (γ 0)
  have hc : γ (γ 0 • ν) ≤ ⟪γ 0 • ν, ν⟫_ℝ := by
    simp [real_inner_smul_left, hν, hγ0]
  obtain ⟨A, hA, -⟩ := hosc _ 1 hc one_pos
  have hlam := hA.pos
  -- The estimate at the constants `1, ratio`, applied to `λ⁻¹ a` and `λ⁻¹ G`.
  have key := h hν hγd hγν hK hΩ hs (ham.const_smul lam⁻¹)
    (fun x hx => norm_matrixBilinearForm_inv_smul_le_of_le_mul hlam ((hbd x hx).trans hratio))
    hγs
    (fun c r hc hr => (hosc c r hc hr).imp' (lam⁻¹ • ·) fun _ =>
      uniformlyEllipticOn_inv_smul_and_setAverage_le_of_le_mul hratio)
    u (lam⁻¹ • G) hu0 hus
    (fun v => by
      simpa only [smul_zero] using
        energyFormH1_smul_coefficients_eq_integral_inner_of_eq lam⁻¹ (hu v))
    hgp (hGp.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at key

/-! ### The local estimate near a curved boundary portion -/

section Local

open Metric InnerProductSpace
open scoped Distributions Gradient

/-- *Local $`W^{1,p}` regularity near a curved boundary portion.* Let $`2 < p < \infty`,
$`0 < \lambda \le \Lambda` and $`K \ge 0`. There are constants $`C`, $`\delta > 0` and
$`\theta > 0`, depending only on {lean}`n`, {lean}`p`, $`\lambda`, $`\Lambda` and {lean}`K`, with
the following property. Let $`\nu` be a unit vector, let $`\gamma` be differentiable, invariant
under translation along $`\nu`, with $`\|D\gamma\| \le K`, and let $`x_0` lie on its graph,
$`\gamma(x_0) = \langle x_0, \nu\rangle`. Let $`\Omega` be open and agree inside $`B(x_0, \rho)`
with the region $`\{\gamma(x) < \langle x, \nu\rangle\}` above the graph, so that inside
$`B(x_0, \rho)` the boundary of $`\Omega` is the graph of $`\gamma`, and let $`D\gamma` be within
$`\delta` of $`D\gamma(x_0)` on $`B(x_0, \rho)`. Let $`A` be a constant matrix, uniformly elliptic
with constants $`\lambda, \Lambda` and not necessarily symmetric, and let $`a` be measurable on
$`\Omega \cap B(x_0, \rho)` with bilinear form within $`\delta` of that of $`A`, in operator norm,
there. Let $`u \in H^1(\Omega)` solve $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G`
weakly in $`\Omega`, tested against test functions, and vanish on the curved boundary portion:
$`\chi u \in H^1_0(\Omega)` for every smooth $`\chi` compactly supported in $`B(x_0, \rho)`. If
$`G \in L^p(\Omega \cap B(x_0, \rho))`, then $`\nabla u \in L^p(\Omega \cap B(x_0, \theta\rho))` and

$`\|\nabla u\|_{L^p(\Omega \cap B(x_0, \theta\rho))} \le`
$`C (\|G\|_{L^p(\Omega \cap B(x_0, \rho))} + |B(x_0, \rho)|^{1/p - 1/2} \|\nabla u\|_{L^2(\Omega \cap B(x_0, \rho))})`.

Nothing is assumed about the integrability of $`u` or $`\nabla u` beyond $`u \in H^1(\Omega)`, about
the rest of $`\partial\Omega`, nor about $`a` away from $`\Omega \cap B(x_0, \rho)`. For a $`C^1`
graph and coefficients continuous up to the boundary at $`x_0`, $`A` can be $`a(x_0)` and $`\rho`
small. This is the curved counterpart of the statement near a flat boundary portion
{name}`TauCeti.PDE.exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le`, and the local
counterpart of the a priori estimate up to a graph
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph`. -/
theorem exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ∞) (lam Lam : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧
      ∀ {Ω : Opens E} {ν x₀ : E} {γ : E → ℝ} {ρ : ℝ}
        {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
        (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → γ x₀ = ⟪x₀, ν⟫_ℝ → 0 < ρ →
        (∀ x ∈ ball x₀ ρ, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) →
        AEStronglyMeasurable a (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
        UniformlyEllipticOn univ (fun _ : E => A) lam Lam →
        (∀ x ∈ ball x₀ ρ, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        (∀ x ∈ ball x₀ ρ, x ∈ Ω → ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : W1p volume Ω 2) (G : E → E),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          (∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
            tsupport χ ⊆ ball x₀ ρ → ∃ v : W1p0 volume Ω 2,
              W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
                fun x => χ x * W1p.value u x) →
          MemLp G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
          MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ (θ * ρ))) ∧
            eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ (θ * ρ))) ≤
              C * (eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) +
                volume (ball x₀ ρ) ^ (p.toReal⁻¹ - 2⁻¹) *
                  eLpNorm (W1p.gradient u) 2 (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ))) := by
  obtain ⟨C₀, δ₀, θ₀, hδ₀, hθ₀, -, hflat⟩ :=
    exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le (n := n) hp hp_top
      (1 * lam / (1 + K) ^ 2) ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam)
  set D : ℝ := (1 + K) ^ 2 + 2 * |Lam| * (1 + K)
  have hD : 0 < D := by positivity
  refine ⟨(1 + K) ^ 2 * C₀ * (4 * (1 + K)) ^ (n + 1), δ₀ / D, min θ₀ 1 / (4 * (1 + K) ^ 2),
    div_pos hδ₀ hD, by positivity, ?_⟩
  intro Ω ν x₀ γ ρ a A hν hγd hγν hK hx₀ hρ hΩ ha hA hγs has u G hu hu0 hGp
  -- The flat side: `y₀ = Ψ x₀` on the hyperplane `{⟪y, ν⟫ = 0}`, the radius `R = ρ / (4 (1 + K))`,
  -- and `U' = Φ⁻¹(Ω ∩ B(x₀, ρ))`, which is the half-space `H` inside `B(y₀, 2R)`.
  set y₀ := shearAlong (-γ) ν x₀
  set c₄ : ℝ≥0 := 4 * (1 + K)
  set R : ℝ := ρ / c₄
  have hc₄ : (c₄ : ℝ) = 4 * (1 + K) := by simp [c₄]
  have hR : 0 < R := by positivity
  obtain ⟨h2R, hθ1, hθρ⟩ := Internal.one_add_mul_two_mul_div_eq_and_min_div_sq_mul_le K θ₀ hρ
  rw [← hc₄] at h2R hθρ
  set U' : Opens E := ⟨shearAlong γ ν ⁻¹' ((Ω : Set E) ∩ ball x₀ ρ),
    (Ω.isOpen.inter isOpen_ball).preimage (differentiable_shearAlong hγd).continuous⟩
  let H : Opens E := ⟨{y | 0 < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  have hU'H : (U' : Set E) ∩ ball y₀ (2 * R) = (H : Set E) ∩ ball y₀ (2 * R) :=
    preimage_shearAlong_inter_ball_inter_ball_eq hν
      (lipschitzWith_of_norm_hasFDerivAt_le (fun x ↦ (hγd x).hasFDerivAt) hK) hγν hΩ (by linarith)
  -- The flattened solution `v`, with value `u ∘ Φ` and gradient `DΦ* (∇u ∘ Φ)` on `U'`.
  obtain ⟨v, hv_val, hv_grad, hv_eq, ha', hG'p, hG', hgv₂⟩ :=
    exists_w1p_value_gradient_and_energyFormH1_eq_of_shearAlong hν.le hγd hγν hK (U' := U') rfl
      (t := (U' : Set E) ∩ ball y₀ R) inter_subset_left hp.le
      (by linarith [hA.upper_nonneg, div_pos hδ₀ hD]) ha
      (fun x hx => hA.opNorm_matrixBilinearForm_le_add (mem_univ 0) (has x hx.2 hx.1)) hu hGp
  -- The flat estimate on `B(y₀, R)`, with the constant matrix `A' = DΨ(x₀) A DΨ(x₀)ᵀ`.
  obtain ⟨hmem, hmain⟩ := hflat (Ω := U') (H := H) (y₀ := y₀) (R := R)
    (A := pullbackPrincipal (shearAlong γ ν) (fun _ => A) (shearAlong (-γ) ν x₀))
    (fun _ => Iff.rfl) (by simp [y₀, real_inner_shearAlong hν, hx₀]) hU'H ha'
    (uniformlyEllipticOn_pullbackPrincipal_shearAlong_const hν.le hγd hγν hK hA _)
    (fun y hy hyH => by
      have hy' : y ∈ (U' : Set E) ∩ ball y₀ (2 * R) := by
        rw [hU'H]
        exact ⟨hyH, ball_subset_ball (by linarith) hy⟩
      exact (norm_matrixBilinearForm_pullbackPrincipal_sub_le hν.le hγd hγν hK
        ((hA.opNorm_matrixBilinearForm_le (mem_univ x₀)).trans (le_abs_self Lam))
        (has _ hy'.1.2 hy'.1.1) (hγs _ hy'.1.2)).trans (div_mul_cancel₀ δ₀ hD.ne').le)
    v (pullbackDrift (shearAlong γ ν) G) hv_eq
    (fun χ hχ hχc hχs => exists_w1p0_value_ae_eq_mul_of_shearAlong hν.le hγd hγν hK hρ rfl hu0
      hv_val h2R.le hχ hχc hχs) hG'p
  -- Back to `Ω`, on `B(x₀, θρ)` with `(1 + K) θρ ≤ θ₀R`.
  have hX := eLpNorm_gradient_inter_ball_le_of_shearAlong hν.le hγd hγν hK (U' := U') rfl hθ1 hθρ
    hv_grad p
  -- `∇u ∈ Lᵖ` since `∇v ∈ Lᵖ` on the flat side; the norms carried back through the shear.
  have hc₄1 : 1 ≤ c₄ := one_le_mul_of_one_le_of_one_le (by norm_num) le_self_add
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (zero_lt_two.trans hp).ne').2
      (hX.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem.eLpNorm_lt_top)),
    Internal.le_mul_add_mul_of_le_ball_div hc₄1 hρ x₀ y₀ hX hmain hG' hgv₂⟩

/-- *Local $`W^{1,p}` regularity near a curved boundary portion, normalized by the ellipticity
constant.* Let $`2 < p < \infty`, fix {lean}`ratio` and $`K \ge 0`. There are constants $`C`,
$`\delta > 0` and $`\theta > 0`, depending only on {lean}`n`, {lean}`p`, {lean}`ratio` and
{lean}`K`, with the following property. Let $`\nu` be a unit vector, let $`\gamma` be
differentiable, invariant under translation along $`\nu`, with $`\|D\gamma\| \le K`, and let $`x_0`
lie on its graph. Let $`\Omega` be open and agree inside $`B(x_0, \rho)` with the region
$`\{\gamma(x) < \langle x, \nu\rangle\}`, and let $`D\gamma` be within $`\delta` of $`D\gamma(x_0)`
on $`B(x_0, \rho)`. Let $`A` be a constant matrix, uniformly elliptic with constants
$`\lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, and let $`a` be measurable on
$`\Omega \cap B(x_0, \rho)` with bilinear form within $`\delta \lambda` of that of $`A`, in operator
norm, there. Let $`u \in H^1(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in $`\Omega`, tested against test
functions, and vanish on the curved boundary portion: $`\chi u \in H^1_0(\Omega)` for every smooth
$`\chi` compactly supported in $`B(x_0, \rho)`. If $`G \in L^p(\Omega \cap B(x_0, \rho))`, then
$`\nabla u \in L^p(\Omega \cap B(x_0, \theta\rho))` and

$`\|\nabla u\|_{L^p(\Omega \cap B(x_0, \theta\rho))} \le`
$`C (\|G\|_{L^p(\Omega \cap B(x_0, \rho))} / \lambda + |B(x_0, \rho)|^{1/p - 1/2} \|\nabla u\|_{L^2(\Omega \cap B(x_0, \rho))})`.

Compare {name}`TauCeti.PDE.exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph`,
whose constants depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph_of_le_mul
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ∞) (ratio : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧
      ∀ {Ω : Opens E} {ν x₀ : E} {γ : E → ℝ} {ρ : ℝ}
        {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {lam Lam : ℝ},
        ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
        (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → γ x₀ = ⟪x₀, ν⟫_ℝ → 0 < ρ →
        (∀ x ∈ ball x₀ ρ, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) →
        AEStronglyMeasurable a (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
        UniformlyEllipticOn univ (fun _ : E => A) lam Lam → Lam ≤ ratio * lam →
        (∀ x ∈ ball x₀ ρ, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        (∀ x ∈ ball x₀ ρ, x ∈ Ω →
          ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ * lam) →
        ∀ (u : W1p volume Ω 2) (G : E → E),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          (∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
            tsupport χ ⊆ ball x₀ ρ → ∃ v : W1p0 volume Ω 2,
              W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
                fun x => χ x * W1p.value u x) →
          MemLp G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
          MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ (θ * ρ))) ∧
            eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ (θ * ρ))) ≤
              C * (ENNReal.ofReal lam⁻¹ *
                  eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) +
                volume (ball x₀ ρ) ^ (p.toReal⁻¹ - 2⁻¹) *
                  eLpNorm (W1p.gradient u) 2 (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ))) := by
  obtain ⟨C, δ, θ, hδ, hθ, h⟩ :=
    exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph (n := n) hp hp_top 1
      ratio K
  refine ⟨C, δ, θ, hδ, hθ, fun {Ω ν x₀ γ ρ a A lam Lam} hν hγd hγν hK hx₀ hρ hΩ ham hA hratio hγs
    has u G hu hu0 hGp => ?_⟩
  have hlam := hA.pos
  -- The estimate at the constants `1, ratio`, applied to `λ⁻¹ a`, `λ⁻¹ A` and `λ⁻¹ G`.
  have key := h (A := lam⁻¹ • A) hν hγd hγν hK hx₀ hρ hΩ (ham.const_smul lam⁻¹)
    (hA.inv_smul_of_le_mul hratio) hγs
    (fun x hx hxΩ => norm_matrixBilinearForm_inv_smul_sub_inv_smul_le hlam (has x hx hxΩ))
    u (lam⁻¹ • G)
    (fun φ => by
      simpa only [smul_zero] using
        energyFormH1_smul_coefficients_eq_integral_inner_of_eq lam⁻¹ (hu φ))
    hu0 (hGp.const_smul lam⁻¹)
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at key
  exact key

end Local

/-! ### The global estimate on a bounded domain with $`C^1` boundary -/

section Global

open Metric InnerProductSpace
open scoped Distributions Gradient Topology

/-- The local form of the global estimate at a point {lean}`x`, with radius {lean}`r` and constant
{lean}`C`: for every $`u \in H^1_0(\Omega)` solving
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in {lean}`Ω`, with
$`G \in L^p(\Omega)`,
$`\|\nabla u\|_{L^p(\Omega \cap B(x, r))} \le C (\|G\|_{L^p(\Omega)} + \|\nabla u\|_{L^2(\Omega)})`.
-/
private def HasLocalGradientLpEstimate (p : ℝ≥0∞) (Ω : Opens E)
    (a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : E) (r : ℝ) (C : ℝ≥0) : Prop :=
  ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
    (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
    MemLp G p (volume.restrict Ω) →
    eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x r)) ≤
      C * (eLpNorm G p (volume.restrict Ω) + eLpNorm (W1p.gradient u) 2 (volume.restrict Ω))

/-- *The local estimate at an interior point*, where the coefficients are continuous. -/
private theorem exists_hasLocalGradientLpEstimate_of_mem {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {Ω : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict Ω)) {x : E}
    (hcont : ContinuousWithinAt a Ω x) {lam Lam : ℝ}
    (hA : UniformlyEllipticOn univ (fun _ : E => a x) lam Lam) (hx : x ∈ (Ω : Set E)) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, HasLocalGradientLpEstimate p Ω a x r C := by
  obtain ⟨C₀, δ, hδ, h⟩ :=
    exists_memLp_gradient_ball_and_eLpNorm_le_of_norm_sub_le (n := n) hp hp_top lam Lam
  -- The codomain is given explicitly, so that the distance is that of the operator norm.
  obtain ⟨ε₁, hε₁, hε₁a⟩ := (Metric.continuousWithinAt_iff (β := E →L[ℝ] E →L[ℝ] ℝ)).1
    hcont.matrixBilinearForm δ hδ
  obtain ⟨ε₂, hε₂, hε₂Ω⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  set ρ := min ε₁ ε₂
  have hρ : 0 < ρ := lt_min hε₁ hε₂
  have hball : ball x ρ ⊆ Ω := (ball_subset_ball (min_le_right _ _)).trans hε₂Ω
  set W := volume (ball x ρ) ^ (p.toReal⁻¹ - 2⁻¹)
  have hW : W ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos volume x hρ).ne' measure_ball_lt_top.ne
  refine ⟨ρ / 2, half_pos hρ, C₀ * (max 1 W).toNNReal, fun u G _ hu hGp => ?_⟩
  have hle : volume.restrict (ball x ρ) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono hball le_rfl
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)).trans
    (ENNReal.le_coe_mul_add_of_le_mul_add_mul hW
      (h hρ hball (ha.mono_measure hle) hA (fun y hy => ?_) u G hu (hGp.mono_measure hle)).2
      (eLpNorm_mono_measure _ hle) (eLpNorm_mono_measure _ hle))
  -- `«E»` names the lemma's type argument, since `E` is a local notation token in this file.
  exact (dist_eq_norm («E» := E →L[ℝ] E →L[ℝ] ℝ) _ _).ge.trans
    (hε₁a (hball hy) (ball_subset_ball (min_le_left _ _) hy)).le

/-- *The local estimate at a frontier point*, where {lean}`Ω` is the region above a $`C^1` graph and
the coefficients are continuous up to the boundary. -/
private theorem exists_hasLocalGradientLpEstimate_of_graph {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {Ω : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict Ω)) {x : E}
    (hcont : ContinuousWithinAt a Ω x) {lam Lam : ℝ}
    (hA : UniformlyEllipticOn univ (fun _ : E => a x) lam Lam) (hx : x ∈ frontier (Ω : Set E))
    {ν : E} {γ : E → ℝ} {K : ℝ≥0} {r : ℝ} (hν : ‖ν‖ = 1) (hγ : ContDiff ℝ 1 γ)
    (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z) (hK : ∀ z, ‖fderiv ℝ γ z‖ ≤ K) (hr : 0 < r)
    (hpatch : ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ}) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, HasLocalGradientLpEstimate p Ω a x r C := by
  obtain ⟨C₀, δ, θ, hδ, hθ, h⟩ :=
    exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph (n := n) hp hp_top
      lam Lam K
  have hxγ : γ x = ⟪x, ν⟫_ℝ := apply_eq_inner_of_mem_frontier isOpen_ball
    (norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero)) hγ.continuous.continuousOn hγν hpatch
    (mem_ball_self hr) hx
  have hε₁ : ∃ ε > 0, ∀ y : E, dist y x < ε → dist (fderiv ℝ γ y) (fderiv ℝ γ x) < δ :=
    Metric.continuous_iff.1 (hγ.continuous_fderiv one_ne_zero) x δ hδ
  obtain ⟨ε₁, hε₁, hε₁γ⟩ := hε₁
  obtain ⟨ε₂, hε₂, hε₂a⟩ := (Metric.continuousWithinAt_iff (β := E →L[ℝ] E →L[ℝ] ℝ)).1
    hcont.matrixBilinearForm δ hδ
  set ρ := min r (min ε₁ ε₂)
  have hρ : 0 < ρ := lt_min hr (lt_min hε₁ hε₂)
  have hρr : ρ ≤ r := min_le_left _ _
  have hρ₁ : ρ ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₂ : ρ ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hΩ (y : E) (hy : y ∈ ball x ρ) : y ∈ Ω ↔ γ y < ⟪y, ν⟫_ℝ :=
    mem_iff_lt_inner_of_inter_eq hpatch (ball_subset_ball hρr hy)
  set W := volume (ball x ρ) ^ (p.toReal⁻¹ - 2⁻¹)
  have hW : W ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos volume x hρ).ne' measure_ball_lt_top.ne
  refine ⟨θ * ρ, mul_pos hθ hρ, C₀ * (max 1 W).toNNReal, fun u G hu0 hu hGp => ?_⟩
  have hle : volume.restrict ((Ω : Set E) ∩ ball x ρ) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono inter_subset_left le_rfl
  refine ENNReal.le_coe_mul_add_of_le_mul_add_mul hW
    (h hν (hγ.differentiable one_ne_zero) hγν hK hxγ hρ hΩ
      (ha.mono_measure hle) hA (fun y hy => ?_) (fun y hy hyΩ => ?_) u G hu
      (fun χ hχ hχc _ => W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hχ hχc hu0)
      (hGp.mono_measure hle)).2
    (eLpNorm_mono_measure _ hle) (eLpNorm_mono_measure _ hle)
  · have hy' := hε₁γ y (lt_of_lt_of_le (mem_ball.1 hy) hρ₁)
    rw [dist_eq_norm] at hy'
    exact hy'.le
  · exact (dist_eq_norm («E» := E →L[ℝ] E →L[ℝ] ℝ) _ _).ge.trans
      (hε₂a hyΩ (ball_subset_ball hρ₂ hy)).le

/-- *The local estimate at every point of the closure.* -/
private theorem exists_hasLocalGradientLpEstimate_of_mem_closure {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {Ω : Opens E}
    (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) {x : E}
    (hx : x ∈ closure (Ω : Set E)) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, HasLocalGradientLpEstimate p Ω a x r C := by
  have hA : UniformlyEllipticOn univ (fun _ : E => a x) lam Lam :=
    uniformlyEllipticOn_iff.2
      ⟨hell.pos, hell.le, fun _ _ => (uniformlyEllipticOn_iff.1 hell).2.2 hx⟩
  by_cases hxΩ : x ∈ (Ω : Set E)
  · exact exists_hasLocalGradientLpEstimate_of_mem hp hp_top ha (hcont x hx) hA hxΩ
  · have hxf : x ∈ frontier (Ω : Set E) := ⟨hx, by rwa [Ω.isOpen.interior_eq]⟩
    obtain ⟨ν, γ, K, r, hν, hγ, hγν, hK, hr, hpatch⟩ := hasC1GraphBoundary_iff.1 hbdry x hxf
    exact exists_hasLocalGradientLpEstimate_of_graph hp hp_top ha (hcont x hx) hA hxf hν hγ hγν
      hK hr hpatch

/-- *The covering argument.* Finitely many of the local estimates cover the compact closure of
{lean}`Ω`, which bounds $`\|\nabla u\|_{L^p(\Omega)}` by
$`C (\|G\|_{L^p(\Omega)} + \|\nabla u\|_{L^2(\Omega)})`. -/
private theorem exists_eLpNorm_gradient_le_eLpNorm_two_of_contDiff_graph {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      MemLp G p (volume.restrict Ω) →
      eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤
        C * (eLpNorm G p (volume.restrict Ω) + eLpNorm (W1p.gradient u) 2 (volume.restrict Ω)) := by
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.exists_forall_eLpNorm_restrict_le_mul subset_closure
    (one_le_two.trans hp.le) (f := fun i : W1p volume Ω 2 × (E → E) => W1p.gradient i.1)
    (P := fun i => i.1 ∈ w1p0Submodule volume Ω 2 ∧
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 i.1 (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, ⟪i.2 x, ∇ (φ : E → ℝ) x⟫_ℝ) ∧ MemLp i.2 p (volume.restrict Ω))
    (N := fun i => eLpNorm i.2 p (volume.restrict Ω) +
      eLpNorm (W1p.gradient i.1) 2 (volume.restrict Ω)) fun x hx => by
    obtain ⟨r, hr, C, hC⟩ :=
      exists_hasLocalGradientLpEstimate_of_mem_closure hp hp_top hbdry ha hcont hell hx
    exact ⟨ball x r, ball_mem_nhds x hr, C, fun i ⟨hu0, hu, hGp⟩ => hC i.1 i.2 hu0 hu hGp⟩
  exact ⟨C, fun u G hu0 hu hGp => hC (u, G) ⟨hu0, hu, hGp⟩⟩

/-- *Global $`W^{1,p}` regularity on a bounded domain with $`C^1` boundary.* Let $`2 < p < \infty`
and let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1` graph boundary
({name}`Set.HasC1GraphBoundary`): near each frontier point $`x`, inside a ball $`B(x, r)`, {lean}`Ω`
is the region $`\{z \mid \gamma(z) < \langle z, \nu\rangle\}` above the graph of a $`C^1` function
$`\gamma` with bounded derivative, invariant under translation along a unit vector $`\nu`. Let
{lean}`a` be measurable on {lean}`Ω`, uniformly elliptic with constants $`\lambda, \Lambda` on
$`\operatorname{closure}(\Omega)`, not necessarily symmetric, and continuous within {lean}`Ω` at
every point of $`\operatorname{closure}(\Omega)`. There is a constant $`C` such that every
$`u \in H^1_0(\Omega)` solving $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in
{lean}`Ω`, that is
$`\int_{\Omega} \langle a \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle`
for every test function $`\varphi`, with $`G \in L^p(\Omega)`, has $`\nabla u \in L^p(\Omega)` and

$`\|\nabla u\|_{L^p(\Omega)} \le C \|G\|_{L^p(\Omega)}`.

The constant depends on {lean}`Ω`, its boundary charts, {lean}`p`, $`\lambda`, $`\Lambda` and
{lean}`a`, but not on $`u` or $`G`. Nothing is assumed about the integrability of $`u` or
$`\nabla u` beyond $`u \in H^1_0(\Omega)`: the membership $`\nabla u \in L^p(\Omega)` is part of the
conclusion. -/
theorem exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      MemLp G p (volume.restrict Ω) →
      MemLp (W1p.gradient u) p (volume.restrict Ω) ∧
        eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤ C * eLpNorm G p (volume.restrict Ω) := by
  obtain ⟨C₀, h⟩ :=
    exists_eLpNorm_gradient_le_eLpNorm_two_of_contDiff_graph hp hp_top hΩ hbdry ha hcont hell
  -- The factor `|Ω|^(1/2 - 1/p) / λ` of the energy estimate.
  set V : ℝ≥0 := (volume (Ω : Set E) ^ (2⁻¹ - p.toReal⁻¹) * (ENNReal.ofReal lam)⁻¹).toNNReal
  refine ⟨C₀ * (1 + V), fun u G hu0 hu hGp => ?_⟩
  -- The energy estimate `‖∇u‖_{L²(Ω)} ≤ ‖G‖_{L²(Ω)} / λ`, and Hölder's inequality on `Ω`.
  have hw : eLpNorm (W1p.gradient u) 2 (volume.restrict Ω) ≤ V * eLpNorm G p (volume.restrict Ω) :=
    UniformlyEllipticOn.eLpNorm_gradient_two_le_toNNReal_mul_eLpNorm_of_mem_w1p0Submodule
      (hell.mono_set subset_closure) ha hΩ.measure_lt_top.ne hu0 hu hp.le hGp
  -- The bound implies `∇u ∈ Lᵖ(Ω)`, since `G ∈ Lᵖ(Ω)`.
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp).ne'
  refine (and_iff_right_of_imp fun hle => (memLp_iff_eLpNorm_of_ne_zero hp0).2
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hGp.eLpNorm_lt_top))).2 ?_
  calc eLpNorm (W1p.gradient u) p (volume.restrict Ω)
      ≤ C₀ * (eLpNorm G p (volume.restrict Ω) + eLpNorm (W1p.gradient u) 2 (volume.restrict Ω)) :=
        h u G hu0 hu hGp
    _ ≤ C₀ * (eLpNorm G p (volume.restrict Ω) + V * eLpNorm G p (volume.restrict Ω)) := by gcongr
    _ = ((C₀ * (1 + V) : ℝ≥0) : ℝ≥0∞) * eLpNorm G p (volume.restrict Ω) := by
        rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one]
        ring

end Global

end PDE

end TauCeti
