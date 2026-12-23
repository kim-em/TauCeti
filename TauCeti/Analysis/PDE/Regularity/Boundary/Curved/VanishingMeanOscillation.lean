/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.PDE.Ellipticity.Perturbation
import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp.Coefficients
import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp.Flattening
import TauCeti.Analysis.PDE.Regularity.Boundary.VanishingMeanOscillation
import TauCeti.Analysis.Sobolev.W1p.Shear
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`W^{1,p}` estimate up to a $`C^1` boundary for coefficients of small mean oscillation

Let $`a` be a measurable coefficient matrix on $`\mathbb{R}^{n+1}`, bounded by $`\Lambda`, neither
symmetric nor continuous in general, and of small mean oscillation below a radius $`r_0`: on every
ball $`B` of radius at most $`r_0` some constant matrix $`A`, uniformly elliptic with constants
$`0 < \lambda \le \Lambda`, has mean deviation $`⨍_B \|a - A\| \le \delta` from $`a`. Uniformly
elliptic coefficients of vanishing mean oscillation satisfy this for every $`\delta > 0` once $`r_0`
is small. Let $`\nu` be a unit vector and let $`\gamma : \mathbb{R}^{n+1} \to \mathbb{R}` be
differentiable, invariant under translation along $`\nu`, with $`\|D\gamma\| \le K`, and let $`x_0`
lie on its graph. Let $`\Omega` be open and agree inside $`B(x_0, \rho)`, $`\rho \le r_0`, with the
region $`\{\gamma(x) < \langle x, \nu \rangle\}` above the graph, and let $`D\gamma` be within
$`\delta` of $`D\gamma(x_0)` on $`B(x_0, \rho)`, as it is for small $`\rho` when $`\gamma` is
$`C^1`. Let $`u \in H^1(\Omega)` solve

$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` in $`\Omega`

and vanish on the curved boundary portion, in the sense that $`\chi u \in H^1_0(\Omega)` for every
smooth $`\chi` compactly supported in $`B(x_0, \rho)`. This file proves the $`W^{1,p}` estimate up
to the curved boundary portion, $`2 < p < \infty`: if $`u`, $`\nabla u`,
$`G \in L^p(\Omega \cap B(x_0, \rho))`, then

$`\|\nabla u\|_{L^p(\Omega \cap B(x_0, \theta\rho))} \le`
$`C (\|G\|_{L^p(\Omega \cap B(x_0, \rho))} + |B(x_0, \rho)|^{1/p - 1/2} \|\nabla u\|_{L^2(\Omega \cap B(x_0, \rho))})`

({forward}`TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_graph`), with $`C`,
$`\theta` and the threshold $`\delta` depending only on $`n`, $`p`, $`\lambda`, $`\Lambda` and $`K`.
It is the curved counterpart of the estimate near a flat boundary portion
{name}`TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le`. The memberships $`u`,
$`\nabla u \in L^p(\Omega \cap B(x_0, \rho))` are a priori assumptions; no norm of $`u` itself
enters the right-hand side. The global $`W^{1,p}` estimate on a bounded domain with $`C^1` boundary,
without a priori assumptions, is
{name (scope := "TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.Regularity")}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`,
read from the theorem of Byun and Wang on Reifenberg-flat domains.

Dividing $`a` and $`G` by $`\lambda` does not change the solutions, turns the ellipticity constants
of the frozen matrices into $`1, \Lambda / \lambda` and a mean deviation $`\delta \lambda` into
$`\delta`. So the estimate also holds with $`C`, $`\theta` and $`\delta` depending on $`\lambda` and
$`\Lambda` only through a bound $`\operatorname{ratio}` for $`\Lambda / \lambda`, once the mean
deviation is measured as $`⨍_B \|a - A\| \le \delta \lambda` and the datum enters as
$`\|G\|_{L^p} / \lambda`
({forward}`TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_graph_of_le_mul`).

## The argument

The shear $`\Phi = ` {name}`TauCeti.shearAlong` $`(\gamma, \nu)`, $`\Phi y = y + \gamma y \nu`,
preserves volume, is $`(1 + K)`-Lipschitz together with its inverse $`\Psi`, and carries the
half-space $`H = \{0 < \langle y, \nu \rangle\}` onto the region above the graph. As in the estimate
for coefficients close to a constant matrix,
{name (scope := "TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp")}`TauCeti.PDE.exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph`,
the function $`v = u \circ \Phi` solves the transformed equation
$`-\partial_i(a'^{ij} \partial_j v) = -\operatorname{div} G'` in
$`U' = \Phi^{-1}(\Omega \cap B(x_0, \rho))`, which agrees with $`H` inside the ball of radius $`2R`,
$`R = \rho / (4 (1 + K))`, about $`\Psi x_0`, and it vanishes on the flat boundary portion there.
Here $`a'(y) = D\Psi(\Phi(y))\, a(\Phi(y))\, D\Psi(\Phi(y))^T`.

The estimate near a flat boundary portion needs a coefficient of small mean oscillation on every
ball of the whole space, while $`a'` is controlled only where $`D\gamma` is close to
$`D\gamma(x_0)`. So $`a'` is kept on $`\Phi^{-1}(B(x_0, \rho))`, which contains $`U'`, and replaced
elsewhere by $`a \circ \Phi` transformed with $`D\Psi` frozen at $`x_0`
({name}`TauCeti.PDE.exists_eqOn_pullbackPrincipal_and_norm_sub_le`). On a ball $`B(c, r)` this field
deviates in mean from $`D\Psi(x_0)\, A\, D\Psi(x_0)^T`, for the matrix $`A` frozen on
$`B(\Phi c, (1 + K) r)`, by a multiple of the tolerance
({name}`TauCeti.PDE.uniformlyEllipticOn_pullbackPrincipal_and_setAverage_le_of_shearAlong`), since
$`\Phi` maps $`B(c, r)` into $`B(\Phi c, (1 + K) r)` and preserves volume. Its mean oscillation is
therefore small below the radius $`r_0 / (1 + K)`, which is at least $`4R`. The flat estimate on
$`B(\Psi x_0, R)` then applies to $`v`, and the norms are carried back by the shear, with
$`B(x_0, \theta\rho)` mapped into $`B(\Psi x_0, R / 2)`.

## Main declarations

* {forward}`TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_graph`: the
  $`W^{1,p}` estimate near a curved boundary portion for coefficients of small mean oscillation.

## References

* N. V. Krylov, _Parabolic and elliptic equations with VMO coefficients_, Comm. Partial
  Differential Equations *32* (2007), 453–475.
* S.-S. Byun, L. Wang, _Elliptic equations with BMO coefficients in Reifenberg domains_, Comm.
  Pure Appl. Math. *57* (2004), 1283–1310.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 6.2 (flattening the boundary).
-/

public section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Distributions Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

section Shear

variable {γ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {ν : EuclideanSpace ℝ (Fin (n + 1))} {K : ℝ≥0}

/-- *A flattened coefficient of small mean oscillation.* Let {lean}`a` be bounded by $`\Lambda` and
have mean deviation at most {lean}`δ` from a constant matrix, uniformly elliptic with constants
$`\lambda, \Lambda`, on every ball of radius at most {lean}`r₀`, and let $`D\gamma` be within
{lean}`δ` of $`D\gamma(x_0)` on $`B(x_0, \rho)`. Then some measurable $`b`, equal on
$`\Phi^{-1}(B(x_0, \rho))` to the coefficient $`a'` transformed by the shear
$`\Phi = \operatorname{shearAlong}(\gamma, \nu)`, is bounded by $`(1 + K)^{n+3} \Lambda` and has
mean deviation at most $`(2 (1 + K)^{n+3} + 2 |\Lambda| (1 + K)) \delta` from a constant matrix,
uniformly elliptic with constants $`\lambda / (1 + K)^2` and $`(1 + K)^{n+3} \Lambda`, on every ball
of radius at most $`r_0 / (1 + K)`. Off $`\Phi^{-1}(B(x_0, \rho))`, $`b` is $`a \circ \Phi`
transformed with the derivative of the chart frozen at {lean}`x₀`. -/
private theorem exists_eqOn_pullbackPrincipal_and_forall_setAverage_le (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a volume) {lam Lam : ℝ}
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {r₀ δ : ℝ} (hδ : 0 ≤ δ)
    (hosc : ∀ (c : E) (r : ℝ), 0 < r → r ≤ r₀ →
      ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
          ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ)
    {x₀ : E} {ρ : ℝ} (hγs : ∀ x ∈ ball x₀ ρ, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) :
    ∃ b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      EqOn b (pullbackPrincipal (shearAlong γ ν) a) (shearAlong γ ν ⁻¹' ball x₀ ρ) ∧
      AEStronglyMeasurable b volume ∧
      (∀ y, ‖matrixBilinearForm (b y)‖ ≤
        (1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam) ∧
      ∀ (c : E) (r : ℝ), 0 < r → r ≤ r₀ / (1 + K) →
        ∃ A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
          UniformlyEllipticOn (ball c r) (fun _ => A') (1 * lam / (1 + K) ^ 2)
            ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam) ∧
          ⨍ y in ball c r, ‖matrixBilinearForm (b y) - matrixBilinearForm A'‖ ≤
            (2 * (1 + K) ^ 2 * (1 + K) ^ (n + 1) + 2 * |Lam| * (1 + K)) * δ := by
  have hK1 : (0 : ℝ) < 1 + K := by positivity
  have hmp := measurePreserving_shearAlong (ν := ν) volume hγ.continuous.measurable hγν
  obtain ⟨b, hbeq, hbm, hbbd, hbA⟩ := exists_eqOn_pullbackPrincipal_and_norm_sub_le hν.le hγ hγν hK
    (Ω := univ) (H := univ) (subset_univ _) (by simpa using hmp) ha.restrict (fun x _ => hbd x)
    measurableSet_ball hδ hγs
  refine ⟨b, hbeq, by simpa using hbm, fun y => hbbd y (by simp), fun c r hr hrr₀ => ?_⟩
  -- Freeze `a` on the ball about `Φ c` of radius `(1 + K) r ≤ r₀`, which contains `Φ(B(c, r))`.
  obtain ⟨A, hA, havg⟩ := hosc (shearAlong γ ν c) ((1 + K) * r) (by positivity)
    (by rwa [le_div_iff₀ hK1, mul_comm] at hrr₀)
  obtain ⟨hA', havg'⟩ := uniformlyEllipticOn_pullbackPrincipal_and_setAverage_le_of_shearAlong hν.le
    hγ hγν hK (Ω := univ) (H := univ) (δ := δ) preimage_univ.ge MeasurableSet.univ ha.restrict
    (fun x _ => hbd x) hbA hr
    (by rw [inter_univ]; linarith [measureReal_nonneg (μ := volume) (s := ball c r)]) hA
    (by rw [inter_univ]; exact havg)
  rw [inter_univ] at havg'
  exact ⟨_, hA', havg'.trans_eq (by ring)⟩

/-- *The flattened local data in $`L^p`.* If {lean}`v` has value $`u \circ \Phi` and gradient
$`D\Phi^* (\nabla u \circ \Phi)` on $`U' = \Phi^{-1}(S)`, for the shear
$`\Phi = \operatorname{shearAlong}(\gamma, \nu)` with $`\|D\gamma\| \le K`, and
$`u, \nabla u \in L^p(S)`, then $`v, \nabla v \in L^p(t)` for every $`t \subseteq U'`. -/
private theorem memLp_value_and_memLp_gradient_of_shearAlong (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω U' : Opens E} {S t : Set E} (hS : MeasurableSet S)
    (hU' : (U' : Set E) = shearAlong γ ν ⁻¹' S) (ht : t ⊆ U') {p : ℝ≥0∞} {u : W1p volume Ω 2}
    {v : W1p volume U' 2}
    (hv_val : ∀ᵐ y ∂volume.restrict U', W1p.value v y = W1p.value u (shearAlong γ ν y))
    (hv_grad : ∀ᵐ y ∂volume.restrict U', W1p.gradient v y =
      (fderiv ℝ (shearAlong γ ν) y).adjoint (W1p.gradient u (shearAlong γ ν y)))
    (hvp : MemLp (W1p.value u) p (volume.restrict S))
    (hgp : MemLp (W1p.gradient u) p (volume.restrict S)) :
    MemLp (W1p.value v) p (volume.restrict t) ∧
      MemLp (W1p.gradient v) p (volume.restrict t) := by
  have htS : t ⊆ shearAlong γ ν ⁻¹' S := hU' ▸ ht
  have htU' : volume.restrict t ≤ volume.restrict U' := Measure.restrict_mono ht le_rfl
  obtain ⟨hvp', -⟩ := memLp_and_eLpNorm_restrict_le_of_ae_norm_le_comp_shearAlong
    hγ.continuous.measurable hγν hS htS hvp
    ((Lp.aestronglyMeasurable (W1p.value v)).mono_measure htU') (c := 1)
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset ht hv_val] with y hy
      rw [hy, one_mul])
  obtain ⟨hgp', -⟩ := W1p.memLp_gradient_and_eLpNorm_le_of_shearAlong hν.le hγ hγν hK hS ht htS
    hv_grad hgp
  exact ⟨hvp', hgp'⟩

/-- *The flattened local problem.* Let $`u \in H^1(\Omega)` solve
$`-\operatorname{div}(a \nabla u) = -\operatorname{div}(G)` weakly in {lean}`Ω`, with {lean}`a`
bounded by $`\Lambda`, and let {lean}`b` agree on $`\Phi^{-1}(B(x_0, \rho))` with the coefficient
$`a'` transformed by the shear $`\Phi = \operatorname{shearAlong}(\gamma, \nu)`,
$`\|D\gamma\| \le K`. Some $`v \in H^1(U')`, $`U' = \Phi^{-1}(\Omega \cap B(x_0, \rho))`, has value
$`u \circ \Phi` and gradient $`D\Phi^* (\nabla u \circ \Phi)` and solves
$`-\operatorname{div}(b \nabla v) = -\operatorname{div}(G')` weakly in {lean}`U'`, for the
transformed drift $`G'`. If {lean}`u`, $`\nabla u`, $`G \in L^p(\Omega \cap B(x_0, \rho))`,
$`2 \le p`, then $`v`, $`\nabla v`, $`G' \in L^p(t)` for every $`t \subseteq U'`, with
$`\|G'\|_{L^p(t)} \le (1 + K) \|G\|_{L^p(\Omega \cap B(x_0, \rho))}` and
$`\|\nabla v\|_{L^2(t)} \le (1 + K) \|\nabla u\|_{L^2(\Omega \cap B(x_0, \rho))}`. -/
private theorem exists_w1p_energyFormH1_eq_and_memLp_of_shearAlong (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω U' : Opens E} {x₀ : E} {ρ : ℝ}
    (hU' : (U' : Set E) = shearAlong γ ν ⁻¹' ((Ω : Set E) ∩ ball x₀ ρ)) {t : Set E} (ht : t ⊆ U')
    {p : ℝ≥0∞} (hp : 2 ≤ p) {a b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a volume) {Lam : ℝ} (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (hbeq : EqOn b (pullbackPrincipal (shearAlong γ ν) a) (shearAlong γ ν ⁻¹' ball x₀ ρ))
    {u : W1p volume Ω 2} {G : E → E}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ)
    (hvp : MemLp (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)))
    (hgp : MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)))
    (hGp : MemLp G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ))) :
    ∃ v : W1p volume U' 2,
      (∀ᵐ y ∂volume.restrict U', W1p.value v y = W1p.value u (shearAlong γ ν y)) ∧
      (∀ᵐ y ∂volume.restrict U', W1p.gradient v y =
        (fderiv ℝ (shearAlong γ ν) y).adjoint (W1p.gradient u (shearAlong γ ν y))) ∧
      (∀ φ : 𝓓(U', ℝ), energyFormH1 b 0 0 v (W1p.ofTestFunctionₗ volume U' 2 φ) =
        ∫ y in U', ⟪pullbackDrift (shearAlong γ ν) G y, ∇ (φ : E → ℝ) y⟫_ℝ) ∧
      MemLp (W1p.value v) p (volume.restrict t) ∧ MemLp (W1p.gradient v) p (volume.restrict t) ∧
      MemLp (pullbackDrift (shearAlong γ ν) G) p (volume.restrict t) ∧
      eLpNorm (pullbackDrift (shearAlong γ ν) G) p (volume.restrict t) ≤
        ENNReal.ofReal (1 + K) * eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) ∧
      eLpNorm (W1p.gradient v) 2 (volume.restrict t) ≤ ENNReal.ofReal (1 + K) *
        eLpNorm (W1p.gradient u) 2 (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) := by
  obtain ⟨v, hv_val, hv_grad, hv_eq, -, hG'p, hG', hgv₂⟩ :=
    exists_w1p_value_gradient_and_energyFormH1_eq_of_shearAlong hν.le hγ hγν hK hU' ht hp
      (abs_nonneg Lam) ha.restrict (fun x _ => (hbd x).trans (le_abs_self Lam)) hu hGp
  obtain ⟨hvp', hgp'⟩ := memLp_value_and_memLp_gradient_of_shearAlong hν hγ hγν hK
    (Ω.isOpen.measurableSet.inter measurableSet_ball) hU' ht hv_val hv_grad hvp hgp
  refine ⟨v, hv_val, hv_grad, fun φ => ?_, hvp', hgp', hG'p, hG', hgv₂⟩
  -- `b` is the transformed coefficient on `U'`.
  rw [← hv_eq φ]
  refine energyFormH1_congr_ae ((ae_restrict_mem U'.isOpen.measurableSet).mono fun y hy => ?_)
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl _ _
  rw [hU'] at hy
  exact hbeq hy.2

end Shear

/-- *The $`W^{1,p}` estimate near a curved boundary portion for coefficients of small mean
oscillation below a radius.* Let $`2 < p < \infty`, $`0 < \lambda \le \Lambda` and $`K \ge 0`. There
are constants $`C`, $`\delta > 0` and $`\theta > 0`, depending only on {lean}`n`, {lean}`p`,
$`\lambda`, $`\Lambda` and {lean}`K`, with the following property. Let $`a` be a measurable
coefficient matrix on $`\mathbb{R}^{n+1}`, bounded by $`\Lambda`, such that on every ball $`B` of
radius at most $`r_0` some constant matrix $`A`, uniformly elliptic with constants
$`\lambda, \Lambda`, has mean deviation $`⨍_B \|a - A\| \le \delta` from $`a`. Let $`\nu` be a unit
vector, let $`\gamma` be differentiable, invariant under translation along $`\nu`, with
$`\|D\gamma\| \le K`, and let $`x_0` lie on its graph, $`\gamma(x_0) = \langle x_0, \nu \rangle`.
Let $`\Omega` be open and agree inside $`B(x_0, \rho)`, $`\rho \le r_0`, with the region
$`\{\gamma(x) < \langle x, \nu \rangle\}` above the graph, and let $`D\gamma` be within $`\delta` of
$`D\gamma(x_0)` on $`B(x_0, \rho)`. Let $`u \in H^1(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in $`\Omega`, tested against test
functions, and vanish on the curved boundary portion: $`\chi u \in H^1_0(\Omega)` for every smooth
$`\chi` compactly supported in $`B(x_0, \rho)`. If $`u`, $`\nabla u` and $`G` lie in
$`L^p(\Omega \cap B(x_0, \rho))`, then

$`\|\nabla u\|_{L^p(\Omega \cap B(x_0, \theta\rho))} \le`
$`C (\|G\|_{L^p(\Omega \cap B(x_0, \rho))} + |B(x_0, \rho)|^{1/p - 1/2} \|\nabla u\|_{L^2(\Omega \cap B(x_0, \rho))})`.

The coefficients need be neither symmetric nor continuous. Nothing is assumed about the rest of
$`\partial\Omega`. This is the curved counterpart of the estimate near a flat boundary portion
{name}`TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le`. -/
theorem exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_graph {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        (∀ (c : E) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ {Ω : Opens E} {ν x₀ : E} {γ : E → ℝ} {ρ : ℝ},
          ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
          (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → γ x₀ = ⟪x₀, ν⟫_ℝ → 0 < ρ → ρ ≤ r₀ →
          (∀ x ∈ ball x₀ ρ, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) →
          (∀ x ∈ ball x₀ ρ, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        ∀ (u : W1p volume Ω 2) (G : E → E),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          (∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
            tsupport χ ⊆ ball x₀ ρ → ∃ v : W1p0 volume Ω 2,
              W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
                fun x => χ x * W1p.value u x) →
          MemLp (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
          MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
          MemLp G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
          eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ (θ * ρ))) ≤
            C * (eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) +
              volume (ball x₀ ρ) ^ (p.toReal⁻¹ - 2⁻¹) *
                eLpNorm (W1p.gradient u) 2 (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ))) := by
  obtain ⟨C₀, δ₀, hδ₀, hflat⟩ := exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le (n := n)
    hp hp_top (1 * lam / (1 + K) ^ 2) ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam)
  set D : ℝ := 2 * (1 + K) ^ 2 * (1 + K) ^ (n + 1) + 2 * |Lam| * (1 + K)
  have hD : 0 < D := by positivity
  set c₄ : ℝ≥0 := 4 * (1 + K)
  have hc₄ : (c₄ : ℝ) = 4 * (1 + K) := by simp [c₄]
  have hc₄1 : 1 ≤ c₄ := one_le_mul_of_one_le_of_one_le (by norm_num) le_self_add
  refine ⟨(1 + K) ^ 2 * C₀ * c₄ ^ (n + 1), δ₀ / D, min (1 / 2) 1 / (4 * (1 + K) ^ 2),
    div_pos hδ₀ hD, by positivity, ?_⟩
  intro a r₀ ha hbd hosc Ω ν x₀ γ ρ hν hγd hγν hK hx₀ hρ hρr₀ hΩ hγs u G hu hu0 hvp hgp hGp
  -- The flat side: `y₀ = Ψ x₀` on the hyperplane `{⟪y, ν⟫ = 0}`, the radius `R = ρ / (4 (1 + K))`,
  -- and `U' = Φ⁻¹(Ω ∩ B(x₀, ρ))`, which is the half-space `H` inside `B(y₀, 2R)`.
  set y₀ := shearAlong (-γ) ν x₀
  set R : ℝ := ρ / c₄
  have hR : 0 < R := by positivity
  have h4R : 4 * R * (1 + K) = ρ := by
    simp only [R, hc₄]
    field_simp
  obtain ⟨h2R, hθ1, hθR⟩ := Internal.one_add_mul_two_mul_div_eq_and_min_div_sq_mul_le K (1 / 2) hρ
  rw [← hc₄] at h2R hθR
  set U' : Opens E := ⟨shearAlong γ ν ⁻¹' ((Ω : Set E) ∩ ball x₀ ρ),
    (Ω.isOpen.inter isOpen_ball).preimage (differentiable_shearAlong hγd).continuous⟩
  let H : Opens E := ⟨{y | 0 < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  have hU'H : (U' : Set E) ∩ ball y₀ (2 * R) = (H : Set E) ∩ ball y₀ (2 * R) :=
    preimage_shearAlong_inter_ball_inter_ball_eq hν
      (lipschitzWith_of_norm_hasFDerivAt_le (fun x ↦ (hγd x).hasFDerivAt) hK) hγν hΩ (by linarith)
  -- The coefficient `b`: the transformed coefficient on `Φ⁻¹(B(x₀, ρ)) ⊇ U'`, of small mean
  -- oscillation below the radius `r₀ / (1 + K)`.
  obtain ⟨b, hbeq, hbm, hbbd, hbosc⟩ := exists_eqOn_pullbackPrincipal_and_forall_setAverage_le hν
    hγd hγν hK ha hbd (div_pos hδ₀ hD).le hosc hγs
  -- The flattened solution `v`, with value `u ∘ Φ` and gradient `DΦ* (∇u ∘ Φ)` on `U'`, solves the
  -- flattened equation with `b`; its norms on `U' ∩ B(y₀, R)`.
  obtain ⟨v, hv_val, hv_grad, hvb, hvp', hgp', hG'p, hG', hgv₂⟩ :=
    exists_w1p_energyFormH1_eq_and_memLp_of_shearAlong hν hγd hγν hK (U' := U') rfl
      (t := (U' : Set E) ∩ ball y₀ R) inter_subset_left hp.le ha hbd hbeq hu hvp hgp hGp
  -- The flat estimate on `B(y₀, R)`, below the radius `4R = ρ / (1 + K) ≤ r₀ / (1 + K)`.
  have hmain := hflat (a := b) (r₀ := r₀ / (1 + K)) hbm hbbd
    (fun c r hr hrr₀ => (hbosc c r hr hrr₀).imp fun _ h => ⟨h.1, h.2.trans_eq
      (mul_div_cancel₀ δ₀ hD.ne')⟩) (Ω := U') (H := H) (ν := ν) (y₀ := y₀) (c₀ := 0) (R := R)
    (fun h => by simp [h] at hν) (fun _ => Iff.rfl) (by simp [y₀, real_inner_shearAlong hν, hx₀])
    hR ((le_div_iff₀ (by positivity)).2 (h4R.trans_le hρr₀))
    hU'H v (pullbackDrift (shearAlong γ ν) G) hvb
    (fun χ hχ hχc hχs => exists_w1p0_value_ae_eq_mul_of_shearAlong hν.le hγd hγν hK hρ rfl hu0
      hv_val h2R.le hχ hχc hχs) hvp' hgp' hG'p
  -- Back to `Ω`, on `B(x₀, θρ)` with `(1 + K) θρ = R / 2`.
  have hX := eLpNorm_gradient_inter_ball_le_of_shearAlong hν.le hγd hγν hK (U' := U') rfl
    (s := R / 2) hθ1 (hθR.trans_eq (by rw [one_div, inv_mul_eq_div])) hv_grad p
  -- The norms carried back, with the volume factor of `B(y₀, R)`.
  exact Internal.le_mul_add_mul_of_le_ball_div hc₄1 hρ x₀ y₀ hX hmain hG' hgv₂

/-- *The $`W^{1,p}` estimate near a curved boundary portion for coefficients of small mean
oscillation below a radius, normalized by the ellipticity constant.* Let $`2 < p < \infty`, fix
{lean}`ratio` and $`K \ge 0`. There are constants $`C`, $`\delta > 0` and $`\theta > 0`, depending
only on {lean}`n`, {lean}`p`, {lean}`ratio` and {lean}`K`, with the following property. Let $`a` be
a measurable coefficient matrix on $`\mathbb{R}^{n+1}`, bounded by
$`\Lambda \le \operatorname{ratio} \cdot \lambda`, such that on every ball $`B` of radius at most
$`r_0` some constant matrix $`A`, uniformly elliptic with constants $`\lambda, \Lambda`, has mean
deviation $`⨍_B \|a - A\| \le \delta \lambda` from $`a`. Let $`\nu` be a unit vector, let $`\gamma`
be differentiable, invariant under translation along $`\nu`, with $`\|D\gamma\| \le K`, and let
$`x_0` lie on its graph. Let $`\Omega` be open and agree inside $`B(x_0, \rho)`, $`\rho \le r_0`,
with the region $`\{\gamma(x) < \langle x, \nu \rangle\}` above the graph, and let $`D\gamma` be
within $`\delta` of $`D\gamma(x_0)` on $`B(x_0, \rho)`. Let $`u \in H^1(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in $`\Omega`, tested against test
functions, and vanish on the curved boundary portion: $`\chi u \in H^1_0(\Omega)` for every smooth
$`\chi` compactly supported in $`B(x_0, \rho)`. If $`u`, $`\nabla u` and $`G` lie in
$`L^p(\Omega \cap B(x_0, \rho))`, then

$`\|\nabla u\|_{L^p(\Omega \cap B(x_0, \theta\rho))} \le`
$`C (\|G\|_{L^p(\Omega \cap B(x_0, \rho))} / \lambda + |B(x_0, \rho)|^{1/p - 1/2} \|\nabla u\|_{L^2(\Omega \cap B(x_0, \rho))})`.

Compare {name}`TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_graph`, whose
constants depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_graph_of_le_mul {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        Lam ≤ ratio * lam →
        (∀ (c : E) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ * lam) →
        ∀ {Ω : Opens E} {ν x₀ : E} {γ : E → ℝ} {ρ : ℝ},
          ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
          (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → γ x₀ = ⟪x₀, ν⟫_ℝ → 0 < ρ → ρ ≤ r₀ →
          (∀ x ∈ ball x₀ ρ, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) →
          (∀ x ∈ ball x₀ ρ, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        ∀ (u : W1p volume Ω 2) (G : E → E),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          (∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
            tsupport χ ⊆ ball x₀ ρ → ∃ v : W1p0 volume Ω 2,
              W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
                fun x => χ x * W1p.value u x) →
          MemLp (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
          MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
          MemLp G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
          eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ (θ * ρ))) ≤
            C * (ENNReal.ofReal lam⁻¹ *
                eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) +
              volume (ball x₀ ρ) ^ (p.toReal⁻¹ - 2⁻¹) *
                eLpNorm (W1p.gradient u) 2 (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ))) := by
  obtain ⟨C, δ, θ, hδ, hθ, h⟩ :=
    exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_graph (n := n) hp hp_top 1 ratio K
  refine ⟨C, δ, θ, hδ, hθ, fun {a r₀ lam Lam} ham hbd hratio hosc {Ω ν x₀ γ ρ} hν hγd hγν hK hx₀
    hρ hρr₀ hΩ hγs u G hu hu0 hvp hgp hGp => ?_⟩
  -- `λ > 0`: a frozen matrix exists on a ball of radius `r₀ ≥ ρ > 0`.
  obtain ⟨A, hA, -⟩ := hosc x₀ r₀ (hρ.trans_le hρr₀) le_rfl
  have hlam := hA.pos
  -- The estimate at the constants `1, ratio`, applied to `λ⁻¹ a` and `λ⁻¹ G`.
  have key := h (ham.const_smul lam⁻¹)
    (fun x => norm_matrixBilinearForm_inv_smul_le_of_le_mul hlam ((hbd x).trans hratio))
    (fun c r hr hrr₀ => (hosc c r hr hrr₀).imp' (lam⁻¹ • ·) fun _ =>
      uniformlyEllipticOn_inv_smul_and_setAverage_le_of_le_mul hratio)
    hν hγd hγν hK hx₀ hρ hρr₀ hΩ hγs u (lam⁻¹ • G)
    (fun φ => by
      simpa only [smul_zero] using
        energyFormH1_smul_coefficients_eq_integral_inner_of_eq lam⁻¹ (hu φ))
    hu0 hvp hgp (hGp.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at key

end PDE

end TauCeti
