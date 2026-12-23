/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Topology.MetricSpace.Holder
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Instances.Matrix
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith
import TauCeti.Analysis.Normed.Operator.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparison with the frozen-coefficient problem

Let $`u \in H^1(\Omega)` be a weak solution of the divergence-form equation

$`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div} G` in $`\Omega`,

tested against test functions, with a variable coefficient matrix $`a`, a vector field $`G` and a
scalar datum $`f`. On an open $`B \subseteq \Omega`, freeze the coefficients at a constant elliptic
matrix $`A`, typically $`A = a(x_0)` for a centre $`x_0`, and let $`w \in H^1(B)` be the weak
solution of the frozen problem $`-\partial_i(A^{ij} \partial_j w) = 0` in $`B` with the boundary
values of $`u`, $`u - w \in H^1_0(B)`. This file bounds the energy of the error $`u - w`: if
$`\|a(x) - A\| \le \varepsilon` on $`B`, $`A` has lower ellipticity constant $`\lambda`, and
$`H^1_0(B)` satisfies the Poincaré inequality $`\|v\|_{L^2(B)} \le P \|\nabla v\|_{L^2(B)}`, then

$`\lambda \|\nabla(u - w)\|_{L^2(B)} \le \varepsilon \|\nabla u\|_{L^2(B)} + \|G - c\|_{L^2(B)} + P \|f\|_{L^2(B)}`

for every constant $`c` such that $`G - c \in L^2(B)`. For $`\alpha`-Hölder coefficients and field
on an open set $`B \subseteq B(x_0, r)`, freezing at $`x_0` makes the first two terms of order
$`r^{\alpha}`, and the Poincaré constant of $`B` is at most $`2 r`:

$`\lambda \|\nabla(u - w)\|_{L^2(B)} \le r^{\alpha} ([a]_{\alpha} \|\nabla u\|_{L^2(B)} + [G]_{\alpha} |B|^{1/2}) + 2 r \|f\|_{L^2(B)}`.

This is the comparison step of Campanato's approach to the Schauder estimates for equations with
Hölder continuous coefficients. Squared, it bounds $`\int_B \|\nabla u - \nabla w\|^2` by
$`3 (1 + \omega) \lambda^{-2} (r^{2\alpha} ([a]_{\alpha}^2 \int_B \|\nabla u\|^2 + [G]_{\alpha}^2 r^{n+1}) + 4 r^2 \int_B f^2)`
on $`B = B(x_0, r)`, where $`\omega` is the volume of the unit ball. Together with the decay of
solutions of the frozen problem on concentric balls
({name (scope := "TauCeti.Analysis.PDE.Regularity.ConstantCoefficientDecay")}`TauCeti.PDE.setIntegral_ball_norm_sub_setAverage_sq_le_of_sum_smul_fderiv_fderiv_eq_zero`),
the coefficient term plays the role of the perturbation $`\varepsilon` in the iteration lemma
{name (scope := "TauCeti.Analysis.SpecificLimits.DecayIteration")}`TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add`
and the data terms that of its inhomogeneity. For $`a = 1`, $`A = 1` and $`f = 0` the coefficient
term vanishes and the estimate is the one behind
{name (scope := "TauCeti.Analysis.PDE.Regularity.GradientHolder")}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient`.

For $`f = 0`, keeping the local deviation $`\theta(x) = \|a(x) - A\|` in place of its supremum
$`\varepsilon` gives the sharper

$`\int_B \|\nabla u - \nabla w\|^2 \le (2 / \lambda^2) (\int_B \theta^2 \|\nabla u\|^2 + \int_B \|G - c\|^2)`,

whose coefficient term is small when $`\theta` is small in mean and $`\nabla u` is slightly more
than square integrable. This is the comparison step for coefficients of vanishing mean oscillation.

The coefficient oscillation is measured in the operator norm of the attached bilinear forms
{name}`TauCeti.PDE.matrixBilinearForm`, as in the Lipschitz hypothesis of whole-space $`H^2`
regularity.

## The argument

Since constants have zero divergence, $`u` satisfies
$`a(u, v) = \langle G - c, \nabla v \rangle_{L^2(B)} + \langle f, v \rangle_{L^2(B)}` on $`B`
against all of $`H^1_0(B)` ({name}`TauCeti.PDE.forall_energyFormH1_restrictL_eq_inner_add_inner`).
Adding $`-\partial_i((A - a)^{ij} \partial_j u)` to both sides, $`u` solves the frozen equation

$`-\partial_i(A^{ij} \partial_j u) = f - \operatorname{div}(G - c + (A - a) \nabla u)` on $`B`,

whose field is square integrable with norm at most
$`\|G - c\|_{L^2(B)} + \|\theta \nabla u\|_{L^2(B)}`, where $`\theta(x) = \|a(x) - A\|` and
$`\|\theta \nabla u\|_{L^2(B)} \le \varepsilon \|\nabla u\|_{L^2(B)}`, while the Poincaré inequality
bounds the pairing of $`f` with $`v \in H^1_0(B)` by $`P \|f\|_{L^2(B)} \|\nabla v\|_{L^2(B)}`. The
energy estimate for the replacement relative to the elliptic matrix $`A`
({name}`TauCeti.PDE.UniformlyEllipticOn.mul_norm_gradient_sub_le_add`) bounds
$`\lambda \|\nabla(u - w)\|_{L^2(B)}` by the sum of these.

## Main declarations

* {forward}`TauCeti.PDE.UniformlyEllipticOn.mul_norm_gradient_restrictL_sub_le`: the comparison
  estimate for a frozen elliptic matrix $`A` with $`\|a - A\| \le \varepsilon` on $`B`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.setIntegral_norm_gradient_sub_sq_le`: its squared form
  with the coefficient term weighted by the local deviation $`\|a(x) - A\|^2`.
* {forward}`TauCeti.PDE.aestronglyMeasurable_of_holderOnWith_matrixBilinearForm` and
  {forward}`TauCeti.PDE.memLp_energyIntegrand_of_holderOnWith`: inside a set on which $`a` is
  $`\alpha`-Hölder, $`a` is measurable and its energy integrands are essentially bounded where it is
  elliptic.
* {forward}`TauCeti.PDE.memLp_energyIntegrand_and_memLp_of_holderOnWith`: on an open set of finite
  measure, Hölder elliptic coefficients give an essentially bounded energy integrand and a
  bounded Hölder field is square integrable.
* {forward}`TauCeti.PDE.holderOnWith_continuousLinearMapOfBilin_flip_matrixBilinearForm`: for a
  constant vector $`p`, the field $`x \mapsto a(x) p`, written as a Riesz representative, is Hölder
  with constant $`K_a \|p\|`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_sub_mem_w1p0Submodule_mul_norm_gradient_sub_le`:
  on an open set inside a ball $`B(x_0, r)`, the replacement frozen at $`x_0` exists and its error
  is $`O(r^{\alpha})` for $`\alpha`-Hölder coefficients and field, plus $`2 r \|f\|_{L^2(B)}`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_frozen_setIntegral_norm_gradient_sub_sq_le`: the
  squared form of this estimate on a ball $`B(x_0, r)`,
  $`\int_{B_r} \|\nabla u - \nabla w\|^2 \le 3 (1 + \omega) (r^{2\alpha} ([a]_{\alpha}^2 \int_{B_r} \|\nabla u\|^2 + [G]_{\alpha}^2 r^{n+1}) + 4 r^2 \int_{B_r} f^2) / \lambda^2`.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Chapter 5 (Schauder estimates for equations with
  variable coefficients, by freezing the coefficients).
* Q. Han, F. Lin, _Elliptic Partial Differential Equations_, Chapter 3.
-/

public section

noncomputable section

open InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- The common step of the frozen comparison estimates. Since constants have zero divergence and
$`-\partial_i((A - a)^{ij} \partial_j u)` may be added to both sides, {lean}`u` solves the frozen
equation $`-\partial_i(A^{ij} \partial_j u) = f - \operatorname{div}(G - c + (A - a) \nabla u)` on
{lean}`B`, so if the pairing of {lean}`f` with $`v \in H^1_0(B)` is at most
$`L \|\nabla v\|_{L^2(B)}`, then the energy distance between {lean}`u` and the replacement is at
most the sum of the $`L^2(B)` norms of the two parts of the field and {lean}`L`. -/
private theorem UniformlyEllipticOn.exists_memLp_mul_norm_gradient_restrictL_sub_le
    {Omega B : Opens (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ} {lam Lam : ℝ}
    (hA : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) (fun _ => A) lam Lam)
    (hB : B ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : AEStronglyMeasurable a (mu.restrict B)) {ε : ℝ}
    (haA : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)),
      ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ ε)
    {u : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu + ∫ x in Omega, f x * φ x ∂mu)
    {c : EuclideanSpace ℝ ι} (hGc : MemLp (fun x => G x - c) 2 (mu.restrict B))
    (hf : MemLp f 2 (mu.restrict B)) {L : ℝ} (hL : 0 ≤ L)
    (hℓ : ∀ v : W1p0 mu B 2, |⟪hf.toLp, W1p.value (v : W1p mu B 2)⟫_ℝ| ≤
      L * ‖W1p.gradient (v : W1p mu B 2)‖)
    {w : W1p mu B 2} (huw : W1p.restrictL hB u - w ∈ w1p0Submodule mu B 2)
    (hw : ∀ v : W1p0 mu B 2, energyFormH1 (fun _ => A) 0 0 w (v : W1p mu B 2) = 0) :
    ∃ hD : MemLp (fun x => toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - a x)
        (W1p.gradient (W1p.restrictL hB u) x)) 2 (mu.restrict B),
      lam * ‖W1p.gradient (W1p.restrictL hB u - w)‖ ≤ ‖hGc.toLp‖ + ‖hD.toLp‖ + L := by
  have hBm := B.isOpen.measurableSet
  -- The coefficients are bounded on `B`, by `‖A‖ + |ε|`.
  have hbd : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ (a x *ᵥ ξ)| ≤ (‖matrixBilinearForm A‖ + |ε|) * ‖η‖ * ‖ξ‖ := fun x hx η ξ => by
    rw [← matrixBilinearForm_apply, ← Real.norm_eq_abs]
    refine ((matrixBilinearForm (a x)).le_opNorm₂ η ξ).trans ?_
    gcongr
    calc ‖matrixBilinearForm (a x)‖
        ≤ ‖matrixBilinearForm A‖ + ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ :=
          norm_le_norm_add_norm_sub' (matrixBilinearForm (a x)) (matrixBilinearForm A)
      _ ≤ ‖matrixBilinearForm A‖ + |ε| := by
          gcongr
          exact (haA x hx).trans (le_abs_self ε)
  have hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict B) :=
    memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) (by positivity) ha
      aestronglyMeasurable_const aestronglyMeasurable_const hbd (fun _ _ => by simp)
      (fun _ _ => by simp)
  -- The field `(A - a) ∇u` is square integrable on `B`, with norm at most `ε ‖∇u‖`.
  set D : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun x => toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - a x) (W1p.gradient (W1p.restrictL hB u) x)
  have hDbd : ∀ᵐ x ∂mu.restrict B, ‖D x‖ ≤ ε * ‖W1p.gradient (W1p.restrictL hB u) x‖ := by
    filter_upwards [ae_restrict_mem hBm] with x hx
    refine (norm_toEuclideanCLM_apply_le _ _).trans ?_
    gcongr
    rw [matrixBilinearForm_sub]
    exact (norm_sub_rev (matrixBilinearForm A) (matrixBilinearForm (a x))).trans_le (haA x hx)
  have hDm : AEStronglyMeasurable D (mu.restrict B) :=
    (continuous_uncurry_toEuclideanCLM (n := ι) (𝕜 := ℝ)).comp_aestronglyMeasurable
      (f := fun x => (A - a x, (W1p.gradient (W1p.restrictL hB u) x : EuclideanSpace ℝ ι)))
      ((aestronglyMeasurable_const.sub ha).prodMk (Lp.aestronglyMeasurable _))
  have hD : MemLp D 2 (mu.restrict B) :=
    (Lp.memLp (W1p.gradient (W1p.restrictL hB u))).of_le_mul hDm hDbd
  -- `u` solves the frozen equation on `B` with the field `G - c + (A - a) ∇u` and the datum `f`.
  have hF : ∀ v : W1p0 mu B 2,
      energyFormH1 (fun _ => A) 0 0 (W1p.restrictL hB u) (v : W1p mu B 2) =
        ⟪hGc.toLp + hD.toLp, W1p.gradient (v : W1p mu B 2)⟫_ℝ +
          ⟪hf.toLp, W1p.value (v : W1p mu B 2)⟫_ℝ := fun v => by
    have hv := forall_energyFormH1_restrictL_eq_inner_add_inner hB hcoeff hu hGc hf v
    rw [inner_add_left, add_right_comm, ← hv, energyFormH1_def, energyFormH1_def, L2.inner_def]
    refine (integral_congr_ae ?_).trans (integral_add
      (PDE.integrable_energyIntegrand_jetField hcoeff (W1p.restrictL hB u) (v : W1p mu B 2))
      (L2.integrable_inner _ _))
    filter_upwards [hD.coeFn_toLp] with x hx
    simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
      Pi.zero_apply, inner_zero_left, zero_mul, add_zero, hx, D, matrixBilinearForm_apply]
    rw [real_inner_comm, inner_toEuclideanCLM, sub_mulVec, dotProduct_sub]
    ring
  exact ⟨hD, (hA.mul_norm_gradient_sub_le_add aestronglyMeasurable_const huw hw
    (ℓ := fun v => ⟪hf.toLp, W1p.value (v : W1p mu B 2)⟫_ℝ) hL hℓ hF).trans
    (add_le_add_left (norm_add_le _ _) _)⟩

/-- *Comparison with the frozen problem.* Let $`u \in H^1(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div} G` weakly on $`\Omega`, tested against
test functions, let $`B \subseteq \Omega` be open, and let {lean}`A` be a constant matrix, uniformly
elliptic with lower constant $`\lambda`, with $`\|a(x) - A\| \le \varepsilon` for $`x \in B` in the
operator norm of the attached bilinear forms. Let $`f \in L^2(B)` and suppose that its pairing with
$`v \in H^1_0(B)` is at most $`L \|\nabla v\|_{L^2(B)}`; by the Poincaré inequality
$`\|v\|_{L^2(B)} \le P \|\nabla v\|_{L^2(B)}` one may take $`L = P \|f\|_{L^2(B)}`, and for $`f = 0`
one may take $`L = 0` on any open {lean}`B`. If $`w \in H^1(B)` has the boundary values of
{lean}`u`, $`u - w \in H^1_0(B)`, and solves the frozen problem
$`-\partial_i(A^{ij} \partial_j w) = 0` weakly on {lean}`B`, then for every constant {lean}`c` with
$`G - c \in L^2(B)`

$`\lambda \|\nabla(u - w)\|_{L^2(B)} \le \varepsilon \|\nabla u\|_{L^2(B)} + \|G - c\|_{L^2(B)} + L`.
-/
theorem UniformlyEllipticOn.mul_norm_gradient_restrictL_sub_le
    {Omega B : Opens (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ} {lam Lam : ℝ}
    (hA : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) (fun _ => A) lam Lam)
    (hB : B ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : AEStronglyMeasurable a (mu.restrict B)) {ε : ℝ}
    (haA : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)),
      ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ ε)
    {u : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu + ∫ x in Omega, f x * φ x ∂mu)
    {c : EuclideanSpace ℝ ι} (hGc : MemLp (fun x => G x - c) 2 (mu.restrict B))
    (hf : MemLp f 2 (mu.restrict B)) {L : ℝ} (hL : 0 ≤ L)
    (hℓ : ∀ v : W1p0 mu B 2, |⟪hf.toLp, W1p.value (v : W1p mu B 2)⟫_ℝ| ≤
      L * ‖W1p.gradient (v : W1p mu B 2)‖)
    {w : W1p mu B 2} (huw : W1p.restrictL hB u - w ∈ w1p0Submodule mu B 2)
    (hw : ∀ v : W1p0 mu B 2, energyFormH1 (fun _ => A) 0 0 w (v : W1p mu B 2) = 0) :
    lam * ‖W1p.gradient (W1p.restrictL hB u - w)‖ ≤
      ε * ‖W1p.gradient (W1p.restrictL hB u)‖ + ‖hGc.toLp‖ + L := by
  obtain ⟨hD, hest⟩ := hA.exists_memLp_mul_norm_gradient_restrictL_sub_le hB ha haA hu hGc hf
    hL hℓ huw hw
  have hDn : ‖hD.toLp‖ ≤ ε * ‖W1p.gradient (W1p.restrictL hB u)‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hD.coeFn_toLp, ae_restrict_mem B.isOpen.measurableSet] with x hx hxB
    rw [hx]
    refine (norm_toEuclideanCLM_apply_le _ _).trans ?_
    gcongr
    rw [matrixBilinearForm_sub]
    exact (norm_sub_rev (matrixBilinearForm A) (matrixBilinearForm (a x))).trans_le (haA x hxB)
  linarith

/-- *Comparison with the frozen problem, with a variable coefficient deviation.* Let
$`u \in H^1(\Omega)` solve $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly on
$`\Omega`, tested against test functions, let $`B \subseteq \Omega` be open, and let {lean}`A` be a
constant matrix, uniformly elliptic with lower constant $`\lambda`, such that the deviation
$`\theta(x) = \|a(x) - A\|`, in the operator norm of the attached bilinear forms, is bounded on
{lean}`B`. If $`w \in H^1(B)` has the boundary values of {lean}`u`, $`u - w \in H^1_0(B)`, and
solves the frozen problem $`-\partial_i(A^{ij} \partial_j w) = 0` weakly on {lean}`B`, then for
every constant {lean}`c` with $`G - c \in L^2(B)`

$`\int_B \|\nabla u - \nabla w\|^2 \le (2 / \lambda^2) (\int_B \theta^2 \|\nabla u\|^2 + \int_B \|G - c\|^2)`.

Unlike {name}`UniformlyEllipticOn.mul_norm_gradient_restrictL_sub_le`, the coefficient term weighs
$`\|\nabla u\|^2` by the local deviation $`\theta^2` rather than by its supremum, so it is small
whenever $`\theta` is small in mean and $`\nabla u` is slightly more than square integrable. This is
the form needed for coefficients of vanishing mean oscillation. -/
theorem UniformlyEllipticOn.setIntegral_norm_gradient_sub_sq_le
    {Omega B : Opens (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ} {lam Lam : ℝ}
    (hA : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) (fun _ => A) lam Lam)
    (hB : B ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : AEStronglyMeasurable a (mu.restrict B)) {ε : ℝ}
    (haA : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)),
      ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ ε)
    {u : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu)
    {c : EuclideanSpace ℝ ι} (hGc : MemLp (fun x => G x - c) 2 (mu.restrict B))
    {w : W1p mu B 2} (huw : W1p.restrictL hB u - w ∈ w1p0Submodule mu B 2)
    (hw : ∀ v : W1p0 mu B 2, energyFormH1 (fun _ => A) 0 0 w (v : W1p mu B 2) = 0) :
    ∫ x in B, ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 ∂mu ≤
      2 / lam ^ 2 * ((∫ x in B, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 *
        ‖W1p.gradient u x‖ ^ 2 ∂mu) + ∫ x in B, ‖G x - c‖ ^ 2 ∂mu) := by
  have hBm := B.isOpen.measurableSet
  have hlam : 0 < lam := hA.pos
  obtain ⟨hD, hest⟩ := hA.exists_memLp_mul_norm_gradient_restrictL_sub_le hB ha haA (f := 0)
    (fun φ => by simp [hu φ]) hGc (MemLp.zero (μ := mu.restrict B)) le_rfl
    (fun v => by simp [MemLp.toLp_zero]) huw hw
  rw [add_zero] at hest
  set θ : EuclideanSpace ℝ ι → ℝ := fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖
  have hgrad := W1p.gradient_restrictL_ae hB u
  -- The two parts of the field, measured in `L²(B)`.
  have hG2 : ‖hGc.toLp‖ ^ 2 = ∫ x in B, ‖G x - c‖ ^ 2 ∂mu := hGc.norm_toLp_sq
  -- Pointwise, `‖(A - a) ∇u‖ ≤ θ ‖∇u‖`, and `θ ≤ ε` on `B`.
  have hDx : ∀ᵐ x ∂mu.restrict B,
      ‖(hD.toLp : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x‖ ^ 2 ≤
        θ x ^ 2 * ‖W1p.gradient u x‖ ^ 2 := by
    filter_upwards [hD.coeFn_toLp, hgrad] with x hx hxg
    rw [hx, ← hxg, ← mul_pow]
    gcongr
    refine (norm_toEuclideanCLM_apply_le _ _).trans_eq ?_
    rw [matrixBilinearForm_sub, norm_sub_rev (matrixBilinearForm A)]
  have hθm : AEStronglyMeasurable
      (fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖) (mu.restrict B) :=
    aestronglyMeasurable_norm_matrixBilinearForm_sub ha A
  have hθb : ∀ᵐ x ∂mu.restrict B, ‖θ x ^ 2‖ ≤ ε ^ 2 := by
    filter_upwards [ae_restrict_mem hBm] with x hxB
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀
      (norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)) (haA x hxB) 2
  have hgradB : MemLp (fun x => (W1p.gradient u x : EuclideanSpace ℝ ι)) 2 (mu.restrict B) :=
    (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hB le_rfl)
  have hD2 : ‖hD.toLp‖ ^ 2 ≤ ∫ x in B, θ x ^ 2 * ‖W1p.gradient u x‖ ^ 2 ∂mu := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_mono_ae ((Lp.memLp hD.toLp).integrable_norm_pow two_ne_zero)
      ((hgradB.integrable_norm_pow two_ne_zero).bdd_mul (hθm.pow 2) hθb) hDx
  -- Square the energy estimate `λ ‖∇(u - w)‖ ≤ ‖G - c‖ + ‖(A - a) ∇u‖`.
  rw [W1p.setIntegral_norm_gradient_sub_sq_eq hB u w, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  calc _ = (lam * ‖W1p.gradient (W1p.restrictL hB u - w)‖) ^ 2 := by ring
    _ ≤ (‖hGc.toLp‖ + ‖hD.toLp‖) ^ 2 := pow_le_pow_left₀ (by positivity) hest 2
    _ ≤ 2 * (‖hGc.toLp‖ ^ 2 + ‖hD.toLp‖ ^ 2) := add_sq_le
    _ ≤ _ := by linarith

omit [DecidableEq ι] [mu.IsAddHaarMeasure] in
/-- On a measurable set {lean}`B` inside a set {lean}`S` on which the bilinear forms of {lean}`a`
are {lean}`α`-Hölder, with $`\alpha > 0`, the coefficient matrix {lean}`a` is almost everywhere
strongly measurable on {lean}`B`. -/
theorem aestronglyMeasurable_of_holderOnWith_matrixBilinearForm {B S : Set (EuclideanSpace ℝ ι)}
    (hB : MeasurableSet B) (hBS : B ⊆ S) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {α Ka : ℝ≥0}
    (hα : 0 < α) (haK : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) S) :
    AEStronglyMeasurable a (mu.restrict B) :=
  (continuousOn_of_continuousOn_matrixBilinearForm
    ((haK.continuousOn hα).mono hBS)).aestronglyMeasurable hB

omit [DecidableEq ι] in
/-- If the bilinear forms of {lean}`a` are {lean}`α`-Hölder with constant $`K_a` on {lean}`s`, then
for a constant vector {lean}`p` the field $`x \mapsto a(x) p`, the Riesz representative of
$`\eta \mapsto \eta^T a(x) p`, is {lean}`α`-Hölder on {lean}`s` with constant $`K_a \|p\|`. -/
theorem holderOnWith_continuousLinearMapOfBilin_flip_matrixBilinearForm
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {s : Set (EuclideanSpace ℝ ι)} {α Ka : ℝ≥0}
    (haK : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) s) (p : EuclideanSpace ℝ ι) :
    HolderOnWith (Ka * ‖p‖₊) α
      (fun x => continuousLinearMapOfBilin (matrixBilinearForm (a x)).flip p) s :=
  (toDual ℝ (EuclideanSpace ℝ ι)).symm.isometry.comp_holderOnWith (haK.clm_flip.clm_apply_const p)

omit [mu.IsAddHaarMeasure] in
/-- On an open set {lean}`B` inside a set {lean}`S` on which the bilinear forms of {lean}`a` are
{lean}`α`-Hölder, with $`\alpha > 0`, and on which {lean}`a` is uniformly elliptic, the energy
integrands of {lean}`a` are essentially bounded. -/
theorem memLp_energyIntegrand_of_holderOnWith {B : Opens (EuclideanSpace ℝ ι)}
    {S : Set (EuclideanSpace ℝ ι)} (hBS : (B : Set (EuclideanSpace ℝ ι)) ⊆ S)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam) {α Ka : ℝ≥0}
    (hα : 0 < α) (haK : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) S) :
    MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict B) :=
  memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) h.upper_nonneg
    (aestronglyMeasurable_of_holderOnWith_matrixBilinearForm B.isOpen.measurableSet hBS hα haK)
    aestronglyMeasurable_const aestronglyMeasurable_const (fun x hx => h.upper_bound hx)
    (fun _ _ => by simp) (fun _ _ => by simp)

omit [mu.IsAddHaarMeasure] in
/-- *Integrability of Hölder data on a piece of finite measure.* On an open set {lean}`D` of finite
measure inside {lean}`t`, a uniformly elliptic coefficient {lean}`a` that is Hölder on {lean}`t`
defines an essentially bounded energy integrand, and a field {lean}`G` that is Hölder and bounded on
{lean}`t` is square integrable. -/
theorem memLp_energyIntegrand_and_memLp_of_holderOnWith {α : ℝ≥0} (hα : 0 < α)
    {D : Opens (EuclideanSpace ℝ ι)} [IsFiniteMeasure (mu.restrict (D : Set (EuclideanSpace ℝ ι)))]
    {t : Set (EuclideanSpace ℝ ι)} (hDt : (D : Set (EuclideanSpace ℝ ι)) ⊆ t)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    {Ka : ℝ≥0} (hell : UniformlyEllipticOn t a lam Lam)
    (hKa : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) t)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {KG : ℝ≥0} {M : ℝ}
    (hG : HolderOnWith KG α G t) (hGM : ∀ x ∈ t, ‖G x‖ ≤ M) :
    MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict D) ∧
      MemLp G 2 (mu.restrict D) :=
  ⟨memLp_energyIntegrand_of_holderOnWith hDt (hell.mono_set hDt) hα hKa,
    MemLp.of_bound (((hG.continuousOn hα).mono hDt).aestronglyMeasurable
      D.isOpen.measurableSet) _
      ((ae_restrict_mem D.isOpen.measurableSet).mono fun x hx => hGM x (hDt hx))⟩

/-- *The replacement frozen at a centre.* Let $`u \in H^1(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div} G` weakly on
$`\Omega \subseteq \mathbb{R}^{n+1}`, tested against test functions, let $`B \subseteq \Omega` be
open with $`B \subseteq B(x_0, r)`, and let {lean}`a` be uniformly elliptic with constants
$`0 < \lambda \le \Lambda` on a set containing {lean}`x₀`. Suppose that on $`B(x_0, r)` the
coefficients are {lean}`α`-Hölder with constant $`K_a`, in the operator norm of the attached
bilinear forms, and {lean}`G` is {lean}`α`-Hölder with constant $`K_G`, where $`\alpha > 0`, and
that $`f \in L^2(B)`. Then there is $`w \in H^1(B)` with the boundary values of {lean}`u`,
$`u - w \in H^1_0(B)`, solving the problem $`-\partial_i(a(x_0)^{ij} \partial_j w) = 0` with
coefficients frozen at {lean}`x₀` weakly on {lean}`B`, such that

$`\lambda \|\nabla(u - w)\|_{L^2(B)} \le r^{\alpha} (K_a \|\nabla u\|_{L^2(B)} + K_G |B|^{1/2}) + 2 r \|f\|_{L^2(B)}`.

The replacement is unique, by
{name}`UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball`.
-/
theorem UniformlyEllipticOn.exists_sub_mem_w1p0Submodule_mul_norm_gradient_sub_le {n : ℕ}
    {Omega B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : UniformlyEllipticOn s a lam Lam)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ s) {r : ℝ} {α Ka KG : ℝ≥0} (hα : 0 < α)
    (haK : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ r))
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hGK : HolderOnWith KG α G (ball x₀ r)) (hB : B ≤ Omega)
    (hBr : (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball x₀ r) {u : W1p volume Omega 2}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
        ∫ x in Omega, f x * φ x)
    (hf : MemLp f 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃ w : W1p volume B 2, W1p.restrictL hB u - w ∈ w1p0Submodule volume B 2 ∧
      (∀ v : W1p0 volume B 2,
        energyFormH1 (fun _ => a x₀) 0 0 w (v : W1p volume B 2) = 0) ∧
      lam * ‖W1p.gradient (W1p.restrictL hB u - w)‖ ≤
        r ^ (α : ℝ) * (Ka * ‖W1p.gradient (W1p.restrictL hB u)‖ +
          KG * √(volume.real (B : Set (EuclideanSpace ℝ (Fin (n + 1)))))) +
          2 * r * ‖hf.toLp‖ := by
  have hBm := B.isOpen.measurableSet
  have hA :
      UniformlyEllipticOn (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => a x₀) lam Lam :=
    uniformlyEllipticOn_iff.2 ⟨h.pos, h.le, fun _ _ => ⟨h.lower_bound hx₀, h.upper_bound hx₀⟩⟩
  have hBfin : volume (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hBr)
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hBfin
  -- On `B`, the oscillation of `G` about its value at `x₀` is at most `K_G r^α`.
  have hGbd : ∀ x ∈ (B : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ‖G x - G x₀‖ ≤ KG * r ^ (α : ℝ) := fun x hx => by
    rw [← dist_eq_norm]
    exact hGK.dist_le_mul_rpow_of_mem_ball (hBr hx)
  have ha : AEStronglyMeasurable a (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    aestronglyMeasurable_of_holderOnWith_matrixBilinearForm hBm hBr hα haK
  have hGc : MemLp (fun x => G x - G x₀) 2
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    MeasureTheory.memLp_sub_of_holderOnWith hBm hBr hα hGK
  -- The replacement frozen at `x₀`.
  obtain ⟨w, hsub, hw0⟩ := hA.exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_zero
    aestronglyMeasurable_const hBr (W1p.restrictL hB u)
  refine ⟨w, hsub, hw0, ?_⟩
  -- By the Poincaré inequality on `B ⊆ B(x₀, r)`, `f` pairs with `v ∈ H¹₀(B)` to at most
  -- `2 r ‖f‖ ‖∇v‖`.
  have hℓ : ∀ v : W1p0 volume B 2, |⟪hf.toLp, W1p.value (v : W1p volume B 2)⟫_ℝ| ≤
      2 * r * ‖hf.toLp‖ * ‖W1p.gradient (v : W1p volume B 2)‖ := fun v => by
    have hv := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hBr v.property
    have hfv := abs_real_inner_le_norm hf.toLp (W1p.value (v : W1p volume B 2))
    have := mul_le_mul_of_nonneg_left hv (norm_nonneg hf.toLp)
    linarith
  -- For `r < 0` the ball is empty, so `B` is empty and `‖f‖_{L²(B)} = 0`.
  have hL : 0 ≤ 2 * r * ‖hf.toLp‖ := by
    rcases le_or_gt 0 r with hr | hr
    · positivity
    · rw [Lp.norm_toLp, subset_empty_iff.1 (hBr.trans (ball_eq_empty.2 hr.le).subset),
        Measure.restrict_empty, eLpNorm_measure_zero, ENNReal.toReal_zero, mul_zero]
  have hest := hA.mul_norm_gradient_restrictL_sub_le hB ha (ε := Ka * r ^ (α : ℝ))
    (fun x hx => by
      have := haK.dist_le_mul_rpow_of_mem_ball (hBr hx)
      rwa [dist_eq_norm] at this) hu hGc hf hL hℓ hsub hw0
  -- The `L²(B)` norm of `G - G x₀` is at most `|B|^{1/2} K_G r^α`.
  have hGn := hGc.norm_toLp_le_measureReal_rpow_mul (by norm_num) hBfin
    ((ae_restrict_iff' hBm).2 (ae_of_all _ hGbd))
  rw [ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at hGn
  calc lam * ‖W1p.gradient (W1p.restrictL hB u - w)‖
      ≤ Ka * r ^ (α : ℝ) * ‖W1p.gradient (W1p.restrictL hB u)‖ + ‖hGc.toLp‖ +
          2 * r * ‖hf.toLp‖ := hest
    _ ≤ Ka * r ^ (α : ℝ) * ‖W1p.gradient (W1p.restrictL hB u)‖ +
        √(volume.real (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) * (KG * r ^ (α : ℝ)) +
          2 * r * ‖hf.toLp‖ := by
        gcongr
    _ = r ^ (α : ℝ) * (Ka * ‖W1p.gradient (W1p.restrictL hB u)‖ +
          KG * √(volume.real (B : Set (EuclideanSpace ℝ (Fin (n + 1)))))) +
          2 * r * ‖hf.toLp‖ := by ring

/-- Squaring the energy estimate $`\lambda E \le t (K_a X + K_G Y) + 2 r F` of a frozen replacement,
with $`X^2 = \Phi`, $`Y^2 \le \omega V` and $`F^2 = I`. Here $`Y^2` is the volume of the domain of
the replacement, at most the volume $`\omega V` of a ball containing it. -/
theorem sq_le_of_mul_le_mul_add_mul_add {lam t E X Y Ka KG ω V Φ r F I : ℝ}
    (hlam : 0 < lam) (hE : 0 ≤ E) (hω : 0 ≤ ω) (hV : 0 ≤ V)
    (hest : lam * E ≤ t * (Ka * X + KG * Y) + 2 * r * F) (hXΦ : X ^ 2 = Φ) (hYV : Y ^ 2 ≤ ω * V)
    (hFI : F ^ 2 = I) :
    E ^ 2 ≤ 3 * (1 + ω) * ((t ^ 2 * (Ka ^ 2 * Φ + KG ^ 2 * V) + 4 * r ^ 2 * I) / lam ^ 2) := by
  have h1 : (lam * E) ^ 2 ≤ (t * (Ka * X + KG * Y) + 2 * r * F) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hest 2
  have h2 : (t * (Ka * X + KG * Y) + 2 * r * F) ^ 2 ≤
      3 * ((t * Ka * X) ^ 2 + (t * KG * Y) ^ 2 + (2 * r * F) ^ 2) := by
    nlinarith [sq_nonneg (t * Ka * X - t * KG * Y), sq_nonneg (t * Ka * X - 2 * r * F),
      sq_nonneg (t * KG * Y - 2 * r * F)]
  have h3 : (t * Ka * X) ^ 2 + (t * KG * Y) ^ 2 + (2 * r * F) ^ 2 ≤
      (1 + ω) * (t ^ 2 * (Ka ^ 2 * Φ + KG ^ 2 * V) + 4 * r ^ 2 * I) := by
    have e : (t * Ka * X) ^ 2 + (t * KG * Y) ^ 2 + (2 * r * F) ^ 2 =
        t ^ 2 * Ka ^ 2 * X ^ 2 + t ^ 2 * KG ^ 2 * Y ^ 2 + 4 * r ^ 2 * F ^ 2 := by ring
    have hYd : t ^ 2 * KG ^ 2 * Y ^ 2 ≤ t ^ 2 * KG ^ 2 * (ω * V) :=
      mul_le_mul_of_nonneg_left hYV (by positivity)
    rw [e, ← hFI, ← hXΦ]
    have : 0 ≤ t ^ 2 * Ka ^ 2 * X ^ 2 * ω := by positivity
    have : 0 ≤ t ^ 2 * KG ^ 2 * V := by positivity
    have : 0 ≤ 4 * r ^ 2 * F ^ 2 * ω := by positivity
    nlinarith
  rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm, ← mul_pow]
  nlinarith

/-- The error term $`(r^{2\alpha} (K_a^2 \Phi + K_G^2 d) + 4 r^2 I) / \lambda^2` of the comparison
with a frozen problem is at most
$`(1 + \lambda^{-2}) (r^{2\alpha} (K_a / \lambda)^2 \Phi + r^{2\alpha} K_G^2 d + 4 r^2 I)`: the
coefficient term enters the decay steps through $`K = K_a / \lambda`, and the data term
$`D = r^{2\alpha} K_G^2 d + 4 r^2 I` does not depend on $`\lambda`. -/
theorem rpow_mul_add_mul_div_sq_le {r α Ka KG Φ d I lam : ℝ} (hr : 0 ≤ r) (hΦ : 0 ≤ Φ)
    (hd : 0 ≤ d) (hI : 0 ≤ I) :
    (r ^ (2 * α) * (Ka ^ 2 * Φ + KG ^ 2 * d) + 4 * r ^ 2 * I) / lam ^ 2 ≤
      (1 + (lam ^ 2)⁻¹) * (r ^ (2 * α) * (Ka / lam) ^ 2 * Φ +
        (r ^ (2 * α) * (KG ^ 2 * d) + 4 * r ^ 2 * I)) := by
  have h1 : 0 ≤ r ^ (2 * α) * (Ka / lam) ^ 2 * Φ := by positivity
  have h2 : 0 ≤ r ^ (2 * α) * (KG ^ 2 * d) + 4 * r ^ 2 * I := by positivity
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, _root_.inv_zero,
      add_zero, one_mul]
    positivity
  have heq : (r ^ (2 * α) * (Ka ^ 2 * Φ + KG ^ 2 * d) + 4 * r ^ 2 * I) / lam ^ 2 =
      r ^ (2 * α) * (Ka / lam) ^ 2 * Φ +
        (lam ^ 2)⁻¹ * (r ^ (2 * α) * (KG ^ 2 * d) + 4 * r ^ 2 * I) := by
    field_simp
    ring
  rw [heq]
  nlinarith [mul_nonneg (inv_nonneg.2 (sq_nonneg lam)) h1]

/-- The constants of a comparison estimate combine into one: if $`Y \le 4 D q X + (4 D + 2) E`,
$`E \le 3 (1 + \omega) e` and $`e \le (1 + l) e'`, then $`Y \le A q X + A e'` with
$`A = 3 (1 + \omega) (4 (D + D') + 2) (1 + l)`, for $`D, D', \omega, l \ge 0`. This is how the decay
$`D q` of the frozen problem, its transfer to a solution {lean}`Y` at the cost {lean}`E` of the
comparison
({name (scope := "TauCeti.MeasureTheory.Integral.Bochner.Basic")}`TauCeti.MeasureTheory.setIntegral_norm_sub_sq_le_add_of_le`),
and the bound on {lean}`E` by the error term {lean}`e` of {name}`rpow_mul_add_mul_div_sq_le` combine
into the form taken by the decay steps; {lean}`D'` lets two such estimates share one constant. -/
theorem le_mul_add_mul_of_le_of_le_mul {Y D D' q X E ω e e' l : ℝ} (hD : 0 ≤ D)
    (hD' : 0 ≤ D') (hqX : 0 ≤ q * X) (hω : 0 ≤ ω) (hl : 0 ≤ l) (he' : 0 ≤ e')
    (hY : Y ≤ 4 * D * q * X + (4 * D + 2) * E) (hE : E ≤ 3 * (1 + ω) * e)
    (he : e ≤ (1 + l) * e') :
    Y ≤ 3 * (1 + ω) * (4 * (D + D') + 2) * (1 + l) * q * X +
      3 * (1 + ω) * (4 * (D + D') + 2) * (1 + l) * e' := by
  have hc : 1 ≤ 3 * (1 + ω) * (1 + l) := by nlinarith
  have h1 : 4 * D * q * X ≤ 3 * (1 + ω) * (4 * (D + D') + 2) * (1 + l) * q * X := by
    have : 4 * D ≤ 3 * (1 + ω) * (1 + l) * (4 * (D + D') + 2) := by nlinarith
    calc 4 * D * q * X = 4 * D * (q * X) := by ring
      _ ≤ 3 * (1 + ω) * (1 + l) * (4 * (D + D') + 2) * (q * X) :=
          mul_le_mul_of_nonneg_right this hqX
      _ = _ := by ring
  have h2 : (4 * D + 2) * E ≤ 3 * (1 + ω) * (4 * (D + D') + 2) * (1 + l) * e' := by
    have hE' : E ≤ 3 * (1 + ω) * ((1 + l) * e') :=
      hE.trans (mul_le_mul_of_nonneg_left he (by positivity))
    calc (4 * D + 2) * E ≤ (4 * D + 2) * (3 * (1 + ω) * ((1 + l) * e')) :=
          mul_le_mul_of_nonneg_left hE' (by positivity)
      _ ≤ (4 * (D + D') + 2) * (3 * (1 + ω) * ((1 + l) * e')) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  linarith

/-- *The frozen replacement on a ball, squared.* Let $`u \in H^1(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div} G` weakly on
$`\Omega \subseteq \mathbb{R}^{n+1}`, let $`\operatorname{ball}(x_0, r) \subseteq \Omega`, let
$`a(x_0)` be uniformly elliptic with lower constant $`\lambda`, let {lean}`a` and {lean}`G` be
{lean}`α`-Hölder on {lean}`ball x₀ r` with constants $`K_a` and $`K_G`, and let $`f \in L^2(B_r)`.
Then there is $`w \in H^1(B_r)` solving the homogeneous problem
$`-\partial_i(a(x_0)^{ij} \partial_j w) = 0` frozen at {lean}`x₀` weakly on $`B_r` with

$`\int_{B_r} \|\nabla u - \nabla w\|^2 \le 3 (1 + \omega) (r^{2\alpha} (K_a^2 \int_{B_r} \|\nabla u\|^2 + K_G^2 r^{n+1}) + 4 r^2 \int_{B_r} f^2) / \lambda^2`,
where $`\omega` is the volume of the unit ball. The proof takes for $`w` the frozen replacement of
{name}`UniformlyEllipticOn.exists_sub_mem_w1p0Submodule_mul_norm_gradient_sub_le`, which has the
boundary values of {lean}`u`; that boundary condition is not part of the conclusion. -/
theorem UniformlyEllipticOn.exists_frozen_setIntegral_norm_gradient_sub_sq_le {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u : W1p volume Omega 2}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
    {α Ka KG : ℝ≥0} {lam Lam : ℝ} (h : UniformlyEllipticOn s a lam Lam) (hx₀ : x₀ ∈ s)
    (hα : 0 < α) (haK : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ r))
    (hGK : HolderOnWith KG α G (ball x₀ r))
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
        ∫ x in Omega, f x * φ x)
    (hf : MemLp f 2 (volume.restrict (ball x₀ r))) (hball : ball x₀ r ⊆ Omega) (hr : 0 < r) :
    ∃ w : W1p volume (⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      (∀ v : W1p0 volume (⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
        energyFormH1 (fun _ => a x₀) 0 0 w (v : W1p volume _ 2) = 0) ∧
      ∫ x in ball x₀ r, ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 ≤
        3 * (1 + volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) *
          ((r ^ (2 * (α : ℝ)) * ((Ka : ℝ) ^ 2 * (∫ x in ball x₀ r, ‖W1p.gradient u x‖ ^ 2) +
            (KG : ℝ) ^ 2 * r ^ ((n : ℝ) + 1)) + 4 * r ^ 2 * ∫ x in ball x₀ r, f x ^ 2) /
              lam ^ 2) := by
  set ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hω : 0 ≤ ω := measureReal_nonneg
  have hB : (⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) ≤ Omega := hball
  obtain ⟨w, -, hw0, hest⟩ := h.exists_sub_mem_w1p0Submodule_mul_norm_gradient_sub_le hx₀ hα
    haK hGK hB subset_rfl hu hf
  refine ⟨w, hw0, ?_⟩
  have hE := W1p.setIntegral_norm_gradient_sub_sq_eq hB u w
  simp only [Opens.coe_mk] at hE
  rw [hE]
  -- The squared norm of the gradient of `u|_{B_r}` is the `L²(B_r)` mass of `∇u`.
  have hX :
      ‖W1p.gradient (W1p.restrictL hB u)‖ ^ 2 = ∫ x in ball x₀ r, ‖W1p.gradient u x‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae hB u] with x hx
    rw [hx]
  simp only [Opens.coe_mk] at hest
  have hY : √(volume.real (ball x₀ r)) ^ 2 = ω * r ^ ((n : ℝ) + 1) := by
    rw [Real.sq_sqrt measureReal_nonneg]
    rw [(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).addHaar_real_ball_of_pos x₀ hr,
      finrank_euclideanSpace_fin, mul_comm, ← Real.rpow_natCast]
    push_cast
    rfl
  -- The squared norm of `f` in `L²(B_r)` is `∫_{B_r} f²`.
  have hF : ‖hf.toLp‖ ^ 2 = ∫ x in ball x₀ r, f x ^ 2 := by
    simp only [hf.norm_toLp_sq, Real.norm_eq_abs, sq_abs]
  have hr2 : (r ^ (α : ℝ)) ^ 2 = r ^ (2 * (α : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    ring_nf
  rw [← hr2]
  exact sq_le_of_mul_le_mul_add_mul_add h.pos (norm_nonneg _) hω (by positivity) hest hX hY.le hF

end PDE

end TauCeti
