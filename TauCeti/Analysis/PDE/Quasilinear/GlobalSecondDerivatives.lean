/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.DivergenceForm
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Holder.C2HolderBoundary.Chart
import TauCeti.Analysis.Holder.LipschitzDomain
import TauCeti.Analysis.PDE.Quasilinear.CoefficientExtension
import TauCeti.Analysis.PDE.Quasilinear.GlobalSchauder
import TauCeti.Analysis.PDE.Quasilinear.SecondDerivatives.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.W1p.Lipschitz.Representative
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Global $`C^{2,\alpha}` regularity for quasilinear divergence-form equations

Let $`0 < \alpha < 1`, let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with
$`C^{2,\alpha}` boundary ({name}`Set.HasC2HolderBoundary`), let $`\varphi \in C^{2,\alpha}(\Omega)`,
and consider the quasilinear Dirichlet problem

$`-\partial_i(A^{ij}(x, u)\, \partial_j u) = f - \operatorname{div}(G)` in $`\Omega`, $`u = \varphi`
on $`\partial\Omega`,

whose coefficient matrix depends on the solution. The boundary condition means
$`u - g \in H^1_0(\Omega)` for some $`g \in H^1(\Omega)` representing $`\varphi`. Suppose that every
$`A(\cdot, s)` is uniformly elliptic on $`\Omega` with constants $`\lambda, \Lambda`; that the
entries of $`A` are $`C^1` in $`(x, s)` on $`\Omega \times \mathbb{R}`, with derivatives that are
$`\alpha`-Hölder on $`\Omega \times [-M, M]` for every $`M`, so that $`A` is of class
$`C^{1,\alpha}` on each bounded range of $`s`; that $`f` is $`\alpha`-Hölder on $`\Omega`; and that
the vector field $`G` has a weak divergence which is $`\alpha`-Hölder on $`\Omega`, as every $`G` of
class $`C^{1,\alpha}` on $`\Omega` does. Nothing is assumed of $`A` outside
$`\Omega \times \mathbb{R}`. This file proves that every weak solution $`u \in H^1(\Omega)` agrees
almost everywhere on $`\Omega` with an element $`v` of $`C^{2,\alpha}(\Omega)` with $`v - \varphi`
vanishing on $`\partial\Omega`
({forward}`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`):
a function which is $`C^2` on $`\Omega`, with derivatives through order two bounded on $`\Omega`,
second derivative $`\alpha`-Hölder on $`\Omega`, and $`v - \varphi` tending to $`0` at
$`\partial\Omega`. For $`\varphi = 0`, every weak solution $`u \in H^1_0(\Omega)` agrees almost
everywhere with an element of $`C^{2,\alpha}(\Omega)` vanishing on $`\partial\Omega`
({forward}`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`).

Together with the existence of weak solutions by Schauder's fixed-point theorem
({name}`TauCeti.PDE.exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq`), this solves
the problem in $`C^{2,\alpha}`: under the same hypotheses it has a weak solution
$`u \in H^1(\Omega)` with $`u - g \in H^1_0(\Omega)` which agrees almost everywhere on $`\Omega`
with an element $`v` of $`C^{2,\alpha}(\Omega)` with $`v - \varphi` vanishing on $`\partial\Omega`
({forward (full := TauCeti.PDE.exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_value_ae_eq_extend)}`exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_value_ae_eq_extend`,
in the TauCeti.PDE namespace; for $`\varphi = 0`,
{forward}`TauCeti.PDE.exists_forall_energyFormH1_quasilinear_eq_and_value_ae_eq_extend`). The
divergence datum enters the existence theorem through $`f - d`, which is bounded on $`\Omega`, so
$`G` itself need not lie in $`L^2(\Omega)`. No uniqueness is claimed.

When the coefficient does not depend on the solution, $`A(x, s) = a(x)`, the problem is the linear
one for $`a`, and its solution set is a single point: by
{name}`TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_and_value_ae_eq_extend`,
applied with $`A := (x, s) \mapsto a(x)`, there is exactly one weak solution, and it agrees almost
everywhere with the solution in $`C^{2,\alpha}(\Omega)` of the equation in non-divergence form,
$`\sum_{i,j} (\partial_i a^{ij}\, \partial_j v + a^{ij}\, \partial_i \partial_j v) = d - f`, with
$`d` the weak divergence of $`G`. This is the linear $`C^{2,\alpha}` theory that the bootstrap below
reduces to.

## The bootstrap

* *The coefficients up to the boundary.* The global Hölder and Schauder theorems used below take
  their coefficients on $`\operatorname{closure}(\Omega)`. On the bounded Lipschitz domain $`\Omega`
  the entries of $`A(\cdot, s)` are bounded by $`\Lambda` and have derivatives bounded on
  $`\Omega \times [-M, M]`, so they are Lipschitz on $`\Omega` uniformly in $`s \in [-M, M]`
  ({name}`Set.IsLipschitzDomain.exists_holderOnWith_of_norm_fderiv_le`), and by the mean value
  inequality they are Lipschitz in $`s \in [-M, M]` uniformly in $`x \in \Omega`. Extending each
  entry to $`\operatorname{closure}(\Omega)` by its limit along $`\Omega`
  ({name}`HolderOnWith.extendFrom_closure`) gives a field $`A'` that agrees with $`A` on $`\Omega`,
  is uniformly elliptic on $`\operatorname{closure}(\Omega)`, since ellipticity is a closed
  condition, and keeps both Lipschitz bounds there
  ({name}`TauCeti.PDE.exists_eq_and_uniformlyEllipticOn_closure_and_lipschitzOnWith_of_differentiableOn`).
  The weak formulation only sees $`A` on $`\Omega`, so $`u` solves the problem with $`A'` in place
  of $`A`.
* *The divergence datum.* If $`G` has weak divergence $`d`, then
  $`\int_{\Omega} \langle G, \nabla\psi\rangle + \int_{\Omega} f \psi = \int_{\Omega} (f - d) \psi`
  for every test function $`\psi`
  ({name}`TauCeti.HasWeakDivergenceOn.setIntegral_inner_gradient_add_setIntegral_mul_eq`), so $`u`
  is a weak solution with the single $`\alpha`-Hölder datum $`f - d` in place of
  $`f - \operatorname{div}(G)`.
* *The boundary values.* On the Lipschitz domain $`\Omega`, the bounded derivatives of $`\varphi`
  make it Lipschitz on $`\Omega`, with gradient $`\alpha`-Hölder on $`\Omega`
  ({name}`TauCeti.CkHolderSpaceOn.exists_lipschitzOnWith_of_isLipschitzDomain`,
  {name}`TauCeti.CkHolderSpaceOn.exists_holderOnWith_fderiv_of_isLipschitzDomain`).
* *$`C^{1,\alpha}` up to the boundary.* De Giorgi's estimate up to the boundary for quasilinear
  equations with Lipschitz boundary values
  ({name}`TauCeti.PDE.exists_value_ae_eq_and_holderOnWith_closure_of_forall_energyFormH1_quasilinear_eq`)
  makes $`u` agree almost everywhere with a function {forward_lean}`ū` that is $`\gamma_0`-Hölder on
  $`\Omega`. A $`C^{2,\alpha}` boundary has graph charts of class $`C^{1,\alpha}`
  ({name}`Set.HasC2HolderBoundary.exists_chart_of_mem_frontier`), so the global $`C^{1,\beta}`
  theorem for quasilinear equations with boundary values
  ({name}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_quasilinear_eq`),
  at $`\beta = \alpha`, makes $`\nabla u` agree almost everywhere with a field $`h` that is
  $`\alpha`-Hölder on $`\operatorname{closure}(\Omega)`. The continuous function {forward_lean}`ū`
  has this continuous weak derivative, so it is $`C^1` on $`\Omega` with $`\nabla \bar{u} = h`, and
  Lipschitz on the Lipschitz domain $`\Omega`
  ({name}`TauCeti.W1p.contDiffOn_and_hasFDerivAt_and_exists_lipschitzOnWith_of_ae_eq`).
* *The frozen coefficient is $`C^{1,\alpha}` on $`\Omega`.* By the chain rule the derivative of
  $`x \mapsto A(x, \bar{u}(x))` is $`DA(x, \bar{u}(x)) \circ (\operatorname{id}, D\bar{u}(x))`. The
  first factor is $`\alpha`-Hölder on $`\Omega`, since $`x \mapsto (x, \bar{u}(x))` is Lipschitz and
  takes values in $`\Omega \times [-M, M]` with $`M` a bound on {forward_lean}`ū`; the second is
  $`\alpha`-Hölder since $`h` is; and products of bounded Hölder functions on a bounded set are
  Hölder ({name}`TauCeti.PDE.exists_holderOnWith_fderiv_comp`).
* *Linear $`C^{2,\alpha}` regularity.* $`u` is a weak solution of the linear equation with the
  frozen coefficient and the boundary values $`\varphi`, and the global linear theorem
  ({name}`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn`)
  applies.

Since {forward_lean}`ū` is already $`C^{1,\alpha}`, one pass reaches the exponent $`\alpha` of the
data.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorems 6.14 and 8.33, and the regularity of quasilinear equations in Chapter 13.
* O. A. Ladyzhenskaya, N. N. Ural'tseva, _Linear and Quasilinear Elliptic Equations_, Academic
  Press, 1968, Chapter 4.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ} {α : ℝ≥0} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- *$`C^{1,\alpha}` up to the boundary.* Under the hypotheses of
{forward}`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`
for $`G = 0`, other than the differentiability of {lean}`A`, the weak solution {lean}`u` agrees
almost everywhere on {lean}`Ω` with a function {forward_lean}`ū` which is bounded, Lipschitz and
$`C^1` on {lean}`Ω`, with $`\nabla \bar{u} = h` for a field $`h` that is {lean}`α`-Hölder on
{lean}`Ω`. -/
private theorem exists_value_ae_eq_and_lipschitzOnWith_and_hasFDerivAt
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (fun x => A x s) lam Lam)
    (hAx : ∀ M : ℝ, ∃ Kx : ℝ≥0, ∀ s ∈ Icc (-M) M,
      HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hAs : ∀ M : ℝ, ∃ L : ℝ≥0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    (φ : CkHolderSpaceOn 2 α Ω ℝ) {u g : W1p volume Ω 2}
    (hug : u - g ∈ w1p0Submodule volume Ω 2)
    (hg : W1p.value g =ᵐ[volume.restrict Ω] φ.extend)
    (hu : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) = ∫ x in Ω, f x * ψ x) :
    ∃ (ub : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) (M : ℝ)
      (Kv Kh : ℝ≥0), W1p.value u =ᵐ[volume.restrict Ω] ub ∧
        ContDiffOn ℝ 1 ub Ω ∧ (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          HasFDerivAt ub (innerSL ℝ (h x)) x) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |ub x| ≤ M) ∧
        LipschitzOnWith Kv ub Ω ∧ HolderOnWith Kh α h Ω := by
  have hΩΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closure Ω := subset_closure
  have hLip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  have hftop : MemLp f ⊤ (volume.restrict Ω) := hf.memLp_top hα hb Ω.isOpen.measurableSet subset_rfl
  have hG : HolderOnWith 0 α (0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (closure Ω) := fun _ _ _ _ => by simp
  -- The equation, with no divergence datum.
  have hu' : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪(0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x,
          ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) + ∫ x in Ω, f x * ψ x := fun ψ => by
    simp [hu ψ]
  -- **The boundary values**: `φ` is Lipschitz on `Ω`, and `∇g` is `α`-Hölder.
  obtain ⟨K₁, hK₁⟩ := CkHolderSpaceOn.exists_lipschitzOnWith_of_isLipschitzDomain hLip hb (α := α)
  obtain ⟨C₁, hC₁⟩ := W1p.exists_forall_gradient_ae_eq_and_holderOnWith_closure_of_ae_eq_extend
    (μ := volume) hb hLip hα hα1.le (p := 2)
  obtain ⟨D, hgD, hDK, -⟩ := hC₁ φ hg
  have hφL := hK₁ φ φ.extend_apply
  -- **De Giorgi up to the boundary**: `u` agrees with a function `v`, Hölder on `closure Ω`.
  obtain ⟨γ₀, Cv, v, hγ₀, huv, hv⟩ :=
    exists_value_ae_eq_and_holderOnWith_closure_of_forall_energyFormH1_quasilinear_eq hb hLip hα hA
      hAx hAs hG le_top (by simp) hftop hug hg hφL hu'
  -- **`C^{1,α}` up to the boundary**: `∇u` agrees with a field `h`, `α`-Hölder on `closure Ω`, so
  -- `v` is `C¹` and Lipschitz on `Ω` with `∇v = h`.
  obtain ⟨h, hh, C, hhH⟩ :=
    exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_quasilinear_eq hb
      (fun x hx => hbdry.exists_chart_of_mem_frontier finrank_euclideanSpace_fin hα1.le hx) hA hAx
      hAs hG le_top hftop hug hg hφL hgD hDK hu' hα hα1 le_rfl (by simpa using hα1.le)
  obtain ⟨hvC, hder, Kv, hvL⟩ :=
    W1p.contDiffOn_and_hasFDerivAt_and_exists_lipschitzOnWith_of_ae_eq hb hLip hγ₀ hα huv
      (hv.mono hΩΩ) hh (hhH.mono hΩΩ)
  obtain ⟨M₀, hM₀⟩ := (hv.isBounded_image hb.closure).exists_norm_le
  exact ⟨v, h, M₀, Kv, C, huv, hvC, hder,
    fun x hx => by simpa using hM₀ _ (mem_image_of_mem _ (hΩΩ hx)), hvL, hhH.mono hΩΩ⟩

/-- *$`C^{2,\alpha}` regularity with the coefficient hypotheses on
$`\operatorname{closure}(\Omega)`.* The theorem
{forward}`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`
when {lean}`A` is moreover uniformly elliptic on $`\operatorname{closure}(\Omega)` and, for every
$`M`, {lean}`α`-Hölder in $`x` on $`\operatorname{closure}(\Omega)` uniformly in $`s \in [-M, M]`
and Lipschitz in $`s \in [-M, M]` uniformly in $`x \in \operatorname{closure}(\Omega)`. -/
private theorem exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_closure
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (fun x => A x s) lam Lam)
    (hAx : ∀ M : ℝ, ∃ Kx : ℝ≥0, ∀ s ∈ Icc (-M) M,
      HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hAs : ∀ M : ℝ, ∃ L : ℝ≥0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M))
    (hAC : ∀ i j, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ))
    (hdA : ∀ M : ℝ, ∃ K : ℝ≥0, ∀ i j, HolderOnWith K α
      (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kd : ℝ≥0} (hG : HasWeakDivergenceOn volume Ω G d)
    (hdH : HolderOnWith Kd α d Ω) (φ : CkHolderSpaceOn 2 α Ω ℝ) {u g : W1p volume Ω 2}
    (hug : u - g ∈ w1p0Submodule volume Ω 2)
    (hg : W1p.value g =ᵐ[volume.restrict Ω] φ.extend)
    (hu : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x) :
    ∃ v : CkHolderSpaceOn 2 α Ω ℝ, v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
      W1p.value u =ᵐ[volume.restrict Ω] v.extend := by
  have hΩΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closure Ω := subset_closure
  -- The divergence datum is absorbed into the zeroth-order datum `F = f - d`, `α`-Hölder on `Ω`.
  obtain ⟨F, hF, hFu⟩ : ∃ F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, HolderOnWith (Kf + Kd) α F Ω ∧
      ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
        (W1p.ofTestFunctionₗ volume Ω 2 ψ) = ∫ x in Ω, F x * ψ x :=
    ⟨fun x => f x - d x, hf.sub hdH, fun ψ => by
      rw [hu ψ, hG.setIntegral_inner_gradient_add_setIntegral_mul_eq
        ((hf.continuousOn hα).locallyIntegrableOn Ω.isOpen.measurableSet) ψ]⟩
  -- **`C^{1,α}` up to the boundary**: a bounded, Lipschitz, `C¹` representative `ū`.
  obtain ⟨ub, h, M, Kv, Kh, huub, hubC, hder, hubM, hubL, hhH⟩ :=
    exists_value_ae_eq_and_lipschitzOnWith_and_hasFDerivAt hb hbdry hα hα1 hA hAx hAs hF φ hug hg
      hFu
  -- **The frozen coefficient** `x ↦ A(x, ū(x))` is `C^{1,α}` on `Ω`.
  obtain ⟨K, hK⟩ := hdA M
  obtain ⟨Ka, hKa⟩ := exists_holderOnWith_fderiv_comp hAC hb subset_rfl hK
    (fun y hy => ⟨hy, abs_le.1 (hubM y hy)⟩) hubL hder hhH
  -- **Linear `C^{2,α}` regularity** for the equation with the frozen coefficient.
  refine exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn hb hbdry hα
    hα1 ((UniformlyEllipticOn.apply_of_forall hA ub).mono_set hΩΩ)
    (fun i j => (hAC i j).comp (contDiffOn_id.prodMk hubC) fun _ hx => ⟨hx, trivial⟩) hKa hf hG
    hdH φ hug hg fun ψ => ?_
  rw [← hu ψ]
  exact energyFormH1_congr_ae (huub.mono fun x hx => by simp only [hx]) .rfl .rfl _ _

/-- *Global $`C^{2,\alpha}` regularity for quasilinear divergence-form equations with
$`C^{2,\alpha}` boundary values.* Let $`0 < \alpha < 1`, let $`\Omega \subseteq \mathbb{R}^{n+1}` be
a bounded open set with $`C^{2,\alpha}` boundary, and let $`A(x, s)` be a field of matrices which,
for every $`s`, is uniformly elliptic on {lean}`Ω` with constants $`\lambda, \Lambda`, whose entries
are $`C^1` in $`(x, s)` on $`\Omega \times \mathbb{R}`, with derivatives {lean}`α`-Hölder on
$`\Omega \times [-M, M]` for every $`M`. Let {lean}`f` be {lean}`α`-Hölder on {lean}`Ω`, let the
vector field {lean}`G` have a weak divergence {lean}`d` on {lean}`Ω` which is {lean}`α`-Hölder on
{lean}`Ω`, and let $`\varphi \in C^{2,\alpha}(\Omega)` be represented by $`g \in H^1(\Omega)`. If
$`u \in H^1(\Omega)` is a weak solution of

$`-\partial_i(A^{ij}(x, u)\, \partial_j u) = f - \operatorname{div}(G)` in {lean}`Ω`, $`u = \varphi`
on $`\partial\Omega`,

that is $`u - g \in H^1_0(\Omega)` and
$`\int_{\Omega} \langle A(x, u) \nabla u, \nabla\psi\rangle = \int_{\Omega} \langle G, \nabla\psi\rangle + \int_{\Omega} f \psi`
for every test function $`\psi`, then {lean}`u` agrees almost everywhere on {lean}`Ω` with an
element $`v` of $`C^{2,\alpha}(\Omega)` such that $`v - \varphi` vanishes on $`\partial\Omega`.
Every {lean}`G` of class $`C^{1,\alpha}` on {lean}`Ω` qualifies
({name}`ContDiffOn.hasWeakDivergenceOn`). Nothing is assumed of {lean}`A` outside
$`\Omega \times \mathbb{R}`. -/
theorem exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun x => A x s)
      lam Lam)
    (hAC : ∀ i j, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ))
    (hdA : ∀ M : ℝ, ∃ K : ℝ≥0, ∀ i j, HolderOnWith K α
      (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kd : ℝ≥0} (hG : HasWeakDivergenceOn volume Ω G d)
    (hdH : HolderOnWith Kd α d Ω) (φ : CkHolderSpaceOn 2 α Ω ℝ) {u g : W1p volume Ω 2}
    (hug : u - g ∈ w1p0Submodule volume Ω 2)
    (hg : W1p.value g =ᵐ[volume.restrict Ω] φ.extend)
    (hu : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x) :
    ∃ v : CkHolderSpaceOn 2 α Ω ℝ, v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
      W1p.value u =ᵐ[volume.restrict Ω] v.extend := by
  have hΩ : IsOpen ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ (univ : Set ℝ)) :=
    Ω.isOpen.prod isOpen_univ
  -- **The coefficients on `closure Ω`.** The derivatives of `A` are Hölder, hence bounded, on the
  -- bounded sets `Ω × [-M, M]`, so `A` agrees on `Ω` with a field `A'` which satisfies the
  -- coefficient hypotheses on `closure Ω`.
  obtain ⟨A', hAA', hA', hA'x, hA's⟩ :=
    exists_eq_and_uniformlyEllipticOn_closure_and_lipschitzOnWith_of_differentiableOn hb
      (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin) hA
      (fun i j => (hAC i j).differentiableOn one_ne_zero) fun M i j => by
        obtain ⟨K, hK⟩ := hdA M
        obtain ⟨L, hL⟩ :=
          ((hK i j).isBounded_image (hb.prod (Metric.isBounded_Icc _ _))).exists_norm_le
        exact ⟨L, fun p hp => hL _ (mem_image_of_mem _ hp)⟩
  have hEq : ∀ i j, EqOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A' p.1 p.2 i j)
      (fun p => A p.1 p.2 i j) ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ) :=
    fun i j p hp => by simp only [hAA' p.1 hp.1]
  refine exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_closure hb hbdry hα hα1
    hA' (fun M => ?_) hA's (fun i j => (hAC i j).congr (hEq i j)) (fun M => ?_) hf hG hdH φ hug hg
    fun ψ => ?_
  · -- Lipschitz in `x` and bounded by `Λ` on `closure Ω`, hence `α`-Hölder there.
    obtain ⟨K, hK⟩ := hA'x M
    exact ⟨_, fun s hs => (hK s hs).holderOnWith_of_norm_le (M := Lam.toNNReal)
      (fun x hx => ((hA' s).opNorm_matrixBilinearForm_le hx).trans (Real.le_coe_toNNReal _))
      hα1.le⟩
  · -- On the open set `Ω × ℝ`, `A'` and `A` have the same derivatives.
    obtain ⟨K, hK⟩ := hdA M
    exact ⟨K, fun i j => (hK i j).congr fun p hp =>
      (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hΩ.mem_nhds ⟨hp.1, trivial⟩)
        (hEq i j))).symm⟩
  · rw [← hu ψ]
    exact energyFormH1_congr_ae (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => by
      simp only [hAA' x hx]) .rfl .rfl _ _

/-- *Global $`C^{2,\alpha}` regularity for quasilinear divergence-form equations.* Let
$`0 < \alpha < 1`, let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with
$`C^{2,\alpha}` boundary, and let $`A(x, s)` be a field of matrices which, for every $`s`, is
uniformly elliptic on {lean}`Ω` with constants $`\lambda, \Lambda`, whose entries are $`C^1` in
$`(x, s)` on $`\Omega \times \mathbb{R}`, with derivatives {lean}`α`-Hölder on
$`\Omega \times [-M, M]` for every $`M`. Let {lean}`f` be {lean}`α`-Hölder on {lean}`Ω`, and let the
vector field {lean}`G` have a weak divergence {lean}`g` on {lean}`Ω` which is {lean}`α`-Hölder on
{lean}`Ω`. If $`u \in H^1_0(\Omega)` is a weak solution of

$`-\partial_i(A^{ij}(x, u)\, \partial_j u) = f - \operatorname{div}(G)` in {lean}`Ω`, $`u = 0` on
$`\partial\Omega`,

that is
$`\int_{\Omega} \langle A(x, u) \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle + \int_{\Omega} f \varphi`
for every test function $`\varphi`, then {lean}`u` agrees almost everywhere on {lean}`Ω` with an
element of $`C^{2,\alpha}(\Omega)` vanishing on $`\partial\Omega`. Every {lean}`G` of class
$`C^{1,\alpha}` on {lean}`Ω` qualifies: its weak divergence is its classical divergence
$`\operatorname{tr} DG` ({name}`ContDiffOn.hasWeakDivergenceOn`), which is {lean}`α`-Hölder on
{lean}`Ω` when $`DG` is. For $`G = 0` the equation is
$`-\partial_i(A^{ij}(x, u)\, \partial_j u) = f`. -/
theorem exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun x => A x s)
      lam Lam)
    (hAC : ∀ i j, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ))
    (hdA : ∀ M : ℝ, ∃ K : ℝ≥0, ∀ i j, HolderOnWith K α
      (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kg : ℝ≥0} (hG : HasWeakDivergenceOn volume Ω G g)
    (hg : HolderOnWith Kg α g Ω) {u : W1p0 volume Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
      (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) :
    ∃ v ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ,
      W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v.extend := by
  obtain ⟨v, hv, huv⟩ :=
    exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq hb hbdry hα
      hα1 hA hAC hdA hf hG hg 0 (g := 0) (by simp)
      (by rw [map_zero, CkHolderSpaceOn.extend_zero]; exact Lp.coeFn_zero ..) hu
  exact ⟨v, by simpa using hv, huv⟩

/-- *The quasilinear Dirichlet problem has a solution in $`C^{2,\alpha}`.* Let $`0 < \alpha < 1`,
let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{2,\alpha}` boundary, and
let $`A(x, s)` be a field of matrices which, on $`\operatorname{closure}(\Omega)`, is uniformly
elliptic with constants $`\lambda, \Lambda` in $`x` for every $`s` and, for every $`M`,
{lean}`α`-Hölder in $`x` with a constant independent of $`s \in [-M, M]` and Lipschitz in
$`s \in [-M, M]` with a constant independent of $`x`. Suppose that the entries of {lean}`A` are
$`C^1` in $`(x, s)` on $`\Omega \times \mathbb{R}`, with derivatives {lean}`α`-Hölder on
$`\Omega \times [-M, M]` for every $`M`, let {lean}`f` be {lean}`α`-Hölder on {lean}`Ω`, let the
vector field {lean}`G` have a weak divergence {lean}`d` on {lean}`Ω` which is {lean}`α`-Hölder on
{lean}`Ω`, and let $`\varphi \in C^{2,\alpha}(\Omega)` be represented by $`g \in H^1(\Omega)`. Then
the problem

$`-\partial_i(A^{ij}(x, u)\, \partial_j u) = f - \operatorname{div}(G)` in {lean}`Ω`, $`u = \varphi`
on $`\partial\Omega`

has a weak solution $`u \in H^1(\Omega)`, that is $`u - g \in H^1_0(\Omega)` and
$`\int_{\Omega} \langle A(x, u) \nabla u, \nabla\psi\rangle = \int_{\Omega} \langle G, \nabla\psi\rangle + \int_{\Omega} f \psi`
for every test function $`\psi`, which agrees almost everywhere on {lean}`Ω` with an element $`v` of
$`C^{2,\alpha}(\Omega)` such that $`v - \varphi` vanishes on $`\partial\Omega`. No uniqueness is
claimed; that every weak solution has this regularity is
{name}`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`.
Every $`\varphi \in C^{2,\alpha}(\Omega)` has such a representative {lean}`g`: it is the restriction
of a $`C^2` function on the whole space
({name (scope := "TauCeti.Analysis.Holder.C2HolderBoundary.Extension")}`TauCeti.CkHolderSpaceOn.exists_contDiff_eq`),
which lies in $`H^1(\Omega)` on the bounded set {lean}`Ω`
({name}`TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact`). -/
theorem exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_value_ae_eq_extend
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (fun x => A x s) lam Lam)
    (hAx : ∀ M : ℝ, ∃ Kx : ℝ≥0, ∀ s ∈ Icc (-M) M,
      HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hAs : ∀ M : ℝ, ∃ L : ℝ≥0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M))
    (hAC : ∀ i j, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ))
    (hdA : ∀ M : ℝ, ∃ K : ℝ≥0, ∀ i j, HolderOnWith K α
      (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kd : ℝ≥0} (hG : HasWeakDivergenceOn volume Ω G d)
    (hdH : HolderOnWith Kd α d Ω) (φ : CkHolderSpaceOn 2 α Ω ℝ) {g : W1p volume Ω 2}
    (hg : W1p.value g =ᵐ[volume.restrict Ω] φ.extend) :
    ∃ u : W1p volume Ω 2, u - g ∈ w1p0Submodule volume Ω 2 ∧
      (∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
        (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
          (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
            ∫ x in Ω, f x * ψ x) ∧
      ∃ v : CkHolderSpaceOn 2 α Ω ℝ,
        v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
          W1p.value u =ᵐ[volume.restrict Ω] v.extend := by
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Ω.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨hAΩ, hAm, hAc⟩ := caratheodory_of_holderOnWith hα hA hAx hAs
  -- The divergence datum is absorbed into the zeroth-order datum `f - d`, bounded on `Ω`.
  have hF : MemLp (fun x => f x - d x) 2 (volume.restrict Ω) :=
    ((hf.sub hdH).memLp_top hα hb hΩm subset_rfl).mono_exponent le_top
  -- **Existence** of a weak solution, by Schauder's fixed-point theorem.
  obtain ⟨u, hug, hu⟩ := exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq hAΩ hAm
    hAc hb g (dirichletForcing (hF.toLp _))
  have hu' : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x := fun ψ => by
    rw [hG.setIntegral_inner_gradient_add_setIntegral_mul_eq
      ((hf.continuousOn hα).locallyIntegrableOn hΩm) ψ,
      hu ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩, dirichletForcing_apply_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp, W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ]
      with x h₁ h₂
    rw [h₁, h₂]
  -- **Regularity** of every weak solution.
  exact ⟨u, hug, hu',
    exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq hb hbdry hα
      hα1 (fun s => (hA s).mono_set subset_closure) hAC hdA hf hG hdH φ hug hg hu'⟩

/-- *The quasilinear Dirichlet problem with zero boundary values has a solution in $`C^{2,\alpha}`.*
Under the hypotheses of
{name}`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_quasilinear_eq`,
the problem

$`-\partial_i(A^{ij}(x, u)\, \partial_j u) = f - \operatorname{div}(G)` in {lean}`Ω`, $`u = 0` on
$`\partial\Omega`

has a weak solution $`u \in H^1_0(\Omega)`, tested against every test function, which agrees almost
everywhere on {lean}`Ω` with an element of $`C^{2,\alpha}(\Omega)` vanishing on $`\partial\Omega`.
No uniqueness is claimed. -/
theorem exists_forall_energyFormH1_quasilinear_eq_and_value_ae_eq_extend
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (fun x => A x s) lam Lam)
    (hAx : ∀ M : ℝ, ∃ Kx : ℝ≥0, ∀ s ∈ Icc (-M) M,
      HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hAs : ∀ M : ℝ, ∃ L : ℝ≥0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M))
    (hAC : ∀ i j, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ univ))
    (hdA : ∀ M : ℝ, ∃ K : ℝ≥0, ∀ i j, HolderOnWith K α
      (fderiv ℝ fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => A p.1 p.2 i j)
      ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ Icc (-M) M))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kg : ℝ≥0} (hG : HasWeakDivergenceOn volume Ω G g)
    (hg : HolderOnWith Kg α g Ω) :
    ∃ u : W1p0 volume Ω 2,
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
        (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
          (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
            ∫ x in Ω, f x * φ x) ∧
      ∃ v ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ,
        W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v.extend := by
  obtain ⟨u, hu0, hu, v, hv, huv⟩ :=
    exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_value_ae_eq_extend hb
      hbdry hα hα1 hA hAx hAs hAC hdA hf hG hg 0 (g := 0)
      (by rw [map_zero, CkHolderSpaceOn.extend_zero]; exact Lp.coeFn_zero ..)
  exact ⟨⟨u, by simpa using hu0⟩, hu, v, by simpa using hv, huv⟩

end PDE

end TauCeti
