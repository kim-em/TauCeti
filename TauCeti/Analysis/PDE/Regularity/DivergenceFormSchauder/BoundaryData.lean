/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundedDomain
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.PDE.Regularity.FrozenCoefficient
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# The global Schauder estimate for divergence-form equations with boundary values

Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{1,\alpha}` boundary: near
every frontier point, in rigid coordinates, $`\Omega` is the region above the graph of a $`C^1`
function with $`\alpha`-Hölder derivative. Let $`u \in H^1(\Omega)` be a weak solution of

$`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div} G` in $`\Omega`, $`u = g` on
$`\partial\Omega`,

that is
$`\int_{\Omega} \langle a \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle + \int_{\Omega} f \varphi`
for every test function $`\varphi`, with the boundary values attained in the sense that
$`u - g \in H^1_0(\Omega)`. Suppose that on $`\operatorname{closure}(\Omega)` the coefficient $`a`
is uniformly elliptic with constants $`\lambda, \Lambda` and $`\alpha`-Hölder with constant
$`K_a \le M`, the field $`G` is $`\alpha`-Hölder with constant $`K_G`, and the boundary datum
$`g \in H^1(\Omega)` has a gradient that agrees almost everywhere with a field $`Dg`,
$`\alpha`-Hölder on $`\operatorname{closure}(\Omega)` with constant $`K_g` and bounded by $`M_g`;
let $`f \in L^q(\Omega)`. This file proves the global $`C^{1,\beta}` estimate: for $`0 < \beta < 1`
with $`\beta \le \alpha` and $`\beta \le 1 - (n + 1) / q`, the gradient $`\nabla u` agrees almost
everywhere on $`\Omega` with a function that is $`\beta`-Hölder on
$`\operatorname{closure}(\Omega)`, with Hölder constant and supremum at most

$`C (K_G + \|f\|_{L^q(\Omega)} + \|u - g\|_{H^1(\Omega)} + K_g + M_g)`,

where $`C` depends only on $`\Omega`, its boundary charts, $`n`, $`\alpha`, $`\beta`, $`q`,
$`\lambda`, $`\Lambda` and $`M`
({forward}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule`). This is
Gilbarg–Trudinger, Theorem 8.33, with boundary values whose gradient is $`\alpha`-Hölder up to the
boundary; for $`g = 0` it is {name}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_isBounded`.

The Dirichlet problem with these data is moreover uniquely solvable: there is exactly one
$`u \in H^1(\Omega)` with $`u - g \in H^1_0(\Omega)` and
$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle = \int_{\Omega} \langle G, \nabla v\rangle + \int_{\Omega} f v`
for every $`v \in H^1_0(\Omega)`, and its gradient is $`\beta`-Hölder up to the boundary with the
estimate above (in the TauCeti.PDE namespace,
{forward (full := TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_and_holderOnWith_gradient_closure)}`existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_and_holderOnWith_gradient_closure`).
This is Gilbarg–Trudinger, Theorem 8.34, for the operator without lower-order terms.

A $`C^{1,\alpha}` boundary is also a $`C^{1,\alpha'}` boundary for every
$`\alpha' \le \min \alpha 1`: near the chart centres the boundary graphs agree with graphs whose
derivative is $`\alpha'`-Hölder
({name (scope := "TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Global")}`TauCeti.PDE.forall_frontier_chart_of_le`).
So the estimate applies at every smaller exponent.

## The argument

The difference $`w = u - g` lies in $`H^1_0(\Omega)` and solves the equation with zero boundary
values $`-\partial_i(a^{ij} \partial_j w) = f - \operatorname{div}(G - H)`, where $`H(x)` is the
vector $`a(x) Dg(x)`, written as the Riesz representative of
$`\eta \mapsto \langle a(x) Dg(x), \eta\rangle`. The field $`H` is $`\alpha`-Hölder on
$`\operatorname{closure}(\Omega)` with constant $`K_a M_g + \Lambda K_g`, so the estimate with zero
boundary values applies to $`w`, and $`\nabla u = \nabla w + Dg`. Existence and uniqueness of the
weak solution is Lax–Milgram on $`H^1_0(\Omega)`, which is coercive since $`\Omega` lies in a ball
(in the TauCeti.PDE namespace,
{name (full := TauCeti.PDE.UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball)}`UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball`).

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 8.33 (the global $`C^{1,\alpha}` estimate) and Theorem 8.34 (solvability of the Dirichlet
  problem in $`C^{1,\alpha}(\operatorname{closure}(\Omega))`).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Gradient InnerProductSpace Distributions

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- The field $`H(x) = a(x) Dg(x)`, written as the Riesz representative of
$`\eta \mapsto \langle a(x) Dg(x), \eta\rangle`, is {lean}`α`-Hölder on {lean}`s` with constant
$`K_a M_g + \Lambda K_g` and bounded by $`\Lambda M_g`, when on {lean}`s` the coefficient {lean}`a`
is uniformly elliptic and {lean}`α`-Hölder with constant $`K_a` and {lean}`Dg` is {lean}`α`-Hölder
with constant $`K_g` and bounded by $`M_g`. -/
private theorem holderOnWith_and_norm_le_continuousLinearMapOfBilin_flip_matrixBilinearForm
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {lam Lam : ℝ}
    {α Ka Kg Mg : ℝ≥0} (hell : UniformlyEllipticOn s a lam Lam)
    (hKa : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) s)
    (hDgK : HolderOnWith Kg α Dg s) (hDgM : ∀ y ∈ s, ‖Dg y‖ ≤ Mg) :
    HolderOnWith (Ka * Mg + Lam.toNNReal * Kg) α
        (fun x => continuousLinearMapOfBilin (matrixBilinearForm (a x)).flip (Dg x)) s ∧
      ∀ x ∈ s, ‖continuousLinearMapOfBilin (matrixBilinearForm (a x)).flip (Dg x)‖ ≤
        (Lam.toNNReal * Mg : ℝ≥0) := by
  have hBM : ∀ x ∈ s, ‖matrixBilinearForm (a x)‖ ≤ (Lam.toNNReal : ℝ) := fun x hx =>
    (hell.opNorm_matrixBilinearForm_le hx).trans (Real.le_coe_toNNReal _)
  refine ⟨(toDual ℝ _).symm.isometry.comp_holderOnWith
    (ContinuousLinearMap.holderOnWith_flip_apply hKa hDgK hBM hDgM), fun x hx => ?_⟩
  rw [continuousLinearMapOfBilin, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map, NNReal.coe_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [ContinuousLinearMap.opNorm_flip]
  exact mul_le_mul (hBM x hx) (hDgM x hx) (norm_nonneg _) (by positivity)

/-- *Lifting the boundary values.* Let {lean}`u` solve
$`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div} G` weakly in {lean}`Ω` and let
$`\nabla g` agree almost everywhere on {lean}`Ω` with a field {lean}`Dg`. Then $`u - g` solves the
same equation with {lean}`G` replaced by $`G - H`, where $`H(x)` is the vector $`a(x) Dg(x)`,
written as the Riesz representative of $`\eta \mapsto \langle a(x) Dg(x), \eta\rangle`. -/
private theorem energyFormH1_sub_ofTestFunctionₗ_eq {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {u g : W1p volume Ω 2}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω))
    (hG : MemLp G 2 (volume.restrict Ω))
    (hH : MemLp (fun x => continuousLinearMapOfBilin (matrixBilinearForm (a x)).flip (Dg x)) 2
      (volume.restrict Ω))
    (hDg : ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
        ∫ x in Ω, f x * φ x) (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 a 0 0 (u - g) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ x in Ω, ⟪G x - continuousLinearMapOfBilin (matrixBilinearForm (a x)).flip (Dg x),
        ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) + ∫ x in Ω, f x * φ x := by
  have hg : energyFormH1 a 0 0 g (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪continuousLinearMapOfBilin (matrixBilinearForm (a x)).flip (Dg x),
        ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ := by
    rw [energyFormH1_def]
    refine integral_congr_ae ?_
    filter_upwards [hDg, gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx hφx
    rw [continuousLinearMapOfBilin_apply, ContinuousLinearMap.flip_apply]
    simp [energyIntegrand_apply, hx, hφx]
  simp_rw [inner_sub_left]
  rw [integral_sub (integrable_inner_gradient_testFunction hG φ)
    (integrable_inner_gradient_testFunction hH φ), ← hg,
    energyFormH1_sub_left (b := 0) (c := 0) hcoeff, hu]
  ring

/-- The bookkeeping of the constants in the global estimate with boundary values. -/
private theorem mul_add_add_le_mul {C₀ M Λ Dβ KG Ka Kg Mg F W : ℝ} (hC₀ : 0 ≤ C₀) (hKa : 0 ≤ Ka)
    (hKaM : Ka ≤ M) (hΛ : 0 ≤ Λ) (hDβ : 0 ≤ Dβ) (hKG : 0 ≤ KG) (hKg : 0 ≤ Kg) (hMg : 0 ≤ Mg)
    (hF : 0 ≤ F) (hW : 0 ≤ W) :
    C₀ * (KG + (Ka * Mg + Λ * Kg) + F + W) + (Kg * Dβ + Mg) ≤
      (C₀ * (1 + M + Λ) + Dβ + 1) * (KG + F + W + Kg + Mg) := by
  nlinarith [mul_nonneg (mul_nonneg hC₀ (sub_nonneg.2 hKaM)) hMg,
    mul_nonneg (mul_nonneg hC₀ (hKa.trans hKaM)) (by positivity : 0 ≤ KG + F + W + Kg),
    mul_nonneg (mul_nonneg hC₀ hΛ) (by positivity : 0 ≤ KG + F + W + Mg),
    mul_nonneg hDβ (by positivity : 0 ≤ KG + F + W + Mg), mul_nonneg hC₀ (add_nonneg hKg hMg)]

/-- *The global $`C^{1,\beta}` estimate with boundary values.* Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{1,\alpha}` boundary: for every
frontier point $`x` there are rigid coordinates $`e` with $`e(x) = 0` and a $`C^1` function
$`\gamma` with $`\gamma 0 = 0` and {lean}`α`-Hölder derivative such that, inside a normal cylinder,
{lean}`Ω` is the region above the graph of $`\gamma`. Let $`0 < \beta < 1` with $`\beta \le \alpha`,
let $`2 \le q` with $`\beta \le 1 - (n + 1) / q`, where $`(n + 1) / \infty = 0`, and let
$`\lambda, \Lambda, M` be given. Then there is a constant $`C`, depending only on these data, with
the following property.

Let $`u, g \in H^1(\Omega)` with $`u - g \in H^1_0(\Omega)` and let $`u` solve
$`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div} G` weakly in {lean}`Ω`, that is
$`\int_{\Omega} \langle a \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle + \int_{\Omega} f \varphi`
for every test function $`\varphi`. Suppose that on $`\operatorname{closure}(\Omega)` the
coefficient $`a` is uniformly elliptic with constants $`\lambda, \Lambda` and {lean}`α`-Hölder with
constant $`K_a \le M`, $`G` is {lean}`α`-Hölder with constant $`K_G`, and $`\nabla g` agrees almost
everywhere on {lean}`Ω` with a field $`Dg` that is {lean}`α`-Hölder with constant $`K_g` and bounded
by $`M_g`; let $`f \in L^q(\Omega)`. Then $`\nabla u` agrees almost everywhere on {lean}`Ω` with a
function $`h` that is {lean}`β`-Hölder on $`\operatorname{closure}(\Omega)`, with Hölder constant
and supremum at most $`C (K_G + \|f\|_{L^q(\Omega)} + \|u - g\|_{H^1(\Omega)} + K_g + M_g)`. -/
theorem exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (lam Lam M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u g : W1p volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG Kg Mg : ℝ≥0},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M → HolderOnWith KG α G (closure (Ω : Set _)) →
      MemLp f q (volume.restrict (Ω : Set _)) →
      u - g ∈ w1p0Submodule volume Ω 2 →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
      HolderOnWith Kg α Dg (closure (Ω : Set _)) → (∀ y ∈ closure (Ω : Set _), ‖Dg y‖ ≤ Mg) →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧
        HolderOnWith (C * (KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + ‖u - g‖ +
          Kg + Mg)).toNNReal β h (closure (Ω : Set _)) ∧
        ∀ y ∈ closure (Ω : Set _), ‖h y‖ ≤
          C * (KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + ‖u - g‖ + Kg + Mg) := by
  set s := closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
  obtain ⟨C₀, hC₀, H₀⟩ :=
    exists_holderOnWith_gradient_closure_of_isBounded hβ hβ1 hβα hq hβq hΩ hchart lam Lam M
  -- A bound `D` for the distances in `closure Ω`, to lower the exponent of `Dg` from `α` to `β`.
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ D :=
    ⟨_, fun x hx y hy => Metric.edist_le_diam_of_mem hΩ.closure hx hy⟩
  set M' : ℝ := max M 0
  have : 0 ≤ M' := le_max_right _ _
  set Dβ : ℝ := (D : ℝ) ^ ((α : ℝ) - β) with hDβdef
  have hDβ : 0 ≤ Dβ := by positivity
  refine ⟨C₀ * (1 + M' + Lam.toNNReal) + Dβ + 1, by positivity,
    fun {u g a G Dg f Ka KG Kg Mg} hell hKa hKaM hKG hf hug hDg hDgK hDgM hu => ?_⟩
  have hα : 0 < α := hβ.trans_le hβα
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  -- The field `H(x) = a(x) Dg(x)`, through the Riesz representation, is Hölder and bounded.
  obtain ⟨hH, hHM⟩ :=
    holderOnWith_and_norm_le_continuousLinearMapOfBilin_flip_matrixBilinearForm hell hKa hDgK hDgM
  -- The data `G`, `H` and the coefficient are integrable on `Ω`.
  obtain ⟨MG, hMG⟩ := (hKG.isBounded_image hΩ.closure).exists_norm_le
  obtain ⟨hcoeff, hG2⟩ := memLp_energyIntegrand_and_memLp_of_holderOnWith (mu := volume) hα
    (D := Ω) subset_closure hell hKa hKG (forall_mem_image.1 hMG)
  have hH2 := (memLp_energyIntegrand_and_memLp_of_holderOnWith (mu := volume) hα (D := Ω)
    subset_closure hell hKa hH hHM).2
  -- `w = u - g ∈ H¹₀(Ω)` solves the equation with zero boundary values and the datum `G - H`.
  obtain ⟨hw', hwae, hwK, hwM⟩ := H₀ (u := ⟨u - g, hug⟩) hell hKa hKaM (hKG.sub hH) hf
    (energyFormH1_sub_ofTestFunctionₗ_eq hcoeff hG2 hH2 hDg hu)
  rw [← Submodule.norm_coe (⟨u - g, hug⟩ : W1p0 volume Ω 2), Submodule.coe_mk] at hwK hwM
  push_cast at hwK hwM
  -- The constants: `K_a ≤ M ≤ M'`.
  have key := mul_add_add_le_mul hC₀ Ka.coe_nonneg (hKaM.trans (le_max_left M 0))
    Lam.toNNReal.coe_nonneg hDβ KG.coe_nonneg Kg.coe_nonneg Mg.coe_nonneg ENNReal.toReal_nonneg
    (norm_nonneg (u - g)) (Mg := Mg)
    (F := (eLpNorm f q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))).toReal)
  refine ⟨fun x => hw' x + Dg x, ?_, ?_, fun y hy => ?_⟩
  · filter_upwards [W1p.gradient_sub_ae u g, hwae, hDg] with x h₁ h₂ h₃
    rw [Subtype.coe_mk] at h₂
    rw [← h₂, h₁, ← h₃, Pi.sub_apply, sub_add_cancel]
  · refine (hwK.add (hDgK.of_le hD hβα)).mono_const ?_
    have hw₀ : 0 ≤ C₀ * (KG + (Ka * Mg + Lam.toNNReal * Kg) +
        (eLpNorm f q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))).toReal +
          ‖u - g‖) := by
      positivity
    rw [← NNReal.coe_le_coe]
    push_cast [Real.coe_toNNReal _ hw₀, ← hDβdef]
    refine le_trans ?_ (Real.le_coe_toNNReal _)
    linarith [Mg.coe_nonneg]
  · calc ‖hw' y + Dg y‖ ≤ ‖hw' y‖ + ‖Dg y‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hwM y hy) (hDgM y hy)
      _ ≤ _ := by linarith [mul_nonneg Kg.coe_nonneg hDβ]


attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace in
/-- *The Dirichlet problem with $`C^{1,\alpha}` boundary values on a $`C^{1,\alpha}` domain is
uniquely solvable, with a gradient Hölder up to the boundary.* Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{1,\alpha}` boundary, given by
rigid graph charts at its frontier points as in
{name}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule`, and let
$`0 < \beta < 1` with $`\beta \le \alpha` and $`\beta \le 1 - (n + 1) / q`, $`q \ge 2`. Let
$`\lambda`, $`\Lambda` and {lean}`M` be given. Then there is a constant $`C \ge 0` with the
following property.

Let $`a` be uniformly elliptic with constants $`\lambda, \Lambda` and {lean}`α`-Hölder with constant
$`K_a \le M` on $`\operatorname{closure}(\Omega)`, let $`G` be {lean}`α`-Hölder with constant $`K_G`
on $`\operatorname{closure}(\Omega)`, and let $`f \in L^q(\Omega)`. Let $`g \in H^1(\Omega)` have a
gradient that agrees almost everywhere on {lean}`Ω` with a function $`Dg` that is {lean}`α`-Hölder
with constant $`K_g` and bounded by $`M_g` on $`\operatorname{closure}(\Omega)`. Then there is
exactly one $`u \in H^1(\Omega)` with $`u - g \in H^1_0(\Omega)` and

$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle = \int_{\Omega} \langle G, \nabla v\rangle + \int_{\Omega} f v`
for every $`v \in H^1_0(\Omega)`,

the weak solution of $`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div} G` in {lean}`Ω`,
$`u = g` on $`\partial\Omega`, and its gradient agrees almost everywhere on {lean}`Ω` with a
function that is {lean}`β`-Hölder on $`\operatorname{closure}(\Omega)`, with Hölder constant and
supremum at most $`C (K_G + \|f\|_{L^q(\Omega)} + \|u - g\|_{H^1(\Omega)} + K_g + M_g)`.

This is Gilbarg–Trudinger's Theorem 8.34 for the operator without lower-order terms. -/
theorem existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_and_holderOnWith_gradient_closure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β)
    (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (lam Lam M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : W1p volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG Kg Mg : ℝ≥0},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M → HolderOnWith KG α G (closure (Ω : Set _)) →
      MemLp f q (volume.restrict (Ω : Set _)) →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
      HolderOnWith Kg α Dg (closure (Ω : Set _)) → (∀ y ∈ closure (Ω : Set _), ‖Dg y‖ ≤ Mg) →
      ∃! u : W1p volume Ω 2, (u - g ∈ w1p0Submodule volume Ω 2 ∧
          ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 u (v : W1p volume Ω 2) =
            (∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
              ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) ∧
        ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
          ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧
          HolderOnWith (C * (KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + ‖u - g‖ +
            Kg + Mg)).toNNReal β h (closure (Ω : Set _)) ∧
          ∀ y ∈ closure (Ω : Set _), ‖h y‖ ≤
            C * (KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + ‖u - g‖ + Kg + Mg) := by
  obtain ⟨C, hC, hreg⟩ := exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule hβ hβ1
    hβα hq hβq hΩ hchart lam Lam M
  refine ⟨C, hC, fun {g a G Dg f Ka KG Kg Mg} hell hKa hKaM hG hf hgD hDg hMg => ?_⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hα : 0 < α := hβ.trans_le hβα
  have hellΩ := hell.mono_set (subset_closure (s := (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
  have ha := aestronglyMeasurable_of_holderOnWith_matrixBilinearForm (mu := volume)
    Ω.isOpen.measurableSet subset_closure hα hKa
  have hG2 : MemLp G 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (hG.memLp_top hα hΩ.closure Ω.isOpen.measurableSet subset_closure).mono_exponent le_top
  obtain ⟨u, ⟨hu0, hu'⟩, huniq⟩ :=
    hellΩ.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_isBounded (c := 0)
      (gamma := 0) hΩ ha aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => le_rfl)
      (hf.mono_exponent hq) hG2 g
  -- The weak equation against `H¹₀(Ω)` gives it against the test functions.
  have htest : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
        ∫ x in Ω, f x * φ x := by
    simpa only [neg_neg] using energyFormH1_ofTestFunctionₗ_eq_of_forall_w1p0 (F := -G)
      fun v => by
        rw [hu' v, Pi.neg_def]
        simp only [inner_neg_left, integral_neg, sub_neg_eq_add]
        exact add_comm _ _
  exact ⟨u, ⟨⟨hu0, hu'⟩, hreg hell hKa hKaM hG hf hu0 hgD hDg hMg htest⟩,
    fun u' hu'' => huniq u' hu''.1⟩

end PDE

end TauCeti
