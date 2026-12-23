/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.DirichletProblem
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Eigenbasis
import TauCeti.Analysis.PDE.Parabolic.Galerkin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galerkin method for the parabolic Dirichlet problem

Let $`\Omega \subseteq \mathbb{R}^n` be open and let $`L(t)` be the divergence-form operator

$`L(t) u = -\partial_i(a^{ij}(t, \cdot) \partial_j u) + b^i(t, \cdot) \partial_i u + c(t, \cdot) u`

with bounded, jointly measurable coefficients, uniformly elliptic for almost every $`t`. The weak
solution $`u \in L^2(t_0, t_1; H^1_0(\Omega))` of $`\partial_t u + L(t) u = f`, $`u = 0` on
$`(t_0, t_1) \times \partial\Omega`, exists by
{name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1` and is unique by
{name}`TauCeti.PDE.ae_eq_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`; let $`w` be its continuous
$`L^2(\Omega)`-valued representative. This file shows that $`u` is the limit of the classical
*Galerkin approximations* built on Dirichlet eigenfunctions.

Let $`\varphi i \in H^1_0(\Omega)` be Dirichlet eigenfunctions of a time-independent symmetric
operator $`L_0` with coercive energy form, whose values form a Hilbert basis $`e` of $`L^2(\Omega)`,
as
{name (scope := "TauCeti.Analysis.PDE.Spectrum.Basic")}`TauCeti.PDE.exists_hilbertBasis_forall_isDirichletEigenvalue`
provides on a bounded domain, for instance for $`L_0 = -\Delta`. For finite index sets $`K(m)` that
eventually contain every finite set, let $`u_m` solve $`\partial_t u_m + L(t) u_m = f` tested
against $`\operatorname{span} \{\varphi i \mid i \in K m\}`, starting from the truncated expansion
$`\sum_{i \in K m} \langle e i, w(t_0)\rangle e i` of the initial value. Then $`u_m \to u` in
$`L^2(t_0, t_1; H^1_0(\Omega))`, and the continuous $`L^2(\Omega)`-valued representatives converge
uniformly on $`[t_0, t_1]`
({forward}`TauCeti.PDE.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin_energyFormH1`).

The Galerkin approximations exist. In every finite-dimensional subspace $`S` of $`H^1_0(\Omega)` and
from every initial value in $`S`, the Galerkin equation has a solution $`u_S \in L^2(t_0, t_1; S)`
with weak time derivative in $`L^2(t_0, t_1; S^*)`, and it satisfies the energy estimate with the
Gårding constants of $`L(t)`, which do not depend on $`S`
({forward}`TauCeti.PDE.exists_galerkinSolution_and_norm_sq_add_mul_integral_le_energyFormH1`). So
the approximations $`u_m` in the spans of eigenfunctions exist for every $`m`, and they converge to
$`u`
({forward}`TauCeti.PDE.exists_galerkinSolution_and_tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_energyFormH1`).
The forcing need not be assumed square integrable there: for a weak
solution it is ({name}`TauCeti.PDE.memLp_of_ae_add_energyFormH1_eq`).

The convergence is the abstract convergence theorem of the Galerkin method in an eigenbasis,
{name (full := TauCeti.HasWeakLineDerivOn.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin_eigenbasis)}`HasWeakLineDerivOn.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin_eigenbasis`,
for the Gelfand triple $`H^1_0(\Omega) \hookrightarrow L^2(\Omega) \hookrightarrow H^{-1}(\Omega)`,
with the energy form of $`L_0` as the coercive form and the energy forms of $`L(t)` as $`A(t)`.
Gårding's inequality for $`L(t)` is {name}`TauCeti.PDE.ae_garding_energyFormH1`, and
$`t \mapsto A(t) v w` is measurable because the coefficients are jointly measurable
({name}`TauCeti.PDE.aestronglyMeasurable_energyFormH1`). The operator $`L_0` that supplies the basis
need not be related to $`L(t)`, and no regularity of $`\partial\Omega` is used.

## Main declarations

* {forward}`TauCeti.PDE.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin_energyFormH1`:
  Galerkin approximations in the spans of eigenfunctions converge to the weak solution.
* {forward}`TauCeti.PDE.exists_galerkinSolution_and_norm_sq_add_mul_integral_le_energyFormH1`:
  Galerkin approximations exist in every finite-dimensional subspace of $`H^1_0(\Omega)`, with an
  energy estimate uniform in the subspace.
* {forward}`TauCeti.PDE.exists_galerkinSolution_and_tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_energyFormH1`:
  the Galerkin approximations in the spans of eigenfunctions exist
  and converge to the weak solution.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §7.1.2, Theorems 1–3.
-/

public section

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
  W1p0.instStrongDualNormedAddCommGroup W1p0.instStrongDualNormedSpace

/-- Shortcut instance for the norm of a subspace of $`H^1_0(\Omega)`; without it, instance search
for the dual of a Galerkin space times out. -/
noncomputable local instance instNormedAddCommGroupSubmoduleW1p0
    (S : Submodule ℝ (W1p0 mu Omega 2)) : NormedAddCommGroup S :=
  Submodule.normedAddCommGroup S

/-- Shortcut instance for the inner product of a subspace of $`H^1_0(\Omega)`, for the same reason.
It is stated over the seminorm of {name}`instNormedAddCommGroupSubmoduleW1p0`, which is the one the
statements below elaborate with, rather than over {name}`Submodule.seminormedAddCommGroup`. -/
noncomputable local instance instInnerProductSpaceSubmoduleW1p0
    (S : Submodule ℝ (W1p0 mu Omega 2)) :
    @InnerProductSpace ℝ S _ (instNormedAddCommGroupSubmoduleW1p0 S).toSeminormedAddCommGroup :=
  Submodule.innerProductSpace S

/-! The next three shortcut instances make the topology, addition and scalar action of a subspace of
$`H^1_0(\Omega)` found by instance search (for instance in
$`\operatorname{StrongDual} \mathbb{R} S`) unfold in one step to those of the two shortcuts above,
which is how they arise from the normed structure. Without them, type-checking the statement of the
convergence theorem has to unfold both sides through the nested Sobolev subtypes, and exceeds the
default heartbeat limit. -/

/-- Shortcut instance for the topology of a subspace of $`H^1_0(\Omega)`, through its norm. -/
noncomputable local instance instTopologicalSpaceSubmoduleW1p0
    (S : Submodule ℝ (W1p0 mu Omega 2)) : TopologicalSpace S :=
  (instNormedAddCommGroupSubmoduleW1p0 S).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Shortcut instance for the addition of a subspace of $`H^1_0(\Omega)`, through its norm. -/
noncomputable local instance instAddCommMonoidSubmoduleW1p0
    (S : Submodule ℝ (W1p0 mu Omega 2)) : AddCommMonoid S :=
  (instNormedAddCommGroupSubmoduleW1p0 S).toSeminormedAddCommGroup.toAddCommGroup.toAddCommMonoid

/-- Shortcut instance for the scalar action on a subspace of $`H^1_0(\Omega)`, through its inner
product. -/
noncomputable local instance instModuleSubmoduleW1p0
    (S : Submodule ℝ (W1p0 mu Omega 2)) : Module ℝ S :=
  (instInnerProductSpaceSubmoduleW1p0 S).toNormedSpace.toModule

variable {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : ℝ → EuclideanSpace ℝ ι → ℝ}
  {a₀ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c₀ : EuclideanSpace ℝ ι → ℝ} {t₀ t₁ lam Lam beta gamma : ℝ}
  {s : Type*} {e : HilbertBasis s ℝ (Lp ℝ 2 (mu.restrict Omega))} {κ : s → ℝ}
  {φ : s → W1p0 mu Omega 2} {K : ℕ → Finset s}

/-- *Convergence of the Galerkin method for the parabolic Dirichlet problem.* Let the coefficients
of $`L(t)` be jointly a.e. strongly measurable on $`(t_0, t_1) \times \Omega`, with $`a(t, \cdot)`
uniformly elliptic with constants $`\lambda, \Lambda`, $`\|b(t, \cdot)\| \le \beta` and
$`\|c(t, \cdot)\| \le \gamma` on $`\Omega` for almost every $`t`. Let $`\varphi i \in H^1_0(\Omega)`
be Dirichlet eigenfunctions of an operator $`L_0` with symmetric coercive energy form,
$`a_0(\varphi i, v) = \kappa i \langle \varphi i, v\rangle_{L^2(\Omega)}`, whose values form a
Hilbert basis {lean}`e` of $`L^2(\Omega)`, and let the finite index sets $`K(m)` tend to
{name}`atTop`.

Let {lean}`u` be a weak solution of $`\partial_t u + L(t) u = f`, $`u = 0` on
$`(t_0, t_1) \times \partial\Omega`, in the sense of
{name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, with continuous
$`L^2(\Omega)`-valued representative {lean}`w`. Let $`u_m \in L^2(t_0, t_1; V_m)` be Galerkin
approximations in $`V_m = \operatorname{span} \{\varphi i \mid i \in K m\}`: $`u_m' + L(t) u_m = f`
tested against $`V_m`, with continuous representatives $`w_m` of their values starting from
$`w_m(t_0) = \sum_{i \in K m} \langle e i, w(t_0)\rangle e i`. Then $`u_m \to u` in
$`L^2(t_0, t_1; H^1_0(\Omega))`, and $`w_m \to w` uniformly on $`[t_0, t_1]`. -/
theorem tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin_energyFormH1
    [DecidableEq ι] (ht : t₀ < t₁)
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
    (hcoeff₀ : MemLp (fun x ↦ energyIntegrand (a₀ x) (b₀ x) (c₀ x)) ⊤ (mu.restrict Omega))
    (hcoercive₀ : IsCoercive (energyFormH1L0 hcoeff₀))
    (hsymm₀ : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a₀ b₀ c₀ (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a₀ b₀ c₀ (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hφ : ∀ i, W1p.value (φ i : W1p mu Omega 2) = e i)
    (heig : ∀ i (v : W1p0 mu Omega 2),
      energyFormH1 a₀ b₀ c₀ (φ i : W1p mu Omega 2) (v : W1p mu Omega 2) =
        κ i * ⟪W1p.value (φ i : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ)
    (hK : Tendsto K atTop atTop)
    {f : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {u : ℝ → W1p0 mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (hd : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t ↦ (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t ↦ W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    {uW : ∀ m, ℝ → Submodule.span ℝ (φ '' K m)}
    {uW' : ∀ m, ℝ → StrongDual ℝ (Submodule.span ℝ (φ '' K m))}
    {wW : ℕ → ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (hW : ∀ m, HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t ↦ (W1p0.valueL ∘L (Submodule.span ℝ (φ '' K m)).subtypeL).gelfandDual
        (W1p0.valueL (uW m t : W1p0 mu Omega 2))) (uW' m) 1)
    (huW : ∀ m, MemLp (uW m) 2 (volume.restrict (Ioo t₀ t₁)))
    (huW' : ∀ m, MemLp (uW' m) 2 (volume.restrict (Ioo t₀ t₁)))
    (heqW : ∀ m, ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ k : Submodule.span ℝ (φ '' K m),
      uW' m t k + energyFormH1 (a t) (b t) (c t) ((uW m t : W1p0 mu Omega 2) : W1p mu Omega 2)
        ((k : W1p0 mu Omega 2) : W1p mu Omega 2) = f t k)
    (hwW : ∀ m, ContinuousOn (wW m) (Icc t₀ t₁))
    (haeW : ∀ m, (fun t ↦ W1p0.valueL (uW m t : W1p0 mu Omega 2))
      =ᵐ[volume.restrict (Ioo t₀ t₁)] wW m)
    (h₀ : ∀ m, wW m t₀ = ∑ i ∈ K m, ⟪e i, w t₀⟫_ℝ • e i) :
    Tendsto (fun m ↦ ∫ t in Ioo t₀ t₁, ‖u t - uW m t‖ ^ 2) atTop (𝓝 0) ∧
      TendstoUniformlyOn wW w atTop (Icc t₀ t₁) := by
  obtain ⟨A, hα, hβ, hA_apply, hmeas, hΛ, hG⟩ :=
    exists_garding_energyFormH1_of_lt ht ha hb hc hell hb_bound hc_bound
  have heqA := ae_add_apply_eq_of_energyFormH1 hA_apply heq
  refine
    HasWeakLineDerivOn.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin_eigenbasis
    (f := f) hcoercive₀ (energyFormH1L0_comm hcoeff₀ hsymm₀) W1p0.valueL_injective
    (fun i ↦ by rw [W1p0.valueL_apply]; exact hφ i)
    (fun i v ↦ by rw [energyFormH1L0_apply, W1p0.valueL_apply, W1p0.valueL_apply]; exact heig i v)
    hK hd hu hu' hα hβ hG hmeas hΛ heqA hw hae hW huW huW' (fun m ↦ ?_) hwW haeW h₀
  filter_upwards [hA_apply, heqW m] with t hAt heqt k
  rw [hAt, heqt]

/-- *Galerkin approximations of the parabolic Dirichlet problem.* Under the hypotheses on the
coefficients of {name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, let
$`f \in L^2(t_0, t_1; H^{-1}(\Omega))` and let {lean}`S` be a finite-dimensional subspace of
$`H^1_0(\Omega)`. Then for every $`x \in S` there is a Galerkin approximation
$`u_S \in L^2(t_0, t_1; S)` of $`\partial_t u + L(t) u = f` in {lean}`S` with initial value
{lean}`x`: $`u_S` is continuous on $`[t_0, t_1]` with $`u_S(t_0) = x`, its values in $`S^*` have a
weak time derivative $`u_S' \in L^2(t_0, t_1; S^*)`, and

$`u_S'(t)(k) + a_t(u_S(t), k) = f(t)(k)` for every $`k \in S`, for almost every $`t`,

where $`a_t` is the energy form of $`L(t)`. With $`\alpha = \lambda / 2` and
$`\kappa = \lambda / 2 + |\gamma| + \beta^2 / (2 \lambda)` the Gårding constants of $`L(t)`, where
$`\|b\| \le \beta` and $`\|c\| \le \gamma`, it satisfies for every $`t \in [t_0, t_1]` the energy
estimate

$`\|u_S(t)\|^2_{L^2(\Omega)} + \alpha \int_{t_0}^t \|u_S\|^2_{H^1_0(\Omega)}`
$`\quad \le \exp(2 \kappa (t - t_0)) \left(\|x\|^2_{L^2(\Omega)} + \alpha^{-1} \int_{t_0}^t \|f\|^2_{H^{-1}(\Omega)}\right)`,

whose constants do not depend on {lean}`S`. -/
theorem exists_galerkinSolution_and_norm_sq_add_mul_integral_le_energyFormH1 [DecidableEq ι]
    (ht : t₀ < t₁)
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
    {f : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} (hf : MemLp f 2 (volume.restrict (Ioo t₀ t₁)))
    (S : Submodule ℝ (W1p0 mu Omega 2)) [FiniteDimensional ℝ S] (x : S) :
    ∃ (uS : ℝ → S) (uS' : ℝ → StrongDual ℝ S), ContinuousOn uS (Icc t₀ t₁) ∧ uS t₀ = x ∧
      MemLp uS 2 (volume.restrict (Ioo t₀ t₁)) ∧ MemLp uS' 2 (volume.restrict (Ioo t₀ t₁)) ∧
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
        (fun t ↦ (W1p0.valueL ∘L S.subtypeL).gelfandDual
          (W1p0.valueL (uS t : W1p0 mu Omega 2))) uS' 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ k : S,
        uS' t k + energyFormH1 (a t) (b t) (c t) ((uS t : W1p0 mu Omega 2) : W1p mu Omega 2)
          ((k : W1p0 mu Omega 2) : W1p mu Omega 2) = f t k) ∧
      ∀ t ∈ Icc t₀ t₁, ‖W1p0.valueL (uS t : W1p0 mu Omega 2)‖ ^ 2 +
          lam / 2 * ∫ s in t₀..t, ‖uS s‖ ^ 2 ≤
        Real.exp (2 * (lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) * (t - t₀)) *
          (‖W1p0.valueL (x : W1p0 mu Omega 2)‖ ^ 2 + (lam / 2)⁻¹ * ∫ s in t₀..t, ‖f s‖ ^ 2) := by
  -- `have` then `obtain`: destructuring the applications directly times out in elaboration.
  have hA := exists_garding_energyFormH1_of_lt ht ha hb hc hell hb_bound hc_bound
  obtain ⟨A, hα, hβ, hA_apply, hmeas, hΛ, hG⟩ := hA
  have hinj : Function.Injective (W1p0.valueL ∘ S.subtypeₗᵢ) := by
    rw [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype]
    exact W1p0.valueL_injective.comp Subtype.val_injective
  have hex := exists_galerkinSolution_and_norm_sq_add_mul_integral_le S.subtypeₗᵢ hinj hmeas
    hΛ hf hα hβ hG x
  obtain ⟨uS, uS', hu, hu₀, hu2, hu'2, hd, heq, hE⟩ := hex
  simp only [Submodule.subtypeₗᵢ_toContinuousLinearMap, Submodule.coe_subtypeₗᵢ,
    Submodule.coe_subtype] at hd heq hE
  refine ⟨uS, uS', hu, hu₀, hu2, hu'2, hd, ?_, hE⟩
  filter_upwards [hA_apply] with t hAt k
  rw [← hAt]
  exact heq t k

/-- *The Galerkin method for the parabolic Dirichlet problem.* Under the hypotheses of
{name}`TauCeti.PDE.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin_energyFormH1` on
the coefficients of $`L(t)`, the eigenfunctions $`\varphi i` of $`L_0` and the index sets $`K(m)`,
let {lean}`u` be a weak solution of $`\partial_t u + L(t) u = f`, $`u = 0` on
$`(t_0, t_1) \times \partial\Omega`, with continuous $`L^2(\Omega)`-valued representative {lean}`w`.
Then the Galerkin approximations exist: for every $`m` there is $`u_m \in L^2(t_0, t_1; V_m)`,
$`V_m = \operatorname{span} \{\varphi i \mid i \in K m\}`, continuous on $`[t_0, t_1]` and starting
from the truncated expansion $`u_m(t_0) = \sum_{i \in K m} \langle e i, w(t_0)\rangle e i`, with a
weak time derivative $`u_m' \in L^2(t_0, t_1; V_m^*)`, that solves $`\partial_t u_m + L(t) u_m = f`
tested against $`V_m`. They converge to {lean}`u`: $`u_m \to u` in $`L^2(t_0, t_1; H^1_0(\Omega))`,
and $`u_m \to w` uniformly on $`[t_0, t_1]` in $`L^2(\Omega)`. -/
theorem exists_galerkinSolution_and_tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_energyFormH1
    [DecidableEq ι] (ht : t₀ < t₁)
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
    (hcoeff₀ : MemLp (fun x ↦ energyIntegrand (a₀ x) (b₀ x) (c₀ x)) ⊤ (mu.restrict Omega))
    (hcoercive₀ : IsCoercive (energyFormH1L0 hcoeff₀))
    (hsymm₀ : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a₀ b₀ c₀ (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a₀ b₀ c₀ (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hφ : ∀ i, W1p.value (φ i : W1p mu Omega 2) = e i)
    (heig : ∀ i (v : W1p0 mu Omega 2),
      energyFormH1 a₀ b₀ c₀ (φ i : W1p mu Omega 2) (v : W1p mu Omega 2) =
        κ i * ⟪W1p.value (φ i : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ)
    (hK : Tendsto K atTop atTop)
    {f : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {u : ℝ → W1p0 mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (hd : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t ↦ (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t ↦ W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w) :
    ∃ (uW : ∀ m, ℝ → Submodule.span ℝ (φ '' K m))
      (uW' : ∀ m, ℝ → StrongDual ℝ (Submodule.span ℝ (φ '' K m))),
      (∀ m, ContinuousOn (uW m) (Icc t₀ t₁)) ∧
      (∀ m, W1p0.valueL (uW m t₀ : W1p0 mu Omega 2) = ∑ i ∈ K m, ⟪e i, w t₀⟫_ℝ • e i) ∧
      (∀ m, MemLp (uW m) 2 (volume.restrict (Ioo t₀ t₁))) ∧
      (∀ m, MemLp (uW' m) 2 (volume.restrict (Ioo t₀ t₁))) ∧
      (∀ m, HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
        (fun t ↦ (W1p0.valueL ∘L (Submodule.span ℝ (φ '' K m)).subtypeL).gelfandDual
          (W1p0.valueL (uW m t : W1p0 mu Omega 2))) (uW' m) 1) ∧
      (∀ m, ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ k : Submodule.span ℝ (φ '' K m),
        uW' m t k + energyFormH1 (a t) (b t) (c t) ((uW m t : W1p0 mu Omega 2) : W1p mu Omega 2)
          ((k : W1p0 mu Omega 2) : W1p mu Omega 2) = f t k) ∧
      Tendsto (fun m ↦ ∫ t in Ioo t₀ t₁, ‖u t - uW m t‖ ^ 2) atTop (𝓝 0) ∧
      TendstoUniformlyOn (fun m t ↦ W1p0.valueL (uW m t : W1p0 mu Omega 2)) w atTop
        (Icc t₀ t₁) := by
  have hf := memLp_of_ae_add_energyFormH1_eq ha hb hc hell hb_bound hc_bound hu hu' heq
  -- The truncated expansion of `w(t₀)` lies in `V_m`, so the Galerkin approximation in `V_m`
  -- starting from it exists.
  have hex : ∀ m, ∃ (uS : ℝ → Submodule.span ℝ (φ '' K m))
      (uS' : ℝ → StrongDual ℝ (Submodule.span ℝ (φ '' K m))), ContinuousOn uS (Icc t₀ t₁) ∧
      W1p0.valueL (uS t₀ : W1p0 mu Omega 2) = ∑ i ∈ K m, ⟪e i, w t₀⟫_ℝ • e i ∧
      MemLp uS 2 (volume.restrict (Ioo t₀ t₁)) ∧ MemLp uS' 2 (volume.restrict (Ioo t₀ t₁)) ∧
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
        (fun t ↦ (W1p0.valueL ∘L (Submodule.span ℝ (φ '' K m)).subtypeL).gelfandDual
          (W1p0.valueL (uS t : W1p0 mu Omega 2))) uS' 1 ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ k : Submodule.span ℝ (φ '' K m),
        uS' t k + energyFormH1 (a t) (b t) (c t) ((uS t : W1p0 mu Omega 2) : W1p mu Omega 2)
          ((k : W1p0 mu Omega 2) : W1p mu Omega 2) = f t k := by
    intro m
    have : FiniteDimensional ℝ (Submodule.span ℝ (φ '' K m)) :=
      FiniteDimensional.span_of_finite ℝ ((K m).finite_toSet.image φ)
    have hS := exists_galerkinSolution_and_norm_sq_add_mul_integral_le_energyFormH1 ht ha hb hc hell
      hb_bound hc_bound hf (Submodule.span ℝ (φ '' K m))
      ⟨∑ i ∈ K m, ⟪e i, w t₀⟫_ℝ • φ i, Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem φ hi))⟩
    obtain ⟨uS, uS', hu, hu₀, hu2, hu'2, hd, heq, -⟩ := hS
    refine ⟨uS, uS', hu, ?_, hu2, hu'2, hd, heq⟩
    simp [hu₀, map_sum, W1p0.valueL_apply, hφ]
  choose uW uW' hcont h₀ huW huW' hW heqW using hex
  refine ⟨uW, uW', hcont, h₀, huW, huW', hW, heqW, ?_⟩
  exact tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin_energyFormH1 ht ha hb hc
    hell hb_bound hc_bound hcoeff₀ hcoercive₀ hsymm₀ hφ heig hK hd hu hu' heq hw hae hW huW huW'
    heqW (fun m ↦ (W1p0.valueL.continuous.comp continuous_subtypeVal).comp_continuousOn
      (hcont m)) (fun _ ↦ EventuallyEq.rfl) h₀

end TauCeti.PDE
