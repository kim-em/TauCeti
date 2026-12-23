/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import TauCeti.Analysis.PDE.HeatKernel.Resolvent
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakLaplacianLp
import TauCeti.Analysis.PDE.HeatKernel.Generator
import TauCeti.Analysis.PDE.Regularity.Hessian.Poisson
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Measure.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# $`W^{2,p}` solutions of $`u - \Delta u = f` on the whole space

Let $`E` be a finite-dimensional real inner product space and $`1 < p < \infty`. This file shows
that $`1 - \Delta` is an isomorphism of Banach spaces

$`W^{2,p}(E) \simeq L^p(E)`, $`w \mapsto w - \Delta w = w - \operatorname{tr} D^2 w`

({forward}`TauCeti.Wkp.oneSubLaplacianEquiv`), where $`\Delta` is the weak Laplacian
{name}`TauCeti.Wkp.laplacianL` and $`D^2w` is the weak Hessian, and that its inverse is convolution
with the heat resolvent kernel $`G_1 = \int_0^\infty e^{-t} K_t \, dt`
({forward}`TauCeti.Wkp.value_oneSubLaplacianEquiv_symm_ae`).

This is the solution operator used to upgrade the integrability of strong solutions of nondivergence
equations (Gilbarg–Trudinger, Lemma 9.16): an equation whose principal coefficient is close to the
identity is a small perturbation of $`u - \Delta u = f`, and the solution operator
$`(1 - \Delta)^{-1}` acts on every $`L^p`, $`1 < p < \infty`, by the same convolution. So the
perturbed equation can be solved by a contraction in $`W^{2,p}` and in $`W^{2,r}` simultaneously,
with the same iterates.

## The argument

The convolution $`G_1 \star f` is the resolvent $`(1 - A)^{-1} f` of the generator $`A` of the heat
semigroup on $`L^p` ({name}`TauCeti.isResolventAt_generator_heatSemigroup`), and $`A` is the
distributional Laplacian on its natural domain $`\{f \in L^p : \Delta f \in L^p\}`
({name}`TauCeti.generator_heatSemigroup_eq_weakLaplacianLp`). So $`v = G_1 \star f` lies in $`L^p`
with $`\Delta v = v - f \in L^p` in the sense of distributions, and by $`W^{2,p}` regularity for
Poisson's equation ({name}`TauCeti.exists_wkp_two_value_ae_eq_of_integral_laplacian_mul_eq`) it is
the value of an element $`w` of $`W^{2,p}(E)` with $`tr D^2w = v - f`: $`1 - \Delta` is onto.
Conversely, for $`w \in W^{2,p}(E)` the weak Laplacian is the distributional Laplacian of $`w`, so
$`(w, \Delta w)` lies on the graph of $`A`, and $`(1 - A)^{-1} (w - \Delta w) = w`. In particular
$`1 - \Delta` is injective, and its inverse is bounded by the open mapping theorem.

The same holds at every $`\mu > 0`: $`G_{\mu} \star (\mu w - \Delta w) = w` for $`w \in W^{2,p}(E)`.
The kernel does not depend on the exponent, so solutions of $`\mu w - \Delta w = f` in $`W^{2,p}(E)`
and in $`W^{2,r}(E)` agree almost everywhere.

## Main declarations

* {forward}`TauCeti.Wkp.oneSubLaplacianL`: the bounded operator $`w \mapsto w - \Delta w` from
  $`W^{2,p}(E)` to $`L^p(E)`, which is $`w - tr D^2w` almost everywhere
  ({forward}`TauCeti.Wkp.oneSubLaplacianL_ae`, the case $`\mu = 1` of
  {name}`TauCeti.Wkp.smul_valueL_sub_laplacianL_ae` for $`\mu - \Delta`).
* {forward}`TauCeti.Wkp.heatResolventKernel_convolution_smul_valueL_sub_laplacianL_ae_eq`:
  $`G_{\mu} \star (\mu w - \Delta w) = w` for $`\mu > 0`, and its case $`\mu = 1`,
  {forward}`TauCeti.Wkp.heatResolventKernel_convolution_oneSubLaplacianL_ae_eq`.
* {forward}`TauCeti.Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq`: solutions of
  $`\mu w - \Delta w = f` in $`W^{2,p}(E)` and in $`W^{2,r}(E)` agree almost everywhere.
* {forward}`TauCeti.Wkp.oneSubLaplacianL_injective`,
  {forward}`TauCeti.Wkp.oneSubLaplacianL_surjective`: $`1 - \Delta` is a bijection for
  $`1 < p < \infty`.
* {forward}`TauCeti.Wkp.smul_valueL_sub_laplacianL_injective`,
  {forward}`TauCeti.Wkp.smul_valueL_sub_laplacianL_surjective`: more generally $`\mu - \Delta` is
  injective, and onto $`L^p(E)`, for every $`\mu > 0`, the starting point of the method of
  continuity for shifted equations.
* {forward}`TauCeti.Wkp.oneSubLaplacianEquiv`: $`1 - \Delta` as an isomorphism
  $`W^{2,p}(E) \simeq L^p(E)` (a continuous $`\mathbb{R}`-linear equivalence).
* {forward}`TauCeti.Wkp.value_oneSubLaplacianEquiv_symm_ae`: its inverse is convolution with $`G_1`.
* {forward}`TauCeti.exists_wkp_value_ae_eq_heatResolventKernel_convolution`: for $`f \in L^p(E)`,
  $`G_1 \star f` is the value of an element $`w` of $`W^{2,p}(E)` solving $`w - tr D^2w = f`.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 9.9, Lemma 9.16 and §9.5.
* E. M. Stein, _Singular Integrals and Differentiability Properties of Functions_, Chapter V,
  §3.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory TopologicalSpace
open scoped Convolution ENNReal Laplacian

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace Wkp

/-- *The operator $`1 - \Delta` on $`W^{2,p}(E)`*: $`w \mapsto w - \Delta w`, where $`\Delta` is the
weak Laplacian {name}`TauCeti.Wkp.laplacianL`. -/
def oneSubLaplacianL :
    Wkp (volume : Measure E) ⊤ p 2 →L[ℝ] Lp ℝ p ((volume : Measure E).restrict (⊤ : Opens E)) :=
  valueL 2 - valueL 0 ∘L laplacianL 0

/-- The defining formula of {name}`TauCeti.Wkp.oneSubLaplacianL`. -/
theorem oneSubLaplacianL_apply (w : Wkp (volume : Measure E) ⊤ p 2) :
    oneSubLaplacianL w = value 2 w - value 0 (laplacianL 0 w) := by
  rw [oneSubLaplacianL, _root_.sub_apply, ContinuousLinearMap.comp_apply, valueL_apply,
    valueL_apply]

/-- {name}`TauCeti.Wkp.oneSubLaplacianL` sends {lean}`w` to the class of
$`x \mapsto w(x) - tr D^2w(x)`, where $`D^2w` is the weak Hessian. -/
theorem oneSubLaplacianL_ae (w : Wkp (volume : Measure E) ⊤ p 2) :
    (oneSubLaplacianL w : E → ℝ) =ᵐ[volume]
      fun x ↦ value 2 w x - LinearMap.trace ℝ E (iteratedGradient 1 w x) := by
  simpa only [oneSubLaplacianL, one_smul, one_mul] using
    (smul_valueL_sub_laplacianL_ae 1 w).filter_mono Measure.ae_le_ae_restrict_coe_opens_top

/-- The value of $`w \in W^{2,p}(E)` and its weak Laplacian lie on the graph of the distributional
Laplacian on $`L^p(E)`. -/
private theorem mem_graph_weakLaplacianLp (w : Wkp (volume : Measure E) ⊤ p 2) :
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume) (value 2 w),
      castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume) (value 0 (laplacianL 0 w))) ∈
      (weakLaplacianLp E ℝ p).graph := by
  refine mem_graph_weakLaplacianLp_iff.2 fun φ ↦ ?_
  simpa only [coeFn_castLpₗᵢ] using integral_laplacian_smul_value_eq_laplacianL 0 w φ

/-- Convolution with the heat resolvent kernel $`G_{\mu}` is the resolvent of the distributional
Laplacian on $`L^p(E)` at $`\mu > 0`. -/
private theorem isResolventAt_weakLaplacianLp (hp_top : p ≠ ⊤) {μ : ℝ} (hμ : 0 < μ) :
    LinearPMap.IsResolventAt (weakLaplacianLp E ℝ p) μ
      (convolutionLp hp_top (heatResolventKernel μ) volume) := by
  rw [← generator_heatSemigroup_eq_weakLaplacianLp hp_top]
  exact isResolventAt_generator_heatSemigroup hp_top hμ

/-- *Convolution with $`G_{\mu}` inverts $`\mu - \Delta` on $`W^{2,p}(E)`*: for $`1 \le p < \infty`,
$`\mu > 0` and $`w \in W^{2,p}(E)`, $`G_{\mu} \star (\mu w - \Delta w) = w` almost everywhere, where
$`G_{\mu}` is the heat resolvent kernel at {lean}`μ`. -/
theorem heatResolventKernel_convolution_smul_valueL_sub_laplacianL_ae_eq (hp_top : p ≠ ⊤)
    {μ : ℝ} (hμ : 0 < μ) (w : Wkp (volume : Measure E) ⊤ p 2) :
    heatResolventKernel μ ⋆ ((μ • valueL 2 - valueL 0 ∘L laplacianL 0 :
      Wkp (volume : Measure E) ⊤ p 2 →L[ℝ]
        Lp ℝ p ((volume : Measure E).restrict (⊤ : Opens E))) w : E → ℝ) =ᵐ[volume]
      value 2 w := by
  set F := castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume) (value 2 w)
  set G := castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume) (value 0 (laplacianL 0 w))
  have hR := ((LinearPMap.isResolventAt_iff_forall_mem_graph.1
    (isResolventAt_weakLaplacianLp (E := E) hp_top hμ)).2 (F, G)) (mem_graph_weakLaplacianLp w)
  have hFG : (μ • F - G : Lp ℝ p volume) =ᵐ[volume]
      ((μ • valueL 2 - valueL 0 ∘L laplacianL 0 : Wkp (volume : Measure E) ⊤ p 2 →L[ℝ]
        Lp ℝ p ((volume : Measure E).restrict (⊤ : Opens E))) w : E → ℝ) := by
    filter_upwards [Lp.coeFn_sub (μ • F) G, Lp.coeFn_smul μ F,
      (Lp.coeFn_sub (μ • value 2 w) (value 0 (laplacianL 0 w))).filter_mono
        Measure.ae_le_ae_restrict_coe_opens_top,
      (Lp.coeFn_smul μ (value 2 w)).filter_mono Measure.ae_le_ae_restrict_coe_opens_top]
      with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, coeFn_castLpₗᵢ, coeFn_castLpₗᵢ, _root_.sub_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, valueL_apply, valueL_apply, h₃,
      Pi.sub_apply, h₄, Pi.smul_apply]
  rw [← convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hFG]
  refine (convolutionLp_ae_eq_convolution_coeFn hp_top (integrable_heatResolventKernel hμ)
    _).symm.trans ?_
  rw [hR]
  exact .of_forall (coeFn_castLpₗᵢ _ _)

/-- *Convolution with $`G_1` inverts $`1 - \Delta` on $`W^{2,p}(E)`*: for $`1 \le p < \infty` and
$`w \in W^{2,p}(E)`, $`G_1 \star (w - \Delta w) = w` almost everywhere, where $`G_1` is the heat
resolvent kernel at $`1`. -/
theorem heatResolventKernel_convolution_oneSubLaplacianL_ae_eq (hp_top : p ≠ ⊤)
    (w : Wkp (volume : Measure E) ⊤ p 2) :
    heatResolventKernel 1 ⋆ (oneSubLaplacianL w : E → ℝ) =ᵐ[volume] value 2 w := by
  simpa only [oneSubLaplacianL, one_smul] using
    heatResolventKernel_convolution_smul_valueL_sub_laplacianL_ae_eq hp_top one_pos w

/-- *Solutions of $`\mu w - \Delta w = f` agree across exponents.* Let $`1 \le p, r < \infty` and
$`\mu > 0`. If $`v \in W^{2,p}(E)` and $`w \in W^{2,r}(E)` satisfy
$`\mu v - tr D^2v = \mu w - tr D^2w` almost everywhere, where $`D^2` is the weak Hessian, then
$`v = w` almost everywhere: both are $`G_{\mu} \star f` for the common right-hand side $`f`. -/
theorem value_ae_eq_of_smul_value_sub_trace_ae_eq {r : ℝ≥0∞} [Fact (1 ≤ r)] (hp_top : p ≠ ⊤)
    (hr_top : r ≠ ⊤) {μ : ℝ} (hμ : 0 < μ) {v : Wkp (volume : Measure E) ⊤ p 2}
    {w : Wkp (volume : Measure E) ⊤ r 2}
    (h : ∀ᵐ x, μ * value 2 v x - LinearMap.trace ℝ E (iteratedGradient 1 v x) =
      μ * value 2 w x - LinearMap.trace ℝ E (iteratedGradient 1 w x)) :
    (value 2 v : E → ℝ) =ᵐ[volume] value 2 w := by
  have hv := (smul_valueL_sub_laplacianL_ae μ v).filter_mono Measure.ae_le_ae_restrict_coe_opens_top
  have hw := (smul_valueL_sub_laplacianL_ae μ w).filter_mono Measure.ae_le_ae_restrict_coe_opens_top
  have hf := hv.trans (EventuallyEq.trans h hw.symm)
  refine (heatResolventKernel_convolution_smul_valueL_sub_laplacianL_ae_eq hp_top hμ v).symm.trans
    ?_
  rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hf]
  exact heatResolventKernel_convolution_smul_valueL_sub_laplacianL_ae_eq hr_top hμ w

/-- *$`\mu - \Delta` is injective on $`W^{2,p}(E)`* for $`\mu > 0` and every $`1 \le p \le \infty`:
if $`\mu w - \Delta w = 0`, then $`w = 0`. -/
theorem smul_valueL_sub_laplacianL_injective {μ : ℝ} (hμ : 0 < μ) :
    Function.Injective
      (μ • valueL 2 - valueL 0 ∘L laplacianL 0 : Wkp (volume : Measure E) ⊤ p 2 →L[ℝ]
        Lp ℝ p ((volume : Measure E).restrict (⊤ : Opens E))) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  -- The weak Laplacian of `w` is `μ w`, so `(w, μ • w)` lies on the graph of the distributional
  -- Laplacian.
  rw [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, valueL_apply,
    valueL_apply, sub_eq_zero] at hw
  have hmem := mem_graph_weakLaplacianLp w
  rw [← hw, map_smul] at hmem
  have hF := eq_zero_of_mem_graph_weakLaplacianLp_smul hμ hmem
  rw [LinearIsometryEquiv.map_eq_zero_iff] at hF
  exact Wkp.ext 2 (by rw [hF, value_zero'])

/-- *$`1 - \Delta` is injective on $`W^{2,p}(E)`*: if $`w - \Delta w = 0`, then $`w = 0`. -/
theorem oneSubLaplacianL_injective :
    Function.Injective (oneSubLaplacianL (E := E) (p := p)) := by
  simpa only [oneSubLaplacianL, one_smul] using
    smul_valueL_sub_laplacianL_injective (E := E) (p := p) one_pos

/-- *$`\mu - \Delta` is onto $`L^p(E)` from $`W^{2,p}(E)`* for $`\mu > 0` and $`1 < p < \infty`:
every $`f \in L^p(E)` is $`\mu w - \Delta w` for some $`w \in W^{2,p}(E)`, namely the element with
value $`G_{\mu} \star f`. -/
theorem smul_valueL_sub_laplacianL_surjective (hp : 1 < p) (hp_top : p ≠ ⊤) {μ : ℝ}
    (hμ : 0 < μ) :
    Function.Surjective
      (μ • valueL 2 - valueL 0 ∘L laplacianL 0 : Wkp (volume : Measure E) ⊤ p 2 →L[ℝ]
        Lp ℝ p ((volume : Measure E).restrict (⊤ : Opens E))) := by
  intro y
  set y' := castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume) y
  set R := convolutionLp hp_top (heatResolventKernel μ) (volume : Measure E) (F := ℝ)
  have hg := mem_graph_weakLaplacianLp_iff.1 ((LinearPMap.isResolventAt_iff_forall_mem_graph.1
    (isResolventAt_weakLaplacianLp (E := E) hp_top hμ)).1 y')
  obtain ⟨w, hwv, hwtr⟩ := exists_wkp_two_value_ae_eq_of_integral_laplacian_mul_eq hp hp_top
    (Lp.memLp (R y')) (Lp.memLp (μ • R y' - y')) fun φ hφ hc ↦ by
      exact hg ⟨φ, hφ, hc, fun _ _ ↦ Opens.mem_top _⟩
  refine ⟨w, Lp.ext ?_⟩
  rw [Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top]
  filter_upwards [(smul_valueL_sub_laplacianL_ae μ w).filter_mono
      Measure.ae_le_ae_restrict_coe_opens_top, hwv, hwtr, Lp.coeFn_sub (μ • R y') y',
    Lp.coeFn_smul μ (R y')] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, Pi.sub_apply, h₅, Pi.smul_apply, coeFn_castLpₗᵢ, smul_eq_mul]
  ring

/-- *$`1 - \Delta` is onto $`L^p(E)` from $`W^{2,p}(E)`* for $`1 < p < \infty`: every
$`f \in L^p(E)` is $`w - \Delta w` for some $`w \in W^{2,p}(E)`. -/
theorem oneSubLaplacianL_surjective (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (oneSubLaplacianL (E := E) (p := p)) := by
  simpa only [oneSubLaplacianL, one_smul] using
    smul_valueL_sub_laplacianL_surjective (E := E) hp hp_top one_pos

/-- *$`1 - \Delta` as an isomorphism $`W^{2,p}(E) \simeq L^p(E)`* for $`1 < p < \infty`:
$`w \mapsto w - \Delta w`, where $`\Delta` is the weak Laplacian. Its inverse is convolution with
the heat resolvent kernel ({forward}`TauCeti.Wkp.value_oneSubLaplacianEquiv_symm_ae`). -/
def oneSubLaplacianEquiv (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Wkp (volume : Measure E) ⊤ p 2 ≃L[ℝ] Lp ℝ p ((volume : Measure E).restrict (⊤ : Opens E)) :=
  ContinuousLinearEquiv.ofBijective oneSubLaplacianL
    (LinearMap.ker_eq_bot.2 oneSubLaplacianL_injective)
    (LinearMap.range_eq_top.2 (oneSubLaplacianL_surjective hp hp_top))

/-- {name}`TauCeti.Wkp.oneSubLaplacianEquiv` is {name}`TauCeti.Wkp.oneSubLaplacianL`. -/
theorem oneSubLaplacianEquiv_apply (hp : 1 < p) (hp_top : p ≠ ⊤)
    (w : Wkp (volume : Measure E) ⊤ p 2) :
    oneSubLaplacianEquiv hp hp_top w = oneSubLaplacianL w :=
  congr_fun (ContinuousLinearEquiv.coeFn_ofBijective _ _ _) w

/-- {name}`TauCeti.Wkp.oneSubLaplacianL` undoes the inverse of
{name}`TauCeti.Wkp.oneSubLaplacianEquiv`. -/
theorem oneSubLaplacianL_oneSubLaplacianEquiv_symm (hp : 1 < p) (hp_top : p ≠ ⊤)
    (f : Lp ℝ p ((volume : Measure E).restrict (⊤ : Opens E))) :
    oneSubLaplacianL ((oneSubLaplacianEquiv hp hp_top).symm f) = f :=
  ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ f

/-- The inverse of {name}`TauCeti.Wkp.oneSubLaplacianEquiv` undoes
{name}`TauCeti.Wkp.oneSubLaplacianL`. -/
theorem oneSubLaplacianEquiv_symm_oneSubLaplacianL (hp : 1 < p) (hp_top : p ≠ ⊤)
    (w : Wkp (volume : Measure E) ⊤ p 2) :
    (oneSubLaplacianEquiv hp hp_top).symm (oneSubLaplacianL w) = w :=
  ContinuousLinearEquiv.ofBijective_symm_apply_apply _ _ _ w

/-- *The inverse of $`1 - \Delta` is convolution with the heat resolvent kernel*: for
$`1 < p < \infty` and $`f \in L^p(E)`, the value of $`(1 - \Delta)^{-1} f \in W^{2,p}(E)` is
$`G_1 \star f` almost everywhere. -/
theorem value_oneSubLaplacianEquiv_symm_ae (hp : 1 < p) (hp_top : p ≠ ⊤)
    (f : Lp ℝ p ((volume : Measure E).restrict (⊤ : Opens E))) :
    (value 2 ((oneSubLaplacianEquiv hp hp_top).symm f) : E → ℝ) =ᵐ[volume]
      heatResolventKernel 1 ⋆ (f : E → ℝ) := by
  have h := heatResolventKernel_convolution_oneSubLaplacianL_ae_eq hp_top
    ((oneSubLaplacianEquiv hp hp_top).symm f)
  rw [oneSubLaplacianL_oneSubLaplacianEquiv_symm] at h
  exact h.symm

/-- *The $`W^{2,p}` estimate for $`u - \Delta u = f`*: for $`1 < p < \infty` there is a constant
$`K`, depending only on {lean}`E` and {lean}`p`, with
$`\|(1 - \Delta)^{-1} f\|_{W^{2,p}} \le K \|f\|_{L^p}` for every $`f \in L^p(E)`. -/
theorem exists_norm_oneSubLaplacianEquiv_symm_le (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : Lp ℝ p ((volume : Measure E).restrict (⊤ : Opens E)),
      ‖(oneSubLaplacianEquiv hp hp_top).symm f‖ ≤ K * ‖f‖ := by
  set L : Lp ℝ p ((volume : Measure E).restrict (⊤ : Opens E)) →L[ℝ]
    Wkp (volume : Measure E) ⊤ p 2 :=
      (oneSubLaplacianEquiv (E := E) hp hp_top).symm.toContinuousLinearMap
  exact ⟨‖L‖, norm_nonneg _, fun f ↦ L.le_opNorm f⟩

end Wkp

/-- *$`W^{2,p}` solutions of $`u - \Delta u = f` on the whole space.* For $`1 < p < \infty` and
$`f \in L^p(E)`, the convolution $`G_1 \star f` with the heat resolvent kernel is the value of an
element $`w` of $`W^{2,p}(E)`, which solves $`w - tr D^2w = f` almost everywhere. -/
theorem exists_wkp_value_ae_eq_heatResolventKernel_convolution (hp : 1 < p) (hp_top : p ≠ ⊤)
    {f : E → ℝ} (hf : MemLp f p volume) :
    ∃ w : Wkp (volume : Measure E) ⊤ p 2,
      (Wkp.value 2 w : E → ℝ) =ᵐ[volume] heatResolventKernel 1 ⋆ f ∧
      (fun x ↦ Wkp.value 2 w x - LinearMap.trace ℝ E (Wkp.iteratedGradient 1 w x)) =ᵐ[volume]
        f := by
  have hf' : MemLp f p ((volume : Measure E).restrict (⊤ : Opens E)) :=
    hf.mono_measure Measure.restrict_le_self
  set w := (Wkp.oneSubLaplacianEquiv hp hp_top).symm (hf'.toLp f)
  have hfae : (hf'.toLp f : E → ℝ) =ᵐ[volume] f := by
    rw [← Measure.ae_restrict_coe_opens_top]
    exact hf'.coeFn_toLp
  have hw : Wkp.oneSubLaplacianL w = hf'.toLp f :=
    Wkp.oneSubLaplacianL_oneSubLaplacianEquiv_symm hp hp_top _
  refine ⟨w, ?_, ?_⟩
  · rw [← convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hfae]
    exact Wkp.value_oneSubLaplacianEquiv_symm_ae hp hp_top _
  · refine (Wkp.oneSubLaplacianL_ae w).symm.trans ?_
    rw [hw]
    exact hfae

end TauCeti
