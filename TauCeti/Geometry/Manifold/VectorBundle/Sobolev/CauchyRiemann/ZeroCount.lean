/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Perturbation.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.WeakCauchyRiemann
import scripts.DocRoles

set_option doc.verso true

/-!
# The zero count for the kernel of a real Cauchy–Riemann operator with an $`L^p` zeroth-order term

Let $`M` be a closed complex curve and $`V \to M` a complex vector bundle with a finite bundle atlas
$`A`. Let $`D_0` be a smooth real Cauchy–Riemann operator on $`V` and $`\alpha` a zeroth-order term
of class $`L^p`, $`p > 2`, and let $`\xi \in W^{1,q}(M, V)`, $`2 < q \le p`, lie in the kernel of
the realization of $`D_0 + \alpha` ({name}`TauCeti.IsRealCauchyRiemannOperator.perturbedSobolevL`).
By Morrey's embedding $`\xi` has a continuous representative $`s`
({name}`TauCeti.SobolevSection.toSection`), which is in general not $`C^1`, since $`\alpha` is only
$`L^p`.

*The inequality in a chart.* In chart $`i` the realization reads
$`\bar\partial u_i + Z_i u_i + (\alpha_i u_i)^{0,1}` for the weak derivative of the chart data
$`u_i` ({name}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_perturbedSobolevL_ae`), where the
zeroth-order term $`Z_i` of $`D_0` is bounded on the chart image by some $`C`
({name}`TauCeti.FiniteBundleAtlas.exists_norm_chartZeroOrder_apply_le`) and the chart data
$`\alpha_i` of $`\alpha` are $`L^p`. So the reading $`s_i` of $`s` has a weak derivative whose
complex antilinear part satisfies $`\|\bar\partial s_i\| \le (C + c \|\alpha_i\|) \|s_i\|` almost
everywhere on the chart image, where $`c` is the norm of the projection to the complex antilinear
part, and $`C + c \|\alpha_i\|` is locally $`L^p`
({forward (full := TauCeti.IsRealCauchyRiemannOperator.exists_hasWeakFDerivOn_coord_toSection_of_perturbedSobolevL_eq_zero)}`exists_hasWeakFDerivOn_coord_toSection_of_perturbedSobolevL_eq_zero`
in the namespace {name}`TauCeti.IsRealCauchyRiemannOperator`). On a line bundle, the value on $`1`
of this complex antilinear part is the weak conjugate Wirtinger derivative of $`s_i`.

*The zero count.* On a line bundle $`L` over a compact Riemann surface $`X` this is the hypothesis
of the zero count for sections solving a weak Cauchy–Riemann inequality
({module}`TauCeti.Topology.VectorBundle.Orientation.SectionIndex.WeakCauchyRiemann`), read in the
charts of $`A`, which are preferred charts of $`X` and preferred trivializations of $`L`. As in the
zero count for $`C^1` kernel elements of operators with continuous coefficients
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroCount")}`TauCeti.IsRealCauchyRiemannOperator.ncard_le_evalFundamentalClass_complexEulerClass`),
the holomorphic charts and the complex-linear trivializations carry the complex orientations of $`X`
and $`L` to that of $`\mathbb{C}`. For a nonzero $`s` on a connected $`X` the zeros are finite, and
the analytic orders of the local similarity factors add up to $`c_1(L)[X]`. A section with finitely
many zeros has at most $`c_1(L)[X]` of them. If $`X` is connected and $`c_1(L)[X] < 0`, the kernel
is zero.

Kernel elements of the realization of a smooth operator are smooth
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Regularity")}`TauCeti.IsRealCauchyRiemannOperator.exists_contMDiff_of_sobolevL_eq_zero`),
so for $`\alpha = 0` the $`C^1` zero count already applies; this file is about rough $`\alpha`.

## Main results

In the namespace {name}`TauCeti.IsRealCauchyRiemannOperator`:

* {forward (full := TauCeti.IsRealCauchyRiemannOperator.exists_hasWeakFDerivOn_coord_toSection_of_perturbedSobolevL_eq_zero)}`exists_hasWeakFDerivOn_coord_toSection_of_perturbedSobolevL_eq_zero`:
  in every chart, a kernel element solves a weak Cauchy–Riemann inequality with an
  $`L^p_{\mathrm{loc}}` bound.
* {forward (full := TauCeti.IsRealCauchyRiemannOperator.finite_setOf_toSection_eq_zero_of_perturbedSobolevL_eq_zero)}`finite_setOf_toSection_eq_zero_of_perturbedSobolevL_eq_zero`:
  on a connected $`X`, a nonzero kernel element on a line bundle has finitely many zeros.
* {forward (full := TauCeti.IsRealCauchyRiemannOperator.exists_sum_analyticOrderNatAt_eq_evalFundamentalClass_of_perturbedSobolevL_eq_zero)}`exists_sum_analyticOrderNatAt_eq_evalFundamentalClass_of_perturbedSobolevL_eq_zero`:
  for a kernel element with finitely many zeros, each zero has a positive order, its section index,
  which is the analytic order of a local factorization of the reading in each covering chart, and
  these orders sum to $`c_1(L)[X]`.
* {forward (full := TauCeti.IsRealCauchyRiemannOperator.sectionIndex_eq_analyticOrderNatAt_of_coord_eventually_eq_mul)}`sectionIndex_eq_analyticOrderNatAt_of_coord_eventually_eq_mul`:
  for any continuous section, every such local factorization of its chart reading has the section
  index as its analytic order.
* {forward (full := TauCeti.IsRealCauchyRiemannOperator.toSection_ne_zero_of_evalFundamentalClass_nonpos_of_perturbedSobolevL_eq_zero)}`toSection_ne_zero_of_evalFundamentalClass_nonpos_of_perturbedSobolevL_eq_zero`:
  if $`c_1(L)[X] \le 0`, a kernel element with finitely many zeros vanishes nowhere.
* {forward (full := TauCeti.IsRealCauchyRiemannOperator.ncard_le_evalFundamentalClass_complexEulerClass_of_perturbedSobolevL_eq_zero)}`ncard_le_evalFundamentalClass_complexEulerClass_of_perturbedSobolevL_eq_zero`:
  a kernel element with finitely many zeros has at most $`c_1(L)[X]` of them.
* {forward (full := TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_evalFundamentalClass_complexEulerClass_lt_ncard_of_perturbedSobolevL_eq_zero)}`eq_zero_of_evalFundamentalClass_complexEulerClass_lt_ncard_of_perturbedSobolevL_eq_zero`
  and
  {forward (full := TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_evalFundamentalClass_complexEulerClass_neg_of_perturbedSobolevL_eq_zero)}`eq_zero_of_evalFundamentalClass_complexEulerClass_neg_of_perturbedSobolevL_eq_zero`:
  a kernel element vanishing at more than $`c_1(L)[X]` points is zero, and the kernel is zero if
  $`c_1(L)[X] < 0`.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition, AMS
  Colloquium Publications 52 (2012), Definition C.1.5, Theorem C.1.10 (iii) and its proof
  (p. 603).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set Filter Topology TopologicalSpace
open ContinuousLinearMap (complexAntilinearPartL)
open scoped Manifold ENNReal NNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

namespace IsRealCauchyRiemannOperator

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealCauchyRiemannZeroCount : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable (A : FiniteBundleAtlas ℂ M F V) [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))]

omit [T2Space M] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] in
/-- For $`q > 2`, the elements of $`W^{1,q}` have continuous representatives. -/
private theorem hasContinuousRepresentatives (hq : 2 < q) :
    SobolevSection.HasContinuousRepresentatives A volume q 1 :=
  .of_two_lt_mul (by rw [Nat.cast_one, one_mul]; exact_mod_cast hq)

include hD hDs in
/-- *A kernel element solves a weak Cauchy–Riemann inequality in every chart.* Let $`D_0` be a
smooth real Cauchy–Riemann operator, {lean}`α` an $`L^p` zeroth-order term, $`p > 2`, and
$`\xi \in W^{1,q}`, $`2 < q \le p`, with $`(D_0 + \alpha) \xi = 0`. In chart {lean}`i`, the reading
$`s_i` of the continuous representative of {lean}`ξ` has a weak derivative $`Du` on the chart image
whose complex antilinear part satisfies $`\|\bar\partial s_i\| \le g \|s_i\|` almost everywhere
there, for some $`g \in L^p_{\mathrm{loc}}` of the chart image: $`g = C + c \|\alpha_i\|`, where
$`C` bounds the zeroth-order term $`Z_i` of $`D_0` on the chart image, $`\alpha_i` are the chart
data of {lean}`α` and $`c` is the norm of the projection to the complex antilinear part. -/
theorem exists_hasWeakFDerivOn_coord_toSection_of_perturbedSobolevL_eq_zero
    (hp : 2 < p) (hq : 2 < q) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p 0)
    {ξ : SobolevSection A volume q 1} (hξ : hD.perturbedSobolevL A hDs volume hp hqp α ξ = 0)
    (i : Fin A.n) :
    ∃ (Du : ℂ → ℂ →L[ℝ] F) (g : ℂ → ℝ),
      HasWeakFDerivOn volume (A.image i) (A.coord i (SobolevSection.toSection ξ)) Du ∧
      MemLpLoc p (A.image i) g ∧ ∀ᵐ y ∂volume.restrict (A.image i),
        ‖complexAntilinearPartL (Du y)‖ ≤ g y * ‖A.coord i (SobolevSection.toSection ξ) y‖ := by
  have hrep := hasContinuousRepresentatives A hq
  have hae := SobolevSection.chartValueL_ae_eq_coord_toSection hrep ξ i
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL volume q i ξ
  -- The chart data of `α`, an `Lᵖ` function on the chart image.
  set a := (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
    volume p 0 i α
  have ha : MemLp (a : ℂ → F →L[ℝ] ℂ →L[ℝ] F) p (volume.restrict (A.image i)) :=
    (Lp.memLp a).mono_measure (Measure.restrict_mono (congrArg SetLike.coe
      (FiniteBundleAtlas.image_hom (A := A) (𝕜 := ℝ)
        (h := A.tangentHom.closure_dom_subset_baseSet) i)).ge le_rfl)
  obtain ⟨C, hC⟩ := A.exists_norm_chartZeroOrder_apply_le hD hDs i
  set c₀ := ‖complexAntilinearPartL (E := ℂ) (F := F)‖
  have hg : MemLpLoc p (A.image i) fun y ↦ C + c₀ * ‖a y‖ := by
    simpa only [Pi.add_def] using (memLpLoc_const C).add (ha.norm.const_mul c₀).memLpLoc
  refine ⟨_, _, hDu.congr_ae hae, hg, ?_⟩
  -- The chart formula, for the kernel element: `\bar∂ uᵢ + Zᵢ uᵢ + (αᵢ uᵢ)^{0,1} = 0`.
  have hchart := hD.chartValueL_perturbedSobolevL_ae A hDs volume hp hqp α ξ hDu
  rw [hξ] at hchart
  filter_upwards [hchart,
    chartValueL_zero_zeroOneSobolevSections_ae (μ := volume) (p := q) (k := 0) i, hae,
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y h₁ h₂ h₃ hy
  have h := h₁.symm.trans h₂
  rw [h₃, Pi.zero_apply, add_assoc, add_eq_zero_iff_eq_neg] at h
  rw [h, norm_neg]
  set c := A.coord i (SobolevSection.toSection ξ) y
  calc _ ≤ ‖A.chartZeroOrder D i y c‖ + ‖complexAntilinearPartL (a y c)‖ := norm_add_le _ _
    _ ≤ C * ‖c‖ + c₀ * (‖a y‖ * ‖c‖) := by
        gcongr
        · exact hC y (subset_closure hy) c
        · exact ((complexAntilinearPartL (E := ℂ) (F := F)).le_opNorm (a y c)).trans
            (by gcongr; exact (a y).le_opNorm c)
    _ = _ := by ring

end Chart

section LineBundle

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X] [T2Space X]
  {L : X → Type} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, Module ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [∀ x, IsTopologicalAddGroup (L x)] [∀ x, ContinuousSMul ℝ (L x)]
  [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

local instance instVectorBundleRealWeakZeroCount : VectorBundle ℝ ℂ L :=
  VectorBundle.restrictScalars ℝ ℂ ℂ L

variable (A : FiniteBundleAtlas ℂ X ℂ L) [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)]
  {D : (Π x : X, L x) → Π x : X, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}
  (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ X) D)
  (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)
  {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))] (hp : 2 < p) (hq : 2 < q)
  (hqp : q ≤ p)
  (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p 0)
  {ξ : SobolevSection A volume q 1}

include hD hDs hq in
/-- In every chart of {lean}`A`, the reading of the continuous representative of a kernel element is
continuous, with a weak conjugate Wirtinger derivative bounded by an $`L^p_{\mathrm{loc}}` multiple
of it. -/
private theorem exists_weakChartData (hξ : hD.perturbedSobolevL A hDs volume hp hqp α ξ = 0) :
    ∃ (g : Fin A.n → ℂ → ℝ) (G : Fin A.n → ℂ → ℂ), ∀ j,
      ContinuousOn (preferredChartReading ℂ ℂ ξ.toSection (A.center j)) (A.image j) ∧
      MemLpLoc p (A.image j) (g j) ∧
      HasWeakConjWirtingerDerivOn volume (A.image j)
        (preferredChartReading ℂ ℂ ξ.toSection (A.center j)) (G j) ∧
      ∀ᵐ y ∂volume.restrict (A.image j), ‖G j y‖ ≤
        g j y * ‖preferredChartReading ℂ ℂ ξ.toSection (A.center j) y‖ := by
  have hrep := hasContinuousRepresentatives A hq
  simp only [A.preferredChartReading_center]
  choose Du g hDu hg hle using fun j ↦
    exists_hasWeakFDerivOn_coord_toSection_of_perturbedSobolevL_eq_zero A hD hDs hp hq hqp α hξ j
  refine ⟨g, fun j y ↦ (2 : ℂ)⁻¹ • (Du j y 1 + Complex.I • Du j y Complex.I), fun j ↦
    ⟨A.continuousOn_coord (SobolevSection.continuous_toSection hrep ξ) j, hg j,
      (hDu j).hasWeakConjWirtingerDerivOn, ?_⟩⟩
  filter_upwards [hle j] with y hy
  -- On `ℂ`, the weak conjugate Wirtinger derivative is the value on `1` of `\bar∂`.
  refine le_trans ?_ hy
  rw [show (2 : ℂ)⁻¹ • (Du j y 1 + Complex.I • Du j y Complex.I) =
      complexAntilinearPartL (Du j y) 1 by
    simp only [ContinuousLinearMap.complexAntilinearPartL_apply_apply, smul_eq_mul, mul_one,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]]
  simpa using (complexAntilinearPartL (Du j y)).le_opNorm 1

include hD hDs hq in
/-- *The zeros of a nonzero kernel element are finite in number.* On a connected compact Riemann
surface {lean}`X`, let $`\xi \in W^{1,q}(X, L)`, $`2 < q \le p`, be a nonzero element of the kernel
of the realization of $`D_0 + \alpha`, for a smooth real Cauchy–Riemann operator $`D_0` on a complex
line bundle {lean}`L` and an $`L^p` zeroth-order term {lean}`α`, $`p > 2`. Then the continuous
representative of {lean}`ξ` has finitely many zeros. -/
theorem finite_setOf_toSection_eq_zero_of_perturbedSobolevL_eq_zero [ConnectedSpace X]
    (hξ : hD.perturbedSobolevL A hDs volume hp hqp α ξ = 0) (hne : ξ ≠ 0) :
    {x | SobolevSection.toSection ξ x = 0}.Finite := by
  have := A.compactSpace
  obtain ⟨g, G, h⟩ := exists_weakChartData A hD hDs hp hq hqp α hξ
  choose i hi using A.exists_mem_dom
  exact finite_setOf_section_eq_zero_of_hasWeakConjWirtingerDerivOn_of_norm_le
    (fun z ↦ chartAt ℂ (A.center (i z))) (fun z ↦ trivializationAt ℂ L (A.center (i z)))
    (fun z ↦ A.dom_subset_chart_source _ (hi z)) (fun z ↦ A.dom_subset_baseSet _ (hi z))
    (by exact_mod_cast hp) (fun z ↦ A.image (i z)) (fun z ↦ A.mem_image.2 ⟨z, hi z, rfl⟩)
    (fun z ↦ g (i z)) (fun z ↦ (h (i z)).2.1) (fun z ↦ G (i z)) (fun z ↦ (h (i z)).1)
    (fun z ↦ (h (i z)).2.2.1) (fun z ↦ (h (i z)).2.2.2)
    (Function.ne_iff.1 ((SobolevSection.toSection_eq_zero_iff
      (hasContinuousRepresentatives A hq)).not.2 hne))

omit [∀ x, IsTopologicalAddGroup (L x)] [∀ x, ContinuousSMul ℝ (L x)]
  [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)] in
/-- On the domain of a chart of {lean}`A`, the trivialization and the chart at its centre carry the
canonical orientations of {lean}`L` and of {lean}`X` to that of $`\mathbb{C}`. -/
private theorem orientation_compatible (i : Fin A.n) {z : X} (hz : z ∈ A.dom i) :
    (∀ᶠ x in 𝓝 z, ∀ hx : x ∈ (trivializationAt ℂ L (A.center i)).baseSet,
      (trivializationAt ℂ L (A.center i)).mapOrientation (Fin 2) hx
        (VectorBundleOrientation.reindex (finCongr (by rw [finrank_self]))
          (VectorBundleOrientation.complex ℂ L) x) = Complex.orientation) ∧
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : (chartAt ℂ (A.center i)).source ↦ chartAt ℂ (A.center i) x -
            chartAt ℂ (A.center i) z,
          (chartAt ℂ (A.center i)).continuousOn.domRestrict.sub continuous_const⟩ :
          C((chartAt ℂ (A.center i)).source, ℂ))
        (S := {⟨z, A.dom_subset_chart_source _ hz⟩}) (T := {0})
        (by
          rintro x hx
          exact Subtype.ext ((chartAt ℂ (A.center i)).injOn x.property
            (A.dom_subset_chart_source _ hz) (sub_eq_zero.1 hx))) (1 + 1)
        (((chartAt ℂ (A.center i)).open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv
          ⟨z, A.dom_subset_chart_source _ hz⟩ (1 + 1)).symm
          (complexHomologicalOrientation X z)).val =
      (Complex.orientation.localOrientation Complex.finrank_real_complex).val :=
  ⟨Eventually.of_forall fun _ hx ↦
      VectorBundleOrientation.mapOrientation_reindex_complex_eq_orientation _ _ hx,
    localHomologyMap_complexHomologicalOrientation_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (n := 1) (A.center i)) (A.dom_subset_chart_source _ hz)⟩

omit [∀ x, IsTopologicalAddGroup (L x)] [∀ x, ContinuousSMul ℝ (L x)]
  [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)] in
/-- At a zero in the domain of a chart of {lean}`A`, the section index of a continuous section
{lean}`s` for the canonical orientations is the analytic order of the analytic factor of any local
factorization $`v \cdot \sigma` of its chart reading with {lean}`v` continuous and nonvanishing. -/
theorem sectionIndex_eq_analyticOrderNatAt_of_coord_eventually_eq_mul {s : (x : X) → L x}
    (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x)) (i : Fin A.n)
    {z : X} (hz : z ∈ A.dom i) {v σ : ℂ → ℂ}
    (hv : ContinuousAt v (chartAt ℂ (A.center i) z)) (hv₀ : v (chartAt ℂ (A.center i) z) ≠ 0)
    (hσ : AnalyticAt ℂ σ (chartAt ℂ (A.center i) z))
    (hfac : ∀ᶠ w in 𝓝 (chartAt ℂ (A.center i) z), A.coord i s w = v w * σ w) :
    (VectorBundleOrientation.reindex (finCongr (by rw [finrank_self]))
        (VectorBundleOrientation.complex ℂ L)).sectionIndex Complex.finrank_real_complex
      (complexHomologicalOrientation X) hs z =
      analyticOrderNatAt σ (chartAt ℂ (A.center i) z) := by
  rw [← A.preferredChartReading_center] at hfac
  exact VectorBundleOrientation.sectionIndex_eq_analyticOrderNatAt_of_eventually_eq_mul
    _ _ _ _ (trivializationAt ℂ L (A.center i)) (chartAt ℂ (A.center i))
    (A.dom_subset_baseSet _ hz) (A.dom_subset_chart_source _ hz)
    (orientation_compatible A i hz).1 (orientation_compatible A i hz).2 hv hv₀ hσ hfac

include hD hDs hq in
/-- *The first Chern number is the sum of the orders of the zeros.* Let {lean}`ξ` be an element of
the kernel of the realization of $`D_0 + \alpha` on a complex line bundle over a compact Riemann
surface whose continuous representative has finitely many zeros (for instance a nonzero {lean}`ξ` on
a connected surface, {name}`finite_setOf_toSection_eq_zero_of_perturbedSobolevL_eq_zero`). Each zero
has a positive order, which is its section index for the canonical orientations. In each covering
chart the chart reading has a local factorization $`v \cdot \sigma`, with $`v` continuous and
nonvanishing and $`\sigma` analytic, whose analytic factor has this order; by
{name}`sectionIndex_eq_analyticOrderNatAt_of_coord_eventually_eq_mul` every such factorization does.
The sum of these orders is the evaluation of the first Chern class $`c_1(L)` on the fundamental
class. -/
theorem exists_sum_analyticOrderNatAt_eq_evalFundamentalClass_of_perturbedSobolevL_eq_zero
    [CompactSpace X] (hξ : hD.perturbedSobolevL A hDs volume hp hqp α ξ = 0)
    (hZ : {z | ξ.toSection z = 0}.Finite) :
    ∃ m : X → ℕ,
      (∀ z, ξ.toSection z = 0 → 0 < m z ∧
        (∀ hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (SobolevSection.toSection ξ x), (m z : ℤ) =
          (VectorBundleOrientation.reindex (finCongr (by rw [finrank_self]))
            (VectorBundleOrientation.complex ℂ L)).sectionIndex Complex.finrank_real_complex
            (complexHomologicalOrientation X) hs z) ∧
        ∀ i, z ∈ A.dom i →
        ∃ v σ : ℂ → ℂ,
          ContinuousAt v (chartAt ℂ (A.center i) z) ∧ v (chartAt ℂ (A.center i) z) ≠ 0 ∧
          AnalyticAt ℂ σ (chartAt ℂ (A.center i) z) ∧
          (∀ᶠ w in 𝓝 (chartAt ℂ (A.center i) z), A.coord i ξ.toSection w = v w * σ w) ∧
          analyticOrderNatAt σ (chartAt ℂ (A.center i) z) = m z) ∧
      (∑ z ∈ hZ.toFinset, (m z : ℤ)) =
        ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
          (lineFirstChernClass ℂ L (finrank_self ℂ))).down := by
  let hs := SobolevSection.continuous_toSection (hasContinuousRepresentatives A hq) ξ
  let idx := (VectorBundleOrientation.reindex (finCongr (by rw [finrank_self]))
    (VectorBundleOrientation.complex ℂ L)).sectionIndex Complex.finrank_real_complex
    (complexHomologicalOrientation X) hs
  obtain ⟨g, G, h⟩ := exists_weakChartData A hD hDs hp hq hqp α hξ
  have hfactor (z : X) (i : Fin A.n) (hi : z ∈ A.dom i) :=
    exists_eventually_eq_mul_of_hasWeakConjWirtingerDerivOn_of_norm_le
      (by exact_mod_cast hp) (h i).2.1 (h i).1 (h i).2.2.1 (h i).2.2.2
      (A.mem_image.2 ⟨z, hi, rfl⟩)
  have hpos (z : X) (hz : ξ.toSection z = 0) : 0 < idx z := by
    obtain ⟨i, hi⟩ := A.exists_mem_dom z
    have hiso : ∀ᶠ x in 𝓝[≠] z, ξ.toSection x ≠ 0 :=
      inf_principal_eq_bot.1 (isDiscrete_iff_nhdsNE.1 hZ.isDiscrete z hz)
    exact VectorBundleOrientation.sectionIndex_pos_of_hasWeakConjWirtingerDerivOn_of_norm_le
      _ _ _ hs (trivializationAt ℂ L (A.center i)) (chartAt ℂ (A.center i))
      (A.dom_subset_baseSet _ hi) (A.dom_subset_chart_source _ hi)
      (orientation_compatible A i hi).1 (orientation_compatible A i hi).2 (by exact_mod_cast hp)
      (A.mem_image.2 ⟨z, hi, rfl⟩) (h i).2.1 (h i).1 (h i).2.2.1 (h i).2.2.2 hz hiso
  refine ⟨fun z ↦ (idx z).toNat, fun z hz ↦ ⟨?_, fun _ ↦ ?_, ?_⟩, ?_⟩
  · -- The chosen natural multiplicity is the positive signed section index coerced to `ℕ`.
    exact Int.lt_toNat.2 (hpos z hz)
  · exact Int.toNat_of_nonneg (hpos z hz).le
  · intro i hi
    obtain ⟨v, σ, hv, hv₀, hσ, hfac⟩ := hfactor z i hi
    rw [A.preferredChartReading_center] at hfac
    have heq : idx z = _ := sectionIndex_eq_analyticOrderNatAt_of_coord_eventually_eq_mul
      A hs i hi hv hv₀ hσ hfac
    exact ⟨v, σ, hv, hv₀, hσ, hfac, (congrArg Int.toNat heq).symm⟩
  · rw [lineFirstChernClass_def, complexEulerClass_def,
      VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex
        _ _ _ hs Complex.finrank_real_complex hZ]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    exact Int.toNat_of_nonneg (hpos z (hZ.mem_toFinset.1 hz)).le

open VectorBundleOrientation in
include hD hDs hq in
/-- *The zero count.* On a compact Riemann surface {lean}`X`, let $`\xi \in W^{1,q}(X, L)`,
$`2 < q \le p`, lie in the kernel of the realization of $`D_0 + \alpha`, for a smooth real
Cauchy–Riemann operator $`D_0` on a complex line bundle {lean}`L` and an $`L^p` zeroth-order term
{lean}`α`, $`p > 2`. If the continuous representative of {lean}`ξ` has finitely many zeros, it has
at most $`c_1(L)[X]` of them: the Euler class of {lean}`L` with its complex orientation, evaluated
on the fundamental class of {lean}`X`. -/
theorem ncard_le_evalFundamentalClass_complexEulerClass_of_perturbedSobolevL_eq_zero
    [CompactSpace X] (hξ : hD.perturbedSobolevL A hDs volume hp hqp α ξ = 0)
    (hZ : {x | SobolevSection.toSection ξ x = 0}.Finite) :
    ({x | SobolevSection.toSection ξ x = 0}.ncard : ℤ) ≤
      ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
        (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down := by
  have hrep := hasContinuousRepresentatives A hq
  obtain ⟨g, G, h⟩ := exists_weakChartData A hD hDs hp hq hqp α hξ
  choose i hi using A.exists_mem_dom
  rw [complexEulerClass_def]
  exact ncard_le_evalFundamentalClass_eulerClass_of_hasWeakConjWirtingerDerivOn_of_norm_le
    _ Complex.finrank_real_complex _ (SobolevSection.continuous_toSection hrep ξ)
    (fun z ↦ chartAt ℂ (A.center (i z))) (fun z ↦ trivializationAt ℂ L (A.center (i z)))
    (fun _ ↦ Complex.orientation) (fun z _ ↦ A.dom_subset_chart_source _ (hi z))
    (fun z ↦ A.image (i z)) (fun z ↦ g (i z)) (fun z ↦ G (i z)) hZ
    (fun z _ ↦ A.dom_subset_baseSet _ (hi z))
    (fun z _ ↦ (orientation_compatible A (i z) (hi z)).1)
    (fun z _ ↦ (orientation_compatible A (i z) (hi z)).2)
    (by exact_mod_cast hp) (fun z _ ↦ A.mem_image.2 ⟨z, hi z, rfl⟩) (fun z _ ↦ (h (i z)).2.1)
    (fun z _ ↦ (h (i z)).1) (fun z _ ↦ (h (i z)).2.2.1) (fun z _ ↦ (h (i z)).2.2.2)

include hD hDs hq in
/-- *A kernel element vanishing at more than $`c_1(L)[X]` points is zero.* On a connected compact
Riemann surface {lean}`X`, let $`\xi \in W^{1,q}(X, L)`, $`2 < q \le p`, lie in the kernel of the
realization of $`D_0 + \alpha`, for a smooth real Cauchy–Riemann operator $`D_0` on a complex line
bundle {lean}`L` and an $`L^p` zeroth-order term {lean}`α`, $`p > 2`. If the continuous
representative of {lean}`ξ` vanishes on a set {lean}`S` with more than $`c_1(L)[X]` points, then
$`\xi = 0`. The condition is $`c_1(L)[X]` < {lean}`S.ncard`, and {name}`Set.ncard` is $`0` for an
infinite set. -/
theorem eq_zero_of_evalFundamentalClass_complexEulerClass_lt_ncard_of_perturbedSobolevL_eq_zero
    [CompactSpace X] [ConnectedSpace X] (hξ : hD.perturbedSobolevL A hDs volume hp hqp α ξ = 0)
    {S : Set X}
    (hS : ∀ x ∈ S, SobolevSection.toSection ξ x = 0)
    (hlt : ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
        (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down < S.ncard) :
    ξ = 0 := by
  -- A nonzero kernel element has finitely many zeros, at most `c₁(L)[X]` of them, while its
  -- continuous representative vanishes on `S`, which has more.
  by_contra hne
  have hZ :=
    finite_setOf_toSection_eq_zero_of_perturbedSobolevL_eq_zero A hD hDs hp hq hqp α hξ hne
  have hle :=
    ncard_le_evalFundamentalClass_complexEulerClass_of_perturbedSobolevL_eq_zero A hD hDs hp hq hqp
      α hξ hZ
  have hSZ : S.ncard ≤ {x | SobolevSection.toSection ξ x = 0}.ncard := ncard_le_ncard hS hZ
  omega

include hD hDs hq in
/-- *Vanishing of the kernel in negative degree.* On a connected compact Riemann surface {lean}`X`,
if the first Chern number $`c_1(L)[X]` of a complex line bundle {lean}`L` is negative, every element
{lean}`ξ` of $`W^{1,q}(X, L)`, $`2 < q \le p`, in the kernel of the realization of $`D_0 + \alpha`
is zero, for every smooth real Cauchy–Riemann operator $`D_0` on {lean}`L` and every $`L^p`
zeroth-order term {lean}`α`, $`p > 2`. -/
theorem eq_zero_of_evalFundamentalClass_complexEulerClass_neg_of_perturbedSobolevL_eq_zero
    [CompactSpace X] [ConnectedSpace X]
    (hneg : ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
        (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down < 0)
    (hξ : hD.perturbedSobolevL A hDs volume hp hqp α ξ = 0) : ξ = 0 :=
  eq_zero_of_evalFundamentalClass_complexEulerClass_lt_ncard_of_perturbedSobolevL_eq_zero A hD hDs
    hp hq hqp α hξ (S := ∅) (fun _ h ↦ h.elim) (by simp at hneg ⊢; omega)

include hD hDs hq in
/-- *Kernel elements vanish nowhere in nonpositive degree.* On a compact Riemann surface {lean}`X`,
if $`c_1(L)[X] \le 0`, an element {lean}`ξ` of $`W^{1,q}(X, L)`, $`2 < q \le p`, in the kernel of
the realization of $`D_0 + \alpha` whose continuous representative has finitely many zeros has none,
for every smooth real Cauchy–Riemann operator $`D_0` on {lean}`L` and every $`L^p` zeroth-order term
{lean}`α`, $`p > 2`. On a connected {lean}`X` this applies to every nonzero {lean}`ξ`
({name}`finite_setOf_toSection_eq_zero_of_perturbedSobolevL_eq_zero`). -/
theorem toSection_ne_zero_of_evalFundamentalClass_nonpos_of_perturbedSobolevL_eq_zero
    [CompactSpace X]
    (hle : ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
        (lineFirstChernClass ℂ L (finrank_self ℂ))).down ≤ 0)
    (hξ : hD.perturbedSobolevL A hDs volume hp hqp α ξ = 0)
    (hZ : {x | SobolevSection.toSection ξ x = 0}.Finite) (x : X) :
    SobolevSection.toSection ξ x ≠ 0 := fun hx ↦ by
  have h := ncard_le_evalFundamentalClass_complexEulerClass_of_perturbedSobolevL_eq_zero A hD hDs
    hp hq hqp α hξ hZ
  rw [← lineFirstChernClass_def] at h
  have h0 : {x | SobolevSection.toSection ξ x = 0}.ncard = 0 := by omega
  exact eq_empty_iff_forall_notMem.1 ((ncard_eq_zero hZ).1 h0) x hx

end LineBundle

end IsRealCauchyRiemannOperator

end TauCeti
