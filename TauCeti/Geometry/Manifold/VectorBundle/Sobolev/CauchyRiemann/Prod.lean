/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Constructions
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Atlas
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Fredholm
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of a direct sum of real Cauchy–Riemann operators

Let $`M` be a complex curve without boundary and $`V`, $`V'` complex vector bundles over $`M`, with
a finite bundle atlas $`A` of $`V` whose chart domains have closures inside the base sets of the
preferred trivializations of $`V'` (so $`M` is compact). For smooth real Cauchy–Riemann operators
$`D_1` on $`V` and $`D_2` on $`V'`, the direct sum $`D_1 \oplus D_2`
({name}`TauCeti.sectionProdMap`, {name}`TauCeti.IsRealCauchyRiemannOperator.prod`) is a smooth real
Cauchy–Riemann operator on $`V \times^b V'` ({name}`ContMDiffCovariantDerivativeOn.sectionProdMap`).
This file proves McDuff–Salamon, proof of Theorem C.1.10, step 1, additivity of the index under
direct sums, for the realizations $`W^{1,p} \to L^p` on closed surfaces:

$`\operatorname{ind}(D_1 \oplus D_2) = \operatorname{ind}(D_1) + \operatorname{ind}(D_2)`.

Under the isomorphisms $`W^{1,p}(V \times^b V') \simeq W^{1,p}(V) \times W^{1,p}(V')`
({name}`TauCeti.SobolevSection.prodEquiv`) and
$`L^p(\Lambda^{0,1} \otimes (V \times^b V')) \simeq L^p(\Lambda^{0,1} \otimes V) \times L^p(\Lambda^{0,1} \otimes V')`
({name}`TauCeti.zeroOneSobolevSectionsProdEquiv`), the realization of $`D_1 \oplus D_2` is the
product of the realizations of $`D_1` and $`D_2`
({forward}`TauCeti.IsRealCauchyRiemannOperator.sobolevL_prod`). In chart $`i` the realizations are
$`\partial\operatorname{bar}(u) + Z_i(u)`; the antilinear part $`\partial\operatorname{bar}`
commutes with the complex linear projections of $`F \times F'`, and the zeroth-order term of
$`D_1 \oplus D_2` is the direct sum of those of $`D_1` and $`D_2`
({forward}`TauCeti.FiniteBundleAtlas.chartZeroOrder_sectionProdMap`). The index of a product of
Fredholm operators is the sum of the indices ({name}`ContinuousLinearMap.IsFredholm.index_prodMap`).

## Main results

* {forward}`TauCeti.FiniteBundleAtlas.chartZeroOrder_sectionProdMap`,
  {forward}`TauCeti.FiniteBundleAtlas.fst_comp_chartZeroOrder_sectionProdMap`,
  {forward}`TauCeti.FiniteBundleAtlas.snd_comp_chartZeroOrder_sectionProdMap`: the zeroth-order term
  of a direct sum in a chart and its components.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.sobolevL_prod`: the realization of $`D_1 \oplus D_2`
  is the product of the realizations of $`D_1` and $`D_2`.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_prod`: the realization of
  $`D_1 \oplus D_2`, which is Fredholm by
  {name}`TauCeti.IsRealCauchyRiemannOperator.isFredholm_sobolevL`, has the sum of the indices of the
  realizations of $`D_1` and $`D_2`.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_prod_of_atlas`: the same for
  realizations built on arbitrary finite bundle atlases of $`V`, $`V'` and $`V \times^b V'`.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Theorem C.1.10 and its proof, step 1.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open ContinuousLinearMap (complexAntilinearPartL)
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F']
  [IsScalarTower ℝ ℂ F'] [FiniteDimensional ℝ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')] [∀ x, AddCommGroup (V' x)]
  [∀ x, Module ℝ (V' x)] [∀ x, Module ℂ (V' x)] [∀ x, IsScalarTower ℝ ℂ (V' x)]
  [∀ x, TopologicalSpace (V' x)] [∀ x, IsTopologicalAddGroup (V' x)]
  [∀ x, ContinuousSMul ℝ (V' x)] [FiberBundle F' V'] [VectorBundle ℂ F' V']

local instance instVectorBundleRealCauchyRiemannProdLeft : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

local instance instVectorBundleRealCauchyRiemannProdRight : VectorBundle ℝ F' V' :=
  VectorBundle.restrictScalars ℝ ℂ F' V'

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] [ContMDiffVectorBundle ∞ F' V' 𝓘(ℝ, ℂ)]
  (A : FiniteBundleAtlas ℂ M F V)
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F' V' (A.center i)).baseSet)
  {D₁ : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  {D₂ : (Π x : M, V' x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V' x}
  (hD₁ : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D₁)
  (hD₂ : IsRealCauchyRiemannOperator F' (ofComplexManifold ℂ M) D₂)

include hD₁ hD₂ in
/-- *The zeroth-order term of a direct sum.* On the image of chart {lean}`i`, the zeroth-order term
of $`D_1 \oplus D_2` in the chart of {lean}`A.prod h` is the direct sum of the zeroth-order terms of
{lean}`D₁` and {lean}`D₂` in the charts of {lean}`A` and of {lean}`A.ofBaseSet h`. -/
theorem FiniteBundleAtlas.chartZeroOrder_sectionProdMap {i : Fin A.n} {y : ℂ} (hy : y ∈ A.image i)
    (u : F) (u' : F') :
    (A.prod h).chartZeroOrder (sectionProdMap D₁ D₂) i y (u, u') =
      (A.chartZeroOrder D₁ i y u).prod ((A.ofBaseSet h).chartZeroOrder D₂ i y u') := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  have : ∀ x, ContinuousSMul ℂ (V' x) := VectorBundle.continuousSMul ℂ F' V'
  have hx := A.symm_mem_dom hy
  -- The section of `V ×ᵇ V'` which reads as the constant `(u, u')` in chart `i`.
  set σ : Π x, (V ×ᵇ V') x := fun x ↦ ((A.triv i).symm x u, ((A.ofBaseSet h).triv i).symm x u')
  have hσ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F × F'))
      (fun x ↦ TotalSpace.mk' (F × F') x (σ x)) ((A.chart i).symm y) :=
    mdifferentiableAt_section_prod_iff.2
      ⟨Manifold.mdifferentiableAt_symm_of_mem_baseSet u (A.dom_subset_baseSet i hx),
        Manifold.mdifferentiableAt_symm_of_mem_baseSet u' (h i (subset_closure hx))⟩
  have hc : (A.prod h).coord i σ =ᶠ[nhds y] fun _ ↦ (u, u') := by
    filter_upwards [(A.image i).isOpen.mem_nhds hy] with z hz
    rw [FiniteBundleAtlas.coord_prod]
    exact Prod.ext (A.coord_triv_symm u hz)
      ((A.ofBaseSet h).coord_triv_symm u' ((FiniteBundleAtlas.image_ofBaseSet (h := h) i).ge hz))
  have key := (A.prod h).coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder
    (hD₁.prod hD₂) (by simpa using hy) hσ
  rw [hc.fderiv_eq, fderiv_const_apply, map_zero, zero_add, hc.eq_of_nhds] at key
  rw [← key, FiniteBundleAtlas.coord_tangentHom_prod A h i _ hy,
    A.chartZeroOrder_apply_eq_coord_tangentHom hD₁ hy]
  refine congrArg₂ ContinuousLinearMap.prod ?_ (Eq.trans ?_
    ((A.ofBaseSet h).chartZeroOrder_apply_eq_coord_tangentHom hD₂
      ((FiniteBundleAtlas.image_ofBaseSet (h := h) i).ge hy) u').symm) <;>
  simp only [σ, sectionProdMap_apply, ContinuousLinearMap.fst_comp_prod,
    ContinuousLinearMap.snd_comp_prod]

include hD₁ hD₂ in
/-- The first component of the zeroth-order term of $`D_1 \oplus D_2` in a chart is the zeroth-order
term of {lean}`D₁`. -/
theorem FiniteBundleAtlas.fst_comp_chartZeroOrder_sectionProdMap {i : Fin A.n} {y : ℂ}
    (hy : y ∈ A.image i) (a : F × F') :
    (ContinuousLinearMap.fst ℝ F F').comp
        ((A.prod h).chartZeroOrder (sectionProdMap D₁ D₂) i y a) =
      A.chartZeroOrder D₁ i y a.1 := by
  rw [FiniteBundleAtlas.chartZeroOrder_sectionProdMap A h hD₁ hD₂ hy,
    ContinuousLinearMap.fst_comp_prod]

include hD₁ hD₂ in
/-- The second component of the zeroth-order term of $`D_1 \oplus D_2` in a chart is the
zeroth-order term of {lean}`D₂`. -/
theorem FiniteBundleAtlas.snd_comp_chartZeroOrder_sectionProdMap {i : Fin A.n} {y : ℂ}
    (hy : y ∈ A.image i) (a : F × F') :
    (ContinuousLinearMap.snd ℝ F F').comp
        ((A.prod h).chartZeroOrder (sectionProdMap D₁ D₂) i y a) =
      (A.ofBaseSet h).chartZeroOrder D₂ i y a.2 := by
  rw [FiniteBundleAtlas.chartZeroOrder_sectionProdMap A h hD₁ hD₂ hy,
    ContinuousLinearMap.snd_comp_prod]

namespace IsRealCauchyRiemannOperator

variable [T2Space M] {A h}
  (hD₁s : ContMDiffCovariantDerivativeOn F ∞ D₁ univ)
  (hD₂s : ContMDiffCovariantDerivativeOn F' ∞ D₂ univ)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]

include hD₁ hD₂ in
/-- *One component of the realization of a direct sum.* Let {lean}`L : F × F' →L[ℂ] G` be a complex
linear projection onto the model fibre of a complex bundle {lean}`W` read on the charts of
{lean}`A`, carrying the zeroth-order term of $`D_1 \oplus D_2` to that of a smooth real
Cauchy–Riemann operator {lean}`D` on {lean}`W`. If the chart data of $`u \in W^{1,p}(W)` are
{lean}`L` applied to those of $`w \in W^{1,p}(V \times^b V')`, and the chart data of {lean}`η` are
{lean}`L` composed with those of the realization of $`D_1 \oplus D_2` at {lean}`w`, then {lean}`η`
is the realization of {lean}`D` at {lean}`u`: in every chart,
$`L \circ (\partial\operatorname{bar}(w_i) + Z_i(w_i)) = \partial\operatorname{bar}(L \circ w_i) + Z'_i(L(w_i))`.
-/
private theorem eq_sobolevL_of_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [FiniteDimensional ℝ G] {W : M → Type*}
    [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W]
    [VectorBundle ℂ G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, ℂ)]
    {hW : ∀ i, closure (A.dom i) ⊆ (trivializationAt G W (A.center i)).baseSet}
    {D : (Π x : M, W x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] W x}
    (hD : IsRealCauchyRiemannOperator G (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn G ∞ D univ) (L : F × F' →L[ℂ] G)
    (hZ : ∀ i, ∀ y ∈ A.image i, ∀ a, (L.restrictScalars ℝ).comp
      ((A.prod h).chartZeroOrder (sectionProdMap D₁ D₂) i y a) =
        (A.ofBaseSet hW).chartZeroOrder D i y (L a))
    (w : SobolevSection (A.prod h) μ p 1) {u : SobolevSection (A.ofBaseSet hW) μ p 1}
    (hu : ∀ i, (A.ofBaseSet hW).sectionChartData.chartValueL μ p 1 i u
      =ᵐ[μ.restrict (A.image i)] fun y ↦ L ((A.prod h).sectionChartData.chartValueL μ p 1 i w y))
    {η : zeroOneSobolevSections (A.ofBaseSet hW) μ p 0}
    (hη : ∀ i, (A.ofBaseSet hW).tangentHom.sectionChartData.chartValueL μ p 0 i
        ((η : SobolevSection (A.ofBaseSet hW).tangentHom μ p 0) :
          (A.ofBaseSet hW).tangentHom.sectionChartData.SobolevData μ p 0)
      =ᵐ[μ.restrict (A.image i)] fun y ↦ (L.restrictScalars ℝ).comp
        ((A.prod h).tangentHom.sectionChartData.chartValueL μ p 0 i
          (((hD₁.prod hD₂).sobolevL (A.prod h) (hD₁s.sectionProdMap hD₂s) μ p w :
            SobolevSection (A.prod h).tangentHom μ p 0) :
              (A.prod h).tangentHom.sectionChartData.SobolevData μ p 0) y)) :
    η = hD.sobolevL (A.ofBaseSet hW) hDs μ p u := by
  refine Subtype.ext (SectionChartData.eq_of_chartValueL_ae_eq fun i ↦
    (A.ae_image_tangentHom_ofBaseSet_iff μ hW i).2 ?_)
  have hsub : (A.image i : Set ℂ) ⊆ (A.prod h).image i :=
    (FiniteBundleAtlas.image_prod (h := h) i).ge
  have hDu := (A.prod h).sectionChartData.hasWeakFDerivOn_chartValueL μ p i
    (w : (A.prod h).sectionChartData.SobolevData μ p 1)
  filter_upwards [hη i, ae_restrict_of_ae_restrict_of_subset hsub
      (chartValueL_sobolevL_ae (A.prod h) (hD₁.prod hD₂) (hD₁s.sectionProdMap hD₂s) μ p w hDu),
    (A.ae_image_ofBaseSet_iff μ hW i).1 (chartValueL_sobolevL_ae (A.ofBaseSet hW) hD hDs μ p u
      (((hDu.mono ((FiniteBundleAtlas.image_ofBaseSet (h := hW) i).le.trans hsub)).clm_comp
        (L.restrictScalars ℝ)).congr_ae
          (Filter.EventuallyEq.symm ((A.ae_image_ofBaseSet_iff μ hW i).2 (hu i))))),
    hu i, ae_restrict_mem (A.image i).isOpen.measurableSet] with y e₁ e₂ e₃ e₄ hy
  rw [e₁, e₂, e₃, e₄, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.complexAntilinearPartL_restrictScalars_comp, hZ i y hy]

include hD₁ hD₂ in
/-- *The realization of a direct sum is the product of the realizations.* Under the isomorphisms
{name}`TauCeti.SobolevSection.prodEquiv` of Sobolev sections and
{name}`TauCeti.zeroOneSobolevSectionsProdEquiv` of Sobolev $`(0,1)`-forms, the realization of
$`D_1 \oplus D_2` on {lean}`V ×ᵇ V'` sends a Sobolev section to the pair of the realizations of
{lean}`D₁` and {lean}`D₂` on its components. -/
theorem sobolevL_prod (w : SobolevSection (A.prod h) μ p 1) :
    zeroOneSobolevSectionsProdEquiv A h μ p 0
        ((hD₁.prod hD₂).sobolevL (A.prod h) (hD₁s.sectionProdMap hD₂s) μ p w) =
      (hD₁.sobolevL A hD₁s μ p (SobolevSection.prodEquiv A h μ p 1 w).1,
        hD₂.sobolevL (A.ofBaseSet h) hD₂s μ p (SobolevSection.prodEquiv A h μ p 1 w).2) :=
  Prod.ext
    (eq_sobolevL_of_comp hD₁ hD₂ hD₁s hD₂s μ p (W := V) (hW := A.closure_dom_subset_baseSet) hD₁
      hD₁s
      (ContinuousLinearMap.fst ℂ F F')
      (fun _ _ hy ↦ FiniteBundleAtlas.fst_comp_chartZeroOrder_sectionProdMap A h hD₁ hD₂ hy) w
      (SobolevSection.chartValueL_prodEquiv_fst_ae w) fun i ↦ by
        rw [coe_zeroOneSobolevSectionsProdEquiv_fst]
        exact SobolevSection.chartValueL_tangentHomProdEquiv_fst_ae (h := h)
          ((hD₁.prod hD₂).sobolevL (A.prod h) (hD₁s.sectionProdMap hD₂s) μ p w :
            SobolevSection (A.prod h).tangentHom μ p 0) i)
    (eq_sobolevL_of_comp hD₁ hD₂ hD₁s hD₂s μ p (W := V') (hW := h) hD₂ hD₂s
      (ContinuousLinearMap.snd ℂ F F')
      (fun _ _ hy ↦ FiniteBundleAtlas.snd_comp_chartZeroOrder_sectionProdMap A h hD₁ hD₂ hy) w
      (SobolevSection.chartValueL_prodEquiv_snd_ae w) fun i ↦ by
        rw [coe_zeroOneSobolevSectionsProdEquiv_snd]
        exact SobolevSection.chartValueL_tangentHomProdEquiv_snd_ae (h := h)
          ((hD₁.prod hD₂).sobolevL (A.prod h) (hD₁s.sectionProdMap hD₂s) μ p w :
            SobolevSection (A.prod h).tangentHom μ p 0) i)

include hD₁ hD₂ in
/-- *The index is additive under direct sums* (McDuff–Salamon, proof of Theorem C.1.10, step 1, on
closed surfaces). For smooth real Cauchy–Riemann operators {lean}`D₁` on {lean}`V` and {lean}`D₂` on
{lean}`V'` and $`1 < p < \infty`, the realization of $`D_1 \oplus D_2` on $`W^{1,p}(V \times^b V')`
has the sum of the indices of the realizations of {lean}`D₁` and {lean}`D₂`. It is Fredholm by
{name}`TauCeti.IsRealCauchyRiemannOperator.isFredholm_sobolevL`. -/
theorem index_sobolevL_prod (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ((hD₁.prod hD₂).sobolevL (A.prod h) (hD₁s.sectionProdMap hD₂s) volume p).index =
      (hD₁.sobolevL A hD₁s volume p).index +
        (hD₂.sobolevL (A.ofBaseSet h) hD₂s volume p).index := by
  have heq : (hD₁.prod hD₂).sobolevL (A.prod h) (hD₁s.sectionProdMap hD₂s) volume p =
      ((zeroOneSobolevSectionsProdEquiv A h volume p 0).symm : _ →L[ℝ] _).comp
        (((hD₁.sobolevL A hD₁s volume p).prodMap
          (hD₂.sobolevL (A.ofBaseSet h) hD₂s volume p)).comp
            (SobolevSection.prodEquiv A h volume p 1 : _ →L[ℝ] _)) :=
    ContinuousLinearMap.ext fun w ↦
      (zeroOneSobolevSectionsProdEquiv A h volume p 0).eq_symm_apply.2
        (sobolevL_prod hD₁ hD₂ hD₁s hD₂s volume p w)
  rw [heq, ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv,
    (isFredholm_sobolevL A hD₁ hD₁s hp hp_top).index_prodMap
      (isFredholm_sobolevL (A.ofBaseSet h) hD₂ hD₂s hp hp_top)]

include hD₁ hD₂ in
/-- *The index is additive under direct sums, for any atlases.* For smooth real Cauchy–Riemann
operators {lean}`D₁` on {lean}`V` and {lean}`D₂` on {lean}`V'` and $`1 < p < \infty`, the
realization of $`D_1 \oplus D_2` built on any finite bundle atlas {lean}`B` of {lean}`V ×ᵇ V'` has
the sum of the indices of the realizations of {lean}`D₁` and {lean}`D₂` built on any finite bundle
atlases {lean}`A₁` of {lean}`V` and {lean}`A₂` of {lean}`V'`, since the index does not depend on the
atlas ({name}`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_of_atlas`). -/
theorem index_sobolevL_prod_of_atlas (A₁ : FiniteBundleAtlas ℂ M F V)
    (A₂ : FiniteBundleAtlas ℂ M F' V') (B : FiniteBundleAtlas ℂ M (F × F') (V ×ᵇ V'))
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ((hD₁.prod hD₂).sobolevL B (hD₁s.sectionProdMap hD₂s) volume p).index =
      (hD₁.sobolevL A₁ hD₁s volume p).index + (hD₂.sobolevL A₂ hD₂s volume p).index := by
  have := A₁.compactSpace
  obtain ⟨A₀, h₀⟩ := FiniteBundleAtlas.exists_closure_dom_subset_baseSet F' V' (E := ℂ) (F := F)
    (V := V)
  rw [(hD₁.prod hD₂).index_sobolevL_eq_of_atlas (A₀.prod h₀) B _ volume hp_top,
    index_sobolevL_prod hD₁ hD₂ hD₁s hD₂s p hp hp_top,
    hD₁.index_sobolevL_eq_of_atlas A₁ A₀ hD₁s volume hp_top,
    hD₂.index_sobolevL_eq_of_atlas A₂ (A₀.ofBaseSet h₀) hD₂s volume hp_top]

end IsRealCauchyRiemannOperator

end TauCeti
