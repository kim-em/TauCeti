/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Real $`L^p` sections as complex $`L^p` sections of the complexification

Let $`E` be a real $`C^n` vector bundle with a $`C^n` Riemannian metric $`g`, and
$`\mathbb{C} \otimes E` its complexification with the Hermitian metric of $`g`
({name}`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`), whose norm is
$`\|s + i t\|^2 = g(s, s) + g(t, t)`. A real section $`u` of $`E` is the complex section
$`x \mapsto 1 \otimes u x` of $`\mathbb{C} \otimes E`, of the same pointwise norm
({forward}`Bundle.ContMDiffRiemannianMetric.complexificationNormedAddCommGroup_norm_one_tmul`). This
file shows that this is a real-linear isometry

$`\iota : L^p(E, \mu) \to L^p(\mathbb{C} \otimes E, \mu)`, $`(\iota u)(x) = 1 \otimes u(x)`

from the real $`L^p` space of $`E` with the metric $`g` (the sections of
{name}`TauCeti.WithFiberMetric` for $`g`) to the complex $`L^p` space of $`\mathbb{C} \otimes E`
({forward}`Bundle.ContMDiffRiemannianMetric.oneTmulLp`). In the complexified trivializations the
coordinates of $`1 \otimes v` are the real coordinates of $`v`, so $`\iota` preserves measurability
({forward}`Bundle.ContMDiffRiemannianMetric.aestronglyMeasurableSection_one_tmul`). For $`p = 2` the
Hermitian inner product of two real sections is their real inner product,
$`\langle \iota u, \iota v\rangle_{\mathbb{C}} = \langle u, v\rangle_{\mathbb{R}}`
({forward}`Bundle.ContMDiffRiemannianMetric.inner_oneTmulLp`), and on a compact manifold $`\iota`
sends the class of a smooth section $`s` to the class of the smooth section $`1 \otimes s`
({forward}`Bundle.ContMDiffRiemannianMetric.oneTmulLp_toLp`).

This is how a real operator on the $`L^2` sections of $`E`, such as an operator built from real
differential forms, is compared with a complex-linear operator on the $`L^2` sections of
$`\mathbb{C} \otimes E`, such as the realization of the complexification of a real elliptic
operator.

## Main definitions

* {forward}`Bundle.ContMDiffRiemannianMetric.oneTmulLp`: the real-linear isometry
  $`u \mapsto 1 \otimes u` from the real $`L^p` sections of $`E` to the complex $`L^p` sections of
  $`\mathbb{C} \otimes E`.

## Main results

* {forward}`Bundle.ContMDiffRiemannianMetric.coeFn_oneTmulLp`: $`(\iota u)(x) = 1 \otimes u(x)`
  almost everywhere.
* {forward}`Bundle.ContMDiffRiemannianMetric.inner_oneTmulLp`:
  $`\langle \iota u, \iota v\rangle_{\mathbb{C}} = \langle u, v\rangle_{\mathbb{R}}`.
* {forward}`Bundle.ContMDiffRiemannianMetric.oneTmulLp_toLp`: $`\iota` sends the class of a smooth
  section $`s` to the class of $`1 \otimes s`.
-/

public noncomputable section

open Bundle MeasureTheory TauCeti
open scoped Manifold ContDiff TensorProduct InnerProductSpace ENNReal

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]

namespace Bundle.ContMDiffRiemannianMetric

variable [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]
  (g : ContMDiffRiemannianMetric IB n F E)

/-- The norm of a real vector $`1 \otimes v` of the complexification is the norm of {lean}`v` for
{lean}`g`. -/
theorem complexificationNormedAddCommGroup_norm_one_tmul (x : B) (v : E x) :
    letI := g.complexificationNormedAddCommGroup x
    ‖(1 : ℂ) ⊗ₜ[ℝ] v‖ =
      ‖WithFiberMetric.toWithFiberMetric g.toContinuousRiemannianMetric x v‖ := by
  let := g.complexificationNormedAddCommGroup x
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [complexificationNormedAddCommGroup_norm_sq, ← real_inner_self_eq_norm_sq,
    WithFiberMetric.inner_toWithFiberMetric]
  simp

variable [MeasurableSpace B] [OpensMeasurableSpace B] {μ : Measure B}

/-- *Real sections are measurable as complex sections.* If a section {lean}`u` of {lean}`E` is
a.e.-strongly measurable, so is the section $`x \mapsto 1 \otimes u x` of the complexification: in
the complexified trivializations its coordinates are the real coordinates of {lean}`u`. -/
theorem aestronglyMeasurableSection_one_tmul
    {u : ∀ x, WithFiberMetric g.toContinuousRiemannianMetric x}
    (hu : AEStronglyMeasurableSection ℝ F μ u) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    AEStronglyMeasurableSection ℂ (Complexification F) μ
      (fun x ↦ (1 : ℂ) ⊗ₜ[ℝ]
        (WithFiberMetric.toWithFiberMetric g.toContinuousRiemannianMetric x).symm (u x)) := by
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  let := fun x ↦ g.complexificationInnerProductSpace x
  refine .mk fun e' he' ↦ ?_
  obtain ⟨e, he, rfl⟩ := mem_trivializationAtlas_complexification_iff.1 he'
  have : MemTrivializationAtlas e := he
  -- The bundle carrying `g` has the trivializations of `E`.
  have hu' := hu.aestronglyMeasurable_continuousLinearMapAt
    (e.withFiberMetric g.toContinuousRiemannianMetric)
  rw [Trivialization.baseSet_withFiberMetric] at hu'
  rw [Trivialization.baseSet_complexification]
  refine ((Complexification.ofRealLI F).continuous.comp_aestronglyMeasurable hu').congr ?_
  filter_upwards [ae_restrict_mem e.open_baseSet.measurableSet] with x hx
  rw [Complexification.ofRealLI_apply, e.continuousLinearMapAt_complexification ℂ hx]
  ext
  · rw [Complexification.ofReal_re, realPart_one_tmul,
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hx,
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ _
        ((Trivialization.baseSet_withFiberMetric _ e).symm ▸ hx),
      ← ContinuousLinearEquiv.apply_symm_apply
        (WithFiberMetric.toWithFiberMetric g.toContinuousRiemannianMetric x) (u x),
      Trivialization.withFiberMetric_apply, ContinuousLinearEquiv.symm_apply_apply]
  · simp

variable [SecondCountableTopology B] {p : ℝ≥0∞}

/-- The section $`x \mapsto 1 \otimes u x` of the complexification has the pointwise norm of
{lean}`u`, so it is {lean}`p`-integrable with {lean}`u`. -/
private theorem memLp_norm_one_tmul
    (u : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) p μ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    MemLp (fun x ↦ ‖(1 : ℂ) ⊗ₜ[ℝ]
      (WithFiberMetric.toWithFiberMetric g.toContinuousRiemannianMetric x).symm (u x)‖) p μ := by
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  simpa only [complexificationNormedAddCommGroup_norm_one_tmul,
    ContinuousLinearEquiv.apply_symm_apply] using u.memLp_norm

variable [Fact (1 ≤ p)]

variable (μ p) in
/-- *Real sections as complex sections of the complexification.* The real-linear isometry
$`u \mapsto (x \mapsto 1 \otimes u x)` from the real $`L^p` sections of a real bundle {lean}`E` with
the metric {lean}`g` to the complex $`L^p` sections of its complexification $`\mathbb{C} \otimes E`
with the Hermitian metric of {lean}`g`. -/
def oneTmulLp :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) p μ →ₗᵢ[ℝ]
      LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) p μ :=
  letI := fun x ↦ g.complexificationNormedAddCommGroup x
  letI := fun x ↦ g.complexificationInnerProductSpace x
  letI := g.continuousFiberNorm_complexification
  { toFun u := LpSection.mk (fun x ↦ (1 : ℂ) ⊗ₜ[ℝ]
        (WithFiberMetric.toWithFiberMetric g.toContinuousRiemannianMetric x).symm (u x))
      (g.aestronglyMeasurableSection_one_tmul u.aestronglyMeasurableSection)
      (g.memLp_norm_one_tmul u)
    map_add' u v := by
      rw [LpSection.mk_add, LpSection.mk_eq_mk_iff]
      filter_upwards [LpSection.coeFn_add u v] with x hx
      rw [hx, map_add, TensorProduct.tmul_add]
    map_smul' c u := by
      rw [RingHom.id_apply, ← Complex.coe_smul, LpSection.mk_smul, LpSection.mk_eq_mk_iff]
      filter_upwards [LpSection.coeFn_smul u c] with x hx
      rw [hx, map_smul, TensorProduct.tmul_smul, Complex.coe_smul]
      -- The real scalar action of the tensor product and the restriction to `ℝ` of its complex
      -- scalar action agree definitionally.
      rfl
    norm_map' u := by
      rw [LinearMap.coe_mk, AddHom.coe_mk, LpSection.norm_mk, LpSection.norm_def]
      simp only [complexificationNormedAddCommGroup_norm_one_tmul,
        ContinuousLinearEquiv.apply_symm_apply] }

/-- The section $`\iota u` is $`x \mapsto 1 \otimes u x` almost everywhere. -/
theorem coeFn_oneTmulLp
    (u : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) p μ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    ∀ᵐ x ∂μ, g.oneTmulLp μ p u x =
      (1 : ℂ) ⊗ₜ[ℝ]
        (WithFiberMetric.toWithFiberMetric g.toContinuousRiemannianMetric x).symm (u x) :=
  letI := fun x ↦ g.complexificationNormedAddCommGroup x
  letI := fun x ↦ g.complexificationInnerProductSpace x
  letI := g.continuousFiberNorm_complexification
  LpSection.coeFn_mk _ _

/-- *The inclusion of real sections preserves inner products.* The Hermitian $`L^2` inner product of
the complex sections $`1 \otimes u` and $`1 \otimes v` is the real $`L^2` inner product of {lean}`u`
and {lean}`v`. -/
@[simp]
theorem inner_oneTmulLp
    (u v : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    ⟪g.oneTmulLp μ 2 u, g.oneTmulLp μ 2 v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  let := fun x ↦ g.complexificationInnerProductSpace x
  let := g.continuousFiberNorm_complexification
  rw [LpSection.inner_def, LpSection.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [g.coeFn_oneTmulLp u, g.coeFn_oneTmulLp v] with x hu hv
  rw [hu, hv, complexificationInnerProductSpace_inner_tmul_tmul, WithFiberMetric.inner_eq]
  simp only [map_one, one_mul, WithFiberMetric.toWithFiberMetric_symm_apply,
    ContMDiffRiemannianMetric.toContinuousRiemannianMetric_inner]

/-- *Smooth sections.* On a compact manifold, the inclusion sends the class of a smooth section
{lean}`s` of {lean}`E` to the class of the smooth section $`1 \otimes s` of the complexification. -/
@[simp]
theorem oneTmulLp_toLp [T2Space B] [CompactSpace B] [BorelSpace B] [IsFiniteMeasure μ]
    (s : Cₛ^∞⟮IB; F, E⟯) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : B) : Module ℝ (ℂ ⊗[ℝ] E x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] E x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) :=
      instVectorBundleRealComplexification F E
    g.oneTmulLp μ p (WithFiberMetric.toLp μ p g.toContinuousRiemannianMetric s) =
      ContMDiffSection.toLp p μ (ContMDiffSection.oneTmulLinearMap IB F ∞ E s) := by
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  let := fun x ↦ g.complexificationInnerProductSpace x
  let := g.continuousFiberNorm_complexification
  let : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
  let (x : B) : Module ℝ (ℂ ⊗[ℝ] E x) :=
    (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] E x)).toModule
  have : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) :=
    instVectorBundleRealComplexification F E
  apply LpSection.ext
  filter_upwards [g.coeFn_oneTmulLp (WithFiberMetric.toLp μ p g.toContinuousRiemannianMetric s),
    WithFiberMetric.coeFn_toLp μ p g.toContinuousRiemannianMetric s,
    ContMDiffSection.coeFn_toLp (I := IB) (F := Complexification F)
      (E := fun x ↦ ℂ ⊗[ℝ] E x) p μ (ContMDiffSection.oneTmulLinearMap IB F ∞ E s)]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, ContMDiffSection.oneTmulLinearMap_apply,
    ContinuousLinearEquiv.symm_apply_apply]

end Bundle.ContMDiffRiemannianMetric
