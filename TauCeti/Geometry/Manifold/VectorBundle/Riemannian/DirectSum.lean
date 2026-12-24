/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.DirectSum
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth orthogonal direct sums of Hermitian vector bundles

Let $`E_1`, $`E_2` be smooth complex vector bundles over a manifold $`B` whose fibres are complex
inner product spaces, and {forward_lean}`TauCeti.HermitianSum ℂ E₁ E₂` the copy of
$`E_1 \times^{b} E_2` whose fibres carry the orthogonal sum of the metrics
({module}`TauCeti.Topology.VectorBundle.Riemannian.DirectSum`). This file gives the copy the smooth
vector-bundle structure of $`E_1 \times^{b} E_2`, so that a section of the copy is smooth exactly
when both of its components are ({forward}`TauCeti.HermitianSum.contMDiffAt_section_iff`), and
proves that the real fibre metric $`\operatorname{Re} \langle \cdot, \cdot \rangle` of the copy is
smooth when those of $`E_1` and $`E_2` are
({forward}`TauCeti.HermitianSum.isContMDiffRiemannianBundle`).

The fibres of the copy are defined over any {name}`RCLike` field; this file takes the field to be
$`\mathbb{C}`. Smoothness over the real manifold $`B` uses the real structure of the fibres, which
for complex fibres is the restriction of the complex structure ({name}`NormedSpace.complexToReal`);
a real structure on the copy built as the product of those of the summands would not be reducibly
the restriction of its complex structure, since the copy does not unfold to the product during
instance search.

The smooth sections of the copy are by definition those of $`E_1 \times^{b} E_2`: the components and
the inclusions $`(s, 0)`, $`(0, s)` are the maps {name}`ContMDiffSection.fstLinearMap` and its
analogues ({forward}`TauCeti.HermitianSum.fstLinearMap` and its analogues), with the identities of
the biproduct.

The copy is the bundle on which the folded operator $`d + d^*` of an elliptic complex acts: the sum
of the bundles of even degree with the sum of their Hermitian metrics, so that formal adjoints for
the sum metric are computed componentwise. If $`d'` is a formal adjoint of
$`d : \Gamma(E_1) \to \Gamma(F)`, then $`\operatorname{inl} \circ d'` is a formal adjoint of
$`d \circ \operatorname{fst}` ({forward}`TauCeti.HermitianSum.integral_inner_comp_fstLinearMap`); if
$`d'` is a formal adjoint of $`d : \Gamma(F) \to \Gamma(E_2)`, then $`d' \circ \operatorname{snd}`
is a formal adjoint of $`\operatorname{inr} \circ d`
({forward}`TauCeti.HermitianSum.integral_inner_inrLinearMap_comp`). The same holds with the two
summands exchanged ({forward}`TauCeti.HermitianSum.integral_inner_comp_sndLinearMap`,
{forward}`TauCeti.HermitianSum.integral_inner_inlLinearMap_comp`).

## Main definitions

* {forward}`TauCeti.HermitianSum.fstLinearMap`, {forward}`TauCeti.HermitianSum.sndLinearMap`,
  {forward}`TauCeti.HermitianSum.inlLinearMap`, {forward}`TauCeti.HermitianSum.inrLinearMap`: the
  projections and inclusions of smooth sections.

## Main results

* {forward}`TauCeti.HermitianSum.isContMDiffRiemannianBundle`: the sum of two smooth Hermitian
  metrics is smooth.
* {forward}`TauCeti.HermitianSum.integral_inner_comp_fstLinearMap`,
  {forward}`TauCeti.HermitianSum.integral_inner_comp_sndLinearMap`,
  {forward}`TauCeti.HermitianSum.integral_inner_inlLinearMap_comp`,
  {forward}`TauCeti.HermitianSum.integral_inner_inrLinearMap_comp`: formal adjoints for the
  orthogonal sum.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

namespace HermitianSum

variable {B : Type*} {E₁ E₂ : B → Type*}

/-! ### The smooth bundle -/

section Bundle

variable [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℂ (E₁ x)]
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℂ (E₂ x)] [TopologicalSpace B]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
  [TopologicalSpace (TotalSpace V₁ E₁)] [TopologicalSpace (TotalSpace V₂ E₂)]
  [FiberBundle V₁ E₁] [FiberBundle V₂ E₂]

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {k : ℕ∞ω} [VectorBundle ℝ V₁ E₁] [VectorBundle ℝ V₂ E₂]

instance [ContMDiffVectorBundle k V₁ E₁ IB] [ContMDiffVectorBundle k V₂ E₂ IB] :
    ContMDiffVectorBundle k (V₁ × V₂) (HermitianSum ℂ E₁ E₂) IB :=
  inferInstanceAs (ContMDiffVectorBundle k (V₁ × V₂) (E₁ ×ᵇ E₂) IB)

omit [VectorBundle ℝ V₁ E₁] [VectorBundle ℝ V₂ E₂] in
/-- A section of {lean}`HermitianSum ℂ E₁ E₂` is smooth at a point exactly when both of its
components are, as for {lean}`E₁ ×ᵇ E₂`. -/
theorem contMDiffAt_section_iff {s : Π x, HermitianSum ℂ E₁ E₂ x} {x : B} :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, V₁ × V₂)) k
        (fun y ↦ TotalSpace.mk' (V₁ × V₂) (E := HermitianSum ℂ E₁ E₂) y (s y)) x ↔
      ContMDiffAt IB (IB.prod 𝓘(ℝ, V₁)) k (fun y ↦ TotalSpace.mk' V₁ y (toProd y (s y)).1) x ∧
      ContMDiffAt IB (IB.prod 𝓘(ℝ, V₂)) k (fun y ↦ TotalSpace.mk' V₂ y (toProd y (s y)).2) x :=
  Bundle.contMDiffAt_section_prod_iff

/-- *The orthogonal sum of two smooth Hermitian metrics is smooth.* If the real fibre metrics
$`\operatorname{Re} \langle \cdot, \cdot \rangle` of {lean}`E₁` and {lean}`E₂` are smooth, so is
that of {lean}`HermitianSum ℂ E₁ E₂`. -/
theorem isContMDiffRiemannianBundle [T2Space B] [FiniteDimensional ℝ EB] [IsManifold IB ∞ B]
    [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂] [ContMDiffVectorBundle ∞ V₁ E₁ IB]
    [ContMDiffVectorBundle ∞ V₂ E₂ IB]
    (h₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle IB ∞ V₁ E₁)
    (h₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle IB ∞ V₂ E₂) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (HermitianSum ℂ E₁ E₂ x)
    IsContMDiffRiemannianBundle IB ∞ (V₁ × V₂) (HermitianSum ℂ E₁ E₂) := by
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (HermitianSum ℂ E₁ E₂ x)
  have : FiniteDimensional ℝ (V₁ × V₂) := FiniteDimensional.complexToReal (V₁ × V₂)
  -- The metric is smooth once it sends every pair of smooth sections to a smooth function.
  refine ⟨⟨fun x ↦ innerSL ℝ, ?_, fun x v w ↦ rfl⟩⟩
  refine (Manifold.contMDiff_hom_iff _).2 fun s hs ↦
    (Manifold.contMDiff_hom_iff fun x ↦ innerSL ℝ (s x)).2 fun t ht ↦ ?_
  refine Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ?_⟩
  have := h₁
  have := h₂
  have hs' := fun x ↦ contMDiffAt_section_iff.1 (hs x)
  have ht' := fun x ↦ contMDiffAt_section_iff.1 (ht x)
  refine ((ContMDiff.inner_bundle (fun x ↦ (hs' x).1) fun x ↦ (ht' x).1).add
    (ContMDiff.inner_bundle (fun x ↦ (hs' x).2) fun x ↦ (ht' x).2)).congr fun x ↦ ?_
  simp [real_inner_eq_re_inner, inner_apply]

end Bundle

/-! ### Sections -/

section Section

variable [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℂ (E₁ x)]
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℂ (E₂ x)] [TopologicalSpace B]
  (V₁ : Type*) [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
  (V₂ : Type*) [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
  [TopologicalSpace (TotalSpace V₁ E₁)] [TopologicalSpace (TotalSpace V₂ E₂)]
  [FiberBundle V₁ E₁] [FiberBundle V₂ E₂] [VectorBundle ℝ V₁ E₁] [VectorBundle ℝ V₂ E₂]
  [VectorBundle ℂ V₁ E₁] [VectorBundle ℂ V₂ E₂]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B] (k : ℕ∞ω)

variable (E₁ E₂)

-- The sections of `HermitianSum ℂ E₁ E₂` are by definition those of `E₁ ×ᵇ E₂`, so the projections
-- and inclusions are those of the product. The names fix the bundle `HermitianSum ℂ E₁ E₂`, which
-- `simp` and `rw` do not identify with `E₁ ×ᵇ E₂`.
/-- The first component $`x \mapsto v_1(x)` of a section $`x \mapsto (v_1(x), v_2(x))` of
{lean}`HermitianSum ℂ E₁ E₂`, as a linear map: {name}`ContMDiffSection.fstLinearMap` for the copy.
-/
@[expose] def fstLinearMap : Cₛ^k⟮IB; V₁ × V₂, HermitianSum ℂ E₁ E₂⟯ →ₗ[ℂ] Cₛ^k⟮IB; V₁, E₁⟯ :=
  ContMDiffSection.fstLinearMap ℂ IB V₁ V₂ k E₁ E₂

/-- The second component $`x \mapsto v_2(x)` of a section $`x \mapsto (v_1(x), v_2(x))` of
{lean}`HermitianSum ℂ E₁ E₂`, as a linear map: {name}`ContMDiffSection.sndLinearMap` for the copy.
-/
@[expose] def sndLinearMap : Cₛ^k⟮IB; V₁ × V₂, HermitianSum ℂ E₁ E₂⟯ →ₗ[ℂ] Cₛ^k⟮IB; V₂, E₂⟯ :=
  ContMDiffSection.sndLinearMap ℂ IB V₁ V₂ k E₁ E₂

/-- The section $`x \mapsto (s(x), 0)` of {lean}`HermitianSum ℂ E₁ E₂`, for a section $`s` of
{lean}`E₁`, as a linear map: {name}`ContMDiffSection.inlLinearMap` for the copy. -/
@[expose] def inlLinearMap : Cₛ^k⟮IB; V₁, E₁⟯ →ₗ[ℂ] Cₛ^k⟮IB; V₁ × V₂, HermitianSum ℂ E₁ E₂⟯ :=
  ContMDiffSection.inlLinearMap ℂ IB V₁ V₂ k E₁ E₂

/-- The section $`x \mapsto (0, s(x))` of {lean}`HermitianSum ℂ E₁ E₂`, for a section $`s` of
{lean}`E₂`, as a linear map: {name}`ContMDiffSection.inrLinearMap` for the copy. -/
@[expose] def inrLinearMap : Cₛ^k⟮IB; V₂, E₂⟯ →ₗ[ℂ] Cₛ^k⟮IB; V₁ × V₂, HermitianSum ℂ E₁ E₂⟯ :=
  ContMDiffSection.inrLinearMap ℂ IB V₁ V₂ k E₁ E₂

variable {E₁ E₂ V₁ V₂ IB k}

@[simp]
theorem fstLinearMap_apply (s : Cₛ^k⟮IB; V₁ × V₂, HermitianSum ℂ E₁ E₂⟯) (x : B) :
    fstLinearMap E₁ E₂ V₁ V₂ IB k s x = (toProd x (s x)).1 :=
  ContMDiffSection.fstLinearMap_apply s x

@[simp]
theorem sndLinearMap_apply (s : Cₛ^k⟮IB; V₁ × V₂, HermitianSum ℂ E₁ E₂⟯) (x : B) :
    sndLinearMap E₁ E₂ V₁ V₂ IB k s x = (toProd x (s x)).2 :=
  ContMDiffSection.sndLinearMap_apply s x

@[simp]
theorem inlLinearMap_apply (s : Cₛ^k⟮IB; V₁, E₁⟯) (x : B) :
    inlLinearMap E₁ E₂ V₁ V₂ IB k s x = (toProd x).symm (s x, 0) :=
  ContMDiffSection.inlLinearMap_apply s x

@[simp]
theorem inrLinearMap_apply (s : Cₛ^k⟮IB; V₂, E₂⟯) (x : B) :
    inrLinearMap E₁ E₂ V₁ V₂ IB k s x = (toProd x).symm (0, s x) :=
  ContMDiffSection.inrLinearMap_apply s x

@[simp]
theorem fstLinearMap_inlLinearMap (s : Cₛ^k⟮IB; V₁, E₁⟯) :
    fstLinearMap E₁ E₂ V₁ V₂ IB k (inlLinearMap E₁ E₂ V₁ V₂ IB k s) = s :=
  ContMDiffSection.fstLinearMap_inlLinearMap s

@[simp]
theorem sndLinearMap_inrLinearMap (s : Cₛ^k⟮IB; V₂, E₂⟯) :
    sndLinearMap E₁ E₂ V₁ V₂ IB k (inrLinearMap E₁ E₂ V₁ V₂ IB k s) = s :=
  ContMDiffSection.sndLinearMap_inrLinearMap s

@[simp]
theorem fstLinearMap_inrLinearMap (s : Cₛ^k⟮IB; V₂, E₂⟯) :
    fstLinearMap E₁ E₂ V₁ V₂ IB k (inrLinearMap E₁ E₂ V₁ V₂ IB k s) = 0 :=
  ContMDiffSection.fstLinearMap_inrLinearMap s

@[simp]
theorem sndLinearMap_inlLinearMap (s : Cₛ^k⟮IB; V₁, E₁⟯) :
    sndLinearMap E₁ E₂ V₁ V₂ IB k (inlLinearMap E₁ E₂ V₁ V₂ IB k s) = 0 :=
  ContMDiffSection.sndLinearMap_inlLinearMap s

@[simp]
theorem fstLinearMap_comp_inlLinearMap :
    fstLinearMap E₁ E₂ V₁ V₂ IB k ∘ₗ inlLinearMap E₁ E₂ V₁ V₂ IB k = LinearMap.id :=
  ContMDiffSection.fstLinearMap_comp_inlLinearMap

@[simp]
theorem sndLinearMap_comp_inrLinearMap :
    sndLinearMap E₁ E₂ V₁ V₂ IB k ∘ₗ inrLinearMap E₁ E₂ V₁ V₂ IB k = LinearMap.id :=
  ContMDiffSection.sndLinearMap_comp_inrLinearMap

@[simp]
theorem fstLinearMap_comp_inrLinearMap :
    fstLinearMap E₁ E₂ V₁ V₂ IB k ∘ₗ inrLinearMap E₁ E₂ V₁ V₂ IB k = 0 :=
  ContMDiffSection.fstLinearMap_comp_inrLinearMap

@[simp]
theorem sndLinearMap_comp_inlLinearMap :
    sndLinearMap E₁ E₂ V₁ V₂ IB k ∘ₗ inlLinearMap E₁ E₂ V₁ V₂ IB k = 0 :=
  ContMDiffSection.sndLinearMap_comp_inlLinearMap

/-- A section of {lean}`HermitianSum ℂ E₁ E₂` is the sum of the inclusions of its two components. -/
theorem inlLinearMap_comp_fstLinearMap_add_inrLinearMap_comp_sndLinearMap :
    inlLinearMap E₁ E₂ V₁ V₂ IB k ∘ₗ fstLinearMap E₁ E₂ V₁ V₂ IB k +
        inrLinearMap E₁ E₂ V₁ V₂ IB k ∘ₗ sndLinearMap E₁ E₂ V₁ V₂ IB k = LinearMap.id :=
  ContMDiffSection.inlLinearMap_comp_fstLinearMap_add_inrLinearMap_comp_sndLinearMap

/-- A section {lean}`s` of {lean}`HermitianSum ℂ E₁ E₂` is
$`\operatorname{inl}(\operatorname{fst}(s)) + \operatorname{inr}(\operatorname{snd}(s))`. -/
@[simp]
theorem inlLinearMap_fstLinearMap_add_inrLinearMap_sndLinearMap
    (s : Cₛ^k⟮IB; V₁ × V₂, HermitianSum ℂ E₁ E₂⟯) :
    inlLinearMap E₁ E₂ V₁ V₂ IB k (fstLinearMap E₁ E₂ V₁ V₂ IB k s) +
        inrLinearMap E₁ E₂ V₁ V₂ IB k (sndLinearMap E₁ E₂ V₁ V₂ IB k s) = s :=
  LinearMap.congr_fun inlLinearMap_comp_fstLinearMap_add_inrLinearMap_comp_sndLinearMap s

/-! ### Formal adjoints for the orthogonal sum -/

section Adjoint

open MeasureTheory

variable [MeasurableSpace B] {μ : Measure B}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {F : B → Type*}
  [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]

/-- *Formal adjoints for the orthogonal sum, first summand.* If {lean}`d'` is a formal adjoint of
$`d : \Gamma(E_1) \to \Gamma(F)` for {lean}`μ`, then $`\operatorname{inl} \circ d'` is a formal
adjoint of $`d \circ \operatorname{fst} : \Gamma(E_1 \oplus E_2) \to \Gamma(F)` for the orthogonal
sum of the metrics. -/
theorem integral_inner_comp_fstLinearMap
    {d : Cₛ^k⟮IB; V₁, E₁⟯ →ₗ[ℂ] Cₛ^k⟮IB; W, F⟯} {d' : Cₛ^k⟮IB; W, F⟯ →ₗ[ℂ] Cₛ^k⟮IB; V₁, E₁⟯}
    (h : ∀ u v, ∫ x, ⟪d u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d' v x⟫_ℂ ∂μ)
    (u : Cₛ^k⟮IB; V₁ × V₂, HermitianSum ℂ E₁ E₂⟯) (v : Cₛ^k⟮IB; W, F⟯) :
    ∫ x, ⟪(d ∘ₗ fstLinearMap E₁ E₂ V₁ V₂ IB k) u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, (inlLinearMap E₁ E₂ V₁ V₂ IB k ∘ₗ d') v x⟫_ℂ ∂μ := by
  refine (h _ v).trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
  simp [inner_apply]

/-- *Formal adjoints for the orthogonal sum, second summand.* If {lean}`d'` is a formal adjoint of
$`d : \Gamma(E_2) \to \Gamma(F)` for {lean}`μ`, then $`\operatorname{inr} \circ d'` is a formal
adjoint of $`d \circ \operatorname{snd} : \Gamma(E_1 \oplus E_2) \to \Gamma(F)` for the orthogonal
sum of the metrics. -/
theorem integral_inner_comp_sndLinearMap
    {d : Cₛ^k⟮IB; V₂, E₂⟯ →ₗ[ℂ] Cₛ^k⟮IB; W, F⟯} {d' : Cₛ^k⟮IB; W, F⟯ →ₗ[ℂ] Cₛ^k⟮IB; V₂, E₂⟯}
    (h : ∀ u v, ∫ x, ⟪d u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d' v x⟫_ℂ ∂μ)
    (u : Cₛ^k⟮IB; V₁ × V₂, HermitianSum ℂ E₁ E₂⟯) (v : Cₛ^k⟮IB; W, F⟯) :
    ∫ x, ⟪(d ∘ₗ sndLinearMap E₁ E₂ V₁ V₂ IB k) u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, (inrLinearMap E₁ E₂ V₁ V₂ IB k ∘ₗ d') v x⟫_ℂ ∂μ := by
  refine (h _ v).trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
  simp [inner_apply]

/-- *Formal adjoints for the orthogonal sum, first summand.* If {lean}`d'` is a formal adjoint of
$`d : \Gamma(F) \to \Gamma(E_1)` for {lean}`μ`, then $`d' \circ \operatorname{fst}` is a formal
adjoint of $`\operatorname{inl} \circ d : \Gamma(F) \to \Gamma(E_1 \oplus E_2)` for the orthogonal
sum of the metrics. -/
theorem integral_inner_inlLinearMap_comp
    {d : Cₛ^k⟮IB; W, F⟯ →ₗ[ℂ] Cₛ^k⟮IB; V₁, E₁⟯} {d' : Cₛ^k⟮IB; V₁, E₁⟯ →ₗ[ℂ] Cₛ^k⟮IB; W, F⟯}
    (h : ∀ u v, ∫ x, ⟪d u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d' v x⟫_ℂ ∂μ)
    (u : Cₛ^k⟮IB; W, F⟯) (v : Cₛ^k⟮IB; V₁ × V₂, HermitianSum ℂ E₁ E₂⟯) :
    ∫ x, ⟪(inlLinearMap E₁ E₂ V₁ V₂ IB k ∘ₗ d) u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, (d' ∘ₗ fstLinearMap E₁ E₂ V₁ V₂ IB k) v x⟫_ℂ ∂μ := by
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans (h u _)
  simp [inner_apply]

/-- *Formal adjoints for the orthogonal sum, second summand.* If {lean}`d'` is a formal adjoint of
$`d : \Gamma(F) \to \Gamma(E_2)` for {lean}`μ`, then $`d' \circ \operatorname{snd}` is a formal
adjoint of $`\operatorname{inr} \circ d : \Gamma(F) \to \Gamma(E_1 \oplus E_2)` for the orthogonal
sum of the metrics. -/
theorem integral_inner_inrLinearMap_comp
    {d : Cₛ^k⟮IB; W, F⟯ →ₗ[ℂ] Cₛ^k⟮IB; V₂, E₂⟯} {d' : Cₛ^k⟮IB; V₂, E₂⟯ →ₗ[ℂ] Cₛ^k⟮IB; W, F⟯}
    (h : ∀ u v, ∫ x, ⟪d u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d' v x⟫_ℂ ∂μ)
    (u : Cₛ^k⟮IB; W, F⟯) (v : Cₛ^k⟮IB; V₁ × V₂, HermitianSum ℂ E₁ E₂⟯) :
    ∫ x, ⟪(inrLinearMap E₁ E₂ V₁ V₂ IB k ∘ₗ d) u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, (d' ∘ₗ sndLinearMap E₁ E₂ V₁ V₂ IB k) v x⟫_ℂ ∂μ := by
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans (h u _)
  simp [inner_apply]

end Adjoint

end Section

end HermitianSum

end TauCeti
