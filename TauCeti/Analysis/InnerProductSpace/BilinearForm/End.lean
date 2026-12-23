/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# Metric index raising of bilinear forms to endomorphisms

On a finite-dimensional real inner product space $`E`, {forward}`TauCeti.bilinFormToEnd` is the
linear equivalence
$`\operatorname{BilinForm}_{\mathbb{R}}(E) \simeq_{\mathbb{R}} \operatorname{End}_{\mathbb{R}}(E)`
identifying each bilinear form $`B` with the endomorphism $`B^\sharp` satisfying
$`\langle B^\sharp(u), v\rangle = B(u, v)`, inverse to metric lowering
$`A \mapsto \operatorname{inner}_E \circ A`. It carries {name}`innerₗ` of $`E` to
{name}`LinearMap.id`, converts {name}`LinearMap.BilinForm.IsSymm` of $`B` to
{name}`LinearMap.IsSymmetric` of $`B^\sharp`, restricts to a linear equivalence
{forward}`TauCeti.symmBilinEquivSelfAdjoint` between the submodule of symmetric bilinear forms on
$`E` and the submodule of self-adjoint elements of $`\operatorname{End}_{\mathbb{R}}(E)`, identifies
{name}`LinearMap.trace` with {name}`LinearMap.BilinMap.metricTrace` and the trace of a composite
$`h^\sharp \circ k^\sharp` with the full contraction of $`h` and $`k`, pulls back
{name}`LinearMap.compl₁₂` of $`B`, $`f` and $`g` via {name}`LinearMap.adjoint` of $`g`, and is
equivariant under linear isometric equivalences. For a continuous metric $`g` equal to the inner
product, $`B^\sharp` is $`g^{-1} \circ B`, the composition of $`B` with the inverse of $`g` regarded
as a map to the dual.

## Main definitions

* {forward}`TauCeti.bilinFormToEnd`: the Riesz index-raising equivalence
  $`\operatorname{BilinForm}_{\mathbb{R}}(E) \simeq_{\mathbb{R}} \operatorname{End}_{\mathbb{R}}(E)`.
* {forward}`TauCeti.symmBilinEquivSelfAdjoint`: restriction of
  {forward (full := TauCeti.bilinFormToEnd)}`bilinFormToEnd` to a linear equivalence between
  {name}`LinearMap.BilinForm.symmSubmodule` (for $`E` over $`\mathbb{R}`) and
  {name}`selfAdjoint.submodule` of $`\operatorname{End}_{\mathbb{R}}(E)`.

## Main results

* {forward}`LinearMap.BilinForm.inner_bilinFormToEnd_left`,
  {forward}`LinearMap.BilinForm.inner_bilinFormToEnd_right`,
  {forward}`LinearMap.bilinFormToEnd_symm_apply`,
  {forward}`LinearMap.BilinForm.innerₗ_comp_bilinFormToEnd`,
  {forward}`LinearMap.bilinFormToEnd_innerₗ_comp`, and {forward}`TauCeti.bilinFormToEnd_innerₗ`:
  pairing and inverse laws.
* {forward}`TauCeti.isSymmetric_bilinFormToEnd_iff`,
  {forward}`TauCeti.coe_symmBilinEquivSelfAdjoint`,
  {forward}`TauCeti.coe_symmBilinEquivSelfAdjoint_symm`,
  {forward}`LinearMap.BilinForm.trace_bilinFormToEnd`,
  {forward}`LinearMap.BilinForm.trace_bilinFormToEnd_comp_bilinFormToEnd`,
  {forward}`LinearMap.BilinForm.bilinFormToEnd_compl₁₂`,
  {forward}`LinearIsometryEquiv.comp_bilinFormToEnd_compl₁₂`, and
  {forward}`LinearIsometryEquiv.comp_bilinFormToEnd_of_eq`: symmetry, trace, pullback, and
  equivariance.
* {forward}`ContinuousLinearMap.toLinearMap_inverse_comp_eq_bilinFormToEnd`: raising an index with
  the inverse of a continuous bilinear form $`g` equal to the inner product is
  {forward (full := TauCeti.bilinFormToEnd)}`bilinFormToEnd`.
-/

public section

open LinearMap (BilinForm)
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace TauCeti

/-- Metric index raising {lean}`BilinForm ℝ E ≃ₗ[ℝ] Module.End ℝ E`, sending $`B` to $`B^\sharp`
with $`\langle B^\sharp(u), v\rangle = B(u, v)`. -/
def bilinFormToEnd : BilinForm ℝ E ≃ₗ[ℝ] Module.End ℝ E :=
  (LinearEquiv.refl ℝ E).arrowCongr
    (LinearMap.toContinuousLinearMap ≪≫ₗ
      (InnerProductSpace.toDual ℝ E).symm.toLinearEquiv)

end TauCeti

namespace LinearMap

open TauCeti

/-- The inverse of {name}`bilinFormToEnd` is metric lowering
$`A \mapsto \operatorname{inner}_E \circ A`. -/
@[simp] theorem bilinFormToEnd_symm_apply (A : Module.End ℝ E) :
    bilinFormToEnd.symm A = (innerₗ E).comp A :=
  LinearMap.ext₂ fun u v ↦ by simp [bilinFormToEnd]

/-- Raising the metric-lowered form {lean}`(innerₗ E).comp A` recovers {lean}`A`. -/
@[simp] theorem bilinFormToEnd_innerₗ_comp (A : Module.End ℝ E) :
    bilinFormToEnd ((innerₗ E).comp A) = A := by
  rw [← A.bilinFormToEnd_symm_apply, LinearEquiv.apply_symm_apply]

end LinearMap

namespace LinearMap.BilinForm

open TauCeti

/-- Pairing {lean}`bilinFormToEnd B u` with {lean}`v` recovers {lean}`B u v`. -/
@[simp] theorem inner_bilinFormToEnd_left (B : BilinForm ℝ E) (u v : E) :
    ⟪bilinFormToEnd B u, v⟫ = B u v := by
  simp [bilinFormToEnd, InnerProductSpace.toDual_symm_apply]

/-- Pairing {lean}`v` with {lean}`bilinFormToEnd B u` recovers {lean}`B u v`. -/
@[simp] theorem inner_bilinFormToEnd_right (B : BilinForm ℝ E) (u v : E) :
    ⟪v, bilinFormToEnd B u⟫ = B u v := by
  rw [real_inner_comm, inner_bilinFormToEnd_left]

/-- Pairing a linear functional with the coefficients of a bilinear form in an orthonormal
basis evaluates it on the metric-raised vector. -/
theorem sum_mul_apply_eq_apply_bilinFormToEnd {ι F : Type*} [Fintype ι]
    [FunLike F E ℝ] [LinearMapClass F ℝ E ℝ]
    (B : BilinForm ℝ E) (e : OrthonormalBasis ι ℝ E) (u : E) (L : F) :
    (∑ i, B u (e i) * L (e i)) = L (bilinFormToEnd B u) := by
  simpa only [B.inner_bilinFormToEnd_right, mul_comm] using
    e.sum_apply_mul_inner L (bilinFormToEnd B u)

/-- Lowering {lean}`bilinFormToEnd B` with {lean}`innerₗ E` recovers {lean}`B`. -/
@[simp] theorem innerₗ_comp_bilinFormToEnd (B : BilinForm ℝ E) :
    (innerₗ E).comp (bilinFormToEnd B) = B := by
  rw [← (bilinFormToEnd B).bilinFormToEnd_symm_apply, LinearEquiv.symm_apply_apply]

/-- The operator trace of {lean}`bilinFormToEnd B` equals the metric trace
{lean}`LinearMap.BilinMap.metricTrace B`. -/
@[simp] theorem trace_bilinFormToEnd (B : BilinForm ℝ E) :
    LinearMap.trace ℝ E (bilinFormToEnd B) = LinearMap.BilinMap.metricTrace B := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.BilinMap.metricTrace_eq_sum B b]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, B.inner_bilinFormToEnd_left]

/-- The operator trace of $`h^\sharp \circ k^\sharp` is the contraction
$`\sum_{i,j} h(e_j, e_i)\, k(e_i, e_j)` in every orthonormal basis $`(e_i)`. -/
theorem trace_bilinFormToEnd_comp_bilinFormToEnd {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (h k : BilinForm ℝ E) :
    LinearMap.trace ℝ E (bilinFormToEnd h ∘ₗ bilinFormToEnd k) =
      ∑ i, ∑ j, h (b j) (b i) * k (b i) (b j) := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    _ = h.flip (b i) (bilinFormToEnd k (b i)) := by
      rw [LinearMap.comp_apply, inner_bilinFormToEnd_right, LinearMap.BilinForm.flip_apply]
    _ = ∑ j, h (b j) (b i) * inner ℝ (b j) (bilinFormToEnd k (b i)) := by
      simpa only [LinearMap.BilinForm.flip_apply] using
        (b.sum_apply_mul_inner (h.flip (b i)) (bilinFormToEnd k (b i))).symm
    _ = _ := by simp only [inner_bilinFormToEnd_right]

/-- When the first form is symmetric, the trace contracts the two coefficient matrices
with the same index order. -/
theorem trace_bilinFormToEnd_comp_bilinFormToEnd_of_isSymm {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {h : BilinForm ℝ E} (k : BilinForm ℝ E) (hh : h.IsSymm) :
    LinearMap.trace ℝ E (bilinFormToEnd h ∘ₗ bilinFormToEnd k) =
      ∑ i, ∑ j, h (b i) (b j) * k (b i) (b j) := by
  rw [trace_bilinFormToEnd_comp_bilinFormToEnd b]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hh.eq (b j) (b i)]

/-- Metric index raising pulls back {lean}`B.compl₁₂ f g` via {lean}`LinearMap.adjoint g`. -/
theorem bilinFormToEnd_compl₁₂ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (B : BilinForm ℝ E) (f g : F →ₗ[ℝ] E) :
    bilinFormToEnd (B.compl₁₂ f g) = LinearMap.adjoint g ∘ₗ bilinFormToEnd B ∘ₗ f :=
  LinearMap.ext fun _ ↦ ext_inner_right ℝ fun _ ↦ by
    simp [LinearMap.adjoint_inner_left]

end LinearMap.BilinForm

namespace TauCeti

/-- Raising the inner product {lean}`innerₗ E` gives the identity endomorphism. -/
@[simp] theorem bilinFormToEnd_innerₗ : bilinFormToEnd (innerₗ E) = LinearMap.id := by
  simpa only [LinearMap.comp_id] using
    (LinearMap.id : Module.End ℝ E).bilinFormToEnd_innerₗ_comp

/-- The raised endomorphism {lean}`bilinFormToEnd B` is symmetric iff {lean}`B` is symmetric. -/
@[simp] theorem isSymmetric_bilinFormToEnd_iff {B : BilinForm ℝ E} :
    (bilinFormToEnd B).IsSymmetric ↔ B.IsSymm :=
  ⟨fun h ↦ ⟨fun u v ↦ by
    rw [← B.inner_bilinFormToEnd_left, h, real_inner_comm, B.inner_bilinFormToEnd_left]⟩,
   fun h u v ↦ by
    rw [B.inner_bilinFormToEnd_left, real_inner_comm, B.inner_bilinFormToEnd_left, h.eq]⟩

/-- Metric index raising restricts to a linear equivalence between symmetric bilinear forms and
self-adjoint endomorphisms. -/
def symmBilinEquivSelfAdjoint :
    BilinForm.symmSubmodule ℝ E ≃ₗ[ℝ] selfAdjoint.submodule ℝ (Module.End ℝ E) :=
  bilinFormToEnd.ofSubmodules (BilinForm.symmSubmodule ℝ E)
    (selfAdjoint.submodule ℝ (Module.End ℝ E)) <| by
    ext T
    -- `selfAdjoint.submodule ℝ _` is defined with carrier `{T | IsSelfAdjoint T}`.
    have hmem : T ∈ selfAdjoint.submodule ℝ (Module.End ℝ E) ↔ IsSelfAdjoint T := Iff.rfl
    rw [hmem, ← LinearMap.isSymmetric_iff_isSelfAdjoint T]
    simpa using (isSymmetric_bilinFormToEnd_iff (B := bilinFormToEnd.symm T)).symm

/-- Coercion of {name}`symmBilinEquivSelfAdjoint` is {name}`bilinFormToEnd`. -/
@[simp] theorem coe_symmBilinEquivSelfAdjoint (B : BilinForm.symmSubmodule ℝ E) :
    (symmBilinEquivSelfAdjoint B : Module.End ℝ E) = bilinFormToEnd B.val :=
  (rfl)

/-- Coercion of {lean}`(symmBilinEquivSelfAdjoint (E := E)).symm` is
{lean}`(bilinFormToEnd (E := E)).symm`. -/
@[simp] theorem coe_symmBilinEquivSelfAdjoint_symm
    (T : selfAdjoint.submodule ℝ (Module.End ℝ E)) :
    (symmBilinEquivSelfAdjoint.symm T : BilinForm ℝ E) = bilinFormToEnd.symm T.val :=
  (rfl)

end TauCeti

namespace ContinuousLinearMap

open TauCeti

/-- If {lean}`g` is the inner product, raising the first index of {lean}`B` with {lean}`g` is metric
index raising {name}`TauCeti.bilinFormToEnd` of {lean}`B`. -/
theorem toLinearMap_inverse_comp_eq_bilinFormToEnd (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hg : ∀ v w, g v w = ⟪v, w⟫) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ((g.inverse ∘L B : E →L[ℝ] E) : E →ₗ[ℝ] E) = bilinFormToEnd B.toBilinForm := by
  have hinv : g.IsInvertible :=
    InnerProductSpace.isInvertible_of_apply_apply_eq_mul_inner (c := 1) one_ne_zero
      (by simpa only [one_mul] using hg)
  rw [← LinearMap.bilinFormToEnd_innerₗ_comp ((g.inverse ∘L B : E →L[ℝ] E) : E →ₗ[ℝ] E)]
  refine congrArg bilinFormToEnd (LinearMap.ext₂ fun v w ↦ ?_)
  rw [LinearMap.comp_apply, coe_coe, comp_apply, innerₗ_apply_apply, ← hg, toBilinForm_apply]
  exact congrArg (fun φ ↦ φ w) (hinv.self_apply_inverse (B v))

end ContinuousLinearMap

namespace LinearIsometryEquiv

open TauCeti

/-- Metric index raising is equivariant under linear isometric equivalences. -/
theorem comp_bilinFormToEnd_compl₁₂ {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (e : F ≃ₗᵢ[ℝ] E) (B : BilinForm ℝ E) :
    e.toLinearIsometry.toLinearMap ∘ₗ bilinFormToEnd
        (B.compl₁₂ e.toLinearIsometry.toLinearMap e.toLinearIsometry.toLinearMap) =
      bilinFormToEnd B ∘ₗ e.toLinearIsometry.toLinearMap := by
  have he : e.toLinearIsometry.toLinearMap = e.toLinearMap := LinearMap.ext fun _ ↦ by simp
  rw [B.bilinFormToEnd_compl₁₂, he, e.adjoint_toLinearMap_eq_symm, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc]
  ext; simp

/-- Pointwise equivariance of {name}`bilinFormToEnd` under a linear isometric equivalence {lean}`e`
relating {lean}`B₁` and {lean}`B₂` by {lean}`∀ u v, B₁ u v = B₂ (e u) (e v)`. -/
theorem comp_bilinFormToEnd_of_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (e : F ≃ₗᵢ[ℝ] E) {B₁ : BilinForm ℝ F}
    {B₂ : BilinForm ℝ E} (h : ∀ u v, B₁ u v = B₂ (e u) (e v)) :
    e.toLinearIsometry.toLinearMap ∘ₗ bilinFormToEnd B₁ =
      bilinFormToEnd B₂ ∘ₗ e.toLinearIsometry.toLinearMap := by
  obtain rfl : B₁ = B₂.compl₁₂ e.toLinearIsometry.toLinearMap e.toLinearIsometry.toLinearMap :=
    LinearMap.ext₂ fun u v ↦ by simpa using h u v
  exact e.comp_bilinFormToEnd_compl₁₂ B₂

end LinearIsometryEquiv
