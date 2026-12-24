/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Complexification
public import TauCeti.Analysis.Fredholm.Involution
public import TauCeti.Analysis.Sobolev.BesselPotential.Conjugation
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Section
public import TauCeti.Geometry.Manifold.VectorBundle.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
public import TauCeti.LinearAlgebra.Eigenspace.ContinuousLinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation on the Sobolev spaces of a complexified real vector bundle

Let $`E \to M` be a smooth real vector bundle with model fibre $`F` over a manifold modelled on
$`\mathbb{R}^n`, and $`\mathbb{C} \otimes E` its complexification, with model fibre
{forward_lean}`TauCeti.Complexification F`. Fibrewise conjugation
$`z \otimes v \mapsto \operatorname{conj}(z) \otimes v` acts on the smooth sections of
$`\mathbb{C} \otimes E` ({name}`ContMDiffSection.conjEquiv`), and the real sections of $`E` are its
fixed points. This file extends it to the Sobolev spaces $`H^s(M; \mathbb{C} \otimes E)` of
{name}`TauCeti.sectionChartSobolevSpace`, for chart data whose trivializations are complexifications
({name}`Bundle.Trivialization.complexification`) of trivializations $`t_i` of $`E` and whose basis
$`(b_k)` of the model fibre is real, $`\operatorname{conj}(b_k) = b_k`.

* *Coordinates.* In such data the frame coefficients of the conjugate of a section are the
  conjugates of its frame coefficients
  ({name}`Bundle.Trivialization.continuousLinearMapAt_complexification_tmulConj`,
  {name}`Module.Basis.repr_conj_apply`), so the chart readings of $`\operatorname{conj}(u)` are the
  componentwise conjugates of those of $`u` ({forward}`TauCeti.sectionChartReading_conjEquiv`), by
  the conjugation of the Bessel-potential spaces ({name}`BesselPotentialSpace.conjPostcomp`).
* *Conjugation on $`H^s(M; \mathbb{C} \otimes E)`.* Componentwise conjugation of
  $`\bigoplus_{i,k} H^s(\mathbb{R}^n)` therefore preserves the closure of the chart readings, and
  restricts to a real-linear involution {forward}`TauCeti.sectionChartSobolevConj` of
  $`H^s(M; \mathbb{C} \otimes E)` which extends the conjugation of smooth sections
  ({forward}`TauCeti.sectionChartSobolevConj_toSectionChartSobolevSpace`,
  {forward}`TauCeti.sectionChartSobolevConj_involutive`) and is conjugate-linear over $`\mathbb{C}`
  ({forward}`TauCeti.sectionChartSobolevConj_smul`).
* *Operators.* The extension of an operator commuting with conjugation on smooth sections, such as
  the complexification of a real operator ({name}`ContMDiffSection.complexifyLinearMap_conjEquiv`),
  commutes with these involutions
  ({forward}`TauCeti.sectionChartSobolevExtension_comp_sectionChartSobolevConj`).
* *Real Sobolev spaces.* The fixed points of the involution form the real Sobolev space
  {forward}`TauCeti.sectionChartRealSobolevSpace`, a closed real subspace of
  $`H^s(M; \mathbb{C} \otimes E)` ({name}`ContinuousLinearMap.isClosed_eigenspace`), complete by
  {name}`ContinuousLinearMap.completeSpace_eigenspace`, containing the real smooth sections
  $`1 \otimes u` (in the namespace TauCeti:
  {forward (full := TauCeti.toSectionChartSobolevSpace_oneTmulLinearMap_mem_sectionChartRealSobolevSpace)}`toSectionChartSobolevSpace_oneTmulLinearMap_mem_sectionChartRealSobolevSpace`).
  They form a dense subspace ({forward}`TauCeti.toSectionChartRealSobolevSpace`,
  {forward}`TauCeti.denseRange_toSectionChartRealSobolevSpace`): the projection
  $`x \mapsto (x + \operatorname{conj}(x)) / 2` onto the fixed points
  ({name}`ContinuousLinearMap.equivEigenspaceProd`) is continuous and carries the dense smooth
  sections of $`\mathbb{C} \otimes E` to the real parts of those sections. Conversely, a smooth
  section of $`\mathbb{C} \otimes E` lying in the real Sobolev space is real
  ({forward}`TauCeti.exists_oneTmulLinearMap_eq_and_toSectionChartRealSobolevSpace_eq`). A real
  operator $`D` acts on it by the restriction {forward}`TauCeti.sectionChartRealSobolevExtension` of
  the extension of its complexification. When that extension is Fredholm, as for an elliptic $`D` on
  a compact manifold, so is the restriction
  ({forward}`TauCeti.isFredholm_sectionChartRealSobolevExtension`): this is the realization of a
  real elliptic operator as a real Fredholm operator between real Sobolev spaces, on which
  orientations of real determinant lines are defined and transported.
* *The Sobolev scale.* For $`r \le s` the inclusion
  $`H^s(M; \mathbb{C} \otimes E) \subseteq H^r(M; \mathbb{C} \otimes E)` commutes with conjugation
  ({forward}`TauCeti.sectionChartSobolevInclusion_comp_sectionChartSobolevConj`), so it restricts to
  an inclusion of real Sobolev spaces $`H^s(M; E) \subseteq H^r(M; E)`
  ({forward}`TauCeti.sectionChartRealSobolevInclusion`). It fixes the smooth real sections, is
  injective and has dense range
  ({forward}`TauCeti.sectionChartRealSobolevInclusion_toSectionChartRealSobolevSpace`,
  {forward}`TauCeti.sectionChartRealSobolevInclusion_injective`,
  {forward}`TauCeti.denseRange_sectionChartRealSobolevInclusion`): these are the maps of the
  regularity squares that compare realizations of one operator at two Sobolev orders.

Real Fredholm operators between these real Sobolev spaces are the input for transporting
orientations of real determinant lines along continuous paths of Fredholm operators
({name (scope := "TauCeti.Analysis.Fredholm.DeterminantLine.Transport")}`TauCeti.detLineOrientationTransport`).

## Main definitions

* {forward}`TauCeti.sectionChartPiConj`: componentwise conjugation of
  $`\bigoplus_{i,k} H^s(\mathbb{R}^n)`.
* {forward}`TauCeti.sectionChartSobolevConj`: conjugation on $`H^s(M; \mathbb{C} \otimes E)`.
* {forward}`TauCeti.sectionChartRealSobolevSpace`: its fixed points, the real Sobolev space.
* {forward}`TauCeti.toSectionChartRealSobolevSpace`: a smooth real section in the real Sobolev
  space.
* {forward}`TauCeti.sectionChartRealSobolevInclusion`: the inclusion
  $`H^s(M; E) \subseteq H^r(M; E)`, $`r \le s`.
* {forward}`TauCeti.sectionChartRealSobolevExtension`: a real operator acting on the real Sobolev
  spaces.

## Main results

* {forward}`TauCeti.sectionChartSobolevConj_toSectionChartSobolevSpace`: on smooth sections, the
  involution is fibrewise conjugation.
* {forward}`TauCeti.sectionChartSobolevExtension_comp_sectionChartSobolevConj`: extensions of
  operators commuting with conjugation commute with the involutions.
* {forward}`TauCeti.denseRange_toSectionChartRealSobolevSpace`: smooth real sections are dense in
  the real Sobolev space.
* {forward}`TauCeti.isFredholm_sectionChartRealSobolevExtension`: the real realization of an
  operator with Fredholm complexified extension is Fredholm.
-/

public section

noncomputable section

open Bundle Set TauCeti OpenPartialHomeomorph ContMDiffSection
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ComplexConjugate
  TensorProduct

namespace TauCeti

/-! ### Conjugation of the chart readings -/

variable {n : ℕ} {ι κ : Type*}

variable (n ι κ) in
/-- *Componentwise conjugation* of the Hilbert sum $`\bigoplus_{i,k} H^s(\mathbb{R}^n)` in which the
chart readings of sections live, as a continuous real-linear map. -/
def sectionChartPiConj (s : ℝ) :
    PiLp 2 (fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) →L[ℝ]
      PiLp 2 (fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) :=
  PiLp.piMap 2 fun _ ↦
    ((BesselPotentialSpace.conjPostcomp (CoordinateSpace n) s 2
        (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap :
      H^{s}(CoordinateSpace n) →+ H^{s}(CoordinateSpace n)).toRealLinearMap
        (BesselPotentialSpace.conjPostcomp (CoordinateSpace n) s 2
          (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap).continuous)

@[simp]
theorem sectionChartPiConj_apply (s : ℝ) (x : PiLp 2 (fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)))
    (ik : ι × κ) :
    sectionChartPiConj n ι κ s x ik =
      BesselPotentialSpace.conjPostcomp (CoordinateSpace n) s 2
        (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap (x ik) := by
  simp [sectionChartPiConj]

@[simp]
theorem sectionChartPiConj_sectionChartPiConj (s : ℝ)
    (x : PiLp 2 (fun _ : ι × κ ↦ H^{s}(CoordinateSpace n))) :
    sectionChartPiConj n ι κ s (sectionChartPiConj n ι κ s x) = x := by
  ext1 ik
  have h : ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap).comp
      (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap = ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp
  rw [sectionChartPiConj_apply, sectionChartPiConj_apply,
    BesselPotentialSpace.conjPostcomp_conjPostcomp, h, BesselPotentialSpace.postcomp_id,
    ContinuousLinearMap.id_apply]

/-- Componentwise conjugation is conjugate-linear over $`\mathbb{C}`. -/
@[simp]
theorem sectionChartPiConj_smul (s : ℝ) (c : ℂ)
    (x : PiLp 2 (fun _ : ι × κ ↦ H^{s}(CoordinateSpace n))) :
    sectionChartPiConj n ι κ s (c • x) = conj c • sectionChartPiConj n ι κ s x := by
  ext1 ik
  simp

variable [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization F (π F E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).complexification.baseSet)
  (b : Module.Basis κ ℂ (Complexification F))

local notation "Γℂ" =>
  Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯

/-- *The chart readings of a conjugate section are the conjugate readings.* In chart data whose
trivializations are complexifications and whose basis is real, each reading
$`\psi_i \cdot (\rho_i(b_k)\cdot(t_i(u)) \circ e_i^{-1})` of $`\operatorname{conj}(u)` is the
complex conjugate of that of {lean}`u`. -/
theorem sectionChartReading_conjEquiv (hb : ∀ k, Complexification.conj F (b k) = b k)
    (s : ℝ) (u : Γℂ) :
    sectionChartReading he ψ (fun i ↦ (t i).complexification) ρ hρ b s
        (conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E u) =
      sectionChartPiConj n ι κ s
        (sectionChartReading he ψ (fun i ↦ (t i).complexification) ρ hρ b s u) := by
  ext1 ik
  rw [sectionChartPiConj_apply, sectionChartReading_apply, sectionChartReading_apply,
    ← SchwartzMap.toBesselPotentialSpaceCLM_conjPostcompCLM]
  congr 1
  ext y
  simp [Module.Basis.repr_conj_apply hb]

variable [Fintype ι] [Fintype κ]

/-- Componentwise conjugation preserves the Sobolev space $`H^s(M; \mathbb{C} \otimes E)`, the
closure of the chart readings of smooth sections, since it maps the readings of $`u` to those of
$`\operatorname{conj}(u)`. -/
theorem sectionChartPiConj_mem_sectionChartSobolevSpace
    (hb : ∀ k, Complexification.conj F (b k) = b k) {s : ℝ}
    {x : PiLp 2 (fun _ : ι × κ ↦ H^{s}(CoordinateSpace n))}
    (hx : x ∈ sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) :
    sectionChartPiConj n ι κ s x ∈
      sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s := by
  refine LinearMap.mem_of_mem_rangeClosure_of_forall _
    ((LinearMap.isClosed_rangeClosure _).preimage (sectionChartPiConj n ι κ s).continuous)
    (fun u ↦ ?_) hx
  rw [Set.mem_preimage, ← sectionChartReading_conjEquiv he ψ t ρ hρ b hb]
  exact LinearMap.apply_mem_rangeClosure _ _

/-- *Conjugation on $`H^s(M; \mathbb{C} \otimes E)`*: componentwise conjugation of the chart
readings, restricted to the Sobolev space of chart data whose trivializations are complexifications
and whose basis is real. It extends fibrewise conjugation of smooth sections
({forward}`TauCeti.sectionChartSobolevConj_toSectionChartSobolevSpace`) and is an involution
({forward}`TauCeti.sectionChartSobolevConj_involutive`). -/
def sectionChartSobolevConj (hb : ∀ k, Complexification.conj F (b k) = b k) (s : ℝ) :
    sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s →L[ℝ]
      sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s :=
  (sectionChartPiConj n ι κ s).restrict
    (p := Submodule.restrictScalars ℝ
      (sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s))
    (q := Submodule.restrictScalars ℝ
      (sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s))
    fun _ hx ↦ sectionChartPiConj_mem_sectionChartSobolevSpace he ψ t ρ hρ b hb hx

@[simp]
theorem coe_sectionChartSobolevConj_apply (hb : ∀ k, Complexification.conj F (b k) = b k)
    (s : ℝ) (x : sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) :
    (sectionChartSobolevConj he ψ t ρ hρ b hb s x).val = sectionChartPiConj n ι κ s x.val :=
  ContinuousLinearMap.coe_restrict_apply _ _

/-- On smooth sections, conjugation on $`H^s(M; \mathbb{C} \otimes E)` is fibrewise conjugation. -/
@[simp]
theorem sectionChartSobolevConj_toSectionChartSobolevSpace
    (hb : ∀ k, Complexification.conj F (b k) = b k) (s : ℝ) (u : Γℂ) :
    sectionChartSobolevConj he ψ t ρ hρ b hb s
        (toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s u) =
      toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s
        (conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E u) :=
  Subtype.ext <| by
    rw [coe_sectionChartSobolevConj_apply, LinearMap.coe_toRangeClosure,
      LinearMap.coe_toRangeClosure, sectionChartReading_conjEquiv he ψ t ρ hρ b hb]

@[simp]
theorem sectionChartSobolevConj_sectionChartSobolevConj
    (hb : ∀ k, Complexification.conj F (b k) = b k) (s : ℝ)
    (x : sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) :
    sectionChartSobolevConj he ψ t ρ hρ b hb s (sectionChartSobolevConj he ψ t ρ hρ b hb s x) = x :=
  Subtype.ext (sectionChartPiConj_sectionChartPiConj s x.val)

/-- Conjugation on $`H^s(M; \mathbb{C} \otimes E)` is conjugate-linear for the complex structure of
the complex subspace $`H^s(M; \mathbb{C} \otimes E)`. -/
@[simp]
theorem sectionChartSobolevConj_smul (hb : ∀ k, Complexification.conj F (b k) = b k) (s : ℝ)
    (c : ℂ) (x : sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) :
    sectionChartSobolevConj he ψ t ρ hρ b hb s (c • x) =
      conj c • sectionChartSobolevConj he ψ t ρ hρ b hb s x :=
  Subtype.ext <| by
    rw [coe_sectionChartSobolevConj_apply, Submodule.coe_smul, Submodule.coe_smul,
      coe_sectionChartSobolevConj_apply, sectionChartPiConj_smul]

/-- Conjugation on $`H^s(M; \mathbb{C} \otimes E)` is an involution. -/
theorem sectionChartSobolevConj_involutive (hb : ∀ k, Complexification.conj F (b k) = b k)
    (s : ℝ) : Function.Involutive (sectionChartSobolevConj he ψ t ρ hρ b hb s) :=
  sectionChartSobolevConj_sectionChartSobolevConj he ψ t ρ hρ b hb s

/-! ### Real Sobolev spaces -/

/-- The *real Sobolev space* $`H^s(M; E)` of a real vector bundle {lean}`E`: the fixed points of
conjugation on the Sobolev space $`H^s(M; \mathbb{C} \otimes E)` of its complexification, a closed
real subspace ({name}`Module.End.eigenspace` for the eigenvalue $`1`). It contains the real smooth
sections $`1 \otimes u`
({forward}`TauCeti.toSectionChartSobolevSpace_oneTmulLinearMap_mem_sectionChartRealSobolevSpace`).
-/
abbrev sectionChartRealSobolevSpace (hb : ∀ k, Complexification.conj F (b k) = b k) (s : ℝ) :
    Submodule ℝ (sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) :=
  Module.End.eigenspace (sectionChartSobolevConj he ψ t ρ hρ b hb s : Module.End ℝ _) 1

theorem mem_sectionChartRealSobolevSpace_iff (hb : ∀ k, Complexification.conj F (b k) = b k)
    {s : ℝ} {x : sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s} :
    x ∈ sectionChartRealSobolevSpace he ψ t ρ hρ b hb s ↔
      sectionChartSobolevConj he ψ t ρ hρ b hb s x = x := by
  simp

/-- The real smooth sections $`1 \otimes u` of $`\mathbb{C} \otimes E` lie in the real Sobolev
space. -/
theorem toSectionChartSobolevSpace_oneTmulLinearMap_mem_sectionChartRealSobolevSpace
    (hb : ∀ k, Complexification.conj F (b k) = b k) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯) :
    toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s
        (oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E u) ∈
      sectionChartRealSobolevSpace he ψ t ρ hρ b hb s := by
  rw [mem_sectionChartRealSobolevSpace_iff, sectionChartSobolevConj_toSectionChartSobolevSpace]
  congr 1
  ext x
  simp

/-- *A smooth real section in the real Sobolev space*: the smooth section $`1 \otimes u` of
$`\mathbb{C} \otimes E`, an element of $`H^s(M; \mathbb{C} \otimes E)` fixed by conjugation, that is
an element of the real Sobolev space $`H^s(M; E)` ({name}`TauCeti.sectionChartRealSobolevSpace`). -/
def toSectionChartRealSobolevSpace (hb : ∀ k, Complexification.conj F (b k) = b k) (s : ℝ) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] sectionChartRealSobolevSpace he ψ t ρ hρ b hb s :=
  LinearMap.codRestrict _
    ((toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s).restrictScalars
      ℝ ∘ₗ oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E)
    (toSectionChartSobolevSpace_oneTmulLinearMap_mem_sectionChartRealSobolevSpace he ψ t ρ hρ b hb
      s)

@[simp]
theorem coe_toSectionChartRealSobolevSpace_apply (hb : ∀ k, Complexification.conj F (b k) = b k)
    (s : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯) :
    (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u :
        sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) =
      toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s
        (oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E u) :=
  (rfl)

/-- The inclusion of smooth real sections into the real Sobolev space is injective: the inclusion of
smooth sections of $`\mathbb{C} \otimes E` is injective, and $`1 \otimes u` determines $`u` as its
real part. -/
theorem toSectionChartRealSobolevSpace_injective [T2Space M]
    (hb : ∀ k, Complexification.conj F (b k) = b k)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    Function.Injective (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s) := by
  intro u v huv
  have h := toSectionChartSobolevSpace_injective he ψ (fun i ↦ (t i).complexification) ρ hρ b hψ
    hρψ s (congrArg Subtype.val huv)
  simpa using congrArg (realPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E) h

/-- *Smooth sections of $`\mathbb{C} \otimes E` in the real Sobolev space are real.* If the smooth
section {lean}`σ` of $`\mathbb{C} \otimes E`, as an element of $`H^s(M; \mathbb{C} \otimes E)`, is
an element {lean}`x` of the real Sobolev space, then it is $`1 \otimes u` for a smooth section $`u`
of {lean}`E` (its real part), and {lean}`x` is the inclusion of $`u`. -/
theorem exists_oneTmulLinearMap_eq_and_toSectionChartRealSobolevSpace_eq [T2Space M]
    (hb : ∀ k, Complexification.conj F (b k) = b k)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s : ℝ}
    {x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s}
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯}
    (hσ : toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s σ = x) :
    ∃ u, oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E u = σ ∧
      toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u = x := by
  -- Conjugation commutes with the inclusion and fixes `x`, so `conj σ = σ`.
  have hconj : conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E σ = σ := by
    refine toSectionChartSobolevSpace_injective he ψ (fun i ↦ (t i).complexification) ρ hρ b hψ
      hρψ s ?_
    rw [← sectionChartSobolevConj_toSectionChartSobolevSpace he ψ t ρ hρ b hb, hσ]
    exact (mem_sectionChartRealSobolevSpace_iff he ψ t ρ hρ b hb).1 x.property
  have hre := oneTmulLinearMap_realPartLinearMap_of_conjEquiv_eq hconj
  exact ⟨_, hre, Subtype.ext (by rw [coe_toSectionChartRealSobolevSpace_apply, hre, hσ])⟩

/-- *Smooth real sections are dense in the real Sobolev space* $`H^s(M; E)`: the projection
$`x \mapsto (x + \operatorname{conj}(x)) / 2` of $`H^s(M; \mathbb{C} \otimes E)` onto its
$`1`-eigenspace for conjugation ({name}`ContinuousLinearMap.equivEigenspaceProd`) is continuous and
onto $`H^s(M; E)`, and it maps the dense smooth sections of $`\mathbb{C} \otimes E` to the
inclusions of their real parts. -/
theorem denseRange_toSectionChartRealSobolevSpace
    (hb : ∀ k, Complexification.conj F (b k) = b k) (s : ℝ) :
    DenseRange (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s) := by
  set σ := sectionChartSobolevConj he ψ t ρ hρ b hb s
  have hσ := sectionChartSobolevConj_involutive he ψ t ρ hρ b hb s
  set P := ContinuousLinearMap.fst ℝ _ _ ∘L
    (ContinuousLinearMap.equivEigenspaceProd σ hσ).toContinuousLinearMap
  have hP (x) : (P x : sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) =
      (2⁻¹ : ℝ) • (x + σ x) :=
    ContinuousLinearMap.coe_equivEigenspaceProd_fst σ hσ x
  -- `P` fixes the real Sobolev space, so it is onto.
  have hsurj : Function.Surjective P := fun x ↦
    ⟨x, Subtype.ext <| by
      rw [hP, (mem_sectionChartRealSobolevSpace_iff he ψ t ρ hρ b hb).1 x.property]
      module⟩
  refine (hsurj.denseRange.comp
    (denseRange_toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s)
    P.continuous).mono ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨realPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E u, Subtype.ext ?_⟩
  -- `u + conj u = 1 ⊗ re u + 1 ⊗ re u`, as the real and imaginary parts show.
  have h : u + conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E u =
      oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E
        (realPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E u +
          realPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E u) := by
    apply (ContMDiffSection.complexificationEquivProd 𝓘(ℝ, CoordinateSpace n) F ∞ E).injective
    simp only [map_add, ContMDiffSection.complexificationEquivProd_apply,
      realPartLinearMap_conjEquiv, imaginaryPartLinearMap_conjEquiv,
      realPartLinearMap_oneTmulLinearMap, imaginaryPartLinearMap_oneTmulLinearMap, Prod.mk_add_mk,
      add_neg_cancel, add_zero]
  rw [Function.comp_apply, hP, coe_toSectionChartRealSobolevSpace_apply,
    sectionChartSobolevConj_toSectionChartSobolevSpace, ← map_add, h, map_add, map_add]
  module

/-! ### Inclusions between real Sobolev spaces -/

section Inclusion

variable {r s : ℝ}

/-- *The inclusions commute with conjugation.* For $`r \le s`, the inclusion
$`H^s(M; \mathbb{C} \otimes E) \subseteq H^r(M; \mathbb{C} \otimes E)` commutes with conjugation,
since both composites are continuous and agree on the dense smooth sections. -/
theorem sectionChartSobolevInclusion_comp_sectionChartSobolevConj
    (hb : ∀ k, Complexification.conj F (b k) = b k) (h : r ≤ s) :
    ((sectionChartSobolevInclusion he ψ (fun i ↦ (t i).complexification) ρ hρ b h).restrictScalars
        ℝ).comp (sectionChartSobolevConj he ψ t ρ hρ b hb s) =
      (sectionChartSobolevConj he ψ t ρ hρ b hb r).comp
        ((sectionChartSobolevInclusion he ψ (fun i ↦ (t i).complexification) ρ hρ b
          h).restrictScalars ℝ) := by
  ext1 x
  refine (LinearMap.denseRange_toRangeClosure _).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars']
  rw [← toSectionChartSobolevSpace, sectionChartSobolevConj_toSectionChartSobolevSpace,
    LinearMap.rangeClosureMap_toRangeClosure, LinearMap.rangeClosureMap_toRangeClosure,
    ← toSectionChartSobolevSpace, sectionChartSobolevConj_toSectionChartSobolevSpace]

/-- *The inclusion of real Sobolev spaces* $`H^s(M; E) \subseteq H^r(M; E)` for $`r \le s`: the
restriction of the inclusion $`H^s(M; \mathbb{C} \otimes E) \subseteq H^r(M; \mathbb{C} \otimes E)`
to the fixed points of conjugation. -/
def sectionChartRealSobolevInclusion (hb : ∀ k, Complexification.conj F (b k) = b k)
    (h : r ≤ s) :
    sectionChartRealSobolevSpace he ψ t ρ hρ b hb s →L[ℝ]
      sectionChartRealSobolevSpace he ψ t ρ hρ b hb r :=
  ((sectionChartSobolevInclusion he ψ (fun i ↦ (t i).complexification) ρ hρ b h).restrictScalars
    ℝ).restrictEigenspace (sectionChartSobolevInclusion_comp_sectionChartSobolevConj he ψ t ρ hρ b
      hb h) 1

@[simp]
theorem coe_sectionChartRealSobolevInclusion_apply
    (hb : ∀ k, Complexification.conj F (b k) = b k) (h : r ≤ s)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    (sectionChartRealSobolevInclusion he ψ t ρ hρ b hb h x :
        sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b r) =
      sectionChartSobolevInclusion he ψ (fun i ↦ (t i).complexification) ρ hρ b h x :=
  ContinuousLinearMap.coe_restrictEigenspace_apply _ _ _ x

/-- The inclusion $`H^s(M; E) \subseteq H^s(M; E)` of real Sobolev spaces is the identity. -/
@[simp]
theorem sectionChartRealSobolevInclusion_self (hb : ∀ k, Complexification.conj F (b k) = b k) :
    sectionChartRealSobolevInclusion he ψ t ρ hρ b hb (le_refl s) = 1 :=
  ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by simp

/-- The inclusion of real Sobolev spaces fixes the smooth real sections. -/
@[simp]
theorem sectionChartRealSobolevInclusion_toSectionChartRealSobolevSpace
    (hb : ∀ k, Complexification.conj F (b k) = b k) (h : r ≤ s)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯) :
    sectionChartRealSobolevInclusion he ψ t ρ hρ b hb h
        (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u) =
      toSectionChartRealSobolevSpace he ψ t ρ hρ b hb r u :=
  Subtype.ext <| by
    rw [coe_sectionChartRealSobolevInclusion_apply, coe_toSectionChartRealSobolevSpace_apply,
      coe_toSectionChartRealSobolevSpace_apply, LinearMap.rangeClosureMap_toRangeClosure]

/-- The inclusion of real Sobolev spaces is injective. -/
theorem sectionChartRealSobolevInclusion_injective
    (hb : ∀ k, Complexification.conj F (b k) = b k) (h : r ≤ s) :
    Function.Injective (sectionChartRealSobolevInclusion he ψ t ρ hρ b hb h) := fun x y hxy ↦
  Subtype.ext <| sectionChartSobolevInclusion_injective he ψ (fun i ↦ (t i).complexification) ρ hρ
    b h <| by simpa using congrArg Subtype.val hxy

/-- The inclusion of real Sobolev spaces has dense range, since its range contains the smooth real
sections. -/
theorem denseRange_sectionChartRealSobolevInclusion
    (hb : ∀ k, Complexification.conj F (b k) = b k) (h : r ≤ s) :
    DenseRange (sectionChartRealSobolevInclusion he ψ t ρ hρ b hb h) :=
  (denseRange_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb r).mono <| by
    rintro _ ⟨u, rfl⟩
    exact ⟨_, sectionChartRealSobolevInclusion_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb h u⟩

/-- The inclusions of real Sobolev spaces $`H^s(M; E) \subseteq H^r(M; E) \subseteq H^q(M; E)`
compose to the inclusion $`H^s(M; E) \subseteq H^q(M; E)`. -/
@[simp]
theorem sectionChartRealSobolevInclusion_comp_sectionChartRealSobolevInclusion {q : ℝ}
    (hb : ∀ k, Complexification.conj F (b k) = b k) (h₁ : r ≤ s) (h₂ : q ≤ r) :
    sectionChartRealSobolevInclusion he ψ t ρ hρ b hb h₂ ∘L
        sectionChartRealSobolevInclusion he ψ t ρ hρ b hb h₁ =
      sectionChartRealSobolevInclusion he ψ t ρ hρ b hb (h₂.trans h₁) :=
  ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by simp

/-- The inclusions of real Sobolev spaces $`H^s(M; E) \subseteq H^r(M; E) \subseteq H^q(M; E)`,
applied in turn to {lean}`x`, give the inclusion $`H^s(M; E) \subseteq H^q(M; E)` applied to
{lean}`x`. -/
@[simp]
theorem sectionChartRealSobolevInclusion_sectionChartRealSobolevInclusion_apply {q : ℝ}
    (hb : ∀ k, Complexification.conj F (b k) = b k) (h₁ : r ≤ s) (h₂ : q ≤ r)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    sectionChartRealSobolevInclusion he ψ t ρ hρ b hb h₂
        (sectionChartRealSobolevInclusion he ψ t ρ hρ b hb h₁ x) =
      sectionChartRealSobolevInclusion he ψ t ρ hρ b hb (h₂.trans h₁) x :=
  Subtype.ext <| by simp

end Inclusion

/-! ### Operators commuting with conjugation -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {E' : M → Type*} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
  [TopologicalSpace (TotalSpace G E')] [∀ x, TopologicalSpace (E' x)] [FiberBundle G E']
  [VectorBundle ℝ G E'] [ContMDiffVectorBundle ∞ G E' 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E' x)] [∀ x, IsComplexificationTopology (E' x)]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization G (π G E')) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).complexification.baseSet)
  (b' : Module.Basis κ' ℂ (Complexification G))
  (hb : ∀ k, Complexification.conj F (b k) = b k)
  (hb' : ∀ k, Complexification.conj G (b' k) = b' k)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification G, fun x ↦ ℂ ⊗[ℝ] E' x⟯}
  {s q : ℝ}

/-- *Extensions commute with conjugation.* If {lean}`P` commutes with fibrewise conjugation on
smooth sections, as the complexification of a real operator does
({name}`ContMDiffSection.complexifyLinearMap_conjEquiv`), and its extension
$`H^s(M; \mathbb{C} \otimes E) \to H^q(M; \mathbb{C} \otimes E')` agrees with {lean}`P` on smooth
sections, then the extension commutes with conjugation. -/
theorem sectionChartSobolevExtension_comp_sectionChartSobolevConj
    (hP : ∀ u, P (conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E u) =
      conjEquiv 𝓘(ℝ, CoordinateSpace n) G ∞ E' (P u))
    (hPext : ∀ u, sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q
          (toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s u) =
        toSectionChartSobolevSpace he' φ (fun j ↦ (t' j).complexification) χ hχ b' q (P u)) :
    ((sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q).restrictScalars ℝ).comp
        (sectionChartSobolevConj he ψ t ρ hρ b hb s) =
      (sectionChartSobolevConj he' φ t' χ hχ b' hb' q).comp
        ((sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
          he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q).restrictScalars ℝ) := by
  ext1 x
  refine (LinearMap.denseRange_toRangeClosure _).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars']
  rw [← toSectionChartSobolevSpace, sectionChartSobolevConj_toSectionChartSobolevSpace, hPext, hP,
    hPext, sectionChartSobolevConj_toSectionChartSobolevSpace]

/-- The *real realization* $`H^s(M; E) \to H^q(M; E')` of an operator {lean}`P` between the smooth
sections of complexified bundles which commutes with conjugation, such as the complexification of a
real operator $`D : \Gamma(E) \to \Gamma(E')`: the restriction of its extension to the real Sobolev
spaces. -/
def sectionChartRealSobolevExtension
    (hP : ∀ u, P (conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E u) =
      conjEquiv 𝓘(ℝ, CoordinateSpace n) G ∞ E' (P u))
    (hPext : ∀ u, sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q
          (toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s u) =
        toSectionChartSobolevSpace he' φ (fun j ↦ (t' j).complexification) χ hχ b' q (P u)) :
    sectionChartRealSobolevSpace he ψ t ρ hρ b hb s →L[ℝ]
      sectionChartRealSobolevSpace he' φ t' χ hχ b' hb' q :=
  ((sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
    he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q).restrictScalars ℝ).restrictEigenspace
      (sectionChartSobolevExtension_comp_sectionChartSobolevConj he ψ t ρ hρ b he' φ t' χ hχ b' hb
        hb' hP hPext) 1

@[simp]
theorem coe_sectionChartRealSobolevExtension_apply
    (hP : ∀ u, P (conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E u) =
      conjEquiv 𝓘(ℝ, CoordinateSpace n) G ∞ E' (P u))
    (hPext : ∀ u, sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q
          (toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s u) =
        toSectionChartSobolevSpace he' φ (fun j ↦ (t' j).complexification) χ hχ b' q (P u))
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb' hP hPext x :
        sectionChartSobolevSpace he' φ (fun j ↦ (t' j).complexification) χ hχ b' q) =
      sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q x :=
  ContinuousLinearMap.coe_restrictEigenspace_apply _ _ _ x

/-- *The real realization of a Fredholm operator is Fredholm.* If the extension of {lean}`P` to
$`H^s(M; \mathbb{C} \otimes E) \to H^q(M; \mathbb{C} \otimes E')` is Fredholm, as for an elliptic
operator on a compact manifold
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm")}`TauCeti.IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension`),
so is its restriction to the real Sobolev spaces. -/
theorem isFredholm_sectionChartRealSobolevExtension
    (hP : ∀ u, P (conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E u) =
      conjEquiv 𝓘(ℝ, CoordinateSpace n) G ∞ E' (P u))
    (hPext : ∀ u, sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q
          (toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s u) =
        toSectionChartSobolevSpace he' φ (fun j ↦ (t' j).complexification) χ hχ b' q (P u))
    (hF : (sectionChartSobolevExtension he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he' φ (fun j ↦ (t' j).complexification) χ hχ b' P s q).IsFredholm) :
    (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb' hP hPext).IsFredholm :=
  (ContinuousLinearMap.isFredholm_restrictScalars_real_iff.2 hF).restrictEigenspace_one
    (sectionChartSobolevConj_involutive he ψ t ρ hρ b hb s)
    (sectionChartSobolevConj_involutive he' φ t' χ hχ b' hb' q) _

end TauCeti
