/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.Orientation.DisjointZeros
import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Additivity of the first Chern class from sections with disjoint zero sets

Let $`L_1`, $`L_2` and $`L_3` be complex line bundles over a base $`B`, with continuous sections
$`s_1`, $`s_2` and $`s_3`. Suppose that the zeros of $`s_1` and $`s_2` lie in disjoint closed sets
$`Z_1` and $`Z_2`, and that off $`Z_2` complex-linear isomorphisms $`L_1 \simeq L_3` carry $`s_1` to
$`s_3`, and off $`Z_1` complex-linear isomorphisms $`L_2 \simeq L_3` carry $`s_2` to $`s_3`. Then

$`c_1(L_3) = c_1(L_1) + c_1(L_2)`

({forward}`TauCeti.lineFirstChernClass_eq_add_of_disjoint`), and more generally
$`e(E_3) = e(E_1) + e(E_2)` for the Euler classes of complex vector bundles of any common rank
({forward}`TauCeti.complexEulerClass_eq_add_of_disjoint`).

For $`L_3 = L_1 \otimes L_2` and $`s_3 = s_1 \otimes s_2` the isomorphisms are
$`v \mapsto v \otimes s_2(b)` off $`Z_2` and $`w \mapsto s_1(b) \otimes w` off $`Z_1`, so this is
the additivity $`c_1(L_1 \otimes L_2) = c_1(L_1) + c_1(L_2)` for lines having sections with disjoint
zero sets. It is the complex case of
{name}`TauCeti.VectorBundleOrientation.eulerClass_eq_add_of_disjoint`: complex-linear isomorphisms
preserve the complex orientations ({name}`TauCeti.VectorBundleOrientation.map_complex`). Only the
values of the isomorphisms off $`Z_2`, resp. off $`Z_1`, enter the hypotheses.

The same holds for the first Chern class {name}`TauCeti.firstChernClass` of the determinant line,
for complex lines with model fibres in any universe
({forward}`TauCeti.firstChernClass_eq_add_of_disjoint`): the identifications $`\det L \simeq L`
({name}`TauCeti.DetBundle.lineEquiv`) carry the sections and isomorphisms to the determinant lines,
whose model fibre is $`\mathbb{C}`.

The isomorphisms are usually maps $`L_1 b \to L_3 b` that are nonzero off a closed set, such as
evaluation at a section or multiplication by one. A continuous family of nonzero maps between
lines extends, off that set, to a family of isomorphisms continuous there
({forward}`TauCeti.exists_continuousLinearEquiv_eq_of_ne_zero`).

## Main results

* {forward}`TauCeti.complexEulerClass_eq_add_of_disjoint`: $`e(E_3) = e(E_1) + e(E_2)`.
* {forward}`TauCeti.lineFirstChernClass_eq_add_of_disjoint`: $`c_1(L_3) = c_1(L_1) + c_1(L_2)`.
* {forward}`TauCeti.firstChernClass_eq_add_of_disjoint`: the same for
  {name}`TauCeti.firstChernClass`.
* {forward}`TauCeti.exists_continuousLinearEquiv_eq_of_ne_zero`: nonzero maps between lines as the
  isomorphisms these results take.

## References

* R. Bott, L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics 82,
  Springer (1982), §20 (the first Chern class of a tensor product of line bundles).
-/

public section

noncomputable section

open Bundle Module Set

universe w

namespace TauCeti

section LineEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {B : Type*}
  [TopologicalSpace B] {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {E₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, AddCommGroup (E₁ b)]
  [∀ b, Module 𝕜 (E₁ b)] [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, AddCommGroup (E₂ b)]
  [∀ b, Module 𝕜 (E₂ b)] [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

/-- *Isomorphisms of line bundles from nonzero maps.* Let $`f b : E_1 b \to E_2 b` be continuous
linear maps between the fibres of two line bundles, nonzero off a set {lean}`Z` and continuous on
the total space over the complement of {lean}`Z`. Then there are continuous linear equivalences
$`\varphi b : E_1 b \simeq E_2 b`, continuous on the total space over the complement of {lean}`Z`,
that agree with {lean}`f` off {lean}`Z`. On {lean}`Z` they are read through the preferred
trivializations. These are the isomorphisms taken by
{forward}`TauCeti.complexEulerClass_eq_add_of_disjoint`. -/
theorem exists_continuousLinearEquiv_eq_of_ne_zero (hn₁ : finrank 𝕜 F₁ = 1)
    (hn₂ : finrank 𝕜 F₂ = 1) {f : ∀ b, E₁ b →L[𝕜] E₂ b} {Z : Set B}
    (hf : ContinuousOn (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (f p.proj p.snd))
      (π F₁ E₁ ⁻¹' Zᶜ)) (hf₀ : ∀ b ∉ Z, f b ≠ 0) :
    ∃ φ : ∀ b, E₁ b ≃L[𝕜] E₂ b,
      ContinuousOn (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (φ p.proj p.snd))
        (π F₁ E₁ ⁻¹' Zᶜ) ∧ ∀ b ∉ Z, ∀ v, φ b v = f b v := by
  classical
  let := VectorBundle.isTopologicalAddGroup 𝕜 F₁ E₁
  let := VectorBundle.continuousSMul 𝕜 F₁ E₁
  let := VectorBundle.isTopologicalAddGroup 𝕜 F₂ E₂
  let := VectorBundle.continuousSMul 𝕜 F₂ E₂
  let (b : B) : T2Space (E₁ b) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F₁ E₁ b).symm.toHomeomorph.t2Space
  let (b : B) : T2Space (E₂ b) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F₂ E₂ b).symm.toHomeomorph.t2Space
  have := Module.finite_of_finrank_eq_succ hn₁
  have := Module.finite_of_finrank_eq_succ hn₂
  have h₁ (b : B) : finrank 𝕜 (E₁ b) = 1 := (VectorBundle.finrank_eq 𝕜 F₁ E₁ b).trans hn₁
  have h₂ (b : B) : finrank 𝕜 (E₂ b) = 1 := (VectorBundle.finrank_eq 𝕜 F₂ E₂ b).trans hn₂
  -- On `Z`, any isomorphism will do.
  let e : F₁ ≃L[𝕜] F₂ := ContinuousLinearEquiv.ofFinrankEq (hn₁.trans hn₂.symm)
  let φ (b : B) : E₁ b ≃L[𝕜] E₂ b :=
    if h : b ∉ Z then (f b).continuousLinearEquivOfRankOne (h₁ b) (h₂ b) (hf₀ b h)
    else ((VectorBundle.continuousLinearEquivAt 𝕜 F₁ E₁ b).trans e).trans
      (VectorBundle.continuousLinearEquivAt 𝕜 F₂ E₂ b).symm
  have hφ (b : B) (hb : b ∉ Z) (v : E₁ b) : φ b v = f b v := by simp [φ, hb]
  exact ⟨φ, hf.congr fun p hp ↦ congrArg (TotalSpace.mk' F₂ p.proj) (hφ p.proj hp p.snd), hφ⟩

end LineEquiv

section EulerClass

variable {B : Type w} [TopologicalSpace B] {r : ℕ}
  {F₁ : Type w} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace ℂ F₁]
  [IsScalarTower ℝ ℂ F₁] [FiniteDimensional ℂ F₁]
  {E₁ : B → Type w} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, AddCommGroup (E₁ b)]
  [∀ b, Module ℝ (E₁ b)] [∀ b, Module ℂ (E₁ b)] [∀ b, IsScalarTower ℝ ℂ (E₁ b)]
  [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
  {F₂ : Type w} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂]
  [IsScalarTower ℝ ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₂ : B → Type w} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, AddCommGroup (E₂ b)]
  [∀ b, Module ℝ (E₂ b)] [∀ b, Module ℂ (E₂ b)] [∀ b, IsScalarTower ℝ ℂ (E₂ b)]
  [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂]
  {F₃ : Type w} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedSpace ℂ F₃]
  [IsScalarTower ℝ ℂ F₃] [FiniteDimensional ℂ F₃]
  {E₃ : B → Type w} [TopologicalSpace (TotalSpace F₃ E₃)] [∀ b, AddCommGroup (E₃ b)]
  [∀ b, Module ℝ (E₃ b)] [∀ b, Module ℂ (E₃ b)] [∀ b, IsScalarTower ℝ ℂ (E₃ b)]
  [∀ b, TopologicalSpace (E₃ b)] [FiberBundle F₃ E₃] [VectorBundle ℂ F₃ E₃]

local instance instVectorBundleRealDisjointZeros₁ : VectorBundle ℝ F₁ E₁ :=
  VectorBundle.restrictScalars ℝ ℂ F₁ E₁

local instance instVectorBundleRealDisjointZeros₂ : VectorBundle ℝ F₂ E₂ :=
  VectorBundle.restrictScalars ℝ ℂ F₂ E₂

local instance instVectorBundleRealDisjointZeros₃ : VectorBundle ℝ F₃ E₃ :=
  VectorBundle.restrictScalars ℝ ℂ F₃ E₃

/-- *Euler classes of complex bundles from sections with disjoint zero sets.* Let {lean}`s₁`,
{lean}`s₂` and {lean}`s₃` be continuous sections of complex vector bundles {lean}`E₁`, {lean}`E₂`
and {lean}`E₃` of complex rank $`r + 1`, with {lean}`s₁` nonzero off {lean}`Z₁` and {lean}`s₂`
nonzero off {lean}`Z₂`, for disjoint closed sets {lean}`Z₁` and {lean}`Z₂`. If off {lean}`Z₂`
complex-linear isomorphisms $`\varphi_1 b : E_1 b \simeq E_3 b`, continuous on the total space
there, carry {lean}`s₁` to {lean}`s₃`, and off {lean}`Z₁` such isomorphisms
$`\varphi_2 b : E_2 b \simeq E_3 b` carry {lean}`s₂` to {lean}`s₃`, then
$`e(E_3) = e(E_1) + e(E_2)`. -/
theorem complexEulerClass_eq_add_of_disjoint (hF₁ : finrank ℂ F₁ = r + 1)
    (hF₂ : finrank ℂ F₂ = r + 1) (hF₃ : finrank ℂ F₃ = r + 1) {Z₁ Z₂ : Set B}
    (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂) (hZ : Disjoint Z₁ Z₂) {s₁ : ∀ b, E₁ b}
    (hs₁ : Continuous fun b ↦ TotalSpace.mk' F₁ b (s₁ b)) (hs₁₀ : ∀ b ∉ Z₁, s₁ b ≠ 0)
    {s₂ : ∀ b, E₂ b} (hs₂ : Continuous fun b ↦ TotalSpace.mk' F₂ b (s₂ b))
    (hs₂₀ : ∀ b ∉ Z₂, s₂ b ≠ 0) {s₃ : ∀ b, E₃ b}
    (hs₃ : Continuous fun b ↦ TotalSpace.mk' F₃ b (s₃ b)) {φ₁ : ∀ b, E₁ b ≃L[ℂ] E₃ b}
    (hφ₁ : ContinuousOn (fun v : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₃ v.proj (φ₁ v.proj v.snd))
      (π F₁ E₁ ⁻¹' Z₂ᶜ))
    (hs₁₃ : ∀ b ∉ Z₂, φ₁ b (s₁ b) = s₃ b) {φ₂ : ∀ b, E₂ b ≃L[ℂ] E₃ b}
    (hφ₂ : ContinuousOn (fun v : TotalSpace F₂ E₂ ↦ TotalSpace.mk' F₃ v.proj (φ₂ v.proj v.snd))
      (π F₂ E₂ ⁻¹' Z₁ᶜ))
    (hs₂₃ : ∀ b ∉ Z₁, φ₂ b (s₂ b) = s₃ b) :
    complexEulerClass F₃ E₃ hF₃ = complexEulerClass F₁ E₁ hF₁ + complexEulerClass F₂ E₂ hF₂ := by
  rw [complexEulerClass_def, complexEulerClass_def, complexEulerClass_def]
  exact VectorBundleOrientation.eulerClass_eq_add_of_disjoint _ _ _ _ _ _ hZ₁ hZ₂ hZ hs₁ hs₁₀
    hs₂ hs₂₀ hs₃ (φ₁ := fun b ↦ (φ₁ b).restrictScalars' ℝ)
    (by simpa only [ContinuousLinearEquiv.coe_restrictScalars'] using hφ₁)
    (fun b _ ↦ VectorBundleOrientation.map_reindex_complex hF₃ hF₁ (φ₁ b))
    (by simpa only [ContinuousLinearEquiv.coe_restrictScalars'] using hs₁₃)
    (φ₂ := fun b ↦ (φ₂ b).restrictScalars' ℝ)
    (by simpa only [ContinuousLinearEquiv.coe_restrictScalars'] using hφ₂)
    (fun b _ ↦ VectorBundleOrientation.map_reindex_complex hF₃ hF₂ (φ₂ b))
    (by simpa only [ContinuousLinearEquiv.coe_restrictScalars'] using hs₂₃)

/-- *Additivity of the first Chern class from sections with disjoint zero sets.* Let {lean}`s₁`,
{lean}`s₂` and {lean}`s₃` be continuous sections of complex line bundles $`L_1`, $`L_2` and $`L_3`,
with {lean}`s₁` nonzero off {lean}`Z₁` and {lean}`s₂` nonzero off {lean}`Z₂`, for disjoint closed
sets {lean}`Z₁` and {lean}`Z₂`. If off {lean}`Z₂` complex-linear isomorphisms $`L_1 b \simeq L_3 b`,
continuous on the total space there, carry {lean}`s₁` to {lean}`s₃`, and off {lean}`Z₁`
complex-linear isomorphisms $`L_2 b \simeq L_3 b` carry {lean}`s₂` to {lean}`s₃`, then
$`c_1(L_3) = c_1(L_1) + c_1(L_2)`. For $`L_3 = L_1 \otimes L_2` and $`s_3 = s_1 \otimes s_2` these
isomorphisms are $`v \mapsto v \otimes s_2 b` and $`w \mapsto s_1 b \otimes w`. -/
theorem lineFirstChernClass_eq_add_of_disjoint (hF₁ : finrank ℂ F₁ = 1)
    (hF₂ : finrank ℂ F₂ = 1) (hF₃ : finrank ℂ F₃ = 1) {Z₁ Z₂ : Set B}
    (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂) (hZ : Disjoint Z₁ Z₂) {s₁ : ∀ b, E₁ b}
    (hs₁ : Continuous fun b ↦ TotalSpace.mk' F₁ b (s₁ b)) (hs₁₀ : ∀ b ∉ Z₁, s₁ b ≠ 0)
    {s₂ : ∀ b, E₂ b} (hs₂ : Continuous fun b ↦ TotalSpace.mk' F₂ b (s₂ b))
    (hs₂₀ : ∀ b ∉ Z₂, s₂ b ≠ 0) {s₃ : ∀ b, E₃ b}
    (hs₃ : Continuous fun b ↦ TotalSpace.mk' F₃ b (s₃ b)) {φ₁ : ∀ b, E₁ b ≃L[ℂ] E₃ b}
    (hφ₁ : ContinuousOn (fun v : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₃ v.proj (φ₁ v.proj v.snd))
      (π F₁ E₁ ⁻¹' Z₂ᶜ))
    (hs₁₃ : ∀ b ∉ Z₂, φ₁ b (s₁ b) = s₃ b) {φ₂ : ∀ b, E₂ b ≃L[ℂ] E₃ b}
    (hφ₂ : ContinuousOn (fun v : TotalSpace F₂ E₂ ↦ TotalSpace.mk' F₃ v.proj (φ₂ v.proj v.snd))
      (π F₂ E₂ ⁻¹' Z₁ᶜ))
    (hs₂₃ : ∀ b ∉ Z₁, φ₂ b (s₂ b) = s₃ b) :
    lineFirstChernClass F₃ E₃ hF₃ =
      lineFirstChernClass F₁ E₁ hF₁ + lineFirstChernClass F₂ E₂ hF₂ := by
  rw [lineFirstChernClass_def, lineFirstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_add_of_disjoint hF₁ hF₂ hF₃ hZ₁ hZ₂ hZ hs₁ hs₁₀ hs₂ hs₂₀ hs₃ hφ₁
    hs₁₃ hφ₂ hs₂₃

end EulerClass

section FirstChernClass

/-! ### The first Chern class of the determinant line -/

variable {B : Type} [TopologicalSpace B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {E₁ : B → Type} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, AddCommGroup (E₁ b)]
  [∀ b, Module ℂ (E₁ b)] [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₂ : B → Type} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, AddCommGroup (E₂ b)]
  [∀ b, Module ℂ (E₂ b)] [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] [FiniteDimensional ℂ F₃]
  {E₃ : B → Type} [TopologicalSpace (TotalSpace F₃ E₃)] [∀ b, AddCommGroup (E₃ b)]
  [∀ b, Module ℂ (E₃ b)] [∀ b, TopologicalSpace (E₃ b)] [FiberBundle F₃ E₃] [VectorBundle ℂ F₃ E₃]

/-- *Additivity of the first Chern class of the determinant line from sections with disjoint zero
sets.* This is {name}`TauCeti.lineFirstChernClass_eq_add_of_disjoint` for
{name}`TauCeti.firstChernClass`: for complex line bundles $`L_1`, $`L_2` and $`L_3`, with model
fibres in any universe, continuous sections {lean}`s₁` nonzero off {lean}`Z₁` and {lean}`s₂` nonzero
off {lean}`Z₂`, for disjoint closed sets {lean}`Z₁` and {lean}`Z₂`, and complex-linear isomorphisms
$`L_1 b \simeq L_3 b` off {lean}`Z₂` and $`L_2 b \simeq L_3 b` off {lean}`Z₁`, continuous on the
total spaces there and carrying {lean}`s₁` and {lean}`s₂` to a continuous section {lean}`s₃`,
$`c_1(L_3) = c_1(L_1) + c_1(L_2)`. -/
theorem firstChernClass_eq_add_of_disjoint (hF₁ : finrank ℂ F₁ = 1)
    (hF₂ : finrank ℂ F₂ = 1) (hF₃ : finrank ℂ F₃ = 1) {Z₁ Z₂ : Set B}
    (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂) (hZ : Disjoint Z₁ Z₂) {s₁ : ∀ b, E₁ b}
    (hs₁ : Continuous fun b ↦ TotalSpace.mk' F₁ b (s₁ b)) (hs₁₀ : ∀ b ∉ Z₁, s₁ b ≠ 0)
    {s₂ : ∀ b, E₂ b} (hs₂ : Continuous fun b ↦ TotalSpace.mk' F₂ b (s₂ b))
    (hs₂₀ : ∀ b ∉ Z₂, s₂ b ≠ 0) {s₃ : ∀ b, E₃ b}
    (hs₃ : Continuous fun b ↦ TotalSpace.mk' F₃ b (s₃ b)) {φ₁ : ∀ b, E₁ b ≃L[ℂ] E₃ b}
    (hφ₁ : ContinuousOn (fun v : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₃ v.proj (φ₁ v.proj v.snd))
      (π F₁ E₁ ⁻¹' Z₂ᶜ))
    (hs₁₃ : ∀ b ∉ Z₂, φ₁ b (s₁ b) = s₃ b) {φ₂ : ∀ b, E₂ b ≃L[ℂ] E₃ b}
    (hφ₂ : ContinuousOn (fun v : TotalSpace F₂ E₂ ↦ TotalSpace.mk' F₃ v.proj (φ₂ v.proj v.snd))
      (π F₂ E₂ ⁻¹' Z₁ᶜ))
    (hs₂₃ : ∀ b ∉ Z₁, φ₂ b (s₂ b) = s₃ b) :
    firstChernClass F₃ E₃ = firstChernClass F₁ E₁ + firstChernClass F₂ E₂ := by
  -- Read the sections and the isomorphisms on the determinant lines, through `det Lᵢ ≃ Lᵢ`.
  rw [firstChernClass_def, firstChernClass_def, firstChernClass_def]
  refine lineFirstChernClass_eq_add_of_disjoint (F₁ := ℂ) (E₁ := DetBundle ℂ F₁ E₁) (F₂ := ℂ)
    (E₂ := DetBundle ℂ F₂ E₂) (F₃ := ℂ) (E₃ := DetBundle ℂ F₃ E₃)
    (φ₁ := fun b ↦
      ((DetBundle.lineEquiv hF₁ b).trans (φ₁ b)).trans (DetBundle.lineEquiv hF₃ b).symm)
    (φ₂ := fun b ↦
      ((DetBundle.lineEquiv hF₂ b).trans (φ₂ b)).trans (DetBundle.lineEquiv hF₃ b).symm)
    _ _ _ hZ₁ hZ₂ hZ
    (DetBundle.continuous_lineEquiv_symm_section hF₁ hs₁)
    (fun b hb ↦ EmbeddingLike.map_ne_zero_iff.2 (hs₁₀ b hb))
    (DetBundle.continuous_lineEquiv_symm_section hF₂ hs₂)
    (fun b hb ↦ EmbeddingLike.map_ne_zero_iff.2 (hs₂₀ b hb))
    (DetBundle.continuous_lineEquiv_symm_section hF₃ hs₃)
    (DetBundle.continuousOn_lineEquiv_conj hF₁ hF₃ hφ₁) ?_
    (DetBundle.continuousOn_lineEquiv_conj hF₂ hF₃ hφ₂) ?_
  -- `simp` must not unfold `(lineEquiv hFᵢ b).symm (sᵢ b)`, so that `apply_symm_apply` cancels it.
  · intro b hb
    simp [hs₁₃ b hb, -DetBundle.lineEquiv_symm_apply]
  · intro b hb
    simp [hs₂₃ b hb, -DetBundle.lineEquiv_symm_apply]

end FirstChernClass

end TauCeti
