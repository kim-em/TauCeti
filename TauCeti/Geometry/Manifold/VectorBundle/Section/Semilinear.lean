/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps of sections semilinear over a diffeomorphism

Let $`\Psi : X \to Y` be a $`C^n` diffeomorphism, $`n \le \infty`, and let $`G_1 \to Y` and
$`G_2 \to X` be complex vector bundles. A smooth bundle map $`G_1 \to G_2` covering $`\Psi^{-1}`,
with fibre maps $`\alpha_x : (G_1)_{\Psi x} \to (G_2)_x`, acts on sections by
$`(T s)(x) = \alpha_x(s(\Psi x))`, and this action is semilinear over the composition with $`\Psi`:
$`T(g s) = (g \circ \Psi)\, T s` for every complex-valued $`C^n` function $`g` on $`Y`
({forward}`TauCeti.map_smul_eq_compRightComplexAlgEquiv_smul`). Likewise a map $`B` of sections
acting through fibre maps $`\beta_x : (G_2)_x \to (G_1)_{\Psi x}` covering $`\Psi`, by
$`(B h)(\Psi x) = \beta_x(h(x))`, is semilinear over the composition with $`\Psi^{-1}`
({forward}`TauCeti.map_smul_eq_symm_compRightComplexAlgEquiv_smul`), and its fibre maps are
surjective when it is ({forward}`TauCeti.surjective_of_surjective_of_forall_apply_eq`).

This file shows that this law alone makes $`T` local. If $`s` vanishes on an open set
$`U \subseteq Y`, then $`T s` vanishes on $`\Psi^{-1}(U)`
({forward}`TauCeti.apply_eq_zero_of_isOpen_of_map_smul`): for a bump function $`\rho` supported in
$`U` and equal to $`1` near $`\Psi x`, $`\rho s = 0`, so
$`0 = T(\rho s) = \rho(\Psi x)\,(T s)(x) = (T s)(x)`. Hence $`T` moves closed supports by
$`\Psi^{-1}` ({forward}`TauCeti.tsupport_subset_preimage_of_map_smul`). For $`\Psi` the identity
this is the locality of operators which are linear over the smooth functions.

## Main results

* {forward}`TauCeti.map_smul_eq_compRightComplexAlgEquiv_smul`,
  {forward}`TauCeti.map_smul_eq_symm_compRightComplexAlgEquiv_smul`: maps of sections acting through
  fibre maps covering $`\Psi^{-1}` or $`\Psi` are semilinear over the composition with $`\Psi` or
  $`\Psi^{-1}`.
* {forward}`TauCeti.surjective_of_surjective_of_forall_apply_eq`: the fibre maps of a surjective map
  of sections acting through fibre maps covering $`\Psi` are surjective.
* {forward}`TauCeti.apply_eq_zero_of_isOpen_of_map_smul`: $`T s` vanishes on the preimage of an open
  set on which $`s` vanishes.
* {forward}`TauCeti.tsupport_subset_preimage_of_map_smul`: the support of $`T s` lies in the
  preimage of the support of $`s`.
* {forward}`LinearEquiv.symm_map_smul_compRightComplexAlgEquiv`,
  {forward}`LinearEquiv.trans_map_smul_compRightComplexAlgEquiv`: the inverse of an equivalence of
  sections semilinear over the composition with $`\Psi` is semilinear over the composition with
  $`\Psi^{-1}`, and composites of such equivalences are semilinear over the composition with the
  composite.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {I : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
  [T2Space Y] {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold J n Y]
  {U₁ : Type*} [NormedAddCommGroup U₁] [NormedSpace ℂ U₁]
  {G₁ : Y → Type*} [TopologicalSpace (TotalSpace U₁ G₁)] [∀ y, AddCommGroup (G₁ y)]
  [∀ y, Module ℝ (G₁ y)] [∀ y, Module ℂ (G₁ y)] [∀ y, TopologicalSpace (G₁ y)]
  [FiberBundle U₁ G₁] [VectorBundle ℝ U₁ G₁] [VectorBundle ℂ U₁ G₁]
  {U₂ : Type*} [NormedAddCommGroup U₂] [NormedSpace ℂ U₂]
  {G₂ : X → Type*} [TopologicalSpace (TotalSpace U₂ G₂)] [∀ x, AddCommGroup (G₂ x)]
  [∀ x, Module ℝ (G₂ x)] [∀ x, Module ℂ (G₂ x)] [∀ x, TopologicalSpace (G₂ x)]
  [FiberBundle U₂ G₂] [VectorBundle ℝ U₂ G₂] [VectorBundle ℂ U₂ G₂]
  {Ψ : X ≃ₘ^n⟮I, J⟯ Y} {T : Cₛ^n⟮J; U₁, G₁⟯ →ₗ[ℂ] Cₛ^n⟮I; U₂, G₂⟯}

namespace TauCeti

omit [FiniteDimensional ℝ EY] [T2Space Y] [ENat.LEInfty n] [IsManifold J n Y] in
/-- *Section maps through fibre maps covering $`\Psi^{-1}` are semilinear.* A map {lean}`T` from the
sections of {lean}`G₁` over {lean}`Y` to those of {lean}`G₂` over {lean}`X` acting through fibre
maps $`\alpha_x : (G_1)_{\Psi x} \to (G_2)_x`, by $`(T s)(x) = \alpha_x(s(\Psi x))`, is semilinear
over the composition with {lean}`Ψ`: $`T(g s) = (g \circ \Psi)\, T s`. -/
theorem map_smul_eq_compRightComplexAlgEquiv_smul {α : ∀ x, G₁ (Ψ x) →ₗ[ℂ] G₂ x}
    (hα : ∀ s x, T s x = α x (s (Ψ x))) (g : C^n⟮J, Y; 𝓘(ℝ, ℂ), ℂ⟯) (s : Cₛ^n⟮J; U₁, G₁⟯) :
    T (g • s) = Ψ.compRightComplexAlgEquiv g • T s := by
  ext x
  simp [hα]

omit [FiniteDimensional ℝ EY] [T2Space Y] [ENat.LEInfty n] [IsManifold J n Y] in
/-- *Section maps through fibre maps covering {lean}`Ψ` are semilinear.* A map {lean}`B` from the
sections of {lean}`G₂` over {lean}`X` to those of {lean}`G₁` over {lean}`Y` acting through fibre
maps $`\beta_x : (G_2)_x \to (G_1)_{\Psi x}`, by $`(B h)(\Psi x) = \beta_x(h(x))`, is semilinear
over the composition with $`\Psi^{-1}`: $`B(f h) = (f \circ \Psi^{-1})\, B h`. -/
theorem map_smul_eq_symm_compRightComplexAlgEquiv_smul
    {B : Cₛ^n⟮I; U₂, G₂⟯ →ₗ[ℂ] Cₛ^n⟮J; U₁, G₁⟯} {β : ∀ x, G₂ x →ₗ[ℂ] G₁ (Ψ x)}
    (hβ : ∀ h x, B h (Ψ x) = β x (h x)) (f : C^n⟮I, X; 𝓘(ℝ, ℂ), ℂ⟯) (h : Cₛ^n⟮I; U₂, G₂⟯) :
    B (f • h) = Ψ.symm.compRightComplexAlgEquiv f • B h := by
  ext y
  obtain ⟨x, rfl⟩ := Ψ.surjective y
  simp [hβ]

/-- *Fibre maps of surjective section maps are surjective.* If a surjective map {lean}`A` from the
sections of {lean}`G₂` over {lean}`X` to those of {lean}`G₁` over {lean}`Y` acts through fibre maps
$`\alpha_x : (G_2)_x \to (G_1)_{\Psi x}`, by $`(A s)(\Psi x) = \alpha_x(s(x))`, then every
$`\alpha_x` is surjective: every vector of $`(G_1)_{\Psi x}` is the value at {lean}`Ψ x` of a
section. -/
theorem surjective_of_surjective_of_forall_apply_eq [ContMDiffVectorBundle n U₁ G₁ J]
    {A : Cₛ^n⟮I; U₂, G₂⟯ →ₗ[ℂ] Cₛ^n⟮J; U₁, G₁⟯} {α : ∀ x, G₂ x →ₗ[ℂ] G₁ (Ψ x)}
    (hA : Function.Surjective A) (hα : ∀ s x, A s (Ψ x) = α x (s x)) (x : X) :
    Function.Surjective (α x) := fun w ↦ by
  obtain ⟨s', hs', -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := J) (F := U₁) (n := n) (Ψ x) w univ_mem
  obtain ⟨s, rfl⟩ := hA s'
  exact ⟨s x, by rw [← hα, hs']⟩

/-- *Maps of sections semilinear over a diffeomorphism are local.* Let $`\Psi : X \to Y` be a
diffeomorphism and {lean}`T` a map from the sections of a bundle over {lean}`Y` to those of a bundle
over {lean}`X` with $`T(g s) = (g \circ \Psi)\, T s` for every complex-valued function $`g` on
{lean}`Y`. If {lean}`s` vanishes on an open set {lean}`U`, then {lean}`T s` vanishes on
$`\Psi^{-1}(U)`. -/
theorem apply_eq_zero_of_isOpen_of_map_smul
    (hT : ∀ (g : C^n⟮J, Y; 𝓘(ℝ, ℂ), ℂ⟯) s, T (g • s) = Ψ.compRightComplexAlgEquiv g • T s)
    {s : Cₛ^n⟮J; U₁, G₁⟯} {U : Set Y} (hU : IsOpen U) (hs : ∀ y ∈ U, s y = 0) {x : X}
    (hx : Ψ x ∈ U) : T s x = 0 := by
  -- A bump function `ρ` supported in `U` and equal to `1` at `Ψ x` kills `s`.
  obtain ⟨ρ, hρU, hρ⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one (I := J) (n := n)
    (hU.mem_nhds hx)
  have h0 : ContMDiffMap.ofReal ρ • s = 0 := by
    ext y
    by_cases hy : y ∈ U
    · simp [hs y hy]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hρU h)]
  have h := congrArg (fun r ↦ r x) (hT (ContMDiffMap.ofReal ρ) s)
  simpa [h0, hρ.self_of_nhds] using h.symm

/-- *Supports under maps semilinear over a diffeomorphism.* If $`T(g s) = (g \circ \Psi)\, T s` for
every complex-valued function $`g`, then {lean}`T s` is supported in the preimage under {lean}`Ψ` of
the support of {lean}`s`. -/
theorem tsupport_subset_preimage_of_map_smul
    (hT : ∀ (g : C^n⟮J, Y; 𝓘(ℝ, ℂ), ℂ⟯) s, T (g • s) = Ψ.compRightComplexAlgEquiv g • T s)
    (s : Cₛ^n⟮J; U₁, G₁⟯) : (T s).tsupport ⊆ Ψ ⁻¹' s.tsupport := by
  rw [ContMDiffSection.tsupport_def]
  refine closure_minimal (fun x hx ↦ ?_) (s.isClosed_tsupport.preimage Ψ.continuous)
  by_contra h
  exact hx (apply_eq_zero_of_isOpen_of_map_smul hT s.isClosed_tsupport.isOpen_compl
    (fun _ hy ↦ s.eq_zero_of_notMem_tsupport hy) h)

end TauCeti

namespace LinearEquiv

variable {A : Cₛ^n⟮J; U₁, G₁⟯ ≃ₗ[ℂ] Cₛ^n⟮I; U₂, G₂⟯}

omit [FiniteDimensional ℝ EY] [T2Space Y] [ENat.LEInfty n] [IsManifold J n Y] in
/-- *Inverses of semilinear equivalences of sections.* If a linear equivalence {lean}`A` from the
sections of {lean}`G₁` over {lean}`Y` to those of {lean}`G₂` over {lean}`X` satisfies
$`A(g s) = (g \circ \Psi)\, A s` for the complex-valued functions $`g` on {lean}`Y`, then its
inverse satisfies $`A^{-1}(f h) = (f \circ \Psi^{-1})\, A^{-1} h` for the complex-valued functions
{lean}`f` on {lean}`X`. -/
theorem symm_map_smul_compRightComplexAlgEquiv
    (hA : ∀ (g : C^n⟮J, Y; 𝓘(ℝ, ℂ), ℂ⟯) s, A (g • s) = Ψ.compRightComplexAlgEquiv g • A s)
    (f : C^n⟮I, X; 𝓘(ℝ, ℂ), ℂ⟯) (h : Cₛ^n⟮I; U₂, G₂⟯) :
    A.symm (f • h) = Ψ.symm.compRightComplexAlgEquiv f • A.symm h := by
  rw [symm_apply_eq, hA, apply_symm_apply, ← Diffeomorph.compRightComplexAlgEquiv_symm,
    AlgEquiv.apply_symm_apply]

variable {EZ HZ Z : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
  {K : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z]
  {U₃ : Type*} [NormedAddCommGroup U₃] [NormedSpace ℂ U₃]
  {G₃ : Z → Type*} [TopologicalSpace (TotalSpace U₃ G₃)] [∀ z, AddCommGroup (G₃ z)]
  [∀ z, Module ℝ (G₃ z)] [∀ z, Module ℂ (G₃ z)] [∀ z, TopologicalSpace (G₃ z)]
  [FiberBundle U₃ G₃] [VectorBundle ℝ U₃ G₃] [VectorBundle ℂ U₃ G₃]
  {Ψ' : Z ≃ₘ^n⟮K, I⟯ X} {B : Cₛ^n⟮I; U₂, G₂⟯ ≃ₗ[ℂ] Cₛ^n⟮K; U₃, G₃⟯}

omit [FiniteDimensional ℝ EY] [T2Space Y] [ENat.LEInfty n] [IsManifold J n Y] in
/-- *Composites of semilinear equivalences of sections.* If {lean}`A` is semilinear over the
composition with $`\Psi : X \to Y` and {lean}`B` over the composition with $`\Psi' : Z \to X`, then
$`B \circ A` is semilinear over the composition with $`\Psi \circ \Psi'`. -/
theorem trans_map_smul_compRightComplexAlgEquiv
    (hA : ∀ (g : C^n⟮J, Y; 𝓘(ℝ, ℂ), ℂ⟯) s, A (g • s) = Ψ.compRightComplexAlgEquiv g • A s)
    (hB : ∀ (f : C^n⟮I, X; 𝓘(ℝ, ℂ), ℂ⟯) h, B (f • h) = Ψ'.compRightComplexAlgEquiv f • B h)
    (g : C^n⟮J, Y; 𝓘(ℝ, ℂ), ℂ⟯) (s : Cₛ^n⟮J; U₁, G₁⟯) :
    A.trans B (g • s) = (Ψ'.trans Ψ).compRightComplexAlgEquiv g • A.trans B s := by
  rw [trans_apply, trans_apply, hA, hB, Diffeomorph.compRightComplexAlgEquiv_trans,
    AlgEquiv.trans_apply]

end LinearEquiv
