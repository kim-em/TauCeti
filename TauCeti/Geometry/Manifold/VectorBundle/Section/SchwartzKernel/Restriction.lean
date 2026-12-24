/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.ProperSupport
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting operators and their Schwartz kernels to open sets

Let $`A : \Gamma_c(W) \to \Gamma_c(V)` be a continuous linear map between the bundle tests of vector
bundles $`W \to N` and $`V \to M`, and $`K_A` its Schwartz kernel
({name}`ContinuousLinearMap.sectionSchwartzKernel`), a functional on the bundle tests over
$`M \times N`. For open sets $`O_1 \subseteq M` and $`O_2 \subseteq N`, the restriction of $`A` to
$`O_2 \to O_1` is the map sending a test $`t` supported in $`O_2` to the restriction of $`A(t)` to
$`O_1`, and the restriction of $`K_A` to $`O_1 \times O_2` is its action on the tests supported in
$`O_1 \times O_2`. This file proves that each determines the other (Hörmander I, §5.2):

* {forward}`ContinuousLinearMap.disjoint_prod_dsupport_sectionSchwartzKernel_iff`: the kernel
  vanishes on $`O_1 \times O_2` exactly when $`A(t)` vanishes on $`O_1` for every test $`t`
  supported in $`O_2`;
* {forward}`ContinuousLinearMap.forall_sectionSchwartzKernel_eq_iff`: the kernels of two operators
  $`A` and $`B` agree on the tests supported in $`O_1 \times O_2` exactly when $`A(t)` and $`B(t)`
  agree on $`O_1` for every test $`t` supported in $`O_2`.

Consequently the support of the kernel is described by the operator: a pair $`(x, y)` lies outside
the support of $`K_A` exactly when there are neighbourhoods $`O_1` of $`x` and $`O_2` of $`y` such
that $`A(t)` vanishes on $`O_1` for every test $`t` supported in $`O_2`
({forward}`ContinuousLinearMap.notMem_dsupport_sectionSchwartzKernel_iff`).

## The argument

From the operator to the kernel this is
{name}`ContinuousLinearMap.disjoint_prod_dsupport_sectionSchwartzKernel`. Conversely, the support of
$`A(t)` lies in the set of points $`x` with $`(x, y)` in the support of $`K_A` for some $`y` in the
support of $`t`
({name}`ContinuousLinearMap.tsupport_apply_subset_image_fst_dsupport_sectionSchwartzKernel`), so if
the kernel vanishes on $`O_1 \times O_2` and $`t` is supported in $`O_2`, the support of $`A(t)`
misses $`O_1`. This direction uses a model with an inner product, as $`\mathbb{R}^n` has. The
comparison of two operators is the vanishing statement for $`A - B`, whose kernel is $`K_A - K_B`
({name}`ContinuousLinearMap.sectionSchwartzKernel_sub`).

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §5.2 (the restriction of a kernel to an open set and the support of $`K(u)`).
-/

public section

noncomputable section

open Bundle Set Filter Topology TauCeti TauCeti.BundleTest
open scoped ContDiff Manifold

namespace ContinuousLinearMap

section OfKernel

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  (A B : BundleTest J F' W →L[ℝ] BundleTest I F V)

/-- *The operator vanishes where the kernel does.* If the support of the Schwartz kernel of
{lean}`A` misses $`O_1 \times O_2`, then {lean}`A t` vanishes on {lean}`O₁` for every test {lean}`t`
supported in {lean}`O₂`. -/
theorem apply_eq_zero_of_disjoint_prod_dsupport_sectionSchwartzKernel {O₁ : Set M} {O₂ : Set N}
    (hA : Disjoint (O₁ ×ˢ O₂) (dsupport A.sectionSchwartzKernel))
    {t : BundleTest J F' W} (ht : closure {y | t y ≠ 0} ⊆ O₂) {x : M} (hx : x ∈ O₁) :
    A t x = 0 := by
  by_contra hAt
  obtain ⟨p, ⟨hpK, -, hpt⟩, hpx⟩ :=
    A.tsupport_apply_subset_image_fst_dsupport_sectionSchwartzKernel t (subset_closure hAt)
  -- The point `(x, y)` lies in `O₁ × O₂` and in the support of the kernel.
  exact disjoint_left.1 hA ⟨hpx ▸ hx, ht hpt⟩ hpK

/-- *The kernel vanishes on $`O_1 \times O_2` exactly when the restriction of the operator does.*
For open sets $`O_1 \subseteq M` and $`O_2 \subseteq N`, the support of the Schwartz kernel of
{lean}`A` misses $`O_1 \times O_2` exactly when $`A(t)` vanishes on {lean}`O₁` for every test $`t`
supported in {lean}`O₂`. -/
theorem disjoint_prod_dsupport_sectionSchwartzKernel_iff {O₁ : Set M} {O₂ : Set N}
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) :
    Disjoint (O₁ ×ˢ O₂) (dsupport A.sectionSchwartzKernel) ↔
      ∀ t : BundleTest J F' W, closure {y | t y ≠ 0} ⊆ O₂ → ∀ x ∈ O₁, A t x = 0 :=
  ⟨fun hA _ ht _ hx ↦ A.apply_eq_zero_of_disjoint_prod_dsupport_sectionSchwartzKernel hA ht hx,
    A.disjoint_prod_dsupport_sectionSchwartzKernel hO₁ hO₂⟩

/-- *The support of the kernel.* A pair $`(x, y)` lies outside the support of the Schwartz kernel of
{lean}`A` exactly when there are neighbourhoods $`O_1` of {lean}`x` and $`O_2` of {lean}`y` such
that $`A(t)` vanishes on $`O_1` for every test $`t` supported in $`O_2`. -/
theorem notMem_dsupport_sectionSchwartzKernel_iff {x : M} {y : N} :
    (x, y) ∉ dsupport A.sectionSchwartzKernel ↔ ∃ O₁ ∈ 𝓝 x, ∃ O₂ ∈ 𝓝 y,
      ∀ t : BundleTest J F' W, closure {y | t y ≠ 0} ⊆ O₂ → ∀ z ∈ O₁, A t z = 0 := by
  constructor
  · intro hp
    obtain ⟨O₁, O₂, hO₁, hO₂, hxO₁, hyO₂, hO⟩ := isOpen_prod_iff.1
      (isClosed_dsupport A.sectionSchwartzKernel).isOpen_compl x y hp
    exact ⟨O₁, hO₁.mem_nhds hxO₁, O₂, hO₂.mem_nhds hyO₂,
      (disjoint_prod_dsupport_sectionSchwartzKernel_iff A hO₁ hO₂).1
        (subset_compl_iff_disjoint_right.1 hO)⟩
  · rintro ⟨O₁, hO₁, O₂, hO₂, hA⟩
    refine disjoint_left.1 (A.disjoint_prod_dsupport_sectionSchwartzKernel isOpen_interior
      isOpen_interior fun t ht z hz ↦ hA t (ht.trans interior_subset) z (interior_subset hz))
      ⟨mem_interior_iff_mem_nhds.2 hO₁, mem_interior_iff_mem_nhds.2 hO₂⟩

/-- *The restriction of the kernel to $`O_1 \times O_2` is determined by the restriction of the
operator, and conversely.* For open sets $`O_1 \subseteq M` and $`O_2 \subseteq N`, the Schwartz
kernels of {lean}`A` and {lean}`B` agree on the tests supported in $`O_1 \times O_2` exactly when
$`A(t)` and $`B(t)` agree on {lean}`O₁` for every test $`t` supported in {lean}`O₂`. -/
theorem forall_sectionSchwartzKernel_eq_iff {O₁ : Set M} {O₂ : Set N} (hO₁ : IsOpen O₁)
    (hO₂ : IsOpen O₂) :
    (∀ Φ : BundleTest (I.prod J) (ProjectiveTensor ℝ (F →L[ℝ] ℝ) F')
        (ExternalTensor ℝ (fun x ↦ V x →L[ℝ] DensityBundle I M x) W),
        closure {p | Φ p ≠ 0} ⊆ O₁ ×ˢ O₂ →
          A.sectionSchwartzKernel Φ = B.sectionSchwartzKernel Φ) ↔
      ∀ t : BundleTest J F' W, closure {y | t y ≠ 0} ⊆ O₂ → ∀ x ∈ O₁, A t x = B t x := by
  have h := (isVanishingOn_iff_disjoint_dsupport (A - B).sectionSchwartzKernel
    (hO₁.prod hO₂)).trans ((A - B).disjoint_prod_dsupport_sectionSchwartzKernel_iff hO₁ hO₂)
  rw [isVanishingOn_iff, sectionSchwartzKernel_sub] at h
  refine (forall_congr' fun Φ ↦ forall_congr' fun _ ↦ ?_).trans (h.trans
    (forall_congr' fun t ↦ forall_congr' fun _ ↦ forall₂_congr fun x _ ↦ ?_))
  · rw [_root_.sub_apply, sub_eq_zero]
  · rw [_root_.sub_apply, BundleTest.sub_apply, sub_eq_zero]

end OfKernel

end ContinuousLinearMap
