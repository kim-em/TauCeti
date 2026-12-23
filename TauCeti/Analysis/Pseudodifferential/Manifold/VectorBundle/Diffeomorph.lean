/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Diffeomorphism.PushforwardOperator
import TauCeti.Geometry.Manifold.VectorBundle.Section.Semilinear
import TauCeti.Analysis.Pseudodifferential.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Square
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudodifferential operators between bundles under diffeomorphisms

Let $`\Phi : M \to N` be a diffeomorphism of manifolds modelled on $`\mathbb{R}^n`, let $`E`, $`F`
be smooth complex vector bundles of finite rank over $`M` and $`E'`, $`F'` smooth complex vector
bundles over $`N`. A smooth bundle map $`F \to F'` covering $`\Phi`, with fibre maps
$`\beta_x : F_x \to F'_{\Phi x}`, acts on sections by
$`(B h)(y) = \beta_{\Phi^{-1} y}(h(\Phi^{-1} y))`, and a smooth bundle map $`E' \to E` covering
$`\Phi^{-1}`, with fibre maps $`\alpha_x : E'_{\Phi x} \to E_x`, acts by
$`(A s)(x) = \alpha_x(s(\Phi x))`. Such maps are semilinear over the composition with $`\Phi`:

$`B(f h) = (f \circ \Phi^{-1})\, B(h)` and $`A(g s) = (g \circ \Phi)\, A(s)`

for complex-valued smooth functions $`f` on $`M` and $`g` on $`N`; the pullback of sections along
$`\Phi` satisfies the second law ({name}`ContMDiffSection.pullback_smul_function_of_normedAlgebra`).
This file shows that these laws alone carry the classical pseudodifferential operators of order $`m`
from $`\Gamma(E) \to \Gamma(F)` to $`\Gamma(E') \to \Gamma(F')`: if $`P` is one, so is
$`B \circ P \circ A`
({forward}`TauCeti.comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul`). When
$`A` and $`B` are invertible, $`B \circ P \circ A` is a classical pseudodifferential operator of
order $`m` exactly when $`P` is
({forward}`TauCeti.comp_comp_mem_sectionClassicalPseudodifferentialOperators_iff`). For $`\Phi` the
identity these are compositions with operators of order $`0`
({name}`TauCeti.comp_comp_mem_sectionClassicalPseudodifferentialOperators`). This is the bundle form
of the invariance of the scalar operators under the pushforward
$`P \mapsto (u \mapsto P (u \circ \Phi) \circ \Phi^{-1})`
({name}`TauCeti.pushforwardOperator_mem_classicalPseudodifferentialOperators`), on which it rests.

So a finite group $`G` acting on $`M` by diffeomorphisms, and on $`E` and $`F` by smooth bundle maps
covering this action, acts on the classical pseudodifferential operators of every order, by
$`g \cdot P = g \circ P \circ g^{-1}`; averaging over this action is in
{module -checked}`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Averaging`.

## The argument

The semilinearity laws make $`A` and $`B` local: if $`s` vanishes on an open set $`U \subseteq N`,
then $`A s` vanishes on $`\Phi^{-1}(U)` ({name}`TauCeti.apply_eq_zero_of_isOpen_of_map_smul`), and
$`A` moves supports by $`\Phi^{-1}` ({name}`TauCeti.tsupport_subset_preimage_of_map_smul`). So
$`B \circ P \circ A` is properly supported when $`P` is
({forward}`TauCeti.IsSectionProperlySupported.comp_comp_of_map_smul`).

A matrix entry $`f \mapsto \chi \ell(t'(B(P(A(f \psi t^{-1} v)))))` of $`B \circ P \circ A` is
$`f \mapsto \chi \mathcal{l}(t' (B (P ((f \circ \Phi) s))))` for the section $`s = A(\psi t^{-1} v)`
of $`E`. On the functions $`f` supported in a compact set $`K \subseteq N`, the sections
$`P ((f \circ \Phi) s)` are supported in a compact set $`K' \subseteq M`, over which they expand in
cut-off frames $`g_i t_i^{-1} b_j` of $`F` with $`\sum_i g_i^2 = 1`. By the semilinearity of $`B`
and of the cut-off frame coefficient, the entry agrees there with the pushforward along $`\Phi` of
the operator

$`u \mapsto \sum_{i,j} (\chi \ell(t'(B(g_i t_i^{-1} b_j))) \circ \Phi) \cdot g_i\, b_j^*(t_i(P(u s)))`

on $`M`. Each summand reads $`P` along the section $`s` through a cut-off frame coefficient, so it
is a classical pseudodifferential operator of order $`m`
({name}`TauCeti.cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators`),
and so is its pushforward
({name}`TauCeti.pushforwardOperator_mem_classicalPseudodifferentialOperators`).

## Main results

* {forward}`TauCeti.IsSectionProperlySupported.comp_comp_of_map_smul`: maps of sections semilinear
  over a diffeomorphism preserve proper support.
* {forward}`TauCeti.comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul`: they
  preserve the classical pseudodifferential operators of order $`m`.
* {forward}`TauCeti.comp_comp_mem_sectionClassicalPseudodifferentialOperators_iff`: for invertible
  maps, $`B \circ P \circ A` has order $`m` exactly when $`P` has.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1, Theorem
  18.1.17 and the discussion after Definition 18.1.20 (invariance under diffeomorphisms and
  bundle maps).
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {E' : N → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ y, AddCommGroup (E' y)]
  [∀ y, Module ℝ (E' y)] [∀ y, Module ℂ (E' y)] [∀ y, TopologicalSpace (E' y)]
  [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W']
  {F' : N → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ y, AddCommGroup (F' y)]
  [∀ y, Module ℝ (F' y)] [∀ y, Module ℂ (F' y)] [∀ y, TopologicalSpace (F' y)]
  [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
  (Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ N)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}

/-! ### Proper support -/

/-- *Proper support under diffeomorphisms.* Let $`\Phi : M \to N` be a diffeomorphism, {lean}`A` a
map from the sections of {lean}`E'` over {lean}`N` to those of {lean}`E` over {lean}`M` with
$`A(g s) = (g \circ \Phi)\, A(s)`, and {lean}`B` a map from the sections of {lean}`F` over {lean}`M`
to those of {lean}`F'` over {lean}`N` with $`B(f h) = (f \circ \Phi^{-1})\, B(h)`. If
$`P : \Gamma(E) \to \Gamma(F)` is properly supported, then so is $`B \circ P \circ A`. -/
theorem IsSectionProperlySupported.comp_comp_of_map_smul [T2Space M]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
    (hP : IsSectionProperlySupported P)
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) s,
      A (g • s) = Φ.compRightComplexAlgEquiv g • A s)
    (hB : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) h,
      B (f • h) = Φ.symm.compRightComplexAlgEquiv f • B h) :
    IsSectionProperlySupported (B ∘ₗ P ∘ₗ A) := by
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) N
  refine isSectionProperlySupported_iff.2 fun K hK ↦ ?_
  obtain ⟨K₁, hK₁, hP₁, -⟩ :=
    isSectionProperlySupported_iff.1 hP (Φ ⁻¹' K) (Φ.toHomeomorph.isCompact_preimage.2 hK)
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨K₂, hK₂, -, hP₂⟩ :=
    isSectionProperlySupported_iff.1 hP (Φ ⁻¹' L) (Φ.toHomeomorph.isCompact_preimage.2 hL)
  -- The compact sets for `P` are carried to `N` by `Φ`.
  refine ⟨Φ '' (K₁ ∪ K₂), (hK₁.union hK₂).image Φ.continuous, fun s hs ↦ ?_, fun s hs y hy ↦ ?_⟩
  · have hAs : (A s).tsupport ⊆ Φ ⁻¹' K :=
      (tsupport_subset_preimage_of_map_smul hA s).trans (preimage_mono hs)
    refine (tsupport_subset_preimage_of_map_smul hB _).trans fun y hy ↦ ?_
    exact ⟨Φ.symm y, Or.inl (hP₁ _ hAs hy), Φ.apply_symm_apply y⟩
  · -- `s` vanishes on an open set `U ⊇ Φ(K₂)`, so `A s` vanishes on the open set `Φ⁻¹(U) ⊇ K₂`
    -- and `P (A s)` vanishes on `Φ⁻¹(L)`, a neighbourhood of `Φ⁻¹(y)`.
    obtain ⟨U, hU, hKU, hsU⟩ := eventually_nhdsSet_iff_exists.1 hs
    have hAs : ∀ᶠ x in 𝓝ˢ K₂, A s x = 0 := eventually_nhdsSet_iff_exists.2
      ⟨Φ ⁻¹' U, hU.preimage Φ.continuous,
        fun x hx ↦ hKU ⟨x, Or.inr hx, rfl⟩,
        fun x hx ↦ apply_eq_zero_of_isOpen_of_map_smul hA hU hsU hx⟩
    have hPAs := hP₂ (A s) hAs
    refine apply_eq_zero_of_isOpen_of_map_smul hB
      (isOpen_interior.preimage Φ.continuous) (fun x hx ↦ hPAs x (interior_subset (s := L) hx)) ?_
    simpa using hKL hy

/-! ### Classical pseudodifferential operators -/

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)] {m : ℝ}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N] in
/-- The matrix entries of $`B \circ P \circ A` agree, on the functions supported in a compact set
{lean}`K`, with the pushforward along {lean}`Φ` of a classical pseudodifferential operator on
{lean}`M`. -/
private theorem exists_mem_classicalPseudodifferentialOperators_sectionEntry_eq
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) s,
      A (g • s) = Φ.compRightComplexAlgEquiv g • A s)
    (hB : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) h,
      B (f • h) = Φ.symm.compRightComplexAlgEquiv f • B h)
    (t : Trivialization V' (π V' E')) [MemTrivializationAtlas t]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V')
    (t' : Trivialization W' (π W' F')) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W' →L[ℂ] ℂ)
    {K : Set N} (hK : IsCompact K) :
    ∃ Q ∈ classicalPseudodifferentialOperators m,
      ∀ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯, tsupport f ⊆ K →
      sectionEntry t ψ hψ v t' χ hχ ℓ (B ∘ₗ P ∘ₗ A) f = Q f := by
  set s := A (t.cutoffFrameSection ψ hψ v)
  set C := t'.cutoffFrameCoeff χ hχ ℓ
  -- `P` sends the sections supported in `Φ⁻¹(K)` to sections supported in a compact set `K'`,
  -- which expand over `K'` in cut-off frames `gᵢ tᵢ⁻¹ bⱼ` of `F` with `∑ᵢ gᵢ² = 1`.
  obtain ⟨K', hK', hPK', -⟩ := isSectionProperlySupported_iff.1
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1 (Φ ⁻¹' K)
    (Φ.toHomeomorph.isCompact_preimage.2 hK)
  obtain ⟨ι, _, c, g, hg, hg1⟩ :=
    hK'.exists_sum_sq_eq_one_trivializationAt 𝓘(ℝ, CoordinateSpace n) W F
  set b := Module.finBasis ℂ W
  have hg' (i : ι) : tsupport (g i) ⊆ (trivializationAt W F (c i)).baseSet := (hg i).2
  set σ : ι → Fin (Module.finrank ℂ W) → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
    fun i j ↦ (trivializationAt W F (c i)).cutoffFrameSection (g i) (hg' i) (b j)
  set R : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ∑ i, ∑ j, LinearMap.mulLeft ℂ (Φ.compRightComplexAlgEquiv (C (B (σ i j)))) ∘ₗ
      (trivializationAt W F (c i)).cutoffFrameCoeff (g i) (hg' i)
        (b.coord j).toContinuousLinearMap ∘ₗ
      P ∘ₗ (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ
  have hR : R ∈ classicalPseudodifferentialOperators m :=
    sum_mem fun i _ ↦ sum_mem fun j _ ↦ mulLeft_comp_mem_classicalPseudodifferentialOperators
      (cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators _ _ _ _
        hP s) _
  refine ⟨Φ.pushforwardOperator R,
    pushforwardOperator_mem_classicalPseudodifferentialOperators Φ hR, fun f hf ↦ ?_⟩
  -- On `f` supported in `K`, the entry is `C (B (P ((f ∘ Φ) s)))`, and `P ((f ∘ Φ) s)` expands in
  -- the cut-off frames.
  have hfs : (Φ.compRightComplexAlgEquiv f • s).tsupport ⊆ Φ ⁻¹' K := by
    refine (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ s).trans
      (inter_subset_left.trans ?_)
    rw [Φ.coe_compRightComplexAlgEquiv_apply f, ← Φ.coe_toHomeomorph, tsupport_comp_eq_preimage]
    exact preimage_mono hf
  have hPs (x : M) (hx : P (Φ.compRightComplexAlgEquiv f • s) x ≠ 0) : ∑ i, g i x ^ 2 = 1 :=
    hg1 x (hPK' _ hfs (by rw [ContMDiffSection.tsupport_def]; exact subset_closure hx))
  have hexp :=
    (P (Φ.compRightComplexAlgEquiv f • s)).eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection
      _ g hg' hPs b
  have hentry : sectionEntry t ψ hψ v t' χ hχ ℓ (B ∘ₗ P ∘ₗ A) f =
      C (B (P (Φ.compRightComplexAlgEquiv f • s))) := by
    rw [sectionEntry_apply_eq_cutoffFrameCoeff, LinearMap.comp_apply, LinearMap.comp_apply, hA]
  rw [hentry, hexp]
  ext y
  simp only [map_sum, hB, C, Bundle.Trivialization.cutoffFrameCoeff_smul_of_normedAlgebra,
    Diffeomorph.pushforwardOperator_apply_apply, R, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply,
    ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    Diffeomorph.compRightComplexAlgEquiv_apply, Φ.apply_symm_apply, σ]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- *Diffeomorphism invariance of the pseudodifferential operators between bundles.* Let
$`\Phi : M \to N` be a diffeomorphism, {lean}`A` a map from the sections of {lean}`E'` over
{lean}`N` to those of {lean}`E` over {lean}`M` with $`A(g s) = (g \circ \Phi)\, A(s)`, and {lean}`B`
a map from the sections of {lean}`F` over {lean}`M` to those of {lean}`F'` over {lean}`N` with
$`B(f h) = (f \circ \Phi^{-1})\, B(h)`, for all complex-valued smooth functions $`f` on {lean}`M`
and $`g` on {lean}`N`; for instance, the actions on sections of smooth bundle maps $`E' \to E` and
$`F \to F'` covering $`\Phi^{-1}` and {lean}`Φ`. If {lean}`E` and {lean}`F` have finite-dimensional
fibres and $`P : \Gamma(E) \to \Gamma(F)` is a classical pseudodifferential operator of order
{lean}`m`, then so is $`B \circ P \circ A : \Gamma(E') \to \Gamma(F')`. -/
theorem comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) s,
      A (g • s) = Φ.compRightComplexAlgEquiv g • A s)
    (hB : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) h,
      B (f • h) = Φ.symm.compRightComplexAlgEquiv f • B h) :
    B ∘ₗ P ∘ₗ A ∈ sectionClassicalPseudodifferentialOperators m := by
  have hBPA := (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1.comp_comp_of_map_smul
    Φ hA hB
  exact mem_sectionClassicalPseudodifferentialOperators_iff.2 ⟨hBPA, fun t _ ψ hψ v t' _ χ hχ ℓ ↦
    mem_classicalPseudodifferentialOperators_iff_forall_isCompact.2
      ⟨hBPA.sectionEntry t ψ hψ v t' χ hχ ℓ, fun _ hK ↦
        exists_mem_classicalPseudodifferentialOperators_sectionEntry_eq Φ hP hA hB t ψ hψ v t' χ
          hχ ℓ hK⟩⟩

/-- *Invariance under bundle isomorphisms covering a diffeomorphism.* Let $`\Phi : M \to N` be a
diffeomorphism, $`A : \Gamma(E') \simeq \Gamma(E)` with $`A(g s) = (g \circ \Phi)\, A(s)` and
$`B : \Gamma(F) \simeq \Gamma(F')` with $`B(f h) = (f \circ \Phi^{-1})\, B(h)`, for instance the
actions on sections of smooth bundle isomorphisms covering $`\Phi^{-1}` and {lean}`Φ`. If all four
bundles have finite-dimensional fibres, $`B \circ P \circ A` is a classical pseudodifferential
operator of order {lean}`m` exactly when {lean}`P` is. -/
theorem comp_comp_mem_sectionClassicalPseudodifferentialOperators_iff [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
    (A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯)
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) s,
      A (g • s) = Φ.compRightComplexAlgEquiv g • A s)
    (hB : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) h,
      B (f • h) = Φ.symm.compRightComplexAlgEquiv f • B h) :
    B.toLinearMap ∘ₗ P ∘ₗ A.toLinearMap ∈ sectionClassicalPseudodifferentialOperators m ↔
      P ∈ sectionClassicalPseudodifferentialOperators m := by
  refine ⟨fun h ↦ ?_, fun hP ↦
    comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul Φ hP hA hB⟩
  -- The inverses are semilinear over `Φ⁻¹`, and they undo `A` and `B`.
  have hP := comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul Φ.symm h
    (A := A.symm.toLinearMap) (B := B.symm.toLinearMap)
    (A.symm_map_smul_compRightComplexAlgEquiv hA)
    (B.symm_map_smul_compRightComplexAlgEquiv (Ψ := Φ.symm) hB)
  convert hP using 1
  ext s x
  simp

end TauCeti
