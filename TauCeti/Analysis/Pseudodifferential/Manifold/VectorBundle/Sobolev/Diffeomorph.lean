/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Semilinear
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Bundle maps covering diffeomorphisms acting on the Sobolev spaces of sections

Let $`\Phi : M \to N` be a diffeomorphism of manifolds modelled on $`\mathbb{R}^n`, and let
$`E \to M` and $`E' \to N` be smooth complex vector bundles with finite-dimensional fibres. A map
$`A` from the smooth sections of $`E'` to those of $`E` _covers_ $`\Phi` when

$`A(g s) = (g \circ \Phi) A(s)`

for every smooth complex-valued function $`g` on $`N`. For instance the pullback
$`s \mapsto s \circ \Phi` of sections ({name}`ContMDiffSection.pullback`, by
{name}`ContMDiffSection.pullback_smul_function_of_normedAlgebra`) covers $`\Phi`, and so does
$`s \mapsto \alpha \circ s \circ \Phi` for every smooth bundle map $`\alpha : \Phi^* E' \to E`; a
group acting on $`M` and, by fibrewise linear maps, on $`E` acts on the sections of $`E` by such
maps. This file shows that such maps act on the Sobolev spaces $`H^s(M; E)` of chart and frame data
({name}`TauCeti.sectionChartSobolevSpace`).

* *Transport of chart readings.* Chart and frame data of $`E` transport along a diffeomorphism
  $`\Psi : N \to M` to data of the pullback bundle $`\Psi^* E`: the charts $`\Psi \gg e_i`, the same
  cutoffs $`\psi_i`, the pulled-back trivializations and the functions $`\rho_i \circ \Psi`. The
  chart readings of the pullback $`u \circ \Psi` of a section in the transported data are those of
  $`u` ({name}`Diffeomorph.sectionChartReading_pullback`, in
  {module}`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.Pullback`).
* *The estimate.* If $`A` covers $`\Phi`, then $`u \mapsto (A u) \circ \Phi^{-1}` is linear over the
  smooth functions on $`N`, so it is a pseudodifferential operator of order $`0` from $`E'` to
  $`(\Phi^{-1})^* E`
  ({name}`TauCeti.mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul`). Its Sobolev
  estimate ({name}`TauCeti.exists_norm_sectionChartReading_apply_le`), read through the transported
  data, bounds the chart readings of $`A u` in any data of $`E` by those of $`u` in a chart
  partition of $`E'` ({forward}`TauCeti.exists_norm_sectionChartReading_apply_le_of_map_smul`).
* *The action.* A linear equivalence $`A` covering $`\Phi` therefore extends by continuity to an
  isomorphism $`H^s(N; E') \simeq_L H^s(M; E)` for every real $`s`
  ({forward}`LinearEquiv.sectionChartSobolevEquiv`), with inverse the extension of $`A^{-1}`, which
  covers $`\Phi^{-1}` ({forward}`LinearEquiv.sectionChartSobolevEquiv_symm`). These isomorphisms are
  functorial ({forward}`LinearEquiv.sectionChartSobolevEquiv_trans`) and commute with the inclusions
  $`H^s \subseteq H^r`
  ({forward}`LinearEquiv.sectionChartSobolevInclusion_comp_sectionChartSobolevEquiv`).
* *Intertwining operators.* If classical pseudodifferential operators $`P` on $`M` and $`P'` on $`N`
  satisfy $`P \circ A = B \circ P'` for equivalences $`A`, $`B` covering $`\Phi`, then their
  extensions $`H^s \to H^q` satisfy the same relation with the actions of $`A` and $`B`
  ({forward}`LinearEquiv.sectionChartSobolevExtension_comp_sectionChartSobolevEquiv`). In particular
  an operator invariant under a group acting on a bundle has extensions commuting with the action on
  the Sobolev spaces.

## Main definitions

* {forward}`LinearEquiv.sectionChartSobolevEquiv`: the isomorphism $`H^s(N; E') \simeq_L H^s(M; E)`
  extending a linear equivalence of smooth sections that covers a diffeomorphism $`M \to N`.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles over compact manifolds and their invariance under
  changes of charts and frames).
* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. *87* (1968),
  §5 (the action of a compact group on the Sobolev spaces of an equivariant bundle).
-/

public section

noncomputable section

open Bundle Set TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {E' : N → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ y, AddCommGroup (E' y)]
  [∀ y, Module ℝ (E' y)] [∀ y, Module ℂ (E' y)] [∀ y, TopologicalSpace (E' y)]
  [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]

/-! ### The Sobolev estimate for maps covering a diffeomorphism -/

namespace TauCeti

variable {Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ N}
  {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

variable (Φ A) in
/-- The operator $`u \mapsto (A u) \circ \Phi^{-1}` from the sections of {lean}`E'` to those of the
pullback of {lean}`E` along $`\Phi^{-1}`, both bundles over {lean}`N`. -/
private def pullbackSymmComp :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, ContinuousMap.ofClass Φ.symm.toContMDiffMap *ᵖ E⟯ where
  toFun u := (A u).pullback Φ.symm.toContMDiffMap
  map_add' u u' := by rw [map_add, ContMDiffSection.pullback_add]
  map_smul' c u := by
    rw [map_smul, RingHom.id_apply, ← ContMDiffSection.const_smul_of_normedAlgebra,
      ContMDiffSection.pullback_smul_function_of_normedAlgebra,
      ← ContMDiffSection.const_smul_of_normedAlgebra]
    -- The constant function `c` composed with `Φ⁻¹` is the constant function `c`, by unfolding
    -- `ContMDiffMap.comp` and `ContMDiffMap.const`.
    rfl

omit [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)] in
private theorem pullbackSymmComp_apply (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯) :
    pullbackSymmComp Φ A u = (A u).pullback Φ.symm.toContMDiffMap :=
  (rfl)

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N] [T2Space N]

/-- If $`A(g u) = (g \circ \Phi) A(u)`, then $`u \mapsto (A u) \circ \Phi^{-1}` is linear over the
smooth functions on {lean}`N`, so it is a pseudodifferential operator of order $`0`. -/
private theorem pullbackSymmComp_mem
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) u,
      A (g • u) = Φ.compRightComplexAlgEquiv g • A u) :
    pullbackSymmComp Φ A ∈ sectionClassicalPseudodifferentialOperators 0 := by
  refine mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul fun g u ↦ ?_
  rw [pullbackSymmComp_apply, pullbackSymmComp_apply, hA,
    ContMDiffSection.pullback_smul_function_of_normedAlgebra]
  congr 1
  ext y
  simp

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
  {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}
  {f : ν → OpenPartialHomeomorph N (CoordinateSpace n)}
  {hf : ∀ j, f j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N}
  {φ : ∀ j, 𝓓(⟨(f j).target, (f j).open_target⟩, ℝ)} {t' : ν → Trivialization V' (π V' E')}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), N; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ V'}

/-- *Maps covering a diffeomorphism are bounded on the Sobolev scale.* Let $`\Phi : M \to N` be a
diffeomorphism and {lean}`A` a map from the smooth sections of a bundle {lean}`E'` over {lean}`N` to
those of a bundle {lean}`E` over {lean}`M` with $`A(g u) = (g \circ \Phi) A(u)` for every smooth
function $`g` on {lean}`N`, such as $`u \mapsto \alpha \circ u \circ \Phi` for a smooth bundle map
$`\alpha : \Phi^* E' \to E`. Let $`\varphi_j` be cutoffs in charts $`f_j` of {lean}`N` whose
readings on {lean}`N` add up to $`1`, with trivializations $`t'_j` of {lean}`E'` and functions
$`\chi_j` supported in their base sets and equal to $`1` on
$`f_j^{-1}(\operatorname{supp}(\varphi_j))`. For any finitely many cutoffs $`\psi_i` in charts
$`e_i` of {lean}`M`, trivializations $`t_i` of {lean}`E` with cutoffs $`\rho_i`, and orders
$`q \le s`, there is a constant $`C` such that every smooth section $`u` of {lean}`E'` satisfies

$`\|(\psi_i \cdot (\rho_i b_k^*(t_i(A u)) \circ e_i^{-1}))_{ik}\|_{\bigoplus H^q} \le C \|(\varphi_j \cdot (\chi_j b'^*_l(t'_j(u)) \circ f_j^{-1}))_{jl}\|_{\bigoplus H^s}`.
-/
theorem exists_norm_sectionChartReading_apply_le_of_map_smul
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) u,
      A (g • u) = Φ.compRightComplexAlgEquiv g • A u)
    (hφ : ∀ y, ∑ j, (f j).cutoffPullback (hf j) (φ j) 1 y = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((f j).symm y) = 1) {q s : ℝ} (hq : q ≤ s) :
    ∃ C, ∀ u, ‖sectionChartReading he ψ t ρ hρ b q (A u)‖ ≤
      C * ‖sectionChartReading hf φ t' χ hχ b' s u‖ := by
  -- Read `A u` on `N` through `Φ⁻¹`: its readings in the data transported along `Φ⁻¹` are those
  -- of `A u`, and `u ↦ (A u) ∘ Φ⁻¹` has order `0`.
  obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_apply_le
    (he' := fun i ↦ Φ.symm.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl (he i)) (φ := ψ)
    (t' := fun i ↦ (t i).pullback (ContinuousMap.ofClass Φ.symm.toContMDiffMap))
    (χ := fun i ↦ (ρ i).comp Φ.symm.toContMDiffMap)
    (hχ := fun i ↦ Trivialization.tsupport_comp_subset_pullback_baseSet (hρ i)) (b' := b)
    (t := t') (hρ := hχ) (b := b') (pullbackSymmComp_mem hA) hφ hχφ ((sub_zero s).symm ▸ hq)
  refine ⟨C, fun u ↦ ?_⟩
  rw [← Φ.symm.sectionChartReading_pullback he ψ t ρ hρ b q (A u), ← pullbackSymmComp_apply]
  exact hC u

end TauCeti

/-! ### The action on the Sobolev spaces -/

namespace LinearEquiv

variable {Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ N}
  {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {L : Type*} [TopologicalSpace L] [ChartedSpace (CoordinateSpace n) L]
  {V'' : Type*} [NormedAddCommGroup V''] [NormedSpace ℂ V'']
  {E'' : L → Type*} [TopologicalSpace (TotalSpace V'' E'')] [∀ z, AddCommGroup (E'' z)]
  [∀ z, Module ℝ (E'' z)] [∀ z, Module ℂ (E'' z)] [∀ z, TopologicalSpace (E'' z)]
  [FiberBundle V'' E''] [VectorBundle ℝ V'' E''] [VectorBundle ℂ V'' E'']
  [ContMDiffVectorBundle ∞ V'' E'' 𝓘(ℝ, CoordinateSpace n)]
  {Ψ : L ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M}
  {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V'', E''⟯}

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
  [T2Space M] [T2Space N] [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
  {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}
  {f : ν → OpenPartialHomeomorph N (CoordinateSpace n)}
  {hf : ∀ j, f j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N}
  {φ : ∀ j, 𝓓(⟨(f j).target, (f j).open_target⟩, ℝ)} {t' : ν → Trivialization V' (π V' E')}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), N; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ V'}
  (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) u,
    A (g • u) = Φ.compRightComplexAlgEquiv g • A u)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ y, ∑ j, (f j).cutoffPullback (hf j) (φ j) 1 y = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((f j).symm y) = 1)

variable (A he ψ t ρ hρ b hf φ t' χ hχ b') in
/-- *Maps covering a diffeomorphism act on the Sobolev spaces.* Let $`\Phi : M \to N` be a
diffeomorphism and {lean}`A` a linear equivalence from the smooth sections of a bundle {lean}`E'`
over {lean}`N` to those of a bundle {lean}`E` over {lean}`M` with $`A(g u) = (g \circ \Phi) A(u)`
for the smooth functions $`g` on {lean}`N`, such as $`u \mapsto \alpha \circ u \circ \Phi` for a
smooth isomorphism of bundles $`\alpha : \Phi^* E' \to E`. For chart and frame data of {lean}`E` and
{lean}`E'` whose cutoffs add up to $`1` (so that {lean}`M` and {lean}`N` are compact), {lean}`A`
extends by continuity to an isomorphism $`H^s(N; E') \simeq_L H^s(M; E)` of the Sobolev spaces, for
every real order {lean}`s`. Its inverse is the extension of $`A^{-1}`
({forward}`LinearEquiv.sectionChartSobolevEquiv_symm`). -/
def sectionChartSobolevEquiv (s : ℝ) :
    sectionChartSobolevSpace hf φ t' χ hχ b' s ≃L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s :=
  A.extend (toSectionChartSobolevSpace hf φ t' χ hχ b' s)
    (toSectionChartSobolevSpace he ψ t ρ hρ b s)
    (sectionChartReading hf φ t' χ hχ b' s).denseRange_toRangeClosure
    (by
      simpa using (exists_norm_sectionChartReading_apply_le_of_map_smul (he := he) (ψ := ψ)
        (hρ := hρ) (b := b) (A := A.toLinearMap) hA hφ hχφ le_rfl))
    (sectionChartReading he ψ t ρ hρ b s).denseRange_toRangeClosure
    (by
      simpa using (exists_norm_sectionChartReading_apply_le_of_map_smul (he := hf) (ψ := φ)
        (hρ := hχ) (b := b') (A := A.symm.toLinearMap)
        (A.symm_map_smul_compRightComplexAlgEquiv hA) hψ hρψ le_rfl))

/-- On smooth sections the action of {lean}`A` on the Sobolev spaces is {lean}`A`. -/
@[simp]
theorem sectionChartSobolevEquiv_toSectionChartSobolevSpace {s : ℝ}
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯) :
    A.sectionChartSobolevEquiv he ψ t ρ hρ b hf φ t' χ hχ b' hA hψ hρψ hφ hχφ s
        (toSectionChartSobolevSpace hf φ t' χ hχ b' s u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s (A u) :=
  LinearEquiv.extend_eq _ _ _ _ _ _ _ u

/-- The inverse of the action of {lean}`A` on the Sobolev spaces is the action of $`A^{-1}`. -/
@[simp]
theorem sectionChartSobolevEquiv_symm {s : ℝ} :
    (A.sectionChartSobolevEquiv he ψ t ρ hρ b hf φ t' χ hχ b' hA hψ hρψ hφ hχφ s).symm =
      A.symm.sectionChartSobolevEquiv hf φ t' χ hχ b' he ψ t ρ hρ b
        (A.symm_map_smul_compRightComplexAlgEquiv hA) hφ hχφ hψ hρψ s := by
  refine ContinuousLinearEquiv.coe_injective (LinearMap.rangeClosure_ext _ fun u ↦ ?_)
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    sectionChartSobolevEquiv_toSectionChartSobolevSpace, ContinuousLinearEquiv.symm_apply_eq,
    sectionChartSobolevEquiv_toSectionChartSobolevSpace, apply_symm_apply]

/-- *The identity acts as the change of chart and frame data.* The identity of the smooth sections
of {lean}`E`, which covers the identity of {lean}`M`, acts from the Sobolev space of one choice of
chart and frame data for {lean}`E` to that of another as the isomorphism
{name}`TauCeti.sectionChartSobolevSpaceCongr`. For the same data on both sides this is the identity
({name}`LinearMap.rangeClosureCongr_self`). -/
@[simp]
theorem sectionChartSobolevEquiv_refl {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂]
    {c : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)} {r : ι₂ → Trivialization V (π V E)}
    [∀ i, MemTrivializationAtlas (r i)] {σ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hσ : ∀ i, tsupport (σ i) ⊆ (r i).baseSet} {d : Module.Basis κ₂ ℂ V}
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    (hσθ : ∀ i, ∀ y ∈ tsupport (θ i), σ i ((c i).symm y) = 1) {s : ℝ} :
    (LinearEquiv.refl ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯).sectionChartSobolevEquiv
        he ψ t ρ hρ b hc θ r σ hσ d (Φ := Diffeomorph.refl _ M ∞) (fun _ _ ↦ by simp)
        hψ hρψ hθ hσθ s =
      sectionChartSobolevSpaceCongr hc θ r σ hσ d he ψ t ρ hρ b hθ hσθ hψ hρψ s :=
  ContinuousLinearEquiv.coe_injective (LinearMap.rangeClosure_ext _ fun u ↦ by simp)

/-- *The action commutes with the inclusions* $`H^s \subseteq H^r` for $`r \le s`. -/
theorem sectionChartSobolevInclusion_comp_sectionChartSobolevEquiv {r s : ℝ} (h : r ≤ s) :
    sectionChartSobolevInclusion he ψ t ρ hρ b h ∘L
        (A.sectionChartSobolevEquiv he ψ t ρ hρ b hf φ t' χ hχ b' hA hψ hρψ hφ hχφ s :
          _ →L[ℂ] _) =
      (A.sectionChartSobolevEquiv he ψ t ρ hρ b hf φ t' χ hχ b' hA hψ hρψ hφ hχφ r :
          _ →L[ℂ] _) ∘L
        sectionChartSobolevInclusion hf φ t' χ hχ b' h :=
  LinearMap.rangeClosure_ext _ fun u ↦ by simp

/-- *The action is functorial.* If {lean}`A` covers $`\Phi : M \to N` and {lean}`B` covers
$`\Psi : L \to M`, then acting on the Sobolev spaces by {lean}`A` and then by {lean}`B` is acting by
$`B \circ A`, which covers $`\Phi \circ \Psi`. -/
@[simp]
theorem sectionChartSobolevEquiv_trans [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ L] [T2Space L]
    [FiniteDimensional ℂ V''] {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂]
    {c : ι₂ → OpenPartialHomeomorph L (CoordinateSpace n)}
    {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ L}
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)} {r : ι₂ → Trivialization V'' (π V'' E'')}
    [∀ i, MemTrivializationAtlas (r i)] {σ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), L; ℝ⟯}
    {hσ : ∀ i, tsupport (σ i) ⊆ (r i).baseSet} {d : Module.Basis κ₂ ℂ V''}
    (hB : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
      B (g • u) = Ψ.compRightComplexAlgEquiv g • B u)
    (hθ : ∀ z, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 z = 1)
    (hσθ : ∀ i, ∀ y ∈ tsupport (θ i), σ i ((c i).symm y) = 1) {s : ℝ} :
    (A.sectionChartSobolevEquiv he ψ t ρ hρ b hf φ t' χ hχ b' hA hψ hρψ hφ hχφ s).trans
        (B.sectionChartSobolevEquiv hc θ r σ hσ d he ψ t ρ hρ b hB hθ hσθ hψ hρψ s) =
      (A.trans B).sectionChartSobolevEquiv hc θ r σ hσ d hf φ t' χ hχ b'
        (A.trans_map_smul_compRightComplexAlgEquiv hA hB) hθ hσθ hφ hχφ s :=
  ContinuousLinearEquiv.coe_injective (LinearMap.rangeClosure_ext _ fun u ↦ by simp)

/-! ### Intertwining operators -/

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
  {F' : N → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ y, AddCommGroup (F' y)]
  [∀ y, Module ℝ (F' y)] [∀ y, Module ℂ (F' y)] [∀ y, TopologicalSpace (F' y)]
  [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)]
  {C : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {ι₂ κ₂ ν₂ μ₂ : Type*} [Fintype ι₂] [Fintype κ₂] [Fintype ν₂] [Fintype μ₂]
  {c : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)} {r : ι₂ → Trivialization W (π W F)}
  [∀ i, MemTrivializationAtlas (r i)] {σ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hσ : ∀ i, tsupport (σ i) ⊆ (r i).baseSet} {d : Module.Basis κ₂ ℂ W}
  {c' : ν₂ → OpenPartialHomeomorph N (CoordinateSpace n)}
  {hc' : ∀ j, c' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N}
  {θ' : ∀ j, 𝓓(⟨(c' j).target, (c' j).open_target⟩, ℝ)} {r' : ν₂ → Trivialization W' (π W' F')}
  [∀ j, MemTrivializationAtlas (r' j)] {σ' : ν₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), N; ℝ⟯}
  {hσ' : ∀ j, tsupport (σ' j) ⊆ (r' j).baseSet} {d' : Module.Basis μ₂ ℂ W'}
  (hC : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) u,
    C (g • u) = Φ.compRightComplexAlgEquiv g • C u)
  (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
  (hσθ : ∀ i, ∀ y ∈ tsupport (θ i), σ i ((c i).symm y) = 1)
  (hθ' : ∀ y, ∑ j, (c' j).cutoffPullback (hc' j) (θ' j) 1 y = 1)
  (hσθ' : ∀ j, ∀ y ∈ tsupport (θ' j), σ' j ((c' j).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
  {m : ℝ}

/-- *Intertwined operators have intertwined extensions.* Let $`P : \Gamma(E) \to \Gamma(F)` on
{lean}`M` and $`P' : \Gamma(E') \to \Gamma(F')` on {lean}`N` be classical pseudodifferential
operators of order {lean}`m`, and let $`A : \Gamma(E') \simeq \Gamma(E)` and
$`C : \Gamma(F') \simeq \Gamma(F)` cover a diffeomorphism $`\Phi : M \to N`, with
$`P \circ A = C \circ P'`. Then the extensions $`H^s \to H^q`, $`q \le s - m`, of {lean}`P` and
{lean}`P'` satisfy the same relation with the actions of {lean}`A` and {lean}`C` on the Sobolev
spaces. For $`M = N`, $`E' = E`, $`F' = F` and $`P' = P`, this says that the extension of an
operator invariant under maps covering a diffeomorphism commutes with their action on the Sobolev
spaces. -/
theorem sectionChartSobolevExtension_comp_sectionChartSobolevEquiv
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPAC : P ∘ₗ A.toLinearMap = C.toLinearMap ∘ₗ P') {s q : ℝ} (hq : q ≤ s - m) :
    sectionChartSobolevExtension he ψ t ρ hρ b hc θ r σ hσ d P s q ∘L
        (A.sectionChartSobolevEquiv he ψ t ρ hρ b hf φ t' χ hχ b' hA hψ hρψ hφ hχφ s :
          _ →L[ℂ] _) =
      (C.sectionChartSobolevEquiv hc θ r σ hσ d hc' θ' r' σ' hσ' d' hC hθ hσθ hθ' hσθ' q :
          _ →L[ℂ] _) ∘L
        sectionChartSobolevExtension hf φ t' χ hχ b' hc' θ' r' σ' hσ' d' P' s q :=
  LinearMap.rangeClosure_ext _ fun u ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      sectionChartSobolevEquiv_toSectionChartSobolevSpace,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ hq,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP' hφ hχφ hq]
    exact congrArg _ (LinearMap.congr_fun hPAC u)

end LinearEquiv
