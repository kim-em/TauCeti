/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Analysis.LocallyConvex.HahnBanach
import scripts.DocRoles

set_option doc.verso true

/-!
# Precomposition by a continuous linear map

Mathlib bundles precomposition by a fixed continuous linear map as a continuous linear map
{name}`ContinuousLinearMap.precomp`, which needs {name}`ContinuousConstSMul` on the target. This
file records that the underlying map is continuous for the topology of bounded convergence without
that assumption, that the bundled maps satisfy the identity and composition laws of a contravariant
functor (with target $`G = \mathbb{k}` these are the functoriality laws of the continuous dual),
identifies {name}`ContinuousLinearEquiv.arrowCongr` along the identity on the target with
precomposition, and records naturality of canonical evaluation {name}`ContinuousLinearMap.applyₗ`
and evaluation-compatible maps under double precomposition
($`\operatorname{precomp}(G, \operatorname{precomp}(G, u))`). For a left inverse $`P` of $`i`, it
identifies the maps vanishing on the range of $`i`, the kernel of $`\operatorname{precomp}(G, i)`,
with the maps on $`\ker P`. For $`P \circ i = 0` with $`\ker P` inside the range of $`i`, on a
finite-dimensional space, the maps vanishing on the range of $`i` are those factoring through $`P`.

## Main results

* {forward}`ContinuousLinearMap.mem_ker_precomp_iff`: a map lies in the kernel of precomposition by
  $`T` exactly when it vanishes on every $`T(x)`.
* {forward}`ContinuousLinearMap.continuous_precomp`: for $`L`, a continuous $`\mathbb{k}`-linear map
  from $`E` to $`F`, the map $`f \mapsto f \circ L` on the space of continuous $`\mathbb{k}`-linear
  maps from $`F` to $`G` is continuous.
* {forward}`ContinuousLinearMap.precomp_id`, {forward}`ContinuousLinearMap.precomp_comp`:
  precomposition by the identity is the identity, and precomposition reverses composition.
* {forward}`ContinuousLinearMap.applyₗ_comp_precomp`,
  {forward}`ContinuousLinearMap.precomp_precomp_comp_applyₗ`: naturality of canonical evaluation
  with respect to the double strong transpose.
* {forward}`ContinuousLinearMap.precomp_precomp_comp_of_forall_apply_eq`,
  {forward}`ContinuousLinearMap.symm_comp_precomp_precomp_comp_of_forall_apply_eq`: intertwining and
  recovery of a continuous linear map $`u : E \to F` from maps agreeing pointwise with canonical
  evaluation.
* {forward}`ContinuousLinearMap.kerPrecompEquivOfLeftInverse`: for $`P \circ i = id`, restriction to
  $`\ker P` is an isomorphism from the kernel of $`\operatorname{precomp}(G, i)` onto the space of
  continuous $`\mathbb{k}`-linear maps from $`\ker P` to $`G`; its inverse extends along
  {name}`ContinuousLinearMap.projKerOfRightInverse`.
* {forward}`ContinuousLinearMap.disjoint_ker_precomp_range_precomp`: for $`P \circ i = id`, the
  kernel of $`\operatorname{precomp}(G, i)` meets the range of $`\operatorname{precomp}(G, P)`
  trivially.
* {forward}`ContinuousLinearMap.range_precomp_eq_ker_precomp`: for $`P \circ i = 0` and
  $`\ker P \subseteq \operatorname{range}(i)` on a finite-dimensional normed space, the range of
  $`\operatorname{precomp}(G, P)` is the kernel of $`\operatorname{precomp}(G, i)`.
* {forward}`ContinuousLinearEquiv.toContinuousLinearMap_arrowCongr_refl`: the map obtained from $`e`
  by {name}`ContinuousLinearEquiv.arrowCongr` along the identity on $`G` is
  {name}`ContinuousLinearMap.precomp` with target $`G` applied to the inverse
  {name}`ContinuousLinearEquiv.symm` of $`e`, viewed as a continuous linear map via
  {name}`ContinuousLinearEquiv.toContinuousLinearMap`.
* {forward}`ContinuousLinearEquiv.arrowCongr_refl_apply_of_forall_apply_eq`,
  {forward}`ContinuousLinearEquiv.toLinearMap_arrowCongr_refl_of_forall_apply_eq`: when $`e` agrees
  pointwise with canonical evaluation, {name}`ContinuousLinearEquiv.arrowCongr` applied to $`e` and
  the identity {name}`ContinuousLinearEquiv.refl` of $`G` over 𝕜 (written e.arrowCongr (.refl 𝕜 G))
  agrees with canonical evaluation on the space of continuous $`\mathbb{k}`-linear maps from $`E` to
  $`G` (for $`G = \mathbb{k}`, the strong-dual reflexivity of Bourbaki, *Topological Vector Spaces*,
  Chapter IV, §3, no. 3).

## References

* N. Bourbaki, _Topological Vector Spaces_, Chapter IV, §3, no. 3.
-/

public section

namespace ContinuousLinearMap

/-- A continuous semilinear map belongs to the kernel of precomposition by {lean}`T` exactly when
it vanishes on the image of {lean}`T`. -/
theorem mem_ker_precomp_iff {𝕜₁ 𝕜₂ 𝕜₃ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [NormedField 𝕜₃] {σ : 𝕜₁ →+* 𝕜₂} {τ : 𝕜₂ →+* 𝕜₃} {ρ : 𝕜₁ →+* 𝕜₃}
    [RingHomCompTriple σ τ ρ] [RingHomSurjective σ] [RingHomIsometric σ] {E F G : Type*}
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜₁ E]
    [AddCommGroup F] [TopologicalSpace F] [Module 𝕜₂ F]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [Module 𝕜₃ G]
    [ContinuousConstSMul 𝕜₃ G] {T : E →SL[σ] F} {f : F →SL[τ] G} :
    f ∈ (precomp G T : (F →SL[τ] G) →L[𝕜₃] E →SL[ρ] G).ker ↔ ∀ x, f (T x) = 0 := by
  simp only [LinearMap.mem_ker, coe_coe, ContinuousLinearMap.ext_iff, precomp_apply, comp_apply,
    zero_apply]

variable {𝕜 E F G : Type*} [NormedField 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [Module 𝕜 G]

/-- Precomposition by a fixed continuous linear map is continuous for the topology of bounded
convergence. This is the argument of {name}`ContinuousLinearMap.precomp`, without the bundling that
needs {name}`ContinuousConstSMul`. -/
theorem continuous_precomp (L : E →L[𝕜] F) :
    Continuous fun f : F →L[𝕜] G ↦ f.comp L := by
  let : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  refine isUniformEmbedding_toUniformOnFun.isEmbedding.continuous_iff.2 ?_
  have hmaps : Set.MapsTo (L '' ·) { S | Bornology.IsVonNBounded 𝕜 S }
      { S | Bornology.IsVonNBounded 𝕜 S } := fun _ hS ↦ hS.image L
  exact (UniformOnFun.precomp_uniformContinuous hmaps).continuous.comp
    isUniformEmbedding_toUniformOnFun.isEmbedding.continuous

section Functoriality

variable [ContinuousConstSMul 𝕜 G]

/-- Precomposition by the identity map is the identity map. -/
@[simp]
theorem precomp_id :
    precomp G (ContinuousLinearMap.id 𝕜 E) = ContinuousLinearMap.id 𝕜 (E →L[𝕜] G) := by
  ext f x
  simp

/-- Precomposition reverses composition. -/
@[simp]
theorem precomp_comp {H : Type*} [AddCommGroup H] [TopologicalSpace H] [Module 𝕜 H]
    (T : E →L[𝕜] F) (S : F →L[𝕜] H) :
    precomp G (S.comp T) =
      (precomp G T : (F →L[𝕜] G) →L[𝕜] E →L[𝕜] G).comp (precomp G S) := by
  ext f x
  simp

/-- Precomposition reverses a continuous linear splitting. -/
theorem _root_.Function.LeftInverse.precomp {P : E →L[𝕜] F} {J : F →L[𝕜] E}
    (hPJ : Function.LeftInverse P J) :
    Function.LeftInverse (precomp G J : (E →L[𝕜] G) →L[𝕜] F →L[𝕜] G)
      (precomp G P) := by
  intro v
  ext x
  simp only [precomp_apply, comp_apply, hPJ x]

end Functoriality

section ApplyLinear

variable [ContinuousSMul 𝕜 E] [ContinuousSMul 𝕜 F] [ContinuousConstSMul 𝕜 G]

/-- *Naturality of canonical evaluation.* Composing canonical evaluation at {lean}`x` with
$`\operatorname{precomp}(G, u)` gives canonical evaluation at {lean}`u x`. Together with
{name}`precomp_apply`, this lets {tactic}`simp` reduce
{lean}`precomp G (precomp G u) (applyₗ G (RingHom.id 𝕜) x)` to
{lean}`applyₗ G (RingHom.id 𝕜) (u x)`. -/
@[simp]
theorem applyₗ_comp_precomp (u : E →L[𝕜] F) (x : E) :
    (applyₗ G (RingHom.id 𝕜) x).comp (precomp G u) = applyₗ G (RingHom.id 𝕜) (u x) := by
  ext ψ
  simp

/-- Linear-map form of the naturality of canonical evaluation under
$`\operatorname{precomp}(G, \operatorname{precomp}(G, u))`. -/
theorem precomp_precomp_comp_applyₗ (u : E →L[𝕜] F) :
    (precomp G (precomp G u)).toLinearMap.comp (applyₗ G (RingHom.id 𝕜)) =
      (applyₗ G (RingHom.id 𝕜)).comp u.toLinearMap := by
  ext x ψ
  simp

end ApplyLinear

section EvaluationMaps

variable [ContinuousConstSMul 𝕜 G]

/-- Any two continuous linear maps {lean}`E → (E →L[𝕜] G) →L[𝕜] G` and
{lean}`F → (F →L[𝕜] G) →L[𝕜] G` that agree pointwise with canonical evaluation intertwine
{lean}`u : E →L[𝕜] F` with its double transpose
$`\operatorname{precomp}(G, \operatorname{precomp}(G, u))`; for $`G = \mathbb{k}` these are maps
into the strong biduals. -/
theorem precomp_precomp_comp_of_forall_apply_eq (u : E →L[𝕜] F)
    {e₁ : E →L[𝕜] (E →L[𝕜] G) →L[𝕜] G} {e₂ : F →L[𝕜] (F →L[𝕜] G) →L[𝕜] G}
    (he₁ : ∀ x (φ : E →L[𝕜] G), e₁ x φ = φ x)
    (he₂ : ∀ y (ψ : F →L[𝕜] G), e₂ y ψ = ψ y) :
    (precomp G (precomp G u)).comp e₁ = e₂.comp u := by
  ext x ψ
  simp [he₁, he₂]

/-- When {lean}`E` and {lean}`F` carry topological linear isomorphisms with
{lean}`(E →L[𝕜] G) →L[𝕜] G` and {lean}`(F →L[𝕜] G) →L[𝕜] G` (for $`G = \mathbb{k}`, their strong
biduals) agreeing with canonical evaluation, conjugating the double transpose
$`\operatorname{precomp}(G, \operatorname{precomp}(G, u))` by these isomorphisms recovers {lean}`u`.
-/
theorem symm_comp_precomp_precomp_comp_of_forall_apply_eq (u : E →L[𝕜] F)
    {e₁ : E ≃L[𝕜] (E →L[𝕜] G) →L[𝕜] G} {e₂ : F ≃L[𝕜] (F →L[𝕜] G) →L[𝕜] G}
    (he₁ : ∀ x (φ : E →L[𝕜] G), e₁ x φ = φ x)
    (he₂ : ∀ y (ψ : F →L[𝕜] G), e₂ y ψ = ψ y) :
    e₂.symm.toContinuousLinearMap.comp
      ((precomp G (precomp G u)).comp e₁.toContinuousLinearMap) = u :=
  ((e₂.eq_toContinuousLinearMap_symm_comp u
    ((precomp G (precomp G u)).comp e₁.toContinuousLinearMap)).2
    (precomp_precomp_comp_of_forall_apply_eq u he₁ he₂).symm).symm

end EvaluationMaps

section LeftInverse

variable [ContinuousConstSMul 𝕜 G]

/-- For a left inverse {lean}`P` of {lean}`i`, the maps vanishing on the range of {lean}`i` meet the
maps factoring through {lean}`P` trivially: if $`l \circ P` vanishes on the range of {lean}`i`, then
$`l = l \circ P \circ i = 0`. -/
theorem disjoint_ker_precomp_range_precomp {i : E →L[𝕜] F} {P : F →L[𝕜] E}
    (h : Function.LeftInverse P i) :
    Disjoint (precomp G i : (F →L[𝕜] G) →L[𝕜] E →L[𝕜] G).ker
      (precomp G P : (E →L[𝕜] G) →L[𝕜] F →L[𝕜] G).range := by
  rw [Submodule.disjoint_def]
  rintro _ hν ⟨l, rfl⟩
  have hl : l = 0 := by
    ext y
    simpa [h y] using mem_ker_precomp_iff.1 hν y
  simp [hl]

variable [IsTopologicalAddGroup F]

variable (G) in
/-- For a left inverse {lean}`P` of {lean}`i`, restriction to $`\ker P` identifies the maps
vanishing on the range of {lean}`i` with the maps on $`\ker P`. The inverse extends a map on
$`\ker P` along the projection {name}`ContinuousLinearMap.projKerOfRightInverse` of {lean}`F` onto
$`\ker P` along the range of {lean}`i`. For $`G = \mathbb{k}`, this identifies the annihilator of
the range of {lean}`i` with the continuous dual of $`\ker P`.
-/
noncomputable def kerPrecompEquivOfLeftInverse (i : E →L[𝕜] F) (P : F →L[𝕜] E)
    (h : Function.LeftInverse P i) :
    (precomp G i : (F →L[𝕜] G) →L[𝕜] E →L[𝕜] G).ker ≃L[𝕜] (P.ker →L[𝕜] G) :=
  .ofContinuousLinearMap ((precomp G P.ker.subtypeL).comp (Submodule.subtypeL _))
    ((precomp G (P.projKerOfRightInverse i h)).codRestrict _ fun l ↦ by
      rw [mem_ker_precomp_iff]
      intro y
      simp)
    (by
      ext l ⟨m, hm⟩
      have hm' : P m = 0 := LinearMap.mem_ker.1 hm
      simp only [coe_comp, Function.comp_apply, coe_codRestrict_apply, Submodule.subtypeL_apply,
        precomp_apply, id_apply]
      congr 1
      ext
      simp [hm'])
    (by
      ext ν y
      simp [mem_ker_precomp_iff.1 ν.property (P y)])

/-- {name}`ContinuousLinearMap.kerPrecompEquivOfLeftInverse` restricts a map to $`\ker P`. -/
@[simp]
theorem kerPrecompEquivOfLeftInverse_apply {i : E →L[𝕜] F} {P : F →L[𝕜] E}
    (h : Function.LeftInverse P i)
    (ν : (precomp G i : (F →L[𝕜] G) →L[𝕜] E →L[𝕜] G).ker) (m : P.ker) :
    kerPrecompEquivOfLeftInverse G i P h ν m = (ν : F →L[𝕜] G) m :=
  (rfl)

/-- The inverse of {name}`ContinuousLinearMap.kerPrecompEquivOfLeftInverse` extends a map on
$`\ker P` along the projection onto $`\ker P` along the range of {lean}`i`. -/
@[simp]
theorem coe_kerPrecompEquivOfLeftInverse_symm_apply {i : E →L[𝕜] F} {P : F →L[𝕜] E}
    (h : Function.LeftInverse P i) (l : P.ker →L[𝕜] G) :
    ((kerPrecompEquivOfLeftInverse G i P h).symm l : F →L[𝕜] G) =
      l.comp (P.projKerOfRightInverse i h) :=
  (rfl)

/-- Restricting a map {lean}`ν` to $`\ker P` and extending it back along the projection onto
$`\ker P` along the range of {lean}`i` gives $`\nu - \nu \circ i \circ P`. -/
theorem coe_kerPrecompEquivOfLeftInverse_symm_comp_subtypeL {i : E →L[𝕜] F} {P : F →L[𝕜] E}
    (h : Function.LeftInverse P i) (ν : F →L[𝕜] G) :
    ((kerPrecompEquivOfLeftInverse G i P h).symm (ν.comp P.ker.subtypeL) : F →L[𝕜] G) =
      ν - (ν.comp i).comp P := by
  ext y
  simp

end LeftInverse

section Exact

variable {𝕜 E F M G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]
  [NormedAddCommGroup M] [NormedSpace 𝕜 M] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- *Precomposition is exact.* Let $`i : F \to E` and $`P : E \to M` satisfy $`P \circ i = 0`, with
$`\ker P` inside the range of {lean}`i` and {lean}`E` finite-dimensional. Then the maps $`E \to G`
vanishing on the range of {lean}`i` are exactly the maps $`a \circ P`: the range of
$`\operatorname{precomp}(G, P)` is the kernel of $`\operatorname{precomp}(G, i)`. A map vanishing on
$`\ker P` factors through {lean}`P` onto its finite-dimensional range, and the factor extends to
{lean}`M` by the Hahn–Banach theorem. -/
theorem range_precomp_eq_ker_precomp {i : F →L[𝕜] E} {P : E →L[𝕜] M} (hPi : P.comp i = 0)
    (hker : P.ker ≤ i.range) :
    (precomp G P : (M →L[𝕜] G) →L[𝕜] E →L[𝕜] G).range =
      (precomp G i : (E →L[𝕜] G) →L[𝕜] F →L[𝕜] G).ker := by
  ext η
  refine ⟨?_, fun hη ↦ ?_⟩
  · rintro ⟨a, rfl⟩
    exact mem_ker_precomp_iff.2 fun y ↦ by simp [← comp_apply P i, hPi]
  · -- `η` vanishes on `ker P`, so it is `η ∘ s` on the range of `P`, for a linear right inverse `s`
    -- of `P`.
    set p := (P : E →ₗ[𝕜] M).rangeRestrict
    obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
    have hηs (x : E) : η (s (p x)) = η x := by
      have hP : P (s (p x) - x) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val (LinearMap.congr_fun hs (p x))
      obtain ⟨y, hy⟩ := hker hP
      rw [← sub_eq_zero, ← map_sub, ← hy]
      exact mem_ker_precomp_iff.1 hη y
    -- The range of `P` is finite-dimensional, so `η ∘ s` is continuous and extends to `M`.
    obtain ⟨g, hg⟩ := (LinearMap.toContinuousLinearMap
      ((η : E →ₗ[𝕜] G) ∘ₗ s)).exist_extension_of_finiteDimensional_range
    refine ⟨g, ContinuousLinearMap.ext fun x ↦ ?_⟩
    rw [coe_coe, precomp_apply, comp_apply]
    exact (DFunLike.congr_fun hg (p x)).symm.trans (hηs x)

end Exact

end ContinuousLinearMap

namespace ContinuousLinearEquiv

variable {𝕜 E F G : Type*} [NormedField 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [Module 𝕜 G] [ContinuousConstSMul 𝕜 G]

/-- {lean}`e.arrowCongr (.refl 𝕜 G)` as a continuous linear map is precomposition with
{lean}`e.symm`. -/
@[simp]
theorem toContinuousLinearMap_arrowCongr_refl (e : E ≃L[𝕜] F) :
    (e.arrowCongr (ContinuousLinearEquiv.refl 𝕜 G)).toContinuousLinearMap =
      ContinuousLinearMap.precomp G e.symm.toContinuousLinearMap := by
  ext f x
  simp

/-- If {lean}`e : E ≃L[𝕜] (E →L[𝕜] G) →L[𝕜] G` agrees pointwise with canonical evaluation, then
{lean}`e.arrowCongr (.refl 𝕜 G)` agrees pointwise with canonical evaluation on {lean}`E →L[𝕜] G`.
For $`G = \mathbb{k}`, {lean}`e` is a strong-bidual isomorphism and {lean}`e.arrowCongr (.refl 𝕜 𝕜)`
is the inverse of its strong transpose. -/
theorem arrowCongr_refl_apply_of_forall_apply_eq (e : E ≃L[𝕜] (E →L[𝕜] G) →L[𝕜] G)
    (he : ∀ x (φ : E →L[𝕜] G), e x φ = φ x) (φ : E →L[𝕜] G) (Ψ : (E →L[𝕜] G) →L[𝕜] G) :
    e.arrowCongr (.refl 𝕜 G) φ Ψ = Ψ φ := by
  rw [arrowCongr_apply, refl_apply, ← he (e.symm Ψ) φ, e.apply_symm_apply]

/-- If {lean}`e : E ≃L[𝕜] (E →L[𝕜] G) →L[𝕜] G` agrees pointwise with canonical evaluation, then the
underlying linear map of {lean}`e.arrowCongr (.refl 𝕜 G)` is canonical evaluation on
{lean}`E →L[𝕜] G`; for $`G = \mathbb{k}`, the inverse of the strong transpose of a canonical bidual
isomorphism is the canonical bidual evaluation map of {lean}`StrongDual 𝕜 E`. -/
theorem toLinearMap_arrowCongr_refl_of_forall_apply_eq [ContinuousSMul 𝕜 (E →L[𝕜] G)]
    (e : E ≃L[𝕜] (E →L[𝕜] G) →L[𝕜] G) (he : ∀ x (φ : E →L[𝕜] G), e x φ = φ x) :
    (e.arrowCongr (.refl 𝕜 G)).toLinearMap = ContinuousLinearMap.applyₗ G (RingHom.id 𝕜) := by
  ext φ Ψ
  exact e.arrowCongr_refl_apply_of_forall_apply_eq he φ Ψ

end ContinuousLinearEquiv
