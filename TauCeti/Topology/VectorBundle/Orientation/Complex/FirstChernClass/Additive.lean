/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Tensor
import TauCeti.Topology.FiberBundle.Prod
import TauCeti.Topology.VectorBundle.Determinant.Prod
import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
import TauCeti.Topology.VectorBundle.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# Additivity of the first Chern class

Let $`L_1` and $`L_2` be complex line bundles over an arbitrary topological space $`B`. Then

$`c_1(L_1 \otimes L_2) = c_1(L_1) + c_1(L_2)` in $`H^2(B; \mathbb{Z})`

({forward}`TauCeti.firstChernClass_tensorProduct_eq_add`), and consequently, for complex vector
bundles $`E_1` and $`E_2` of any ranks over $`B`, the Whitney sum formula

$`c_1(E_1 \oplus E_2) = c_1(E_1) + c_1(E_2)`

holds ({forward}`TauCeti.firstChernClass_prod_eq_add`). No hypothesis on $`B` is needed: neither
paracompactness, nor a classifying map, nor a manifold structure. In particular it applies as it
stands to the complex vector bundles $`\operatorname{Fiber}(J)` of continuous complex structures on
real bundles
({name (scope := "TauCeti.Topology.VectorBundle.Complex.Structure")}`TauCeti.Bundle.ContinuousComplexStructure`),
the form in which it enters the adjunction formula for embedded pseudoholomorphic curves.

*The tensor product.* Additivity is already known for lines with continuous sections whose zero sets
are disjoint and closed ({name}`TauCeti.firstChernClass_tensorProduct_eq_add_of_disjoint`). Such
sections need not exist on $`B`, but they do after pulling back to the nonzero vectors
$`E_0 = E \setminus 0` of the direct sum $`E = L_1 \oplus L_2`, along the restriction
$`\pi_0 : E_0 \to B` of the projection. There $`\pi_0^* L_1` and $`\pi_0^* L_2` carry the
tautological sections $`(v, w) \mapsto v` and $`(v, w) \mapsto w`, which have no common zero since
$`(v, w) \ne 0`. Their zero sets are closed, because the zero sections of $`L_1` and $`L_2` are. By
naturality of $`c_1` under pullback ({name}`TauCeti.firstChernClass_pullback`,
{name}`TauCeti.firstChernClass_tensorProduct_pullback`), additivity holds after applying $`\pi_0^*`:

$`\pi_0^* c_1(L_1 \otimes L_2) = \pi_0^* (c_1(L_1) + c_1(L_2))`.

It remains to see that $`\pi_0^* : H^2(B) \longrightarrow H^2(E_0)` is injective. This holds below
the rank of any real vector bundle
({name}`TauCeti.injective_singularCohomologyMap_zeroSectionComplProjHom`): in the exact sequence
$`H^2(E, E_0) \longrightarrow H^2(B) \longrightarrow H^2(E_0)` of the Thom pair the relative group
vanishes, and $`E` has real rank four. No classifying space is used.

*The Whitney sum formula.* The first Chern class of a complex vector bundle is that of its
determinant line ({name}`TauCeti.firstChernClass_detBundle`), and the determinant line of a direct
sum is the tensor product of the determinant lines,
$`\det (E_1 \oplus E_2) \simeq \det E_1 \otimes \det E_2` ({name}`TauCeti.DetBundle.prodEquiv`,
continuous on total spaces by {name}`TauCeti.DetBundle.continuous_prodEquiv`). So the Whitney sum
formula is the additivity above for the lines $`\det E_1` and $`\det E_2`.

These are the identities by which the first Chern classes of the bundles built from line bundles by
tensor products and direct sums are computed, such as the determinant line
$`K^{-1} \otimes E \otimes E` of a $`\mathrm{Spin}^c` structure twisted by a line $`E`, or the line
$`K \otimes E^{-1}` of its charge conjugate. In particular, for lines $`E` over a space $`X` and
$`U` over $`B`, a continuous map $`g : B \to X` and a line $`D \simeq g^* E \otimes U`,
$`c_1(D) = g^* c_1(E) + c_1(U)` ({forward}`TauCeti.firstChernClass_eq_singularCohomologyMap_add`).

## Main results

* {forward}`TauCeti.firstChernClass_tensorProduct_eq_add`:
  $`c_1(L_1 \otimes L_2) = c_1(L_1) + c_1(L_2)` for complex line bundles over any base.
* {forward}`TauCeti.firstChernClass_prod_eq_add`: $`c_1(E_1 \oplus E_2) = c_1(E_1) + c_1(E_2)` for
  complex vector bundles over any base.
* {forward}`TauCeti.firstChernClass_eq_singularCohomologyMap_add`: $`c_1(D) = g^* c_1(E) + c_1(U)`
  for a line $`D \simeq g^* E \otimes U` twisted by the pullback of a line $`E` along a continuous
  map $`g`.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §12 (the exact sequence of the pair $`(E, E_0)`) and §14 (the Whitney product
  formula for Chern classes).
* R. Bott, L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics 82,
  Springer (1982), §20 (the first Chern class of a tensor product of line bundles).
-/

public section

noncomputable section

open Bundle CategoryTheory Module
open scoped TensorProduct

namespace TauCeti

variable {B : Type} [TopologicalSpace B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {E₁ : B → Type} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [VectorBundle ℂ F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₂ : B → Type} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle ℂ F₂ E₂]

/-- On the nonzero vectors $`E_0` of $`E_1 \oplus E_2`, the pullbacks of the lines {lean}`E₁` and
{lean}`E₂` along the projection $`\pi_0 : E_0 \to B` have the tautological sections
$`(v, w) \mapsto v` and $`(v, w) \mapsto w`, whose zero sets are closed and disjoint, so $`c_1` of
their tensor product is additive. -/
private lemma firstChernClass_tensorProduct_pullback_zeroSectionComplProj_eq_add
    (hF₁ : finrank ℂ F₁ = 1) (hF₂ : finrank ℂ F₂ = 1)
    [∀ v, TopologicalSpace ((⇑(zeroSectionComplProj (F₁ × F₂) (E₁ ×ᵇ E₂)) *ᵖ E₁) v ⊗[ℂ]
      (⇑(zeroSectionComplProj (F₁ × F₂) (E₁ ×ᵇ E₂)) *ᵖ E₂) v)]
    [∀ v, IsModuleTopology ℂ ((⇑(zeroSectionComplProj (F₁ × F₂) (E₁ ×ᵇ E₂)) *ᵖ E₁) v ⊗[ℂ]
      (⇑(zeroSectionComplProj (F₁ × F₂) (E₁ ×ᵇ E₂)) *ᵖ E₂) v)] :
    firstChernClass (ProjectiveTensor ℂ F₁ F₂)
        (fun v ↦ (⇑(zeroSectionComplProj (F₁ × F₂) (E₁ ×ᵇ E₂)) *ᵖ E₁) v ⊗[ℂ]
          (⇑(zeroSectionComplProj (F₁ × F₂) (E₁ ×ᵇ E₂)) *ᵖ E₂) v) =
      firstChernClass F₁ (⇑(zeroSectionComplProj (F₁ × F₂) (E₁ ×ᵇ E₂)) *ᵖ E₁) +
        firstChernClass F₂ (⇑(zeroSectionComplProj (F₁ × F₂) (E₁ ×ᵇ E₂)) *ᵖ E₂) := by
  let := VectorBundle.restrictScalars ℝ ℂ F₁ E₁
  let := VectorBundle.restrictScalars ℝ ℂ F₂ E₂
  -- The two components of a nonzero vector of `E₁ ⊕ E₂`, as vectors of `E₁` and of `E₂`.
  obtain ⟨hc₁, hc₂⟩ := FiberBundle.Prod.continuous_iff.1
    (continuous_subtypeVal (p := (· ∈ zeroSectionCompl (F₁ × F₂) (E₁ ×ᵇ E₂))))
  have hs₁ : Continuous fun v : zeroSectionCompl (F₁ × F₂) (E₁ ×ᵇ E₂) ↦
      TotalSpace.mk' F₁
        (E := ⇑(zeroSectionComplProj (F₁ × F₂) (E₁ ×ᵇ E₂)) *ᵖ E₁) v
        (v : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)).snd.1 :=
    (inducing_pullbackTotalSpaceEmbedding F₁ E₁ _).continuous_iff.2 (continuous_id.prodMk hc₁)
  have hs₂ : Continuous fun v : zeroSectionCompl (F₁ × F₂) (E₁ ×ᵇ E₂) ↦
      TotalSpace.mk' F₂
        (E := ⇑(zeroSectionComplProj (F₁ × F₂) (E₁ ×ᵇ E₂)) *ᵖ E₂) v
        (v : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)).snd.2 :=
    (inducing_pullbackTotalSpaceEmbedding F₂ E₂ _).continuous_iff.2 (continuous_id.prodMk hc₂)
  -- Their zero sets are closed, since the zero sections are, and disjoint, since `(v, w) ≠ 0`.
  have hZ₁ : IsClosed {v : zeroSectionCompl (F₁ × F₂) (E₁ ×ᵇ E₂) |
      (v : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)).snd.1 = 0} := by
    convert (isOpen_zeroSectionCompl F₁ E₁).isClosed_compl.preimage hc₁ using 1
    ext v
    simp
  have hZ₂ : IsClosed {v : zeroSectionCompl (F₁ × F₂) (E₁ ×ᵇ E₂) |
      (v : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)).snd.2 = 0} := by
    convert (isOpen_zeroSectionCompl F₂ E₂).isClosed_compl.preimage hc₂ using 1
    ext v
    simp
  have hZ : Disjoint {v : zeroSectionCompl (F₁ × F₂) (E₁ ×ᵇ E₂) |
      (v : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)).snd.1 = 0}
      {v | (v : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)).snd.2 = 0} :=
    Set.disjoint_left.2 fun v h₁ h₂ ↦ mem_zeroSectionCompl.1 v.property (Prod.ext h₁ h₂)
  exact firstChernClass_tensorProduct_eq_add_of_disjoint hF₁ hF₂ hZ₁ hZ₂ hZ hs₁ (fun _ h ↦ h) hs₂
    (fun _ h ↦ h)

/-- *Additivity of the first Chern class of a tensor product of lines.* For complex line bundles
{lean}`E₁` and {lean}`E₂` over any topological space, $`c_1(E_1 \otimes E_2) = c_1(E_1) + c_1(E_2)`.
-/
theorem firstChernClass_tensorProduct_eq_add
    [∀ x, TopologicalSpace (E₁ x ⊗[ℂ] E₂ x)] [∀ x, IsModuleTopology ℂ (E₁ x ⊗[ℂ] E₂ x)]
    (hF₁ : finrank ℂ F₁ = 1) (hF₂ : finrank ℂ F₂ = 1) :
    firstChernClass (ProjectiveTensor ℂ F₁ F₂) (fun x ↦ E₁ x ⊗[ℂ] E₂ x) =
      firstChernClass F₁ E₁ + firstChernClass F₂ E₂ := by
  -- The direct sum `E₁ ⊕ E₂` is a real vector bundle of rank four.
  let := VectorBundle.restrictScalars ℝ ℂ (F₁ × F₂) (E₁ ×ᵇ E₂)
  have hrank : 2 < finrank ℝ (F₁ × F₂) := by
    rw [Module.finrank_prod, ← Module.finrank_mul_finrank ℝ ℂ F₁,
      ← Module.finrank_mul_finrank ℝ ℂ F₂, Complex.finrank_real_complex, hF₁, hF₂]
    norm_num
  -- Additivity holds after pulling back along `π₀ : E₀ → B`, by naturality of `c₁`.
  set p := zeroSectionComplProj (F₁ × F₂) (E₁ ×ᵇ E₂)
  let _ (v : zeroSectionCompl (F₁ × F₂) (E₁ ×ᵇ E₂)) :
      TopologicalSpace ((⇑p *ᵖ E₁) v ⊗[ℂ] (⇑p *ᵖ E₂) v) := moduleTopology ℂ _
  have (v : zeroSectionCompl (F₁ × F₂) (E₁ ×ᵇ E₂)) :
      IsModuleTopology ℂ ((⇑p *ᵖ E₁) v ⊗[ℂ] (⇑p *ᵖ E₂) v) := ⟨rfl⟩
  have key := firstChernClass_tensorProduct_pullback_zeroSectionComplProj_eq_add (E₁ := E₁)
    (E₂ := E₂) hF₁ hF₂
  rw [firstChernClass_tensorProduct_pullback, firstChernClass_pullback, firstChernClass_pullback,
    ← map_add] at key
  -- `π₀^*` is injective in degree two, below the rank four of `E₁ ⊕ E₂`.
  have hp : zeroSectionComplProjHom (F₁ × F₂) (E₁ ×ᵇ E₂) = TopCat.ofHom p :=
    TopCat.ext fun v ↦ zeroSectionComplProjHom_apply _ _ v
  refine injective_singularCohomologyMap_zeroSectionComplProjHom (F := F₁ × F₂) (E := E₁ ×ᵇ E₂)
    (k := ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) hrank ?_
  rwa [hp]

/-- *The Whitney sum formula for the first Chern class.* For complex vector bundles {lean}`E₁` and
{lean}`E₂` of any ranks over any topological space, $`c_1(E_1 \oplus E_2) = c_1(E_1) + c_1(E_2)`. -/
theorem firstChernClass_prod_eq_add :
    firstChernClass (F₁ × F₂) (E₁ ×ᵇ E₂) = firstChernClass F₁ E₁ + firstChernClass F₂ E₂ := by
  -- The tensor product of the determinant lines carries the topology of a complex line.
  let _ (x : B) : TopologicalSpace (DetBundle ℂ F₁ E₁ x ⊗[ℂ] DetBundle ℂ F₂ E₂ x) :=
    moduleTopology ℂ _
  have (x : B) : IsModuleTopology ℂ (DetBundle ℂ F₁ E₁ x ⊗[ℂ] DetBundle ℂ F₂ E₂ x) := ⟨rfl⟩
  -- `det (E₁ ⊕ E₂) ≃ det E₁ ⊗ det E₂`, and `c₁` of a tensor product of lines is additive.
  rw [← firstChernClass_detBundle, ← firstChernClass_detBundle (E := E₁),
    ← firstChernClass_detBundle (E := E₂),
    ← firstChernClass_eq_of_fiberwise (DetBundle.continuous_prodEquiv (K := ℂ) (F₁ := F₁)
      (E₁ := E₁) (F₂ := F₂) (E₂ := E₂))]
  exact firstChernClass_tensorProduct_eq_add (finrank_self ℂ) (finrank_self ℂ)

section Twist

variable {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F₁ E)] [FiberBundle F₁ E]
  [VectorBundle ℂ F₁ E]
  {U : B → Type} [∀ b, AddCommGroup (U b)] [∀ b, Module ℂ (U b)]
  [∀ b, TopologicalSpace (U b)] [TopologicalSpace (TotalSpace F₂ U)] [FiberBundle F₂ U]
  [VectorBundle ℂ F₂ U]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {D : B → Type} [∀ b, AddCommGroup (D b)] [∀ b, Module ℂ (D b)]
  [∀ b, TopologicalSpace (D b)] [TopologicalSpace (TotalSpace F D)] [FiberBundle F D]
  [VectorBundle ℂ F D]
  {g : C(B, X)} [∀ b, TopologicalSpace ((⇑g *ᵖ E) b ⊗[ℂ] U b)]
  [∀ b, IsModuleTopology ℂ ((⇑g *ᵖ E) b ⊗[ℂ] U b)] {φ : ∀ b, D b ≃L[ℂ] (⇑g *ᵖ E) b ⊗[ℂ] U b}

/-- *The first Chern class of a line twisted by a pulled-back line.* For complex line bundles
{lean}`E` over {lean}`X` and {lean}`U` over {lean}`B`, a continuous map $`g : B \to X`, and a
fibrewise complex-linear isomorphism $`\varphi(b) : D(b) \simeq E(g(b)) \otimes U(b)`, continuous on
total spaces, $`c_1(D) = g^* c_1(E) + c_1(U)`. -/
theorem firstChernClass_eq_singularCohomologyMap_add (hF₁ : finrank ℂ F₁ = 1)
    (hF₂ : finrank ℂ F₂ = 1)
    (hφ : Continuous fun v : TotalSpace F D ↦ TotalSpace.mk' (ProjectiveTensor ℂ F₁ F₂)
      (E := fun b ↦ (⇑g *ᵖ E) b ⊗[ℂ] U b) v.proj (φ v.proj v.snd)) :
    firstChernClass F D =
      TopCat.singularCohomologyMap (TopCat.ofHom g) 2 (firstChernClass F₁ E) +
        firstChernClass F₂ U := by
  rw [firstChernClass_eq_of_fiberwise hφ, firstChernClass_tensorProduct_eq_add hF₁ hF₂,
    firstChernClass_pullback]

end Twist

end TauCeti
