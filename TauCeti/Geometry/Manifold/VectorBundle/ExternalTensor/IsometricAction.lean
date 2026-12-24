/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Hermitian
public import TauCeti.Topology.VectorBundle.IsometricAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of isometric actions on external tensor products

Let a group $`G` act on a space $`M` and isometrically on a Hermitian (or Riemannian) vector bundle
$`V \to M`, and a group $`H` act on $`N` and isometrically on $`W \to N`
({name}`TauCeti.IsometricBundleAction`). Then $`G \times H` acts on $`M \times N` coordinatewise
(the independent product action of the scoped namespace TauCeti.IndependentProd), and isometrically
on the external tensor product $`V \boxtimes W`: the pair $`(g, h)` maps the fibre
$`V x \otimes W y` to the fibre $`V (g \cdot x) \otimes W (h \cdot y)` by the tensor product of the
two fibre isometries ({forward}`TauCeti.IsometricBundleAction.externalTensor`). This is the action
of $`G \times H` on the sections of $`V \boxtimes W` under which the product of a $`G`-equivariant
operator on $`V` and an $`H`-equivariant operator on $`W` is equivariant.

The fibre maps of the product action are continuous in charts because, in the trivializations of
$`V \boxtimes W` induced by trivializations of $`V` and $`W`, they read as the tensor products of
the chart expressions of the two factors ({forward}`TauCeti.IsContinuousBundleMap.externalTensor`).

## Main definitions

* {forward}`TauCeti.IsometricBundleAction.externalTensor`: the action of $`G \times H` on
  $`V \boxtimes W`.

## Main results

* {forward}`TauCeti.ExternalTensor.continuousLinearMapAt_comp_mapL_comp_symmL`: in induced
  trivializations, the chart expression of $`f \otimes g` is the tensor product of those of $`f` and
  $`g`.
* {forward}`TauCeti.IsContinuousBundleMap.externalTensor`: the tensor product of two bundle maps
  continuous in charts is continuous in charts.
* {forward}`TauCeti.IsometricBundleAction.externalTensor_apply`: the pair $`(g, h)` acts on a fibre
  by $`\Phi g x \otimes \Psi h y` ({name}`TauCeti.ExternalTensor.mapIsometry`).
* {forward}`TauCeti.IsometricBundleAction.externalTensor_apply_tmul`: the pair $`(g, h)` acts on a
  pure tensor $`v \otimes w` by $`\Phi g v \otimes \Psi h w`.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §9 (the action of $`G \times H` on the external tensor product of a $`G`-bundle and an
  $`H`-bundle).
-/

public section

noncomputable section

open Bundle Set
open scoped TensorProduct TauCeti.IndependentProd

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]
  [∀ x, FiniteDimensional 𝕜 (V x)]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace 𝕜 (W y)]
  [∀ y, FiniteDimensional 𝕜 (W y)]

section Continuity

variable {M' N' : Type*} [TopologicalSpace M'] [TopologicalSpace N']
  {V' : M' → Type*} [∀ x, NormedAddCommGroup (V' x)] [∀ x, InnerProductSpace 𝕜 (V' x)]
  [∀ x, FiniteDimensional 𝕜 (V' x)]
  {W' : N' → Type*} [∀ y, NormedAddCommGroup (W' y)] [∀ y, InnerProductSpace 𝕜 (W' y)]
  [∀ y, FiniteDimensional 𝕜 (W' y)]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ V)] [FiberBundle F₁ V] [VectorBundle 𝕜 F₁ V]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ V')] [FiberBundle F₂ V'] [VectorBundle 𝕜 F₂ V']
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁] [FiniteDimensional 𝕜 G₁]
  [TopologicalSpace (TotalSpace G₁ W)] [FiberBundle G₁ W] [VectorBundle 𝕜 G₁ W]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace 𝕜 G₂] [FiniteDimensional 𝕜 G₂]
  [TopologicalSpace (TotalSpace G₂ W')] [FiberBundle G₂ W'] [VectorBundle 𝕜 G₂ W']

omit [∀ x, FiniteDimensional 𝕜 (V x)] [∀ y, FiniteDimensional 𝕜 (W y)]
  [∀ x, FiniteDimensional 𝕜 (V' x)] [∀ y, FiniteDimensional 𝕜 (W' y)] in
/-- *Chart expressions of tensor products.* In the trivializations of $`V \boxtimes W` and
$`V' \boxtimes W'` induced by trivializations of the factors, the chart expression of the tensor
product $`f \otimes g` of maps between fibres is the tensor product of the chart expressions of
{lean}`f` and {lean}`g`. -/
theorem ExternalTensor.continuousLinearMapAt_comp_mapL_comp_symmL
    (t₁ : Trivialization F₁ (π F₁ V)) [MemTrivializationAtlas t₁]
    (t₁' : Trivialization F₂ (π F₂ V')) [MemTrivializationAtlas t₁']
    (t₂ : Trivialization G₁ (π G₁ W)) [MemTrivializationAtlas t₂]
    (t₂' : Trivialization G₂ (π G₂ W')) [MemTrivializationAtlas t₂'] {p : M × N} {q : M' × N'}
    (hp : p ∈ t₁.baseSet ×ˢ t₂.baseSet) (hq : q ∈ t₁'.baseSet ×ˢ t₂'.baseSet)
    (f : V p.1 →L[𝕜] V' q.1) (g : W p.2 →L[𝕜] W' q.2) :
    ((t₁'.externalTensor 𝕜 t₂').continuousLinearMapAt 𝕜 q).comp
        ((ExternalTensor.mapL f g).comp ((t₁.externalTensor 𝕜 t₂).symmL 𝕜 p)) =
      ProjectiveTensor.mapL ((t₁'.continuousLinearMapAt 𝕜 q.1).comp (f.comp (t₁.symmL 𝕜 p.1)))
        ((t₂'.continuousLinearMapAt 𝕜 q.2).comp (g.comp (t₂.symmL 𝕜 p.2))) := by
  refine ProjectiveTensor.continuousLinearMap_ext fun a b ↦ ?_
  have he : p ∈ (t₁.externalTensor 𝕜 t₂).baseSet := by rwa [Trivialization.baseSet_externalTensor]
  have he' : q ∈ (t₁'.externalTensor 𝕜 t₂').baseSet := by
    rwa [Trivialization.baseSet_externalTensor]
  simp only [ContinuousLinearMap.comp_apply, Trivialization.symmL_apply _ he,
    Trivialization.externalTensor_symm_apply_tmul hp, ExternalTensor.mapL_tmul,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ he',
    Trivialization.externalTensor_apply_mk_tmul hq, ProjectiveTensor.mapL_tmul,
    Trivialization.symmL_apply _ hp.1, Trivialization.symmL_apply _ hp.2,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hq.1,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hq.2]

/-- *Tensor products of bundle maps.* If $`A x`, a continuous linear map from $`V (\psi x)` to
$`V' x`, and $`B y : W (\psi' y) \to L W' y` are bundle maps continuous in charts, covering
$`\psi : M' \to M` and $`\psi' : N' \to N`, so is their tensor product
$`A x \otimes B y : (V \boxtimes W) (\psi x, \psi' y) \to L (V' \boxtimes W') (x, y)`, covering
{lean}`Prod.map ψ ψ'`. -/
theorem IsContinuousBundleMap.externalTensor {ψ : M' → M} {ψ' : N' → N}
    {A : ∀ x, V (ψ x) →L[𝕜] V' x} {B : ∀ y, W (ψ' y) →L[𝕜] W' y}
    (hA : IsContinuousBundleMap 𝕜 F₁ F₂ ψ A) (hB : IsContinuousBundleMap 𝕜 G₁ G₂ ψ' B) :
    IsContinuousBundleMap 𝕜 (ProjectiveTensor 𝕜 F₁ G₁) (ProjectiveTensor 𝕜 F₂ G₂)
      (E := ExternalTensor 𝕜 V W) (E' := ExternalTensor 𝕜 V' W') (Prod.map ψ ψ')
      fun p ↦ ExternalTensor.mapL (A p.1) (B p.2) := by
  refine isContinuousBundleMap_iff.2 fun e _ e' _ v ↦ ?_
  -- Atlas trivializations of `V ⊠ W` and `V' ⊠ W'` are induced by atlas trivializations of the
  -- factors, where the chart expression of `A ⊗ B` is the tensor product of those of `A` and `B`.
  obtain ⟨t₁, _, t₂, _, rfl⟩ := ExternalTensor.exists_eq_externalTensor e
  obtain ⟨t₁', _, t₂', _, rfl⟩ := ExternalTensor.exists_eq_externalTensor e'
  have h₁ : ContinuousOn
      (fun x ↦ (t₁'.continuousLinearMapAt 𝕜 x).comp ((A x).comp (t₁.symmL 𝕜 (ψ x))))
      (ψ ⁻¹' t₁.baseSet ∩ t₁'.baseSet) :=
    continuousOn_clm_apply.2 (isContinuousBundleMap_iff.1 hA t₁ t₁')
  have h₂ : ContinuousOn
      (fun y ↦ (t₂'.continuousLinearMapAt 𝕜 y).comp ((B y).comp (t₂.symmL 𝕜 (ψ' y))))
      (ψ' ⁻¹' t₂.baseSet ∩ t₂'.baseSet) :=
    continuousOn_clm_apply.2 (isContinuousBundleMap_iff.1 hB t₂ t₂')
  have hU : Prod.map ψ ψ' ⁻¹' (t₁.externalTensor 𝕜 t₂).baseSet ∩
      (t₁'.externalTensor 𝕜 t₂').baseSet =
        (ψ ⁻¹' t₁.baseSet ∩ t₁'.baseSet) ×ˢ (ψ' ⁻¹' t₂.baseSet ∩ t₂'.baseSet) := by
    ext p
    simp only [Trivialization.baseSet_externalTensor, mem_inter_iff, mem_preimage, Prod.map_fst,
      Prod.map_snd, mem_prod]
    tauto
  rw [hU]
  refine ((((ProjectiveTensor.mapLBilinear 𝕜 F₁ F₂ G₁ G₂).continuous.comp_continuousOn
    (h₁.comp continuousOn_fst fun p hp ↦ (mem_prod.1 hp).1)).clm_apply
      (h₂.comp continuousOn_snd fun p hp ↦ (mem_prod.1 hp).2)).clm_apply
        (continuousOn_const (c := v))).congr fun p hp ↦ ?_
  obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := hp
  simp only [Function.comp_apply, ProjectiveTensor.mapLBilinear_apply]
  exact DFunLike.congr_fun (ExternalTensor.continuousLinearMapAt_comp_mapL_comp_symmL t₁ t₁' t₂ t₂'
    (p := Prod.map ψ ψ' p) ⟨hx, hy⟩ ⟨hx', hy'⟩ (A p.1) (B p.2)) v

end Continuity

namespace IsometricBundleAction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  {G H : Type*} [Group G] [Group H] [MulAction G M] [MulAction H N]

/-- *The product of isometric actions on an external tensor product.* Isometric actions {lean}`Φ` of
{lean}`G` on $`V \to M` and {lean}`Ψ` of {lean}`H` on $`W \to N` give the isometric action of
$`G \times H` on $`V \boxtimes W`, covering the coordinatewise action on $`M \times N`, in which
$`(g, h)` maps the fibre over $`(g^{-1} \cdot x, h^{-1} \cdot y)` to the fibre over $`(x, y)` by
$`\Phi g x \otimes \Psi h y`. -/
def externalTensor (Φ : IsometricBundleAction 𝕜 F V G) (Ψ : IsometricBundleAction 𝕜 F' W H) :
    IsometricBundleAction 𝕜 (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W) (G × H) where
  toFun g p := ExternalTensor.mapIsometry (Φ g.1 p.1) (Ψ g.2 p.2)
  map_one' s p := by
    simp only [ExternalTensor.mapIsometry_apply]
    refine (ExternalTensor.map_eq_map_of_heq (q := p) (f' := LinearMap.id) (g' := LinearMap.id)
      (by rw [inv_one, one_smul]) (fun _ _ ↦ Φ.apply_one_eq_of_heq p.1)
      (fun _ _ ↦ Ψ.apply_one_eq_of_heq p.2) (congr_arg_heq s (by rw [inv_one, one_smul]))).trans ?_
    rw [TensorProduct.map_id]
    -- `LinearMap.id_apply` up to the identification of the fibre of `V ⊠ W` with the tensor
    -- product of the pullback fibres, which `rw` does not see through.
    exact LinearMap.id_apply _
  map_mul' g h s p := by
    simp only [ExternalTensor.mapIsometry_apply]
    refine (ExternalTensor.map_eq_map_of_heq (q := p)
      (f' := (Φ g.1 p.1).toLinearMap ∘ₗ (Φ h.1 (g.1⁻¹ • p.1)).toLinearMap)
      (g' := (Ψ g.2 p.2).toLinearMap ∘ₗ (Ψ h.2 (g.2⁻¹ • p.2)).toLinearMap)
      (by rw [mul_inv_rev, mul_smul])
      (fun _ _ hv ↦ Φ.apply_mul_eq_of_heq g.1 h.1 p.1 hv)
      (fun _ _ hw ↦ Ψ.apply_mul_eq_of_heq g.2 h.2 p.2 hw)
      (congr_arg_heq s (by rw [mul_inv_rev, mul_smul]))).trans ?_
    rw [TensorProduct.map_comp]
    -- `ExternalTensor.mapIsometry_apply` after `LinearMap.comp_apply`, up to the identification
    -- of the fibre of `V ⊠ W` with the tensor product of the pullback fibres, which `rw` does not
    -- see through.
    exact (ExternalTensor.mapIsometry_apply (p := (g.1⁻¹ • p.1, g.2⁻¹ • p.2)) (Φ g.1 p.1)
      (Ψ g.2 p.2) _).symm
  isContinuousBundleMap' g := by
    have h := (Φ.isContinuousBundleMap g.1).externalTensor (Ψ.isContinuousBundleMap g.2)
    simp only [← ExternalTensor.toContinuousLinearMap_mapIsometry] at h
    exact h

/-- The pair $`(g, h)` acts on the fibre over $`(g^{-1} \cdot x, h^{-1} \cdot y)` by
$`\Phi g x \otimes \Psi h y`. -/
theorem externalTensor_apply (Φ : IsometricBundleAction 𝕜 F V G)
    (Ψ : IsometricBundleAction 𝕜 F' W H) (g : G × H) (p : M × N) :
    Φ.externalTensor Ψ g p = ExternalTensor.mapIsometry (Φ g.1 p.1) (Ψ g.2 p.2) :=
  (rfl)

/-- The pair $`(g, h)` acts on a pure tensor $`v \otimes w` by $`\Phi g v \otimes \Psi h w`. -/
@[simp]
theorem externalTensor_apply_tmul (Φ : IsometricBundleAction 𝕜 F V G)
    (Ψ : IsometricBundleAction 𝕜 F' W H) (g : G × H) (p : M × N) (v : V (g.1⁻¹ • p.1))
    (w : W (g.2⁻¹ • p.2)) :
    Φ.externalTensor Ψ g p (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W (g⁻¹ • p)) =
      (Φ g.1 p.1 v ⊗ₜ[𝕜] Ψ g.2 p.2 w : ExternalTensor 𝕜 V W p) :=
  ExternalTensor.mapIsometry_tmul ..

end IsometricBundleAction

end TauCeti
