/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelWithCorners.ProdWithLp
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.ModelChange
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The external tensor product along the diagonal

Let $`V` and $`W` be finite-rank vector bundles over a manifold $`M`, and let
$`\Delta : M \to M \times M`, $`x \mapsto (x, x)`, be the diagonal, smooth for the Euclidean product
model {name}`ModelWithCorners.prodWithLp` of $`I` with $`I` ({name}`TauCeti.diagonalWithLp`). The
pullback $`\Delta\cdot(V \boxtimes W)` of the external tensor product and the tensor product bundle
$`V \otimes W` are bundles over $`M` with the same fibre $`V x \otimes W x` over $`x`. This file
shows that the identity of these fibres ({forward}`TauCeti.ExternalTensor.diagonalEquiv`) is a
$`C^n` section of the Hom bundle from $`\Delta\cdot(V \boxtimes W)` to $`V \otimes W`
({forward}`TauCeti.ExternalTensor.contMDiff_diagonalEquiv`), and so is its inverse. In the
trivializations induced by trivializations $`t` of $`V` and $`t'` of $`W`, both bundles read a pure
tensor $`v \otimes w` as $`t v \otimes t' w`, so the identification has identity coordinates.

A smooth section of a Hom bundle acts on distributional sections
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap")}`TauCeti.BundleDistribution.mapCLM`).
Through this identification, the pullback along the diagonal of the external tensor product
$`S \boxtimes T` of distributional sections of $`V` and $`W`, a distributional section of
$`\Delta\cdot(V \boxtimes W)`, is compared with their product, a distributional section of
$`V \otimes W`
({module -checked}`TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product.BundleDiagonal`).

## Main declarations

* {forward}`TauCeti.ExternalTensor.diagonalEquiv`: the identification
  $`(\Delta\cdot(V \boxtimes W))_x \simeq V x \otimes W x`.
* {forward}`TauCeti.ExternalTensor.contMDiff_diagonalEquiv`,
  {forward}`TauCeti.ExternalTensor.contMDiff_diagonalEquiv_symm`: it and its inverse are $`C^n`
  sections of the Hom bundles.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_ (2nd ed.), Chapter 10 (pullbacks and tensor
  products of vector bundles).
-/

public noncomputable section

open Bundle Set
open scoped Manifold TensorProduct ContDiff

namespace TauCeti.ExternalTensor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {n : WithTop ℕ∞}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  [∀ x, TopologicalSpace (V x ⊗[𝕜] W x)] [∀ x, IsModuleTopology 𝕜 (V x ⊗[𝕜] W x)]

omit [CompleteSpace 𝕜] [∀ x, TopologicalSpace (V x)] [∀ x, TopologicalSpace (W x)] in
variable (I V W) in
/-- *The external tensor product restricted to the diagonal.* The fibre at {lean}`x` of the pullback
$`\Delta\cdot(V \boxtimes W)` of the external tensor product along the diagonal
$`\Delta : x \mapsto (x, x)` is $`(V \boxtimes W)_{(x, x)} = V x \otimes W x`, the fibre at
{lean}`x` of the tensor product bundle $`V \otimes W`. Both carry their module topology, so the
identity is a continuous linear equivalence. -/
def diagonalEquiv (x : M) :
    ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor 𝕜 V W)) x ≃L[𝕜]
      V x ⊗[𝕜] W x where
  toLinearEquiv := LinearEquiv.refl 𝕜 (V x ⊗[𝕜] W x)
  continuous_toFun := continuous_id_of_le (eq_moduleTopology 𝕜 (V x ⊗[𝕜] W x)).ge
  continuous_invFun := continuous_id_of_le (eq_moduleTopology 𝕜 (V x ⊗[𝕜] W x)).le

omit [CompleteSpace 𝕜] [∀ x, TopologicalSpace (V x)] [∀ x, TopologicalSpace (W x)] in
variable (I V W) in
/-- The identification of the fibres of $`\Delta\cdot(V \boxtimes W)` and of $`V \otimes W` keeps
every vector. -/
theorem diagonalEquiv_apply (x : M)
    (z : ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor 𝕜 V W)) x) :
    diagonalEquiv I V W x z = z :=
  (rfl)

omit [CompleteSpace 𝕜] [∀ x, TopologicalSpace (V x)] [∀ x, TopologicalSpace (W x)] in
variable (I V W) in
/-- The inverse identification of the fibres of $`V \otimes W` and of $`\Delta\cdot(V \boxtimes W)`
keeps every vector. -/
theorem diagonalEquiv_symm_apply (x : M) (z : V x ⊗[𝕜] W x) :
    (diagonalEquiv I V W x).symm z = z :=
  (rfl)

/-- Over the base sets of the preferred trivializations of {lean}`V` and {lean}`W` at {lean}`a`, the
preferred trivializations at {lean}`a` of $`V \otimes W` and of $`\Delta\cdot(V \boxtimes W)` give a
vector the same coordinates: both read a pure tensor $`v \otimes w` as $`t v \otimes t' w`. -/
private theorem snd_trivializationAt_tensorProduct_eq (a : M) {x : M}
    (hx : x ∈ (trivializationAt F V a).baseSet ∩ (trivializationAt F' W a).baseSet)
    (z : ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor 𝕜 V W)) x) :
    (trivializationAt (ProjectiveTensor 𝕜 F F') (fun x ↦ V x ⊗[𝕜] W x) a
        ⟨x, diagonalEquiv I V W x z⟩).2 =
      (trivializationAt (ProjectiveTensor 𝕜 F F')
        ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor 𝕜 V W)) a ⟨x, z⟩).2 := by
  -- The preferred trivialization of a pullback is the pullback of the preferred one, which reads
  -- a vector over `x` as the preferred trivialization of `V ⊠ W` at `(a, a)` reads it over
  -- `(x, x)`.
  have h : trivializationAt (ProjectiveTensor 𝕜 F F')
      ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor 𝕜 V W)) a =
        (trivializationAt (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W) (a, a)).pullback
          (ContinuousMap.ofClass (diagonalWithLp I M)) :=
    FiberBundle.pullback_trivializationAt' _ a
  rw [h]
  have hxx : (x, x) ∈ (trivializationAt (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W)
      (a, a)).baseSet := by
    rw [trivializationAt_eq, Trivialization.baseSet_externalTensor]
    exact ⟨hx.1, hx.2⟩
  -- Both sides are linear in `z`, so it suffices to compare them on pure tensors, which both
  -- read as `t v ⊗ t' w`.
  have hT := Trivialization.coe_linearMapAt_of_mem (R := 𝕜)
    ((trivializationAt F V a).tensorProduct 𝕜 (trivializationAt F' W a)) (b := x)
    (by rwa [Trivialization.baseSet_tensorProduct])
  have hS := Trivialization.coe_linearMapAt_of_mem (R := 𝕜)
    (trivializationAt (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W) (a, a)) (b := (x, x)) hxx
  have hL (v : V x) (w : W x) :
      ((trivializationAt F V a).tensorProduct 𝕜 (trivializationAt F' W a) ⟨x, v ⊗ₜ[𝕜] w⟩).2 =
        ProjectiveTensor.mk ((trivializationAt F V a ⟨x, v⟩).2 ⊗ₜ[𝕜]
          (trivializationAt F' W a ⟨x, w⟩).2) :=
    congrArg Prod.snd (Trivialization.tensorProduct_apply_mk_tmul hx v w)
  have hR (v : V x) (w : W x) :
      (trivializationAt (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W) (a, a)
          ⟨(x, x), (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W (x, x))⟩).2 =
        ProjectiveTensor.mk ((trivializationAt F V a ⟨x, v⟩).2 ⊗ₜ[𝕜]
          (trivializationAt F' W a ⟨x, w⟩).2) :=
    trivializationAt_apply_mk_tmul hxx v w
  -- The pulled-back trivialization reads `z` over `x` as the trivialization of `V ⊠ W` reads it
  -- over `Δ x`.
  rw [tensorProduct_trivializationAt, Trivialization.pullback_apply]
  -- `Pullback.lift` keeps every vector and `Δ x = (x, x)`. The fibres `Δ*(V ⊠ W) x` and
  -- `(V ⊠ W) (Δ x)` agree only by definition, so `Pullback.lift_mk` and `diagonalWithLp_apply`
  -- cannot be rewritten here (the rewritten vector `z` is ill-typed in its new fibre, or the
  -- pattern is not found up to reducible unfolding). Restate the goal instead.
  change ((trivializationAt F V a).tensorProduct 𝕜 (trivializationAt F' W a)
      ⟨x, diagonalEquiv I V W x z⟩).2 =
    (trivializationAt (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W) (a, a) ⟨(x, x), z⟩).2
  rw [← congrFun hT, ← congrFun hS z]
  -- `diagonalEquiv` keeps every vector; then compare the two linear maps on pure tensors.
  refine (congrArg _ (diagonalEquiv_apply I V W x z)).trans ?_
  exact LinearMap.congr_fun (TensorProduct.ext' fun v w ↦ ((congrFun hT _).trans
    ((hL v w).trans ((hR v w).symm.trans (congrFun hS _).symm)))) z

/-- *The identification of $`\Delta\cdot(V \boxtimes W)` with $`V \otimes W` is $`C^n`*: the
identities $`(\Delta\cdot(V \boxtimes W))_x = V x \otimes W x` form a $`C^n` section of the Hom
bundle from $`\Delta\cdot(V \boxtimes W)` to $`V \otimes W`, for every {lean}`n` and with no
smoothness assumption on {lean}`V` and {lean}`W`. In the trivializations induced by trivializations
$`t` of {lean}`V` and $`t'` of {lean}`W`, both bundles read a pure tensor $`v \otimes w` as
$`t v \otimes t' w`, so the identification has identity coordinates. -/
theorem contMDiff_diagonalEquiv :
    ContMDiff I (I.prod 𝓘(𝕜, ProjectiveTensor 𝕜 F F' →L[𝕜] ProjectiveTensor 𝕜 F F')) n
      (fun x ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F F' →L[𝕜] ProjectiveTensor 𝕜 F F')
        (E := fun x ↦ ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ
          (ExternalTensor 𝕜 V W)) x →L[𝕜] V x ⊗[𝕜] W x) x
        (diagonalEquiv I V W x).toContinuousLinearMap) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ContinuousLinearMap.id 𝕜 (ProjectiveTensor 𝕜 F F')) fun a x hx₁ hx₂ ↦ ?_
  have hx : x ∈ (trivializationAt F V a).baseSet ∩ (trivializationAt F' W a).baseSet := by
    rwa [tensorProduct_trivializationAt_baseSet] at hx₂
  ext u
  rw [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply_of_mem _ _ hx₂,
    ContinuousLinearEquiv.coe_coe, snd_trivializationAt_tensorProduct_eq a hx,
    Trivialization.symmL_apply _ hx₁, Trivialization.apply_mk_symm _ hx₁,
    ContinuousLinearMap.id_apply]

/-- The inverse identification of $`V \otimes W` with $`\Delta\cdot(V \boxtimes W)`
({name}`TauCeti.ExternalTensor.contMDiff_diagonalEquiv`) is a $`C^n` section of the Hom bundle as
well. -/
theorem contMDiff_diagonalEquiv_symm :
    ContMDiff I (I.prod 𝓘(𝕜, ProjectiveTensor 𝕜 F F' →L[𝕜] ProjectiveTensor 𝕜 F F')) n
      (fun x ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F F' →L[𝕜] ProjectiveTensor 𝕜 F F')
        (E := fun x ↦ V x ⊗[𝕜] W x →L[𝕜]
          ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor 𝕜 V W)) x) x
        (diagonalEquiv I V W x).symm.toContinuousLinearMap) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ContinuousLinearMap.id 𝕜 (ProjectiveTensor 𝕜 F F')) fun a x hx₁ hx₂ ↦ ?_
  have hx : x ∈ (trivializationAt F V a).baseSet ∩ (trivializationAt F' W a).baseSet := by
    rwa [tensorProduct_trivializationAt_baseSet] at hx₁
  ext u
  rw [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply_of_mem _ _ hx₂,
    ContinuousLinearEquiv.coe_coe, ← snd_trivializationAt_tensorProduct_eq a hx,
    ContinuousLinearEquiv.apply_symm_apply, Trivialization.symmL_apply _ hx₁,
    Trivialization.apply_mk_symm _ hx₁, ContinuousLinearMap.id_apply]

end TauCeti.ExternalTensor
