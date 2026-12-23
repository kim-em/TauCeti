/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TensorProduct.Map
public import TauCeti.Analysis.Normed.Operator.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# Completed projective and injective tensor products

The completed projective tensor product $`E \hat{\otimes}_\pi F` and the completed injective tensor
product $`E \hat{\otimes}_\varepsilon F` are the completions of the algebraic tensor product
$`E \otimes_{\mathbb{k}} F` for the projective and the injective norm. Here they are
{forward_lean}`TauCeti.CompletedProjectiveTensor 𝕜 E F` and
{forward_lean}`TauCeti.CompletedInjectiveTensor 𝕜 E F`, Mathlib's {name}`UniformSpace.Completion`
of {forward_lean}`TauCeti.ProjectiveTensor 𝕜 E F` and
{forward_lean}`TauCeti.InjectiveTensor 𝕜 E F`. They are Banach spaces, and the completion map
{name}`UniformSpace.Completion.toComplₗᵢ` is a linear isometry with dense range from the algebraic
tensor product; when $`E` and $`F` are normed spaces over $`\mathbb{R}` or $`\mathbb{C}`, both
seminorms are norms and it is an isometric embedding.

Bounded operators $`f` from $`E` to $`E'` and $`g` from $`F` to $`F'` induce operators
$`x \otimes y \mapsto f(x) \otimes g(y)` of norm at most $`\|f\| \cdot \|g\|` on both completed
tensor products, functorially, and the contraction from the projective to the injective tensor
product extends to a natural contraction $`E \hat{\otimes}_\pi F \to E \hat{\otimes}_\varepsilon F`.

The completed projective tensor product has the norm-preserving universal property for Banach
targets: bounded bilinear maps on $`E \times F` into a Banach space $`G` correspond isometrically to
bounded operators from $`E \hat{\otimes}_\pi F` to $`G`. When $`\mathbb{k}` is complete, for
instance $`\mathbb{R}` or $`\mathbb{C}`, taking $`G = \mathbb{k}` identifies the dual of
$`E \hat{\otimes}_\pi F` isometrically with the space of bounded bilinear forms on $`E \times F`;
for {forward_lean}`TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E`, the evaluation
pairing defines the contractive tensor trace the map $`E^* \hat{\otimes}_\pi E \to \mathbb{k}`
(continuous and $`\mathbb{k}`-linear) sending $`f \otimes x` to $`f(x)`, without completeness
assumptions on $`E`.

## Main definitions

* {forward_lean}`TauCeti.CompletedProjectiveTensor 𝕜 E F` and
  {forward_lean}`TauCeti.CompletedInjectiveTensor 𝕜 E F`: the completed projective and injective
  tensor products.
* {forward}`TauCeti.CompletedProjectiveTensor.liftIsometry`: the isometric universal property of the
  completed projective tensor product.
* {forward}`TauCeti.CompletedProjectiveTensor.trace`: the tensor trace (a continuous
  $`\mathbb{k}`-linear map from $`E^* \hat{\otimes}_\pi E` to $`\mathbb{k}`) sending $`f \otimes x`
  to $`f(x)`.
* {forward}`TauCeti.CompletedProjectiveTensor.mapL` and
  {forward}`TauCeti.CompletedInjectiveTensor.mapL`: the operators induced by a pair of bounded
  operators.
* {forward}`TauCeti.CompletedProjectiveTensor.toCompletedInjectiveTensor`: the contraction
  $`E \hat{\otimes}_\pi F \to E \hat{\otimes}_\varepsilon F`.

## Main results

* {forward}`TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext` and
  {forward}`TauCeti.CompletedInjectiveTensor.continuousLinearMap_ext`: bounded operators out of the
  completed tensor products are determined by their values on pure tensors.
* {forward}`TauCeti.CompletedProjectiveTensor.norm_coe_tmul_le`: the completed norm of a pure tensor
  is at most the product of the norms of its factors.
* {forward}`TauCeti.CompletedProjectiveTensor.norm_mapL_le` and
  {forward}`TauCeti.CompletedInjectiveTensor.norm_mapL_le`:
  $`\|\operatorname{mapL}(f, g)\| \le \|f\| \cdot \|g\|`.
* {forward}`TauCeti.CompletedProjectiveTensor.toCompletedInjectiveTensor_comp_mapL`: naturality of
  the contraction from the completed projective to the completed injective tensor product, and
  {forward}`TauCeti.CompletedProjectiveTensor.injective_toCompletedInjectiveTensor_of_leftInverse`
  for descent of its injectivity along bounded linear retractions.
* {forward}`TauCeti.CompletedProjectiveTensor.trace_mapL_precomp`: cyclicity of the tensor trace.

## References

* R. A. Ryan, _Introduction to Tensor Products of Banach Spaces_, Springer, 2002, §§2.1, 3.1.
* V. Runde, _Lectures on Amenability_, Springer, 2002, Appendix B.2.
-/

public section

open scoped TensorProduct

open UniformSpace

namespace TauCeti

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The completed projective tensor product $`E \hat{\otimes}_\pi F`: the completion of the
algebraic tensor product $`E \otimes_{\mathbb{k}} F` for the projective norm. -/
abbrev CompletedProjectiveTensor :=
  Completion (ProjectiveTensor 𝕜 E F)

/-- The completed injective tensor product $`E \hat{\otimes}_\varepsilon F`: the completion of the
algebraic tensor product $`E \otimes_{\mathbb{k}} F` for the injective norm. -/
abbrev CompletedInjectiveTensor :=
  Completion (InjectiveTensor 𝕜 E F)

variable {𝕜 E F} {E' E'' F' F'' G : Type*}
  [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E'] [SeminormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F'] [SeminormedAddCommGroup F''] [NormedSpace 𝕜 F'']

namespace CompletedProjectiveTensor

/-- Two bounded operators from the completed projective tensor product to a Hausdorff space agree
when they agree on pure tensors. -/
@[ext]
theorem continuousLinearMap_ext {M : Type*} [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
    [T2Space M] {l l' : CompletedProjectiveTensor 𝕜 E F →L[𝕜] M}
    (h : ∀ x y, l (⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E F) = l' (⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E F)) :
    l = l' := by
  have h' : l ∘L Completion.toComplL = l' ∘L Completion.toComplL :=
    ProjectiveTensor.continuousLinearMap_ext fun x y ↦ by simpa using h x y
  exact DFunLike.coe_injective <|
    Completion.ext l.continuous l'.continuous fun u ↦ by simpa using congr($h' u)

/-- The completed projective norm of a pure tensor is at most the product of the norms of its
factors. -/
theorem norm_coe_tmul_le (x : E) (y : F) :
    ‖((⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E F) : CompletedProjectiveTensor 𝕜 E F)‖ ≤ ‖x‖ * ‖y‖ := by
  simpa [Completion.norm_coe, ProjectiveTensor.norm_def] using
    TensorProduct.projectiveSeminorm_tmul_le (𝕜 := 𝕜) x y

/-- The canonical bounded bilinear map into the completed projective tensor product. -/
noncomputable def tmulL : E →L[𝕜] F →L[𝕜] CompletedProjectiveTensor 𝕜 E F :=
  (ContinuousLinearMap.compL 𝕜 F (ProjectiveTensor 𝕜 E F)
    (CompletedProjectiveTensor 𝕜 E F) Completion.toComplL).comp
      (ProjectiveTensor.tmulL 𝕜 E F)

/-- The canonical bilinear map sends a pair to its completed pure tensor. -/
@[simp]
theorem tmulL_apply (x : E) (y : F) :
    tmulL x y = ((⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E F) : CompletedProjectiveTensor 𝕜 E F) := by
  simp [tmulL]

/-- The canonical bilinear map into the completed projective tensor product is contractive. -/
theorem norm_tmulL_le : ‖tmulL (𝕜 := 𝕜) (E := E) (F := F)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  simpa using norm_coe_tmul_le x y

/-- The bounded operator $`x \otimes y \mapsto f(x) \otimes g(y)` between completed projective
tensor products induced by bounded operators {lean}`f` and {lean}`g`. -/
noncomputable def mapL (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    CompletedProjectiveTensor 𝕜 E F →L[𝕜] CompletedProjectiveTensor 𝕜 E' F' :=
  (ProjectiveTensor.mapL f g).completion

/-- On the algebraic tensor product, the induced operator is {lean}`ProjectiveTensor.mapL f g`. -/
@[simp]
theorem mapL_coe (f : E →L[𝕜] E') (g : F →L[𝕜] F') (u : ProjectiveTensor 𝕜 E F) :
    mapL f g u = ProjectiveTensor.mapL f g u :=
  ContinuousLinearMap.completion_apply_coe _ u

/-- The induced operator is the extension of {lean}`ProjectiveTensor.mapL f g` to the completions.
-/
theorem mapL_eq_completion (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapL f g = (ProjectiveTensor.mapL f g).completion :=
  (rfl)

/-- The operator induced by {lean}`f` and {lean}`g` on completed projective tensor products has norm
at most $`\|f\| \cdot \|g\|`. -/
theorem norm_mapL_le (f : E →L[𝕜] E') (g : F →L[𝕜] F') : ‖mapL f g‖ ≤ ‖f‖ * ‖g‖ :=
  (ContinuousLinearMap.norm_completion _).trans_le (ProjectiveTensor.norm_mapL_le f g)

/-- The identity operators induce the identity of the completed projective tensor product. -/
@[simp]
theorem mapL_id :
    mapL (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.id 𝕜 F) =
      ContinuousLinearMap.id 𝕜 (CompletedProjectiveTensor 𝕜 E F) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- The operator induced on completed projective tensor products respects composition. -/
theorem mapL_comp (f₂ : E' →L[𝕜] E'') (f₁ : E →L[𝕜] E') (g₂ : F' →L[𝕜] F'') (g₁ : F →L[𝕜] F') :
    mapL (f₂ ∘L f₁) (g₂ ∘L g₁) = mapL f₂ g₂ ∘L mapL f₁ g₁ :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- The induced operator is additive in the left operator. -/
theorem mapL_add_left (f₁ f₂ : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapL (f₁ + f₂) g = mapL f₁ g + mapL f₂ g :=
  continuousLinearMap_ext fun _ _ ↦ by
    simp [TensorProduct.add_tmul, ProjectiveTensor.mk_add, Completion.coe_add]

/-- The induced operator is additive in the right operator. -/
theorem mapL_add_right (f : E →L[𝕜] E') (g₁ g₂ : F →L[𝕜] F') :
    mapL f (g₁ + g₂) = mapL f g₁ + mapL f g₂ :=
  continuousLinearMap_ext fun _ _ ↦ by
    simp [TensorProduct.tmul_add, ProjectiveTensor.mk_add, Completion.coe_add]

/-- The induced operator is homogeneous in the left operator. -/
theorem mapL_smul_left (a : 𝕜) (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapL (a • f) g = a • mapL f g :=
  continuousLinearMap_ext fun _ _ ↦ by
    simp [← TensorProduct.smul_tmul', ProjectiveTensor.mk_smul, Completion.coe_smul]

/-- The induced operator is homogeneous in the right operator. -/
theorem mapL_smul_right (a : 𝕜) (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapL f (a • g) = a • mapL f g :=
  continuousLinearMap_ext fun _ _ ↦ by
    simp [TensorProduct.tmul_smul, ProjectiveTensor.mk_smul, Completion.coe_smul]

/-- The induced operator vanishes when the left operator does. -/
@[simp]
theorem mapL_zero_left (g : F →L[𝕜] F') : mapL (0 : E →L[𝕜] E') g = 0 := by
  simpa using mapL_smul_left (0 : 𝕜) (0 : E →L[𝕜] E') g

/-- The induced operator vanishes when the right operator does. -/
@[simp]
theorem mapL_zero_right (f : E →L[𝕜] E') : mapL f (0 : F →L[𝕜] F') = 0 := by
  simpa using mapL_smul_right (0 : 𝕜) f (0 : F →L[𝕜] F')

variable (𝕜 E F) in
/-- The contraction from the completed projective to the completed injective tensor product: the
extension of the identity of the underlying algebraic tensors. -/
noncomputable def toCompletedInjectiveTensor :
    CompletedProjectiveTensor 𝕜 E F →L[𝕜] CompletedInjectiveTensor 𝕜 E F :=
  (ProjectiveTensor.toInjectiveTensor 𝕜 E F).completion

/-- On the algebraic tensor product, the contraction is {name}`ProjectiveTensor.toInjectiveTensor`.
-/
@[simp]
theorem toCompletedInjectiveTensor_coe (u : ProjectiveTensor 𝕜 E F) :
    toCompletedInjectiveTensor 𝕜 E F u = ProjectiveTensor.toInjectiveTensor 𝕜 E F u :=
  ContinuousLinearMap.completion_apply_coe _ u

/-- The map from the completed projective to the completed injective tensor product is a
contraction. -/
theorem norm_toCompletedInjectiveTensor_le : ‖toCompletedInjectiveTensor 𝕜 E F‖ ≤ 1 :=
  (ContinuousLinearMap.norm_completion _).trans_le ProjectiveTensor.norm_toInjectiveTensor_le

section Lift

variable [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

variable (𝕜 E F G) in
/-- The *universal property* of the completed projective tensor product: bounded bilinear maps
{lean}`E →L[𝕜] F →L[𝕜] G` into a Banach space correspond isometrically to bounded operators on
{lean}`CompletedProjectiveTensor 𝕜 E F`. The operator induced by $`B` sends $`x \otimes y` to
$`B(x, y)`.

When {lean}`𝕜` is complete, taking $`G = \mathbb{k}` identifies the dual of the completed projective
tensor product isometrically with the bounded bilinear forms on $`E \times F`. -/
noncomputable def liftIsometry :
    (E →L[𝕜] F →L[𝕜] G) ≃ₗᵢ[𝕜] (CompletedProjectiveTensor 𝕜 E F →L[𝕜] G) where
  toFun B := (ProjectiveTensor.liftIsometry 𝕜 E F G B).fromCompletion
  map_add' B B' := continuousLinearMap_ext fun x y ↦ by simp
  map_smul' a B := continuousLinearMap_ext fun x y ↦ by simp
  invFun l := (ProjectiveTensor.liftIsometry 𝕜 E F G).symm (l ∘L Completion.toComplL)
  left_inv B := by ext x y; simp
  right_inv l := continuousLinearMap_ext fun x y ↦ by simp
  norm_map' B := by simp [(ProjectiveTensor.liftIsometry 𝕜 E F G).norm_map]

/-- On the algebraic tensor product, the operator induced by a bounded bilinear map is the one
given by the universal property of {lean}`ProjectiveTensor 𝕜 E F`. -/
@[simp]
theorem liftIsometry_coe (B : E →L[𝕜] F →L[𝕜] G) (u : ProjectiveTensor 𝕜 E F) :
    liftIsometry 𝕜 E F G B u = ProjectiveTensor.liftIsometry 𝕜 E F G B u :=
  ContinuousLinearMap.fromCompletion_apply_coe _ u

/-- The bilinear map corresponding to an operator {lean}`l` on the completed projective tensor
product is $`(x, y) \mapsto l(x \otimes y)`. -/
@[simp]
theorem liftIsometry_symm_apply_apply (l : CompletedProjectiveTensor 𝕜 E F →L[𝕜] G) (x : E)
    (y : F) : (liftIsometry 𝕜 E F G).symm l x y = l (⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E F) := by
  obtain ⟨B, rfl⟩ := (liftIsometry 𝕜 E F G).surjective l
  simp

/-- Composing the operator induced by a bilinear map {lean}`B` with {lean}`mapL f g` gives the
operator induced by $`(x, y) \mapsto B(f(x), g(y))`. -/
theorem liftIsometry_comp_mapL (B : E' →L[𝕜] F' →L[𝕜] G) (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    liftIsometry 𝕜 E' F' G B ∘L mapL f g = liftIsometry 𝕜 E F G (B.bilinearComp f g) :=
  continuousLinearMap_ext fun x y ↦ by simp

end Lift

end CompletedProjectiveTensor

namespace CompletedInjectiveTensor

/-- Two bounded operators from the completed injective tensor product to a Hausdorff space agree
when they agree on pure tensors. -/
@[ext]
theorem continuousLinearMap_ext {M : Type*} [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
    [T2Space M] {l l' : CompletedInjectiveTensor 𝕜 E F →L[𝕜] M}
    (h : ∀ x y, l (⟨x ⊗ₜ y⟩ : InjectiveTensor 𝕜 E F) = l' (⟨x ⊗ₜ y⟩ : InjectiveTensor 𝕜 E F)) :
    l = l' := by
  have h' : l ∘L Completion.toComplL = l' ∘L Completion.toComplL :=
    InjectiveTensor.continuousLinearMap_ext fun x y ↦ by simpa using h x y
  exact DFunLike.coe_injective <|
    Completion.ext l.continuous l'.continuous fun u ↦ by simpa using congr($h' u)

/-- The bounded operator $`x \otimes y \mapsto f(x) \otimes g(y)` between completed injective tensor
products induced by bounded operators {lean}`f` and {lean}`g`. -/
noncomputable def mapL (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    CompletedInjectiveTensor 𝕜 E F →L[𝕜] CompletedInjectiveTensor 𝕜 E' F' :=
  (InjectiveTensor.mapL f g).completion

/-- On the algebraic tensor product, the induced operator is {lean}`InjectiveTensor.mapL f g`. -/
@[simp]
theorem mapL_coe (f : E →L[𝕜] E') (g : F →L[𝕜] F') (u : InjectiveTensor 𝕜 E F) :
    mapL f g u = InjectiveTensor.mapL f g u :=
  ContinuousLinearMap.completion_apply_coe _ u

/-- The induced operator is the extension of {lean}`InjectiveTensor.mapL f g` to the completions. -/
theorem mapL_eq_completion (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapL f g = (InjectiveTensor.mapL f g).completion :=
  (rfl)

/-- The operator induced by {lean}`f` and {lean}`g` on completed injective tensor products has norm
at most $`\|f\| \cdot \|g\|`. -/
theorem norm_mapL_le (f : E →L[𝕜] E') (g : F →L[𝕜] F') : ‖mapL f g‖ ≤ ‖f‖ * ‖g‖ :=
  (ContinuousLinearMap.norm_completion _).trans_le (InjectiveTensor.norm_mapL_le f g)

/-- The identity operators induce the identity of the completed injective tensor product. -/
@[simp]
theorem mapL_id :
    mapL (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.id 𝕜 F) =
      ContinuousLinearMap.id 𝕜 (CompletedInjectiveTensor 𝕜 E F) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- The operator induced on completed injective tensor products respects composition. -/
theorem mapL_comp (f₂ : E' →L[𝕜] E'') (f₁ : E →L[𝕜] E') (g₂ : F' →L[𝕜] F'') (g₁ : F →L[𝕜] F') :
    mapL (f₂ ∘L f₁) (g₂ ∘L g₁) = mapL f₂ g₂ ∘L mapL f₁ g₁ :=
  continuousLinearMap_ext fun _ _ ↦ by simp

end CompletedInjectiveTensor

/-- The contraction from the completed projective to the completed injective tensor product is
natural: it intertwines the operators induced by {lean}`f` and {lean}`g`. -/
theorem CompletedProjectiveTensor.toCompletedInjectiveTensor_comp_mapL (f : E →L[𝕜] E')
    (g : F →L[𝕜] F') :
    toCompletedInjectiveTensor 𝕜 E' F' ∘L mapL f g =
      CompletedInjectiveTensor.mapL f g ∘L toCompletedInjectiveTensor 𝕜 E F :=
  continuousLinearMap_ext fun x y ↦ by simp

end TauCeti

namespace TauCeti.CompletedProjectiveTensor

variable {𝕜 E E' F F' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- Injectivity of the contraction $`E \hat{\otimes}_\pi F \to E \hat{\otimes}_\varepsilon F`
descends along bounded linear retractions in both factors. -/
theorem injective_toCompletedInjectiveTensor_of_leftInverse
    {i₁ : E →L[𝕜] E'} {r₁ : E' →L[𝕜] E} (h₁ : Function.LeftInverse r₁ i₁)
    {i₂ : F →L[𝕜] F'} {r₂ : F' →L[𝕜] F} (h₂ : Function.LeftInverse r₂ i₂)
    (hinj : Function.Injective (toCompletedInjectiveTensor 𝕜 E' F')) :
    Function.Injective (toCompletedInjectiveTensor 𝕜 E F) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  have hr₁ : r₁ ∘L i₁ = ContinuousLinearMap.id 𝕜 E := ContinuousLinearMap.ext h₁
  have hr₂ : r₂ ∘L i₂ = ContinuousLinearMap.id 𝕜 F := ContinuousLinearMap.ext h₂
  have hmap : toCompletedInjectiveTensor 𝕜 E' F' (mapL i₁ i₂ u) = 0 := by
    simpa [hu] using congr($(toCompletedInjectiveTensor_comp_mapL i₁ i₂) u)
  have himg : mapL i₁ i₂ u = 0 := hinj (hmap.trans (map_zero _).symm)
  simpa [hr₁, hr₂, himg] using congr($(mapL_comp r₁ i₁ r₂ i₂) u)

/-- Injectivity of $`E \hat{\otimes}_\pi F \to E \hat{\otimes}_\varepsilon F` descends along a
bounded linear retraction in the left factor. -/
theorem injective_toCompletedInjectiveTensor_of_leftInverse_left
    {i : E →L[𝕜] E'} {r : E' →L[𝕜] E} (h : Function.LeftInverse r i)
    (hinj : Function.Injective (toCompletedInjectiveTensor 𝕜 E' F)) :
    Function.Injective (toCompletedInjectiveTensor 𝕜 E F) :=
  injective_toCompletedInjectiveTensor_of_leftInverse (i₂ := .id 𝕜 F) (r₂ := .id 𝕜 F) h
    (fun _ ↦ rfl) hinj

/-- Injectivity of $`E \hat{\otimes}_\pi F \to E \hat{\otimes}_\varepsilon F` descends along a
bounded linear retraction in the right factor. -/
theorem injective_toCompletedInjectiveTensor_of_leftInverse_right
    {i : F →L[𝕜] F'} {r : F' →L[𝕜] F} (h : Function.LeftInverse r i)
    (hinj : Function.Injective (toCompletedInjectiveTensor 𝕜 E F')) :
    Function.Injective (toCompletedInjectiveTensor 𝕜 E F) :=
  injective_toCompletedInjectiveTensor_of_leftInverse (i₁ := .id 𝕜 E) (r₁ := .id 𝕜 E)
    (fun _ ↦ rfl) h hinj

section Trace

variable {𝕜 D E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [SeminormedAddCommGroup D] [NormedSpace 𝕜 D]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜 E) in
/-- The *tensor trace* (a continuous $`\mathbb{k}`-linear map from $`E^* \hat{\otimes}_\pi E` to
$`\mathbb{k}`) sending $`f \otimes x` to $`f(x)`: the bounded linear functional induced by the
evaluation pairing $`(f, x) \mapsto f x`. -/
noncomputable def trace : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E →L[𝕜] 𝕜 :=
  liftIsometry 𝕜 (StrongDual 𝕜 E) E 𝕜 (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 E))

/-- The tensor trace sends a pure tensor $`f \otimes x` to {lean}`f x`. -/
@[simp]
theorem trace_coe_tmul (f : StrongDual 𝕜 E) (x : E) :
    trace 𝕜 E (⟨f ⊗ₜ x⟩ : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) E) = f x := by
  simp [trace]

/-- The tensor trace is a contraction. -/
theorem norm_trace_le : ‖trace 𝕜 E‖ ≤ 1 := by
  rw [trace, LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.norm_id_le

/-- Cyclicity of the tensor trace: for {lean}`A : E →L[𝕜] D` and $`u \in D^* \hat{\otimes}_\pi E`,
pulling the left factor back along {lean}`A` and tracing on {lean}`E` agrees with pushing the right
factor forward along {lean}`A` and tracing on {lean}`D`. -/
theorem trace_mapL_precomp (A : E →L[𝕜] D)
    (u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 D) E) :
    trace 𝕜 E (mapL (ContinuousLinearMap.precomp 𝕜 A) (ContinuousLinearMap.id 𝕜 E) u) =
      trace 𝕜 D (mapL (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 D)) A u) := by
  have h : trace 𝕜 E ∘L mapL (ContinuousLinearMap.precomp 𝕜 A) (ContinuousLinearMap.id 𝕜 E) =
      trace 𝕜 D ∘L mapL (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 D)) A :=
    continuousLinearMap_ext fun g x ↦ by simp
  exact congr($h u)

end Trace

end TauCeti.CompletedProjectiveTensor
