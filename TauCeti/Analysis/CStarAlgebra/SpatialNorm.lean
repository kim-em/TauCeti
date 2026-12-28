/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.NonUnitalStarAlgebra
public import TauCeti.Algebra.Star.TensorProductLift
public import TauCeti.Analysis.InnerProductSpace.Operator.VectorFunctional
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.Slice
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The spatial C\*-norm on an algebraic tensor product of operator algebras

Let $`E` and $`F` be Hilbert spaces over $`\Bbbk = \mathbb{R}` or $`\mathbb{C}`, with completed
Hilbert tensor product $`E \otimes_2 F = \operatorname{Completion}(E \otimes_{\Bbbk} F)`. A bounded
operator $`a` on $`E` and a bounded operator $`b` on $`F` give the bounded operator
$`a \otimes b` on $`E \otimes_2 F`, namely {name}`TensorProduct.mapLCompletion` applied to $`a`
and $`b`. For concrete operator algebras $`A \subseteq \mathcal{B}(E)` and
$`B \subseteq \mathcal{B}(F)` (non-unital star subalgebras), these operators form the star
homomorphism $`A \otimes_{\Bbbk} B \to \mathcal{B}(E \otimes_2 F)`,
$`a \otimes b \mapsto a \otimes b` ({forward}`NonUnitalStarSubalgebra.spatialTensorHom` of $`A`
and $`B`): it is the product of the amplifications $`a \otimes 1` and $`1 \otimes b`, which
commute. More generally, star homomorphisms
$`\pi : A \to \mathcal{B}(E)` and $`\rho : B \to \mathcal{B}(F)` from arbitrary star algebras give
the star homomorphism $`a \otimes b \mapsto \pi(a) \otimes \rho(b)`
({forward}`NonUnitalStarAlgHom.spatialTensorHom` of $`\pi` and $`\rho`); the concrete version is
the one for the inclusions.

These homomorphisms are *injective* for injective $`\pi` and $`\rho`
({forward}`NonUnitalStarAlgHom.spatialTensorHom_injective`), in particular for concrete operator
algebras ({forward}`NonUnitalStarSubalgebra.spatialTensorHom_injective`). Already the linear map
$`\mathcal{B}(E, E') \otimes_{\Bbbk} \mathcal{B}(F, F') \to \mathcal{B}(E \otimes_2 F, E' \otimes_2 F')`
is injective ({forward}`TauCeti.spatialTensorLinearMap_injective`): write
$`x = \sum_i a_i \otimes c_i` along a basis $`(c_i)` of $`\mathcal{B}(F, F')`; testing $`x` on
vectors $`\xi \otimes \eta` against $`\xi' \otimes \eta'` gives
$`\langle \eta', (\sum_i \langle \xi', a_i \xi \rangle c_i) \eta \rangle = 0`, so every
$`\langle \xi', a_i \xi \rangle` vanishes and so does every $`a_i`. The map
$`A \otimes_{\Bbbk} B \to \mathcal{B}(E) \otimes_{\Bbbk} \mathcal{B}(F)`,
$`a \otimes b \mapsto \pi(a) \otimes \rho(b)`, is injective because vector spaces are flat.

So $`\|x\|_{\min} = \|\operatorname{spatialTensorHom}(A, B)(x)\|` is a norm on
$`A \otimes_{\Bbbk} B` ({forward}`NonUnitalStarSubalgebra.spatialNorm`), the *spatial* C*-norm
relative to the given representations $`A \subseteq \mathcal{B}(E)` and
$`B \subseteq \mathcal{B}(F)`: it is submultiplicative, satisfies the C*-identity
$`\|x^\star x\|_{\min} = \|x\|_{\min}^2`, and $`\|a \otimes b\|_{\min} = \|a\| \|b\|`. The
*spatial tensor product* $`A \otimes_{\min} B` ({forward}`NonUnitalStarSubalgebra.minTensor` of
$`A` and $`B`) is the norm closure of the image, a closed star subalgebra of
$`\mathcal{B}(E \otimes_2 F)`.

For inclusions $`A_0 \le A` and $`B_0 \le B` of concrete operator algebras on the same spaces, the
induced star homomorphism $`A_0 \otimes_{\Bbbk} B_0 \to A \otimes_{\Bbbk} B`
({forward}`NonUnitalStarSubalgebra.tensorInclusion`) is injective and isometric for the spatial
norms ({forward}`NonUnitalStarSubalgebra.spatialNorm_tensorInclusion`), and
$`A_0 \otimes_{\min} B_0 \subseteq A \otimes_{\min} B`
({forward}`NonUnitalStarSubalgebra.minTensor_mono`): the spatial tensor homomorphism of $`A` and
$`B` extends that of $`A_0` and $`B_0`.

Both are defined from the chosen concrete representations. This file does not prove that they are
independent of the representations (Takesaki I, Theorem IV.4.9), nor that the spatial norm is the
smallest C\*-norm on $`A \otimes_{\Bbbk} B`; the subscript $`\min` is only the conventional name.

## Main declarations

* {forward}`TauCeti.spatialTensorLinearMap`: the linear map
  $`\mathcal{B}(E, E') \otimes_{\Bbbk} \mathcal{B}(F, F') \to \mathcal{B}(E \otimes_2 F, E' \otimes_2 F')`,
  with its matrix coefficients {forward}`TauCeti.inner_spatialTensorLinearMap`, its right slices
  {forward}`TauCeti.sliceRight_spatialTensorLinearMap` (and
  {forward}`TauCeti.sliceRight_spatialTensorLinearMap_rTensor` for $`(\pi \otimes 1)(y)`),
  {forward}`TauCeti.spatialTensorLinearMap_injective`, and its invariance under the flip
  $`E \otimes_2 F \simeq F \otimes_2 E` ({forward}`TauCeti.spatialTensorLinearMap_comm_apply`,
  {forward}`TauCeti.norm_spatialTensorLinearMap_comm`).
* {forward}`NonUnitalStarAlgHom.spatialTensorHom` of $`\pi` and $`\rho`: the star homomorphism
  $`A \otimes_{\Bbbk} B \to \mathcal{B}(E \otimes_2 F)` of representations, with
  {forward}`NonUnitalStarAlgHom.spatialTensorHom_tmul` and
  {forward}`NonUnitalStarAlgHom.spatialTensorHom_injective`.
* {forward}`NonUnitalStarSubalgebra.spatialTensorHom` of $`A` and $`B`: the star homomorphism
  $`A \otimes_{\Bbbk} B \to \mathcal{B}(E \otimes_2 F)`, with
  {forward}`NonUnitalStarSubalgebra.spatialTensorHom_tmul` and
  {forward}`NonUnitalStarSubalgebra.spatialTensorHom_injective`.
* {forward}`NonUnitalStarSubalgebra.spatialNorm` of $`A` and $`B`: the spatial norm, with
  {forward}`NonUnitalStarSubalgebra.spatialNorm_eq_zero_iff`,
  {forward}`NonUnitalStarSubalgebra.spatialNorm_add_le`,
  {forward}`NonUnitalStarSubalgebra.spatialNorm_smul`,
  {forward}`NonUnitalStarSubalgebra.spatialNorm_star`,
  {forward}`NonUnitalStarSubalgebra.spatialNorm_mul_le`,
  {forward}`NonUnitalStarSubalgebra.spatialNorm_star_mul_self`,
  {forward}`NonUnitalStarSubalgebra.spatialNorm_tmul` and the flip invariance
  {forward}`NonUnitalStarSubalgebra.spatialNorm_comm`.
* {forward}`NonUnitalStarSubalgebra.minTensor` of $`A` and $`B`: the spatial tensor product
  $`A \otimes_{\min} B`, with {forward}`NonUnitalStarSubalgebra.mem_minTensor_iff`,
  {forward}`NonUnitalStarSubalgebra.isClosed_minTensor`,
  {forward}`NonUnitalStarSubalgebra.minTensor_le` and
  {forward}`NonUnitalStarSubalgebra.mapLCompletion_mem_minTensor`.
* {forward}`NonUnitalStarSubalgebra.toMinTensor` of $`A` and $`B`: the star homomorphism
  $`A \otimes_{\Bbbk} B \to A \otimes_{\min} B`, with
  {forward}`NonUnitalStarSubalgebra.norm_toMinTensor` and
  {forward}`NonUnitalStarSubalgebra.denseRange_toMinTensor`; continuous maps out of
  $`A \otimes_{\min} B` are determined on the algebraic tensor product
  ({forward}`NonUnitalStarSubalgebra.minTensor_funext`), and continuous linear maps on pure
  tensors $`a \otimes b`
  ({forward}`NonUnitalStarSubalgebra.minTensor_continuousLinearMap_ext`).
* {forward}`NonUnitalStarSubalgebra.tensorInclusion`,
  {forward}`NonUnitalStarSubalgebra.spatialNorm_tensorInclusion`,
  {forward}`NonUnitalStarSubalgebra.minTensor_mono`: functoriality for inclusions.

## References

* M. Takesaki, _Theory of Operator Algebras I_, Chapter IV, §4 (Theorem IV.4.9 is the
  representation independence of the spatial norm).
-/

public section

noncomputable section

open UniformSpace TensorProduct ContinuousLinearMap
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E F E' F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']

/-! ### The linear map on operator spaces -/

variable (𝕜 E F E' F') in
/-- The linear map $`B(E, E') \otimes_{\mathbb{k}} B(F, F') \to B(E \otimes_2 F, E' \otimes_2 F')`,
$`a \otimes b \mapsto a \otimes b`. -/
def spatialTensorLinearMap :
    (E →L[𝕜] E') ⊗[𝕜] (F →L[𝕜] F') →ₗ[𝕜] Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E' ⊗[𝕜] F') :=
  TensorProduct.lift <| LinearMap.mk₂ 𝕜 mapLCompletion mapLCompletion_add_left
    mapLCompletion_smul_left mapLCompletion_add_right mapLCompletion_smul_right

@[simp]
theorem spatialTensorLinearMap_tmul (a : E →L[𝕜] E') (b : F →L[𝕜] F') :
    spatialTensorLinearMap 𝕜 E F E' F' (a ⊗ₜ b) = mapLCompletion a b :=
  (rfl)

/-- Testing $`a \otimes b` on $`\xi \otimes \eta` against $`\xi' \otimes \eta'` gives
$`\langle \xi', a \xi \rangle \langle \eta', b \eta \rangle`: for every {lean}`x`, the matrix
coefficient of {forward_lean}`spatialTensorLinearMap x` is that of the operator in $`B(F, F')`
obtained by applying the vector functional $`a \mapsto \langle \xi', a \xi \rangle` to the first
factor of {lean}`x`. -/
theorem inner_spatialTensorLinearMap (ξ : E) (ξ' : E') (η : F) (η' : F')
    (x : (E →L[𝕜] E') ⊗[𝕜] (F →L[𝕜] F')) :
    ⟪((ξ' ⊗ₜ η' : E' ⊗[𝕜] F') : Completion (E' ⊗[𝕜] F')),
        spatialTensorLinearMap 𝕜 E F E' F' x ((ξ ⊗ₜ η : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F))⟫_𝕜 =
      ⟪η', TensorProduct.lid 𝕜 (F →L[𝕜] F')
        ((vectorFunctional (𝕜 := 𝕜) ξ ξ').toLinearMap.rTensor (F →L[𝕜] F') x) η⟫_𝕜 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, add_apply, inner_add_right, hx, hy]
  | tmul a b =>
    simp [UniformSpace.Completion.inner_coe, inner_smul_right]

/-- The right slice of the operator {forward_lean}`spatialTensorLinearMap x` at $`(\eta, \eta')` is
the contraction of {lean}`x` against the vector functional
$`b \mapsto \langle \eta', b \eta \rangle` on its second factor. -/
@[simp]
theorem sliceRight_spatialTensorLinearMap [CompleteSpace E'] (x : (E →L[𝕜] E') ⊗[𝕜] (F →L[𝕜] F'))
    (η : F) (η' : F') :
    sliceRight η η' (spatialTensorLinearMap 𝕜 E F E' F' x) =
      LinearMap.tensorComponent (vectorFunctional η η' : (F →L[𝕜] F') →L[𝕜] 𝕜).toLinearMap x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- The right slice of $`(\pi \otimes 1)(y)` at $`(g, f)` is {lean}`π` applied to the contraction of
{lean}`y` against the vector functional $`b \mapsto \langle f, b g \rangle` on its second factor. -/
theorem sliceRight_spatialTensorLinearMap_rTensor {A : Type*} [AddCommGroup A] [Module 𝕜 A]
    [CompleteSpace E'] (π : A →ₗ[𝕜] E →L[𝕜] E') (y : A ⊗[𝕜] (F →L[𝕜] F')) (g : F) (f : F') :
    sliceRight g f (spatialTensorLinearMap 𝕜 E F E' F' (π.rTensor _ y)) =
      π (LinearMap.tensorComponent
        (vectorFunctional g f : (F →L[𝕜] F') →L[𝕜] 𝕜).toLinearMap y) := by
  rw [sliceRight_spatialTensorLinearMap, LinearMap.rTensor, LinearMap.tensorComponent_map,
    LinearMap.comp_id]

/-- *Injectivity of the spatial tensor map* on the full operator spaces. -/
theorem spatialTensorLinearMap_injective :
    Function.Injective (spatialTensorLinearMap 𝕜 E F E' F') := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  let c := Module.Free.chooseBasis 𝕜 (F →L[𝕜] F')
  set m := TensorProduct.equivFinsuppOfBasisRight c x with hm
  have hxm : x = m.sum fun i a ↦ a ⊗ₜ c i := by
    rw [hm, ← TensorProduct.equivFinsuppOfBasisRight_symm_apply, LinearEquiv.symm_apply_apply]
  suffices m = 0 by
    rw [hxm, this, Finsupp.sum_zero_index]
  refine Finsupp.ext fun i ↦ ContinuousLinearMap.ext fun ξ ↦ ext_inner_left 𝕜 fun ξ' ↦ ?_
  -- The operator `Σⱼ ⟪ξ', m j ξ⟫ c j` vanishes: test `x` on `ξ ⊗ η` against `ξ' ⊗ η'`.
  have hω : (m.sum fun j a ↦ vectorFunctional ξ ξ' a • c j) = 0 := by
    refine ContinuousLinearMap.ext fun η ↦ ext_inner_left 𝕜 (E := F') fun η' ↦ ?_
    have := inner_spatialTensorLinearMap ξ ξ' η η' x
    rw [hx, hxm, map_finsuppSum, map_finsuppSum] at this
    simpa [LinearMap.rTensor_tmul, TensorProduct.lid_tmul] using this.symm
  -- Its `i`-th coordinate along the basis `c` is `⟪ξ', m i ξ⟫`.
  have hωi : vectorFunctional ξ ξ' (m i) = 0 := by
    have := congrArg (fun y ↦ c.repr y i) hω
    by_cases hi : m i = 0
    · simp [hi]
    · simpa [map_finsuppSum, Finsupp.sum_apply, Finsupp.single_apply, hi] using this
  simpa using hωi

/-! ### The flip -/

/-- The flip of completed tensor products intertwines {name}`spatialTensorLinearMap` and its flipped
version. -/
theorem spatialTensorLinearMap_comm_apply (x : (E →L[𝕜] E') ⊗[𝕜] (F →L[𝕜] F'))
    (u : Completion (E ⊗[𝕜] F)) :
    spatialTensorLinearMap 𝕜 F E F' E' (TensorProduct.comm 𝕜 _ _ x)
        ((commIsometry 𝕜 E F).completion u) =
      (commIsometry 𝕜 E' F').completion (spatialTensorLinearMap 𝕜 E F E' F' x u) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simpa using mapLCompletion_commIsometry_completion a b u
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]

/-- *Flip invariance*: $`\|(b \otimes a)\| = \|(a \otimes b)\|` for the spatial operator of a tensor
and of its flip. -/
theorem norm_spatialTensorLinearMap_comm (x : (E →L[𝕜] E') ⊗[𝕜] (F →L[𝕜] F')) :
    ‖spatialTensorLinearMap 𝕜 F E F' E' (TensorProduct.comm 𝕜 _ _ x)‖ =
      ‖spatialTensorLinearMap 𝕜 E F E' F' x‖ := by
  -- The flipped operator is the original one conjugated by the flip isometries.
  have h : spatialTensorLinearMap 𝕜 F E F' E' (TensorProduct.comm 𝕜 _ _ x) =
      ((commIsometry 𝕜 E' F').completion : Completion (E' ⊗[𝕜] F') →L[𝕜] _) ∘L
        spatialTensorLinearMap 𝕜 E F E' F' x ∘L
          ((commIsometry 𝕜 E F).completion.symm : Completion (F ⊗[𝕜] E) →L[𝕜] _) := by
    ext v
    obtain ⟨u, rfl⟩ := (commIsometry 𝕜 E F).completion.surjective v
    rw [spatialTensorLinearMap_comm_apply]
    simp only [comp_apply, LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.symm_apply_apply]
  rw [h, opNorm_linearIsometryEquiv_comp, opNorm_comp_linearIsometryEquiv]

end TauCeti

/-! ### Representations -/

namespace NonUnitalStarAlgHom

open TauCeti

variable {𝕜 A B E F : Type*} [RCLike 𝕜] [NonUnitalRing A] [StarRing A] [Module 𝕜 A]
  [NonUnitalRing B] [StarRing B] [Module 𝕜 B]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace E] [CompleteSpace F]

variable [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 A A] [StarModule 𝕜 A] [SMulCommClass 𝕜 B B]
  [IsScalarTower 𝕜 B B] [StarModule 𝕜 B]

/-- The *spatial tensor homomorphism* of representations $`\pi : A \to B(E)` and
$`\rho : B \to B(F)`: the star homomorphism $`A \otimes_{\mathbb{k}} B \to B(E \otimes_2 F)`,
$`a \otimes b \mapsto \pi a \otimes \rho b`, the product of the commuting amplifications
$`\pi a \otimes 1` and $`1 \otimes \rho b`. -/
def spatialTensorHom (π : A →⋆ₙₐ[𝕜] (E →L[𝕜] E)) (ρ : B →⋆ₙₐ[𝕜] (F →L[𝕜] F)) :
    A ⊗[𝕜] B →⋆ₙₐ[𝕜] (Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F)) :=
  Algebra.TensorProduct.liftNonUnitalStarAlgHom (π.rTensorCompletion F) (ρ.lTensorCompletion E)
    (π.commute_rTensorCompletion_lTensorCompletion ρ)

/-- Unfolding {name}`NonUnitalStarAlgHom.spatialTensorHom`. -/
theorem spatialTensorHom_def (π : A →⋆ₙₐ[𝕜] (E →L[𝕜] E)) (ρ : B →⋆ₙₐ[𝕜] (F →L[𝕜] F)) :
    π.spatialTensorHom ρ =
      Algebra.TensorProduct.liftNonUnitalStarAlgHom (π.rTensorCompletion F)
        (ρ.lTensorCompletion E) (π.commute_rTensorCompletion_lTensorCompletion ρ) :=
  (rfl)

/-- The spatial tensor homomorphism of {lean}`π` and {lean}`ρ` sends $`a \otimes b` to the operator
$`\pi a \otimes \rho b`. -/
@[simp]
theorem spatialTensorHom_tmul (π : A →⋆ₙₐ[𝕜] (E →L[𝕜] E)) (ρ : B →⋆ₙₐ[𝕜] (F →L[𝕜] F)) (a : A)
    (b : B) : π.spatialTensorHom ρ (a ⊗ₜ b) = mapLCompletion (π a) (ρ b) := by
  simp [spatialTensorHom_def, ContinuousLinearMap.mul_def,
    rTensorCompletion_comp_lTensorCompletion]

/-- The spatial tensor homomorphism of {lean}`π` and {lean}`ρ` factors through the full operator
algebras. -/
theorem spatialTensorHom_apply (π : A →⋆ₙₐ[𝕜] (E →L[𝕜] E)) (ρ : B →⋆ₙₐ[𝕜] (F →L[𝕜] F))
    (x : A ⊗[𝕜] B) :
    π.spatialTensorHom ρ x =
      spatialTensorLinearMap 𝕜 E F E F
        (TensorProduct.map (π : A →ₗ[𝕜] E →L[𝕜] E) (ρ : B →ₗ[𝕜] F →L[𝕜] F) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul a b => simp

/-- *For faithful representations, the spatial tensor homomorphism is injective.* -/
theorem spatialTensorHom_injective {π : A →⋆ₙₐ[𝕜] (E →L[𝕜] E)} {ρ : B →⋆ₙₐ[𝕜] (F →L[𝕜] F)}
    (hπ : Function.Injective π) (hρ : Function.Injective ρ) :
    Function.Injective (π.spatialTensorHom ρ) := by
  have h := spatialTensorLinearMap_injective.comp (TensorProduct.map_injective_of_flat_flat
    (π : A →ₗ[𝕜] E →L[𝕜] E) (ρ : B →ₗ[𝕜] F →L[𝕜] F) hπ hρ)
  intro x y hxy
  rw [spatialTensorHom_apply, spatialTensorHom_apply] at hxy
  exact h hxy

end NonUnitalStarAlgHom

/-! ### Concrete operator algebras -/

namespace NonUnitalStarSubalgebra

open TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace E] [CompleteSpace F]
  (A : NonUnitalStarSubalgebra 𝕜 (E →L[𝕜] E)) (B : NonUnitalStarSubalgebra 𝕜 (F →L[𝕜] F))

/-- The *spatial tensor homomorphism* of concrete operator algebras $`A \subseteq B(E)` and
$`B \subseteq B(F)`: the star homomorphism $`A \otimes_{\mathbb{k}} B \to B(E \otimes_2 F)`,
$`a \otimes b \mapsto a \otimes b`, the spatial tensor homomorphism of the two inclusions. -/
def spatialTensorHom :
    A ⊗[𝕜] B →⋆ₙₐ[𝕜] (Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F)) :=
  (NonUnitalStarSubalgebraClass.subtype A).spatialTensorHom (NonUnitalStarSubalgebraClass.subtype B)

/-- Unfolding {name}`NonUnitalStarSubalgebra.spatialTensorHom`. -/
theorem spatialTensorHom_def :
    spatialTensorHom A B =
      (NonUnitalStarSubalgebraClass.subtype A).spatialTensorHom
        (NonUnitalStarSubalgebraClass.subtype B) :=
  (rfl)

/-- The spatial tensor homomorphism sends $`a \otimes b` to the operator $`a \otimes b`. -/
@[simp]
theorem spatialTensorHom_tmul (a : A) (b : B) :
    spatialTensorHom A B (a ⊗ₜ b) = mapLCompletion (a : E →L[𝕜] E) (b : F →L[𝕜] F) := by
  simp [spatialTensorHom_def]

/-- The spatial tensor homomorphism factors through the full operator algebras. -/
theorem spatialTensorHom_apply (x : A ⊗[𝕜] B) :
    spatialTensorHom A B x =
      spatialTensorLinearMap 𝕜 E F E F
        (TensorProduct.map (NonUnitalStarSubalgebraClass.subtype A : A →ₗ[𝕜] E →L[𝕜] E)
          (NonUnitalStarSubalgebraClass.subtype B : B →ₗ[𝕜] F →L[𝕜] F) x) := by
  rw [spatialTensorHom_def, NonUnitalStarAlgHom.spatialTensorHom_apply]

/-- *The spatial tensor homomorphism is injective.* -/
theorem spatialTensorHom_injective : Function.Injective (spatialTensorHom A B) := by
  rw [spatialTensorHom_def]
  exact NonUnitalStarAlgHom.spatialTensorHom_injective Subtype.val_injective Subtype.val_injective

/-! ### The spatial norm -/

/-- The *spatial norm* $`\|x\|_{\min} =` {lean}`‖spatialTensorHom A B x‖` on
$`A \otimes_{\mathbb{k}} B`, the norm of the operator on $`E \otimes_2 F`. -/
def spatialNorm (x : A ⊗[𝕜] B) : ℝ :=
  ‖spatialTensorHom A B x‖

/-- Unfolding {name}`NonUnitalStarSubalgebra.spatialNorm`. -/
theorem spatialNorm_def (x : A ⊗[𝕜] B) : spatialNorm A B x = ‖spatialTensorHom A B x‖ :=
  (rfl)

/-- The spatial norm is nonnegative. -/
theorem spatialNorm_nonneg (x : A ⊗[𝕜] B) : 0 ≤ spatialNorm A B x :=
  norm_nonneg _

/-- *The spatial norm is definite*, by injectivity of the spatial tensor homomorphism. -/
@[simp]
theorem spatialNorm_eq_zero_iff {x : A ⊗[𝕜] B} : spatialNorm A B x = 0 ↔ x = 0 := by
  rw [spatialNorm_def, norm_eq_zero,
    (injective_iff_map_eq_zero' _).1 (spatialTensorHom_injective A B)]

/-- The spatial norm of $`0` is $`0`. -/
@[simp]
theorem spatialNorm_zero : spatialNorm A B 0 = 0 := by
  rw [spatialNorm_eq_zero_iff]

/-- The spatial norm is invariant under the star operation. -/
@[simp]
theorem spatialNorm_star (x : A ⊗[𝕜] B) : spatialNorm A B (star x) = spatialNorm A B x := by
  rw [spatialNorm_def, spatialNorm_def, map_star]
  exact norm_star (spatialTensorHom A B x)

/-- The triangle inequality for the spatial norm. -/
theorem spatialNorm_add_le (x y : A ⊗[𝕜] B) :
    spatialNorm A B (x + y) ≤ spatialNorm A B x + spatialNorm A B y := by
  simpa only [spatialNorm_def, map_add] using norm_add_le _ _

/-- Homogeneity of the spatial norm. -/
theorem spatialNorm_smul (c : 𝕜) (x : A ⊗[𝕜] B) :
    spatialNorm A B (c • x) = ‖c‖ * spatialNorm A B x := by
  simp only [spatialNorm_def, map_smul, norm_smul]

/-- *The spatial norm is submultiplicative.* -/
theorem spatialNorm_mul_le (x y : A ⊗[𝕜] B) :
    spatialNorm A B (x * y) ≤ spatialNorm A B x * spatialNorm A B y := by
  simpa only [spatialNorm_def, map_mul] using norm_mul_le _ _

/-- _The C\*-identity for the spatial norm_: $`\|x^\star x\|_{\min} = \|x\|_{\min}^2`. -/
theorem spatialNorm_star_mul_self (x : A ⊗[𝕜] B) :
    spatialNorm A B (star x * x) = spatialNorm A B x ^ 2 := by
  rw [spatialNorm_def, spatialNorm_def, map_mul, map_star, sq]
  exact CStarRing.norm_star_mul_self

/-- *The spatial norm is a cross norm*: $`\|a \otimes b\|_{\min} = \|a\| \|b\|`. -/
@[simp]
theorem spatialNorm_tmul (a : A) (b : B) : spatialNorm A B (a ⊗ₜ b) = ‖a‖ * ‖b‖ := by
  rw [spatialNorm_def, spatialTensorHom_tmul, norm_mapLCompletion, AddSubgroupClass.coe_norm,
    AddSubgroupClass.coe_norm]

/-- *Flip invariance of the spatial norm*: $`\|\tau(x)\|_{\min} = \|x\|_{\min}` for the flip
$`\tau : A \otimes_{\mathbb{k}} B \simeq B \otimes_{\mathbb{k}} A`. -/
@[simp]
theorem spatialNorm_comm (x : A ⊗[𝕜] B) :
    spatialNorm B A (TensorProduct.comm 𝕜 A B x) = spatialNorm A B x := by
  rw [spatialNorm_def, spatialNorm_def, spatialTensorHom_apply, spatialTensorHom_apply,
    TensorProduct.map_comm, norm_spatialTensorLinearMap_comm]

/-! ### The spatial tensor product -/

/-- The *spatial tensor product* $`A \otimes_{\min} B`: the norm closure in $`B(E \otimes_2 F)` of
the image of the algebraic tensor product $`A \otimes_{\mathbb{k}} B`, a closed star subalgebra. -/
def minTensor : NonUnitalStarSubalgebra 𝕜 (Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F)) :=
  (NonUnitalStarAlgHom.range (spatialTensorHom A B)).topologicalClosure

/-- Unfolding {name}`NonUnitalStarSubalgebra.minTensor`. -/
theorem minTensor_def :
    minTensor A B = (NonUnitalStarAlgHom.range (spatialTensorHom A B)).topologicalClosure :=
  (rfl)

/-- As a set of operators, the spatial tensor product is the closure of the range of the spatial
tensor homomorphism. -/
@[simp]
theorem coe_minTensor :
    (minTensor A B : Set (Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F))) =
      closure (Set.range (spatialTensorHom A B)) := by
  rw [minTensor_def, coe_topologicalClosure, NonUnitalStarAlgHom.coe_range]

/-- An operator lies in the spatial tensor product iff it is a norm limit of images of the
algebraic tensor product. -/
theorem mem_minTensor_iff {T : Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F)} :
    T ∈ minTensor A B ↔ T ∈ closure (Set.range (spatialTensorHom A B)) := by
  rw [← SetLike.mem_coe, coe_minTensor]

/-- The spatial tensor product is closed, so over {lean}`ℂ` it is a C\*-algebra. -/
instance isClosed_minTensor :
    IsClosed (minTensor A B : Set (Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F))) :=
  isClosed_topologicalClosure _

/-- The spatial tensor product contains the image of the algebraic tensor product. -/
@[simp]
theorem spatialTensorHom_mem_minTensor (x : A ⊗[𝕜] B) : spatialTensorHom A B x ∈ minTensor A B :=
  le_topologicalClosure _ ⟨x, rfl⟩

/-- The spatial tensor product is the smallest closed star subalgebra containing the image of the
algebraic tensor product. -/
theorem minTensor_le
    {S : NonUnitalStarSubalgebra 𝕜 (Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F))}
    (hS : IsClosed (S : Set (Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F))))
    (h : NonUnitalStarAlgHom.range (spatialTensorHom A B) ≤ S) : minTensor A B ≤ S :=
  topologicalClosure_minimal _ h hS

/-- The spatial tensor product contains the operators $`a \otimes b` for $`a \in A` and $`b \in B`.
-/
theorem mapLCompletion_mem_minTensor {a : E →L[𝕜] E} {b : F →L[𝕜] F} (ha : a ∈ A) (hb : b ∈ B) :
    mapLCompletion a b ∈ minTensor A B := by
  simpa using spatialTensorHom_mem_minTensor A B (⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩)

/-- The spatial tensor homomorphism with codomain the spatial tensor product,
$`A \otimes_{\mathbb{k}} B \to A \otimes_{\min} B`. -/
def toMinTensor : A ⊗[𝕜] B →⋆ₙₐ[𝕜] minTensor A B :=
  NonUnitalStarAlgHom.codRestrict (spatialTensorHom A B) (minTensor A B)
    (spatialTensorHom_mem_minTensor A B)

/-- As an operator on $`E \otimes_2 F`, {lean}`toMinTensor A B x` is {lean}`spatialTensorHom A B x`.
-/
@[simp]
theorem coe_toMinTensor (x : A ⊗[𝕜] B) :
    (toMinTensor A B x : Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F)) =
      spatialTensorHom A B x :=
  (rfl)

/-- The norm of {lean}`x` in the spatial tensor product is its spatial norm. -/
theorem norm_toMinTensor (x : A ⊗[𝕜] B) : ‖toMinTensor A B x‖ = spatialNorm A B x := by
  rw [spatialNorm_def, ← coe_toMinTensor, AddSubgroupClass.coe_norm]

/-- The algebraic tensor product is dense in the spatial tensor product. -/
theorem denseRange_toMinTensor : DenseRange (toMinTensor A B) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  exact (coe_minTensor A B).subset

variable {A B} in
/-- Two continuous maps out of the spatial tensor product $`A \otimes_{\min} B` that agree on the
dense algebraic tensor product agree. -/
theorem minTensor_funext {G : Type*} [TopologicalSpace G] [T2Space G]
    {f g : minTensor A B → G} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f (toMinTensor A B x) = g (toMinTensor A B x)) : f = g :=
  (denseRange_toMinTensor A B).equalizer hf hg (funext h)

variable {A B} in
/-- Two continuous linear maps out of the spatial tensor product agree when they agree on pure
tensors $`a \otimes b`: these span the algebraic tensor product, which is dense. -/
@[ext]
theorem minTensor_continuousLinearMap_ext {G : Type*} [TopologicalSpace G] [AddCommMonoid G]
    [Module 𝕜 G] [T2Space G] {f g : minTensor A B →L[𝕜] G}
    (h : ∀ a b, f (toMinTensor A B (a ⊗ₜ b)) = g (toMinTensor A B (a ⊗ₜ b))) : f = g := by
  refine DFunLike.coe_injective <| (denseRange_toMinTensor A B).equalizer
    (map_continuous f) (map_continuous g) (funext fun x ↦ ?_)
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact h a b
  | add x y hx hy => simp only [Function.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]

/-! ### Functoriality for inclusions -/

section Inclusion

variable {A B} {A₀ : NonUnitalStarSubalgebra 𝕜 (E →L[𝕜] E)}
  {B₀ : NonUnitalStarSubalgebra 𝕜 (F →L[𝕜] F)} (hA : A₀ ≤ A) (hB : B₀ ≤ B)

/-- The star homomorphism $`A_0 \otimes_{\mathbb{k}} B_0 \to A \otimes_{\mathbb{k}} B`,
$`a \otimes b \mapsto a \otimes b`, induced by inclusions $`A_0 \le A` and $`B_0 \le B`. -/
def tensorInclusion : A₀ ⊗[𝕜] B₀ →⋆ₙₐ[𝕜] A ⊗[𝕜] B :=
  Algebra.TensorProduct.mapNonUnitalStarAlgHom (inclusion hA) (inclusion hB)

/-- The induced star homomorphism sends $`a \otimes b` to $`a \otimes b`. -/
@[simp]
theorem tensorInclusion_tmul (a : A₀) (b : B₀) :
    tensorInclusion hA hB (a ⊗ₜ b) = inclusion hA a ⊗ₜ inclusion hB b :=
  Algebra.TensorProduct.mapNonUnitalStarAlgHom_tmul _ _ _ _

/-- For inclusions $`A_0 \le A` and $`B_0 \le B`, the spatial tensor homomorphism of {lean}`A` and
{lean}`B` extends that of {lean}`A₀` and {lean}`B₀`. -/
@[simp]
theorem spatialTensorHom_tensorInclusion (x : A₀ ⊗[𝕜] B₀) :
    spatialTensorHom A B (tensorInclusion hA hB x) = spatialTensorHom A₀ B₀ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul a b => simp

/-- The map of algebraic tensor products induced by inclusions is injective. -/
theorem tensorInclusion_injective : Function.Injective (tensorInclusion hA hB) := by
  rw [tensorInclusion, Algebra.TensorProduct.coe_mapNonUnitalStarAlgHom]
  exact TensorProduct.map_injective_of_flat_flat _ _ (inclusion_injective hA)
    (inclusion_injective hB)

/-- *The spatial norm is functorial for inclusions*: for $`A_0 \le A` and $`B_0 \le B`, the
inclusion $`A_0 \otimes_{\mathbb{k}} B_0 \to A \otimes_{\mathbb{k}} B` is isometric for the spatial
norms. -/
@[simp]
theorem spatialNorm_tensorInclusion (x : A₀ ⊗[𝕜] B₀) :
    spatialNorm A B (tensorInclusion hA hB x) = spatialNorm A₀ B₀ x := by
  rw [spatialNorm_def, spatialNorm_def, spatialTensorHom_tensorInclusion]

include hA hB in
/-- *Monotonicity of the spatial tensor product*:
$`A_0 \otimes_{\min} B_0 \subseteq A \otimes_{\min} B` for $`A_0 \le A` and $`B_0 \le B`. As both
are closed star subalgebras of $`B(E \otimes_2 F)` carrying the operator norm, the inclusion is
isometric. -/
@[gcongr]
theorem minTensor_mono : minTensor A₀ B₀ ≤ minTensor A B :=
  minTensor_le A₀ B₀ (isClosed_minTensor A B) (by
    rintro _ ⟨x, rfl⟩
    have h := spatialTensorHom_mem_minTensor A B (tensorInclusion hA hB x)
    rw [spatialTensorHom_tensorInclusion] at h
    exact h)

/-- The inclusion $`A_0 \otimes_{\min} B_0 \to A \otimes_{\min} B` extends the inclusion of
algebraic tensor products. -/
@[simp]
theorem inclusion_toMinTensor (x : A₀ ⊗[𝕜] B₀) :
    inclusion (minTensor_mono hA hB) (toMinTensor A₀ B₀ x) =
      toMinTensor A B (tensorInclusion hA hB x) :=
  Subtype.ext <| by simp

end Inclusion

end NonUnitalStarSubalgebra
