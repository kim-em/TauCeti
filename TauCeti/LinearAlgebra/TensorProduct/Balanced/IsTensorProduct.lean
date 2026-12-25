/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension of scalars to a ring that factors as a tensor product

Let $`f : R \to S` be a homomorphism of algebras, possibly noncommutative, over a commutative
semiring $`k`, and let $`g : M \to S` be a $`k`-linear map. Suppose that $`S` is the tensor product
of $`M` and $`R` over $`k` through the products $`g(m) \cdot f(r)`, in the sense of Mathlib's
{name}`IsTensorProduct`. Then for every left $`R`-module $`W` the extension of scalars
$`S \otimes_R W` is $`M \otimes_{k} W`: the $`k`-linear map $`M \otimes_{k} W \to S \otimes_R W`,
$`m \otimes w \mapsto g m \otimes w`, is bijective, and its inverse sends
$`(g(m) \cdot f(r)) \otimes w` to $`m \otimes r \cdot w`. No freeness or flatness is assumed. For
commutative $`R` this is a case of Mathlib's {name}`IsTensorProduct.assoc`.

The hypothesis holds for the tensor product $`S = M \otimes_{k} R` of two algebras
({name (scope := "TauCeti.RingTheory.TensorProduct.Basic")}`TauCeti.Algebra.TensorProduct.isTensorProduct_mul_includeLeft_includeRight`).
By the Poincaré--Birkhoff--Witt theorem it also holds for the enveloping algebra of a Lie algebra
with two complementary Lie subalgebras that are free modules
({name (scope := "TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition")}`LieSubalgebra.isTensorProduct_mul`).

## Main definitions

* {forward}`IsTensorProduct.tensorEquivBalancedExtension`: the $`k`-linear equivalence
  $`M \otimes_{k} W \simeq S \otimes_R W`.

## Main results

* {forward}`IsTensorProduct.tensorEquivBalancedExtension_smul`: the equivalence respects every
  action on $`M` that $`g` carries to left multiplication in $`S`.
* {forward}`IsTensorProduct.map_tensorEquivBalancedExtension`: the equivalence is natural in $`W`.
-/

public section

open TauCeti TensorProduct

namespace IsTensorProduct

variable {k R S M W W' : Type*} [CommSemiring k] [Ring R] [Ring S] [Algebra k R] [Algebra k S]
  [AddCommMonoid M] [Module k M] [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W]
  {g : M →ₗ[k] S} {f : R →ₐ[k] S}

local notation "Φ" => RingHomClass.toRingHom f

variable (h : IsTensorProduct ((LinearMap.mul k S).compl₁₂ g f.toLinearMap))

-- The private maps below relate `S ⊗_R W` to `W ⊗[k] M` instead of `M ⊗[k] W`. Mathlib's
-- subtraction on a tensor product comes from the left factor, and `M` need not be a group.

variable (W) in
/-- The map $`S \to \operatorname{Hom}(W, W \otimes M)` that sends $`g(m) \cdot f(r)` to
$`w \mapsto r \cdot w \otimes m`. -/
private noncomputable def toHom : S →ₗ[k] W →ₗ[k] W ⊗[k] M :=
  h.lift <| (LinearMap.llcomp k W W (W ⊗[k] M)).compl₁₂ (TensorProduct.mk k W M).flip
    (Algebra.lsmul k k W).toLinearMap

private theorem toHom_mul (m : M) (r : R) (w : W) :
    h.toHom W (g m * f r) w = (r • w) ⊗ₜ m := by
  have hmul : g m * f r = (LinearMap.mul k S).compl₁₂ g f.toLinearMap m r := by simp
  rw [hmul, toHom, h.lift_eq]
  simp

private theorem toHom_mul_apply (s : S) (r : R) (w : W) :
    h.toHom W (s * f r) w = h.toHom W s (r • w) := by
  induction s using h.inductionOn with
  | tmul m r' =>
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply]
    rw [mul_assoc, ← map_mul, toHom_mul, toHom_mul, mul_smul]
  | add s t hs ht =>
    rw [add_mul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hs, ht]

variable (W) in
/-- The map $`S \otimes_R W \to W \otimes M` that sends $`(g(m) \cdot f(r)) \otimes w` to
$`r \cdot w \otimes m`.
-/
private noncomputable def toTensor : BalancedExtension Φ W →+ W ⊗[k] M :=
  (BalancedTensorProduct.lift (k := ℤ) (A := R)
    (LinearMap.mk₂ ℤ (fun s w ↦ h.toHom W ((BalancedExtension.Scalars.of Φ).symm s) w)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp only [map_zsmul, LinearMap.smul_apply])
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp only [map_zsmul]))
    fun r s w ↦ by
      obtain ⟨s, rfl⟩ := (BalancedExtension.Scalars.of Φ).surjective s
      simpa using h.toHom_mul_apply s r w).toAddMonoidHom

private theorem toTensor_tmul (s : S) (w : W) :
    h.toTensor W (BalancedExtension.tmul Φ s w) = h.toHom W s w := by
  simp [toTensor, BalancedExtension.tmul_def]

variable [Module k (BalancedExtension (RingHomClass.toRingHom f) W)]
  [IsScalarTower k S (BalancedExtension (RingHomClass.toRingHom f) W)]

variable (W g f) in
/-- The map $`W \otimes M \to S \otimes_R W`, $`w \otimes m \mapsto g m \otimes w`. -/
private noncomputable def ofTensor : W ⊗[k] M →ₗ[k] BalancedExtension Φ W :=
  TensorProduct.lift <| LinearMap.mk₂ k (fun w m ↦ BalancedExtension.tmul Φ (g m) w)
    (fun w w' m ↦ BalancedExtension.tmul_add _ _ _)
    (fun c w m ↦ by rw [BalancedExtension.tmul_smul', BalancedExtension.smul_tmul'])
    (fun w m m' ↦ by rw [map_add, BalancedExtension.add_tmul])
    (fun c w m ↦ by rw [map_smul, BalancedExtension.smul_tmul'])

private theorem ofTensor_tmul (w : W) (m : M) :
    ofTensor W g f (w ⊗ₜ m) = BalancedExtension.tmul Φ (g m) w := by
  simp [ofTensor]

private theorem toTensor_ofTensor (t : W ⊗[k] M) : h.toTensor W (ofTensor W g f t) = t := by
  induction t with
  | tmul w m => simpa [ofTensor_tmul, toTensor_tmul] using h.toHom_mul m 1 w
  | add s t hs ht => rw [map_add, map_add, hs, ht]

private theorem ofTensor_toTensor (x : BalancedExtension Φ W) :
    ofTensor W g f (h.toTensor W x) = x := by
  induction x using BalancedExtension.induction_on with
  | tmul s w =>
    rw [toTensor_tmul]
    induction s using h.inductionOn with
    | tmul m r =>
      simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply]
      rw [toHom_mul, ofTensor_tmul, BalancedExtension.tmul_smul, RingHom.coe_coe]
    | add s t hs ht =>
      rw [map_add, LinearMap.add_apply, map_add, hs, ht, BalancedExtension.add_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

include h in
private theorem ofTensor_bijective : Function.Bijective (ofTensor W g f) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨h.toTensor W, h.toTensor_ofTensor, h.ofTensor_toTensor⟩

variable (W) in
/-- *Extension of scalars to a ring that factors as a tensor product.* Let $`f : R \to S` be a
homomorphism of {lean}`k`-algebras and $`g : M \to S` a {lean}`k`-linear map such that {lean}`S` is
the tensor product of {lean}`M` and {lean}`R` through the products $`g(m) \cdot f(r)`. For every
left {lean}`R`-module {lean}`W`, the map $`M \otimes_{k} W \to S \otimes_R W`,
$`m \otimes w \mapsto g m \otimes w`, is a {lean}`k`-linear equivalence.

Here {lean}`k` may act on $`S \otimes_R W` by any action compatible with that of {lean}`S`; activate
{name}`TauCeti.BalancedExtension.moduleBase` locally when there is none. -/
noncomputable def tensorEquivBalancedExtension : M ⊗[k] W ≃ₗ[k] BalancedExtension Φ W :=
  (TensorProduct.comm k M W).trans (.ofBijective (ofTensor W g f) h.ofTensor_bijective)

@[simp]
theorem tensorEquivBalancedExtension_tmul (m : M) (w : W) :
    h.tensorEquivBalancedExtension W (m ⊗ₜ w) = BalancedExtension.tmul Φ (g m) w := by
  simp [tensorEquivBalancedExtension, ofTensor_tmul]

/-- The inverse equivalence sends $`(g(m) \cdot f(r)) \otimes w` to $`m \otimes r \cdot w`. -/
@[simp]
theorem tensorEquivBalancedExtension_symm_mul_tmul (m : M) (r : R) (w : W) :
    (h.tensorEquivBalancedExtension W).symm (BalancedExtension.tmul Φ (g m * f r) w) =
      m ⊗ₜ (r • w) := by
  rw [LinearEquiv.symm_apply_eq, tensorEquivBalancedExtension_tmul, BalancedExtension.tmul_smul,
    RingHom.coe_coe]

/-- The inverse equivalence sends $`g m \otimes w` to $`m \otimes w`. -/
@[simp]
theorem tensorEquivBalancedExtension_symm_tmul (m : M) (w : W) :
    (h.tensorEquivBalancedExtension W).symm (BalancedExtension.tmul Φ (g m) w) = m ⊗ₜ w := by
  rw [LinearEquiv.symm_apply_eq, tensorEquivBalancedExtension_tmul]

/-- If {lean}`g` carries the action of {lean}`a` on {lean}`M` to left multiplication by {lean}`s` in
{lean}`S`, then {name}`tensorEquivBalancedExtension` carries the action of {lean}`a` on
$`M \otimes_{k} W` to the action of {lean}`s` on $`S \otimes_R W`. -/
theorem tensorEquivBalancedExtension_smul {A : Type*} [Monoid A] [DistribMulAction A M]
    [SMulCommClass k A M] {a : A} {s : S} (hs : ∀ m, g (a • m) = s * g m) (t : M ⊗[k] W) :
    h.tensorEquivBalancedExtension W (a • t) = s • h.tensorEquivBalancedExtension W t := by
  induction t with
  | tmul m w =>
    rw [smul_tmul', tensorEquivBalancedExtension_tmul, tensorEquivBalancedExtension_tmul, hs,
      BalancedExtension.smul_tmul]
  | add t t' ht ht' => rw [smul_add, map_add, map_add, ht, ht', smul_add]

/-- {name}`tensorEquivBalancedExtension` is natural in the {lean}`R`-module {lean}`W`. -/
theorem map_tensorEquivBalancedExtension [AddCommGroup W'] [Module k W'] [Module R W']
    [IsScalarTower k R W'] [Module k (BalancedExtension Φ W')]
    [IsScalarTower k S (BalancedExtension Φ W')] (φ : W →ₗ[R] W') (t : M ⊗[k] W) :
    BalancedExtension.map Φ φ (h.tensorEquivBalancedExtension W t) =
      h.tensorEquivBalancedExtension W' (LinearMap.lTensor M (φ.restrictScalars k) t) := by
  induction t with
  | tmul m w => simp
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

end IsTensorProduct
