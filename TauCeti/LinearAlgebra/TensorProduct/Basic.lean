/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.RingTheory.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor-product naturality, contractions and trace identities

This file records how tensor reassociation interacts with tensoring composite maps, and that
$`f \otimes 𝟙` sends pure tensors with a left factor in the kernel of $`f` to zero. It defines
contraction against a linear functional on the right factor, bundled as a linear map in the
functional, and records its behavior on pure tensors and under tensor-product maps.
Such contractions extract coordinates and test tensor identities, supporting componentwise
arguments about coactions and weight spaces. The file also proves the tensor identity that makes
the Casimir element of a trace commute with multiplication, and writes every tensor as a sum of
pure tensors over a finite spanning family of the right factor. It also expands pure tensors
with a multiset sum in one factor, and pure tensors of two finite linear combinations. Finally,
it shows that a scalar action which can be moved across $`M \otimes_{R} N` can also be moved across
$`M \otimes_{R} (N \otimes_{K} P)`.

## Main declarations

* {forward}`LinearMap.assoc_rTensor_lTensor_comp`: reassociation commutes with tensoring a composite
  map.
* {forward}`LinearMap.lTensor_rTensor_comm`: tensoring maps on the two factors commutes elementwise.
* {forward}`LinearMap.rTensor_map_comp_tensorTensorTensorComm` and
  {forward}`LinearMap.lTensor_map_comp_tensorTensorTensorComm`: the tensor shuffle commutes with
  maps on either pair of factors.
* {forward}`LinearMap.lTensor_lTensor_of_comp_eq_smul`: composing {name}`LinearMap.lTensor` with
  maps whose composite is scalar multiplication yields scalar multiplication by the extended scalar.
* {forward}`LinearMap.baseChange_bijective_of_comp_eq_smul`: a linear map with scalar inverse
  composites becomes bijective after base change to an algebra in which both scalars are units.
* {forward}`LinearMap.rTensor_add_lTensor_comp_rTensor_comp_self`: the twisted co-Leibniz operator
  $`b \otimes 𝟙 + (𝟙 \otimes d) \circ (\tau \otimes 𝟙)` on $`N \otimes P` composed with itself, for
  $`\tau` anticommuting with $`b`;
  {forward}`LinearMap.rTensor_add_lTensor_comp_rTensor_comp_self_of_comp_self_eq_id` simplifies it
  for an involution $`\tau`.
* {forward}`LinearMap.injective_rTensor_congr`: injectivity of $`f \otimes 𝟙 M` is invariant under
  isomorphisms of $`M`.
* {forward}`LinearMap.tmul_mem_ker_rTensor`: tensoring an element of the kernel of $`f` with any
  $`w` gives an element of the kernel of $`f \otimes 𝟙`.
* {forward}`TauCeti.tensorProductMulLeft`: multiply the first two algebra factors in
  $`S \otimes (S \otimes M)`.
* {forward}`LinearMap.tensorComponent`: contraction against the right factor of a tensor product.
* {forward}`LinearMap.lTensor_smulRight_apply`: the rank-one endomorphism
  $`u \mapsto \varphi u \cdot n` acting on the right factor is contraction against $`\varphi`
  followed by $`\cdot \otimes n`.
* {forward}`LinearMap.tensorComponentEquiv`: tensors as linear maps from the dual of a finite
  projective right factor.
* {forward}`LinearMap.sum_tensorComponent_tmul`: reconstruct a tensor from a dual family.
* {forward}`LinearMap.tensorComponent_eq_liftBaseChange`: contraction as scalar-linear extension.
* {forward}`LinearMap.tensorComponent_map`, {forward}`LinearMap.tensorComponent_rTensor` and
  {forward}`LinearMap.tensorComponent_lTensor`: naturality of contraction under
  {name}`TensorProduct.map`.
* {forward}`LinearMap.tensorComponent_assoc_symm`: contraction commutes with reassociation.
* {forward}`LinearMap.comp_tensorComponent`: contraction commutes with a functional on the left.
* {forward}`LinearMap.tensorComponent_dualDistrib_tensorTensorTensorComm`: contraction against a
  product of two functionals distributes over the exchange of the middle factors.
* {forward}`LinearMap.tensorComponent_comp_tensorComponent`: successive contractions combine after
  reassociation.
* {forward}`LinearMap.tensorComponent_comp_tensorComponent_assoc_symm_comm`: successive contractions
  after reordering equal contraction by a pure dual.
* {forward}`LinearMap.tensorComponent_mul`: contracting a product in an algebra tensor product
  against a functional which splits on products splits the contraction accordingly.
* {forward}`LinearMap.lid_lTensor_apply` and {forward}`LinearMap.rid_rTensor_apply`: naturality of
  the left and right tensor unitors.
* {forward}`LinearMap.sum_mul_tmul_eq_sum_tmul_mul`: the Casimir element of a trace commutes with
  multiplication.
* {forward}`TensorProduct.tmul_multiset_sum`, {forward}`TensorProduct.multiset_sum_tmul`: a pure
  tensor with a multiset sum in one factor is the sum of the pure tensors.
* {forward}`TensorProduct.sum_smul_tmul_sum_smul`: the pure tensor of two finite linear combinations
  is the double sum $`\sum_i \sum_j (a_i b_j) \cdot (x_i \otimes y_j)`.
* {forward}`TensorProduct.map_neg_left` and {forward}`TensorProduct.map_neg_right`: negating either
  argument of {name}`TensorProduct.map` negates the tensor-product map.
* {forward}`TensorProduct.exists_eq_sum_tmul_of_span_eq_top`: over a finite spanning family of the
  right factor, every tensor is a sum of pure tensors with those right factors.
* {forward}`TensorProduct.nontrivial_right`: the right factor is nontrivial when the tensor product
  is.
* {forward}`TensorProduct.mk_one_eq_rTensor_comp_lid_symm`: the map $`M \to A \otimes_{R} M`,
  $`m \mapsto 1 \otimes m`, is the structure map $`R \to A` tensored with $`M`.
* {forward}`TensorProduct.injective_mk_one_iff`: $`m \mapsto 1 \otimes m` is injective iff the
  structure map $`R \to A` stays injective after tensoring with $`M`.
* {forward}`TensorProduct.tensorTensorTensorComm_comm_tmul_comm`: exchanging the factors of both
  arguments of {forward_lean (ns := TensorProduct.CompatibleSMul)}`tensorTensorTensorComm` exchanges
  the factors of its value.
* {forward}`TensorProduct.outerComm`: three-factor tensor reversal
  $`M \otimes (N \otimes P) \simeq P \otimes (N \otimes M)`.
* {forward}`TensorProduct.outerComm_comp_assoc_comp_rTensor`,
  {forward}`TensorProduct.outerComm_comp_lTensor`: naturality of
  {forward (full := TensorProduct.outerComm)}`outerComm` with maps into a tensor product on either
  factor.
* {forward}`TensorProduct.assoc_rTensor_tensorTensorTensorComm_tmul`: reassociating both arguments
  of {forward_lean (ns := TensorProduct.CompatibleSMul)}`tensorTensorTensorComm` reassociates its
  value, and {forward}`TensorProduct.assoc_rTensor_comp_map_tensorTensorTensorComm_tmul` is its form
  after maps into the first two factors.
* {forward}`TensorProduct.CompatibleSMul.tensorProduct`: $`K`-balanced and $`R`-balanced tensors
  agreeing in $`M \otimes_{R} N` agree in $`M \otimes_{R} (N \otimes_{K} P)`.
* {forward}`TensorProduct.equivOfCompatibleSMul_tmul` and
  {forward}`TensorProduct.equivOfCompatibleSMul_symm_tmul`: evaluating
  {name}`TensorProduct.equivOfCompatibleSMul` and its inverse on pure tensors.
* {forward}`TensorProduct.map_sum_left` and {forward}`TensorProduct.map_sum_right`: the tensor
  product of linear maps is additive in each factor over finite sums.
* {forward}`TensorProduct.map_sub_left` and {forward}`TensorProduct.map_sub_right`, with their
  applied forms {forward}`TensorProduct.map_sub_left_apply` and
  {forward}`TensorProduct.map_sub_right_apply`: the tensor product of linear maps is subtractive in
  each factor.

## References

* L. Kadison, _New examples of Frobenius extensions_, University Lecture Series 14, AMS, 1999
  (dual bases of Frobenius algebras and extensions, and their Casimir elements).
-/

public section

open TensorProduct
open scoped TensorProduct

namespace LinearMap

universe u v w x y

variable {R : Type u} {M : Type v} {N : Type w}
variable [CommSemiring R] [AddCommMonoid M] [Module R M]
variable [AddCommMonoid N] [Module R N]

section Naturality

variable {P Q S T : Type*}
variable [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
variable [AddCommMonoid S] [Module R S] [AddCommMonoid T] [Module R T]

/-- Mapping the first and third factors commutes with the tensor shuffle. -/
theorem rTensor_map_comp_tensorTensorTensorComm (f : M →ₗ[R] S) (g : P →ₗ[R] T) :
    (map f g).rTensor (N ⊗[R] Q) ∘ₗ
        (tensorTensorTensorComm R M N P Q).toLinearMap =
      (tensorTensorTensorComm R S N T Q).toLinearMap ∘ₗ
        map (f.rTensor N) (g.rTensor Q) := by
  simpa only [rTensor_def, map_id] using
    (tensorTensorTensorComm_comp_map R f (id : N →ₗ[R] N) g (id : Q →ₗ[R] Q)).symm

/-- Mapping the second and fourth factors commutes with the tensor shuffle. -/
theorem lTensor_map_comp_tensorTensorTensorComm (f : N →ₗ[R] S) (g : Q →ₗ[R] T) :
    (map f g).lTensor (M ⊗[R] P) ∘ₗ
        (tensorTensorTensorComm R M N P Q).toLinearMap =
      (tensorTensorTensorComm R M S P T).toLinearMap ∘ₗ
        map (f.lTensor M) (g.lTensor P) := by
  simpa only [lTensor_def, map_id] using
    (tensorTensorTensorComm_comp_map R (id : M →ₗ[R] M) f (id : P →ₗ[R] P) g).symm

/-- Reassociation commutes with tensoring a composite linear map and changing the last factor. -/
theorem assoc_rTensor_lTensor_comp (f : N →ₗ[R] P) (g : Q →ₗ[R] S)
    (ρ : M →ₗ[R] T ⊗[R] N) (t : M ⊗[R] Q) :
    TensorProduct.assoc R T P S ((f.lTensor T ∘ₗ ρ).rTensor S (g.lTensor M t)) =
      TensorProduct.map id (TensorProduct.map f g)
        (TensorProduct.assoc R T N Q (ρ.rTensor Q t)) := by
  simp only [lTensor_def, rTensor_map, comp_id]
  rw [← map_rTensor, ← TensorProduct.map_map_assoc]

/-- Tensoring maps on the two factors commutes, elementwise: $`(𝟙 \otimes g) \circ (f \otimes 𝟙)`
and $`(f \otimes 𝟙) \circ (𝟙 \otimes g)` agree on every element. -/
theorem lTensor_rTensor_comm (f : M →ₗ[R] P) (g : N →ₗ[R] Q) (x : M ⊗[R] N) :
    g.lTensor P (f.rTensor N x) = f.rTensor Q (g.lTensor M x) := by
  rw [← comp_apply, lTensor_comp_rTensor, ← rTensor_comp_lTensor, comp_apply]

/-- If {lean}`g₂ ∘ₗ g₁ = r • LinearMap.id`, then
{lean}`g₂.lTensor W (g₁.lTensor W x) = algebraMap R W r • x`. -/
theorem lTensor_lTensor_of_comp_eq_smul {W A B : Type*} [Semiring W] [Algebra R W]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    (g₁ : A →ₗ[R] B) (g₂ : B →ₗ[R] A) {r : R} (hg : g₂ ∘ₗ g₁ = r • LinearMap.id)
    (x : W ⊗[R] A) :
    g₂.lTensor W (g₁.lTensor W x) = algebraMap R W r • x := by
  rw [← LinearMap.lTensor_comp_apply, hg, LinearMap.lTensor_smul, LinearMap.lTensor_id,
    LinearMap.smul_apply, LinearMap.id_apply, IsScalarTower.algebraMap_smul]

/-- A linear map {lean}`f` with two scalar inverse composites, {lean}`g ∘ₗ f = r • id` and
{lean}`f ∘ₗ g = s • id`, becomes bijective after base change to any algebra {lean}`A` in which both
scalars become units. -/
theorem baseChange_bijective_of_comp_eq_smul {f : M →ₗ[R] N} {g : N →ₗ[R] M} {r s : R}
    (hgf : g ∘ₗ f = r • LinearMap.id) (hfg : f ∘ₗ g = s • LinearMap.id)
    (A : Type*) [Semiring A] [Algebra R A] (hr : IsUnit (algebraMap R A r))
    (hs : IsUnit (algebraMap R A s)) :
    Function.Bijective (f.baseChange A) := by
  have hgfA (x) := lTensor_lTensor_of_comp_eq_smul (W := A) f g hgf x
  have hfgA (y) := lTensor_lTensor_of_comp_eq_smul (W := A) g f hfg y
  simp only [← baseChange_eq_lTensor] at hgfA hfgA
  refine ⟨fun x y hxy ↦ hr.smul_left_cancel.1 ?_, fun y ↦ ?_⟩
  · rw [← hgfA, ← hgfA, hxy]
  · obtain ⟨z, rfl⟩ := hs.smul_bijective.surjective y
    exact ⟨g.baseChange A z, hfgA z⟩

/-- Injectivity of $`f \otimes 𝟙 M` only depends on {lean}`M` up to isomorphism. -/
theorem injective_rTensor_congr (f : N →ₗ[R] P) (e : M ≃ₗ[R] Q) :
    Function.Injective (f.rTensor M) ↔ Function.Injective (f.rTensor Q) := by
  have h : e.lTensor P ∘ f.rTensor M = f.rTensor Q ∘ e.lTensor N :=
    funext fun x ↦ lTensor_rTensor_comm f e.toLinearMap x
  rw [← EquivLike.comp_injective _ (e.lTensor P), h, EquivLike.injective_comp]

/-- Tensoring with any {lean}`w` sends the kernel of a linear map {lean}`f` into the kernel of
$`f \otimes 𝟙`. -/
theorem tmul_mem_ker_rTensor {f : N →ₗ[R] P} {x : N} (hx : x ∈ ker f) (w : M) :
    x ⊗ₜ w ∈ ker (f.rTensor M) := by
  rw [mem_ker, rTensor_tmul, mem_ker.mp hx, zero_tmul]

/-- Tensoring any {lean}`w` with the kernel of a linear map {lean}`f` lands in the kernel of
$`𝟙 \otimes f`. -/
theorem tmul_mem_ker_lTensor {f : N →ₗ[R] P} {x : N} (w : M) (hx : x ∈ ker f) :
    w ⊗ₜ x ∈ ker (f.lTensor M) := by
  rw [mem_ker, lTensor_tmul, mem_ker.mp hx, tmul_zero]

/-- Composing the twisted co-Leibniz operator $`b \otimes 𝟙 + (𝟙 \otimes d) \circ (\tau \otimes 𝟙)`
on $`N \otimes P` with itself: if {lean}`τ` anticommutes with {lean}`b`, the cross terms cancel and
the composite is
$`(b \circ b) \otimes 𝟙 + (𝟙 \otimes (d \circ d)) \circ ((\tau \circ \tau) \otimes 𝟙)`. -/
theorem rTensor_add_lTensor_comp_rTensor_comp_self (b τ : N →ₗ[R] N) (d : P →ₗ[R] P)
    (hodd : b ∘ₗ τ + τ ∘ₗ b = 0) :
    (b.rTensor P + d.lTensor N ∘ₗ τ.rTensor P) ∘ₗ (b.rTensor P + d.lTensor N ∘ₗ τ.rTensor P) =
      (b ∘ₗ b).rTensor P + (d ∘ₗ d).lTensor N ∘ₗ (τ ∘ₗ τ).rTensor P := by
  refine ext fun w ↦ ?_
  have hcross : TensorProduct.map (b ∘ₗ τ) d w + TensorProduct.map (τ ∘ₗ b) d w = 0 := by
    rw [← LinearMap.add_apply, ← TensorProduct.map_add_left, hodd, TensorProduct.map_zero_left,
      LinearMap.zero_apply]
  have hcommute (y : N ⊗[R] P) : τ.rTensor P (d.lTensor N y) = d.lTensor N (τ.rTensor P y) :=
    (lTensor_rTensor_comm τ d y).symm
  have hlast : d.lTensor N (τ.rTensor P (d.lTensor N (τ.rTensor P w))) =
      (d ∘ₗ d).lTensor N ((τ ∘ₗ τ).rTensor P w) := by
    rw [hcommute, ← lTensor_comp_apply, ← rTensor_comp_apply]
  have hcrossLeft :
      b.rTensor P (d.lTensor N (τ.rTensor P w)) = TensorProduct.map (b ∘ₗ τ) d w := by
    rw [← comp_apply, rTensor_comp_lTensor, map_rTensor]
  have hcrossRight :
      d.lTensor N (τ.rTensor P (b.rTensor P w)) = TensorProduct.map (τ ∘ₗ b) d w := by
    rw [← rTensor_comp_apply, ← comp_apply, lTensor_comp_rTensor]
  simp only [LinearMap.add_apply, comp_apply, map_add]
  rw [hcrossLeft, hcrossRight, hlast, ← rTensor_comp_apply]
  rw [show ∀ A B X Y : N ⊗[R] P, A + Y + (X + B) = A + B + (X + Y) from fun A B X Y ↦ by abel,
    hcross, add_zero]

/-- Composing the twisted co-Leibniz operator $`b \otimes 𝟙 + (𝟙 \otimes d) \circ (\tau \otimes 𝟙)`
on $`N \otimes P` with itself: if {lean}`τ` is an involution anticommuting with {lean}`b`, the cross
terms cancel and the composite is $`(b \circ b) \otimes 𝟙 + 𝟙 \otimes (d \circ d)`. -/
theorem rTensor_add_lTensor_comp_rTensor_comp_self_of_comp_self_eq_id (b τ : N →ₗ[R] N)
    (d : P →ₗ[R] P) (hτ : τ ∘ₗ τ = id) (hodd : b ∘ₗ τ + τ ∘ₗ b = 0) :
    (b.rTensor P + d.lTensor N ∘ₗ τ.rTensor P) ∘ₗ (b.rTensor P + d.lTensor N ∘ₗ τ.rTensor P) =
      (b ∘ₗ b).rTensor P + (d ∘ₗ d).lTensor N := by
  rw [rTensor_add_lTensor_comp_rTensor_comp_self b τ d hodd, hτ, rTensor_id, comp_id]

end Naturality

/-- Apply a linear functional to the right factor of a tensor, linearly in the functional. -/
noncomputable def tensorComponent : (N →ₗ[R] R) →ₗ[R] M ⊗[R] N →ₗ[R] M :=
  (compRight R (TensorProduct.rid R M).toLinearMap).comp (lTensorHom M)

/-- Contraction is the tensor product of the functional with the identity, followed by the
right tensor unitor. -/
theorem tensorComponent_def (phi : N →ₗ[R] R) :
    tensorComponent (M := M) phi = (TensorProduct.rid R M).toLinearMap ∘ₗ phi.lTensor M := (rfl)

/-- A right tensor component sends a pure tensor to the corresponding scalar multiple. -/
@[simp]
theorem tensorComponent_tmul (phi : N →ₗ[R] R) (m : M) (n : N) :
    tensorComponent (R := R) (M := M) phi (m ⊗ₜ[R] n) = phi n • m := by
  simp [tensorComponent]

/-- The endomorphism $`u \mapsto \varphi u \cdot n` acting on the right factor of $`M \otimes N`
contracts that factor against $`\varphi` and puts {lean}`n` in its place. -/
theorem lTensor_smulRight_apply (phi : N →ₗ[R] R) (n : N) (z : M ⊗[R] N) :
    (phi.smulRight n).lTensor M z = tensorComponent phi z ⊗ₜ[R] n := by
  induction z using TensorProduct.inductionOn with
  | tmul m u => simp [TensorProduct.smul_tmul]
  | add z z' hz hz' => simp [hz, hz', TensorProduct.add_tmul]

/-- For a finite projective right factor, contraction identifies tensors with linear maps
from its dual. This is {name}`dualTensorHomEquiv` transported through {name}`Module.evalEquiv` and
{name}`TensorProduct.comm`. -/
noncomputable def tensorComponentEquiv [Module.Projective R N] [Module.Finite R N] :
    M ⊗[R] N ≃ₗ[R] (Module.Dual R N →ₗ[R] M) :=
  TensorProduct.comm R M N ≪≫ₗ
    TensorProduct.congr (Module.evalEquiv R N) (.refl R M) ≪≫ₗ
    dualTensorHomEquiv R (Module.Dual R N) M

/-- Evaluating the tensor–dual-Hom equivalence is contraction against the given functional. -/
@[simp]
theorem tensorComponentEquiv_apply [Module.Projective R N] [Module.Finite R N]
    (x : M ⊗[R] N) (φ : Module.Dual R N) :
    tensorComponentEquiv x φ = tensorComponent φ x := by
  induction x using TensorProduct.inductionOn with
  | tmul m n => simp [tensorComponentEquiv]
  | add x y hx hy => simp [hx, hy]

/-- A family of vectors and functionals that reconstructs each vector also reconstructs
any tensor, by contracting its second factor. The family need not be linearly independent. -/
theorem sum_tensorComponent_tmul {ι : Type*} [Fintype ι]
    (b : ι → N) (φ : ι → N →ₗ[R] R)
    (hb : ∀ x, ∑ i, φ i x • b i = x) (z : M ⊗[R] N) :
    ∑ i, tensorComponent (φ i) z ⊗ₜ[R] b i = z := by
  induction z using TensorProduct.inductionOn with
  | tmul m n =>
    simpa only [tensorComponent_tmul, smul_tmul, ← tmul_sum] using
      congrArg (fun n ↦ m ⊗ₜ[R] n) (hb n)
  | add z w hz hw => simp [add_tmul, Finset.sum_add_distrib, hz, hw]

/-- Over an algebra, contraction is the scalar-linear extension of the functional followed
by the algebra map. This expresses contraction as a linear map over the larger scalar ring. -/
theorem tensorComponent_eq_liftBaseChange {S : Type*} [CommSemiring S] [Algebra R S]
    (φ : N →ₗ[R] R) (z : S ⊗[R] N) :
    tensorComponent φ z = ((Algebra.linearMap R S).comp φ).liftBaseChange S z := by
  induction z using TensorProduct.inductionOn with
  | tmul s n => simp [Algebra.smul_def, mul_comm]
  | add z w hz hw => simp only [map_add, hz, hw]

/-- Taking a right tensor component commutes with a map on both tensor factors. -/
@[simp]
theorem tensorComponent_map {M' : Type x} {N' : Type y}
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (phi : N' →ₗ[R] R) (f : M →ₗ[R] M') (g : N →ₗ[R] N') (t : M ⊗[R] N) :
    tensorComponent phi (TensorProduct.map f g t) =
      f (tensorComponent (phi.comp g) t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m n => simp

/-- Taking a right tensor component commutes with a map on the left factor. -/
@[simp]
theorem tensorComponent_rTensor {M' : Type x} [AddCommMonoid M'] [Module R M']
    (phi : N →ₗ[R] R) (f : M →ₗ[R] M') (t : M ⊗[R] N) :
    tensorComponent phi (f.rTensor N t) = f (tensorComponent phi t) := by
  simp [rTensor_def]

/-- Taking a right tensor component after a map on the right factor is taking the component
against the pulled-back functional. -/
@[simp]
theorem tensorComponent_lTensor {N' : Type y} [AddCommMonoid N'] [Module R N']
    (phi : N' →ₗ[R] R) (g : N →ₗ[R] N') (t : M ⊗[R] N) :
    tensorComponent phi (g.lTensor M t) = tensorComponent (phi ∘ₗ g) t := by
  simp [lTensor_def]

section

variable {R M N P : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]

/-- Contraction of the last tensor factor commutes with reassociation. -/
@[simp]
theorem tensorComponent_assoc_symm (phi : P →ₗ[R] R) (u : M ⊗[R] (N ⊗[R] P)) :
    tensorComponent phi ((TensorProduct.assoc R M N P).symm u) =
      (tensorComponent phi).lTensor M u := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul m v =>
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => simp only [tmul_add, map_add, hv, hw]
    | tmul n p =>
      simp only [TensorProduct.assoc_symm_tmul, tensorComponent_tmul,
        lTensor_tmul, TensorProduct.tmul_smul]

/-- Contracting the middle factor after reassociation is contraction of the left factor of the
second tensor factor, followed by the left unitor. -/
@[simp]
theorem rTensor_tensorComponent_assoc_symm (phi : N →ₗ[R] R) (u : M ⊗[R] (N ⊗[R] P)) :
    (tensorComponent phi).rTensor P ((TensorProduct.assoc R M N P).symm u) =
      (TensorProduct.lid R P ∘ₗ phi.rTensor P).lTensor M u := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul m v =>
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => simp only [tmul_add, map_add, hv, hw]
    | tmul n p => simp [TensorProduct.smul_tmul]

/-- Applying two tensor components successively is contraction by the composed functional
on the last two factors, after reassociation. -/
theorem tensorComponent_comp_tensorComponent (phi : N →ₗ[R] R) (psi : P →ₗ[R] R) :
    tensorComponent (M := M) phi ∘ₗ tensorComponent (M := M ⊗[R] N) psi =
      tensorComponent (M := M) (phi ∘ₗ tensorComponent psi) ∘ₗ
        (TensorProduct.assoc R M N P).toLinearMap := by
  refine TensorProduct.ext_threefold fun m n p ↦ ?_
  simp [smul_smul]

/-- Successive contractions after moving the last factor to the front equal contraction
of the first two factors by their pure dual. The remaining factor is an arbitrary module. -/
theorem tensorComponent_comp_tensorComponent_assoc_symm_comm
    (α : Module.Dual R M) (β : Module.Dual R N) :
    tensorComponent (M := P) α ∘ₗ tensorComponent β ∘ₗ
        (TensorProduct.assoc R P M N).symm.toLinearMap ∘ₗ
        (TensorProduct.comm R (M ⊗[R] N) P).toLinearMap =
      (TensorProduct.lid R P).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.dualDistrib R M N (α ⊗ₜ[R] β)) id := by
  rw [← LinearMap.comp_assoc, tensorComponent_comp_tensorComponent]
  ext m n p
  simp [mul_comm]

/-- Contraction against a product of two functionals distributes over the exchange of the two middle
tensor factors. -/
@[simp]
theorem tensorComponent_dualDistrib_tensorTensorTensorComm {Q : Type*} [AddCommMonoid Q]
    [Module R Q] (φ : Module.Dual R N) (ψ : Module.Dual R Q) (x : M ⊗[R] N) (y : P ⊗[R] Q) :
    tensorComponent (TensorProduct.dualDistrib R N Q (φ ⊗ₜ[R] ψ))
        (TensorProduct.tensorTensorTensorComm R M N P Q (x ⊗ₜ[R] y)) =
      tensorComponent φ x ⊗ₜ[R] tensorComponent ψ y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
  | tmul m n =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
    | tmul p q => simp [TensorProduct.smul_tmul', smul_smul, mul_comm]

/-- Applying functionals to both factors is independent of the order of contraction. -/
theorem comp_tensorComponent (psi : M →ₗ[R] R) (phi : N →ₗ[R] R) :
    psi ∘ₗ tensorComponent phi =
      phi ∘ₗ (TensorProduct.lid R N).toLinearMap ∘ₗ psi.rTensor N := by
  refine TensorProduct.ext' fun m n ↦ ?_
  simp only [comp_apply, tensorComponent_tmul, map_smul,
    smul_eq_mul, rTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
    mul_comm]

/-- Contracting the coefficient of a product in an algebra tensor product $`A \otimes C` against a
functional which splits on products as
$`\theta(a \cdot b) = \varphi(a) \cdot \psi(b) + \varphi'(a) \cdot \psi'(b)` splits the contraction
accordingly. For a comodule algebra this computes the contraction of the coaction of a product. -/
theorem tensorComponent_mul {A C : Type*} [Semiring A] [Algebra R A] [Semiring C] [Algebra R C]
    {θ φ ψ φ' ψ' : C →ₗ[R] R} (hθ : ∀ a b, θ (a * b) = φ a * ψ b + φ' a * ψ' b)
    (x y : A ⊗[R] C) :
    tensorComponent θ (x * y) =
      tensorComponent φ x * tensorComponent ψ y + tensorComponent φ' x * tensorComponent ψ' y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    simp only [add_mul, map_add, hx, hx']
    abel
  | tmul a c =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' =>
      simp only [mul_add, map_add, hy, hy']
      abel
    | tmul b c' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, tensorComponent_tmul, hθ, add_smul,
        smul_mul_smul_comm]

end

/-- The left tensor unitor is natural with respect to a linear map in its right factor. -/
@[simp]
theorem lid_lTensor_apply (f : M →ₗ[R] N) (t : R ⊗[R] M) :
    TensorProduct.lid R N (lTensor R f t) = f (TensorProduct.lid R M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul r m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The right tensor unitor is natural with respect to a linear map in its left factor. -/
@[simp]
theorem rid_rTensor_apply (f : M →ₗ[R] N) (t : M ⊗[R] R) :
    TensorProduct.rid R N (rTensor R f t) = f (TensorProduct.rid R M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul m r => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### The Casimir element of a trace

Let $`\varphi`, a $`k`-linear map from $`A` to $`k`, be a trace on a $`k`-algebra $`A`, so
$`\varphi(a \cdot b) = \varphi(b \cdot a)`, and let $`x` and $`y` be finite families dual to each
other for the pairing $`(a, b) \mapsto \varphi(a \cdot b)`, in the sense that every element expands
in either family with coefficients read off by pairing against the other:

```
a = ∑ i, φ (a * y i) • x i,        a = ∑ i, φ (x i * a) • y i.
```

For a finite free symmetric Frobenius algebra, a basis and its dual basis give such families; the
expansion identities also allow redundant families. The *Casimir element* $`\sum_i x_i \otimes y_i`
of $`A \otimes_{k} A` then commutes with $`A` in the bimodule sense:

$$`\sum_i (a \cdot x_i) \otimes y_i = \sum_i x_i \otimes (y_i \cdot a).`

This is what makes $`1 \mapsto \sum_i x_i \otimes y_i` a map of $`A`-bimodules
$`A \to A \otimes_{k} A`, the coevaluation of a symmetric Frobenius algebra; for a Frobenius
coalgebra in Mathlib's sense
({name (scope := "Mathlib.RingTheory.Coalgebra.IsFrobenius")}`Coalgebra.IsFrobenius`) with counit
$`\varphi`, the element is the comultiplication of $`1`.

The tensor identity itself needs only a $`k`-module $`A` with an associative multiplication.
No multiplicative identity, distributivity, or compatibility with scalar multiplication is needed.

-/

section Casimir

variable {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Semigroup A] [Module k A]

/-- *The Casimir element of a trace commutes with multiplication.* If {lean}`φ` is a trace on
{lean}`A` and the finite families {lean}`x` and {lean}`y` are dual for
$`(a, b) \mapsto \varphi(a \cdot b)`, then
{lean}`∑ i, (a * x i) ⊗ₜ[k] y i = ∑ i, x i ⊗ₜ[k] (y i * a)` for every $`a : A`. -/
theorem sum_mul_tmul_eq_sum_tmul_mul {ι : Type*} [Fintype ι] (φ : A →ₗ[k] k)
    (hφ : ∀ a b : A, φ (a * b) = φ (b * a)) {x y : ι → A}
    (hx : ∀ a : A, ∑ i, φ (a * y i) • x i = a) (hy : ∀ a : A, ∑ i, φ (x i * a) • y i = a)
    (a : A) :
    ∑ i, (a * x i) ⊗ₜ[k] y i = ∑ i, x i ⊗ₜ[k] (y i * a) := by
  -- Expand each `a * x i` in the family `x`; the coefficients then match those of the expansion
  -- of `y j * a` in the family `y`, by the trace property.
  have expand (i : ι) :
      (a * x i) ⊗ₜ[k] y i = ∑ j, x j ⊗ₜ[k] (φ (x i * (y j * a)) • y i) := by
    conv_lhs => rw [← hx (a * x i)]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.smul_tmul, mul_assoc, hφ, mul_assoc]
  simp_rw [expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← TensorProduct.tmul_sum, hy]

end Casimir

/-- If {lean}`c : M →ₗ[R] N` has a left inverse {lean}`l` and {lean}`c.lTensor κ = 0`, then
$`\kappa \otimes_{R} M` is trivial. -/
theorem subsingleton_tensor_of_lTensor_eq_zero {R M N κ : Type*} [CommSemiring R]
    [AddCommMonoid κ] [Module R κ] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (c : M →ₗ[R] N) (l : N →ₗ[R] M) (hl : l ∘ₗ c = LinearMap.id) (h : c.lTensor κ = 0) :
    Subsingleton (κ ⊗[R] M) := by
  have hinjective : Function.Injective (c.lTensor κ) := by
    intro x y hxy
    have h := congrArg (l.lTensor κ) hxy
    simpa only [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hl,
      LinearMap.lTensor_id, LinearMap.id_apply] using h
  constructor
  intro x y
  apply hinjective
  rw [h]
  rfl

end LinearMap

namespace TensorProduct

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- A pure tensor with a multiset sum in its right factor is the sum of the pure tensors. This is
the multiset version of {name}`TensorProduct.tmul_sum`. -/
theorem tmul_multiset_sum (m : M) (s : Multiset N) :
    m ⊗ₜ[R] s.sum = (s.map (m ⊗ₜ[R] ·)).sum :=
  map_multiset_sum (mk R M N m) s

/-- A pure tensor with a multiset sum in its left factor is the sum of the pure tensors. This is
the multiset version of {name}`TensorProduct.sum_tmul`. -/
theorem multiset_sum_tmul (s : Multiset M) (n : N) :
    s.sum ⊗ₜ[R] n = (s.map (· ⊗ₜ[R] n)).sum :=
  map_multiset_sum ((mk R M N).flip n) s

/-- The pure tensor of two finite linear combinations is the double sum of the products of the
coefficients times the pure tensors of the vectors. This is the expansion of a pure tensor of two
vectors written in bases, or in local frames, of the factors. -/
theorem sum_smul_tmul_sum_smul {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → R)
    (x : ι → M) (b : κ → R) (y : κ → N) :
    (∑ i ∈ s, a i • x i) ⊗ₜ[R] (∑ j ∈ t, b j • y j) =
      ∑ i ∈ s, ∑ j ∈ t, (a i * b j) • (x i ⊗ₜ[R] y j) := by
  rw [sum_tmul]
  simp only [tmul_sum, smul_tmul_smul]

/-- If a finite family {lean}`n` spans {lean}`N`, then every element of $`M \otimes_{R} N` is
$`\sum_j m_j \otimes n_j` for some family $`m` of elements of {lean}`M`. -/
theorem exists_eq_sum_tmul_of_span_eq_top {κ : Type*} [Fintype κ] {n : κ → N}
    (hn : Submodule.span R (Set.range n) = ⊤) (x : M ⊗[R] N) :
    ∃ m : κ → M, x = ∑ j, m j ⊗ₜ[R] n j := by
  induction x with
  | tmul a y =>
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1
      (hn ▸ Submodule.mem_top : y ∈ Submodule.span R (Set.range n))
    exact ⟨fun j ↦ c j • a, by simp [tmul_sum, smul_tmul]⟩
  | add x y hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨m', rfl⟩ := hy
    exact ⟨m + m', by simp [add_tmul, Finset.sum_add_distrib]⟩

/-- Splitting $`F \otimes F - id - (D \otimes id + id \otimes D)` into the terms in which one factor
is the defect $`F - \operatorname{id} - D` and the term $`(F - id) \otimes (F - id)` in which both
factors move. -/
theorem map_sub_sub_add_eq {R : Type*} [CommSemiring R] {P : Type*} [AddCommGroup P] [Module R P]
    (F D : P →ₗ[R] P) (w : P ⊗[R] P) :
    map F F w - w - (LinearMap.rTensor _ D w + LinearMap.lTensor _ D w) =
      map (F - LinearMap.id - D) LinearMap.id w +
        map LinearMap.id (F - LinearMap.id - D) w +
        map (F - LinearMap.id) (F - LinearMap.id) w := by
  have hr : map (F - LinearMap.id) (LinearMap.id (M := P)) =
      map (F - LinearMap.id - D) LinearMap.id + map D LinearMap.id := by
    rw [← map_add_left]
    congr 1
    abel
  have hl : map (LinearMap.id (M := P)) (F - LinearMap.id) =
      map LinearMap.id (F - LinearMap.id - D) + map LinearMap.id D := by
    rw [← map_add_right]
    congr 1
    abel
  conv_lhs => rw [← add_sub_cancel LinearMap.id F]
  rw [map_add_left, map_add_right, map_add_right,
    map_id, hr, hl]
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.rTensor_def,
    LinearMap.lTensor_def]
  abel

/-- Negating the left map of {name}`TensorProduct.map` negates the tensor-product map. -/
@[simp]
theorem map_neg_left {R₁ R₂ M N M₂ N₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    {σ₁₂ : R₁ →+* R₂} [AddCommMonoid M] [Module R₁ M] [AddCommMonoid N] [Module R₁ N]
    [AddCommGroup M₂] [Module R₂ M₂] [AddCommMonoid N₂] [Module R₂ N₂]
    (f : M →ₛₗ[σ₁₂] M₂) (g : N →ₛₗ[σ₁₂] N₂) :
    map (-f) g = -map f g := by
  simpa only [LinearMap.flip_apply, mapBilinear_apply] using
    map_neg ((mapBilinear σ₁₂ M N M₂ N₂).flip g) f

/-- Negating the right map of {name}`TensorProduct.map` negates the tensor-product map. -/
@[simp]
theorem map_neg_right {R₁ R₂ M N M₂ N₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    {σ₁₂ : R₁ →+* R₂} [AddCommMonoid M] [Module R₁ M] [AddCommMonoid N] [Module R₁ N]
    [AddCommGroup M₂] [Module R₂ M₂] [AddCommGroup N₂] [Module R₂ N₂]
    (f : M →ₛₗ[σ₁₂] M₂) (g : N →ₛₗ[σ₁₂] N₂) :
    map f (-g) = -map f g := by
  simpa only [mapBilinear_apply] using map_neg (mapBilinear σ₁₂ M N M₂ N₂ f) g

variable {P Q : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]

/-- Exchanging the factors of both arguments of {name}`tensorTensorTensorComm` exchanges the factors
of its value: $`(n \otimes m) \otimes (q \otimes p) \mapsto (n \otimes q) \otimes (m \otimes p)` is
the exchange of $`(m \otimes n) \otimes (p \otimes q) \mapsto (m \otimes p) \otimes (n \otimes q)`.
-/
theorem tensorTensorTensorComm_comm_tmul_comm (x : M ⊗[R] N) (y : P ⊗[R] Q) :
    tensorTensorTensorComm R N M Q P (TensorProduct.comm R M N x ⊗ₜ TensorProduct.comm R P Q y) =
      TensorProduct.comm R _ _ (tensorTensorTensorComm R M N P Q (x ⊗ₜ y)) := by
  induction x using TensorProduct.inductionOn with
  | add x x' h h' => simp only [map_add, add_tmul, h, h']
  | tmul m n =>
    induction y using TensorProduct.inductionOn with
    | add y y' h h' => simp only [map_add, tmul_add, h, h']
    | tmul p q => simp

variable {O S : Type*} [AddCommMonoid O] [Module R O] [AddCommMonoid S] [Module R S]

/-- *Reassociating both arguments of {name}`tensorTensorTensorComm` reassociates its value.* The
rearrangement
$`((m \otimes n) \otimes o) \otimes ((p \otimes q) \otimes s) \mapsto (m \otimes p) \otimes ((n \otimes q) \otimes (o \otimes s))`,
applying {name}`tensorTensorTensorComm` to the outer factors, then to the first, and reassociating,
agrees with reassociating both arguments,
$`(m \otimes (n \otimes o)) \otimes (p \otimes (q \otimes s))`, and then applying
{name}`tensorTensorTensorComm` to the outer factors and to the second. -/
theorem assoc_rTensor_tensorTensorTensorComm_tmul (x : (M ⊗[R] N) ⊗[R] O)
    (y : (P ⊗[R] Q) ⊗[R] S) :
    TensorProduct.assoc R _ _ _ ((tensorTensorTensorComm R M N P Q).toLinearMap.rTensor _
        (tensorTensorTensorComm R _ O _ S (x ⊗ₜ y))) =
      (tensorTensorTensorComm R N O Q S).toLinearMap.lTensor _
        (tensorTensorTensorComm R M _ P _
          (TensorProduct.assoc R M N O x ⊗ₜ TensorProduct.assoc R P Q S y)) := by
  induction x using TensorProduct.inductionOn with
  | add x x' h h' => simp only [map_add, add_tmul, h, h']
  | tmul mn o =>
    induction mn using TensorProduct.inductionOn with
    | add z z' h h' => simp only [map_add, add_tmul, h, h']
    | tmul m n =>
      induction y using TensorProduct.inductionOn with
      | add y y' h h' => simp only [map_add, tmul_add, h, h']
      | tmul pq s =>
        induction pq using TensorProduct.inductionOn with
        | add z z' h h' => simp only [map_add, add_tmul, tmul_add, h, h']
        | tmul p q => simp

variable {X Y X' Y' : Type*} [AddCommMonoid X] [Module R X] [AddCommMonoid Y] [Module R Y]
  [AddCommMonoid X'] [Module R X'] [AddCommMonoid Y'] [Module R Y']

/-- *{name}`TensorProduct.assoc_rTensor_tensorTensorTensorComm_tmul` after maps into the first two
factors.* Let $`p : X \to M \otimes N`, $`q : Y \to P \otimes Q`, $`p' : X' \to N \otimes O` and
$`q' : Y' \to Q \otimes S`, and let {lean}`x`, {lean}`y`, {lean}`x'`, {lean}`y'` be tensors whose
images under $`p \otimes 1` and $`q \otimes 1`, reassociated, are the images of {lean}`x'` and
{lean}`y'` under $`1 \otimes p'` and $`1 \otimes q'`. Then rearranging $`x \otimes y` by
{name}`tensorTensorTensorComm` and applying
{lean}`(tensorTensorTensorComm R M N P Q).toLinearMap ∘ₗ map p q` to the first factor gives, after
reassociation, the rearrangement of $`x' \otimes y'` with
{lean}`(tensorTensorTensorComm R N O Q S).toLinearMap ∘ₗ map p' q'` applied to the second factor. -/
theorem assoc_rTensor_comp_map_tensorTensorTensorComm_tmul {p : X →ₗ[R] M ⊗[R] N}
    {q : Y →ₗ[R] P ⊗[R] Q} {p' : X' →ₗ[R] N ⊗[R] O} {q' : Y' →ₗ[R] Q ⊗[R] S}
    {x : X ⊗[R] O} {y : Y ⊗[R] S} {x' : M ⊗[R] X'} {y' : P ⊗[R] Y'}
    (hx : TensorProduct.assoc R M N O (p.rTensor O x) = p'.lTensor M x')
    (hy : TensorProduct.assoc R P Q S (q.rTensor S y) = q'.lTensor P y') :
    TensorProduct.assoc R _ _ _
        (((tensorTensorTensorComm R M N P Q).toLinearMap ∘ₗ map p q).rTensor _
          (tensorTensorTensorComm R X O Y S (x ⊗ₜ y))) =
      ((tensorTensorTensorComm R N O Q S).toLinearMap ∘ₗ map p' q').lTensor _
        (tensorTensorTensorComm R M X' P Y' (x' ⊗ₜ y')) := by
  have hl : (map p q).rTensor (O ⊗[R] S) (tensorTensorTensorComm R X O Y S (x ⊗ₜ y)) =
      tensorTensorTensorComm R _ O _ S (p.rTensor O x ⊗ₜ q.rTensor S y) := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_tmul] using
      LinearMap.congr_fun (LinearMap.rTensor_map_comp_tensorTensorTensorComm p q) (x ⊗ₜ y)
  have hr : (map p' q').lTensor (M ⊗[R] P) (tensorTensorTensorComm R M X' P Y' (x' ⊗ₜ y')) =
      tensorTensorTensorComm R M _ P _ (p'.lTensor M x' ⊗ₜ q'.lTensor P y') := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_tmul] using
      LinearMap.congr_fun (LinearMap.lTensor_map_comp_tensorTensorTensorComm p' q') (x' ⊗ₜ y')
  rw [LinearMap.rTensor_comp_apply, hl, assoc_rTensor_tensorTensorTensorComm_tmul, hx, hy,
    LinearMap.lTensor_comp_apply, hr]

/-- If $`M \otimes_{R} N` is nontrivial then so is {lean}`N`: were {lean}`N` trivial, the tensor
product would be trivial too ({name}`TensorProduct.uniqueRight`). -/
theorem nontrivial_right [Nontrivial (M ⊗[R] N)] : Nontrivial N :=
  not_subsingleton_iff_nontrivial.1 fun _ =>
    not_subsingleton (M ⊗[R] N) uniqueRight.instSubsingleton

section OuterComm

variable (R M N P) in
/-- Reverses the three factors of a right-associated triple tensor product, sending
$`m \otimes (n \otimes p)` to $`p \otimes (n \otimes m)`. -/
def outerComm : M ⊗[R] (N ⊗[R] P) ≃ₗ[R] P ⊗[R] (N ⊗[R] M) :=
  (TensorProduct.assoc R M N P).symm ≪≫ₗ
    TensorProduct.comm R (M ⊗[R] N) P ≪≫ₗ
    LinearEquiv.lTensor P (TensorProduct.comm R M N)

/-- {name}`outerComm` reverses the three factors on pure tensors. -/
@[simp]
theorem outerComm_tmul (m : M) (n : N) (p : P) :
    outerComm R M N P (m ⊗ₜ[R] (n ⊗ₜ[R] p)) = p ⊗ₜ[R] (n ⊗ₜ[R] m) := by
  simp [outerComm]

/-- {name}`outerComm` is self-inverse up to swapping the outer module arguments. -/
@[simp]
theorem outerComm_symm : (outerComm R M N P).symm = outerComm R P N M :=
  LinearEquiv.toLinearMap_injective <| ext_threefold' fun _ _ _ ↦ rfl

/-- Naturality of {name}`outerComm` with a map {lean}`f` applied on the left factor before
reassociation: reversing after {lean}`(TensorProduct.assoc R N P Q).toLinearMap ∘ₗ f.rTensor Q`
agrees with swapping the inputs and applying {lean}`(TensorProduct.comm R N P).toLinearMap ∘ₗ f` on
the right factor. -/
theorem outerComm_comp_assoc_comp_rTensor (f : M →ₗ[R] N ⊗[R] P) :
    (outerComm R N P Q).toLinearMap ∘ₗ
        (TensorProduct.assoc R N P Q).toLinearMap ∘ₗ f.rTensor Q =
      ((TensorProduct.comm R N P).toLinearMap ∘ₗ f).lTensor Q ∘ₗ
        (TensorProduct.comm R M Q).toLinearMap := by
  refine TensorProduct.ext' fun m q ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, comm_tmul]
  induction f m using TensorProduct.inductionOn with
  | add u v hu hv => simp only [add_tmul, tmul_add, map_add, hu, hv]
  | tmul n p => simp

/-- Naturality of {name}`outerComm` with a map {lean}`f` applied on the right factor: reversing
after {lean}`f.lTensor M` agrees with swapping the inputs, applying
{lean}`(TensorProduct.comm R N P).toLinearMap ∘ₗ f` on the left factor, and reassociating. -/
theorem outerComm_comp_lTensor (f : Q →ₗ[R] N ⊗[R] P) :
    (outerComm R M N P).toLinearMap ∘ₗ f.lTensor M =
      (TensorProduct.assoc R P N M).toLinearMap ∘ₗ
        ((TensorProduct.comm R N P).toLinearMap ∘ₗ f).rTensor M ∘ₗ
        (TensorProduct.comm R M Q).toLinearMap := by
  refine TensorProduct.ext' fun m q ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, comm_tmul]
  induction f q using TensorProduct.inductionOn with
  | add u v hu hv => simp only [tmul_add, add_tmul, map_add, hu, hv]
  | tmul n p => simp

end OuterComm

variable (M) in
/-- The map $`M \to A \otimes_{R} M`, $`m \mapsto 1 \otimes m`, is
{lean}`(Algebra.linearMap R A).rTensor M` composed with the identification
$`M \simeq R \otimes_{R} M`. -/
theorem mk_one_eq_rTensor_comp_lid_symm (A : Type*) [Semiring A] [Algebra R A] :
    mk R A M 1 = (Algebra.linearMap R A).rTensor M ∘ₗ (TensorProduct.lid R M).symm.toLinearMap := by
  ext
  simp

variable (M) in
/-- The map $`M \to A \otimes_{R} M`, $`m \mapsto 1 \otimes m`, is injective iff
{lean}`(Algebra.linearMap R A).rTensor M` is. -/
theorem injective_mk_one_iff (A : Type*) [Semiring A] [Algebra R A] :
    Function.Injective (mk R A M 1) ↔ Function.Injective ((Algebra.linearMap R A).rTensor M) := by
  rw [mk_one_eq_rTensor_comp_lid_symm, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    EquivLike.injective_comp]

section CompatibleSMul

variable {K : Type*} [CommSemiring K] [Algebra R K] [Module K M] [Module K N] [IsScalarTower R K N]
  [Module K P]

/-- If {lean}`K`-balanced and {lean}`R`-balanced tensors agree in $`M \otimes_{R} N`, they agree in
$`M \otimes_{R} (N \otimes_{K} P)`, where {lean}`K` acts on $`N \otimes_{K} P` through {lean}`N`. -/
-- A pure tensor `n ⊗ p` of `N ⊗[K] P` is the image of `n` under the `K`-linear map `· ⊗ p`.
instance CompatibleSMul.tensorProduct [CompatibleSMul R K M N] :
    CompatibleSMul R K M (N ⊗[K] P) where
  smul_tmul k m t := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [smul_add, tmul_add, hs, ht]
    | tmul n p =>
      rw [smul_tmul']
      exact congrArg (LinearMap.lTensor M (((TensorProduct.mk K N P).flip p).restrictScalars R))
        (TensorProduct.smul_tmul (R := R) k m n)

section

variable (R) (A S : Type*) (M N) [CommSemiring A] [Module A M] [Module A N]
  [SMulCommClass R A M] [CommSemiring S] [Module S M] [SMulCommClass R S M]
  [SMulCommClass A S M] [CompatibleSMul R A M N] [CompatibleSMul A R M N]

/-- Evaluating {name}`TensorProduct.equivOfCompatibleSMul` on a pure tensor preserves the factors.
-/
@[simp]
theorem equivOfCompatibleSMul_tmul (m : M) (n : N) :
    equivOfCompatibleSMul R A S M N (m ⊗ₜ[A] n) = m ⊗ₜ[R] n :=
  rfl

/-- Evaluating the inverse of {name}`TensorProduct.equivOfCompatibleSMul` on a pure tensor preserves
the factors. -/
@[simp]
theorem equivOfCompatibleSMul_symm_tmul (m : M) (n : N) :
    (equivOfCompatibleSMul R A S M N).symm (m ⊗ₜ[R] n) = m ⊗ₜ[A] n :=
  rfl

end

end CompatibleSMul

/-- The tensor product of linear maps is additive in its left factor, over a finite sum. -/
theorem map_sum_left {ι : Type*} (s : Finset ι) (f : ι → M →ₗ[R] P) (g : N →ₗ[R] Q) :
    map (∑ i ∈ s, f i) g = ∑ i ∈ s, map (f i) g := by
  simp only [← mapBilinear_apply, map_sum, LinearMap.sum_apply]

/-- The tensor product of linear maps is additive in its right factor, over a finite sum. -/
theorem map_sum_right {ι : Type*} (s : Finset ι) (f : M →ₗ[R] P) (g : ι → N →ₗ[R] Q) :
    map f (∑ i ∈ s, g i) = ∑ i ∈ s, map f (g i) := by
  simp only [← mapBilinear_apply, map_sum]

end TensorProduct

namespace TauCeti

variable {R : Type*} [CommSemiring R] (S M : Type*) [Semiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- Multiply the first two factors of $`S \otimes_{R} (S \otimes_{R} M)`, leaving the module factor
fixed. -/
noncomputable def tensorProductMulLeft : S ⊗[R] (S ⊗[R] M) →ₗ[R] S ⊗[R] M :=
  (LinearMap.mul' R S).rTensor M ∘ₗ (TensorProduct.assoc R S S M).symm.toLinearMap

/-- Express multiplication of the first two factors using reassociation and tensoring. -/
theorem tensorProductMulLeft_def : tensorProductMulLeft (R := R) S M =
    (LinearMap.mul' R S).rTensor M ∘ₗ (TensorProduct.assoc R S S M).symm.toLinearMap :=
  (rfl)

@[simp]
theorem tensorProductMulLeft_tmul (s t : S) (m : M) :
    tensorProductMulLeft S M (s ⊗ₜ[R] (t ⊗ₜ[R] m)) = (s * t) ⊗ₜ[R] m := by
  simp [tensorProductMulLeft]

@[simp]
theorem tensorProductMulLeft_one_tmul (x : S ⊗[R] M) :
    tensorProductMulLeft S M (1 ⊗ₜ[R] x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul s m => simp
  | add x y hx hy => simp [tmul_add, hx, hy]

end TauCeti

namespace TensorProduct

variable {R M N P Q : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The tensor product of linear maps is subtractive in its left factor. -/
theorem map_sub_left [AddCommGroup P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (f₁ f₂ : M →ₗ[R] P) (g : N →ₗ[R] Q) : map (f₁ - f₂) g = map f₁ g - map f₂ g := by
  simp only [← mapBilinear_apply, map_sub, LinearMap.sub_apply]

/-- {name}`TensorProduct.map_sub_left`, applied to an element.  This form only uses subtraction in
$`P \otimes_{R} Q`, so it also applies where the linear endomorphisms of a tensor product have no
synthesizable subtraction, as for the tensor square of a direct sum. -/
theorem map_sub_left_apply [AddCommGroup P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (f₁ f₂ : M →ₗ[R] P) (g : N →ₗ[R] Q) (z : M ⊗[R] N) :
    map (f₁ - f₂) g z = map f₁ g z - map f₂ g z := by
  rw [map_sub_left, LinearMap.sub_apply]

/-- The tensor product of linear maps is subtractive in its right factor.  The left target is an
additive group too, since Mathlib's negation on $`P \otimes_{R} Q` comes from the left factor. -/
theorem map_sub_right [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (f : M →ₗ[R] P) (g₁ g₂ : N →ₗ[R] Q) : map f (g₁ - g₂) = map f g₁ - map f g₂ := by
  simp only [← mapBilinear_apply, map_sub]

/-- {name}`TensorProduct.map_sub_right`, applied to an element. -/
theorem map_sub_right_apply [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (f : M →ₗ[R] P) (g₁ g₂ : N →ₗ[R] Q) (z : M ⊗[R] N) :
    map f (g₁ - g₂) z = map f g₁ z - map f g₂ z := by
  rw [map_sub_right, LinearMap.sub_apply]

end TensorProduct

namespace LinearMap

/-- Tensoring on the right commutes with finite sums of linear maps. -/
@[simp]
theorem rTensor_sum {R P Q M ι : Type*} [CommSemiring R] [AddCommMonoid P] [AddCommMonoid Q]
    [AddCommMonoid M] [Module R P] [Module R Q] [Module R M] (s : Finset ι)
    (f : ι → P →ₗ[R] Q) :
    (∑ j ∈ s, f j).rTensor M = ∑ j ∈ s, (f j).rTensor M := by
  simp only [← coe_rTensorHom, map_sum]

/-- Tensoring on the left commutes with finite sums of linear maps. -/
@[simp]
theorem lTensor_sum {R P Q M ι : Type*} [CommSemiring R] [AddCommMonoid P] [AddCommMonoid Q]
    [AddCommMonoid M] [Module R P] [Module R Q] [Module R M] (s : Finset ι)
    (f : ι → P →ₗ[R] Q) :
    (∑ j ∈ s, f j).lTensor M = ∑ j ∈ s, (f j).lTensor M := by
  simp only [← coe_lTensorHom, map_sum]

end LinearMap
