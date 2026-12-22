/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.LTensor
import Mathlib.Data.Fin.Tuple.Take
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Multilinear.Family
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending morphisms and homotopies of $`A_\infty` modules over $`A` to $`A \otimes B`

Let $`(B, d_B)` be an ungraded differential algebra over a ring $`R` of characteristic two. An
ungraded $`A_\infty` right module $`M` over $`(A, d)` extends to the $`A_\infty` module
$`B \otimes M` over $`A \otimes B` ({name}`TauCeti.UngradedAInfinityRightModule.lTensor`). This file
extends morphisms and homotopies in the same way: a morphism $`f : M \to M'` gives the morphism
$`B \otimes f : B \otimes M \to B \otimes M'`
({forward}`TauCeti.UngradedAInfinityRightModuleHom.lTensor`) with components

$`(B \otimes f)_{n+1}(b_0 \otimes m, a_1 \otimes b_1, \ldots, a_n \otimes b_n) = b_0 b_1 \cdots b_n \otimes f_{n+1}(m, a_1, \ldots, a_n)`,

with no correction in arity one, and a homotopy $`H` between $`f` and $`g` gives the homotopy
$`B \otimes H` between $`B \otimes f` and $`B \otimes g`
({forward}`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.lTensor`), with components given by the
same formula. The components are $`B`-linear for left multiplication on the factor $`B`
({name}`MultilinearMap.lTensorMul_apply_smul`).

*The relations.* On pure tensors, the left-hand side of the relation of length $`n` of the family
$`B \otimes F`, for any family $`F` of maps $`M \to M'`, is $`b_0 b_1 \cdots b_n` tensored with that
of $`F`. Three further terms carry $`d_B` and are tensored with $`F_{n+1}(m, a_1, \ldots, a_n)`:
$`d_B b_0 \cdot b_1 \cdots b_n` from $`m_1` of $`B \otimes M`, $`d_B (b_0 b_1 \cdots b_n)` from
$`m_1` of $`B \otimes M'`, and $`b_0 \cdot d_B (b_1 \cdots b_n)` from the differential terms. By the
Leibniz rule they add up to twice $`d_B (b_0 \cdots b_n)`, which vanishes in characteristic two.
Since the left-hand side is multilinear in the algebra inputs and linear in the module input
({name}`TauCeti.UngradedAInfinityRightModuleHom.relation`), the relation of $`B \otimes F` is
$`B \otimes` the relation of $`F` ({name}`MultilinearMap.lTensorMul`). For a morphism this is $`0`,
and for a homotopy it is $`B \otimes (f + g) = B \otimes f + B \otimes g`.

$`B \otimes -` is a functor: it preserves identities, composites and sums
({forward}`TauCeti.UngradedAInfinityRightModuleHom.lTensor_id`,
{forward}`TauCeti.UngradedAInfinityRightModuleHom.lTensor_comp`,
{forward}`TauCeti.UngradedAInfinityRightModuleHom.lTensor_add`). It preserves boundedness and strict
unitality, the units of $`A \otimes B` being the pure tensors of units. A type $`DD` structure over
$`A` and $`B` is a type $`D` structure over $`A \otimes B`, and its box tensor product with
$`B \otimes M` realizes the differential $`B`-module of the type $`D` structure $`M \boxtimes N`
over $`B` ({module -checked}`TauCeti.LowDimTopology.Bordered.TypeA.TypeDD`). Through $`B \otimes -`,
morphisms and homotopies of type $`A` modules therefore act on these box tensor products
({module -checked}`TauCeti.LowDimTopology.Bordered.TypeA.TypeDD.Hom`).

## Main definitions

* {forward}`TauCeti.UngradedAInfinityRightModuleHom.lTensor`: the morphism $`B \otimes f`.
* {forward}`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.lTensor`: the homotopy $`B \otimes H`.

## Main results

* {forward}`TauCeti.UngradedAInfinityRightModuleHom.lTensor_id`,
  {forward}`TauCeti.UngradedAInfinityRightModuleHom.lTensor_comp` and
  {forward}`TauCeti.UngradedAInfinityRightModuleHom.lTensor_add`: $`B \otimes -` preserves
  identities, composites and sums.
* {forward}`TauCeti.UngradedAInfinityRightModuleHom.IsStrictlyUnital.lTensor` and
  {forward}`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsStrictlyUnital.lTensor`:
  $`B \otimes -` preserves strict unitality.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2
  (morphisms and homotopies of $`A_\infty` modules over $`\mathbb{F}_2`, and type $`DD` structures
  as type $`D` structures over a tensor product of algebras).
-/

public section

open scoped TensorProduct
open Finset

namespace TauCeti

namespace UngradedAInfinityRightModuleHom

/-! ### The relation of a family extended along $`B` -/

variable {R A M M' B : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [Ring B] [Algebra R B] {d : A →ₗ[R] A} {dB : B →ₗ[R] B}
  {Mm : UngradedAInfinityRightModule d M} {Mm' : UngradedAInfinityRightModule d M'}

section LTensorRelation

variable [CharP R 2] (hB : IsUngradedDGAlgebra dB)

/-- The composite terms with the operation of $`B \otimes M` innermost, on pure tensors: $`m_1` of
$`B \otimes M` contributes $`d_B b_0 \otimes m`, which survives when the operation of $`B \otimes M`
is $`m_1`, that is $`k = 0`. -/
private theorem lTensorMul_lTensor_act_tmul
    (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) {n : ℕ}
    (k : Fin (n + 1)) (a : Fin n → A) (b : Fin n → B) (b₀ : B) (m : M) :
    (F (n - k)).lTensorMul B (fun l => a ⟨k + l, by omega⟩ ⊗ₜ[R] b ⟨k + l, by omega⟩)
        ((Mm.lTensor hB).act k (fun l => a ⟨l, by omega⟩ ⊗ₜ[R] b ⟨l, by omega⟩) (b₀ ⊗ₜ[R] m)) =
      (b₀ * (List.ofFn b).prod) ⊗ₜ[R]
          F (n - k) (fun l => a ⟨k + l, by omega⟩) (Mm.act k (fun l => a ⟨l, by omega⟩) m) +
        if (k : ℕ) = 0 then (dB b₀ * (List.ofFn b).prod) ⊗ₜ[R] F n a m else 0 := by
  have hk := k.isLt
  have hπ := List.prod_ofFn_mul_prod_ofFn (Nat.lt_succ_iff.mp hk) b
  rw [UngradedAInfinityRightModule.lTensor_act_tmul_tmul, map_add,
    MultilinearMap.lTensorMul_tmul_tmul, mul_assoc, hπ]
  congr 1
  split_ifs with h
  · -- When `k = 0` the block after `k` is all of `a`.
    have hF : F (n - k) (fun l => a ⟨k + l, by omega⟩) = F n a :=
      multilinearFamily_congr F (by omega) fun l => congrArg a (Fin.ext (by simp [h]))
    rw [MultilinearMap.lTensorMul_tmul_tmul, hF, Fin.ofFn_drop_eq_drop_ofFn, h, List.drop_zero]
  · exact LinearMap.map_zero _

/-- The composite terms with the operation of $`B \otimes M'` outermost, on pure tensors: $`m_1` of
$`B \otimes M'` contributes $`d_B (b_0 b_1 \cdots b_n) \otimes F_{n+1}(m, a\ldots)` when it is the
outer operation, that is $`k = n`. -/
private theorem lTensor_act_lTensorMul_tmul
    (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) {n : ℕ}
    (k : Fin (n + 1)) (a : Fin n → A) (b : Fin n → B) (b₀ : B) (m : M) :
    (Mm'.lTensor hB).act (n - k) (fun l => a ⟨k + l, by omega⟩ ⊗ₜ[R] b ⟨k + l, by omega⟩)
        ((F k).lTensorMul B (fun l => a ⟨l, by omega⟩ ⊗ₜ[R] b ⟨l, by omega⟩) (b₀ ⊗ₜ[R] m)) =
      (b₀ * (List.ofFn b).prod) ⊗ₜ[R]
          Mm'.act (n - k) (fun l => a ⟨k + l, by omega⟩) (F k (fun l => a ⟨l, by omega⟩) m) +
        if (k : ℕ) = n then dB (b₀ * (List.ofFn b).prod) ⊗ₜ[R] F n a m else 0 := by
  have hk := k.isLt
  have hπ := List.prod_ofFn_mul_prod_ofFn (Nat.lt_succ_iff.mp hk) b
  rw [MultilinearMap.lTensorMul_tmul_tmul, UngradedAInfinityRightModule.lTensor_act_tmul_tmul,
    mul_assoc, hπ]
  congr 1
  simp only [show (n - k = 0) = ((k : ℕ) = n) from propext (by omega)]
  split_ifs with h
  · -- When `k = n` the block before `k` is all of `a`.
    have hF : F k (fun l => a ⟨l, by omega⟩) = F n a := multilinearFamily_congr F h fun _ => rfl
    rw [hF, show List.ofFn (fun l : Fin k => b ⟨l, by omega⟩) = (List.ofFn b).take k from
        Fin.ofFn_take_eq_take_ofFn (by omega) b, List.take_of_length_le (by simp [h])]
  · rfl

/-- *The relation of $`B \otimes F` is $`B \otimes` the relation of {lean}`F`.* On pure tensors the
terms carrying $`d_B` are $`d_B b_0 \cdot b_1 \cdots b_n`, $`d_B (b_0 b_1 \cdots b_n)` and
$`b_0 \cdot d_B (b_1 \cdots b_n)`, tensored with $`F_{n+1}(m, a\ldots)`, and they cancel in
characteristic two by the Leibniz rule. -/
private theorem relation_lTensor
    (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) (n : ℕ) :
    relation (Mm.lTensor hB) (Mm'.lTensor hB) (fun k => (F k).lTensorMul B) n =
      (relation Mm Mm' F n).lTensorMul B := by
  refine MultilinearMap.ext_tmul fun a b => TensorProduct.ext' fun b₀ m => ?_
  -- Expand both relations, compute every term of the left one on pure tensors, and collect the
  -- terms carrying `d_B`: the `k = 0` term of the first sum, the `k = n` term of the second,
  -- and the extra differential term.
  rw [relation_apply, MultilinearMap.lTensorMul_tmul_tmul, relation_apply,
    sum_congr rfl fun k _ => lTensorMul_lTensor_act_tmul hB F k a b b₀ m,
    sum_congr rfl fun k _ => lTensor_act_lTensorMul_tmul hB F k a b b₀ m,
    ungradedStasheffDiff_lTensorMul_tmul hB, ungradedStasheffMul_lTensorMul_tmul,
    sum_add_distrib, sum_add_distrib, sum_ite_val_eq, sum_ite_val_eq, dite_eq_left n.succ_pos,
    dite_eq_left n.lt_succ_self, ← TensorProduct.tmul_sum, ← TensorProduct.tmul_sum,
    TensorProduct.tmul_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
  -- By the Leibniz rule the three terms carrying `d_B` are twice `d_B c ⊗ F_{n+1}(m, a…)`.
  have hL := hB.map_mul b₀ (List.ofFn b).prod
  set X := F n a m
  set c := b₀ * (List.ofFn b).prod
  calc _ = c ⊗ₜ[R] (∑ k : Fin (n + 1), F (n - k) (fun l => a ⟨k + l, by omega⟩)
          (Mm.act k (fun l => a ⟨l, by omega⟩) m)) +
        c ⊗ₜ[R] (∑ k : Fin (n + 1), Mm'.act (n - k) (fun l => a ⟨k + l, by omega⟩)
          (F k (fun l => a ⟨l, by omega⟩) m)) +
        c ⊗ₜ[R] ungradedStasheffDiff F d n a m + c ⊗ₜ[R] ungradedStasheffMul F n a m +
        (dB c ⊗ₜ[R] X + dB c ⊗ₜ[R] X) := by
          rw [hL, TensorProduct.add_tmul]
          abel
    _ = _ := by rw [add_self_eq_zero_of_charTwo R, add_zero]

end LTensorRelation

/-! ### Morphisms -/

section Morphism

variable [CharP R 2] (hB : IsUngradedDGAlgebra dB)

/-- *The morphism $`B \otimes f`* of $`A_\infty` modules over $`A \otimes B` from $`B \otimes M` to
$`B \otimes M'` induced by a morphism {lean}`f` from {lean}`M` to {lean}`M'`, over a ring of
characteristic two: its components are
$`(B \otimes f)_{n+1}(b_0 \otimes m, a_1 \otimes b_1, \ldots, a_n \otimes b_n) = b_0 b_1 \cdots b_n \otimes f_{n+1}(m, a_1, \ldots, a_n)`
({name}`MultilinearMap.lTensorMul`). -/
noncomputable def lTensor (f : UngradedAInfinityRightModuleHom Mm Mm') :
    UngradedAInfinityRightModuleHom (Mm.lTensor hB) (Mm'.lTensor hB) where
  map k := (f.map k).lTensorMul B
  stasheff n x y := (relation_apply (Mm.lTensor hB) (Mm'.lTensor hB) _ n x y).symm.trans <| by
    rw [relation_lTensor hB, relation_eq_zero, MultilinearMap.lTensorMul_zero, zero_apply,
      LinearMap.zero_apply]

@[simp]
theorem lTensor_map (f : UngradedAInfinityRightModuleHom Mm Mm') (n : ℕ) :
    (f.lTensor hB).map n = (f.map n).lTensorMul B :=
  (rfl)

/-- $`B \otimes f` vanishes in the arities in which {lean}`f` does. -/
theorem lTensor_map_eq_zero {f : UngradedAInfinityRightModuleHom Mm Mm'} {n : ℕ}
    (h : f.map n = 0) : (f.lTensor hB).map n = 0 := by
  rw [lTensor_map, h, MultilinearMap.lTensorMul_zero]

/-- *$`B \otimes -` preserves identities.* -/
@[simp]
theorem lTensor_id : (id Mm).lTensor hB = id (Mm.lTensor hB) := by
  ext1
  funext n
  cases n with
  | zero =>
    refine MultilinearMap.ext_tmul fun a b => TensorProduct.ext' fun b₀ m => ?_
    simp
  | succ n => rw [lTensor_map, id_map_add_one, id_map_add_one, MultilinearMap.lTensorMul_zero]

/-- *$`B \otimes -` preserves composites.* -/
@[simp]
theorem lTensor_comp {M'' : Type*} [AddCommGroup M''] [Module R M'']
    {Mm'' : UngradedAInfinityRightModule d M''} (g : UngradedAInfinityRightModuleHom Mm' Mm'')
    (f : UngradedAInfinityRightModuleHom Mm Mm') :
    (g.comp f).lTensor hB = (g.lTensor hB).comp (f.lTensor hB) := by
  ext1
  funext n
  refine MultilinearMap.ext_tmul fun a b => TensorProduct.ext' fun b₀ m => ?_
  rw [lTensor_map, MultilinearMap.lTensorMul_tmul_tmul, comp_map_apply, comp_map_apply,
    TensorProduct.tmul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hπ := List.prod_ofFn_mul_prod_ofFn (Nat.lt_succ_iff.mp k.isLt) b
  rw [lTensor_map, lTensor_map, MultilinearMap.lTensorMul_tmul_tmul,
    MultilinearMap.lTensorMul_tmul_tmul, mul_assoc, hπ]

/-- *$`B \otimes -` preserves sums.* -/
@[simp]
theorem lTensor_add (f g : UngradedAInfinityRightModuleHom Mm Mm') :
    (f + g).lTensor hB = f.lTensor hB + g.lTensor hB := by
  ext1
  funext n
  rw [lTensor_map, add_map, add_map, MultilinearMap.lTensorMul_add, lTensor_map, lTensor_map]

/-- *$`B \otimes f` is strictly unital when {lean}`f` is*, for the units
$`\iota s \otimes \iota_B t` of $`A \otimes B`. -/
theorem IsStrictlyUnital.lTensor {S T : Type*} {ι : S → A} {ιB : T → B}
    {f : UngradedAInfinityRightModuleHom Mm Mm'} (hf : f.IsStrictlyUnital ι) :
    (f.lTensor hB).IsStrictlyUnital fun st : S × T => ι st.1 ⊗ₜ[R] ιB st.2 :=
  isStrictlyUnital_iff.2 fun _ _ _ _ hi => by
    rw [lTensor_map]
    exact MultilinearMap.lTensorMul_apply_eq_zero (fun _ ha => hf.map_eq_zero ha) hi

end Morphism

/-! ### Homotopies -/

namespace Homotopy

variable [CharP R 2] (hB : IsUngradedDGAlgebra dB) {f g : UngradedAInfinityRightModuleHom Mm Mm'}

/-- *The homotopy $`B \otimes H`* between $`B \otimes f` and $`B \otimes g` induced by a homotopy
{lean}`H` between {lean}`f` and {lean}`g`, over a ring of characteristic two: its components are
$`(B \otimes H)_{n+1}(b_0 \otimes m, a_1 \otimes b_1, \ldots, a_n \otimes b_n) = b_0 b_1 \cdots b_n \otimes h_{n+1}(m, a_1, \ldots, a_n)`.
-/
noncomputable def lTensor (H : Homotopy f g) : Homotopy (f.lTensor hB) (g.lTensor hB) where
  map k := (H.map k).lTensorMul B
  stasheff n x y := (relation_apply (Mm.lTensor hB) (Mm'.lTensor hB) _ n x y).symm.trans <| by
    rw [relation_lTensor hB, H.relation_eq, MultilinearMap.lTensorMul_add, add_apply,
      LinearMap.add_apply, UngradedAInfinityRightModuleHom.lTensor_map,
      UngradedAInfinityRightModuleHom.lTensor_map]

@[simp]
theorem lTensor_map (H : Homotopy f g) (n : ℕ) : (H.lTensor hB).map n = (H.map n).lTensorMul B :=
  (rfl)

/-- $`B \otimes H` vanishes in the arities in which {lean}`H` does. -/
theorem lTensor_map_eq_zero {H : Homotopy f g} {n : ℕ} (h : H.map n = 0) :
    (H.lTensor hB).map n = 0 := by
  rw [lTensor_map, h, MultilinearMap.lTensorMul_zero]

/-- *$`B \otimes H` is strictly unital when {lean}`H` is*, for the units
$`\iota s \otimes \iota_B t` of $`A \otimes B`. -/
theorem IsStrictlyUnital.lTensor {S T : Type*} {ι : S → A} {ιB : T → B} {H : Homotopy f g}
    (hH : H.IsStrictlyUnital ι) :
    (H.lTensor hB).IsStrictlyUnital fun st : S × T => ι st.1 ⊗ₜ[R] ιB st.2 :=
  isStrictlyUnital_iff.2 fun _ _ _ _ hi => by
    rw [lTensor_map]
    exact MultilinearMap.lTensorMul_apply_eq_zero (fun _ ha => hH.map_eq_zero ha) hi

end Homotopy

end UngradedAInfinityRightModuleHom

end TauCeti
