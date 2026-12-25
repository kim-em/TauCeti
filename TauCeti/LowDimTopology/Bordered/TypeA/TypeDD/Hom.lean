/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.LTensor
public import TauCeti.LowDimTopology.Bordered.TypeA.Invariance
public import TauCeti.LowDimTopology.Bordered.TypeA.TypeDD
public import TauCeti.LowDimTopology.Bordered.TypeA.TypeDD.RowMatrix
import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.ConeHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms of type $`A` modules on the box tensor product with a type $`DD` structure

Let $`N` be a type $`DD` structure over $`A` and $`B`, written as a type $`D` structure over
$`A \otimes B` with generators $`Y`, over a ring of characteristic two. For a type $`A` module $`M`
over $`A`, the box tensor product of the $`A_\infty` module $`B \otimes M` over $`A \otimes B`
({name}`TauCeti.UngradedAInfinityRightModule.lTensor`) with $`N` is the differential $`B`-module
$`B \otimes (M \boxtimes N)` of the type $`D` structure $`M \boxtimes N` over $`B`
({module}`TauCeti.LowDimTopology.Bordered.TypeA.TypeDD`): its elements are the row vectors
$`\varphi : Y \to B \otimes M`. This file shows that morphisms and homotopies of type $`A` modules
act on it $`B`-linearly, and that $`T_{B \otimes g} \circ T_{B \otimes f}` is homotopic to the
identity when $`g \circ f` is homotopic to the identity of $`M`. Written as matrices on the
generators of $`M \boxtimes N`, these maps give the functoriality and homotopy invariance of
$`M \boxtimes N` in the type $`A` module, as type $`D` structures over $`B`.

A morphism $`f : M \to M'` of $`A_\infty` modules gives the morphism
$`B \otimes f : B \otimes M \to B \otimes M'` over $`A \otimes B`
({name}`TauCeti.UngradedAInfinityRightModuleHom.lTensor`), and hence the map
$`T_{B \otimes f} : B \otimes (M \boxtimes N) \to B \otimes (M' \boxtimes N)` of row vectors
({name}`TauCeti.TypeDStructure.typeABoxMapOfHom`). Its $`z`-component sums, over the paths
$`y_0 \to \cdots \to y_n = z` of nonzero coefficients $`\delta y_{i-1} y_i = a_i \otimes b_i` of
$`N`, the terms $`b_0 b_1 \cdots b_n \otimes f_{n+1}(m, a_1, \ldots, a_n)` at
$`\varphi y_0 = b_0 \otimes m`.

* *$`B`-linearity.* Unlike the box tensor differential, which satisfies the Leibniz rule for $`d_B`,
  the map $`T_{B \otimes f}` is $`B`-linear for the left action of $`B`
  ({forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_lTensor_smul_of_isBounded`,
  {forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_lTensor_smul_of_act_eq_zero`), because every
  component of $`B \otimes f`, $`f_1` included, commutes with left multiplication on the factor
  $`B`. The same holds for the homotopy $`T_{B \otimes H}` induced by a homotopy $`H` of morphisms
  ({forward}`TauCeti.TypeDStructure.typeABoxHomotopy_lTensor_smul_of_isBounded`,
  {forward}`TauCeti.TypeDStructure.typeABoxHomotopy_lTensor_smul_of_act_eq_zero`).
* *One-sided homotopy invariance.* Let $`f : M \to M'` and $`g : M' \to M` be morphisms with a
  homotopy $`H` between $`g \circ f` and the identity of $`M`. Since $`B \otimes -` preserves
  composites and identities ({name}`TauCeti.UngradedAInfinityRightModuleHom.lTensor_comp`,
  {name}`TauCeti.UngradedAInfinityRightModuleHom.lTensor_id`), the homotopy invariance of the type
  $`A` box tensor product ({module}`TauCeti.LowDimTopology.Bordered.TypeA.Invariance`) gives

  $`T_{B \otimes g} \circ T_{B \otimes f} + id = \partial \circ T_{B \otimes H} + T_{B \otimes H} \circ \partial`

  on $`B \otimes (M \boxtimes N)`, for a bounded type $`DD` structure
  ({forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_lTensor_typeABoxMapOfHom_lTensor_add_of_isBounded`)
  and for bounded modules, morphisms and homotopies
  ({forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_lTensor_typeABoxMapOfHom_lTensor_add_of_act_eq_zero`).

For strictly unital modules, morphisms and homotopies, these maps preserve the box tensor products
over the idempotents $`\iota_A(s) \otimes \iota_B(t)` of $`A \otimes B` when those are cycles, by
{name}`TauCeti.TypeDStructure.typeABoxMapOfHom_mem_typeABoxTensor` and
{name}`TauCeti.TypeDStructure.typeABoxHomotopy_mem_typeABoxTensor`, since $`B \otimes -` preserves
strict unitality ({name}`TauCeti.UngradedAInfinityRightModuleHom.IsStrictlyUnital.lTensor`,
{name}`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsStrictlyUnital.lTensor`).

*The morphisms of $`M \boxtimes N`.* Let $`M` and $`M'` be strictly unital, with bases adapted to
the idempotents, so that $`M \boxtimes N` and $`M' \boxtimes N` are type $`D` structures over $`B`
({name}`TauCeti.TypeDStructure.typeABoxTypeD`). The matrices
({name}`TauCeti.TypeDStructure.boxRowMatrix`) of $`T_{B \otimes f}` and $`T_{B \otimes H}` on their
generators are the morphism $`M \boxtimes f`
({forward}`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom`) and the morphism $`M \boxtimes H`
({forward}`TauCeti.TypeDStructure.typeABoxTypeDHomotopy`) from $`M \boxtimes N` to
$`M' \boxtimes N`. For a bounded type $`DD` structure and strictly unital morphisms and homotopies,
$`M \boxtimes f` is a homomorphism
({forward}`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_mem_morphisms`,
{forward}`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDMapOfHom_eq_zero`),
$`M \boxtimes id = id` ({forward}`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_id`),
$`(M \boxtimes f) \cdot (M' \boxtimes g) = M \boxtimes (g \circ f)`
({forward}`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_mul_typeABoxTypeDMapOfHom`), and a homotopy
$`H` between $`f` and $`g` gives $`\partial(M \boxtimes H) = M \boxtimes f + M \boxtimes g`
({forward}`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDHomotopy`). Hence, if $`H` is a
homotopy between $`g \circ f` and the identity of $`M`, then
$`\partial(M \boxtimes H) = (M \boxtimes f) \cdot (M' \boxtimes g) + id`
({forward}`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDHomotopy_eq_mul_add_idMorphism`):
with the same statement for $`f \circ g`, a homotopy equivalence of type $`A` modules induces a
homotopy equivalence $`M \boxtimes N \simeq M' \boxtimes N` of type $`D` structures over $`B`. The
invariance in the type $`DD` structure, for a bounded module, is in
{module -checked}`TauCeti.LowDimTopology.Bordered.TypeA.TypeDD.Invariance`.

## Main definitions

* {forward}`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom`: the morphism $`M \boxtimes f` of type
  $`D` structures over $`B` induced by a morphism $`f` of type $`A` modules.
* {forward}`TauCeti.TypeDStructure.typeABoxTypeDHomotopy`: the morphism $`M \boxtimes H` induced by
  a homotopy $`H`.

## Main results

* {forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_lTensor_smul_of_act_eq_zero` and
  {forward}`TauCeti.TypeDStructure.typeABoxHomotopy_lTensor_smul_of_act_eq_zero`: the maps and
  homotopies induced on $`B \otimes (M \boxtimes N)` are $`B`-linear, here for bounded modules,
  morphisms and homotopies.
* {forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_lTensor_typeABoxMapOfHom_lTensor_add_of_act_eq_zero`:
  $`T_{B \otimes g} \circ T_{B \otimes f}` is homotopic to the identity of
  $`B \otimes (M \boxtimes N)` when $`g \circ f` is homotopic to the identity of $`M`.
* {forward}`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDMapOfHom_eq_zero`:
  $`\partial(M \boxtimes f) = 0`.
* {forward}`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_mul_typeABoxTypeDMapOfHom`,
  {forward}`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_id` and
  {forward}`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_add`: functoriality and additivity of
  $`M \boxtimes N` in $`M`.
* {forward}`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDHomotopy`:
  $`\partial(M \boxtimes H) = M \boxtimes f + M \boxtimes g`.
* {forward}`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDHomotopy_eq_mul_add_idMorphism`:
  homotopy invariance of $`M \boxtimes N` in the type $`A` module.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2
  (the box tensor product of a type $`A` module with a type $`DD` structure, and its invariance).
-/

public section

open scoped TensorProduct
open Finset

namespace TauCeti

namespace TypeDStructure

open UngradedAInfinityRightModuleHom

variable {R A B M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [CharP R 2] {dA : A →ₗ[R] A}
  {dB : B →ₗ[R] B} {S T : Type*} {ιA : S → A} {ιB : T → B} {Y : Type*} [Fintype Y]
  [DecidableEq Y] (hB : IsUngradedDGAlgebra dB) {Mm : UngradedAInfinityRightModule dA M}
  {Mm' : UngradedAInfinityRightModule dA M'} (N : TypeDDStructure dA dB ιA ιB Y)

/-! ### $`B`-linearity -/

/-- The map induced by $`B \otimes f` is {lean}`B`-linear once the operations of the matrix module
of its mapping cone vanish along $`\delta` from some arity on: every term is a component of
$`B \otimes f`. -/
private theorem typeABoxMapOfHom_lTensor_smul_of_bound (f : UngradedAInfinityRightModuleHom Mm Mm')
    {K : ℕ} (hK : ∀ n, K ≤ n → ((f.lTensor hB).cone.matrixAct Y n fun _ => N.coeff) = 0) (b : B)
    (φ : Y → B ⊗[R] M) :
    N.typeABoxMapOfHom (f.lTensor hB) (b • φ) = b • N.typeABoxMapOfHom (f.lTensor hB) φ := by
  funext z
  simp only [Pi.smul_apply, N.typeABoxMapOfHom_apply_eq_sum _ hK, smul_sum, smul_ite, smul_zero,
    lTensor_map, MultilinearMap.lTensorMul_apply_smul]

/-- *The map induced by $`B \otimes f` on $`B \otimes (M \boxtimes N)` is {lean}`B`-linear*, for a
bounded type $`DD` structure: $`T_{B \otimes f} (b \cdot \varphi) = b \cdot T_{B \otimes f} \varphi`
on the row vectors $`Y \to B \otimes M`. -/
theorem typeABoxMapOfHom_lTensor_smul_of_isBounded (hN : N.IsBounded)
    (f : UngradedAInfinityRightModuleHom Mm Mm') (b : B) (φ : Y → B ⊗[R] M) :
    N.typeABoxMapOfHom (f.lTensor hB) (b • φ) = b • N.typeABoxMapOfHom (f.lTensor hB) φ :=
  let ⟨_, hK⟩ := hN.exists_matrixAct_eq_zero
  typeABoxMapOfHom_lTensor_smul_of_bound hB N f (hK _) b φ

/-- *The map induced by $`B \otimes f` on $`B \otimes (M \boxtimes N)` is {lean}`B`-linear*, when
the operations of {lean}`M` and {lean}`M'` and the components of {lean}`f` vanish from arity
{lean}`K` on: $`T_{B \otimes f} (b \cdot \varphi) = b \cdot T_{B \otimes f} \varphi`. -/
theorem typeABoxMapOfHom_lTensor_smul_of_act_eq_zero {f : UngradedAInfinityRightModuleHom Mm Mm'}
    {K : ℕ} (hM : ∀ n, K ≤ n → Mm.act n = 0) (hM' : ∀ n, K ≤ n → Mm'.act n = 0)
    (hf : ∀ n, K ≤ n → f.map n = 0) (b : B) (φ : Y → B ⊗[R] M) :
    N.typeABoxMapOfHom (f.lTensor hB) (b • φ) = b • N.typeABoxMapOfHom (f.lTensor hB) φ :=
  typeABoxMapOfHom_lTensor_smul_of_bound hB N f (K := K + 1)
    (N.cone_matrixAct_eq_zero_of_act_eq_zero (Mm.lTensor_act_eq_zero_of_le hB hM)
      (Mm'.lTensor_act_eq_zero_of_le hB hM')
      fun n hn => lTensor_map_eq_zero hB (hf n (by omega))) b φ

/-- The homotopy induced by $`B \otimes H` is {lean}`B`-linear once the operations of the matrix
module of the mapping cone of its morphism $`(\operatorname{id}, h)` vanish along $`\delta` from
some arity on. -/
private theorem typeABoxHomotopy_lTensor_smul_of_bound
    {f g : UngradedAInfinityRightModuleHom Mm Mm'} (H : Homotopy f g) {K : ℕ}
    (hK : ∀ n, K ≤ n → ((H.lTensor hB).toConeHom.cone.matrixAct Y n fun _ => N.coeff) = 0) (b : B)
    (φ : Y → B ⊗[R] M) :
    N.typeABoxHomotopy (H.lTensor hB) (b • φ) = b • N.typeABoxHomotopy (H.lTensor hB) φ := by
  funext z
  simp only [Pi.smul_apply, N.typeABoxHomotopy_apply_eq_sum _ hK, smul_sum, smul_ite, smul_zero,
    Homotopy.lTensor_map, MultilinearMap.lTensorMul_apply_smul]

/-- *The homotopy induced by $`B \otimes H` on $`B \otimes (M \boxtimes N)` is {lean}`B`-linear*,
for a bounded type $`DD` structure:
$`T_{B \otimes H} (b \cdot \varphi) = b \cdot T_{B \otimes H} \varphi`. -/
theorem typeABoxHomotopy_lTensor_smul_of_isBounded (hN : N.IsBounded)
    {f g : UngradedAInfinityRightModuleHom Mm Mm'} (H : Homotopy f g) (b : B)
    (φ : Y → B ⊗[R] M) :
    N.typeABoxHomotopy (H.lTensor hB) (b • φ) = b • N.typeABoxHomotopy (H.lTensor hB) φ :=
  let ⟨_, hK⟩ := hN.exists_matrixAct_eq_zero
  typeABoxHomotopy_lTensor_smul_of_bound hB N H (hK _) b φ

/-- *The homotopy induced by $`B \otimes H` on $`B \otimes (M \boxtimes N)` is {lean}`B`-linear*,
when the operations of {lean}`M` and {lean}`M'`, the components of {lean}`f` and {lean}`g` and those
of the homotopy {lean}`H` vanish from arity {lean}`K` on:
$`T_{B \otimes H} (b \cdot \varphi) = b \cdot T_{B \otimes H} \varphi`. -/
theorem typeABoxHomotopy_lTensor_smul_of_act_eq_zero
    {f g : UngradedAInfinityRightModuleHom Mm Mm'} {H : Homotopy f g} {K : ℕ}
    (hM : ∀ n, K ≤ n → Mm.act n = 0) (hM' : ∀ n, K ≤ n → Mm'.act n = 0)
    (hf : ∀ n, K ≤ n → f.map n = 0) (hg : ∀ n, K ≤ n → g.map n = 0)
    (hH : ∀ n, K ≤ n → H.map n = 0) (b : B) (φ : Y → B ⊗[R] M) :
    N.typeABoxHomotopy (H.lTensor hB) (b • φ) = b • N.typeABoxHomotopy (H.lTensor hB) φ := by
  -- The operations of `B ⊗ M`, `B ⊗ M'`, the mapping cone of `B ⊗ f + B ⊗ g` and the components
  -- of `(id, B ⊗ h)` vanish from arity `K + 1` on.
  have hM₁ := Mm.lTensor_act_eq_zero_of_le hB hM
  have hcone (n : ℕ) (hn : K + 1 ≤ n) : (f.lTensor hB + g.lTensor hB).cone.act n = 0 :=
    cone_act_eq_zero _ (hM₁ n hn) (Mm'.lTensor_act_eq_zero_of_le hB hM' n hn) <|
      add_map_eq_zero (lTensor_map_eq_zero hB (hf n (by omega)))
        (lTensor_map_eq_zero hB (hg n (by omega)))
  have hΦ (n : ℕ) (hn : K + 1 ≤ n) : (H.lTensor hB).toConeHom.map n = 0 :=
    (H.lTensor hB).toConeHom_map_eq_zero (by omega)
      (Homotopy.lTensor_map_eq_zero hB (hH n (by omega)))
  exact typeABoxHomotopy_lTensor_smul_of_bound hB N H
    (N.cone_matrixAct_eq_zero_of_act_eq_zero hM₁ hcone hΦ) b φ

/-! ### One-sided homotopy invariance -/

/-- *$`T_{B \otimes g} \circ T_{B \otimes f}` is homotopic to the identity, for a bounded type $`DD`
structure.* Over a ring of characteristic two, let {lean}`H` be a homotopy between the composite of
morphisms $`f : M \to M'` and $`g : M' \to M` and the identity of {lean}`M`. Then on the row vectors
$`Y \to B \otimes M`,
$`T_{B \otimes g} \circ T_{B \otimes f} + id = \partial \circ T_{B \otimes H} + T_{B \otimes H} \circ \partial`.
-/
theorem typeABoxMapOfHom_lTensor_typeABoxMapOfHom_lTensor_add_of_isBounded (hN : N.IsBounded)
    {f : UngradedAInfinityRightModuleHom Mm Mm'} {g : UngradedAInfinityRightModuleHom Mm' Mm}
    (H : Homotopy (g.comp f) (UngradedAInfinityRightModuleHom.id Mm)) (φ : Y → B ⊗[R] M) :
    N.typeABoxMapOfHom (g.lTensor hB) (N.typeABoxMapOfHom (f.lTensor hB) φ) + φ =
      N.typeABoxDifferential (Mm.lTensor hB) (N.typeABoxHomotopy (H.lTensor hB) φ) +
        N.typeABoxHomotopy (H.lTensor hB) (N.typeABoxDifferential (Mm.lTensor hB) φ) := by
  -- `B ⊗ −` preserves the composite and the identity, so `B ⊗ H` is a homotopy between
  -- `B ⊗ g ∘ B ⊗ f` and the identity of `B ⊗ M`, up to the way it is written.
  have hcomp : N.typeABoxMapOfHom ((g.comp f).lTensor hB) =
      N.typeABoxMapOfHom (g.lTensor hB) ∘ₗ N.typeABoxMapOfHom (f.lTensor hB) := by
    rw [lTensor_comp]
    exact N.typeABoxMapOfHom_comp_of_isBounded _ _ hN
  have hid :
      N.typeABoxMapOfHom ((UngradedAInfinityRightModuleHom.id Mm).lTensor hB) = LinearMap.id := by
    rw [lTensor_id]
    exact N.typeABoxMapOfHom_id_of_isBounded hN
  have h := N.typeABoxMapOfHom_add_typeABoxMapOfHom_of_isBounded hN (H.lTensor hB) φ
  rwa [hcomp, hid, LinearMap.comp_apply, LinearMap.id_apply] at h

/-- *$`T_{B \otimes g} \circ T_{B \otimes f}` is homotopic to the identity, for bounded modules.*
Over a ring of characteristic two, let the operations of {lean}`M` and {lean}`M'`, the components of
morphisms $`f : M \to M'` and $`g : M' \to M`, and those of a homotopy {lean}`H` between
$`g \circ f` and the identity of {lean}`M` vanish from arity {lean}`K` on. Then on the row vectors
$`Y \to B \otimes M`, whatever the type $`DD` structure,
$`T_{B \otimes g} \circ T_{B \otimes f} + id = \partial \circ T_{B \otimes H} + T_{B \otimes H} \circ \partial`.
-/
theorem typeABoxMapOfHom_lTensor_typeABoxMapOfHom_lTensor_add_of_act_eq_zero
    {f : UngradedAInfinityRightModuleHom Mm Mm'} {g : UngradedAInfinityRightModuleHom Mm' Mm}
    (H : Homotopy (g.comp f) (UngradedAInfinityRightModuleHom.id Mm)) {K : ℕ}
    (hM : ∀ n, K ≤ n → Mm.act n = 0) (hM' : ∀ n, K ≤ n → Mm'.act n = 0)
    (hf : ∀ n, K ≤ n → f.map n = 0) (hg : ∀ n, K ≤ n → g.map n = 0)
    (hH : ∀ n, K ≤ n → H.map n = 0) (φ : Y → B ⊗[R] M) :
    N.typeABoxMapOfHom (g.lTensor hB) (N.typeABoxMapOfHom (f.lTensor hB) φ) + φ =
      N.typeABoxDifferential (Mm.lTensor hB) (N.typeABoxHomotopy (H.lTensor hB) φ) +
        N.typeABoxHomotopy (H.lTensor hB) (N.typeABoxDifferential (Mm.lTensor hB) φ) := by
  -- All the operations and components involved vanish from arity `K + K + 1` on: those of `B ⊗ M`
  -- and `B ⊗ M'` from `K + 1`, those of `B ⊗ (g ∘ f)` from `K + K`, those of `B ⊗ id` from `1`.
  have hM₁ (n : ℕ) (hn : K + K + 1 ≤ n) : (Mm.lTensor hB).act n = 0 :=
    Mm.lTensor_act_eq_zero_of_le hB hM n (by omega)
  have hM₁' (n : ℕ) (hn : K + K + 1 ≤ n) : (Mm'.lTensor hB).act n = 0 :=
    Mm'.lTensor_act_eq_zero_of_le hB hM' n (by omega)
  have hcomp : N.typeABoxMapOfHom ((g.comp f).lTensor hB) =
      N.typeABoxMapOfHom (g.lTensor hB) ∘ₗ N.typeABoxMapOfHom (f.lTensor hB) := by
    rw [lTensor_comp]
    exact N.typeABoxMapOfHom_comp_of_act_eq_zero _ _ hM₁ hM₁' hM₁
      (fun n hn => lTensor_map_eq_zero hB (hf n (by omega)))
      (fun n hn => lTensor_map_eq_zero hB (hg n (by omega)))
  have hid :
      N.typeABoxMapOfHom ((UngradedAInfinityRightModuleHom.id Mm).lTensor hB) = LinearMap.id := by
    rw [lTensor_id]
    exact N.typeABoxMapOfHom_id_of_act_eq_zero hM₁
  have h := N.typeABoxMapOfHom_add_typeABoxMapOfHom_of_act_eq_zero (H.lTensor hB) hM₁ hM₁
    (fun n hn => lTensor_map_eq_zero hB (g.comp_map_eq_zero f hf hg (by omega)))
    (fun n hn => lTensor_map_eq_zero hB (id_map_eq_zero (by omega)))
    (fun n hn => Homotopy.lTensor_map_eq_zero hB (hH n (by omega))) φ
  rwa [hcomp, hid, LinearMap.comp_apply, LinearMap.id_apply] at h

/-! ### The morphisms of $`M \boxtimes N` induced by morphisms of type $`A` modules -/

section Matrix

variable {M'' : Type*} [AddCommGroup M''] [Module R M'']
  {Mm'' : UngradedAInfinityRightModule dA M''} {X X' X'' : Type*} (σ : X → S)
  (bM : Module.Basis X R M) (σ' : X' → S) (bM' : Module.Basis X' R M')

/-- *The morphism $`M \boxtimes f` of type $`D` structures over {lean}`B`* induced by a morphism
$`f : M \to M'` of $`A_\infty` modules over {lean}`A`: the matrix
({name}`TauCeti.TypeDStructure.boxRowMatrix`) of the map $`T_{B \otimes f}` from the row vectors of
$`B \otimes M` to those of $`B \otimes M'`, on the generators $`e_x \otimes y` of $`M \boxtimes N`
and $`e'_{x'} \otimes y'` of $`M' \boxtimes N`. Its entry at $`(e_x \otimes y, e'_{x'} \otimes y')`
is the coefficient of $`e'_{x'}` in the entry at $`y'` of $`T_{B \otimes f}` applied to the row
vector $`\iota_t \otimes e_x` at $`y`, where $`t` is the {lean}`B`-idempotent of $`y`
({forward}`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_apply`). The map $`T_{B \otimes f}` sums the
components of $`B \otimes f` along the paths of coefficients of {lean}`N`, and is $`0` by convention
when these sums are not finite. For a bounded type $`DD` structure and a strictly unital morphism,
$`M \boxtimes f` is a homomorphism from $`M \boxtimes N` to $`M' \boxtimes N`
({forward}`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_mem_morphisms`,
{forward}`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDMapOfHom_eq_zero`). -/
noncomputable def typeABoxTypeDMapOfHom (f : UngradedAInfinityRightModuleHom Mm Mm') :
    Matrix (N.boxGenerators σ) (N.boxGenerators σ') B :=
  boxRowMatrix N N σ bM σ' bM' (N.typeABoxMapOfHom (f.lTensor hB))

/-- *The homotopy $`M \boxtimes H` of morphisms of type $`D` structures over {lean}`B`* induced by a
homotopy {lean}`H` between morphisms $`f, g : M \to M'` of $`A_\infty` modules: the matrix of the
map $`T_{B \otimes H}` from the row vectors of $`B \otimes M` to those of $`B \otimes M'`. For a
bounded type $`DD` structure and strictly unital morphisms and homotopy,
$`\partial(M \boxtimes H) = M \boxtimes f + M \boxtimes g`
({forward}`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDHomotopy`). -/
noncomputable def typeABoxTypeDHomotopy {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (H : Homotopy f g) : Matrix (N.boxGenerators σ) (N.boxGenerators σ') B :=
  boxRowMatrix N N σ bM σ' bM' (N.typeABoxHomotopy (H.lTensor hB))

/-- The entry of $`M \boxtimes f` at $`(e_x \otimes y, e'_{x'} \otimes y')` is the coefficient of
$`e'_{x'}` in the entry at $`y'` of $`T_{B \otimes f} (\iota_t \otimes e_x)`. -/
theorem typeABoxTypeDMapOfHom_apply (f : UngradedAInfinityRightModuleHom Mm Mm')
    (p : N.boxGenerators σ) (q : N.boxGenerators σ') :
    typeABoxTypeDMapOfHom hB N σ bM σ' bM' f p q = (Algebra.TensorProduct.basis B bM').repr
      (N.typeABoxMapOfHom (f.lTensor hB)
        (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1)) q.val.2) q.val.1 :=
  boxRowMatrix_apply N N σ bM σ' bM' _ p q

/-- The entry of $`M \boxtimes H` at $`(e_x \otimes y, e'_{x'} \otimes y')` is the coefficient of
$`e'_{x'}` in the entry at $`y'` of $`T_{B \otimes H} (\iota_t \otimes e_x)`. -/
theorem typeABoxTypeDHomotopy_apply {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (H : Homotopy f g) (p : N.boxGenerators σ) (q : N.boxGenerators σ') :
    typeABoxTypeDHomotopy hB N σ bM σ' bM' H p q = (Algebra.TensorProduct.basis B bM').repr
      (N.typeABoxHomotopy (H.lTensor hB)
        (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1)) q.val.2) q.val.1 :=
  boxRowMatrix_apply N N σ bM σ' bM' _ p q

variable [DecidableEq S] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

variable {N σ bM σ' bM'} (hN : N.IsBounded) (hMm : Mm.IsStrictlyUnital ιA)
  (hMm' : Mm'.IsStrictlyUnital ιA) {hbd : N.LTensorFinite hB Mm} {hbd' : N.LTensorFinite hB Mm'}
  (hιA : ∀ s, dA (ιA s) = 0) (hidemB : ∀ t, IsIdempotentElem (ιB t)) (hιB : ∀ t, dB (ιB t) = 0)
  (hbM : ∀ x s, Mm.act 1 (fun _ => ιA s) (bM x) = if σ x = s then bM x else 0)
  (hbM' : ∀ x s, Mm'.act 1 (fun _ => ιA s) (bM' x) = if σ' x = s then bM' x else 0)

omit [DecidableEq S] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] in
include hMm hMm' hιA hιB in
/-- The map induced by a strictly unital morphism preserves the box tensor products over the
idempotents. -/
private theorem typeABoxMapOfHom_lTensor_mem {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιA) {ψ : Y → B ⊗[R] M} (hψ : ψ ∈ N.typeABoxTensor (Mm.lTensor hB)) :
    N.typeABoxMapOfHom (f.lTensor hB) ψ ∈ N.typeABoxTensor (Mm'.lTensor hB) :=
  typeABoxMapOfHom_mem_typeABoxTensor
    (UngradedAInfinityRightModule.IsStrictlyUnital.lTensor Mm hB hMm)
    (UngradedAInfinityRightModule.IsStrictlyUnital.lTensor Mm' hB hMm')
    (fun st => ungradedTensorDifferential_tmul_eq_zero (hιA st.1) (hιB st.2))
    (UngradedAInfinityRightModuleHom.IsStrictlyUnital.lTensor hB hf) hψ

omit [DecidableEq S] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] in
include hMm hMm' hιA hιB in
/-- The homotopy induced by a strictly unital homotopy between strictly unital morphisms
preserves the box tensor products over the idempotents. -/
private theorem typeABoxHomotopy_lTensor_mem {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιA) (hg : g.IsStrictlyUnital ιA) {H : Homotopy f g}
    (hH : H.IsStrictlyUnital ιA) {ψ : Y → B ⊗[R] M} (hψ : ψ ∈ N.typeABoxTensor (Mm.lTensor hB)) :
    N.typeABoxHomotopy (H.lTensor hB) ψ ∈ N.typeABoxTensor (Mm'.lTensor hB) :=
  typeABoxHomotopy_mem_typeABoxTensor
    (UngradedAInfinityRightModule.IsStrictlyUnital.lTensor Mm hB hMm)
    (UngradedAInfinityRightModule.IsStrictlyUnital.lTensor Mm' hB hMm')
    (fun st => ungradedTensorDifferential_tmul_eq_zero (hιA st.1) (hιB st.2))
    (UngradedAInfinityRightModuleHom.IsStrictlyUnital.lTensor hB hf)
    (UngradedAInfinityRightModuleHom.IsStrictlyUnital.lTensor hB hg)
    (UngradedAInfinityRightModuleHom.Homotopy.IsStrictlyUnital.lTensor hB hH) hψ

include hN in
/-- *$`M \boxtimes f` is a morphism* from $`M \boxtimes N` to $`M' \boxtimes N`, for a bounded type
$`DD` structure and a strictly unital morphism {lean}`f`. -/
theorem typeABoxTypeDMapOfHom_mem_morphisms {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιA) :
    typeABoxTypeDMapOfHom hB N σ bM σ' bM' f ∈
      morphisms (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N.typeABoxTypeD hB hMm' hbd' hιA hidemB hιB hbM') :=
  boxRowMatrix_mem_morphisms hB hidemB hbM hbM'
    (typeABoxMapOfHom_lTensor_smul_of_isBounded hB N hN f)
    (fun _ hψ => typeABoxMapOfHom_lTensor_mem hB hMm hMm' hιA hιB hf hψ) hMm hMm' hιA hιB

omit [DecidableEq X] [DecidableEq X'] in
include hN hMm hMm' hιA hιB hbM hbM' in
/-- *The action of $`M \boxtimes f` on induced modules is $`T_{B \otimes f}`*: for a function
{lean}`φ` on the generators of $`M \boxtimes N` fixed by their {lean}`B`-idempotents, the row vector
of $`\varphi \cdot (M \boxtimes f)` is $`T_{B \otimes f}` of the row vector of {lean}`φ`. -/
theorem toBoxRow_continuationMap_typeABoxTypeDMapOfHom {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιA) {φ : N.boxGenerators σ → B}
    (hφ : ∀ p, φ p * ιB (N.idem p.val.2).2 = φ p) :
    N.toBoxRow σ' bM' (continuationMap R B (typeABoxTypeDMapOfHom hB N σ bM σ' bM' f) φ) =
      N.typeABoxMapOfHom (f.lTensor hB) (N.toBoxRow σ bM φ) :=
  toBoxRow_continuationMap_boxRowMatrix hB hbM hbM'
    (typeABoxMapOfHom_lTensor_smul_of_isBounded hB N hN f)
    (fun _ hψ => typeABoxMapOfHom_lTensor_mem hB hMm hMm' hιA hιB hf hψ) hφ

include hN in
/-- *$`M \boxtimes f` is a homomorphism*, $`\partial(M \boxtimes f) = 0`, for a bounded type $`DD`
structure and a strictly unital morphism {lean}`f`: the map $`T_{B \otimes f}` commutes with the box
tensor differentials. -/
theorem morphismDifferential_typeABoxTypeDMapOfHom_eq_zero
    {f : UngradedAInfinityRightModuleHom Mm Mm'} (hf : f.IsStrictlyUnital ιA) :
    morphismDifferential (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N.typeABoxTypeD hB hMm' hbd' hιA hidemB hιB hbM')
        (typeABoxTypeDMapOfHom hB N σ bM σ' bM' f) = 0 := by
  rw [typeABoxTypeDMapOfHom, morphismDifferential_boxRowMatrix hB hidemB hbM hbM'
    (typeABoxMapOfHom_lTensor_smul_of_isBounded hB N hN f)
    (fun _ hψ => typeABoxMapOfHom_lTensor_mem hB hMm hMm' hιA hιB hf hψ) hMm hMm' hιA hιB]
  -- `∂' ∘ T_{B ⊗ f} = T_{B ⊗ f} ∘ ∂`, so their sum vanishes in characteristic two.
  convert boxRowMatrix_zero N N σ bM σ' bM'
  refine LinearMap.ext fun φ => ?_
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    N.typeABoxDifferential_typeABoxMapOfHom_of_isBounded _ hN, add_self_eq_zero_of_charTwo R,
    LinearMap.zero_apply]

omit [DecidableEq S] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] in
include hN in
/-- *Additivity of $`M \boxtimes f` in {lean}`f`*, for a bounded type $`DD` structure. -/
theorem typeABoxTypeDMapOfHom_add (f g : UngradedAInfinityRightModuleHom Mm Mm') :
    typeABoxTypeDMapOfHom hB N σ bM σ' bM' (f + g) =
      typeABoxTypeDMapOfHom hB N σ bM σ' bM' f + typeABoxTypeDMapOfHom hB N σ bM σ' bM' g := by
  rw [typeABoxTypeDMapOfHom, lTensor_add, N.typeABoxMapOfHom_add_of_isBounded hN, boxRowMatrix_add,
    typeABoxTypeDMapOfHom, typeABoxTypeDMapOfHom]

omit [Fintype X'] [DecidableEq X'] in
include hN in
/-- *$`M \boxtimes id = id`*: the identity morphism of {lean}`M` induces the identity morphism of
$`M \boxtimes N`, for a bounded type $`DD` structure. -/
theorem typeABoxTypeDMapOfHom_id :
    typeABoxTypeDMapOfHom hB N σ bM σ bM (UngradedAInfinityRightModuleHom.id Mm) =
      (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).idMorphism :=
  boxRowMatrix_eq_idMorphism hB hidemB hbM hMm hιA hιB fun ψ _ => by
    rw [lTensor_id, N.typeABoxMapOfHom_id_of_isBounded hN, LinearMap.id_apply]

omit [Fintype X] [DecidableEq X] [DecidableEq X'] in
include hN hMm hMm' hιA hidemB hιB hbM hbM' in
/-- *$`M \boxtimes -` preserves composites*:
$`(M \boxtimes f) \cdot (M' \boxtimes g) = M \boxtimes (g \circ f)` for morphisms $`f : M \to M'`
and $`g : M' \to M''`, {lean}`f` strictly unital, and a bounded type $`DD` structure. -/
theorem typeABoxTypeDMapOfHom_mul_typeABoxTypeDMapOfHom {σ'' : X'' → S}
    {bM'' : Module.Basis X'' R M''} {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιA) (g : UngradedAInfinityRightModuleHom Mm' Mm'') :
    typeABoxTypeDMapOfHom hB N σ bM σ' bM' f * typeABoxTypeDMapOfHom hB N σ' bM' σ'' bM'' g =
      typeABoxTypeDMapOfHom hB N σ bM σ'' bM'' (g.comp f) := by
  rw [typeABoxTypeDMapOfHom, typeABoxTypeDMapOfHom, boxRowMatrix_mul_boxRowMatrix hB hbM'
    (fun p => typeABoxMapOfHom_lTensor_mem hB hMm hMm' hιA hιB hf
      (single_mem_typeABoxTensor hB hidemB hbM p))
    (typeABoxMapOfHom_lTensor_smul_of_isBounded hB N hN g), typeABoxTypeDMapOfHom, lTensor_comp,
    N.typeABoxMapOfHom_comp_of_isBounded _ _ hN]

include hN in
/-- *$`M \boxtimes H` is a morphism* from $`M \boxtimes N` to $`M' \boxtimes N`, for a bounded type
$`DD` structure and a strictly unital homotopy {lean}`H` between strictly unital morphisms. -/
theorem typeABoxTypeDHomotopy_mem_morphisms {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιA) (hg : g.IsStrictlyUnital ιA) {H : Homotopy f g}
    (hH : H.IsStrictlyUnital ιA) :
    typeABoxTypeDHomotopy hB N σ bM σ' bM' H ∈
      morphisms (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N.typeABoxTypeD hB hMm' hbd' hιA hidemB hιB hbM') :=
  boxRowMatrix_mem_morphisms hB hidemB hbM hbM'
    (typeABoxHomotopy_lTensor_smul_of_isBounded hB N hN H)
    (fun _ hψ => typeABoxHomotopy_lTensor_mem hB hMm hMm' hιA hιB hf hg hH hψ) hMm hMm' hιA hιB

include hN in
/-- *Homotopic morphisms of type {lean}`A` modules induce homotopic homomorphisms* of type $`D`
structures over {lean}`B`: for a strictly unital homotopy {lean}`H` between strictly unital
morphisms {lean}`f` and {lean}`g` and a bounded type $`DD` structure,
$`\partial(M \boxtimes H) = M \boxtimes f + M \boxtimes g`. -/
theorem morphismDifferential_typeABoxTypeDHomotopy {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιA) (hg : g.IsStrictlyUnital ιA) {H : Homotopy f g}
    (hH : H.IsStrictlyUnital ιA) :
    morphismDifferential (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N.typeABoxTypeD hB hMm' hbd' hιA hidemB hιB hbM')
        (typeABoxTypeDHomotopy hB N σ bM σ' bM' H) =
      typeABoxTypeDMapOfHom hB N σ bM σ' bM' f + typeABoxTypeDMapOfHom hB N σ bM σ' bM' g := by
  rw [typeABoxTypeDHomotopy, morphismDifferential_boxRowMatrix hB hidemB hbM hbM'
    (typeABoxHomotopy_lTensor_smul_of_isBounded hB N hN H)
    (fun _ hψ => typeABoxHomotopy_lTensor_mem hB hMm hMm' hιA hιB hf hg hH hψ) hMm hMm' hιA hιB,
    typeABoxTypeDMapOfHom, typeABoxTypeDMapOfHom, ← boxRowMatrix_add]
  congr 1
  exact LinearMap.ext fun φ =>
    (N.typeABoxMapOfHom_add_typeABoxMapOfHom_of_isBounded hN (H.lTensor hB) φ).symm

omit [DecidableEq X'] in
include hN hMm' hbM' in
/-- *Homotopy invariance of $`M \boxtimes N` in the type {lean}`A` module*, for a bounded type $`DD`
structure. Let $`f : M \to M'` and $`g : M' \to M` be strictly unital morphisms of $`A_\infty`
modules and {lean}`H` a strictly unital homotopy between $`g \circ f` and the identity of {lean}`M`.
Then the induced homomorphisms $`M \boxtimes f` and $`M' \boxtimes g` of type $`D` structures over
{lean}`B` satisfy $`\partial(M \boxtimes H) = (M \boxtimes f) \cdot (M' \boxtimes g) + id`, and
$`M \boxtimes H` is a morphism ({name}`TauCeti.TypeDStructure.typeABoxTypeDHomotopy_mem_morphisms`).
With the same statement for $`f \circ g`, a homotopy equivalence of type {lean}`A` modules induces a
homotopy equivalence $`M \boxtimes N \simeq M' \boxtimes N` of type $`D` structures over {lean}`B`.
-/
theorem morphismDifferential_typeABoxTypeDHomotopy_eq_mul_add_idMorphism
    {f : UngradedAInfinityRightModuleHom Mm Mm'} {g : UngradedAInfinityRightModuleHom Mm' Mm}
    (hf : f.IsStrictlyUnital ιA) (hg : g.IsStrictlyUnital ιA)
    {H : Homotopy (g.comp f) (UngradedAInfinityRightModuleHom.id Mm)} (hH : H.IsStrictlyUnital ιA) :
    morphismDifferential (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM) (typeABoxTypeDHomotopy hB N σ bM σ bM H) =
      typeABoxTypeDMapOfHom hB N σ bM σ' bM' f * typeABoxTypeDMapOfHom hB N σ' bM' σ bM g +
        (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).idMorphism := by
  rw [morphismDifferential_typeABoxTypeDHomotopy hB hN hMm hMm hιA hidemB hιB hbM hbM
      (UngradedAInfinityRightModuleHom.IsStrictlyUnital.comp hg hf) isStrictlyUnital_id hH,
    typeABoxTypeDMapOfHom_mul_typeABoxTypeDMapOfHom hB hN hMm hMm' hιA hidemB hιB hbM hbM' hf g,
    typeABoxTypeDMapOfHom_id hB hN hMm hιA hidemB hιB hbM]

end Matrix

end TypeDStructure

end TauCeti
