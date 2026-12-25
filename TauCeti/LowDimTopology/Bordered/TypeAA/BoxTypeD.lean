/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Twisted
public import TauCeti.LowDimTopology.Bordered.TypeA.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The box tensor product of a type $`AA` bimodule with a type $`D` structure

Gluing a bordered three-manifold $`Y_1` with two boundary components, parametrized by $`Z_1` and
$`Z_2`, to a bordered three-manifold $`Y_2` with boundary $`-Z_2` gives a bordered three-manifold
with boundary $`Z_1`. Its type $`A` module is the box tensor product $`M \boxtimes N` of the type
$`AA` bimodule $`M` of $`Y_1` with the type $`D` structure $`N` of $`Y_2` over the algebra $`A` of
$`Z_2`. A type $`AA` bimodule is an ungraded $`A_\infty` bimodule $`{}_B M_A`
({name}`TauCeti.UngradedAInfinityBimodule`), here with a left action of an algebra $`B` which is the
opposite of the algebra of $`Z_1`, and $`M \boxtimes N` is an $`A_\infty` module over $`B` with
operations

$`m_{i+1}(b_1, \ldots, b_i, m \otimes x) = \sum_k (m_{i,1,k} \otimes 1)(b_1, \ldots, b_i, m \otimes \delta^k (x))`,

where $`\delta^k : N \to A^{\otimes k} \otimes N` is the $`k`-fold iterate of the structure map of
$`N`. In a basis of generators $`X` of $`N` with coefficient matrix $`\delta`, the elements of
$`M \boxtimes N` are the row vectors $`\varphi : X \to M`, and $`\delta^k x` is the sum over the
paths $`x = x_0 \to \cdots \to x_k` of
$`\delta x_0 x_1 \otimes \cdots \otimes \delta x_{k-1} x_k \otimes x_k`. So the operations of
$`M \boxtimes N` are those of the matrix bimodule of $`M`
({name}`TauCeti.UngradedAInfinityBimodule.matrix`) twisted on the right by the Maurer–Cartan element
$`\delta` of the matrix algebra ({forward}`TauCeti.TypeDStructure.typeAABoxAct`), and they form an
$`A_\infty` module over $`B` by {name}`TauCeti.UngradedAInfinityBimodule.twistedLeftAct_stasheff`.
As a module over the algebra $`B^{mop}` of $`Z_1`, acting on the right as for every type $`A`
module, this is {forward}`TauCeti.TypeDStructure.typeAABoxModule`.

The sums over $`k` are infinite in general, and the box tensor product needs a boundedness
hypothesis. Either of the two hypotheses of the box tensor product of a type $`A` module with a
type $`D` structure ({name}`TauCeti.TypeDStructure.typeABoxDifferential`) suffices:

* the bimodule is bounded on the right: for each number $`i` of left inputs, its operations
  $`m_{i,1,k}` vanish for all large $`k`;
* the type $`D` structure is bounded ({name}`TauCeti.TypeDStructure.IsBounded`): its iterates
  $`\delta^k` vanish for all large $`k`.

With no left inputs, $`m_1` of $`M \boxtimes N` is the box tensor differential of the underlying
right module of $`M` with $`N` ({forward}`TauCeti.TypeDStructure.typeAABoxAct_zero`): forgetting the
left action of $`M \boxtimes N` is forming the box tensor product of $`M` with its left action
forgotten.

*Strictly unital bimodules.* The operations above act on all row vectors $`X \to M`. The box tensor
product proper is the submodule $`M \otimes_I N` over the idempotents: the row vectors $`\varphi`
with $`m_{0,1,1}(\varphi(x), \iota(\operatorname{idem}(x))) = \varphi(x)`, which is the box tensor
product {name}`TauCeti.TypeDStructure.typeABoxTensor` of the underlying right module of $`M` with
$`N`. When $`M` is strictly unital ({name}`TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital`) and
the idempotents of $`A` are cycles, every operation of $`M \boxtimes N` preserves it
({forward}`TauCeti.TypeDStructure.typeAABoxAct_mem_typeABoxTensor`), over a ring of characteristic
two, so $`M \otimes_I N` is an $`A_\infty` module over $`B^{mop}`
({forward}`TauCeti.TypeDStructure.typeAABoxTensorModule`). Its operation $`m_1` is the box tensor
differential {name}`TauCeti.TypeDStructure.typeABoxTensorDifferential` of the underlying right
module of $`M` with $`N`, and it is strictly unital for the units of $`B`
({forward}`TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxTensorModule`), as the type $`A` module
of the glued bordered three-manifold must be. So is the module $`M \boxtimes N` on all row vectors,
without any condition on the idempotents of $`A`
({forward}`TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxModule`).

*Morphisms and homotopies.* A morphism $`f` of type $`AA` bimodules from $`M` to $`M'`
({name}`TauCeti.UngradedAInfinityBimoduleHom`) induces a morphism of $`A_\infty` modules over
$`B^{mop}` from $`M \boxtimes N` to $`M' \boxtimes N`
({forward}`TauCeti.TypeDStructure.typeAABoxModuleHom`), with components

$`f_{i+1}(b_1, \ldots, b_i, m \otimes x) = \sum_k (f_{i,1,k} \otimes 1)(b_1, \ldots, b_i, m \otimes \delta^k (x))`

({forward}`TauCeti.TypeDStructure.typeAABoxMap`): the morphism of matrix bimodules of $`f` twisted
by $`\delta` ({name}`TauCeti.UngradedAInfinityBimoduleHom.twistedLeftModuleHom`). It needs, besides
the hypotheses for $`M \boxtimes N` and $`M' \boxtimes N`, that $`N` is bounded or that the
components of $`f` vanish from some number of right inputs on. The identity induces the identity, a
composite $`g \circ f` induces the composite of the induced morphisms
({forward}`TauCeti.TypeDStructure.typeAABoxModuleHom_comp`), and a homotopy $`H` between $`f` and
$`g` induces a homotopy between the induced morphisms
({forward}`TauCeti.TypeDStructure.typeAABoxModuleHomotopy`), with components
$`h_{i+1}(b_1, \ldots, b_i, m \otimes x) = \sum_k (h_{i,1,k} \otimes 1)(b_1, \ldots, b_i, m \otimes \delta^k (x))`
({forward}`TauCeti.TypeDStructure.typeAABoxHomotopyMap`).

## Main definitions

* {forward}`TauCeti.TypeDStructure.typeAABoxAct`: the operations of $`M \boxtimes N`, with left
  inputs in $`B`.
* {forward}`TauCeti.TypeDStructure.typeAABoxModule`: $`M \boxtimes N` as an $`A_\infty` right module
  over $`B^{mop}`, when the bimodule or the type $`D` structure is bounded.
* {forward}`TauCeti.TypeDStructure.typeAABoxTensorModule`: for a strictly unital bimodule, the box
  tensor product $`M \otimes_I N` over the idempotents as an $`A_\infty` right module over
  $`B^{mop}`.
* {forward}`TauCeti.TypeDStructure.typeAABoxMap` and
  {forward}`TauCeti.TypeDStructure.typeAABoxModuleHom`: the components of the morphism
  $`M \boxtimes N \to M' \boxtimes N` induced by a morphism of type $`AA` bimodules, and the
  morphism of $`A_\infty` modules over $`B^{mop}`.
* {forward}`TauCeti.TypeDStructure.typeAABoxHomotopyMap` and
  {forward}`TauCeti.TypeDStructure.typeAABoxModuleHomotopy`: the components of the homotopy induced
  by a homotopy of morphisms of type $`AA` bimodules, and the homotopy over $`B^{mop}`.

## Main results

* {forward}`TauCeti.TypeDStructure.typeAABoxAct_apply_eq_sum`,
  {forward}`TauCeti.TypeDStructure.typeAABoxAct_apply_eq_sum_of_act_eq_zero` and
  {forward}`TauCeti.TypeDStructure.typeAABoxAct_apply_eq_sum_of_iteratedCoeff_eq_zero`: the
  operations of $`M \boxtimes N` as finite sums over paths of generators, in general and under each
  boundedness hypothesis.
* {forward}`TauCeti.TypeDStructure.typeAABoxModule_act`: the operations of the module over
  $`B^{mop}`.
* {forward}`TauCeti.TypeDStructure.typeAABoxAct_eq_zero` and
  {forward}`TauCeti.TypeDStructure.typeAABoxModule_act_eq_zero`: the operations of $`M \boxtimes N`
  with $`i` left inputs vanish when the operations of $`M` with $`i` left inputs do, on the paths
  that contribute.
* {forward}`TauCeti.TypeDStructure.typeAABoxAct_zero` and
  {forward}`TauCeti.TypeDStructure.typeAABoxModule_act_zero`: the operation $`m_1` of
  $`M \boxtimes N` is the box tensor differential of the underlying right module.
* {forward}`TauCeti.TypeDStructure.typeAABoxAct_mem_typeABoxTensor`: for a strictly unital bimodule,
  the operations of $`M \boxtimes N` preserve $`M \otimes_I N`.
* {forward}`TauCeti.TypeDStructure.typeAABoxTensorModule_act_zero`: the operation $`m_1` of
  $`M \otimes_I N` is the box tensor differential
  {name}`TauCeti.TypeDStructure.typeABoxTensorDifferential`.
* {forward}`TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxModule` and
  {forward}`TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxTensorModule`: $`M \boxtimes N` and
  $`M \otimes_I N` are strictly unital for the units of $`B`.
* {forward}`TauCeti.TypeDStructure.typeAABoxMap_comp` and
  {forward}`TauCeti.TypeDStructure.typeAABoxModuleHom_comp`: the morphism induced by a composite of
  type $`AA` bimodule morphisms is the composite of the induced morphisms.
* {forward}`TauCeti.TypeDStructure.typeAABoxMap_apply_eq_sum`,
  {forward}`TauCeti.TypeDStructure.typeAABoxMap_apply_eq_sum_of_map_eq_zero` and
  {forward}`TauCeti.TypeDStructure.typeAABoxMap_apply_eq_sum_of_iteratedCoeff_eq_zero`: the
  components of the induced morphism as finite sums over paths of generators.
* {forward}`TauCeti.TypeDStructure.typeAABoxModuleHom_map` and
  {forward}`TauCeti.TypeDStructure.typeAABoxModuleHom_id`: the components of the induced morphism
  over $`B^{mop}`, and the identity induces the identity.
* {forward}`TauCeti.TypeDStructure.typeAABoxHomotopyMap_apply_eq_sum`,
  {forward}`TauCeti.TypeDStructure.typeAABoxHomotopyMap_apply_eq_sum_of_map_eq_zero` and
  {forward}`TauCeti.TypeDStructure.typeAABoxHomotopyMap_apply_eq_sum_of_iteratedCoeff_eq_zero`: the
  components of the induced homotopy as finite sums over paths of generators.
* {forward}`TauCeti.TypeDStructure.typeAABoxModuleHomotopy_map`: the components of the induced
  homotopy over $`B^{mop}`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. *19* (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (morphisms and homotopies of type $`AA`
  bimodules) and §2.3 (box tensor products of type $`AA` bimodules with type $`D` structures, and
  their boundedness hypotheses).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ι : S → A}
  {X : Type*} [Fintype X] [DecidableEq X]

/-- The operations of the *box tensor product* $`M \boxtimes N` of a type $`AA` bimodule {lean}`M`
with a type $`D` structure {lean}`N`, on all row vectors $`\varphi : X \to M`:
$`m_{i+1}(b_1, \ldots, b_i, m \otimes x) = \sum_k (m_{i,1,k} \otimes 1)(b_1, \ldots, b_i, m \otimes \delta^k (x))`.
They are the operations of the matrix bimodule of {lean}`M` twisted on the right by the coefficient
matrix of {lean}`N`. The sums are finite when {lean}`M` or {lean}`N` is bounded; otherwise this is
$`0` by the convention of {name}`TauCeti.UngradedAInfinityBimodule.twistedLeftAct`. -/
noncomputable def typeAABoxAct (N : TypeDStructure dA ι X) (Mm : UngradedAInfinityBimodule dB dA M)
    (i : ℕ) : MultilinearMap (RingHom.id R) (fun _ : Fin i => B) ((X → M) →ₗ[R] X → M) :=
  (Mm.matrix X).twistedLeftAct N.coeff i

theorem typeAABoxAct_def (N : TypeDStructure dA ι X) (Mm : UngradedAInfinityBimodule dB dA M)
    (i : ℕ) : N.typeAABoxAct Mm i = (Mm.matrix X).twistedLeftAct N.coeff i :=
  (rfl)

/-- *The operations of $`M \boxtimes N` as sums over paths.* When the operations
$`m_{i,1,n}(b, \cdot, \delta, \ldots, \delta)` of the matrix bimodule vanish for $`n \ge K`, the
{lean}`z`-component of $`m_{i+1}(b, \varphi)` is the sum, over the paths
$`x_0 \to \cdots \to x_n = z` of length $`n < K`, of
$`m_{i,1,n}(b, \varphi x_0, \delta x_0 x_1, \ldots, \delta x_{n-1} x_n)`. -/
theorem typeAABoxAct_apply_eq_sum (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M) {i K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ b : Fin i → B, (Mm.matrixAct X i n b fun _ => N.coeff) = 0)
    (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxAct Mm i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        Mm.act i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  rw [typeAABoxAct_def, UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum _ _
    (by simpa only [UngradedAInfinityBimodule.matrix_act] using hK)]
  simp only [Finset.sum_apply, UngradedAInfinityBimodule.matrix_act,
    UngradedAInfinityBimodule.matrixAct_apply]

/-- *The operations of $`M \boxtimes N` for a bimodule bounded on the right, as sums over paths.* If
the operations $`m_{i,1,n}` of {lean}`M` vanish for $`n \ge K`, the {lean}`z`-component of
$`m_{i+1}(b, \varphi)` is the sum, over the paths $`x_0 \to \cdots \to x_n = z` of length $`n < K`,
of $`m_{i,1,n}(b, \varphi x_0, \delta x_0 x_1, \ldots, \delta x_{n-1} x_n)`. -/
theorem typeAABoxAct_apply_eq_sum_of_act_eq_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M) {i K : ℕ} (hK : ∀ n, K ≤ n → Mm.act i n = 0)
    (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxAct Mm i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        Mm.act i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeAABoxAct_apply_eq_sum Mm (fun n hn b' => by
    rw [Mm.matrixAct_eq_zero_of_act_eq_zero X (hK n hn), zero_apply, zero_apply]) b φ z

/-- *The operations of $`M \boxtimes N` for a bounded type $`D` structure, as sums over paths.* If
the iterates $`\delta^n` of {lean}`N` vanish for $`n \ge K`, as they do from some {lean}`K` on when
{lean}`N` is bounded ({name}`TauCeti.TypeDStructure.isBounded_iff`), the {lean}`z`-component of
$`m_{i+1}(b, \varphi)` is the sum, over the paths $`x_0 \to \cdots \to x_n = z` of length $`n < K`,
of $`m_{i,1,n}(b, \varphi x_0, \delta x_0 x_1, \ldots, \delta x_{n-1} x_n)`. -/
theorem typeAABoxAct_apply_eq_sum_of_iteratedCoeff_eq_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M) {i K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ x z, N.iteratedCoeff n x z = 0) (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxAct Mm i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        Mm.act i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeAABoxAct_apply_eq_sum Mm (fun n hn b' => by
    rw [Mm.matrixAct_apply_eq]
    exact N.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn) fun _ => Or.inl rfl)
    b φ z

/-- The operation $`m_{i+1}` of $`M \boxtimes N` vanishes when the operations
$`m_{i,1,n}(b, \cdot, \delta, \ldots, \delta)` of the matrix bimodule vanish for $`n \ge K` and the
operations $`m_{i,1,n}` of {lean}`M` vanish for $`n < K`. -/
theorem typeAABoxAct_eq_zero (N : TypeDStructure dA ι X) (Mm : UngradedAInfinityBimodule dB dA M)
    {i K : ℕ} (hK : ∀ n, K ≤ n → ∀ b : Fin i → B, (Mm.matrixAct X i n b fun _ => N.coeff) = 0)
    (hi : ∀ n < K, Mm.act i n = 0) : N.typeAABoxAct Mm i = 0 := by
  refine MultilinearMap.ext fun b => LinearMap.ext fun φ => funext fun z => ?_
  rw [N.typeAABoxAct_apply_eq_sum Mm hK]
  refine sum_eq_zero fun n hn => sum_eq_zero fun x _ => ?_
  simp [hi n (mem_range.1 hn)]

/-- Under either boundedness hypothesis, the path sums {lean}`Fm` of a family {lean}`F` of
components vanish for all large numbers of right inputs, on the tuples of copies of the coefficient
matrix of {lean}`N` and of its derivative. -/
private theorem exists_ungradedMatrixAct_eq_zero {M' : Type*} [AddCommGroup M'] [Module R M']
    (N : TypeDStructure dA ι X)
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (Fm : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => Matrix X X A) ((X → M) →ₗ[R] X → M')))
    (hFm : ∀ i j, Fm i j = (ungradedMatrixAct X j).compMultilinearMap (F i j))
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → F i n = 0) (i : ℕ) :
    ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (G : Fin n → Matrix X X A),
      (∀ l, G l ∈ ({N.coeff, N.coeff.map dA} : Set (Matrix X X A))) → Fm i n b G = 0 := by
  rcases h with hN | hF
  · obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
    exact ⟨K, fun n hn b G hG => by
      rw [hFm, LinearMap.compMultilinearMap_apply]
      exact N.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn) hG⟩
  · obtain ⟨K, hK⟩ := hF i
    exact ⟨K, fun n hn b G _ => by
      rw [hFm, hK n hn, LinearMap.compMultilinearMap_zero, zero_apply, zero_apply]⟩

/-- Under either boundedness hypothesis, the operations of the matrix bimodule vanish for all large
numbers of right inputs, on the tuples of copies of the coefficient matrix of {lean}`N` and of its
derivative. This is the finiteness hypothesis of
{name}`TauCeti.UngradedAInfinityBimodule.twistedLeftModule` for the box tensor product
$`M \boxtimes N`. -/
theorem exists_matrixAct_eq_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (i : ℕ) :
    ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (F : Fin n → Matrix X X A),
      (∀ l, F l ∈ ({N.coeff, N.coeff.map dA} : Set (Matrix X X A))) →
        (Mm.matrix X).act i n b F = 0 :=
  N.exists_ungradedMatrixAct_eq_zero Mm.act _
    (by simp only [UngradedAInfinityBimodule.matrix_act, UngradedAInfinityBimodule.matrixAct_def,
      implies_true]) h i

/-- *The box tensor product of a type $`AA` bimodule with a type $`D` structure.* Let {lean}`M` be a
type $`AA` bimodule $`{}_B M_A` and {lean}`N` a type $`D` structure over {lean}`A`, and suppose that
{lean}`N` is bounded or that, for each number of left inputs, the operations of {lean}`M` vanish
from some number of right inputs on. Then the operations {name}`TauCeti.TypeDStructure.typeAABoxAct`
make the row vectors $`X \to M` an $`A_\infty` right module over $`B^{mop}`, with
$`m_{n+1}(\varphi, c_1, \ldots, c_n) = m_{n+1}(\operatorname{unop}(c_n), \ldots, \operatorname{unop}(c_1), \varphi)`.
This is the box tensor product of a type $`AA` bimodule with a type $`D` structure of
Lipshitz–Ozsváth–Thurston, with {lean}`B` the opposite of the algebra over which the result is a
type {lean}`A` module. -/
noncomputable def typeAABoxModule (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) :
    UngradedAInfinityRightModule ((opLinearEquiv R).conj dB) (X → M) :=
  (Mm.matrix X).twistedLeftModule N.coeff N.map_coeff_add_coeff_mul_coeff (Or.inl rfl)
    (Or.inr rfl) (N.exists_matrixAct_eq_zero Mm h)

/-- The operation $`m_{n+1}(\cdot, c_1, \ldots, c_n)` of $`M \boxtimes N` over $`B^{mop}` is the
operation $`m_{n+1}(\operatorname{unop}(c_n), \ldots, \operatorname{unop}(c_1), \cdot)` with left
inputs in {lean}`B`. -/
@[simp]
theorem typeAABoxModule_act (N : TypeDStructure dA ι X) (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (N.typeAABoxModule Mm h).act n c = N.typeAABoxAct Mm n fun l => unop (c (Fin.rev l)) := by
  rw [typeAABoxAct_def]
  exact (Mm.matrix X).twistedLeftModule_act _ _ _ _ n c

/-- *Forgetting the left action.* The operation $`m_1` of $`M \boxtimes N`, with no left input, is
the box tensor differential of the underlying right module of {lean}`M` with {lean}`N`. No
boundedness is needed: the two sides are the same sum, finite or not. -/
@[simp]
theorem typeAABoxAct_zero (N : TypeDStructure dA ι X) (Mm : UngradedAInfinityBimodule dB dA M)
    (b : Fin 0 → B) : N.typeAABoxAct Mm 0 b = N.typeABoxDifferential Mm.toRightModule := by
  rw [typeAABoxAct_def, UngradedAInfinityBimodule.twistedLeftAct_zero,
    UngradedAInfinityBimodule.toRightModule_matrix, typeABoxDifferential_def]

/-- The operation $`m_1` of $`M \boxtimes N` over $`B^{mop}` is the box tensor differential of the
underlying right module of {lean}`M` with {lean}`N`. -/
theorem typeAABoxModule_act_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (c : Fin 0 → Bᵐᵒᵖ) :
    (N.typeAABoxModule Mm h).act 0 c = N.typeABoxDifferential Mm.toRightModule := by
  rw [typeAABoxModule_act, typeAABoxAct_zero]

/-- The box tensor product $`M \boxtimes N` has no operation with {lean}`k` left inputs when
{lean}`M` has none with {lean}`k` left inputs. -/
theorem typeAABoxModule_act_eq_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) {k : ℕ}
    (hk : ∀ n, Mm.act k n = 0) : (N.typeAABoxModule Mm h).act k = 0 := by
  refine MultilinearMap.ext fun c => ?_
  rw [typeAABoxModule_act, N.typeAABoxAct_eq_zero Mm (K := 0) (fun n _ b => by
    rw [Mm.matrixAct_eq_zero_of_act_eq_zero X (hk n), zero_apply, zero_apply]) fun n hn =>
    absurd hn n.not_lt_zero, zero_apply, zero_apply]

/-! ### Strictly unital bimodules -/

section StrictUnit

variable {S' : Type*} {ιB : S' → B}

/-- *The operations of $`M \boxtimes N` preserve $`M \otimes_I N`.* Let {lean}`M` be a strictly
unital type $`AA` bimodule over a ring of characteristic two, whose idempotents $`\iota s` of
{lean}`A` are cycles. If a row vector {lean}`φ` lies in the box tensor product $`M \otimes_I N` over
the idempotents of the underlying right module of {lean}`M`,
$`m_{0,1,1}(\varphi(x), \iota(\operatorname{idem}(x))) = \varphi(x)` for every generator {lean}`x`,
then so does every operation $`m_{i+1}(b_1, \ldots, b_i, \varphi)` of $`M \boxtimes N`. -/
theorem typeAABoxAct_mem_typeABoxTensor [CharP R 2] (N : TypeDStructure dA ι X)
    {Mm : UngradedAInfinityBimodule dB dA M} (hMm : Mm.IsStrictlyUnital ιB ι)
    (hι : ∀ s, dA (ι s) = 0) {i : ℕ} (b : Fin i → B) {φ : X → M}
    (hφ : φ ∈ N.typeABoxTensor Mm.toRightModule) :
    N.typeAABoxAct Mm i b φ ∈ N.typeABoxTensor Mm.toRightModule :=
  mem_typeABoxTensor_iff.2 fun z => by
    rw [UngradedAInfinityBimodule.toRightModule_act, typeAABoxAct_def]
    exact hMm.act_zero_one_matrix_twistedLeftAct_apply X (hι _) (fun y => N.coeff_mul_idem y z) b
      (by rw [← UngradedAInfinityBimodule.toRightModule_act]; exact mem_typeABoxTensor_iff.1 hφ z)

/-- *The box tensor product over the idempotents of a strictly unital type $`AA` bimodule with a
type $`D` structure.* Let {lean}`M` be a strictly unital type $`AA` bimodule $`{}_B M_A` over a ring
of characteristic two, whose idempotents of {lean}`A` are cycles, and {lean}`N` a type $`D`
structure over {lean}`A`, with {lean}`N` bounded or, for each number of left inputs, the operations
of {lean}`M` vanishing from some number of right inputs on. Then the box tensor product
$`M \otimes_I N` over the idempotents ({name}`TauCeti.TypeDStructure.typeABoxTensor` of the
underlying right module of {lean}`M`) is an $`A_\infty` right module over $`B^{mop}`, with the
operations of {name}`TauCeti.TypeDStructure.typeAABoxModule`. -/
noncomputable def typeAABoxTensorModule [CharP R 2] (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hι : ∀ s, dA (ι s) = 0) :
    UngradedAInfinityRightModule ((opLinearEquiv R).conj dB) (N.typeABoxTensor Mm.toRightModule) :=
  (N.typeAABoxModule Mm h).restrict _ fun n c φ hφ => by
    rw [typeAABoxModule_act]
    exact N.typeAABoxAct_mem_typeABoxTensor hMm hι _ hφ

/-- The operation $`m_{n+1}(\cdot, c_1, \ldots, c_n)` of $`M \otimes_I N` over $`B^{mop}` is the
operation $`m_{n+1}(\operatorname{unop}(c_n), \ldots, \operatorname{unop}(c_1), \cdot)` of
$`M \boxtimes N` with left inputs in {lean}`B`. -/
@[simp]
theorem coe_typeAABoxTensorModule_act_apply [CharP R 2] (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hι : ∀ s, dA (ι s) = 0) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) (φ : N.typeABoxTensor Mm.toRightModule) :
    ((N.typeAABoxTensorModule Mm h hMm hι).act n c φ : X → M) =
      N.typeAABoxAct Mm n (fun l => unop (c (Fin.rev l))) φ := by
  rw [typeAABoxTensorModule, UngradedAInfinityRightModule.coe_restrict_act_apply,
    typeAABoxModule_act]

/-- *Forgetting the left action.* The operation $`m_1` of $`M \otimes_I N` is the box tensor
differential on the box tensor product over the idempotents of the underlying right module of
{lean}`M` with {lean}`N`. -/
theorem typeAABoxTensorModule_act_zero [CharP R 2] (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hι : ∀ s, dA (ι s) = 0) (c : Fin 0 → Bᵐᵒᵖ) :
    (N.typeAABoxTensorModule Mm h hMm hι).act 0 c =
      N.typeABoxTensorDifferential hMm.toRightModule hι :=
  LinearMap.ext fun φ => Subtype.ext <| by
    rw [coe_typeAABoxTensorModule_act_apply, typeAABoxAct_zero,
      coe_typeABoxTensorDifferential_apply]

/-- *$`M \boxtimes N` is strictly unital* for the units {lean}`op (ιB s)` of $`B^{mop}` when the
bimodule is strictly unital: an operation with at least two left inputs vanishes on a unit left
input whatever its right inputs, so no condition on the idempotents of {lean}`A` is needed. -/
theorem isStrictlyUnital_typeAABoxModule (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι) :
    (N.typeAABoxModule Mm h).IsStrictlyUnital fun s => op (ιB s) := by
  refine (UngradedAInfinityRightModule.isStrictlyUnital_iff _).2 fun n hn c l s hl => ?_
  rw [typeAABoxModule_act, typeAABoxAct_def,
    (hMm.matrix X).twistedLeftAct_eq_zero _ hn (l := Fin.rev l) (s := s) (by simp [hl])]

/-- *$`M \otimes_I N` is strictly unital* for the units {lean}`op (ιB s)` of $`B^{mop}`: its
operations with at least two algebra inputs vanish whenever an input is some {lean}`op (ιB s)`. -/
theorem isStrictlyUnital_typeAABoxTensorModule [CharP R 2] (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hι : ∀ s, dA (ι s) = 0) :
    (N.typeAABoxTensorModule Mm h hMm hι).IsStrictlyUnital fun s => op (ιB s) :=
  (N.isStrictlyUnital_typeAABoxModule Mm h hMm).restrict _ _

end StrictUnit

/-! ### Morphisms and homotopies induced by those of type $`AA` bimodules -/

section Hom

variable {M' : Type*} [AddCommGroup M'] [Module R M'] {Mm : UngradedAInfinityBimodule dB dA M}
  {Mm' : UngradedAInfinityBimodule dB dA M'}

/-- The components of the morphism $`M \boxtimes N \to M' \boxtimes N` induced by a morphism
{lean}`f` of type $`AA` bimodules, on all row vectors $`\varphi : X \to M`:
$`f_{i+1}(b_1, \ldots, b_i, m \otimes x) = \sum_k (f_{i,1,k} \otimes 1)(b_1, \ldots, b_i, m \otimes \delta^k (x))`.
They are the components of the morphism of matrix bimodules of {lean}`f` twisted on the right by the
coefficient matrix of {lean}`N`. The sums are finite when {lean}`f` or {lean}`N` is bounded
(sufficient, not necessary, conditions); when the family of summands, indexed by $`k`, has infinite
support this is $`0` by the convention of
{name}`TauCeti.UngradedAInfinityBimoduleHom.twistedLeftMap`. -/
noncomputable def typeAABoxMap (N : TypeDStructure dA ι X) (f : UngradedAInfinityBimoduleHom Mm Mm')
    (i : ℕ) : MultilinearMap (RingHom.id R) (fun _ : Fin i => B) ((X → M) →ₗ[R] X → M') :=
  (f.matrix X).twistedLeftMap N.coeff i

theorem typeAABoxMap_def (N : TypeDStructure dA ι X) (f : UngradedAInfinityBimoduleHom Mm Mm')
    (i : ℕ) : N.typeAABoxMap f i = (f.matrix X).twistedLeftMap N.coeff i :=
  (rfl)

/-- *The components of the induced morphism as sums over paths.* When the components
$`f_{i,1,n}(b, \cdot, \delta, \ldots, \delta)` of the morphism of matrix bimodules vanish for
$`n \ge K`, the {lean}`z`-component of $`f_{i+1}(b, \varphi)` is the sum, over the paths
$`x_0 \to \cdots \to x_n = z` of length $`n < K`, of
$`f_{i,1,n}(b, \varphi x_0, \delta x_0 x_1, \ldots, \delta x_{n-1} x_n)`. -/
theorem typeAABoxMap_apply_eq_sum (N : TypeDStructure dA ι X)
    (f : UngradedAInfinityBimoduleHom Mm Mm') {i K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ b : Fin i → B, ((f.matrix X).map i n b fun _ => N.coeff) = 0)
    (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxMap f i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        f.map i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  rw [typeAABoxMap_def, UngradedAInfinityBimoduleHom.twistedLeftMap_apply_eq_sum _ _ hK]
  simp only [Finset.sum_apply, UngradedAInfinityBimoduleHom.matrix_map_apply]

/-- *The components of the induced morphism for a morphism bounded on the right, as sums over
paths.* If the components $`f_{i,1,n}` of {lean}`f` vanish for $`n \ge K`, the {lean}`z`-component
of $`f_{i+1}(b, \varphi)` is the sum, over the paths $`x_0 \to \cdots \to x_n = z` of length
$`n < K`, of $`f_{i,1,n}(b, \varphi x_0, \delta x_0 x_1, \ldots, \delta x_{n-1} x_n)`. -/
theorem typeAABoxMap_apply_eq_sum_of_map_eq_zero (N : TypeDStructure dA ι X)
    (f : UngradedAInfinityBimoduleHom Mm Mm') {i K : ℕ} (hK : ∀ n, K ≤ n → f.map i n = 0)
    (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxMap f i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        f.map i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeAABoxMap_apply_eq_sum f (fun n hn b' => by
    rw [UngradedAInfinityBimoduleHom.matrix_map_eq_zero_of_map_eq_zero X f (hK n hn), zero_apply,
      zero_apply]) b φ z

/-- *The components of the induced morphism for a bounded type $`D` structure, as sums over paths.*
If the iterates $`\delta^n` of {lean}`N` vanish for $`n \ge K`, the {lean}`z`-component of
$`f_{i+1}(b, \varphi)` is the sum, over the paths $`x_0 \to \cdots \to x_n = z` of length $`n < K`,
of $`f_{i,1,n}(b, \varphi x_0, \delta x_0 x_1, \ldots, \delta x_{n-1} x_n)`. -/
theorem typeAABoxMap_apply_eq_sum_of_iteratedCoeff_eq_zero (N : TypeDStructure dA ι X)
    (f : UngradedAInfinityBimoduleHom Mm Mm') {i K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ x z, N.iteratedCoeff n x z = 0) (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxMap f i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        f.map i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeAABoxMap_apply_eq_sum f (fun n hn b' => by
    rw [UngradedAInfinityBimoduleHom.matrix_map, LinearMap.compMultilinearMap_apply]
    exact N.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn) fun _ => Or.inl rfl)
    b φ z

/-- *The morphism of box tensor products induced by a morphism of type $`AA` bimodules.* Let
{lean}`f` be a morphism of type $`AA` bimodules from {lean}`M` to {lean}`M'`, and suppose that
{lean}`N` is bounded or that, for each number of left inputs, the operations of {lean}`M` and of
{lean}`M'` and the components of {lean}`f` vanish from some number of right inputs on. Then the
components {name}`TauCeti.TypeDStructure.typeAABoxMap` form a morphism of $`A_\infty` right modules
over $`B^{mop}` from $`M \boxtimes N` to $`M' \boxtimes N`, with
$`f_{n+1}(\varphi, c_1, \ldots, c_n) = f_{n+1}(\operatorname{unop}(c_n), \ldots, \operatorname{unop}(c_1), \varphi)`.
-/
noncomputable def typeAABoxModuleHom (N : TypeDStructure dA ι X)
    (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) :
    UngradedAInfinityRightModuleHom (N.typeAABoxModule Mm h) (N.typeAABoxModule Mm' h') :=
  (f.matrix X).twistedLeftModuleHom N.coeff N.map_coeff_add_coeff_mul_coeff (Or.inl rfl)
    (Or.inr rfl) (N.exists_matrixAct_eq_zero Mm h) (N.exists_matrixAct_eq_zero Mm' h')
    (N.exists_ungradedMatrixAct_eq_zero f.map _ (f.matrix_map X) hf)

/-- The component $`f_{n+1}(\cdot, c_1, \ldots, c_n)` of the induced morphism over $`B^{mop}` is the
component $`f_{n+1}(\operatorname{unop}(c_n), \ldots, \operatorname{unop}(c_1), \cdot)` with left
inputs in {lean}`B`. -/
@[simp]
theorem typeAABoxModuleHom_map (N : TypeDStructure dA ι X)
    (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (N.typeAABoxModuleHom f h h' hf).map n c = N.typeAABoxMap f n fun l => unop (c (Fin.rev l)) :=
  (f.matrix X).twistedLeftModuleHom_map (β := N.coeff) _ _ _ _ _ _ n c

/-- *The identity morphism induces the identity* of $`M \boxtimes N`, over a ring of characteristic
two. -/
@[simp]
theorem typeAABoxModuleHom_id [CharP R 2] (N : TypeDStructure dA ι X)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hid : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → (UngradedAInfinityBimoduleHom.id Mm).map i n = 0) :
    N.typeAABoxModuleHom (UngradedAInfinityBimoduleHom.id Mm) h h hid =
      UngradedAInfinityRightModuleHom.id (N.typeAABoxModule Mm h) := by
  refine UngradedAInfinityRightModuleHom.ext (funext fun n => MultilinearMap.ext fun c =>
    LinearMap.ext fun φ => ?_)
  rw [typeAABoxModuleHom_map, typeAABoxMap_def, UngradedAInfinityBimoduleHom.matrix_id]
  rcases n with _ | n
  · rw [UngradedAInfinityBimoduleHom.twistedLeftMap_id_zero,
      UngradedAInfinityRightModuleHom.id_map_zero]
  · simp only [UngradedAInfinityBimoduleHom.twistedLeftMap_id_add_one,
      UngradedAInfinityRightModuleHom.id_map_add_one, zero_apply, LinearMap.zero_apply]

section Comp

variable {M'' : Type*} [AddCommGroup M''] [Module R M'']
  {Mm'' : UngradedAInfinityBimodule dB dA M''}

/-- *The components induced by a composite.* Over a ring of characteristic two, let {lean}`f` and
{lean}`g` be morphisms of type $`AA` bimodules from {lean}`M` to {lean}`M'` and from {lean}`M'` to
{lean}`M''`, and suppose that {lean}`N` is bounded or that, for each number of left inputs, the
components of {lean}`f` and of {lean}`g` vanish from some number of right inputs on. Then the
components of the morphism $`M \boxtimes N \to M'' \boxtimes N` induced by $`g \circ f` are the
composites
$`(g \circ f)_{i+1}(b, \varphi) = \sum_p g_{p+1}(b_1, \ldots, b_p, f_{i-p+1}(b_{p+1}, \ldots, b_i, \varphi))`
of the components induced by {lean}`g` and by {lean}`f`. -/
theorem typeAABoxMap_comp [CharP R 2] (N : TypeDStructure dA ι X)
    (g : UngradedAInfinityBimoduleHom Mm' Mm'') (f : UngradedAInfinityBimoduleHom Mm Mm')
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0) (i : ℕ) (b : Fin i → B)
    (φ : X → M) :
    N.typeAABoxMap (g.comp f) i b φ =
      ∑ p : Fin (i + 1), N.typeAABoxMap g p (fun l => b ⟨l, by omega⟩)
        (N.typeAABoxMap f (i - p) (fun l => b ⟨p + l, by omega⟩) φ) := by
  rw [typeAABoxMap_def, UngradedAInfinityBimoduleHom.matrix_comp]
  exact UngradedAInfinityBimoduleHom.twistedLeftMap_comp (g.matrix X) (f.matrix X)
    (U := {N.coeff, N.coeff.map dA}) (Or.inl rfl)
    (N.exists_ungradedMatrixAct_eq_zero f.map _ (f.matrix_map X) hf)
    (N.exists_ungradedMatrixAct_eq_zero g.map _ (g.matrix_map X) hg) i b φ

/-- *The box tensor product with {lean}`N` preserves composition.* Over a ring of characteristic
two, under the hypotheses of {name}`TauCeti.TypeDStructure.typeAABoxModuleHom` for morphisms
{lean}`f` from {lean}`M` to {lean}`M'` and {lean}`g` from {lean}`M'` to {lean}`M''` of type $`AA`
bimodules (those for their composite follow, by
{name}`TauCeti.UngradedAInfinityBimoduleHom.exists_comp_map_eq_zero`), the morphism
$`M \boxtimes N \to M'' \boxtimes N` of $`A_\infty` modules over $`B^{mop}` induced by $`g \circ f`
is the composite of those induced by {lean}`g` and by {lean}`f`. With
{name}`TauCeti.TypeDStructure.typeAABoxModuleHom_id`, the box tensor product with {lean}`N` is a
functor in the type $`AA` bimodule. -/
theorem typeAABoxModuleHom_comp [CharP R 2] (N : TypeDStructure dA ι X)
    (g : UngradedAInfinityBimoduleHom Mm' Mm'') (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (h'' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm''.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0) :
    N.typeAABoxModuleHom (g.comp f) h h''
        (hf.elim Or.inl fun hf => hg.imp id (g.exists_comp_map_eq_zero f hf)) =
      (N.typeAABoxModuleHom g h' h'' hg).comp (N.typeAABoxModuleHom f h h' hf) := by
  refine UngradedAInfinityRightModuleHom.ext (funext fun n => MultilinearMap.ext fun c =>
    LinearMap.ext fun φ => ?_)
  rw [typeAABoxModuleHom_map, UngradedAInfinityRightModuleHom.comp_map_apply,
    sum_comp_op (N.typeAABoxMap g) _ (N.typeAABoxModuleHom_map g h' h'' hg) (N.typeAABoxMap f) _
      (N.typeAABoxModuleHom_map f h h' hf)]
  exact typeAABoxMap_comp N g f hf hg n _ φ

end Comp

/-- The components of the homotopy of box tensor products induced by a homotopy {lean}`H` of
morphisms of type $`AA` bimodules, on all row vectors $`\varphi : X \to M`:
$`h_{i+1}(b_1, \ldots, b_i, m \otimes x) = \sum_k (h_{i,1,k} \otimes 1)(b_1, \ldots, b_i, m \otimes \delta^k (x))`.
They are the components of the homotopy of matrix bimodules of {lean}`H` twisted on the right by the
coefficient matrix of {lean}`N`. The sums are finite when {lean}`H` or {lean}`N` is bounded
(sufficient, not necessary, conditions); when the family of summands, indexed by $`k`, has infinite
support this is $`0` by the convention of
{name}`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.twistedLeftMap`. -/
noncomputable def typeAABoxHomotopyMap (N : TypeDStructure dA ι X)
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (i : ℕ) : MultilinearMap (RingHom.id R) (fun _ : Fin i => B) ((X → M) →ₗ[R] X → M') :=
  (H.matrix X).twistedLeftMap N.coeff i

theorem typeAABoxHomotopyMap_def (N : TypeDStructure dA ι X)
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (i : ℕ) : N.typeAABoxHomotopyMap H i = (H.matrix X).twistedLeftMap N.coeff i :=
  (rfl)

/-- *The components of the induced homotopy as sums over paths.* When the components
$`h_{i,1,n}(b, \cdot, \delta, \ldots, \delta)` of the homotopy of matrix bimodules vanish for
$`n \ge K`, the {lean}`z`-component of $`h_{i+1}(b, \varphi)` is the sum, over the paths
$`x_0 \to \cdots \to x_n = z` of length $`n < K`, of
$`h_{i,1,n}(b, \varphi x_0, \delta x_0 x_1, \ldots, \delta x_{n-1} x_n)`. -/
theorem typeAABoxHomotopyMap_apply_eq_sum (N : TypeDStructure dA ι X)
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    {i K : ℕ} (hK : ∀ n, K ≤ n → ∀ b : Fin i → B, ((H.matrix X).map i n b fun _ => N.coeff) = 0)
    (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxHomotopyMap H i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        H.map i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  rw [typeAABoxHomotopyMap_def,
    UngradedAInfinityBimoduleHom.Homotopy.twistedLeftMap_apply_eq_sum _ _ hK]
  simp only [Finset.sum_apply, UngradedAInfinityBimoduleHom.Homotopy.matrix_map_apply]

/-- *The components of the induced homotopy for a homotopy bounded on the right, as sums over
paths.* If the components $`h_{i,1,n}` of {lean}`H` vanish for $`n \ge K`, the {lean}`z`-component
of $`h_{i+1}(b, \varphi)` is the sum, over the paths $`x_0 \to \cdots \to x_n = z` of length
$`n < K`, of $`h_{i,1,n}(b, \varphi x_0, \delta x_0 x_1, \ldots, \delta x_{n-1} x_n)`. -/
theorem typeAABoxHomotopyMap_apply_eq_sum_of_map_eq_zero (N : TypeDStructure dA ι X)
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    {i K : ℕ} (hK : ∀ n, K ≤ n → H.map i n = 0) (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxHomotopyMap H i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        H.map i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeAABoxHomotopyMap_apply_eq_sum H (fun n hn b' => by
    rw [UngradedAInfinityBimoduleHom.Homotopy.matrix_map_eq_zero_of_map_eq_zero X H (hK n hn),
      zero_apply, zero_apply]) b φ z

/-- *The components of the induced homotopy for a bounded type $`D` structure, as sums over paths.*
If the iterates $`\delta^n` of {lean}`N` vanish for $`n \ge K`, the {lean}`z`-component of
$`h_{i+1}(b, \varphi)` is the sum, over the paths $`x_0 \to \cdots \to x_n = z` of length $`n < K`,
of $`h_{i,1,n}(b, \varphi x_0, \delta x_0 x_1, \ldots, \delta x_{n-1} x_n)`. -/
theorem typeAABoxHomotopyMap_apply_eq_sum_of_iteratedCoeff_eq_zero (N : TypeDStructure dA ι X)
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    {i K : ℕ} (hK : ∀ n, K ≤ n → ∀ x z, N.iteratedCoeff n x z = 0) (b : Fin i → B) (φ : X → M)
    (z : X) :
    N.typeAABoxHomotopyMap H i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        H.map i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeAABoxHomotopyMap_apply_eq_sum H (fun n hn b' => by
    rw [UngradedAInfinityBimoduleHom.Homotopy.matrix_map, LinearMap.compMultilinearMap_apply]
    exact N.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn) fun _ => Or.inl rfl)
    b φ z

/-- *The homotopy of box tensor products induced by a homotopy of morphisms of type $`AA`
bimodules.* Let {lean}`H` be a homotopy between morphisms {lean}`f` and {lean}`g` of type $`AA`
bimodules from {lean}`M` to {lean}`M'`, and suppose that {lean}`N` is bounded or that, for each
number of left inputs, the operations of {lean}`M` and {lean}`M'` and the components of {lean}`f`,
{lean}`g` and {lean}`H` vanish from some number of right inputs on. Then
$`h_{i+1}(b_1, \ldots, b_i, m \otimes x) = \sum_k (h_{i,1,k} \otimes 1)(b_1, \ldots, b_i, m \otimes \delta^k (x))`,
read over $`B^{mop}`, is a homotopy between the morphisms $`M \boxtimes N \to M' \boxtimes N`
induced by {lean}`f` and {lean}`g`. -/
noncomputable def typeAABoxModuleHomotopy (N : TypeDStructure dA ι X)
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) :
    UngradedAInfinityRightModuleHom.Homotopy (N.typeAABoxModuleHom f h h' hf)
      (N.typeAABoxModuleHom g h h' hg) :=
  (H.matrix X).twistedLeftModuleHomotopy N.coeff N.map_coeff_add_coeff_mul_coeff (Or.inl rfl)
    (Or.inr rfl) (N.exists_matrixAct_eq_zero Mm h) (N.exists_matrixAct_eq_zero Mm' h')
    (N.exists_ungradedMatrixAct_eq_zero f.map _ (f.matrix_map X) hf)
    (N.exists_ungradedMatrixAct_eq_zero g.map _ (g.matrix_map X) hg)
    (N.exists_ungradedMatrixAct_eq_zero H.map _ (H.matrix_map X) hH)

/-- The component $`h_{n+1}(\cdot, c_1, \ldots, c_n)` of the induced homotopy over $`B^{mop}` is the
component $`h_{n+1}(\operatorname{unop}(c_n), \ldots, \operatorname{unop}(c_1), \cdot)` with left
inputs in {lean}`B`. -/
@[simp]
theorem typeAABoxModuleHomotopy_map (N : TypeDStructure dA ι X)
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (N.typeAABoxModuleHomotopy H h h' hf hg hH).map n c =
      N.typeAABoxHomotopyMap H n fun l => unop (c (Fin.rev l)) :=
  (H.matrix X).twistedLeftModuleHomotopy_map (β := N.coeff) _ _ _ _ _ _ _ _ n c

end Hom

end TypeDStructure

end TauCeti
