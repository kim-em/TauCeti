/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.Matrix
public import TauCeti.LowDimTopology.Bordered.TypeD
import scripts.DocRoles

set_option doc.verso true

/-!
# The box tensor product of a type $`A` module with a type $`D` structure

In bordered Heegaard Floer homology, the Floer complex of a closed three-manifold cut along a
surface $`F` into two pieces is homotopy equivalent to the box tensor product $`M \boxtimes N` of a
type $`A` module $`M` over the algebra $`A` of $`F` with a type $`D` structure $`N` over $`A`. A
type $`A` module is an $`A_\infty` right module ({name}`TauCeti.UngradedAInfinityRightModule`) and,
unlike the differential modules of {module}`TauCeti.LowDimTopology.Bordered.TypeD`, may carry higher
operations $`m_{k+1}` for $`k \ge 2`. The box tensor differential is then

$`\partial (m \otimes x) = \sum_k (m_{k+1} \otimes 1) (m \otimes \delta^k (x))`,

where $`\delta^k : N \to A^{\otimes k} \otimes N` is the $`k`-fold iterate of the structure map of
$`N`. In a basis of generators $`X` of $`N` with coefficient matrix $`\delta`, $`\delta^k x` is the
sum over the paths $`x = x_0 \to x_1 \to \cdots \to x_k` of
$`\delta x_0 x_1 \otimes \cdots \otimes \delta x_{k-1} x_k \otimes x_k`, so the box tensor
differential is the twist ({name}`TauCeti.UngradedAInfinityRightModule.twistedDifferential`) of the
module of row vectors over the matrix algebra ({name}`TauCeti.UngradedAInfinityRightModule.matrix`)
by the Maurer–Cartan element $`\delta` ({forward}`TauCeti.TypeDStructure.typeABoxDifferential`).
This differential is defined on all row vectors $`X \to M` and depends on $`N` only through
$`\delta`. In characteristic two it preserves the submodule $`M \otimes N` over the idempotents when
$`M` is strictly unital and the idempotents are cycles.

The sum over $`k` is infinite in general, and the box tensor product is only defined under a
boundedness hypothesis. Two are treated here, over a ring of characteristic two; under either one
the differential squares to zero.

* The module $`M` is bounded: its operations $`m_{k+1}` vanish for $`k \ge K`
  ({forward}`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_act_eq_zero`).
* The type $`D` structure is bounded ({name}`TauCeti.TypeDStructure.IsBounded`): its iterates
  $`\delta^k` ({name}`TauCeti.TypeDStructure.iteratedCoeff`) vanish for $`k \ge K`
  ({forward}`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_isBounded`). The
  derivative of a coefficient is the product of two coefficients, so the terms of the $`A_\infty`
  relations along the paths of $`N` are images of the iterates and vanish with them. This holds in
  particular when the generators carry a height which strictly increases along every nonzero
  coefficient: the paths of nonzero coefficients then have bounded length
  ({name}`TauCeti.TypeDStructure.isBounded_of_lt`,
  {forward}`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_lt`).

Both are cases of a weaker condition, which neither $`M` nor $`N` need satisfy alone: the operations
of the matrix module vanish from some arity on along $`\delta` and $`d \delta`
({forward}`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_matrixAct_eq_zero`).
This happens when the higher operations of $`M` vanish on the particular coefficients of $`N`.

There is also an algebraic square-zero result when $`d \delta = 0`. In this case the structure
equation gives $`\delta \cdot \delta = 0`, so all differential and product insertions in the
relations vanish. The resulting identity for
{forward (full := TauCeti.TypeDStructure.typeABoxDifferential)}`typeABoxDifferential` includes the
case of infinitely many nonzero operations along $`\delta`, where the defining {name}`finsum`
returns zero by convention. It does not assert that the path sum is finite or that an unbounded
pairing computes a Floer invariant.

A finite set of generators alone does not bound the sum: a coefficient $`\delta x x \ne 0` gives
paths of every length. For a differential module, viewed as an $`A_\infty` module with
$`m_{k+1} = 0` for $`k \ge 2`, the differential is the box tensor differential
$`\partial \varphi = \operatorname{dM}(\varphi) + \varphi \cdot \delta` of
{name}`TauCeti.TypeDStructure.boxDifferential`
({forward}`TauCeti.TypeDStructure.typeABoxDifferential_toUngradedAInfinityRightModule`).

*Strictly unital modules.* The type $`A` modules of bordered Floer theory are strictly unital
({name}`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital`): their operations $`m_{k+1}`,
$`k \ge 2`, vanish when an input is an idempotent $`\iota s`. The box tensor product over the
idempotents is then the submodule $`M \otimes N` of row vectors with
$`m_2(\varphi(x), \iota(\operatorname{idem}(x))) = \varphi(x)`
({forward}`TauCeti.TypeDStructure.typeABoxTensor`), the analogue of
{name}`TauCeti.TypeDStructure.boxTensor` for differential modules. When the idempotents are cycles,
the box tensor differential preserves it
({forward}`TauCeti.TypeDStructure.typeABoxDifferential_mem_typeABoxTensor`), giving the restricted
differential {forward}`TauCeti.TypeDStructure.typeABoxTensorDifferential`.

For functoriality and homotopy invariance in the type $`D` structure, see
{module -checked}`TauCeti.LowDimTopology.Bordered.TypeA.Morphism`; for the maps induced by morphisms
of $`A_\infty` modules, see {module -checked}`TauCeti.LowDimTopology.Bordered.TypeA.Hom`.

## Main definitions

* {forward}`TauCeti.TypeDStructure.typeABoxDifferential`: the box tensor differential of an
  $`A_\infty` module with a type $`D` structure, on row vectors.
* {forward}`TauCeti.TypeDStructure.typeABoxTensor`: the box tensor product $`M \otimes N` over the
  idempotents.
* {forward}`TauCeti.TypeDStructure.typeABoxTensorDifferential`: the box tensor differential
  restricted to $`M \otimes N`.

## Main results

* {forward}`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_act_eq_zero` and
  {forward}`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_isBounded`: the
  differential squares to zero when the module, respectively the type $`D` structure, is bounded;
  {forward}`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_lt` is the case of a
  height on the generators, and
  {forward}`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_matrixAct_eq_zero`
  the common generalization.
* {forward}`TauCeti.TypeDStructure.typeABoxDifferential_comp_self_eq_zero_of_map_coeff_eq_zero`:
  the differential squares to zero when the algebra differential kills all coefficients.
* {forward}`TauCeti.TypeDStructure.typeABoxDifferential_apply_eq_sum`: the differential as a finite
  sum over paths of generators; under either boundedness hypothesis, see
  {forward}`TauCeti.TypeDStructure.typeABoxDifferential_apply_eq_sum_of_act_eq_zero` and
  {forward}`TauCeti.TypeDStructure.typeABoxDifferential_apply_eq_sum_of_lt`.
* {forward}`TauCeti.TypeDStructure.typeABoxDifferential_eq_zero_of_forall_act_eq_zero`: the
  differential vanishes when the operations of $`M` vanish along every path of coefficients of $`N`.
* {forward}`TauCeti.TypeDStructure.typeABoxDifferential_apply_eq_sum_lift_iteratedCoeff`: the
  differential is $`\partial (m \otimes x) = \sum_k (m_{k+1} \otimes 1) (m \otimes \delta^k (x))`,
  with the iterates of the structure map. Its variant
  {forward (full := TauCeti.TypeDStructure.typeABoxDifferential_apply_eq_sum_lift_iteratedCoeff_of_iteratedCoeff_eq_zero)}`typeABoxDifferential_apply_eq_sum_lift_iteratedCoeff_of_iteratedCoeff_eq_zero`
  (in the same namespace) assumes the iterates $`\delta^k` vanish for $`k \ge K`.
* {forward}`TauCeti.TypeDStructure.typeABoxDifferential_toUngradedAInfinityRightModule`: for a
  differential module it is the box tensor differential
  {name}`TauCeti.TypeDStructure.boxDifferential`.
* {forward}`TauCeti.TypeDStructure.typeABoxDifferential_mem_typeABoxTensor`: for a strictly unital
  module, the differential preserves $`M \otimes N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 2
  (strictly unital $`A_\infty` modules, boundedness of $`A_\infty` modules and type $`D` structures,
  and the box tensor product, equation (2.29)).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {d : A →ₗ[R] A} {S : Type*} {ι : S → A} {X : Type*} [Fintype X] [DecidableEq X]

/-- The *box tensor differential* of an $`A_\infty` right module {lean}`M` with a type $`D`
structure {lean}`N`, on all row vectors $`\varphi : X \to M`:
$`\partial (m \otimes x) = \sum_k (m_{k+1} \otimes 1) (m \otimes \delta^k (x))`. It is the twist of
the matrix module of {lean}`M` by the coefficient matrix of {lean}`N`. Boundedness of either factor
suffices for the sum to be finite. If infinitely many arities contribute nonzero linear maps, the
sum is $`0` by the convention of {name}`TauCeti.UngradedAInfinityRightModule.twistedDifferential`.
-/
noncomputable def typeABoxDifferential (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) : (X → M) →ₗ[R] X → M :=
  (Mm.matrix X).twistedDifferential N.coeff

theorem typeABoxDifferential_def (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) :
    N.typeABoxDifferential Mm = (Mm.matrix X).twistedDifferential N.coeff :=
  (rfl)

/-- The box differential on rows is unchanged by assigning unit idempotents. -/
@[simp]
theorem typeABoxDifferential_withUnitIdem (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) :
    N.withUnitIdem.typeABoxDifferential Mm = N.typeABoxDifferential Mm := by
  rw [typeABoxDifferential_def, typeABoxDifferential_def, withUnitIdem_coeff]

/-- *The box tensor differential as a sum over paths.* When the operations
$`m_{n+1}(\cdot, \delta, \ldots, \delta)` of the matrix module vanish for $`n \ge K`, the
{lean}`z`-component of $`\partial \varphi` is the sum, over the paths $`x_0 \to \cdots \to x_n = z`
of length $`n < K`, of $`m_{n+1}(\varphi x_0, \delta x_0 x_1, \ldots, \delta x_{n-1} x_n)`. -/
theorem typeABoxDifferential_apply_eq_sum (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) {K : ℕ}
    (hK : ∀ n, K ≤ n → (Mm.matrixAct X n fun _ => N.coeff) = 0) (φ : X → M) (z : X) :
    N.typeABoxDifferential Mm φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then Mm.act n (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  rw [typeABoxDifferential_def, UngradedAInfinityRightModule.twistedDifferential_eq_sum _
    (by simpa only [UngradedAInfinityRightModule.matrix_act] using hK)]
  simp only [LinearMap.sum_apply, Finset.sum_apply, UngradedAInfinityRightModule.matrix_act,
    UngradedAInfinityRightModule.matrixAct_apply]

/-- *The box tensor differential of a bounded module as a sum over paths.* If the operations
$`m_{n+1}` of {lean}`M` vanish for $`n \ge K`, the {lean}`z`-component of $`\partial \varphi` is the
sum, over the paths $`x_0 \to \cdots \to x_n = z` of length $`n < K`, of
$`m_{n+1}(\varphi x_0, \delta x_0 x_1, \ldots, \delta x_{n-1} x_n)`. -/
theorem typeABoxDifferential_apply_eq_sum_of_act_eq_zero (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0)
    (φ : X → M) (z : X) :
    N.typeABoxDifferential Mm φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then Mm.act n (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeABoxDifferential_apply_eq_sum Mm (fun n hn => by
    rw [Mm.matrixAct_eq_zero_of_act_eq_zero X (hK n hn), zero_apply]) φ z

/-- *The box tensor differential with a bounded type $`D` structure as a sum over paths.* If a
height {lean}`h` on the generators strictly increases along every nonzero coefficient of {lean}`N`,
the {lean}`z`-component of $`\partial \varphi` is the sum, over the paths
$`x_0 \to \cdots \to x_n = z` of length $`n` at most the largest height, of
$`m_{n+1}(\varphi x_0, \delta x_0 x_1, \ldots, \delta x_{n-1} x_n)`. -/
theorem typeABoxDifferential_apply_eq_sum_of_lt (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) (h : X → ℕ)
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) (φ : X → M) (z : X) :
    N.typeABoxDifferential Mm φ z = ∑ n ∈ range (univ.sup h + 1), ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then Mm.act n (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeABoxDifferential_apply_eq_sum Mm
    (fun _ hn => Mm.matrixAct_eq_zero_of_lt X h hn fun _ => hh) φ z

/-- *A box tensor differential vanishing along every path.* If the operations of {lean}`M` vanish on
the coefficients $`\delta x_0 x_1, \ldots, \delta x_{n-1} x_n` along every path
$`x_0 \to \cdots \to x_n` of generators of {lean}`N`, the box tensor differential vanishes, whether
or not {lean}`M` or {lean}`N` is bounded. -/
theorem typeABoxDifferential_eq_zero_of_forall_act_eq_zero (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M)
    (h : ∀ n (x : Fin (n + 1) → X), Mm.act n (fun l => N.coeff (x l.castSucc) (x l.succ)) = 0) :
    N.typeABoxDifferential Mm = 0 := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [N.typeABoxDifferential_apply_eq_sum Mm (K := 0) fun n _ => LinearMap.ext fun ψ => funext
    fun y => by simp [UngradedAInfinityRightModule.matrixAct_apply, h]]
  simp

/-- The box differential squares to zero when the algebra differential kills every coefficient of
{lean}`N`. This concerns the raw {name}`finsum`, which is zero for infinite support. -/
theorem typeABoxDifferential_comp_self_eq_zero_of_map_coeff_eq_zero (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) (h : N.coeff.map d = 0) :
    N.typeABoxDifferential Mm ∘ₗ N.typeABoxDifferential Mm = 0 := by
  rw [typeABoxDifferential_def]
  refine LinearMap.ext fun φ => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  exact (Mm.matrix X).twistedDifferential_twistedDifferential_of_d_eq_zero_of_mul_self_eq_zero
    h (N.coeff_mul_coeff_eq_zero_of_map_coeff_eq_zero h) φ

/-- *The box tensor differential squares to zero when the sum is finite along $`\delta` and
$`d \delta`.* If the operations $`m_{n+1}` of the matrix module vanish for $`n \ge K` on every tuple
of copies of the coefficient matrix $`\delta` of {lean}`N` and of its derivative $`d \delta`, then
$`\partial \circ \partial = 0` on the row vectors $`X \to M`, over a ring of characteristic two.
Neither {lean}`M` nor {lean}`N` need be bounded. -/
theorem typeABoxDifferential_typeABoxDifferential_of_matrixAct_eq_zero [CharP R 2]
    (N : TypeDStructure d ι X) (Mm : UngradedAInfinityRightModule d M) {K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ F : Fin n → Matrix X X A,
      (∀ l, F l = N.coeff ∨ F l = N.coeff.map d) → Mm.matrixAct X n F = 0)
    (φ : X → M) : N.typeABoxDifferential Mm (N.typeABoxDifferential Mm φ) = 0 :=
  -- In characteristic two `δ * δ = d δ`, so the relations of the twist only see `δ` and `d δ`.
  (Mm.matrix X).twistedDifferential_twistedDifferential N.map_coeff_add_coeff_mul_coeff
    (U := {N.coeff, N.coeff.map d}) (Or.inl rfl) (Or.inr N.map_coeff_eq_coeff_mul_coeff.symm)
    (K := K) (fun n hn F hF => by
      rw [UngradedAInfinityRightModule.matrix_act]
      exact hK n hn F hF) φ

/-- *The box tensor differential of a bounded module squares to zero.* If the operations $`m_{k+1}`
of {lean}`M` vanish for $`k \ge K`, then $`\partial \circ \partial = 0` on the row vectors
$`X \to M`, over a ring of characteristic two. -/
theorem typeABoxDifferential_typeABoxDifferential_of_act_eq_zero [CharP R 2]
    (N : TypeDStructure d ι X) (Mm : UngradedAInfinityRightModule d M) {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) (φ : X → M) :
    N.typeABoxDifferential Mm (N.typeABoxDifferential Mm φ) = 0 :=
  N.typeABoxDifferential_typeABoxDifferential_of_matrixAct_eq_zero Mm (K := K)
    (fun n hn F _ => by rw [Mm.matrixAct_eq_zero_of_act_eq_zero X (hK n hn), zero_apply]) φ

/-! ### Bounded type $`D` structures -/

/-- Path sums of {lean}`f` along the coefficients of {lean}`N`, with maps {lean}`L` applied,
evaluate {lean}`f` on $`\delta^n`. -/
theorem ungradedMatrixAct_map_coeff_apply {M' : Type*} [AddCommGroup M'] [Module R M']
    (N : TypeDStructure d ι X) {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) (L : Fin n → A →ₗ[R] A)
    (φ : X → M) (z : X) : ungradedMatrixAct X n f (fun l => N.coeff.map (L l)) φ z =
      ∑ x, PiTensorProduct.lift (f.compLinearMap L) (N.iteratedCoeff n x z) (φ x) := by
  rw [ungradedMatrixAct_apply, ← Finset.sum_filter]
  convert (N.sum_lift_iteratedCoeff n (fun x => (LinearMap.applyₗ (φ x)).compMultilinearMap
    (f.compLinearMap L)) z).symm using 2 with x <;> simp

/-- If the iterate $`\delta^n` of {lean}`N` vanishes, so do the path sums of every multilinear map
{lean}`f` on every tuple of copies of the coefficient matrix of {lean}`N` and of its derivative. -/
theorem ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero {M' : Type*} [AddCommGroup M']
    [Module R M'] (N : TypeDStructure d ι X) {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    (hn : ∀ x z, N.iteratedCoeff n x z = 0) {F : Fin n → Matrix X X A}
    (hF : ∀ l, F l = N.coeff ∨ F l = N.coeff.map d) : ungradedMatrixAct X n f F = 0 := by
  classical
  have hL : F = fun l => N.coeff.map ⇑(if F l = N.coeff then LinearMap.id else d) :=
    funext fun l => by split_ifs with h; exacts [h.trans (by simp), (hF l).resolve_left h]
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [hL, ungradedMatrixAct_map_coeff_apply]
  simp [hn]

/-- If the iterate $`\delta^n` of {lean}`N` vanishes, so does the operation $`m_{n+1}` of the matrix
module on every tuple of copies of the coefficient matrix of {lean}`N` and of its derivative. -/
theorem matrixAct_eq_zero_of_iteratedCoeff_eq_zero (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) {n : ℕ} (hn : ∀ x z, N.iteratedCoeff n x z = 0)
    {F : Fin n → Matrix X X A} (hF : ∀ l, F l = N.coeff ∨ F l = N.coeff.map d) :
    Mm.matrixAct X n F = 0 := by
  rw [Mm.matrixAct_def, N.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero _ hn hF]

/-- *Path sums along a bounded type $`D` structure vanish from some arity on*: there is a $`K`
such that the path sums along $`\delta` of every $`f` in $`n \ge K` variables vanish. -/
theorem IsBounded.exists_ungradedMatrixAct_eq_zero {N : TypeDStructure d ι X} (hN : N.IsBounded) :
    ∃ K, ∀ {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ} (f : MultilinearMap (RingHom.id R)
      (fun _ : Fin n => A) (M →ₗ[R] M)), K ≤ n → (ungradedMatrixAct X n f fun _ => N.coeff) = 0 :=
  (N.isBounded_iff.mp hN).imp fun _ hK _ _ _ _ f hn =>
    N.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero f (hK _ hn) fun _ => Or.inl rfl

/-- *The operations of a bounded type $`D` structure vanish along $`\delta` from some arity on*: for
some $`K`, $`m_{n+1}(\cdot, \delta, \ldots, \delta)` of the matrix module of every module vanishes
for $`n \ge K`. -/
theorem IsBounded.exists_matrixAct_eq_zero {N : TypeDStructure d ι X} (hN : N.IsBounded) :
    ∃ K, ∀ {M : Type*} [AddCommGroup M] [Module R M] (Mm : UngradedAInfinityRightModule d M)
      (n : ℕ), K ≤ n → (Mm.matrixAct X n fun _ => N.coeff) = 0 :=
  hN.exists_ungradedMatrixAct_eq_zero.imp fun _ hK _ _ _ Mm _ h => by rw [Mm.matrixAct_def, hK _ h]

/-- *The box tensor differential in terms of the iterates of {lean}`N`.* When the operations
$`m_{n+1}(\cdot, \delta, \ldots, \delta)` of the matrix module vanish for $`n \ge K`, the box tensor
differential is
$`\partial (m \otimes x) = \sum_{n < K} (m_{n+1} \otimes 1) (m \otimes \delta^n (x))`. -/
theorem typeABoxDifferential_apply_eq_sum_lift_iteratedCoeff (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) {K : ℕ}
    (hK : ∀ n, K ≤ n → (Mm.matrixAct X n fun _ => N.coeff) = 0) (φ : X → M) (z : X) :
    N.typeABoxDifferential Mm φ z =
      ∑ n ∈ range K, ∑ x, PiTensorProduct.lift (Mm.act n) (N.iteratedCoeff n x z) (φ x) := by
  rw [typeABoxDifferential_def, UngradedAInfinityRightModule.twistedDifferential_eq_sum _
    (by simpa only [UngradedAInfinityRightModule.matrix_act] using hK)]
  simp only [LinearMap.sum_apply, Finset.sum_apply, UngradedAInfinityRightModule.matrix_act]
  refine Finset.sum_congr rfl fun n _ => ?_
  simpa [UngradedAInfinityRightModule.matrixAct_def, MultilinearMap.compLinearMap_id] using
    N.ungradedMatrixAct_map_coeff_apply (Mm.act n) (fun _ => LinearMap.id) φ z

/-- *The box tensor differential of a bounded type $`D` structure in terms of its iterates.* If
the iterates $`\delta^n` of {lean}`N` vanish for $`n \ge K`, the box tensor differential is
$`\partial (m \otimes x) = \sum_{n < K} (m_{n+1} \otimes 1) (m \otimes \delta^n (x))`. -/
theorem typeABoxDifferential_apply_eq_sum_lift_iteratedCoeff_of_iteratedCoeff_eq_zero
    (N : TypeDStructure d ι X) (Mm : UngradedAInfinityRightModule d M) {K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ x z, N.iteratedCoeff n x z = 0) (φ : X → M) (z : X) :
    N.typeABoxDifferential Mm φ z =
      ∑ n ∈ range K, ∑ x, PiTensorProduct.lift (Mm.act n) (N.iteratedCoeff n x z) (φ x) :=
  N.typeABoxDifferential_apply_eq_sum_lift_iteratedCoeff Mm (fun n hn =>
    N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero Mm (hK n hn) fun _ => Or.inl rfl) φ z

/-- *The box tensor differential with a bounded type $`D` structure squares to zero.* If the
iterates $`\delta^n` of {lean}`N` vanish for all large $`n`, then $`\partial \circ \partial = 0` on
the row vectors $`X \to M`, over a ring of characteristic two, whatever the operations of {lean}`M`.
-/
theorem typeABoxDifferential_typeABoxDifferential_of_isBounded [CharP R 2]
    (N : TypeDStructure d ι X) (Mm : UngradedAInfinityRightModule d M) (hN : N.IsBounded)
    (φ : X → M) : N.typeABoxDifferential Mm (N.typeABoxDifferential Mm φ) = 0 := by
  obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
  exact N.typeABoxDifferential_typeABoxDifferential_of_matrixAct_eq_zero Mm (K := K)
    (fun n hn _ hF => N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero Mm (hK n hn) hF) φ

/-- *The box tensor differential with a bounded type $`D` structure squares to zero.* If a height
{lean}`h` on the generators strictly increases along every nonzero coefficient of {lean}`N`, then
$`\partial \circ \partial = 0` on the row vectors $`X \to M`, over a ring of characteristic two,
whatever the operations of {lean}`M`. -/
theorem typeABoxDifferential_typeABoxDifferential_of_lt [CharP R 2] (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) (h : X → ℕ)
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) (φ : X → M) :
    N.typeABoxDifferential Mm (N.typeABoxDifferential Mm φ) = 0 :=
  N.typeABoxDifferential_typeABoxDifferential_of_isBounded Mm (N.isBounded_of_lt h hh) φ

/-- *The box tensor product with a differential module.* For a differential right module, viewed as
an $`A_\infty` module, the box tensor differential is
$`\partial \varphi = \operatorname{dM}(\varphi) + \varphi \cdot \delta`, the differential
{name}`TauCeti.TypeDStructure.boxDifferential`. -/
theorem typeABoxDifferential_toUngradedAInfinityRightModule [CharP R 2] [Module Aᵐᵒᵖ M]
    [SMulCommClass R Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) (N : TypeDStructure d ι X) :
    N.typeABoxDifferential hM.toUngradedAInfinityRightModule = N.boxDifferential dM := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [typeABoxDifferential_apply_eq_sum_of_act_eq_zero (K := 2) _ _
    fun _ => hM.toUngradedAInfinityRightModule_act_eq_zero_of_two_le]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, boxDifferential_apply,
    Pi.add_apply, IsUngradedDGRightModule.toUngradedAInfinityRightModule_act_zero,
    IsUngradedDGRightModule.toUngradedAInfinityRightModule_act_one]
  rw [← (Equiv.funUnique (Fin 1) X).symm.sum_comp, ← (piFinTwoEquiv fun _ => X).symm.sum_comp,
    Fintype.sum_prod_type]
  simp [continuationMap_apply (R := R) (M := M) N.coeff]

/-! ### Strictly unital modules -/

section StrictUnit

omit [DecidableEq X] in
variable (N : TypeDStructure d ι X) (Mm : UngradedAInfinityRightModule d M) in
/-- The *box tensor product* $`M \boxtimes N = M \otimes N` over the idempotents of a type {lean}`A`
module {lean}`M` with a type $`D` structure {lean}`N`, as the submodule of row vectors
$`\varphi : X \to M`, standing for $`\sum_x \varphi(x) \otimes x`, with
$`m_2(\varphi(x), \iota(\operatorname{idem}(x))) = \varphi(x)`. For a strictly unital module this is
preserved by the box tensor differential
({forward}`TauCeti.TypeDStructure.typeABoxDifferential_mem_typeABoxTensor`) and by the maps induced
by morphisms
({name (scope := "TauCeti.LowDimTopology.Bordered.TypeA.Morphism")}`TauCeti.TypeDStructure.typeABoxMap_mem_typeABoxTensor`);
for a differential module it is {name}`TauCeti.TypeDStructure.boxTensor`
({forward}`TauCeti.TypeDStructure.typeABoxTensor_toUngradedAInfinityRightModule`). -/
def typeABoxTensor : Submodule R (X → M) where
  carrier := {φ | ∀ x, Mm.act 1 (fun _ => ι (N.idem x)) (φ x) = φ x}
  add_mem' {φ ψ} hφ hψ x := by simp [hφ x, hψ x]
  zero_mem' := by simp
  smul_mem' r φ hφ x := by simp [hφ x]

omit [DecidableEq X] in
@[simp]
theorem mem_typeABoxTensor_iff {N : TypeDStructure d ι X} {Mm : UngradedAInfinityRightModule d M}
    {φ : X → M} : φ ∈ N.typeABoxTensor Mm ↔ ∀ x, Mm.act 1 (fun _ => ι (N.idem x)) (φ x) = φ x :=
  Iff.rfl

omit [DecidableEq X] in
/-- For a differential module, viewed as an $`A_\infty` module, the box tensor product over the
idempotents is {name}`TauCeti.TypeDStructure.boxTensor`. -/
theorem typeABoxTensor_toUngradedAInfinityRightModule [CharP R 2] [Module Aᵐᵒᵖ M]
    [SMulCommClass R Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) (N : TypeDStructure d ι X) :
    N.typeABoxTensor hM.toUngradedAInfinityRightModule = N.boxTensor M := by
  ext φ
  simp

variable {N : TypeDStructure d ι X} {Mm : UngradedAInfinityRightModule d M}

/-- $`M \otimes N` is the submodule of row vectors fixed by the operation $`m_2(\cdot, I)` of the
matrix module along the identity morphism $`I`. -/
theorem mem_typeABoxTensor_iff_matrixAct {φ : X → M} :
    φ ∈ N.typeABoxTensor Mm ↔ Mm.matrixAct X 1 (fun _ => N.idMorphism) φ = φ := by
  simp only [mem_typeABoxTensor_iff, funext_iff, idMorphism_def,
    UngradedAInfinityRightModule.matrixAct_one_diagonal_apply]

/-- *The box tensor differential preserves $`M \otimes N`* when {lean}`M` is strictly unital and the
idempotents are cycles, over a ring of characteristic two. -/
theorem typeABoxDifferential_mem_typeABoxTensor [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    (hι : ∀ s, d (ι s) = 0) {φ : X → M} (hφ : φ ∈ N.typeABoxTensor Mm) :
    N.typeABoxDifferential Mm φ ∈ N.typeABoxTensor Mm := fun z => by
  rw [typeABoxDifferential_def]
  exact hMm.act_one_matrix_twistedDifferential_apply X (hι _) (fun y => N.coeff_mul_idem y z)
    (hφ z)

variable (N) in
/-- The box tensor differential restricted to $`M \otimes N`, for a strictly unital module {lean}`M`
whose idempotents are cycles, over a ring of characteristic two. -/
noncomputable def typeABoxTensorDifferential [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    (hι : ∀ s, d (ι s) = 0) : N.typeABoxTensor Mm →ₗ[R] N.typeABoxTensor Mm :=
  (N.typeABoxDifferential Mm).restrict fun _ hφ =>
    typeABoxDifferential_mem_typeABoxTensor hMm hι hφ

@[simp]
theorem coe_typeABoxTensorDifferential_apply [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    (hι : ∀ s, d (ι s) = 0) (φ : N.typeABoxTensor Mm) :
    (N.typeABoxTensorDifferential hMm hι φ : X → M) = N.typeABoxDifferential Mm φ :=
  (rfl)

/-- The box tensor differential vanishes on $`M \otimes N` when it vanishes on all row vectors. -/
theorem typeABoxTensorDifferential_eq_zero_of_typeABoxDifferential_eq_zero [CharP R 2]
    (hMm : Mm.IsStrictlyUnital ι) (hι : ∀ s, d (ι s) = 0) (h : N.typeABoxDifferential Mm = 0) :
    N.typeABoxTensorDifferential hMm hι = 0 :=
  LinearMap.ext fun φ => Subtype.ext (by simp [h])

/-- The box tensor differential squares to zero on $`M \otimes N` when it vanishes on all row
vectors. -/
theorem typeABoxTensorDifferential_comp_self_eq_zero_of_typeABoxDifferential_eq_zero [CharP R 2]
    (hMm : Mm.IsStrictlyUnital ι) (hι : ∀ s, d (ι s) = 0) (h : N.typeABoxDifferential Mm = 0) :
    N.typeABoxTensorDifferential hMm hι ∘ₗ N.typeABoxTensorDifferential hMm hι = 0 := by
  rw [typeABoxTensorDifferential_eq_zero_of_typeABoxDifferential_eq_zero hMm hι h,
    LinearMap.zero_comp]

/-- The box tensor differential of a bounded module squares to zero on $`M \otimes N`. -/
theorem typeABoxTensorDifferential_typeABoxTensorDifferential_of_act_eq_zero [CharP R 2]
    (hMm : Mm.IsStrictlyUnital ι) (hι : ∀ s, d (ι s) = 0) {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) (φ : N.typeABoxTensor Mm) :
    N.typeABoxTensorDifferential hMm hι (N.typeABoxTensorDifferential hMm hι φ) = 0 :=
  Subtype.ext (N.typeABoxDifferential_typeABoxDifferential_of_act_eq_zero Mm hK φ)

/-- The box tensor differential with a bounded type $`D` structure squares to zero on
$`M \otimes N`. -/
theorem typeABoxTensorDifferential_typeABoxTensorDifferential_of_isBounded [CharP R 2]
    (hMm : Mm.IsStrictlyUnital ι) (hι : ∀ s, d (ι s) = 0) (hN : N.IsBounded)
    (φ : N.typeABoxTensor Mm) :
    N.typeABoxTensorDifferential hMm hι (N.typeABoxTensorDifferential hMm hι φ) = 0 :=
  Subtype.ext (N.typeABoxDifferential_typeABoxDifferential_of_isBounded Mm hN φ)

end StrictUnit

end TypeDStructure

end TauCeti
