/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
public import TauCeti.LowDimTopology.Bordered.TypeA.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Multilinear.Family
import TauCeti.RingTheory.Idempotents.Corner.Peirce
import scripts.DocRoles

set_option doc.verso true

/-!
# Type $`DA` bimodules and associativity of the box tensor product

Bordered Heegaard Floer homology attaches to a three-manifold with two parametrized boundary
components a type $`DA` bimodule, and gluing along one boundary component is a box tensor product.
This file sets up type $`DA` bimodules over ungraded differential algebras
({name}`TauCeti.IsUngradedDGAlgebra`) over a ring of characteristic two, their box tensor products
with differential modules on one side and with type $`D` structures on the other, the latter also
over the idempotents, and the associativity
$`(M \boxtimes P) \boxtimes N = M \boxtimes (P \boxtimes N)` relating the two.

A type $`DA` bimodule $`P = {}^B P_A`, of type $`D` over $`(B, \operatorname{dB})` on the left and
of type $`A` over $`(A, \operatorname{dA})` on the right, has operations
$`\delta^1_{n+1} : P \otimes A^{\otimes n} \to B \otimes P` for every $`n \ge 0`. As for type $`D`
structures ({name}`TauCeti.TypeDStructure`), we describe it in a basis of generators $`y : Y`, each
lying in the summand of an idempotent $`\iota_B(\operatorname{idem}(y))` of $`B`:
$`\delta^1_{n+1}(y, a_1, \ldots, a_n) = \sum_{y'} \delta_n(a)(y, y') \otimes y'`, with coefficient
matrices $`\delta_n(a_1, \ldots, a_n)` multilinear in the inputs
({forward}`TauCeti.TypeDAStructure`). The structure relation of length $`n` is

$`\sum_{i + j = n} \delta_i(a_1, \ldots, a_i) \cdot \delta_j(a_{i+1}, \ldots, a_n) + \operatorname{dB}(\delta_n(a))`
$`+ \sum_l \delta_n(a_1, \ldots, \operatorname{dA}(a_l), \ldots, a_n) + \sum_l \delta_{n-1}(a_1, \ldots, a_l a_{l+1}, \ldots, a_n) = 0`,

the matrix form of
$`(\mu_2 \otimes 1) \circ (1 \otimes \delta^1) \circ \delta^1 + (\mu_1 \otimes 1) \circ \delta^1 + \delta^1 \circ (1 \otimes d) + \delta^1 \circ (1 \otimes \mu_2) = 0`,
with no signs over a ring of characteristic two. Only the idempotents of $`B` are recorded in the
structure. The idempotents of $`A` at the generators enter through the predicate
{forward}`TauCeti.TypeDAStructure.IsRightIdemCompatible`, for the box tensor product over the
idempotents below. That box tensor product does not need strict unitality
({forward}`TauCeti.TypeDAStructure.IsStrictlyUnital`: the operations with an idempotent input are
those of a unit), which enters only with the morphisms it induces.

* *The type $`A` module $`M \boxtimes P`.* For a differential right $`B`-module
  $`(M, \operatorname{dM})`, the row vectors $`Y \to M`, standing for $`\sum_y \psi(y) \otimes y`,
  form an $`A_\infty` right module over $`A` ({forward}`TauCeti.TypeDAStructure.boxModule`) with
  $`m_1(\psi) = \operatorname{dM}(\psi) + \psi \cdot \delta_0` and
  $`m_{n+1}(\psi, a) = \psi \cdot \delta_n(a)` for $`n \ge 1`, where $`\psi \cdot F` is
  {name}`TauCeti.continuationMap` applied to $`R`, $`M`, $`F` and $`\psi`. Its $`A_\infty` relations
  are the structure relations of $`P`.
* *The type $`D` structure $`P \boxtimes N`.* For a type $`D` structure $`N` over $`A` with
  generators $`X`, $`P \boxtimes N` is the type $`D` structure over $`B` on the generators
  $`y \otimes x`, written $`(y, x)`, with
  $`\delta^1 (y \otimes x) = \sum_k (\delta^1_{k+1} \otimes 1) (y \otimes \delta^k x)`
  ({forward}`TauCeti.TypeDAStructure.boxTypeD`), where $`\delta^k` is the iterate
  {name}`TauCeti.TypeDStructure.iteratedCoeff`. The sum is finite when $`N` is bounded or the
  operations of $`P` vanish from some arity on.
* *Boundedness of $`P \boxtimes N`.* A finite set of generators does not make $`P \boxtimes N`
  bounded, so its boundedness is a separate statement. If the coefficients of $`N` strictly increase
  a height $`h` and those of $`\delta^1_1` of $`P` strictly increase a height $`g`, then the
  coefficients of $`P \boxtimes N` strictly increase the height $`(c + 1) h(x) + g(y)` on its
  generators $`(y, x)`, with $`c` the largest value of $`g`
  ({forward}`TauCeti.TypeDAStructure.lt_of_boxCoeff_ne_zero`), and $`P \boxtimes N` is bounded
  ({forward}`TauCeti.TypeDAStructure.isBounded_boxTypeD_of_lt`). It can then be paired in turn with
  type $`A` modules and type $`DA` bimodules whose operations do not vanish from any arity on.
* *Associativity.* The box tensor differential of the type $`A` module $`M \boxtimes P` with $`N`
  ({name}`TauCeti.TypeDStructure.typeABoxDifferential`) is the box tensor differential
  $`\partial \varphi = \operatorname{dM}(\varphi) + \varphi \cdot \delta` of $`M` with
  $`P \boxtimes N` ({name}`TauCeti.TypeDStructure.boxDifferential`)
  ({forward}`TauCeti.TypeDAStructure.typeABoxDifferential_boxModule_apply`, and
  {forward}`TauCeti.TypeDAStructure.typeABoxDifferential_boxModule` when $`\operatorname{dB}` is a
  differential, so that $`P \boxtimes N` is a type $`D` structure). This is also how the structure
  equation of $`P \boxtimes N` is proved: for $`M = B`, the row of
  $`\operatorname{dB}(\delta) + \delta \cdot \delta` at a generator $`p` is the square of the box
  tensor differential at $`1 \otimes p`, which vanishes because the box tensor differential of the
  type $`A` module $`B \boxtimes P` with $`N` squares to zero.
* *The box tensor product over the idempotents.* If each generator $`y` of $`P` carries a right
  idempotent $`\iota_A(\operatorname{idemA}(y))` of $`A` for which the operations are right linear
  ({forward}`TauCeti.TypeDAStructure.IsRightIdemCompatible`), and the idempotents of $`A` are
  orthogonal, then $`\delta^1` of $`P \boxtimes N` never leads from a generator $`(y, x)` with
  $`\operatorname{idemA}(y) = \operatorname{idem}(x)` to one with
  $`\operatorname{idemA}(y') \ne \operatorname{idem}(x')`
  ({forward}`TauCeti.TypeDAStructure.boxCoeff_eq_zero_of_isRightIdemCompatible`). The elementary
  tensors of the second kind vanish over the idempotents, so restricting $`P \boxtimes N` to the
  matching generators gives the box tensor product $`P \boxtimes_I N` over the idempotents, a type
  $`D` structure over $`B` ({forward}`TauCeti.TypeDAStructure.boxTensorTypeD`). The same holds for
  the box $`\varphi \boxtimes N` of any family of coefficient matrices from $`Y` to $`Y'` that is
  right linear over the idempotents ({forward}`TauCeti.IsRightIdemCompatibleFamily`,
  {forward}`TauCeti.boxMatrix_eq_zero_of_isRightIdemCompatibleFamily`), such as the coefficients of
  a homomorphism of type $`DA` bimodules.
* *Balancing over the idempotents.* A bimodule is balanced over the idempotents
  ({forward}`TauCeti.TypeDAStructure.IsIdemBalanced`) when its operations see the first input
  through $`\iota_A(\operatorname{idemA}(y)) \cdot a_1` and let an idempotent pass from one input to
  the next, as maps out of $`P \otimes_I A \otimes_I \cdots \otimes_I A` do. For such a bimodule,
  compatible with the right idempotents, the coefficient on $`a_1, \ldots, a_n` is the sum over the
  paths $`\operatorname{idemA}(y) = w_0, \ldots, w_n = \operatorname{idemA}(y')` of idempotents of
  the coefficients on $`\iota_A(w_{i-1}) \cdot a_i \cdot \iota_A(w_i)`
  ({forward}`TauCeti.TypeDAStructure.IsIdemBalanced.sum_coeff_idem_mul_mul_idem`); this is how the
  identity bimodule acts as a right unit, in
  {module -checked}`TauCeti.LowDimTopology.Bordered.TypeDA.Box.Tensor`.

The identity bimodule and its left unit law for type $`D` structures are in
{module -checked}`TauCeti.LowDimTopology.Bordered.TypeDA.Identity`.

The tensor products in $`M \boxtimes P` and $`P \boxtimes N` are taken over $`R` on the generators,
as for the box tensor differential of {module -checked}`TauCeti.LowDimTopology.Bordered.TypeA`; the
elementary tensors $`y \otimes x` whose idempotents do not match are among the generators of
$`P \boxtimes N`, and they vanish in the tensor product over the idempotents, which
$`P \boxtimes_I N` discards. The type $`A` module $`M \boxtimes P` is built here from a differential
module $`M`; for a general $`A_\infty` module $`M` whose operations vanish from some arity on it is
{name (scope := "TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA")}`TauCeti.TypeDAStructure.typeABoxModule`,
in {module -checked}`TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA`, and the associativity
$`(M \boxtimes P) \boxtimes N = M \boxtimes (P \boxtimes N)` for such a module is
{name (scope := "TauCeti.LowDimTopology.Bordered.TypeA.Associativity")}`TauCeti.TypeDAStructure.typeABoxDifferential_typeABoxModule`,
in {module -checked}`TauCeti.LowDimTopology.Bordered.TypeA.Associativity`.

## Main definitions

* {forward}`TauCeti.TypeDAStructure`: a type $`DA` bimodule, given by its generators, their
  idempotents and its coefficient matrices.
* {forward}`TauCeti.TypeDAStructure.boxModule`: the type $`A` module $`M \boxtimes P`.
* {forward}`TauCeti.boxMatrix`: the box tensor product with $`N` of a family of coefficient
  matrices, the sum over $`k` of the family evaluated on the iterates $`\delta^k` of $`N`.
* {forward}`TauCeti.TypeDAStructure.boxCoeff` and {forward}`TauCeti.TypeDAStructure.boxTypeD`: the
  coefficient matrix of $`P \boxtimes N`, and $`P \boxtimes N` as a type $`D` structure.
* {forward}`TauCeti.TypeDAStructure.IsRightIdemCompatible`: the operations of $`P` are right linear
  over idempotents of $`A` attached to its generators.
* {forward}`TauCeti.IsRightIdemCompatibleFamily`: a family of coefficient matrices is right linear
  over idempotents of $`A` attached to its source and target generators.
* {forward}`TauCeti.TypeDAStructure.IsStrictlyUnital`: the operations of $`P` with an idempotent
  input of $`A` are those of a unit.
* {forward}`TauCeti.TypeDAStructure.IsIdemBalanced`: the operations of $`P` are balanced over
  idempotents of $`A` at the first input and between consecutive inputs.
* {forward}`TauCeti.TypeDAStructure.boxTensorTypeD`: the box tensor product $`P \boxtimes_I N` over
  the idempotents.
* {forward}`TauCeti.TypeDAStructure.restrict`: the restriction of a bimodule to generators closed
  under its operations.

## Main results

* {forward}`TauCeti.TypeDAStructure.map_boxCoeff_add_boxCoeff_mul_boxCoeff`: the structure equation
  of $`P \boxtimes N`.
* {forward}`TauCeti.TypeDAStructure.lt_of_boxCoeff_ne_zero`,
  {forward}`TauCeti.TypeDAStructure.isBounded_boxTypeD_of_lt` and
  {forward}`TauCeti.TypeDAStructure.isBounded_boxTensorTypeD_of_lt`: $`P \boxtimes N` and
  $`P \boxtimes_I N` are bounded when $`N` and $`\delta^1_1` of $`P` increase heights.
* {forward}`TauCeti.TypeDAStructure.typeABoxDifferential_boxModule_apply` and
  {forward}`TauCeti.TypeDAStructure.typeABoxDifferential_boxModule`: associativity,
  $`(M \boxtimes P) \boxtimes N = M \boxtimes (P \boxtimes N)`, on row vectors and through the type
  $`D` structure $`P \boxtimes N`.
* {forward}`TauCeti.TypeDAStructure.typeABoxDifferential_boxModule_single`: the box tensor
  differential of $`B \boxtimes P` sends the generator $`1 \otimes p` to the row of $`P \boxtimes N`
  at $`p`.
* {forward}`TauCeti.TypeDAStructure.boxCoeff_eq_add_of_coeff_eq_zero`: for a bimodule whose
  operations vanish from arity three on,
  $`\delta^1(y \otimes x) = \delta^1_1(y) \otimes x + \sum_z \delta^1_2(y, \delta x z) \otimes z`.
* {forward}`TauCeti.boxMatrix_eq_zero_of_isRightIdemCompatibleFamily` and
  {forward}`TauCeti.TypeDAStructure.boxCoeff_eq_zero_of_isRightIdemCompatible`: the box of a
  compatible family, in particular $`\delta^1` of $`P \boxtimes N`, does not lead from a generator
  with matching idempotents to one without.
* {forward}`TauCeti.TypeDAStructure.IsIdemBalanced.sum_coeff_idem_mul_mul_idem`: a balanced bimodule
  reads its inputs between the idempotents of the paths from $`\operatorname{idemA}(y)` to
  $`\operatorname{idemA}(y')`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 2
  (type $`DA` bimodules over $`\mathbb{F}_2`, the identity bimodule, and box tensor products of
  bimodules with modules and type $`D` structures).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (type $`DA` bimodules and the associativity of box tensor products).
-/

public section

open Finset MulOpposite

namespace TauCeti

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-! ### The structure relations -/

section Relations

variable {Y : Type*}
  (coeff : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y B))

/-- The *composite terms* of the type $`DA` structure relation of length {lean}`n`:
$`\sum_{i + j = n} \delta_i(a_1, \ldots, a_i) \cdot \delta_j(a_{i+1}, \ldots, a_n)`, the product of
coefficient matrices. -/
noncomputable def typeDAComp [Fintype Y] (n : ℕ) (a : Fin n → A) : Matrix Y Y B :=
  ∑ k : Fin (n + 1), coeff k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) *
    coeff (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩)

theorem typeDAComp_def [Fintype Y] (n : ℕ) (a : Fin n → A) :
    typeDAComp coeff n a =
      ∑ k : Fin (n + 1), coeff k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) *
        coeff (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) :=
  (rfl)

end Relations

/-! ### Right linearity over idempotents -/

/-- A family {lean}`φ` of coefficient matrices from {lean}`Y` to {lean}`Y'` is *compatible with
right idempotents* {lean}`idemA` on {lean}`Y` and {lean}`idemA'` on {lean}`Y'` when the maps
$`\varphi^1_{k+1}` it stands for are right linear over the idempotents of {lean}`A`: in length zero
the coefficient from $`y` to $`y'` vanishes unless $`y` and $`y'` have the same right idempotent,
and in positive length the coefficient to $`y'` only sees the last input through its summand
$`a_k \cdot \iota_A(\operatorname{idemA}'(y'))`. For the coefficients of a type $`DA` bimodule $`P`,
with $`\operatorname{idemA}' = \operatorname{idemA}`, this is
{forward}`TauCeti.TypeDAStructure.IsRightIdemCompatible`; for homomorphisms and homotopies of type
$`DA` bimodules it is the condition under which they act on box tensor products over the
idempotents. -/
structure IsRightIdemCompatibleFamily {Y Y' : Type*}
    (φ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => A) (Matrix Y Y' B)) {T : Type*}
    (ιA : T → A) (idemA : Y → T) (idemA' : Y' → T) : Prop where
  /-- In length zero, the coefficients preserve the right idempotents. -/
  coeff_zero_eq_zero (a : Fin 0 → A) {y : Y} {y' : Y'} (h : idemA y ≠ idemA' y') :
    φ 0 a y y' = 0
  /-- The coefficient to {lean}`y'` in length $`n + 1` only sees the summand
  $`a_n \cdot \iota_A(\operatorname{idemA}'(y'))` of its last input. -/
  coeff_update_last_mul (n : ℕ) (a : Fin (n + 1) → A) (y : Y) (y' : Y') :
    φ (n + 1) (Function.update a (Fin.last n) (a (Fin.last n) * ιA (idemA' y'))) y y' =
      φ (n + 1) a y y'

namespace IsRightIdemCompatibleFamily

variable {Y Y' : Type*}
  {φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)} {T : Type*}
  {ιA : T → A} {idemA : Y → T} {idemA' : Y' → T}

/-- The first condition of {name}`TauCeti.IsRightIdemCompatibleFamily`, for a length that is $`0`
only propositionally. -/
theorem coeff_eq_zero_of_eq_zero (hφ : IsRightIdemCompatibleFamily φ ιA idemA idemA') {j : ℕ}
    (hj : j = 0) (b : Fin j → A) {y : Y} {y' : Y'} (h : idemA y ≠ idemA' y') : φ j b y y' = 0 := by
  subst hj
  exact hφ.coeff_zero_eq_zero b h

/-- The second condition of {name}`TauCeti.IsRightIdemCompatibleFamily`, for a positive length
{lean}`j` and the input at the index $`j - 1`. -/
theorem coeff_update_mul_of_eq (hφ : IsRightIdemCompatibleFamily φ ιA idemA idemA') {j : ℕ}
    (b : Fin j → A) (i : Fin j) (hi : (i : ℕ) + 1 = j) (y : Y) (y' : Y') :
    φ j (Function.update b i (b i * ιA (idemA' y'))) y y' = φ j b y y' := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨i, hi.symm⟩
  obtain rfl : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
  exact hφ.coeff_update_last_mul m b y y'

end IsRightIdemCompatibleFamily

/-! ### Box tensor products of coefficient families -/

section BoxMatrix

variable {dA : A →ₗ[R] A} {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  {Y Y' : Type*} (φ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => A) (Matrix Y Y' B))
  (N : TypeDStructure dA ιA X)

/-- The *box tensor product of a family of coefficient matrices with a type $`D` structure*
{lean}`N` over {lean}`A`. For matrices $`\varphi_k(a_1, \ldots, a_k)` from {lean}`Y` to {lean}`Y'`,
multilinear in the inputs and standing for maps
$`\varphi^1_{k+1} : Y \otimes A^{\otimes k} \to B \otimes Y'`, it is the matrix of
$`y \otimes x \mapsto \sum_k (\varphi^1_{k+1} \otimes 1)(y \otimes \delta^k x)` on the generators
$`y \otimes x`, written $`(y, x)`: the coefficient from $`(y, x)` to $`(y', x')` is the sum over
$`k` of the coefficient $`y \to y'` of $`\varphi_k` evaluated on the iterate $`\delta^k` of
{lean}`N` from $`x` to $`x'`. The sum is finite when {lean}`N` is bounded or {lean}`φ` vanishes from
some arity on; otherwise this {name}`finsum` is $`0` by convention. For the coefficients of a type
$`DA` bimodule $`P` it is the coefficient matrix of $`P \boxtimes N`
({forward}`TauCeti.TypeDAStructure.boxCoeff`). -/
noncomputable def boxMatrix : Matrix (Y × X) (Y' × X) B :=
  fun p q => ∑ᶠ k, PiTensorProduct.lift (φ k) (N.iteratedCoeff k p.2 q.2) p.1 q.1

theorem boxMatrix_apply (p : Y × X) (q : Y' × X) :
    boxMatrix φ N p q = ∑ᶠ k, PiTensorProduct.lift (φ k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 :=
  (rfl)

/-- The terms of {lean}`boxMatrix φ N` vanish from some length on when {lean}`N` is bounded or
{lean}`φ` vanishes from some arity on: some $`K` makes $`\varphi_k` vanish on the iterates
$`\delta^k` of {lean}`N` for all $`k \ge K`. -/
theorem exists_forall_lift_iteratedCoeff_eq_zero (hφ : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → φ k = 0) :
    ∃ K, ∀ k, K ≤ k → ∀ x x', PiTensorProduct.lift (φ k) (N.iteratedCoeff k x x') = 0 := by
  rcases hφ with hN | ⟨K, hK⟩
  · obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
    exact ⟨K, fun k hk x x' => by rw [hK k hk, map_zero]⟩
  · exact ⟨K, fun k hk x x' => by rw [hK k hk, map_zero, LinearMap.zero_apply]⟩

/-- *The box of a family as a finite sum.* When the terms of length at least {lean}`K` vanish, the
entries of {lean}`boxMatrix φ N` are the sums over the lengths $`k < K`. -/
theorem boxMatrix_eq_sum {K : ℕ}
    (hK : ∀ k, K ≤ k → ∀ x x', PiTensorProduct.lift (φ k) (N.iteratedCoeff k x x') = 0)
    (p : Y × X) (q : Y' × X) :
    boxMatrix φ N p q =
      ∑ k ∈ range K, PiTensorProduct.lift (φ k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 := by
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  rw [Function.mem_support] at hk
  simp only [coe_range, Set.mem_Iio]
  by_contra hlt
  exact hk (by simp only [hK k (not_lt.mp hlt), Matrix.zero_apply])

/-- The terms of {lean}`boxMatrix φ N` vanish from some length on when {lean}`N` is bounded or
{lean}`φ` vanishes from some arity on. -/
private theorem finite_support_boxMatrix (hφ : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → φ k = 0)
    (p : Y × X) (q : Y' × X) :
    (Function.support fun k =>
      PiTensorProduct.lift (φ k) (N.iteratedCoeff k p.2 q.2) p.1 q.1).Finite := by
  obtain ⟨K, hK⟩ := exists_forall_lift_iteratedCoeff_eq_zero φ N hφ
  refine (Set.finite_Iio K).subset fun k hk => ?_
  by_contra hlt
  exact hk (by simp only [hK k (not_lt.mp hlt), Matrix.zero_apply])

/-- Boxing with {lean}`N` is additive in the family, when {lean}`N` is bounded or both families
vanish from some arity on. -/
theorem boxMatrix_add
    (ψ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => A) (Matrix Y Y' B))
    (hφ : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → φ k = 0)
    (hψ : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → ψ k = 0) :
    boxMatrix (fun k => φ k + ψ k) N = boxMatrix φ N + boxMatrix ψ N := by
  ext p q
  simp only [boxMatrix_apply, map_add, LinearMap.add_apply, Matrix.add_apply]
  exact finsum_add_distrib (finite_support_boxMatrix φ N hφ p q)
    (finite_support_boxMatrix ψ N hψ p q)

/-- Entries of boxes of two families agree when the entries of the families do: if the entry of
{lean}`φ` from {lean}`e i` to {lean}`e' j` is that of {lean}`ψ` from {lean}`i` to {lean}`j`, then so
is the entry of $`\varphi \boxtimes N` from {lean}`(e i, x)` to {lean}`(e' j, x')`. -/
theorem boxMatrix_apply_congr {Z Z' : Type*}
    (ψ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => A) (Matrix Z Z' B))
    (e : Z → Y) (e' : Z' → Y') (h : ∀ k a i j, φ k a (e i) (e' j) = ψ k a i j) (i : Z) (j : Z')
    (x x' : X) : boxMatrix φ N (e i, x) (e' j, x') = boxMatrix ψ N (i, x) (j, x') := by
  refine finsum_congr fun k => ?_
  generalize N.iteratedCoeff k x x' = t
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r a => simp only [map_smul, PiTensorProduct.lift.tprod, Matrix.smul_apply, h]
  | add t t' ht ht' => simp only [map_add, Matrix.add_apply, ht, ht']

/-- If the coefficients of {lean}`φ` from $`y` lie in the summand of $`\iota y` on the left, so do
those of $`\varphi \boxtimes N` from $`(y, x)`. -/
theorem idem_mul_boxMatrix {ι : Y → B} (h : ∀ k a y y', ι y * φ k a y y' = φ k a y y')
    (p : Y × X) (q : Y' × X) : ι p.1 * boxMatrix φ N p q = boxMatrix φ N p q := by
  refine mul_finsum_of_forall fun k => ?_
  generalize N.iteratedCoeff k p.2 q.2 = t
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    simp only [map_smul, PiTensorProduct.lift.tprod, Matrix.smul_apply, mul_smul_comm, h]
  | add t t' ht ht' => simp only [map_add, Matrix.add_apply, mul_add, ht, ht']

/-- If the coefficients of {lean}`φ` to $`y'` lie in the summand of $`\iota' y'` on the right, so do
those of $`\varphi \boxtimes N` to $`(y', x')`. -/
theorem boxMatrix_mul_idem {ι' : Y' → B} (h : ∀ k a y y', φ k a y y' * ι' y' = φ k a y y')
    (p : Y × X) (q : Y' × X) : boxMatrix φ N p q * ι' q.1 = boxMatrix φ N p q := by
  refine finsum_mul_of_forall fun k => ?_
  generalize N.iteratedCoeff k p.2 q.2 = t
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    simp only [map_smul, PiTensorProduct.lift.tprod, Matrix.smul_apply, smul_mul_assoc, h]
  | add t t' ht ht' => simp only [map_add, Matrix.add_apply, add_mul, ht, ht']

/-- *The box of a compatible family does not leave the generators with matching idempotents.* If
{lean}`φ` is compatible with right idempotents {lean}`idemA` and {lean}`idemA'` and the idempotents
of {lean}`A` are orthogonal, the coefficient of $`\varphi \boxtimes N` from a generator $`(y, x)`
with $`\operatorname{idemA}(y) = \operatorname{idem}(x)` to a generator $`(y', x')` with
$`\operatorname{idemA}'(y') \ne \operatorname{idem}(x')` vanishes. -/
theorem boxMatrix_eq_zero_of_isRightIdemCompatibleFamily {idemA : Y → T} {idemA' : Y' → T}
    (hφ : IsRightIdemCompatibleFamily φ ιA idemA idemA') (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    {p : Y × X} {q : Y' × X} (hp : idemA p.1 = N.idem p.2) (hq : idemA' q.1 ≠ N.idem q.2) :
    boxMatrix φ N p q = 0 := by
  rw [boxMatrix_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  cases k with
  | zero =>
    -- `δ⁰` is the identity, and `φ₀` preserves right idempotents.
    rw [N.iteratedCoeff_zero]
    split_ifs with hx
    · rw [PiTensorProduct.lift.tprod]
      exact hφ.coeff_zero_eq_zero _ fun h' => hq (h'.symm.trans (hp.trans (congrArg N.idem hx)))
    · rw [map_zero, Matrix.zero_apply]
  | succ n =>
    -- The last coefficient of each path ends at `x'`, so it lies in `A * ιA (idem x')`, which
    -- `ιA (idemA' y')` annihilates on the right.
    rw [N.lift_iteratedCoeff, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_filter] at hr
    rw [← hφ.coeff_update_last_mul, MultilinearMap.map_coord_zero _ (Fin.last n),
      Matrix.zero_apply]
    simp only [Function.update_self, Fin.succ_last, hr.2.2]
    rw [← N.coeff_mul_idem, mul_assoc, hιA _ _ (Ne.symm hq), mul_zero]

end BoxMatrix

variable (dA : A →ₗ[R] A) (dB : B →ₗ[R] B) {S : Type*} (ιB : S → B) (Y : Type*) [Fintype Y]

/-- A *type $`DA` bimodule* $`{}^B P_A`, of type $`D` over the differential algebra {lean}`(B, dB)`
with idempotents {lean}`ιB` and of type {lean}`A` over the differential algebra {lean}`(A, dA)`, in
a basis of generators {lean}`Y`. Each generator $`y` lies in the summand of the idempotent
$`\iota_B(\operatorname{idem}(y))`, and the operation
$`\delta^1_{n+1}(y, a_1, \ldots, a_n) = \sum_{y'} \operatorname{coeff}(n, a, y, y') \otimes y'` has
coefficient matrix {forward}`TauCeti.TypeDAStructure.coeff` applied to $`n` and $`a`, multilinear in
$`a`. The structure relations say that the composite terms {name}`TauCeti.typeDAComp`, the entrywise
differential {lean}`dB` of {forward}`TauCeti.TypeDAStructure.coeff` applied to $`n` and $`a`, the
differential terms {name}`TauCeti.ungradedStasheffDiff` and the product terms
{name}`TauCeti.ungradedStasheffMul` sum to zero; over a ring of characteristic two they need no
signs. -/
@[ext]
structure TypeDAStructure where
  /-- The idempotent of {lean}`B` of each generator. -/
  idem : Y → S
  /-- The coefficient matrices:
  $`\delta^1_{n+1}(y, a_1, \ldots, a_n) = \sum_{y'} \operatorname{coeff}(n, a, y, y') \otimes y'`.
-/
  coeff : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y B)
  /-- The coefficients from {lean}`y` lie in the summand of the idempotent of {lean}`y` on the left.
-/
  idem_mul_coeff (n : ℕ) (a : Fin n → A) (y y' : Y) : ιB (idem y) * coeff n a y y' = coeff n a y y'
  /-- The coefficients to {lean}`y'` lie in the summand of the idempotent of {lean}`y'` on the
  right. -/
  coeff_mul_idem (n : ℕ) (a : Fin n → A) (y y' : Y) :
    coeff n a y y' * ιB (idem y') = coeff n a y y'
  /-- The type $`DA` structure relation of length {lean}`n`. -/
  stasheff (n : ℕ) (a : Fin n → A) :
    typeDAComp coeff n a + (coeff n a).map dB + ungradedStasheffDiff coeff dA n a +
      ungradedStasheffMul coeff n a = 0

namespace TypeDAStructure

variable {dA dB ιB Y}

/-- A coefficient matrix of {lean}`P` only depends on the length and the entries of its tuple of
inputs. -/
theorem coeff_congr (P : TypeDAStructure dA dB ιB Y) {m n : ℕ} (h : m = n) {b : Fin m → A}
    {a : Fin n → A} (hab : ∀ l, b l = a (Fin.cast h l)) : P.coeff m b = P.coeff n a := by
  subst h
  exact congrArg _ (funext hab)

/-! ### Restriction to generators closed under the operations -/

section Restrict

variable (P : TypeDAStructure dA dB ιB Y) (p : Y → Prop) [DecidablePred p]

/-- The *restriction* of a type $`DA` bimodule {lean}`P` to the generators satisfying {lean}`p`,
when no operation of {lean}`P` leads from a generator satisfying {lean}`p` to one that does not: the
generators {lean}`{y // p y}` span a type $`DA` bimodule with the idempotents and the coefficients
of {lean}`P`. The structure relations survive because the matrix products of the composite terms
from such a generator to another only pass through generators satisfying {lean}`p`. This is the type
$`DA` counterpart of {name}`TauCeti.TypeDStructure.restrict`. -/
def restrict (hp : ∀ n a y y', p y → ¬p y' → P.coeff n a y y' = 0) :
    TypeDAStructure dA dB ιB {y // p y} where
  idem y := P.idem y
  coeff n := (Matrix.submatrixLinearMap R Subtype.val Subtype.val).compMultilinearMap (P.coeff n)
  idem_mul_coeff n a y y' := by
    simpa only [LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
      Matrix.submatrix_apply] using P.idem_mul_coeff n a y y'
  coeff_mul_idem n a y y' := by
    simpa only [LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
      Matrix.submatrix_apply] using P.coeff_mul_idem n a y y'
  stasheff n a := by
    ext y y'
    have h := congrFun (congrFun (P.stasheff n a) y) y'
    -- The composite terms through generators not satisfying `p` vanish.
    have hcomp : typeDAComp (fun k => (Matrix.submatrixLinearMap R
        (Subtype.val : {y // p y} → Y) Subtype.val).compMultilinearMap (P.coeff k)) n a y y' =
        typeDAComp P.coeff n a y y' := by
      simp only [typeDAComp_def, Matrix.sum_apply, LinearMap.compMultilinearMap_apply,
        Matrix.submatrixLinearMap_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Matrix.submatrix_val_mul_of_forall _ _ _ fun i j hi hj => hp _ _ i j hi hj,
        Matrix.submatrix_apply]
    simpa only [Matrix.add_apply, Matrix.zero_apply, Matrix.map_apply, hcomp,
      ungradedStasheffMul_compMultilinearMap, ungradedStasheffDiff_def, Matrix.sum_apply,
      LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
      Matrix.submatrix_apply] using h

variable {p} {hp : ∀ n a y y', p y → ¬p y' → P.coeff n a y y' = 0}

@[simp]
theorem restrict_idem (y : {y // p y}) : (P.restrict p hp).idem y = P.idem y :=
  (rfl)

@[simp]
theorem restrict_coeff (n : ℕ) (a : Fin n → A) (y y' : {y // p y}) :
    (P.restrict p hp).coeff n a y y' = P.coeff n a y y' := by
  simp only [restrict, LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
    Matrix.submatrix_apply]

/-- The coefficient matrices of a restriction are submatrices of those of the bimodule. -/
theorem restrict_coeff_eq_submatrix (n : ℕ) (a : Fin n → A) :
    (P.restrict p hp).coeff n a = (P.coeff n a).submatrix Subtype.val Subtype.val := by
  ext y y'
  rw [restrict_coeff, Matrix.submatrix_apply]

end Restrict

/-! ### The type $`A` module $`M \boxtimes P` -/

section BoxModule

variable {M : Type*} [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M] [SMulCommClass R Bᵐᵒᵖ M]
  [IsScalarTower R Bᵐᵒᵖ M]

/-- The differential part of the operations of $`M \boxtimes P`: $`m_1` contributes {lean}`dM` on
each entry. -/
private noncomputable def diffAct (dM : M →ₗ[R] M) :
    (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) ((Y → M) →ₗ[R] Y → M)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) _ (dM.compLeft Y)
  | _ + 1 => 0

omit [Fintype Y] in
private theorem diffAct_apply (dM : M →ₗ[R] M) (n : ℕ) (a : Fin n → A) (ψ : Y → M) :
    diffAct (Y := Y) dM n a ψ = if n = 0 then fun y => dM (ψ y) else 0 := by
  cases n <;> rfl

omit [Fintype Y] in
private theorem diffAct_succ (dM : M →ₗ[R] M) (n : ℕ) : diffAct (A := A) (Y := Y) dM (n + 1) = 0 :=
  MultilinearMap.ext fun a => LinearMap.ext fun ψ => by
    rw [diffAct_apply, ite_eq_right n.succ_ne_zero, zero_apply, LinearMap.zero_apply]

variable (P : TypeDAStructure dA dB ιB Y)

/-- The operations of $`M \boxtimes P`. -/
private noncomputable def boxAct (dM : M →ₗ[R] M) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) ((Y → M) →ₗ[R] Y → M) :=
  diffAct dM n + (continuationMapₗ R M Y Y).compMultilinearMap (P.coeff n)

private theorem boxAct_apply (dM : M →ₗ[R] M) (n : ℕ) (a : Fin n → A) (ψ : Y → M) :
    P.boxAct dM n a ψ =
      (if n = 0 then fun y => dM (ψ y) else 0) + continuationMap R M (P.coeff n a) ψ := by
  rw [boxAct, add_apply, LinearMap.add_apply, diffAct_apply, LinearMap.compMultilinearMap_apply,
    continuationMapₗ_apply]

/-- The operation $`m_{n+1}` of $`M \boxtimes P`, $`n \ge 1`, is right multiplication by
$`\delta_n`. -/
private theorem boxAct_apply_of_ne_zero (dM : M →ₗ[R] M) {n : ℕ} (hn : n ≠ 0) (a : Fin n → A)
    (ψ : Y → M) : P.boxAct dM n a ψ = continuationMap R M (P.coeff n a) ψ := by
  rw [boxAct_apply, ite_eq_right hn, zero_add]

/-- The composite terms of the $`A_\infty` relations of $`M \boxtimes P`: the composites of the
products with $`\delta_i` and $`\delta_j` give the composite terms of the type $`DA` relation, the
differential of {lean}`M` after $`m_{n+1}` gives
$`\operatorname{dM}(\psi) \cdot \delta_n + \psi \cdot \operatorname{dB}(\delta_n)` by the Leibniz
rule, and the differential before $`m_{n+1}` gives $`\operatorname{dM}(\psi) \cdot \delta_n` once
more. -/
private theorem ungradedStasheffComp_boxAct {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule dB dM)
    (n : ℕ) (a : Fin n → A) (φ : Y → M) :
    ungradedStasheffComp (P.boxAct dM) n a φ =
      continuationMap R M (typeDAComp P.coeff n a) φ +
        continuationMap R M ((P.coeff n a).map dB) φ +
        (continuationMap R M (P.coeff n a) (fun y => dM (φ y)) +
          continuationMap R M (P.coeff n a) (fun y => dM (φ y))) := by
  -- The composite of `m_{k+1}` followed by `m_{n-k+1}`, split into its three parts.
  have hterm (k : ℕ) (b : Fin k → A) (c : Fin (n - k) → A) :
      P.boxAct dM (n - k) c (P.boxAct dM k b φ) =
        (if n - k = 0 then fun y => dM (P.boxAct dM k b φ y) else 0) +
        (continuationMap R M (P.coeff (n - k) c) (if k = 0 then fun y => dM (φ y) else 0) +
          continuationMap R M (P.coeff k b * P.coeff (n - k) c) φ) := by
    rw [boxAct_apply P dM (n - k)]
    congr 1
    rw [boxAct_apply P dM k, map_add, continuationMap_matMul, LinearMap.comp_apply]
  -- Only the last composite has `m₁` outside.
  have hlast : ∑ k : Fin (n + 1), (if n - (k : ℕ) = 0 then
        fun y => dM (P.boxAct dM k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) φ y) else 0) =
      fun y => dM (P.boxAct dM n a φ y) := by
    rw [Finset.sum_eq_single (Fin.last n) (fun k _ hk => ite_eq_right (by
      have := Fin.val_lt_last hk; omega)) (by simp),
      ite_eq_left (by simp), boxAct_apply, boxAct_apply,
      multilinearFamily_congr P.coeff (Fin.val_last n), Fin.val_last]
    exact fun l => congrArg a (Fin.ext (by simp))
  -- Only the first composite has `m₁` inside.
  have hfirst : ∑ k : Fin (n + 1),
      continuationMap R M (P.coeff (n - k) fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩)
        (if (k : ℕ) = 0 then fun y => dM (φ y) else 0) =
      continuationMap R M (P.coeff n a) (fun y => dM (φ y)) := by
    rw [Finset.sum_eq_single 0 (fun k _ hk => by
      rw [ite_eq_right (Fin.val_ne_zero_iff.mpr hk), map_zero]) (by simp),
      ite_eq_left (Fin.val_zero _), multilinearFamily_congr P.coeff (n := n) (by simp)]
    exact fun l => congrArg a (Fin.ext (by rw [Fin.val_cast]; simp))
  -- The Leibniz rule for `dM (ψ ⬝ δₙ)`.
  have hdM : (fun y => dM (P.boxAct dM n a φ y)) =
      continuationMap R M (P.coeff n a) (fun y => dM (φ y)) +
        continuationMap R M ((P.coeff n a).map dB) φ := by
    funext y
    rw [boxAct_apply, Pi.add_apply, map_add, hM.map_continuationMap, Pi.add_apply]
    split_ifs
    · rw [hM.map_map, zero_add]
    · rw [Pi.zero_apply, map_zero, zero_add]
  rw [ungradedStasheffComp_def, Finset.sum_congr rfl fun (k : Fin (n + 1)) _ => hterm k _ _,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hlast, hfirst, hdM, typeDAComp_def,
    continuationMap_sum, LinearMap.sum_apply]
  abel

variable [CharP R 2]

/-- *The box tensor product $`M \boxtimes P` of a differential module with a type $`DA` bimodule.*
For a differential right {lean}`B`-module {lean}`(M, dM)` and a type $`DA` bimodule $`P = {}^B P_A`,
the row vectors $`Y \to M`, standing for $`\sum_y \psi(y) \otimes y`, form an $`A_\infty` right
module over {lean}`A` with operations $`m_1(\psi) = \operatorname{dM}(\psi) + \psi \cdot \delta_0`
and $`m_{n+1}(\psi, a_1, \ldots, a_n) = \psi \cdot \delta_n(a_1, \ldots, a_n)` for $`n \ge 1`, over
a ring of characteristic two. -/
noncomputable def boxModule {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule dB dM) :
    UngradedAInfinityRightModule dA (Y → M) where
  act := P.boxAct dM
  stasheff n a φ := by
    -- The `A∞` relations are the type `DA` structure relations, multiplied on the left by `φ`:
    -- the two terms `dM φ ⬝ δₙ` from `m₁` acting before and after `m_{n+1}` cancel, and the
    -- Leibniz rule turns `dM (φ ⬝ δₙ)` into the differential term `φ ⬝ dB δₙ`.
    have hcomp := P.ungradedStasheffComp_boxAct hM n a φ
    have hdiff : ungradedStasheffDiff (P.boxAct dM) dA n a φ =
        continuationMap R M (ungradedStasheffDiff P.coeff dA n a : Matrix Y Y B) φ := by
      rw [ungradedStasheffDiff_apply, ungradedStasheffDiff_def, continuationMap_sum,
        LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun l _ => P.boxAct_apply_of_ne_zero dM l.pos.ne' _ _
    have hmul : ungradedStasheffMul (P.boxAct dM) n a φ =
        continuationMap R M (ungradedStasheffMul P.coeff n a : Matrix Y Y B) φ := by
      cases n with
      | zero => simp
      | succ n =>
        rw [ungradedStasheffMul_succ_apply, ungradedStasheffMul_succ, continuationMap_sum,
          LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun l _ => P.boxAct_apply_of_ne_zero dM l.pos.ne' _ _
    rw [hcomp, hdiff, hmul, add_self_eq_zero_of_charTwo R, add_zero]
    calc _ = continuationMap R M (typeDAComp P.coeff n a + (P.coeff n a).map dB +
          ungradedStasheffDiff P.coeff dA n a + ungradedStasheffMul P.coeff n a) φ := by
          simp only [continuationMap_add, LinearMap.add_apply]
      _ = 0 := by rw [P.stasheff, continuationMap_zero, LinearMap.zero_apply]

end BoxModule

/-! ### The type $`D` structure $`P \boxtimes N` -/

section BoxTypeD

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (P : TypeDAStructure dA dB ιB Y) (N : TypeDStructure dA ιA X)

/-- The *coefficient matrix of the box tensor product* $`P \boxtimes N` of a type $`DA` bimodule
with a type $`D` structure, on the generators $`y \otimes x` written $`(y, x)`:
$`\delta^1 (y \otimes x) = \sum_k (\delta^1_{k+1} \otimes 1) (y \otimes \delta^k x)`, so the
coefficient from $`(y, x)` to $`(y', x')` is the sum over $`k` of the coefficient $`y \to y'` of
$`\delta^1_{k+1}` evaluated on the iterate $`\delta^k` from $`x` to $`x'`. It is the box
{name}`TauCeti.boxMatrix` of the coefficient family of {lean}`P` with {lean}`N`. The sum is finite
when {lean}`N` is bounded or the operations of {lean}`P` vanish from some arity on; otherwise this
{name}`finsum` is $`0` by convention. -/
noncomputable def boxCoeff : Matrix (Y × X) (Y × X) B :=
  boxMatrix P.coeff N

theorem boxCoeff_apply (p q : Y × X) :
    P.boxCoeff N p q = ∑ᶠ k, PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 :=
  (rfl)

theorem boxCoeff_eq_boxMatrix : P.boxCoeff N = boxMatrix P.coeff N :=
  (rfl)

/-- When the terms of length at least {lean}`K` vanish, the coefficients of $`P \boxtimes N` are the
sums over the lengths $`k < K`. -/
theorem boxCoeff_eq_sum {K : ℕ}
    (hK : ∀ k, K ≤ k → ∀ x x', PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k x x') = 0)
    (p q : Y × X) :
    P.boxCoeff N p q =
      ∑ k ∈ range K, PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 :=
  boxMatrix_eq_sum P.coeff N hK p q

theorem idem_mul_boxCoeff (p q : Y × X) : ιB (P.idem p.1) * P.boxCoeff N p q = P.boxCoeff N p q :=
  idem_mul_boxMatrix P.coeff N (ι := fun y => ιB (P.idem y)) P.idem_mul_coeff p q

theorem boxCoeff_mul_idem (p q : Y × X) : P.boxCoeff N p q * ιB (P.idem q.1) = P.boxCoeff N p q :=
  boxMatrix_mul_idem P.coeff N (ι' := fun y => ιB (P.idem y)) P.coeff_mul_idem p q

/-- *The coefficients of $`P \boxtimes N` for a differential bimodule.* If $`\delta^1_{k+1}`
vanishes for $`k \ge 2`, the coefficient from $`(y, x)` to $`(y', z)` is the $`(y, y')` entry of
$`\delta_0` if $`x = z`, plus that of $`\delta_1(\delta x z)`:
$`\delta^1(y \otimes x) = \delta^1_1(y) \otimes x + \sum_z \delta^1_2(y, \delta x z) \otimes z`. -/
theorem boxCoeff_eq_add_of_coeff_eq_zero (hP : ∀ k, 2 ≤ k → P.coeff k = 0) (y y' : Y) (x z : X) :
    P.boxCoeff N (y, x) (y', z) =
      (if x = z then P.coeff 0 ![] y y' else 0) + P.coeff 1 ![N.coeff x z] y y' := by
  have hK : ∀ k, 2 ≤ k → ∀ x x', PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k x x') = 0 :=
    fun k hk _ _ => by rw [hP k hk, map_zero, LinearMap.zero_apply]
  have hvec : (fun _ : Fin 1 => N.coeff x z) = ![N.coeff x z] :=
    funext fun l => by rw [Fin.fin_one_eq_zero l, Matrix.cons_val_zero]
  rw [P.boxCoeff_eq_sum N hK]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, N.iteratedCoeff_zero,
    N.iteratedCoeff_one, PiTensorProduct.lift.tprod, hvec, apply_ite, Matrix.ite_apply, map_zero,
    Matrix.zero_apply, Subsingleton.elim Fin.elim0 ![]]

/-- *The coefficients of $`P \boxtimes N` increase a height.* Suppose that the coefficients of
{lean}`N` strictly increase a height {lean}`h` on its generators and that those of $`\delta^1_1` of
{lean}`P` strictly increase a height {lean}`g` on its generators. Then a nonzero coefficient of
$`P \boxtimes N` from $`(y, x)` to $`(y', x')` strictly increases the height $`(c + 1) h(x) + g(y)`,
where $`c` is the largest value of {lean}`g`: such a coefficient comes either from $`\delta^1_1` of
{lean}`P` with $`x' = x`, raising {lean}`g`, or from a nonzero iterate $`\delta^k` of {lean}`N` with
$`k \ge 1`, raising {lean}`h`. -/
theorem lt_of_boxCoeff_ne_zero (g : Y → ℕ) (hg : ∀ a y y', P.coeff 0 a y y' ≠ 0 → g y < g y')
    (h : X → ℕ) (hh : ∀ x x', N.coeff x x' ≠ 0 → h x < h x') {p q : Y × X}
    (hpq : P.boxCoeff N p q ≠ 0) :
    (univ.sup g + 1) * h p.2 + g p.1 < (univ.sup g + 1) * h q.2 + g q.1 := by
  obtain ⟨k, hk⟩ : ∃ k, PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 ≠ 0 :=
    not_forall.mp fun h0 => hpq (finsum_eq_zero_of_forall_eq_zero h0)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- `δ⁰` is the identity, so `x` stays put while `δ¹₁` of `P` raises `g`.
    rw [N.iteratedCoeff_zero] at hk
    split_ifs at hk with hx
    · rw [PiTensorProduct.lift.tprod] at hk
      rw [hx]
      have := hg _ _ _ hk
      omega
    · rw [map_zero, Matrix.zero_apply] at hk
      exact absurd rfl hk
  · -- A nonzero iterate `δᵏ` with `k ≥ 1` raises `h`, which outweighs any change of `g`.
    have hN : N.iteratedCoeff k p.2 q.2 ≠ 0 := fun h0 => hk (by
      rw [h0, map_zero, Matrix.zero_apply])
    have h₁ : (univ.sup g + 1) * (h p.2 + 1) ≤ (univ.sup g + 1) * h q.2 :=
      Nat.mul_le_mul_left _ (by have := N.add_le_of_iteratedCoeff_ne_zero h hh hN; omega)
    have h₂ := Finset.le_sup (f := g) (Finset.mem_univ p.1)
    rw [mul_add, mul_one] at h₁
    omega

end BoxTypeD

/-! ### Associativity -/

section Associativity

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  {M : Type*} [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M] [SMulCommClass R Bᵐᵒᵖ M]
  [IsScalarTower R Bᵐᵒᵖ M] [CharP R 2] {dM : M →ₗ[R] M}
  (P : TypeDAStructure dA dB ιB Y) (N : TypeDStructure dA ιA X)

private theorem boxModule_act (hM : IsUngradedDGRightModule dB dM) (n : ℕ) :
    (P.boxModule hM).act n = P.boxAct dM n :=
  (rfl)

/-- The operations of $`M \boxtimes P`: $`m_1(\psi) = \operatorname{dM}(\psi) + \psi \cdot \delta_0`
and $`m_{n+1}(\psi, a) = \psi \cdot \delta_n(a)`, $`n \ge 1`. -/
@[simp]
theorem boxModule_act_apply (hM : IsUngradedDGRightModule dB dM) (n : ℕ) (a : Fin n → A)
    (ψ : Y → M) :
    (P.boxModule hM).act n a ψ =
      (if n = 0 then fun y => dM (ψ y) else 0) + continuationMap R M (P.coeff n a) ψ :=
  P.boxAct_apply dM n a ψ

/-- The operation $`m_{n+1}` of $`M \boxtimes P`, $`n \ge 1`, vanishes when $`\delta^1_{n+1}` does.
-/
theorem boxModule_act_eq_zero (hM : IsUngradedDGRightModule dB dM) {n : ℕ} (hn : n ≠ 0)
    (hP : P.coeff n = 0) : (P.boxModule hM).act n = 0 :=
  MultilinearMap.ext fun a => LinearMap.ext fun ψ => by
    simp only [boxModule_act, P.boxAct_apply_of_ne_zero dM hn, hP, zero_apply,
      continuationMap_zero, LinearMap.zero_apply]

/-- The operations of $`M \boxtimes P` vanish from arity $`K + 1` on when those of {lean}`P` vanish
from arity {lean}`K` on. -/
theorem boxModule_act_eq_zero_of_le (hM : IsUngradedDGRightModule dB dM) {K : ℕ}
    (hK : ∀ k, K ≤ k → P.coeff k = 0) : ∀ k, K + 1 ≤ k → (P.boxModule hM).act k = 0 :=
  fun k hk => P.boxModule_act_eq_zero hM (by omega) (hK k (by omega))

/-- The operations of $`M \boxtimes P` vanish from some arity on when those of {lean}`P` do. -/
theorem exists_forall_ge_boxModule_act_eq_zero (hM : IsUngradedDGRightModule dB dM)
    (hP : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) : ∃ K, ∀ k, K ≤ k → (P.boxModule hM).act k = 0 :=
  let ⟨K, hK⟩ := hP
  ⟨K + 1, P.boxModule_act_eq_zero_of_le hM hK⟩

/-- Evaluating the operations of $`M \boxtimes P` on a tensor: the differential of {lean}`M` on the
empty tensor, and the action of $`\delta^1_{n+1}` evaluated on the tensor. -/
private theorem lift_boxModule_act (hM : IsUngradedDGRightModule dB dM) (n : ℕ) (x z : X)
    (ψ : Y → M) :
    PiTensorProduct.lift ((P.boxModule hM).act n) (N.iteratedCoeff n x z) ψ =
      (if n = 0 ∧ x = z then fun y => dM (ψ y) else 0) +
        continuationMap R M (PiTensorProduct.lift (P.coeff n) (N.iteratedCoeff n x z)) ψ := by
  have hL : PiTensorProduct.lift ((continuationMapₗ R M Y Y).compMultilinearMap (P.coeff n)) =
      continuationMapₗ R M Y Y ∘ₗ PiTensorProduct.lift (P.coeff n) :=
    PiTensorProduct.ext (MultilinearMap.ext fun a => by simp)
  rw [boxModule_act, boxAct, map_add, hL, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.comp_apply, continuationMapₗ_apply]
  congr 1
  cases n with
  | zero =>
    rw [N.iteratedCoeff_zero]
    by_cases hxz : x = z
    · rw [ite_eq_left hxz, PiTensorProduct.lift.tprod, ite_eq_left ⟨rfl, hxz⟩, diffAct_apply,
        ite_eq_left rfl]
    · rw [ite_eq_right hxz, map_zero, ite_eq_right fun h => hxz h.2, LinearMap.zero_apply]
  | succ n =>
    rw [ite_eq_right fun h => Nat.succ_ne_zero n h.1, diffAct_succ, map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply]

/-- Under either boundedness hypothesis, a single length $`K \ge 1` bounds both the nonzero
operations of the matrix module of $`M \boxtimes P` along the coefficients of {lean}`N` and the
nonzero terms of the coefficients of $`P \boxtimes N`. -/
private theorem exists_bound (hM : IsUngradedDGRightModule dB dM)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    ∃ K, 1 ≤ K ∧
      (∀ n, K ≤ n → ((P.boxModule hM).matrixAct X n fun _ => N.coeff) = 0) ∧
      ∀ k, K ≤ k → ∀ x x', PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k x x') = 0 := by
  rcases h with hN | ⟨K, hK⟩
  · obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
    refine ⟨K + 1, by omega, fun n hn => ?_, fun k hk x x' => by rw [hK k (by omega), map_zero]⟩
    exact N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n (by omega)) fun _ => Or.inl rfl
  · refine ⟨K + 1, by omega, fun n hn => ?_, fun k hk x x' => by
      rw [hK k (by omega), map_zero, LinearMap.zero_apply]⟩
    rw [(P.boxModule hM).matrixAct_eq_zero_of_act_eq_zero X
      (P.boxModule_act_eq_zero_of_le hM hK n hn), zero_apply]

/-- *Associativity of the box tensor product, on row vectors.* For a differential right
{lean}`B`-module {lean}`(M, dM)`, a type $`DA` bimodule $`P = {}^B P_A` and a type $`D` structure
{lean}`N` over {lean}`A`, one of {lean}`N` and {lean}`P` bounded, the box tensor differential of the
type {lean}`A` module $`M \boxtimes P` with {lean}`N` is the box tensor differential
$`\partial = \operatorname{dM} + {\cdot} \cdot \delta` of {lean}`M` with $`P \boxtimes N`: on a row
vector {lean}`φ`, standing for $`\sum m \otimes y \otimes x` with coefficients $`\varphi x y`,
$`\partial \varphi = \operatorname{dM}(\varphi) + \varphi \cdot (P \boxtimes N)` at the generator
$`y' \otimes z`. -/
theorem typeABoxDifferential_boxModule_apply (hM : IsUngradedDGRightModule dB dM)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (φ : X → Y → M) (z : X) (y' : Y) :
    N.typeABoxDifferential (P.boxModule hM) φ z y' =
      dM (φ z y') + continuationMap R M (P.boxCoeff N) (fun p => φ p.2 p.1) (y', z) := by
  obtain ⟨K, hK1, hKm, hKl⟩ := P.exists_bound N hM h
  rw [N.typeABoxDifferential_apply_eq_sum_lift_iteratedCoeff _ hKm, Finset.sum_apply]
  simp only [Finset.sum_apply, P.lift_boxModule_act N hM, Pi.add_apply, Finset.sum_add_distrib]
  congr 1
  · -- Only the empty path from `z` to itself contributes the differential of `M`.
    rw [Finset.sum_eq_single 0 (fun n _ hn => Finset.sum_eq_zero fun x _ => by
      rw [ite_eq_right fun h => hn h.1, Pi.zero_apply])
        (fun h => (h (Finset.mem_range.mpr hK1)).elim),
      Finset.sum_eq_single z (fun x _ hx => by
        rw [ite_eq_right fun h => hx h.2, Pi.zero_apply])
        (by simp), ite_eq_left ⟨rfl, rfl⟩]
  · rw [continuationMap_apply (R := R) (M := M) (P.boxCoeff N), Fintype.sum_prod_type]
    have hL (k : ℕ) (x : X) :
        continuationMap R M (PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k x z)) (φ x) y' =
          ∑ y, op (PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k x z) y y') • φ x y :=
      continuationMap_apply (R := R) (M := M) _ _ _
    simp only [P.boxCoeff_eq_sum N hKl, Finset.op_sum, Finset.sum_smul, hL]
    -- Reorder the sum `∑ k, ∑ x, ∑ y` over lengths `k`, sources `x` and generators `y` of `P` into
    -- `∑ y, ∑ x, ∑ k`: swap the outer `k` and `x`, then `k` and `y` under `x`, then the outer
    -- `x` and `y`.
    exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm)).trans
      Finset.sum_comm

/-- *The box tensor differential of $`B \boxtimes P` on a generator.* For the type {lean}`A` module
$`B \boxtimes P` of the differential algebra {lean}`B` over itself, the box tensor differential with
{lean}`N` sends the generator $`1 \otimes p` of $`B \boxtimes (P \boxtimes N)`, the row vector
supported at {lean}`p` with value $`1`, to the row of the coefficient matrix of $`P \boxtimes N` at
{lean}`p`. -/
theorem typeABoxDifferential_boxModule_single [DecidableEq Y] (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (p : Y × X) :
    N.typeABoxDifferential (P.boxModule hdB.isUngradedDGRightModule)
        (fun x y => Pi.single (M := fun _ : Y × X => B) p 1 (y, x)) =
      fun x y => P.boxCoeff N p (y, x) := by
  funext x y
  rw [P.typeABoxDifferential_boxModule_apply N _ hN]
  simp only [Prod.mk.eta]
  rw [continuationMap_single_apply (R := R) (M := B) (P.boxCoeff N), op_smul_eq_mul, one_mul]
  rcases eq_or_ne (y, x) p with hp | hp
  · rw [hp, Pi.single_eq_same, hdB.map_one, zero_add]
  · rw [Pi.single_eq_of_ne hp, map_zero, zero_add]

/-- *The structure equation of $`P \boxtimes N`.* If {lean}`dB` is a differential, over a ring of
characteristic two, and {lean}`N` is bounded or the operations of {lean}`P` vanish from some arity
on, the coefficient matrix $`\delta` of $`P \boxtimes N` satisfies
$`\operatorname{dB}(\delta) + \delta \cdot \delta = 0`. -/
theorem map_boxCoeff_add_boxCoeff_mul_boxCoeff (hdB : IsUngradedDGAlgebra dB)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (P.boxCoeff N).map dB + P.boxCoeff N * P.boxCoeff N = 0 := by
  classical
  -- The row of `δ` at `p` is the box tensor differential of the generator `1 ⊗ p` of
  -- `B ⊠ (P ⊠ N)`, which by associativity is the box tensor differential of the type `A` module
  -- `B ⊠ P` with `N`. That differential squares to zero, and its square at `1 ⊗ p` is the row at
  -- `p` of `dB δ + δ * δ`.
  have hB := hdB.isUngradedDGRightModule
  have hsq (φ : X → Y → B) : N.typeABoxDifferential (P.boxModule hB)
      (N.typeABoxDifferential (P.boxModule hB) φ) = 0 := by
    rcases h with hN | hP
    · exact N.typeABoxDifferential_typeABoxDifferential_of_isBounded _ hN φ
    · obtain ⟨K, hK⟩ := P.exists_forall_ge_boxModule_act_eq_zero hB hP
      exact N.typeABoxDifferential_typeABoxDifferential_of_act_eq_zero _ hK φ
  ext p₀ q₀
  -- The box tensor differential of the generator `1 ⊗ p₀` is the row of `δ` at `p₀`.
  set e : X → Y → B := fun x y => Pi.single (M := fun _ : Y × X => B) p₀ 1 (y, x)
  have hrow : N.typeABoxDifferential (P.boxModule hB) e =
      fun x y => P.boxCoeff N p₀ (y, x) :=
    P.typeABoxDifferential_boxModule_single N hdB h p₀
  have h₀ := congrFun (congrFun (hsq e) q₀.2) q₀.1
  rw [hrow, P.typeABoxDifferential_boxModule_apply N hB h,
    continuationMap_apply (R := R) (M := B) (P.boxCoeff N)] at h₀
  -- Its square at `1 ⊗ p₀` is the entry of `dB δ + δ * δ`.
  have hentry : ((P.boxCoeff N).map dB + P.boxCoeff N * P.boxCoeff N) p₀ q₀ =
      dB (P.boxCoeff N p₀ (q₀.1, q₀.2)) +
        ∑ p, op (P.boxCoeff N p (q₀.1, q₀.2)) • P.boxCoeff N p₀ (p.1, p.2) := by
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, op_smul_eq_mul, Prod.mk.eta]
  rw [hentry, Matrix.zero_apply]
  exact h₀

/-- *The box tensor product $`P \boxtimes N`* of a type $`DA` bimodule $`{}^B P_A` with a type $`D`
structure over {lean}`A`, a type $`D` structure over {lean}`B` on the generators $`y \otimes x`,
written $`(y, x)`, with the idempotent of $`y` and the coefficients
{name}`TauCeti.TypeDAStructure.boxCoeff`. It is defined when {lean}`N` is bounded or the operations
of {lean}`P` vanish from some arity on, over a ring of characteristic two. -/
noncomputable def boxTypeD (hdB : IsUngradedDGAlgebra dB)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) : TypeDStructure dB ιB (Y × X) where
  idem p := P.idem p.1
  coeff := P.boxCoeff N
  idem_mul_coeff := P.idem_mul_boxCoeff N
  coeff_mul_idem := P.boxCoeff_mul_idem N
  map_coeff_add_coeff_mul_coeff := P.map_boxCoeff_add_boxCoeff_mul_boxCoeff N hdB h

@[simp]
theorem boxTypeD_idem (hdB : IsUngradedDGAlgebra dB)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (p : Y × X) :
    (P.boxTypeD N hdB h).idem p = P.idem p.1 :=
  (rfl)

@[simp]
theorem boxTypeD_coeff (hdB : IsUngradedDGAlgebra dB)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (P.boxTypeD N hdB h).coeff = P.boxCoeff N :=
  (rfl)

/-- *The box of a family compatible with the idempotents is a morphism.* If the coefficients of
{lean}`φ` from $`y` lie in the summand of the idempotent of $`y` in {lean}`P` on the left, and those
to $`y'` in the summand of the idempotent of $`y'` in {lean}`P'` on the right, then
{lean}`boxMatrix φ N` is a morphism from $`P \boxtimes N` to $`P' \boxtimes N`. -/
theorem boxMatrix_mem_morphisms {Y' : Type*} [Fintype Y'] (P' : TypeDAStructure dA dB ιB Y')
    (φ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => A) (Matrix Y Y' B))
    (h₁ : ∀ k a y y', ιB (P.idem y) * φ k a y y' = φ k a y y')
    (h₂ : ∀ k a y y', φ k a y y' * ιB (P'.idem y') = φ k a y y') (hdB : IsUngradedDGAlgebra dB)
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0) :
    boxMatrix φ N ∈ TypeDStructure.morphisms (P.boxTypeD N hdB hP) (P'.boxTypeD N hdB hP') :=
  TypeDStructure.mem_morphisms_iff.mpr fun p q => by
    simpa only [boxTypeD_idem] using
      (⟨idem_mul_boxMatrix φ N h₁ p q, boxMatrix_mul_idem φ N h₂ p q⟩ : _ ∧ _)

/-- *Boundedness of $`P \boxtimes N`.* If the coefficients of {lean}`N` strictly increase a height
on its generators and those of $`\delta^1_1` of {lean}`P` strictly increase a height on its
generators, then the type $`D` structure $`P \boxtimes N` is bounded, so that it can itself be
paired with type {lean}`A` modules and type $`DA` bimodules whose operations do not vanish from any
arity on. -/
theorem isBounded_boxTypeD_of_lt [DecidableEq Y] (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (g : Y → ℕ)
    (hg : ∀ a y y', P.coeff 0 a y y' ≠ 0 → g y < g y') (h : X → ℕ)
    (hh : ∀ x x', N.coeff x x' ≠ 0 → h x < h x') : (P.boxTypeD N hdB hN).IsBounded :=
  TypeDStructure.isBounded_of_lt _ (fun p => (univ.sup g + 1) * h p.2 + g p.1)
    fun _ _ hpq => P.lt_of_boxCoeff_ne_zero N g hg h hh hpq

/-- *Associativity of the box tensor product*,
$`(M \boxtimes P) \boxtimes N = M \boxtimes (P \boxtimes N)`: the box tensor differential of the
type {lean}`A` module $`M \boxtimes P` with {lean}`N` is the box tensor differential of the
differential module {lean}`M` with the type $`D` structure $`P \boxtimes N`, under the
identification of the row vectors $`X \to Y \to M` with the row vectors $`Y \times X \to M`. -/
theorem typeABoxDifferential_boxModule (hM : IsUngradedDGRightModule dB dM)
    (hdB : IsUngradedDGAlgebra dB) (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (φ : X → Y → M) (z : X) (y' : Y) :
    N.typeABoxDifferential (P.boxModule hM) φ z y' =
      (P.boxTypeD N hdB h).boxDifferential dM (fun p => φ p.2 p.1) (y', z) := by
  rw [P.typeABoxDifferential_boxModule_apply N hM h, TypeDStructure.boxDifferential_apply,
    Pi.add_apply, boxTypeD_coeff]

end Associativity

/-! ### The box tensor product over the idempotents -/

section BoxTensor

variable {T : Type*} (P : TypeDAStructure dA dB ιB Y) (ιA : T → A)

/-- A type $`DA` bimodule $`{}^B P_A` is *compatible with right idempotents* {lean}`idemA` when each
generator $`y` lies, on the right, in the summand of the idempotent
$`\iota_A(\operatorname{idemA}(y))` of {lean}`A`, and the operations are right linear over the
idempotents:
$`\delta^1_{k+1}(y, a_1, \ldots, a_k \iota) = \delta^1_{k+1}(y, a_1, \ldots, a_k) \iota` for an
idempotent $`\iota` of {lean}`A`, and $`\delta^1_1(y \iota) = \delta^1_1(y) \iota`. In terms of the
coefficient matrices, for orthogonal idempotents: the coefficient of $`\delta^1_1` from $`y` to
$`y'` vanishes unless $`y` and $`y'` have the same idempotent, and the coefficient of
$`\delta^1_{k+1}` to $`y'` only sees the last input through its summand
$`a_k \cdot \iota_A(\operatorname{idemA}(y'))`: its family of coefficient matrices is compatible
with right idempotents from {lean}`idemA` to itself ({name}`TauCeti.IsRightIdemCompatibleFamily`).
-/
abbrev IsRightIdemCompatible (idemA : Y → T) : Prop :=
  IsRightIdemCompatibleFamily P.coeff ιA idemA idemA

variable {P ιA} in
/-- *Restricting preserves the compatibility with right idempotents.* If {lean}`P` is compatible
with right idempotents {lean}`idemA`, so is its restriction {name}`TauCeti.TypeDAStructure.restrict`
to generators closed under the operations, with the right idempotents of the generators in
{lean}`P`. -/
theorem IsRightIdemCompatible.restrict {idemA : Y → T} (hP : P.IsRightIdemCompatible ιA idemA)
    (p : Y → Prop) [DecidablePred p] (hp : ∀ n a y y', p y → ¬p y' → P.coeff n a y y' = 0) :
    (P.restrict p hp).IsRightIdemCompatible ιA fun y => idemA y.val where
  coeff_zero_eq_zero a _ _ h := by
    rw [restrict_coeff]
    exact hP.coeff_zero_eq_zero a h
  coeff_update_last_mul n a y y' := by
    rw [restrict_coeff, restrict_coeff]
    exact hP.coeff_update_last_mul n a y y'

/-- A type $`DA` bimodule $`{}^B P_A` whose generator $`y` lies on the right in the summand of the
idempotent $`\iota_A(\operatorname{idemA}(y))` of {lean}`A` is *strictly unital* when its operations
with an idempotent input are those of a unit:
$`\delta^1_2(y, \iota_A(s)) = \iota_B(\operatorname{idem}(y)) \otimes y` if
$`s = \operatorname{idemA}(y)` and $`0` otherwise, the right action of $`\iota_A(s)` on $`y`, and
$`\delta^1_{n+1}(y, a_1, \ldots, a_n) = 0` for $`n \ge 2` as soon as some $`a_i` is an idempotent
$`\iota_A(s)`. For orthogonal idempotents summing to $`1` and a bimodule compatible with the right
idempotents {lean}`idemA` ({name}`TauCeti.TypeDAStructure.IsRightIdemCompatible`), the first
condition is $`\delta^1_2(y, 1) = 1 \otimes y`. -/
structure IsStrictlyUnital [DecidableEq Y] [DecidableEq T] (idemA : Y → T) : Prop where
  /-- $`\delta^1_2(y, \iota_A(s))` is $`\iota_B(\operatorname{idem}(y)) \otimes y` when {lean}`s` is
  the right idempotent of {lean}`y`, and $`0` otherwise. -/
  coeff_one_apply (s : T) (y y' : Y) :
    P.coeff 1 (fun _ => ιA s) y y' = if y = y' ∧ idemA y = s then ιB (P.idem y) else 0
  /-- The operations $`\delta^1_{n+1}` with $`n \ge 2` vanish on tuples containing an idempotent. -/
  coeff_eq_zero {n : ℕ} (hn : 2 ≤ n) (a : Fin n → A) (i : Fin n) (s : T) (hi : a i = ιA s) :
    P.coeff n a = 0

/-- A type $`DA` bimodule $`{}^B P_A` whose generator $`y` lies on the right in the summand of the
idempotent $`\iota_A(\operatorname{idemA}(y))` of {lean}`A` is *balanced over the idempotents* when,
at the first input and between consecutive inputs, its operations satisfy the relations of maps out
of the tensor products $`P \otimes_I A \otimes_I \cdots \otimes_I A` over the idempotents. At the
first input,
$`\delta^1_{n+1}(y, a_1, \ldots, a_n) = \delta^1_{n+1}(y, \iota_A(\operatorname{idemA}(y)) a_1, \ldots, a_n)`,
since $`y = y \, \iota_A(\operatorname{idemA}(y))`, and an idempotent passes from one input to the
next:
$`\delta^1_{n+1}(y, \ldots, a_i \iota_A(s), a_{i+1}, \ldots) = \delta^1_{n+1}(y, \ldots, a_i, \iota_A(s) a_{i+1}, \ldots)`.
Compatibility with right idempotents ({name}`TauCeti.TypeDAStructure.IsRightIdemCompatible`) is the
corresponding condition at the last input. Together they make the identity bimodule a right unit for
the box tensor product over the idempotents
({name (scope := "TauCeti.LowDimTopology.Bordered.TypeDA.Box.Tensor")}`TauCeti.TypeDAStructure.boxTensorTypeDA_identity_right_coeff`).
-/
structure IsIdemBalanced (idemA : Y → T) : Prop where
  /-- The coefficient from {lean}`y` only sees the summand
  $`\iota_A(\operatorname{idemA}(y)) \cdot a_0` of the first input.
-/
  coeff_update_zero_idem_mul (n : ℕ) (a : Fin (n + 1) → A) (y y' : Y) :
    P.coeff (n + 1) (Function.update a 0 (ιA (idemA y) * a 0)) y y' = P.coeff (n + 1) a y y'
  /-- An idempotent passes from the right of one input to the left of the next. -/
  coeff_update_mul_idem (n : ℕ) (a : Fin (n + 1) → A) (i : Fin n) (s : T) :
    P.coeff (n + 1) (Function.update a i.castSucc (a i.castSucc * ιA s)) =
      P.coeff (n + 1) (Function.update a i.succ (ιA s * a i.succ))

variable {ιA} {X : Type*} [Fintype X] [DecidableEq X] (N : TypeDStructure dA ιA X) {idemA : Y → T}

/-- For a balanced bimodule compatible with the right idempotents, over orthogonal idempotents, the
coefficient on the inputs $`\iota_A(u_i) \cdot a_i \cdot \iota_A(v_i)` vanishes unless
$`u_1 = \operatorname{idemA}(y)`, $`v_n = \operatorname{idemA}(y')` and $`v_i = u_{i+1}` in between.
-/
private theorem coeff_idem_mul_mul_idem_eq_zero (hb : P.IsIdemBalanced ιA idemA)
    (hP : P.IsRightIdemCompatible ιA idemA) (hιι : ∀ s, ιA s * ιA s = ιA s)
    (hιo : ∀ s t, s ≠ t → ιA s * ιA t = 0) {m : ℕ} (a : Fin (m + 1) → A)
    (r : Fin (m + 1) → T × T) {y y' : Y} (hr : ¬((r 0).1 = idemA y ∧
      (r (Fin.last m)).2 = idemA y' ∧ ∀ t : Fin m, (r t.castSucc).2 = (r t.succ).1)) :
    P.coeff (m + 1) (fun t => ιA (r t).1 * a t * ιA (r t).2) y y' = 0 := by
  by_cases h₀ : (r 0).1 = idemA y
  · by_cases h₁ : (r (Fin.last m)).2 = idemA y'
    · -- An inner step changes the idempotent: pass `ιA (r t).2` on to the next input.
      obtain ⟨t, ht⟩ : ∃ t : Fin m, (r t.castSucc).2 ≠ (r t.succ).1 := by
        by_contra! h
        exact hr ⟨h₀, h₁, h⟩
      have he : Function.update (fun t => ιA (r t).1 * a t * ιA (r t).2) t.castSucc
          (ιA (r t.castSucc).1 * a t.castSucc * ιA (r t.castSucc).2 * ιA (r t.castSucc).2) =
          fun t => ιA (r t).1 * a t * ιA (r t).2 := by
        rw [mul_assoc _ (ιA _), hιι]
        exact Function.update_eq_self _ _
      rw [← he, hb.coeff_update_mul_idem, MultilinearMap.map_coord_zero _ t.succ (by
        simp only [Function.update_self, ← mul_assoc, hιo _ _ ht, zero_mul]), Matrix.zero_apply]
    · -- The last input meets the right idempotent of `y'`.
      rw [← hP.coeff_update_last_mul, MultilinearMap.map_coord_zero _ (Fin.last m) (by
        simp only [Function.update_self, mul_assoc, hιo _ _ h₁, mul_zero]), Matrix.zero_apply]
  · -- The first input meets the right idempotent of `y`.
    rw [← hb.coeff_update_zero_idem_mul, MultilinearMap.map_coord_zero _ 0 (by
      simp only [Function.update_self, ← mul_assoc, hιo _ _ (Ne.symm h₀), zero_mul]),
      Matrix.zero_apply]

/-- In length zero, the sum over the constant paths of idempotents from {lean}`idemA y` to
{lean}`idemA y'` is the coefficient of $`\delta^1_1` when the right idempotents of {lean}`y` and
{lean}`y'` agree, and both vanish otherwise. -/
private theorem sum_coeff_zero_idem_mul_mul_idem [Fintype T] [DecidableEq T]
    (hP : P.IsRightIdemCompatible ιA idemA) (a : Fin 0 → A) (y y' : Y) :
    ∑ w : Fin 1 → T, (if w 0 = idemA y ∧ w (Fin.last 0) = idemA y' then
      P.coeff 0 (fun t => ιA (w t.castSucc) * a t * ιA (w t.succ)) y y' else 0) =
      P.coeff 0 a y y' := by
  have hw (w : Fin 1 → T) : (fun t : Fin 0 => ιA (w t.castSucc) * a t * ιA (w t.succ)) = a :=
    Subsingleton.elim _ _
  simp only [hw, Fin.last_zero]
  by_cases h : idemA y = idemA y'
  · rw [Fintype.sum_eq_single (fun _ => idemA y) fun w hw' => ite_eq_right fun hw'' =>
      hw' (funext fun t => by rw [Fin.fin_one_eq_zero t]; exact hw''.1), ite_eq_left ⟨rfl, h⟩]
  · rw [hP.coeff_zero_eq_zero a h]
    exact Finset.sum_eq_zero fun w _ =>
      ite_eq_right fun hw' => (h (hw'.1.symm.trans hw'.2)).elim

variable {P} in
/-- *A balanced bimodule reads its inputs between the idempotents of a path.* For a type $`DA`
bimodule balanced over and compatible with the right idempotents {lean}`idemA`, over orthogonal
idempotents $`\iota_A(s)` of {lean}`A` summing to $`1`, the coefficient of
$`\delta^1_{n+1}(y, a_1, \ldots, a_n)` from {lean}`y` to {lean}`y'` is the sum, over the paths
$`\operatorname{idemA}(y) = w_0, w_1, \ldots, w_n = \operatorname{idemA}(y')` of idempotents, of the
coefficients on the inputs $`\iota_A(w_{i-1}) \cdot a_i \cdot \iota_A(w_i)`. In length zero the only
path is constant, and $`\delta^1_1` vanishes between generators with different right idempotents. -/
theorem IsIdemBalanced.sum_coeff_idem_mul_mul_idem [Fintype T] [DecidableEq T]
    (hb : P.IsIdemBalanced ιA idemA) (hP : P.IsRightIdemCompatible ιA idemA)
    (hιι : ∀ s, ιA s * ιA s = ιA s) (hsum : ∑ s, ιA s = 1)
    (hιo : ∀ s t, s ≠ t → ιA s * ιA t = 0) (n : ℕ) (a : Fin n → A) (y y' : Y) :
    ∑ w : Fin (n + 1) → T, (if w 0 = idemA y ∧ w (Fin.last n) = idemA y' then
      P.coeff n (fun t => ιA (w t.castSucc) * a t * ιA (w t.succ)) y y' else 0) =
      P.coeff n a y y' := by
  cases n with
  | zero => exact P.sum_coeff_zero_idem_mul_mul_idem hP a y y'
  | succ m =>
    -- Expand every input along `1 = ∑ s, ιA s`, on the left and on the right.
    have hexp : P.coeff (m + 1) a y y' = ∑ r : Fin (m + 1) → T × T,
        P.coeff (m + 1) (fun t => ιA (r t).1 * a t * ιA (r t).2) y y' := by
      have hco : CompleteOrthogonalIdempotents ιA := ⟨⟨hιι, fun s t h => hιo s t h⟩, hsum⟩
      have ha : a = fun t => ∑ u : T × T, ιA u.1 * a t * ιA u.2 := funext fun t => by
        rw [Fintype.sum_prod_type, hco.sum_sum_mul_mul]
      have hsum' : P.coeff (m + 1) a = ∑ r : Fin (m + 1) → T × T,
          P.coeff (m + 1) (fun t => ιA (r t).1 * a t * ιA (r t).2) := by
        conv_lhs => rw [ha]
        exact MultilinearMap.map_sum _ _
      rw [hsum', Matrix.sum_apply]
    -- Only the expansions along a path of idempotents from `idemA y` to `idemA y'` survive.
    have hzero (r : Fin (m + 1) → T × T) (hr : ¬((r 0).1 = idemA y ∧
        (r (Fin.last m)).2 = idemA y' ∧ ∀ t : Fin m, (r t.castSucc).2 = (r t.succ).1)) :
        P.coeff (m + 1) (fun t => ιA (r t).1 * a t * ιA (r t).2) y y' = 0 :=
      P.coeff_idem_mul_mul_idem_eq_zero hb hP hιι hιo a r hr
    rw [hexp, ← Finset.sum_filter, ← Finset.sum_filter_of_ne fun r _ hr =>
      not_not.mp fun h => hr (hzero r h)]
    refine Finset.sum_nbij' (fun w t => (w t.castSucc, w t.succ))
      (fun r => Fin.cons (idemA y) fun t => (r t).2) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨hw.1, by rw [Fin.succ_last, hw.2], fun t => by rw [Fin.succ_castSucc]⟩
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨Fin.cons_zero _ _, by rw [← Fin.succ_last, Fin.cons_succ, hr.2.1]⟩
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      funext t
      cases t using Fin.cases with
      | zero => exact hw.1.symm
      | succ t => rfl
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      funext t
      refine Prod.ext ?_ (by simp only [Fin.cons_succ])
      cases t using Fin.cases with
      | zero => exact hr.1.symm
      | succ t => rw [← Fin.succ_castSucc, Fin.cons_succ, hr.2.2 t]

/-- *The generators of $`P \boxtimes N` over the idempotents are closed under $`\delta^1`.* If
{lean}`P` is compatible with right idempotents {lean}`idemA` and the idempotents of {lean}`A` are
orthogonal, the coefficient of $`P \boxtimes N` from a generator $`(y, x)` with
$`\operatorname{idemA}(y) = \operatorname{idem}(x)` to a generator $`(y', x')` with
$`\operatorname{idemA}(y') \ne \operatorname{idem}(x')` vanishes: these elementary tensors
$`y' \otimes x'` are zero over the idempotents, and $`\delta^1` of $`y \otimes x` does not reach
them. -/
theorem boxCoeff_eq_zero_of_isRightIdemCompatible (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) {p q : Y × X} (hp : idemA p.1 = N.idem p.2)
    (hq : idemA q.1 ≠ N.idem q.2) : P.boxCoeff N p q = 0 := by
  rw [boxCoeff_eq_boxMatrix]
  exact boxMatrix_eq_zero_of_isRightIdemCompatibleFamily P.coeff N hP hιA hp hq

variable [DecidableEq T] [CharP R 2]

/-- *The box tensor product over the idempotents* $`P \boxtimes_I N` of a type $`DA` bimodule
compatible with right idempotents {lean}`idemA` and a type $`D` structure {lean}`N` over {lean}`A`
with orthogonal idempotents: the type $`D` structure over {lean}`B` on the generators $`y \otimes x`
with matching idempotents $`\operatorname{idemA}(y) = \operatorname{idem}(x)`, with the coefficients
of $`P \boxtimes N` ({name}`TauCeti.TypeDAStructure.boxTypeD`). The other elementary tensors vanish
in the tensor product over the idempotents, and $`\delta^1` of $`P \boxtimes N` does not reach them
from the matching ones ({name}`TauCeti.TypeDAStructure.boxCoeff_eq_zero_of_isRightIdemCompatible`).
It is defined when {lean}`N` is bounded or the operations of {lean}`P` vanish from some arity on,
over a ring of characteristic two. -/
noncomputable def boxTensorTypeD (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    TypeDStructure dB ιB {p : Y × X // idemA p.1 = N.idem p.2} :=
  (P.boxTypeD N hdB h).restrict (fun p => idemA p.1 = N.idem p.2)
    fun _ _ hp hq => by
      rw [boxTypeD_coeff]
      exact P.boxCoeff_eq_zero_of_isRightIdemCompatible N hP hιA hp hq

variable {hP : P.IsRightIdemCompatible ιA idemA} {hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0}
  {hdB : IsUngradedDGAlgebra dB} {h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0}

@[simp]
theorem boxTensorTypeD_idem (p : {p : Y × X // idemA p.1 = N.idem p.2}) :
    (P.boxTensorTypeD N hP hιA hdB h).idem p = P.idem p.val.1 := by
  rw [boxTensorTypeD, TypeDStructure.restrict_idem, boxTypeD_idem]

@[simp]
theorem boxTensorTypeD_coeff (p q : {p : Y × X // idemA p.1 = N.idem p.2}) :
    (P.boxTensorTypeD N hP hιA hdB h).coeff p q = P.boxCoeff N p q := by
  rw [boxTensorTypeD, TypeDStructure.restrict_coeff, boxTypeD_coeff]

/-- $`P \boxtimes_I N` is the restriction of $`P \boxtimes N` to the generators $`(y, x)` with
matching idempotents $`\operatorname{idemA}(y) = \operatorname{idem}(x)`. -/
theorem boxTensorTypeD_eq_restrict :
    P.boxTensorTypeD N hP hιA hdB h =
      (P.boxTypeD N hdB h).restrict (fun p => idemA p.1 = N.idem p.2) fun _ _ hp hq => by
        rw [boxTypeD_coeff]
        exact P.boxCoeff_eq_zero_of_isRightIdemCompatible N hP hιA hp hq :=
  (rfl)

/-- *Boundedness of $`P \boxtimes_I N`.* If the coefficients of {lean}`N` strictly increase a height
on its generators and those of $`\delta^1_1` of {lean}`P` strictly increase a height on its
generators, then the box tensor product over the idempotents is bounded, as $`P \boxtimes N` is
({name}`TauCeti.TypeDAStructure.isBounded_boxTypeD_of_lt`). -/
theorem isBounded_boxTensorTypeD_of_lt [DecidableEq Y]
    (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (g : Y → ℕ)
    (hg : ∀ a y y', P.coeff 0 a y y' ≠ 0 → g y < g y') (h : X → ℕ)
    (hh : ∀ x x', N.coeff x x' ≠ 0 → h x < h x') :
    (P.boxTensorTypeD N hP hιA hdB hN).IsBounded :=
  TypeDStructure.isBounded_of_lt _ (fun p => (univ.sup g + 1) * h p.val.2 + g p.val.1)
    fun p q hpq => by
      rw [boxTensorTypeD_coeff] at hpq
      exact P.lt_of_boxCoeff_ne_zero N g hg h hh hpq

end BoxTensor

end TypeDAStructure

end TauCeti
