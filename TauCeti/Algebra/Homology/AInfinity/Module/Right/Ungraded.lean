/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.Algebra.CharP.Two
public import TauCeti.Algebra.Homology.DG.Ungraded
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Multilinear.Comp.Split
import TauCeti.LinearAlgebra.Multilinear.ContractNth
import TauCeti.LinearAlgebra.Multilinear.Family
import TauCeti.LinearAlgebra.Multilinear.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Ungraded $`A_\infty` right modules over a differential algebra

Let $`(A, d)` be an algebra with a linear map $`d`, thought of as an ungraded differential algebra
({name}`TauCeti.IsUngradedDGAlgebra`). An *ungraded $`A_\infty` right module* over it is a module
$`M` with operations $`m_{n+1} : M \otimes A^{\otimes n} \to M` for every $`n \ge 0`, here
$`\operatorname{act}(n)`, an $`R`-multilinear map from $`n`-tuples of elements of $`A` to the
$`R`-linear maps from $`M` to $`M`, satisfying for every $`m` and $`a_1, \ldots, a_n` the relation

$`\sum_{i + j = n} m_{j+1}(m_{i+1}(m, a_1, \ldots, a_i), a_{i+1}, \ldots, a_n)`
$`+ \sum_l m_{n+1}(m, a_1, \ldots, d a_l, \ldots, a_n) + \sum_l m_n(m, a_1, \ldots, a_l a_{l+1}, \ldots, a_n) = 0`

({forward}`TauCeti.UngradedAInfinityRightModule`). Over a ring of characteristic two these are the
$`A_\infty` relations of a right module over the differential algebra $`A`: every Koszul sign is
$`\pm1`, hence $`1`. They are the type $`A` modules of bordered Heegaard Floer homology over
$`\mathbb{F}_2`, such as the module $`CFA` of a bordered three-manifold. Tau Ceti's $`A_\infty`
right modules
({name (scope := "TauCeti.Algebra.Homology.AInfinity.Module.Right.Basic")}`TauCeti.AInfinityRightModule`)
are $`\mathbb{Z}`-graded with operations of degree $`1 - n`, which an ungraded differential cannot
carry, for the reason recorded in {module}`TauCeti.Algebra.Homology.DG.Ungraded`. Each of the three
kinds of terms of the relation is multilinear in the algebra inputs
({forward}`TauCeti.ungradedStasheffCompMultilinear`,
{forward}`TauCeti.ungradedStasheffDiffMultilinear`,
{forward}`TauCeti.ungradedStasheffMulMultilinear`), so an identity between relations can be checked
on tuples drawn from spanning sets.

A differential right module ({name}`TauCeti.IsUngradedDGRightModule`) is an $`A_\infty` module whose
operations $`m_{n+1}` vanish for $`n \ge 2`, over a ring of characteristic two
({forward}`TauCeti.IsUngradedDGRightModule.toUngradedAInfinityRightModule`).

Twisting is developed, together with strict units and submodules. The matrix module of row
vectors over a matrix algebra is in
{module -checked}`TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.Matrix`.

* *Twisting.* For a Maurer–Cartan element $`\beta`, that is $`d(\beta) + \beta \cdot \beta = 0`, the
  *twisted differential* $`\partial^\beta = \sum_n m_{n+1}(\cdot, \beta, \ldots, \beta)`
  ({forward}`TauCeti.UngradedAInfinityRightModule.twistedDifferential`) squares to zero over a ring
  of characteristic two, provided the operations vanish from some arity on when fed elements of a
  set containing $`\beta` and $`\beta \cdot \beta`
  ({forward}`TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential`). Summing
  the relations over all lengths, the composite terms assemble into
  $`\partial^\beta \circ \partial^\beta`, while the differential term
  $`m_{n+1}(\ldots, d \beta, \ldots)` cancels the product term
  $`m_{n+1}(\ldots, \beta \cdot \beta, \ldots)` coming from length $`n + 1`. For an arbitrary
  $`\beta` the two combine into the curvature $`d(\beta) + \beta \cdot \beta`, and
  $`\partial^\beta \circ \partial^\beta` is the sum of the operations with the curvature inserted
  once
  ({forward}`TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential_eq_sum`).
  If $`d \beta` and $`\beta \cdot \beta` vanish separately then the square is zero in every
  characteristic for the given unsigned relations. This holds even for infinite support, where the
  {name}`finsum` defining the differential is zero by convention.
* *Strict units.* A module is strictly unital for a family $`\iota` of elements of the algebra
  ({forward}`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital`) when its operations $`m_{n+1}`,
  $`n \ge 2`, vanish on every tuple containing some $`\iota s`. If moreover $`d(\iota s) = 0`, the
  relation with last input $`\iota s` reduces to
  $`m_2(m_{n+1}(m, a_1, \ldots, a_n), \iota s) = m_{n+1}(m, a_1, \ldots, a_n \iota s)`
  ({forward}`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_act`), and that of length
  one to $`m_2(m_1 m, \iota s) = m_1 (m_2(m, \iota s))`. So $`m_2(\cdot, \iota s)` is a projection
  when $`\iota s` is idempotent, and twisting by $`\beta` with $`\beta \cdot \iota(s) = \beta`
  preserves its fixed points.
* *Submodules.* A submodule preserved by every operation is again an $`A_\infty` right module with
  the restricted operations ({forward}`TauCeti.UngradedAInfinityRightModule.restrict`), strictly
  unital when the module is. This is how the box tensor product over the idempotents arises from the
  box tensor product on all row vectors.

## Main definitions

* {forward}`TauCeti.UngradedAInfinityRightModule`: an ungraded $`A_\infty` right module.
* {forward}`TauCeti.ungradedStasheffCompMultilinear`,
  {forward}`TauCeti.ungradedStasheffDiffMultilinear`,
  {forward}`TauCeti.ungradedStasheffMulMultilinear`: the terms of the $`A_\infty` relations as
  multilinear maps in the algebra inputs.
* {forward}`TauCeti.UngradedAInfinityRightModule.restrict`: the restriction to a submodule preserved
  by the operations.
* {forward}`TauCeti.UngradedAInfinityRightModule.twistedDifferential`: the differential twisted by
  an element of the algebra.
* {forward}`TauCeti.IsUngradedDGRightModule.toUngradedAInfinityRightModule`: a differential right
  module as an $`A_\infty` module.
* {forward}`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital`: strict unitality for a family of
  elements of the algebra.

## Main results

* {forward}`TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential_add_sum_eq_zero`:
  a finite formula for the square, assuming a cutoff only on constant tuples.
* {forward}`TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential_eq_sum`:
  the square of the twisted differential inserts the curvature once.
* {forward}`TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential`: the
  twisted differential of a Maurer–Cartan element squares to zero.
* {forward (full := TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential_of_d_eq_zero_of_mul_self_eq_zero)}`twistedDifferential_twistedDifferential_of_d_eq_zero_of_mul_self_eq_zero`
  in the same namespace: the twist by a square-zero cycle squares to zero without any bound on the
  operations.
* {forward}`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_act`: a unit acting on the
  output of an operation multiplies its last input.
* {forward}`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_twistedDifferential`:
  twisting preserves the summands of the units.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 2
  ($`A_\infty` modules over $`\mathbb{F}_2`, their strict unitality, and the box tensor product).
* B. Keller, _Introduction to A-infinity algebras and modules_, Homology Homotopy Appl. *3*
  (2001), 1–35, Section 4 ($`A_\infty` modules).
-/

public section

open Finset MulOpposite

namespace TauCeti

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]

/-! ### The relations -/

section Stasheff

variable (act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M))

/-- The *composite terms* of the $`A_\infty` relation of length {lean}`n`:
$`\sum_{i + j = n} m_{j+1}(m_{i+1}(m, a_1, \ldots, a_i), a_{i+1}, \ldots, a_n)`, where
$`\operatorname{act}(i)` is $`m_{i+1}`. -/
noncomputable def ungradedStasheffComp (n : ℕ) (a : Fin n → A) (m : M) : M :=
  ∑ k : Fin (n + 1), act (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
    (act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m)

theorem ungradedStasheffComp_def (n : ℕ) (a : Fin n → A) (m : M) :
    ungradedStasheffComp act n a m =
      ∑ k : Fin (n + 1), act (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) :=
  (rfl)

end Stasheff

/-! The differential and product terms make sense for a family of multilinear maps with values in
any module $`V`. For values in {lean}`M →ₗ[R] M` they are those of the $`A_\infty` relations of a
module, for values in the $`R`-linear maps from $`M` to $`N` those of the relations of a morphism
({name (scope := "TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded")}`TauCeti.UngradedAInfinityRightModuleHom`),
and for matrix values those of the structure relations of a type $`DA` bimodule
({name (scope := "TauCeti.LowDimTopology.Bordered.TypeDA.Basic")}`TauCeti.TypeDAStructure`). -/

section StasheffTerms

variable {V : Type*} [AddCommGroup V] [Module R V]
  (act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V)

/-- The *differential terms* of the $`A_\infty` relation of length {lean}`n`:
$`\sum_l m_{n+1}(\cdot, a_1, \ldots, d a_l, \ldots, a_n)`. -/
noncomputable def ungradedStasheffDiff (d : A →ₗ[R] A) (n : ℕ) (a : Fin n → A) : V :=
  ∑ l : Fin n, act n (Function.update a l (d (a l)))

theorem ungradedStasheffDiff_def (d : A →ₗ[R] A) (n : ℕ) (a : Fin n → A) :
    ungradedStasheffDiff act d n a = ∑ l : Fin n, act n (Function.update a l (d (a l))) :=
  (rfl)

/-- The *product terms* of the $`A_\infty` relation of length {lean}`n`:
$`\sum_l m_n(\cdot, a_1, \ldots, a_l a_{l+1}, \ldots, a_n)`, over the $`n - 1` adjacent pairs. -/
noncomputable def ungradedStasheffMul : (n : ℕ) → (Fin n → A) → V
  | 0, _ => 0
  | n + 1, a => ∑ l : Fin n, act n (Fin.contractNth l.castSucc (· * ·) a)

@[simp]
theorem ungradedStasheffMul_zero (a : Fin 0 → A) : ungradedStasheffMul act 0 a = 0 :=
  (rfl)

theorem ungradedStasheffMul_succ (n : ℕ) (a : Fin (n + 1) → A) :
    ungradedStasheffMul act (n + 1) a = ∑ l : Fin n, act n (Fin.contractNth l.castSucc (· * ·) a) :=
  (rfl)

/-- The differential terms of a sum of families are the sums of their differential terms. -/
theorem ungradedStasheffDiff_add
    (act' : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V)
    (d : A →ₗ[R] A) (n : ℕ) (a : Fin n → A) :
    ungradedStasheffDiff (fun k => act k + act' k) d n a =
      ungradedStasheffDiff act d n a + ungradedStasheffDiff act' d n a := by
  simp [ungradedStasheffDiff_def, Finset.sum_add_distrib]

/-- The product terms of a sum of families are the sums of their product terms. -/
theorem ungradedStasheffMul_add
    (act' : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V)
    (n : ℕ) (a : Fin n → A) :
    ungradedStasheffMul (fun k => act k + act' k) n a =
      ungradedStasheffMul act n a + ungradedStasheffMul act' n a := by
  cases n with
  | zero => simp
  | succ n => simp [ungradedStasheffMul_succ, Finset.sum_add_distrib]

/-- The product terms of a family composed with a linear map are the images of its product terms. -/
theorem ungradedStasheffMul_compMultilinearMap {W : Type*} [AddCommGroup W] [Module R W]
    (L : V →ₗ[R] W) (n : ℕ) (a : Fin n → A) :
    ungradedStasheffMul (fun k => L.compMultilinearMap (act k)) n a =
      L (ungradedStasheffMul act n a) := by
  cases n with
  | zero => simp
  | succ n => simp [ungradedStasheffMul_succ]

/-- The product terms of two tuples of equal lengths with equal entries agree. -/
theorem ungradedStasheffMul_congr {m n : ℕ} (h : m = n) {b : Fin m → A} {a : Fin n → A}
    (hab : ∀ l, b l = a (Fin.cast h l)) :
    ungradedStasheffMul act m b = ungradedStasheffMul act n a := by
  subst h
  congr 1
  exact funext hab

end StasheffTerms

section StasheffTermsApply

variable {N : Type*} [AddCommGroup N] [Module R N]
  (act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N))

theorem ungradedStasheffDiff_apply (d : A →ₗ[R] A) (n : ℕ) (a : Fin n → A) (m : M) :
    ungradedStasheffDiff act d n a m = ∑ l : Fin n, act n (Function.update a l (d (a l))) m :=
  LinearMap.sum_apply _ _ _

theorem ungradedStasheffMul_zero_apply (a : Fin 0 → A) (m : M) :
    ungradedStasheffMul act 0 a m = 0 :=
  (rfl)

theorem ungradedStasheffMul_succ_apply (n : ℕ) (a : Fin (n + 1) → A) (m : M) :
    ungradedStasheffMul act (n + 1) a m =
      ∑ l : Fin n, act n (Fin.contractNth l.castSucc (· * ·) a) m :=
  LinearMap.sum_apply _ _ _

/-- Evaluated at a module input {lean}`m`, the differential terms of {lean}`act` are the
differential terms of any family {lean}`g` that agrees with {lean}`act` evaluated at {lean}`m`. -/
theorem ungradedStasheffDiff_apply_eq_of_apply_eq
    (g : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) N) {m : M}
    (hg : ∀ k a, act k a m = g k a) (d : A →ₗ[R] A) (n : ℕ) (a : Fin n → A) :
    ungradedStasheffDiff act d n a m = ungradedStasheffDiff g d n a := by
  rw [ungradedStasheffDiff_apply, ungradedStasheffDiff_def]
  simp only [hg]

/-- Evaluated at a module input {lean}`m`, the product terms of {lean}`act` are the product terms of
any family {lean}`g` that agrees with {lean}`act` evaluated at {lean}`m`. -/
theorem ungradedStasheffMul_apply_eq_of_apply_eq
    (g : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) N) {m : M}
    (hg : ∀ k a, act k a m = g k a) (n : ℕ) (a : Fin n → A) :
    ungradedStasheffMul act n a m = ungradedStasheffMul g n a := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ungradedStasheffMul_succ_apply, ungradedStasheffMul_succ]
    simp only [hg]

end StasheffTermsApply

/-! ### The relations as multilinear maps -/

section StasheffMultilinear

variable (act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M))

/-- The *composite terms* of the $`A_\infty` relation of length {lean}`n`,
$`\sum_{i + j = n} m_{j+1}(m_{i+1}(\cdot, a_1, \ldots, a_i), a_{i+1}, \ldots, a_n)`, as a
multilinear map in the algebra inputs ({forward}`TauCeti.ungradedStasheffCompMultilinear_apply`). -/
noncomputable def ungradedStasheffCompMultilinear (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M) :=
  ∑ k : Fin (n + 1), (act (n - k)).compSplit (act k) (by omega)

@[simp]
theorem ungradedStasheffCompMultilinear_apply (n : ℕ) (a : Fin n → A) (m : M) :
    ungradedStasheffCompMultilinear act n a m = ungradedStasheffComp act n a m := by
  simp only [ungradedStasheffCompMultilinear, _root_.sum_apply, LinearMap.sum_apply,
    MultilinearMap.compSplit_apply, ungradedStasheffComp_def]

end StasheffMultilinear

/-! The differential and product terms are multilinear for a family with values in any module $`V`:
in the $`R`-linear maps from $`M` to $`N` for the relations of a morphism
({name (scope := "TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded")}`TauCeti.UngradedAInfinityRightModuleHom`),
and in matrices for the structure relations of a type $`DA` bimodule
({name (scope := "TauCeti.LowDimTopology.Bordered.TypeDA.Basic")}`TauCeti.TypeDAStructure`). -/

section StasheffTermsMultilinear

variable {V : Type*} [AddCommGroup V] [Module R V]
  (act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V)
  (d : A →ₗ[R] A)

/-- The *differential terms* of the $`A_\infty` relation of length {lean}`n`,
$`\sum_l m_{n+1}(\cdot, a_1, \ldots, d a_l, \ldots, a_n)`, as a multilinear map in the algebra
inputs ({forward}`TauCeti.ungradedStasheffDiffMultilinear_apply`). -/
noncomputable def ungradedStasheffDiffMultilinear (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V :=
  ∑ l : Fin n, (act n).compLinearMap (Function.update (fun _ => LinearMap.id) l d)

@[simp]
theorem ungradedStasheffDiffMultilinear_apply (n : ℕ) (a : Fin n → A) :
    ungradedStasheffDiffMultilinear act d n a = ungradedStasheffDiff act d n a := by
  simp only [ungradedStasheffDiffMultilinear, _root_.sum_apply,
    MultilinearMap.compLinearMap_apply, ungradedStasheffDiff_def]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  funext i
  by_cases h : i = l
  · subst h; simp
  · simp [h]

/-- The *product terms* of the $`A_\infty` relation of length {lean}`n`,
$`\sum_l m_n(\cdot, a_1, \ldots, a_l a_{l+1}, \ldots, a_n)`, as a multilinear map in the algebra
inputs ({forward}`TauCeti.ungradedStasheffMulMultilinear_apply`). -/
noncomputable def ungradedStasheffMulMultilinear : (n : ℕ) →
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V
  | 0 => 0
  | n + 1 => ∑ l : Fin n, (act n).compContractNth l

@[simp]
theorem ungradedStasheffMulMultilinear_apply (n : ℕ) (a : Fin n → A) :
    ungradedStasheffMulMultilinear act n a = ungradedStasheffMul act n a := by
  cases n with
  | zero => simp [ungradedStasheffMulMultilinear]
  | succ n => simp [ungradedStasheffMulMultilinear, ungradedStasheffMul_succ, _root_.sum_apply]

end StasheffTermsMultilinear

/-- An *ungraded $`A_\infty` right module* over the algebra {lean}`A` with differential {lean}`d`.
The operation $`\operatorname{act}(n)` is $`m_{n+1} : M \otimes A^{\otimes n} \to M`, multilinear in
the algebra inputs and linear in the module input, and the operations satisfy the $`A_\infty`
relation of every length $`n`: the composite terms {name}`TauCeti.ungradedStasheffComp`, the
differential terms {name}`TauCeti.ungradedStasheffDiff` and the product terms
{name}`TauCeti.ungradedStasheffMul` sum to zero. No sign appears: over a ring of characteristic two
these are the $`A_\infty` relations, and no characteristic is imposed by the definition itself. The
relation of length zero says that $`m_1 = \operatorname{act}(0)` squares to zero. -/
@[ext]
structure UngradedAInfinityRightModule (d : A →ₗ[R] A) (M : Type*) [AddCommGroup M]
    [Module R M] where
  /-- The operation $`m_{n+1}`, with {lean}`n` algebra inputs. -/
  act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M)
  /-- The $`A_\infty` relation of length {lean}`n`. -/
  stasheff (n : ℕ) (a : Fin n → A) (m : M) :
    ungradedStasheffComp act n a m + ungradedStasheffDiff act d n a m +
      ungradedStasheffMul act n a m = 0

namespace UngradedAInfinityRightModule

variable {d : A →ₗ[R] A} (Mm : UngradedAInfinityRightModule d M)

/-- The operation $`m_1` squares to zero: the relation of length zero. -/
@[simp]
theorem act_zero_act_zero (a b : Fin 0 → A) (m : M) : Mm.act 0 a (Mm.act 0 b m) = 0 := by
  have h := Mm.stasheff 0 a m
  rw [ungradedStasheffComp, Fin.sum_univ_one] at h
  simp only [ungradedStasheffDiff_apply, Fin.sum_univ_zero, ungradedStasheffMul_zero_apply,
    add_zero] at h
  convert h using 2
  · exact congrArg (Mm.act 0) (Subsingleton.elim _ _)
  · exact congrArg (fun c => Mm.act 0 c m) (Subsingleton.elim _ _)

/-- The operation $`m_1` squares to zero, as a linear map, so it has a homology. -/
@[simp]
theorem act_zero_comp_act_zero (a b : Fin 0 → A) : Mm.act 0 a ∘ₗ Mm.act 0 b = 0 :=
  LinearMap.ext (Mm.act_zero_act_zero a b)

/-! ### Submodules preserved by the operations -/

section Restrict

variable (P : Submodule R M) (hP : ∀ n (a : Fin n → A), ∀ m ∈ P, Mm.act n a m ∈ P)

/-- *The restriction of an $`A_\infty` module to a submodule* {lean}`P` preserved by every
operation: the operations of {lean}`M`, restricted to {lean}`P`, satisfy the relations of {lean}`M`
on the elements of {lean}`P`. -/
noncomputable def restrict : UngradedAInfinityRightModule d P where
  act n := (Mm.act n).restrictLinearMap (hP n)
  stasheff n a m := Subtype.ext <| by
    cases n with
    | zero => simp [ungradedStasheffComp_def, ungradedStasheffDiff_apply]
    | succ n =>
      simpa [ungradedStasheffComp_def, ungradedStasheffDiff_apply,
        ungradedStasheffMul_succ_apply] using Mm.stasheff (n + 1) a m

/-- The operations of the restriction of {lean}`M` to {lean}`P` are those of {lean}`M`. -/
@[simp]
theorem coe_restrict_act_apply (n : ℕ) (a : Fin n → A) (m : P) :
    ((Mm.restrict P hP).act n a m : M) = Mm.act n a m :=
  (Mm.act n).coe_restrictLinearMap_apply (hP n) a m

end Restrict

/-! ### Twisting by a Maurer–Cartan element -/

/-- The *twisted differential* $`\partial^\beta = \sum_n m_{n+1}(\cdot, \beta, \ldots, \beta)` of an
element {lean}`β` of the algebra. It is a finite sum when the operations
$`m_{n+1}(\cdot, \beta, \ldots, \beta)` vanish for large $`n`
({forward}`TauCeti.UngradedAInfinityRightModule.twistedDifferential_eq_sum`); otherwise this
{name}`finsum` is $`0` by convention. -/
noncomputable def twistedDifferential (β : A) : M →ₗ[R] M :=
  ∑ᶠ n, Mm.act n fun _ => β

theorem twistedDifferential_def (β : A) :
    Mm.twistedDifferential β = ∑ᶠ n, Mm.act n fun _ => β :=
  (rfl)

/-- When $`m_{n+1}(\cdot, \beta, \ldots, \beta)` vanishes for $`n \ge K`, the twisted differential
is the sum of the first {lean}`K` operations. -/
theorem twistedDifferential_eq_sum {β : A} {K : ℕ}
    (h : ∀ n, K ≤ n → (Mm.act n fun _ => β) = 0) :
    Mm.twistedDifferential β = ∑ n ∈ range K, Mm.act n fun _ => β := by
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  rw [Function.mem_support] at hn
  simpa using not_le.mp (mt (h n) hn)

/-- *Transporting twisted differentials along a linear equivalence.* If a linear equivalence
{lean}`e : M ≃ₗ[R] M'` carries each operation $`m_{n+1}(\cdot, \beta, \ldots, \beta)` of {lean}`Mm`
to the operation $`m_{n+1}(\cdot, \beta', \ldots, \beta')` of a module {lean}`Mm'`, possibly over
another algebra, then it carries the twisted differential $`\partial^\beta` to $`\partial^{\beta'}`.
The sums correspond term by term, finite or not. -/
theorem twistedDifferential_eq_arrowCongr {A' M' : Type*} [Ring A'] [Algebra R A']
    [AddCommGroup M'] [Module R M'] {d' : A' →ₗ[R] A'} (Mm' : UngradedAInfinityRightModule d' M')
    (e : M ≃ₗ[R] M') {β : A} {β' : A'}
    (h : ∀ n, (Mm'.act n fun _ => β') = LinearEquiv.arrowCongr e e (Mm.act n fun _ => β)) :
    Mm'.twistedDifferential β' = LinearEquiv.arrowCongr e e (Mm.twistedDifferential β) := by
  simp only [twistedDifferential_def, h]
  exact ((LinearEquiv.arrowCongr e e).toAddEquiv.map_finsum _).symm

/-- In the sum of the relations of length at most {lean}`N`, the differential terms of length $`n`
and product terms of length $`n + 1` combine into insertions of the curvature {lean}`d β + β * β`.
Only the differential terms of length {lean}`N` remain unpaired. -/
private theorem sum_sum_act_act_const (β : A) (N : ℕ) (m : M) :
    (∑ n ∈ range (N + 1), ∑ k ∈ range (n + 1),
        Mm.act (n - k) (fun _ => β) (Mm.act k (fun _ => β) m)) +
      ((∑ n ∈ range N, ∑ l : Fin n, Mm.act n (Function.update (fun _ => β) l (d β + β * β)) m) +
        ∑ l : Fin N, Mm.act N (Function.update (fun _ => β) l (d β)) m) = 0 := by
  set D : ℕ → M := fun n => ∑ l : Fin n, Mm.act n (Function.update (fun _ => β) l (d β)) m
    with hD
  set P : ℕ → M := fun n => ∑ l : Fin n, Mm.act n (Function.update (fun _ => β) l (β * β)) m
    with hP
  have h := Finset.sum_eq_zero (s := range (N + 1)) fun n _ => Mm.stasheff n (fun _ => β) m
  rw [sum_add_distrib, sum_add_distrib, sum_range_succ' (fun n =>
    ungradedStasheffMul Mm.act n (fun _ => β) m), sum_range_succ (fun n =>
    ungradedStasheffDiff Mm.act d n (fun _ => β) m)] at h
  have hcomp (n : ℕ) : ungradedStasheffComp Mm.act n (fun _ => β) m =
      ∑ k ∈ range (n + 1), Mm.act (n - k) (fun _ => β) (Mm.act k (fun _ => β) m) :=
    Fin.sum_univ_eq_sum_range (fun k => Mm.act (n - k) (fun _ => β) (Mm.act k (fun _ => β) m))
      (n + 1)
  have hdiff (n : ℕ) : ungradedStasheffDiff Mm.act d n (fun _ => β) m = D n := by
    simp only [ungradedStasheffDiff_apply, hD]
  have hmul (n : ℕ) : ungradedStasheffMul Mm.act (n + 1) (fun _ => β) m = P n := by
    simp only [ungradedStasheffMul_succ_apply, Fin.contractNth_castSucc_const, hP]
  have hDP : ∑ n ∈ range N, ∑ l : Fin n,
      Mm.act n (Function.update (fun _ => β) l (d β + β * β)) m =
        ∑ n ∈ range N, D n + ∑ n ∈ range N, P n := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [hD, hP, ← sum_add_distrib, MultilinearMap.map_update_add, LinearMap.add_apply]
  simp only [hcomp, hdiff, hmul, ungradedStasheffMul_zero_apply, add_zero] at h
  rw [hDP, ← h]
  abel

/-- Suppose $`m_{n+1}(\cdot, \beta, \ldots, \beta)` vanishes for $`n \ge K`. Then the square of the
twist, the curvature insertions at lengths below $`2 K` and the insertions of {lean}`d β` at length
$`2 K` sum to zero in any characteristic. No cutoff on tuples containing a derivative or a product
is required. -/
theorem twistedDifferential_twistedDifferential_add_sum_eq_zero {β : A} {K : ℕ}
    (hc : ∀ n, K ≤ n → (Mm.act n fun _ => β) = 0) (m : M) :
    Mm.twistedDifferential β (Mm.twistedDifferential β m) +
      ((∑ n ∈ range (2 * K), ∑ l : Fin n,
        Mm.act n (Function.update (fun _ => β) l (d β + β * β)) m) +
        ∑ l : Fin (2 * K), Mm.act (2 * K) (Function.update (fun _ => β) l (d β)) m) = 0 := by
  let f (i j : ℕ) := Mm.act j (fun _ => β) (Mm.act i (fun _ => β) m)
  have hfi (i j : ℕ) (hi : K ≤ i) : f i j = 0 := by simp [f, hc i hi]
  have hfj (i j : ℕ) (hj : K ≤ j) : f i j = 0 := by simp [f, hc j hj]
  have h := Mm.sum_sum_act_act_const β (2 * K) m
  rw [sum_range_triangle_two_mul_add_one K f hfi hfj] at h
  simpa only [Mm.twistedDifferential_eq_sum hc, LinearMap.sum_apply, map_sum, f] using h

/-- If {lean}`d β = 0` and $`\beta \cdot \beta = 0`, then $`\partial^\beta \circ \partial^\beta = 0`
in any characteristic, with no arity bound. If infinitely many of the maps
$`m_{n+1}(\cdot, \beta, \ldots, \beta)` are nonzero, {name}`twistedDifferential` is zero by the
convention for {name}`finsum`. -/
theorem twistedDifferential_twistedDifferential_of_d_eq_zero_of_mul_self_eq_zero {β : A}
    (hd : d β = 0) (hβ : β * β = 0) (m : M) :
    Mm.twistedDifferential β (Mm.twistedDifferential β m) = 0 := by
  by_cases hfin : (Function.support fun n => Mm.act n fun _ => β).Finite
  · obtain ⟨K, hK⟩ := hfin.bddAbove
    have hc (n : ℕ) (hn : K + 1 ≤ n) : (Mm.act n fun _ => β) = 0 := by
      by_contra h
      exact (Nat.not_le_of_lt hn) (hK (Function.mem_support.mpr h))
    simpa [hd, hβ] using Mm.twistedDifferential_twistedDifferential_add_sum_eq_zero hc m
  · rw [twistedDifferential_def, finsum_of_infinite_support hfin, LinearMap.zero_apply]

/-- *The square of the twisted differential is the insertion of the curvature.* Over a ring of
characteristic two, suppose that $`m_{n+1}` vanishes for $`n \ge K` on every tuple of elements of a
set {lean}`U` containing {lean}`β`, {lean}`d β` and the curvature {lean}`d β + β * β`. Then
$`\partial^\beta \circ \partial^\beta` is the sum, over $`n < K` and the $`n` slots, of
$`m_{n+1}(\cdot, \beta, \ldots, \beta, d(\beta) + \beta \cdot \beta, \beta, \ldots, \beta)`, the
curvature inserted once. In particular $`\partial^\beta` squares to zero when {lean}`β` is a
Maurer–Cartan element
({forward}`TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential`).
-/
theorem twistedDifferential_twistedDifferential_eq_sum [CharP R 2] {β : A} {U : Set A}
    (hβU : β ∈ U) (hdβU : d β ∈ U) (hcU : d β + β * β ∈ U) {K : ℕ}
    (hU : ∀ n, K ≤ n → ∀ u : Fin n → A, (∀ l, u l ∈ U) → Mm.act n u = 0) (m : M) :
    Mm.twistedDifferential β (Mm.twistedDifferential β m) =
      ∑ n ∈ range K, ∑ l : Fin n, Mm.act n (Function.update (fun _ => β) l (d β + β * β)) m := by
  have hupd {n : ℕ} (l : Fin n) {c : A} (hc : c ∈ U) (t : Fin n) :
      Function.update (fun _ => β) l c t ∈ U := by
    by_cases ht : t = l
    · subst ht; simpa using hc
    · simpa [Function.update_of_ne ht] using hβU
  have hc : ∀ n, K ≤ n → (Mm.act n fun _ => β) = 0 := fun n hn => hU n hn _ fun _ => hβU
  have hlast : ∑ l : Fin (2 * K),
      Mm.act (2 * K) (Function.update (fun _ => β) l (d β)) m = 0 :=
    sum_eq_zero fun l _ => by rw [hU _ (by omega) _ (hupd l hdβU), LinearMap.zero_apply]
  have h := Mm.twistedDifferential_twistedDifferential_add_sum_eq_zero hc m
  rw [hlast, add_zero] at h
  refine ((add_eq_zero_iff_eq_of_charTwo R).mp h).trans ?_
  refine (sum_subset (range_subset_range.mpr (by omega)) fun n _ hn => ?_).symm
  exact sum_eq_zero fun l _ => by
    rw [hU n (by simpa using hn) _ (hupd l hcU), LinearMap.zero_apply]

/-- *The twisted differential squares to zero.* Let {lean}`β` be a Maurer–Cartan element,
{lean}`d β + β * β = 0`, over a ring of characteristic two, and suppose that $`m_{n+1}` vanishes for
$`n \ge K` on every tuple of elements of a set {lean}`U` containing {lean}`β` and
$`\beta \cdot \beta`. Then $`\partial^\beta \circ \partial^\beta = 0`. For {lean}`U` the whole
algebra this is the case of a module whose operations vanish from some arity on. -/
theorem twistedDifferential_twistedDifferential [CharP R 2] {β : A} (hβ : d β + β * β = 0)
    {U : Set A} (hβU : β ∈ U) (hββU : β * β ∈ U) {K : ℕ}
    (hU : ∀ n, K ≤ n → ∀ u : Fin n → A, (∀ l, u l ∈ U) → Mm.act n u = 0) (m : M) :
    Mm.twistedDifferential β (Mm.twistedDifferential β m) = 0 := by
  -- A tuple with a zero entry is killed by multilinearity, so `0` may join `U`.
  have hU' : ∀ n, K ≤ n → ∀ u : Fin n → A, (∀ l, u l ∈ insert 0 U) → Mm.act n u = 0 := by
    intro n hn u hu
    by_cases h0 : ∃ l, u l = 0
    · obtain ⟨l, hl⟩ := h0
      exact (Mm.act n).map_coord_zero l hl
    · push Not at h0
      exact hU n hn u fun l => (hu l).resolve_left (h0 l)
  have hdβ : d β = β * β := (add_eq_zero_iff_eq_of_charTwo R).mp hβ
  rw [Mm.twistedDifferential_twistedDifferential_eq_sum (Set.mem_insert_of_mem _ hβU)
    (hdβ ▸ Set.mem_insert_of_mem _ hββU) (hβ ▸ Set.mem_insert _ _) hU' m, hβ]
  simp

/-! ### Strict units -/

section StrictUnit

variable {S : Type*} {ι : S → A}

/-- An ungraded $`A_\infty` right module is *strictly unital* for a family {lean}`ι` of elements of
the algebra, typically its idempotents, when every operation $`m_{n+1}`, $`n \ge 2`, vanishes as
soon as one of its algebra inputs is some $`\iota s`. The binary operation $`m_2(\cdot, \iota s)` is
not prescribed: over a ring of idempotents it is the action of $`\iota s`, a projection onto a
summand of {lean}`M`
({forward}`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_act_one`). -/
def IsStrictlyUnital (ι : S → A) : Prop :=
  ∀ n, 2 ≤ n → ∀ (a : Fin n → A) (i : Fin n) (s : S), a i = ι s → Mm.act n a = 0

/-- The defining property of a strictly unital module, for proving strict unitality without
unfolding the definition. -/
theorem isStrictlyUnital_iff : Mm.IsStrictlyUnital ι ↔
    ∀ n, 2 ≤ n → ∀ (a : Fin n → A) (i : Fin n) (s : S), a i = ι s → Mm.act n a = 0 :=
  Iff.rfl

variable {Mm}

/-- A strictly unital module's operations of arity at least three vanish on a unit input. -/
theorem IsStrictlyUnital.act_eq_zero (hMm : Mm.IsStrictlyUnital ι) {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → A} {i : Fin n} {s : S} (hi : a i = ι s) : Mm.act n a = 0 :=
  hMm n hn a i s hi

variable (Mm) in
/-- *$`m_1` commutes with the action of a cycle.* Over a ring of characteristic two, if
{lean}`d e = 0` then $`m_2(m_1 m, e) = m_1 (m_2(m, e))`: this is the relation of length one. -/
theorem act_one_act_zero [CharP R 2] {e : A} (he : d e = 0) (a : Fin 0 → A) (m : M) :
    Mm.act 1 (fun _ => e) (Mm.act 0 a m) = Mm.act 0 a (Mm.act 1 (fun _ => e) m) := by
  have h := Mm.stasheff 1 (fun _ => e) m
  rw [ungradedStasheffComp, ungradedStasheffDiff_apply, ungradedStasheffMul_succ_apply,
    Fin.sum_univ_succ, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero] at h
  rw [(Mm.act 1).map_coord_zero 0 (by simp [he]), LinearMap.zero_apply, add_zero] at h
  obtain rfl : a = fun _ => e := Subsingleton.elim _ _
  exact (add_eq_zero_iff_eq_of_charTwo R).mp h

/-- *The action of a unit on the output of an operation.* For a strictly unital module over a ring
of characteristic two, with {lean}`d (ι s) = 0`,
$`m_2(m_{n+2}(m, a_1, \ldots, a_{n+1}), \iota s) = m_{n+2}(m, a_1, \ldots, a_{n+1} \iota s)`. This
is the relation of length $`n + 2` with inputs $`a_1, \ldots, a_{n+1}, \iota s`: every other term
has {lean}`ι s` among the inputs of an operation of arity at least three. -/
theorem IsStrictlyUnital.act_one_act [CharP R 2] (hMm : Mm.IsStrictlyUnital ι) {s : S}
    (hs : d (ι s) = 0) {n : ℕ} (a : Fin (n + 1) → A) (m : M) :
    Mm.act 1 (fun _ => ι s) (Mm.act (n + 1) a m) =
      Mm.act (n + 1) (Function.update a (Fin.last n) (a (Fin.last n) * ι s)) m := by
  set b : Fin (n + 2) → A := Fin.snoc a (ι s) with hb
  have hbl : b (Fin.last (n + 1)) = ι s := by simp [hb]
  have hbc (l : Fin (n + 1)) : b l.castSucc = a l := by simp [hb]
  have h := Mm.stasheff (n + 2) b m
  -- Among the composite terms only `m₂(m_{n+2}(m, a), ι s)` survives.
  have hcomp : ungradedStasheffComp Mm.act (n + 2) b m =
      Mm.act 1 (fun _ => ι s) (Mm.act (n + 1) a m) := by
    rw [ungradedStasheffComp, Finset.sum_eq_single (⟨n + 1, by omega⟩ : Fin (n + 3))]
    · rw [multilinearFamily_congr Mm.act
          (h := (by simp : n + 2 - ((⟨n + 1, by omega⟩ : Fin (n + 3)) : ℕ) = 1))
          (a := fun _ => ι s) (fun l => by
            have hl := l.isLt
            simp only [Fin.val_mk] at hl
            rw [← hbl]; congr 1; ext; simp; omega),
        multilinearFamily_congr Mm.act
          (h := (rfl : ((⟨n + 1, by omega⟩ : Fin (n + 3)) : ℕ) = n + 1)) (a := a)
          (fun l => by rw [← hbc]; rfl)]
    · intro k _ hk
      have hk' : (k : ℕ) ≠ n + 1 := fun h => hk (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hk' with hlt | hgt
      · rw [hMm.act_eq_zero (i := ⟨n + 1 - k, by omega⟩) (s := s) (by omega)
          (by rw [← hbl]; congr 1; ext; simp; omega), LinearMap.zero_apply]
      · rw [hMm.act_eq_zero (n := k) (i := ⟨n + 1, by omega⟩) (s := s) (by omega)
          (by rw [← hbl]; congr 1), LinearMap.zero_apply, map_zero]
    · simp
  -- The differential terms vanish: `d (ι s) = 0`, and the unit remains in the other terms.
  have hdiff : ungradedStasheffDiff Mm.act d (n + 2) b m = 0 := by
    rw [ungradedStasheffDiff_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l = Fin.last (n + 1)
    · subst hl
      rw [(Mm.act (n + 2)).map_coord_zero (Fin.last (n + 1)) (by simp [hbl, hs]),
        LinearMap.zero_apply]
    · rw [hMm.act_eq_zero (i := Fin.last (n + 1)) (s := s) (by omega)
        (by rw [Function.update_of_ne (Ne.symm hl), hbl]), LinearMap.zero_apply]
  -- Among the product terms only the product `aₙ₊₁ * ι s` of the last two inputs survives.
  have hmul : ungradedStasheffMul Mm.act (n + 2) b m =
      Mm.act (n + 1) (Function.update a (Fin.last n) (a (Fin.last n) * ι s)) m := by
    rw [ungradedStasheffMul_succ_apply, Finset.sum_eq_single (Fin.last n)]
    · congr 2
      funext k
      by_cases hk : k = Fin.last n
      · subst hk
        rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Function.update_self, hbc, Fin.succ_last,
          hbl]
      · have hk' : (k : ℕ) < n := Fin.val_lt_last hk
        rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using hk'), hbc,
          Function.update_of_ne hk]
    · intro l _ hl
      have hl' : (l : ℕ) < n := Fin.val_lt_last hl
      rw [hMm.act_eq_zero (i := Fin.last n) (s := s) (by omega)
        (by rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using hl'), Fin.succ_last, hbl]),
        LinearMap.zero_apply]
    · simp
  rw [hcomp, hdiff, hmul, add_zero] at h
  exact (add_eq_zero_iff_eq_of_charTwo R).mp h

/-- For a strictly unital module over a ring of characteristic two, the action
$`m_2(\cdot, \iota s)` of an idempotent cycle {lean}`ι s` is a projection. -/
theorem IsStrictlyUnital.act_one_act_one [CharP R 2] (hMm : Mm.IsStrictlyUnital ι) {s : S}
    (hs : d (ι s) = 0) (hss : IsIdempotentElem (ι s)) (m : M) :
    Mm.act 1 (fun _ => ι s) (Mm.act 1 (fun _ => ι s) m) = Mm.act 1 (fun _ => ι s) m := by
  rw [hMm.act_one_act hs (n := 0), hss.eq]
  congr 2
  funext l
  rw [Fin.fin_one_eq_zero l]
  simp

/-- *Twisting preserves the summand of a unit.* For a strictly unital module over a ring of
characteristic two, with {lean}`d (ι s) = 0`, if {lean}`β * ι s = β` and $`m_2(m, \iota s) = m`,
then also $`m_2(\partial^\beta m, \iota s) = \partial^\beta m`. -/
theorem IsStrictlyUnital.act_one_twistedDifferential [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    {s : S} (hs : d (ι s) = 0) {β : A} (hβ : β * ι s = β) {m : M}
    (hm : Mm.act 1 (fun _ => ι s) m = m) :
    Mm.act 1 (fun _ => ι s) (Mm.twistedDifferential β m) = Mm.twistedDifferential β m := by
  rw [twistedDifferential_def]
  by_cases hfin : (Function.support fun n => Mm.act n fun _ => β).Finite
  · rw [finsum_eq_sum _ hfin, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    cases n with
    | zero => rw [Mm.act_one_act_zero hs, hm]
    | succ n => rw [hMm.act_one_act hs, hβ, Function.update_eq_self]
  · rw [finsum_of_infinite_support hfin, LinearMap.zero_apply, map_zero]

/-- The restriction of a strictly unital module to a submodule is strictly unital. -/
theorem IsStrictlyUnital.restrict (hMm : Mm.IsStrictlyUnital ι) (P : Submodule R M)
    (hP : ∀ n (a : Fin n → A), ∀ m ∈ P, Mm.act n a m ∈ P) :
    (Mm.restrict P hP).IsStrictlyUnital ι := fun _ hn _ _ _ hi =>
  LinearMap.ext fun _ => Subtype.ext (by simp [hMm.act_eq_zero hn hi])

end StrictUnit

end UngradedAInfinityRightModule

/-! ### Differential modules as $`A_\infty` modules -/

namespace IsUngradedDGRightModule

variable [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The operations of a differential right module: $`m_1` = {lean}`dM`, $`m_2` is the right action
and $`m_{n+1} = 0` for $`n \ge 2`. -/
private noncomputable def dgAct (dM : M →ₗ[R] M) :
    (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) _ dM
  | 1 => MultilinearMap.ofSubsingleton (RingHom.id R) A (M →ₗ[R] M) 0
    ((Algebra.lsmul R R M).toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap)
  | _ + 2 => 0

private theorem dgAct_apply_of_eq_zero (dM : M →ₗ[R] M) {n : ℕ} (hn : n = 0) (a : Fin n → A)
    (m : M) : dgAct (R := R) dM n a m = dM m := by
  subst hn
  rfl

private theorem dgAct_apply_of_eq_one (dM : M →ₗ[R] M) {n : ℕ} (hn : n = 1) (a : Fin n → A)
    (m : M) : dgAct (R := R) dM n a m = op (a ⟨0, by omega⟩) • m := by
  subst hn
  rfl

private theorem dgAct_eq_zero_of_two_le (dM : M →ₗ[R] M) {n : ℕ} (hn : 2 ≤ n) :
    dgAct (R := R) (A := A) dM n = 0 := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rfl

private theorem dgAct_apply_of_two_le (dM : M →ₗ[R] M) {n : ℕ} (hn : 2 ≤ n) (a : Fin n → A)
    (m : M) : dgAct (R := R) dM n a m = 0 := by
  rw [dgAct_eq_zero_of_two_le dM hn]
  rfl

variable {d : A →ₗ[R] A} {dM : M →ₗ[R] M}

/-- *A differential right module is an $`A_\infty` module*, over a ring of characteristic two: its
operations are $`m_1` = {lean}`dM`, the right action $`m_2(m, a) = m \cdot a` and $`m_{n+1} = 0` for
$`n \ge 2`. The $`A_\infty` relation of length one is the Leibniz rule, that of length two is
associativity of the action, and the others hold trivially. -/
noncomputable def toUngradedAInfinityRightModule [CharP R 2]
    (hM : IsUngradedDGRightModule d dM) : UngradedAInfinityRightModule d M where
  act := dgAct dM
  stasheff n a m := by
    have h2 (x : M) : x + x = 0 := add_self_eq_zero_of_charTwo R x
    match n with
    | 0 =>
      simp [ungradedStasheffComp, ungradedStasheffDiff_apply, dgAct_apply_of_eq_zero, hM.map_map]
    | 1 =>
      simp only [ungradedStasheffComp, ungradedStasheffDiff_apply, Fin.sum_univ_succ,
        Fin.sum_univ_zero, ungradedStasheffMul_succ_apply, dgAct_apply_of_eq_zero,
        dgAct_apply_of_eq_one, Fin.val_zero, Fin.val_succ, Nat.sub_zero, Nat.sub_self, add_zero,
        Fin.zero_eta, Function.update_self, hM.map_smul, Fin.isValue]
      calc _ = (op (a 0) • dM m + op (a 0) • dM m) + (op (d (a 0)) • m + op (d (a 0)) • m) := by
            abel
        _ = 0 := by rw [h2, h2, add_zero]
    | 2 =>
      have hmul : Fin.contractNth 0 (· * ·) a 0 = a 0 * a 1 := by
        rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.castSucc_zero, Fin.succ_zero_eq_one]
      simp only [ungradedStasheffComp, ungradedStasheffDiff_apply, Fin.sum_univ_succ,
        Fin.sum_univ_zero, ungradedStasheffMul_succ_apply, dgAct_apply_of_eq_zero,
        dgAct_apply_of_eq_one, Fin.val_zero, Fin.val_succ, Nat.sub_zero, Fin.isValue,
        dgAct_apply_of_two_le dM (le_refl 2), map_zero, add_zero, zero_add, Fin.zero_eta, hmul,
        Fin.castSucc_zero, Fin.mk_one]
      rw [op_mul, mul_smul, h2]
    | n + 3 =>
      have hcomp : ungradedStasheffComp (dgAct dM) (n + 3) a m = 0 := sum_eq_zero fun k _ => by
        rcases le_or_gt 2 (k : ℕ) with hk | hk
        · rw [dgAct_apply_of_two_le dM hk, map_zero]
        · exact dgAct_apply_of_two_le dM (by omega) _ _
      have hdiff : ungradedStasheffDiff (dgAct dM) d (n + 3) a m = 0 := by
        rw [ungradedStasheffDiff_apply]
        exact sum_eq_zero fun l _ => dgAct_apply_of_two_le dM (by omega) _ _
      have hmul : ungradedStasheffMul (dgAct dM) (n + 3) a m = 0 := by
        rw [ungradedStasheffMul_succ_apply]
        exact sum_eq_zero fun l _ => dgAct_apply_of_two_le dM (by omega) _ _
      rw [hcomp, hdiff, hmul, add_zero, add_zero]

/-- The operation $`m_1` of a differential module viewed as an $`A_\infty` module is its
differential. -/
@[simp]
theorem toUngradedAInfinityRightModule_act_zero [CharP R 2] (hM : IsUngradedDGRightModule d dM)
    (a : Fin 0 → A) (m : M) : hM.toUngradedAInfinityRightModule.act 0 a m = dM m :=
  (rfl)

/-- The operation $`m_2` of a differential module viewed as an $`A_\infty` module is its right
action. -/
@[simp]
theorem toUngradedAInfinityRightModule_act_one [CharP R 2] (hM : IsUngradedDGRightModule d dM)
    (a : Fin 1 → A) (m : M) : hM.toUngradedAInfinityRightModule.act 1 a m = op (a 0) • m :=
  (rfl)

/-- The operations $`m_{n+1}`, $`n \ge 2`, of a differential module viewed as an $`A_\infty` module
vanish.
-/
@[simp]
theorem toUngradedAInfinityRightModule_act_add_two [CharP R 2]
    (hM : IsUngradedDGRightModule d dM) (n : ℕ) :
    hM.toUngradedAInfinityRightModule.act (n + 2) = 0 :=
  (rfl)

/-- The operations $`m_{k+1}` of a differential module viewed as an $`A_\infty` module vanish from
arity $`k = 2` on. -/
theorem toUngradedAInfinityRightModule_act_eq_zero_of_two_le [CharP R 2]
    (hM : IsUngradedDGRightModule d dM) {k : ℕ} (hk : 2 ≤ k) :
    hM.toUngradedAInfinityRightModule.act k = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact hM.toUngradedAInfinityRightModule_act_add_two n

/-- A differential module viewed as an $`A_\infty` module is strictly unital for every family of
elements: its operations $`m_{n+1}`, $`n \ge 2`, vanish. -/
theorem isStrictlyUnital_toUngradedAInfinityRightModule [CharP R 2]
    (hM : IsUngradedDGRightModule d dM) {S : Type*} (ι : S → A) :
    hM.toUngradedAInfinityRightModule.IsStrictlyUnital ι := by
  refine (UngradedAInfinityRightModule.isStrictlyUnital_iff _).2 fun n hn a _ _ _ => ?_
  rw [hM.toUngradedAInfinityRightModule_act_eq_zero_of_two_le hn, zero_apply]

end IsUngradedDGRightModule

end TauCeti
