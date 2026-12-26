/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Pi
public import TauCeti.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.IsTensorProduct

import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor products of algebras and products

Mathlib's {name}`Algebra.TensorProduct.prodRight` distributes $`A \otimes_{R} (B \times C)` over the
product in the right factor. This file gives the algebra equivalence for a product in the left
factor, $`(A_1 \times A_2) \otimes_{R} B \simeq_{S} (A_1 \otimes_{R} B) \times (A_2 \otimes_{R} B)`
(an equivalence of $`S`-algebras) for an $`R`-algebra $`S` whose algebra structures on $`A_1` and
$`A_2` restrict to their given $`R`-algebra structures ($`\operatorname{IsScalarTower}(R, S, A_1)`
and $`\operatorname{IsScalarTower}(R, S, A_2)`): the algebra form of Mathlib's linear
{name}`TensorProduct.prodLeft`. It also evaluates the inverse of Mathlib's
{name}`Algebra.TensorProduct.piScalarRight`,
which is $`A \otimes_{R} (\iota \to R) \simeq_{S} (\iota \to A)`, on {name}`Pi.single` applied to
$`i` and $`x`, so that {tactic}`simp` computes the matrix entries of a base change of an algebra map
between function algebras. Finally, let $`s \colon B(k) \to A` be an $`A`-algebra map from one
factor $`B(k)` of a finite product $`\prod_k B(k)` of $`A`-algebras back to the base $`A`; it splits
the structure map $`A \to B k` (so, when $`A` and $`B(k)` are commutative rings, it gives a section
of $`\operatorname{Spec}(B(k)) \to \operatorname{Spec} A`). Base-changing the composite of $`s` with
the projection onto $`B(k)` agrees with applying Mathlib's {name}`Algebra.TensorProduct.piRight`
decomposition, projecting to coordinate $`k`, and then applying the base change of $`s`
({forward}`AlgHom.sectionBaseChange_comp_evalAlgHom`).

For a finite family the left distribution is
{forward (full := Algebra.TensorProduct.piLeft)}`piLeft`. In
$`(\prod_i A(i)) \otimes_{R} (\prod_i A(i))`, a product with an element of $`A j \otimes_{R} A j`,
placed in the $`j`-th components by {name}`Pi.single` at $`j` on both legs, is computed in
$`A j \otimes_{R} A j`.

## Main declarations

* {forward}`Algebra.TensorProduct.prodLeft`: the algebra equivalence above.
* {forward}`Algebra.TensorProduct.piScalarRight_symm_single`: the inverse of Mathlib's
  {name}`Algebra.TensorProduct.piScalarRight` on {name}`Pi.single` applied to $`i` and $`x`.
* {forward}`Algebra.TensorProduct.piLeft`:
  $`(\prod_i A(i)) \otimes_{R} B \simeq_{R} \prod_i (A(i) \otimes_{R} B)` (an equivalence of
  $`R`-algebras) for finite $`\iota`.
* {forward}`Algebra.TensorProduct.mul_map_single_single`,
  {forward}`Algebra.TensorProduct.map_single_single_mul`: in
  $`(\prod_i A(i)) \otimes_{R} (\prod_i A(i))`, a product with an element of $`A j \otimes_{R} A j`
  placed in the $`j`-th components only sees the $`j`-th components of the other factor.
* {forward}`Algebra.TensorProduct.assoc_map_single_tmul_one_mul`,
  {forward}`Algebra.TensorProduct.one_tmul_map_single_mul_assoc`: the analogous computation of the
  triple products $`(x \otimes 1)(1 \otimes y)` and $`(1 \otimes y)(x \otimes 1)` in
  $`(\prod_i A(i))^{\otimes 3}`.
* {forward}`TauCeti.isPushout_pi`: pointwise pushouts of finitely many algebras along a common map
  give a pushout of the products, since base change commutes with finite products.
* {forward}`AlgHom.sectionBaseChange_comp_evalAlgHom`: the base change of an $`A`-algebra map
  $`s \colon B(k) \to A`, composed with the projection onto $`B(k)`, through Mathlib's
  {name}`Algebra.TensorProduct.piRight`.

## Implementation notes

Instance search does not find the distributivity laws of the triple tensor power of $`\prod_i A(i)`,
so the proofs computing products there first record its semiring structure as a local instance.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

variable (R S A₁ A₂ B : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A₁]
  [Semiring A₂] [Semiring B] [Algebra R A₁] [Algebra S A₁] [IsScalarTower R S A₁] [Algebra R A₂]
  [Algebra S A₂] [IsScalarTower R S A₂] [Algebra R B]

/-- The tensor product of algebras distributes over a product in the left factor:
{lean}`(A₁ × A₂) ⊗[R] B ≃ₐ[S] (A₁ ⊗[R] B) × (A₂ ⊗[R] B)`, linear over an {lean}`R`-algebra {lean}`S`
whose algebra structures on {lean}`A₁` and {lean}`A₂` restrict to their given {lean}`R`-algebra
structures. -/
def prodLeft : (A₁ × A₂) ⊗[R] B ≃ₐ[S] (A₁ ⊗[R] B) × (A₂ ⊗[R] B) :=
  algEquivOfLinearEquivTensorProduct
    (_root_.TensorProduct.prodLeft R S A₁ A₂ B) (fun ⟨_, _⟩ ⟨_, _⟩ _ _ ↦ by simp)
    -- `(1, 1)` is `1` and `1 ⊗ₜ 1` is `1` (`Prod.mk_one_one`, `Algebra.TensorProduct.one_def`),
    -- both by `rfl`.
    (_root_.TensorProduct.prodLeft_tmul R S A₁ A₂ B 1 1 1)

variable {R S A₁ A₂ B}

/-- The linear equivalence underlying {name}`prodLeft` is Mathlib's {name}`TensorProduct.prodLeft`.
-/
@[simp]
theorem prodLeft_toLinearEquiv :
    (prodLeft R S A₁ A₂ B).toLinearEquiv = _root_.TensorProduct.prodLeft R S A₁ A₂ B := by
  rw [prodLeft]
  rfl

/-- {name}`prodLeft` sends a pure tensor {lean}`a ⊗ₜ[R] b` to the pair
{lean}`(a.1 ⊗ₜ[R] b, a.2 ⊗ₜ[R] b)`. -/
@[simp]
theorem prodLeft_tmul (a : A₁ × A₂) (b : B) :
    prodLeft R S A₁ A₂ B (a ⊗ₜ b) = (a.1 ⊗ₜ b, a.2 ⊗ₜ b) := by
  obtain ⟨a₁, a₂⟩ := a
  rw [prodLeft, algEquivOfLinearEquivTensorProduct_apply, _root_.TensorProduct.prodLeft_tmul]

/-- The first component of {forward_lean}`prodLeft z` is the tensor product of the first projection
$`A_1 \times A_2 \to A_1` with the identity on {lean}`B`, applied to {lean}`z`. -/
@[simp]
theorem prodLeft_apply_fst (z : (A₁ × A₂) ⊗[R] B) :
    (prodLeft R S A₁ A₂ B z).1 = map (AlgHom.fst S A₁ A₂) (AlgHom.id R B) z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- The second component of {forward_lean}`prodLeft z` is the tensor product of the second
projection $`A_1 \times A_2 \to A_2` with the identity on {lean}`B`, applied to {lean}`z`. -/
@[simp]
theorem prodLeft_apply_snd (z : (A₁ × A₂) ⊗[R] B) :
    (prodLeft R S A₁ A₂ B z).2 = map (AlgHom.snd S A₁ A₂) (AlgHom.id R B) z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- Splitting a binary product in the first tensor factor commutes with maps in
the second factor. -/
theorem prodLeft_map {C : Type*} [Semiring C] [Algebra R C]
    (g : B →ₐ[R] C) (x : (A₁ × A₂) ⊗[R] B) :
    prodLeft R S A₁ A₂ C (map (AlgHom.id S (A₁ × A₂)) g x) =
      Prod.map (map (AlgHom.id S A₁) g) (map (AlgHom.id S A₂) g) (prodLeft R S A₁ A₂ B x) := by
  apply Prod.ext <;>
    simp only [Prod.map_fst, Prod.map_snd, prodLeft_apply_fst, prodLeft_apply_snd,
      ← AlgHom.comp_apply, ← map_comp, AlgHom.comp_id, AlgHom.id_comp]

/-- The inverse of {name}`prodLeft` sends {lean}`(a₁ ⊗ₜ[R] b, a₂ ⊗ₜ[R] b)` to
{lean}`(a₁, a₂) ⊗ₜ[R] b`. -/
@[simp]
theorem prodLeft_symm_tmul (a₁ : A₁) (a₂ : A₂) (b : B) :
    (prodLeft R S A₁ A₂ B).symm (a₁ ⊗ₜ b, a₂ ⊗ₜ b) = (a₁, a₂) ⊗ₜ b :=
  (AlgEquiv.symm_apply_eq _).2 (prodLeft_tmul (a₁, a₂) b).symm

/-- The inverse of {name}`piScalarRight` sends {lean}`(Pi.single i x : ι → A)` to
{lean}`x ⊗ₜ[R] (Pi.single i 1 : ι → R)`: the algebra form of Mathlib's
{name}`TensorProduct.piScalarRight_symm_single`. -/
@[simp]
theorem piScalarRight_symm_single (R S A : Type*) {ι : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [Semiring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Fintype ι]
    [DecidableEq ι] (x : A) (i : ι) :
    (piScalarRight R S A ι).symm (Pi.single i x) = x ⊗ₜ Pi.single i 1 := by
  rw [AlgEquiv.symm_apply_eq]
  ext k
  simp [Pi.single_apply]

section piLeft

variable (R : Type*) {ι : Type*} (A : ι → Type*) (B : Type*) [CommSemiring R]
  [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] [Semiring B] [Algebra R B]
  [Fintype ι] [DecidableEq ι]

/-- The tensor product of algebras distributes over a finite product in the left factor:
{lean}`(∀ i, A i) ⊗[R] B ≃ₐ[R] ∀ i, A i ⊗[R] B`. This is the algebra form of Mathlib's linear
{name}`TensorProduct.piLeft`, and the left counterpart of {name}`Algebra.TensorProduct.piRight`. -/
def piLeft : (∀ i, A i) ⊗[R] B ≃ₐ[R] ∀ i, A i ⊗[R] B :=
  (Algebra.TensorProduct.comm R _ _).trans <| (Algebra.TensorProduct.piRight R R B A).trans <|
    AlgEquiv.piCongrRight fun i ↦ Algebra.TensorProduct.comm R B (A i)

variable {R A B}

/-- {name}`piLeft` sends a pure tensor {lean}`a ⊗ₜ[R] b` to the family {lean}`fun i ↦ a i ⊗ₜ[R] b`.
-/
@[simp]
theorem piLeft_tmul (a : ∀ i, A i) (b : B) :
    piLeft R A B (a ⊗ₜ b) = fun i ↦ a i ⊗ₜ b := by
  ext i
  simp [piLeft]

/-- The inverse of {name}`piLeft` sends {lean}`fun i ↦ a i ⊗ₜ[R] b` to {lean}`a ⊗ₜ[R] b`. -/
@[simp]
theorem piLeft_symm_tmul (a : ∀ i, A i) (b : B) :
    (piLeft R A B).symm (fun i ↦ a i ⊗ₜ b) = a ⊗ₜ b :=
  (AlgEquiv.symm_apply_eq _).2 (piLeft_tmul a b).symm

/-- The inverse of {name}`piLeft` sends {lean}`(Pi.single i (a ⊗ₜ[R] b) : ∀ j, A j ⊗[R] B)` to
{lean}`(Pi.single i a : ∀ j, A j) ⊗ₜ[R] b`. -/
@[simp]
theorem piLeft_symm_single (i : ι) (a : A i) (b : B) :
    (piLeft R A B).symm (Pi.single i (a ⊗ₜ b)) = Pi.single i a ⊗ₜ b := by
  rw [AlgEquiv.symm_apply_eq, piLeft_tmul]
  ext j
  exact (Pi.apply_single (fun j (x : A j) ↦ x ⊗ₜ[R] b)
    (fun _ ↦ _root_.TensorProduct.zero_tmul _ _) i a j).symm

/-- The {lean}`i`-th coordinate of {lean}`piLeft R A B x` is the image of {lean}`x` under the
coordinate projection {lean}`∀ i, A i → A i` tensored with the identity of {lean}`B`. -/
@[simp]
theorem piLeft_apply (x : (∀ i, A i) ⊗[R] B) (i : ι) :
    piLeft R A B x i = map (Pi.evalAlgHom R A i) (AlgHom.id R B) x := by
  induction x with
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- The inverse of {name}`piLeft` sends {lean}`(Pi.single i x : ∀ i, A i ⊗[R] B)` to the image of
{lean}`x` under the inclusion {lean}`A i → ∀ i, A i` tensored with the identity of {lean}`B`. -/
theorem piLeft_symm_single_eq_map (i : ι) (x : A i ⊗[R] B) :
    (piLeft R A B).symm (Pi.single i x) =
      _root_.TensorProduct.map (LinearMap.single R A i) LinearMap.id x := by
  induction x with
  | tmul a b => simp
  | add x y hx hy => simp [Pi.single_add, hx, hy]

/-- Splitting a finite product in the first tensor factor commutes with maps in
the second factor. -/
theorem piLeft_map {C : Type*} [Semiring C] [Algebra R C]
    (g : B →ₐ[R] C) (x : (∀ i, A i) ⊗[R] B) (i : ι) :
    piLeft R A C (map (AlgHom.id R (∀ i, A i)) g x) i =
      map (AlgHom.id R (A i)) g (piLeft R A B x i) := by
  simp only [piLeft_apply, ← AlgHom.comp_apply, ← map_comp, AlgHom.comp_id, AlgHom.id_comp]

end piLeft

section single

variable {R ι : Type*} {A : ι → Type*} [CommSemiring R] [∀ i, Semiring (A i)]
  [∀ i, Algebra R (A i)] [DecidableEq ι]

/-- In {lean}`(∀ i, A i) ⊗[R] (∀ i, A i)`, multiplying on the right by an element of
{lean}`A j ⊗[R] A j` placed in the {lean}`j`-th components only sees the {lean}`j`-th components of
the left factor. -/
theorem mul_map_single_single (x : (∀ i, A i) ⊗[R] (∀ i, A i)) (j : ι) (y : A j ⊗[R] A j) :
    x * _root_.TensorProduct.map (LinearMap.single R A j) (LinearMap.single R A j) y =
      _root_.TensorProduct.map (LinearMap.single R A j) (LinearMap.single R A j)
        (_root_.TensorProduct.map (LinearMap.proj j) (LinearMap.proj j) x * y) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul a b =>
    induction y using _root_.TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul c d => simp [← Pi.single_mul_right]

/-- In {lean}`(∀ i, A i) ⊗[R] (∀ i, A i)`, multiplying on the left by an element of
{lean}`A j ⊗[R] A j` placed in the {lean}`j`-th components only sees the {lean}`j`-th components of
the right factor. -/
theorem map_single_single_mul (j : ι) (y : A j ⊗[R] A j) (x : (∀ i, A i) ⊗[R] (∀ i, A i)) :
    _root_.TensorProduct.map (LinearMap.single R A j) (LinearMap.single R A j) y * x =
      _root_.TensorProduct.map (LinearMap.single R A j) (LinearMap.single R A j)
        (y * _root_.TensorProduct.map (LinearMap.proj j) (LinearMap.proj j) x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [mul_add, map_add, hx, hx']
  | tmul a b =>
    induction y using _root_.TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [add_mul, map_add, hy, hy']
    | tmul c d => simp [← Pi.single_mul_left]

/-- The {lean}`j`-th part of the triple product $`(x \otimes 1)(1 \otimes y)` in
$`(\prod_i A(i))^{\otimes 3}`, for $`x` placed in the {lean}`i`-th components and $`y` in the
{lean}`j`-th components: it is computed in {lean}`A j ⊗[R] A j ⊗[R] A j` from the {lean}`j`-th
components of $`x`. -/
theorem assoc_map_single_tmul_one_mul (i j : ι) (u : A i ⊗[R] A i) (v : A j ⊗[R] A j) :
    _root_.TensorProduct.assoc R _ _ _
        (_root_.TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i) u ⊗ₜ
          (1 : ∀ i, A i)) *
        ((1 : ∀ i, A i) ⊗ₜ _root_.TensorProduct.map (LinearMap.single R A j)
          (LinearMap.single R A j) v) =
      _root_.TensorProduct.map (LinearMap.single R A j)
        (_root_.TensorProduct.map (LinearMap.single R A j) (LinearMap.single R A j))
        (_root_.TensorProduct.assoc R _ _ _ (_root_.TensorProduct.map (LinearMap.proj j)
          (LinearMap.proj j) (_root_.TensorProduct.map (LinearMap.single R A i)
            (LinearMap.single R A i) u) ⊗ₜ (1 : A j)) * ((1 : A j) ⊗ₜ v)) := by
  let _ : Semiring ((∀ i, A i) ⊗[R] ((∀ i, A i) ⊗[R] (∀ i, A i))) := inferInstance
  induction u using _root_.TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, _root_.TensorProduct.add_tmul, add_mul, hu, hu']
  | tmul a b =>
    induction v using _root_.TensorProduct.inductionOn with
    | add v v' hv hv' => simp only [map_add, _root_.TensorProduct.tmul_add, mul_add, hv, hv']
    | tmul c d =>
      rcases eq_or_ne j i with rfl | h
      · simp [← Pi.single_mul_right]
      · simp [← Pi.single_mul_right, Pi.single_eq_of_ne h]

/-- The {lean}`j`-th part of the triple product $`(1 \otimes y)(x \otimes 1)` in
$`(\prod_i A(i))^{\otimes 3}`, for $`x` placed in the {lean}`i`-th components and $`y` in the
{lean}`j`-th components: it is computed in {lean}`A j ⊗[R] A j ⊗[R] A j` from the {lean}`j`-th
components of $`x`. -/
theorem one_tmul_map_single_mul_assoc (i j : ι) (u : A i ⊗[R] A i) (v : A j ⊗[R] A j) :
    ((1 : ∀ i, A i) ⊗ₜ _root_.TensorProduct.map (LinearMap.single R A j)
        (LinearMap.single R A j) v) *
        _root_.TensorProduct.assoc R _ _ _
          (_root_.TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i) u ⊗ₜ
            (1 : ∀ i, A i)) =
      _root_.TensorProduct.map (LinearMap.single R A j)
        (_root_.TensorProduct.map (LinearMap.single R A j) (LinearMap.single R A j))
        (((1 : A j) ⊗ₜ v) * _root_.TensorProduct.assoc R _ _ _ (_root_.TensorProduct.map
          (LinearMap.proj j) (LinearMap.proj j) (_root_.TensorProduct.map
            (LinearMap.single R A i) (LinearMap.single R A i) u) ⊗ₜ (1 : A j))) := by
  let _ : Semiring ((∀ i, A i) ⊗[R] ((∀ i, A i) ⊗[R] (∀ i, A i))) := inferInstance
  induction u using _root_.TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, _root_.TensorProduct.add_tmul, mul_add, hu, hu']
  | tmul a b =>
    induction v using _root_.TensorProduct.inductionOn with
    | add v v' hv hv' => simp only [map_add, _root_.TensorProduct.tmul_add, add_mul, hv, hv']
    | tmul c d =>
      rcases eq_or_ne j i with rfl | h
      · simp [← Pi.single_mul_left]
      · simp [← Pi.single_mul_left, Pi.single_eq_of_ne h]

end single

end Algebra.TensorProduct

namespace AlgHom

/-- For an {lean}`A`-algebra map {lean}`s : B k →ₐ[A] A` from one factor of a finite product back to
the base {lean}`A` (it splits the structure map {lean}`A → B k`; when {lean}`A` and {lean}`B k` are
commutative rings, it gives a section of $`\operatorname{Spec}(B(k)) \to \operatorname{Spec} A`),
the base change to {lean}`T` of {lean}`s` composed with the projection {lean}`Pi.evalAlgHom A B k`
is Mathlib's {name}`Algebra.TensorProduct.piRight`, followed by the projection to coordinate
{lean}`k` and the base change of {lean}`s`. -/
@[simp]
theorem sectionBaseChange_comp_evalAlgHom {A : Type*} [CommSemiring A]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {B : κ → Type*}
    [∀ k, Semiring (B k)] [∀ k, Algebra A (B k)] {k : κ} (s : B k →ₐ[A] A)
    (T : Type*) [CommSemiring T] [Algebra A T] (x : T ⊗[A] (∀ k, B k)) :
    (s.comp (Pi.evalAlgHom A B k)).sectionBaseChange T x =
      s.sectionBaseChange T (Algebra.TensorProduct.piRight A T T B x k) := by
  induction x using TensorProduct.inductionOn with
  | tmul t b => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

end AlgHom

namespace TauCeti

/-- *Pushouts commute with finite products.* If each $`S'_i` is the pushout $`R' \otimes_R S_i`,
then $`\prod_i S'_i` is the pushout $`R' \otimes_R \prod_i S_i`, for an algebra structure of
$`\prod_i S'_i` over $`\prod_i S_i` acting componentwise. The scalar tower over $`\prod_i S_i` is
stated for the action of the algebra structure, which differs syntactically from the pointwise
action {name}`Pi.smul'`. -/
theorem isPushout_pi {ι : Type*} [_root_.Finite ι] {R R' : Type*} [CommSemiring R] [CommSemiring R']
    [Algebra R R'] {S S' : ι → Type*} [∀ i, CommSemiring (S i)] [∀ i, CommSemiring (S' i)]
    [∀ i, Algebra R (S i)]
    [∀ i, Algebra R (S' i)] [∀ i, Algebra R' (S' i)] [∀ i, Algebra (S i) (S' i)]
    [∀ i, IsScalarTower R (S i) (S' i)] [∀ i, IsScalarTower R R' (S' i)]
    [Algebra (∀ i, S i) (∀ i, S' i)]
    [@IsScalarTower R (∀ i, S i) (∀ i, S' i) Algebra.toSMul Algebra.toSMul Algebra.toSMul]
    (hmap : ∀ x i, algebraMap (∀ i, S i) (∀ i, S' i) x i = algebraMap (S i) (S' i) (x i))
    [∀ i, Algebra.IsPushout R (S i) R' (S' i)] :
    Algebra.IsPushout R (∀ i, S i) R' (∀ i, S' i) := by
  have hbc := IsBaseChange.pi (S := R')
    (fun i ↦ (IsScalarTower.toAlgHom R (S i) (S' i)).toLinearMap)
    fun i ↦ (Algebra.IsPushout.symm (inferInstance : Algebra.IsPushout R (S i) R' (S' i))).out
  have heq : (IsScalarTower.toAlgHom R (∀ i, S i) (∀ i, S' i)).toLinearMap =
      LinearMap.pi fun i ↦
        (IsScalarTower.toAlgHom R (S i) (S' i)).toLinearMap ∘ₗ LinearMap.proj i :=
    LinearMap.ext fun x ↦ funext (hmap x)
  have : Algebra.IsPushout R R' (∀ i, S i) (∀ i, S' i) := ⟨heq ▸ hbc⟩
  exact this.symm

end TauCeti
