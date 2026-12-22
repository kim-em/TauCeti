/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Module.Basic
import Mathlib.GroupTheory.Perm.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# Varying and permuting the factors of a list product in a ring

In an $`R`-algebra $`A`, the product of a list is affine in each factor. In particular, shifting one
factor $`a` by the scalar $`\operatorname{algebraMap}_{R,A}(c)` changes the product by $`c` times
the product of the list with that factor deleted. This is the step that centres one letter of a word
at a time.

A map $`\delta` of a possibly noncommutative, nonassociative semiring with cancellative addition
obeying the Leibniz rule $`\delta(a \cdot b) = \delta(a) \cdot b + a \cdot \delta(b)` sends an
ordered product $`f(0) \cdot \cdots \cdot f(n - 1)`, bracketed to the right, to the sum, over the
positions $`k`, of the same product with the factor $`f(k)` replaced by $`\delta(f(k))`. The rule
covers both a derivation of a commutative ring and the inner derivation $`[a, -]` of an associative
ring, which is how the commutator with a Lie generator acts on a word in a universal enveloping
algebra.

Expanding the $`n`-th power of a finite sum in a noncommutative semiring gives one ordered
product for every word of length $`n` in the summands.

A ring homomorphism sending each scalar $`c i \cdot 1` to $`d i \cdot 1` carries the ordered product
$`(M_0 - c_0 \cdot 1) \cdots (M_{m-1} - c_{m-1} \cdot 1)` to the ordered product of the images, as
for a change of coefficients of matrices.

If the factors of an ordered product $`x(0) \cdot \cdots \cdot x(n - 1)` pairwise anticommute,
permuting them multiplies the product by the sign of the permutation. The factors need not square to
zero, so this covers graded-commutative rings such as Milnor K-theory, where a product with a
repeated factor can be nonzero. A factor that anticommutes with all the others and does square to
zero, such as a generator of an exterior algebra, kills every product in which it occurs twice.

## Main results

* {forward}`List.prod_append_sub_algebraMap_cons`:
  $`\operatorname{prod}(l_1 \mathbin{++} (a - \operatorname{algebraMap}_{R,A}(c)) :: l_2) = \operatorname{prod}(l_1 \mathbin{++} a :: l_2) - c \cdot \operatorname{prod}(l_1 \mathbin{++} l_2)`.
* {forward}`TauCeti.map_prod_ofFn_of_leibniz`: the Leibniz rule for an ordered product of $`n`
  factors.
* {forward}`TauCeti.map_list_prod_ofFn_sub_smul_one`: a ring homomorphism sending each
  $`c i \cdot 1` to $`d i \cdot 1` maps $`\prod (M(i) - c(i) \cdot 1)` to
  $`\prod (\varphi(M(i)) - d(i) \cdot 1)`, in order.
* {forward}`List.prod_ofFn_comp_swap_castSucc_succ`: interchanging two neighbouring anticommuting
  factors negates the product.
* {forward}`List.prod_ofFn_comp_perm`: for pairwise anticommuting factors,
  $`\operatorname{prod}(\operatorname{ofFn}(x \circ \sigma)) = \operatorname{sign}(\sigma) \cdot \operatorname{prod}(\operatorname{ofFn}(x))`.
* {forward}`List.mul_prod_ofFn_comp_succAbove`: for pairwise anticommuting factors, moving $`x(j)`
  from the front of the product of the others to its position $`j` costs the sign $`(-1)^j`.
* {forward}`List.prod_mul_eq_neg_one_pow_length_smul_mul`: moving a factor $`y` that anticommutes
  with every member of $`l` past the product of $`l` costs the sign
  $`(-1)^{\operatorname{length}(l)}`.
* {forward}`List.prod_mul_eq_zero_of_mem`, {forward}`List.prod_mul_prod_eq_zero_of_mem`: a
  square-zero factor $`y` anticommuting with the others and occurring twice kills the product.
* {forward}`TauCeti.sum_pow_eq_sum_prod_ofFn`: in a noncommutative semiring,
  $`\left(\sum_i f(i)\right)^n` is the sum over all words $`w : \operatorname{Fin}(n) \to \iota` of
  the ordered products $`f(w(0)) \cdot \cdots \cdot f(w(n - 1))`.
-/

public section

namespace List

section Algebra

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- Shifting the factor {lean}`a` of the product of $`l_1 ++ a :: l_2` by the scalar
{lean}`algebraMap R A c` subtracts {lean}`c` times the product of $`l_1 ++ l_2`. -/
theorem prod_append_sub_algebraMap_cons (l₁ l₂ : List A) (a : A) (c : R) :
    (l₁ ++ (a - algebraMap R A c) :: l₂).prod = (l₁ ++ a :: l₂).prod - c • (l₁ ++ l₂).prod := by
  simp only [prod_append, prod_cons, sub_mul, mul_sub, Algebra.smul_def, Algebra.left_comm _ c]

end Algebra

section Anticommute

variable {A : Type*} [Ring A]

/-- Interchanging two neighbouring factors that anticommute negates the ordered product of a
tuple in a ring. -/
theorem prod_ofFn_comp_swap_castSucc_succ {n : ℕ} (x : Fin (n + 1) → A) (i : Fin n)
    (hx : x i.castSucc * x i.succ = -(x i.succ * x i.castSucc)) :
    (ofFn (x ∘ Equiv.swap i.castSucc i.succ)).prod = -(ofFn x).prod := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have hk (k : Fin n) : Equiv.swap (0 : Fin (n + 2)) (Fin.succ 0) k.succ.succ = k.succ.succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ((Fin.succ_injective _).ne
          (Fin.succ_ne_zero _))
      simp only [Fin.castSucc_zero, ofFn_succ, prod_cons, Function.comp_apply, hk,
        Equiv.swap_apply_left, Equiv.swap_apply_right, ← mul_assoc] at hx ⊢
      rw [hx, neg_mul, neg_neg]
    | succ j =>
      rw [← Fin.succ_castSucc] at hx ⊢
      rw [ofFn_succ, ofFn_succ (f := x), prod_cons, prod_cons, ← mul_neg,
        ← ih (fun k ↦ x k.succ) j hx]
      simp only [Function.comp_def,
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm,
        (Fin.succ_injective _).swap_apply]

/-- *Permuting anticommuting factors.* If the members of a tuple {lean}`x` in a ring pairwise
anticommute, then permuting the factors of the ordered product $`x(0) \cdot \cdots \cdot x(n - 1)`
multiplies it by the sign of the permutation. Equal members are not required to square to zero: the
hypothesis $`x(i) \cdot x(j) = -(x(j) \cdot x(i))` is only imposed for distinct indices $`i \ne j`.
-/
theorem prod_ofFn_comp_perm {n : ℕ} {x : Fin n → A}
    (hx : ∀ i j, i ≠ j → x i * x j = -(x j * x i)) (σ : Equiv.Perm (Fin n)) :
    (ofFn (x ∘ σ)).prod = Equiv.Perm.sign σ • (ofFn x).prod := by
  cases n with
  | zero => simp [Subsingleton.elim σ 1]
  | succ n =>
    have hσ := (Equiv.Perm.mclosure_swap_castSucc_succ n).ge (Submonoid.mem_top σ)
    induction hσ using Submonoid.closure_induction generalizing x with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      rw [prod_ofFn_comp_swap_castSucc_succ x i (hx _ _ (Fin.castSucc_lt_succ (i := i)).ne),
        Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne, Units.neg_smul, one_smul]
    | one => simp
    | mul σ τ _ _ hσ hτ =>
      have hxσ : ∀ i j, i ≠ j → (x ∘ σ) i * (x ∘ σ) j = -((x ∘ σ) j * (x ∘ σ) i) :=
        fun i j hij ↦ hx _ _ (σ.injective.ne hij)
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hτ hxσ, hσ hx, Equiv.Perm.sign_mul,
        mul_comm, mul_smul]

/-- *Moving a factor into place.* If the members of a tuple $`x 0, \ldots, x m` in a ring pairwise
anticommute, then moving {lean}`x j` from the front of the ordered product of the others to its
position {lean}`j` gives the sign $`(-1)^j`. -/
theorem mul_prod_ofFn_comp_succAbove {m : ℕ} {x : Fin (m + 1) → A}
    (hx : ∀ i j, i ≠ j → x i * x j = -(x j * x i)) (j : Fin (m + 1)) :
    x j * (ofFn (x ∘ j.succAbove)).prod = (-1 : ℤ) ^ (j : ℕ) • (ofFn x).prod := by
  have h := prod_ofFn_comp_perm hx j.cycleRange.symm
  rw [Equiv.Perm.sign_symm, Fin.sign_cycleRange, ofFn_succ, prod_cons] at h
  simpa [Fin.cycleRange_symm_succ, Function.comp_def, Units.smul_def] using h

/-- *Moving a factor past a product.* If {lean}`y` anticommutes with every member of a list
{lean}`l` in a ring, then moving {lean}`y` from the right of the product of {lean}`l` to its left
gives the sign {lean}`(-1) ^ l.length`. -/
theorem prod_mul_eq_neg_one_pow_length_smul_mul {l : List A} {y : A}
    (hl : ∀ a ∈ l, a * y = -(y * a)) : l.prod * y = (-1 : ℤ) ^ l.length • (y * l.prod) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [prod_cons, mul_assoc, ih fun b hb ↦ hl b (mem_cons_of_mem a hb), mul_smul_comm,
      ← mul_assoc, hl a mem_cons_self, length_cons, pow_succ, mul_comm, mul_smul]
    simp [mul_assoc]

/-- *A repeated square-zero factor kills a product.* If $`y \cdot y = 0` and {lean}`y` anticommutes
with every member of a list {lean}`l` containing it, then the product of {lean}`l` followed by
{lean}`y` vanishes. -/
theorem prod_mul_eq_zero_of_mem {l : List A} {y : A} (hy : y * y = 0)
    (hl : ∀ a ∈ l, a * y = -(y * a)) (hyl : y ∈ l) : l.prod * y = 0 := by
  induction l with
  | nil => simp at hyl
  | cons a l ih =>
    rw [prod_cons, mul_assoc]
    rcases mem_cons.1 hyl with rfl | hyl
    · rw [prod_mul_eq_neg_one_pow_length_smul_mul fun b hb ↦ hl b (mem_cons_of_mem _ hb),
        mul_smul_comm, ← mul_assoc, hy, zero_mul, smul_zero]
    · rw [ih (fun b hb ↦ hl b (mem_cons_of_mem a hb)) hyl, mul_zero]

/-- *A square-zero factor common to two products kills their product.* If $`y \cdot y = 0`,
{lean}`y` anticommutes with every member of {lean}`l₁` and {lean}`l₂`, and {lean}`y` occurs in both
lists, then {lean}`l₁.prod * l₂.prod = 0`. -/
theorem prod_mul_prod_eq_zero_of_mem {l₁ l₂ : List A} {y : A} (hy : y * y = 0)
    (hl : ∀ a ∈ l₁ ++ l₂, a * y = -(y * a)) (h₁ : y ∈ l₁) (h₂ : y ∈ l₂) :
    l₁.prod * l₂.prod = 0 := by
  obtain ⟨s, t, rfl⟩ := append_of_mem h₂
  rw [prod_append, prod_cons, ← mul_assoc, ← mul_assoc, ← prod_append,
    prod_mul_eq_zero_of_mem hy (fun a ha ↦ hl a ?_) (mem_append_left s h₁), zero_mul]
  rcases mem_append.1 ha with ha | ha
  exacts [mem_append_left _ ha, mem_append_right _ (mem_append_left _ ha)]

end Anticommute

end List

namespace TauCeti

variable {A : Type*} [NonAssocSemiring A] [IsLeftCancelAdd A]

/-- *The Leibniz rule for an ordered product.* On a semiring {lean}`A` with cancellative addition, a
map {lean}`δ` with $`\delta(a \cdot b) = \delta(a) \cdot b + a \cdot \delta(b)` sends the product
$`f(0) \cdot (f(1) \cdot \cdots \cdot f(n - 1))`, bracketed to the right as {name}`List.prod` does,
to the sum over $`k` of the same product with its $`k`-th factor replaced by $`\delta(f(k))`. For
$`n = 0` this says {lean}`δ 1 = 0`. The semiring need be neither commutative nor associative, and
{lean}`δ` need not be additive. -/
theorem map_prod_ofFn_of_leibniz (δ : A → A) (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    {n : ℕ} (f : Fin n → A) :
    δ (List.ofFn f).prod = ∑ k, (List.ofFn (Function.update f k (δ (f k)))).prod := by
  induction n with
  | zero => simpa using hδ 1 1
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, hδ, ih, Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · simp only [List.ofFn_succ, List.prod_cons, Function.update_self,
        Function.update_of_ne (Fin.succ_ne_zero _)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero k).symm]
      congr 3
      funext i
      simp only [Function.update_apply, Fin.succ_inj]

/-- A ring homomorphism {lean}`φ` sending each $`c i \cdot 1` to $`d i \cdot 1` sends the ordered
product $`(M_0 - c_0 \cdot 1) \cdot \cdots \cdot (M_{m-1} - c_{m-1} \cdot 1)` to
$`(\varphi(M_0) - d_0 \cdot 1) \cdot \cdots \cdot (\varphi(M_{m-1}) - d_{m-1} \cdot 1)`. -/
theorem map_list_prod_ofFn_sub_smul_one {R S B C Φ : Type*} [Ring R] [Ring S] [SMul B R]
    [SMul C S] [FunLike Φ R S] [RingHomClass Φ R S] (φ : Φ) {m : ℕ} (M : Fin m → R)
    {c : Fin m → B} {d : Fin m → C} (hφ : ∀ i, φ (c i • 1) = d i • 1) :
    φ (List.ofFn fun i ↦ M i - c i • 1).prod = (List.ofFn fun i ↦ φ (M i) - d i • 1).prod := by
  simp only [map_list_prod, List.map_ofFn, Function.comp_def, map_sub, hφ]

/-- *Noncommutative multinomial expansion.* In a possibly noncommutative semiring, the {lean}`n`-th
power of a finite sum {lean}`∑ i, f i` is the sum, over all words
$`w : \operatorname{Fin}(n) \to \iota`, of the ordered products
$`f(w(0)) \cdot \cdots \cdot f(w(n - 1))`. -/
theorem sum_pow_eq_sum_prod_ofFn {ι R : Type*} [Fintype ι] [Semiring R] (f : ι → R) (n : ℕ) :
    (∑ i, f i) ^ n = ∑ w : Fin n → ι, (List.ofFn fun j ↦ f (w j)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, ← (Fin.consEquiv fun _ ↦ ι).sum_comp, Fintype.sum_prod_type,
      Finset.sum_mul_sum]
    simp [Fin.consEquiv, List.ofFn_succ]

end TauCeti
