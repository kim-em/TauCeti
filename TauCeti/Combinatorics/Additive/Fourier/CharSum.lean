/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import scripts.DocRoles

set_option doc.verso true

/-!
# Character sums of finite subsets of a finite abelian group

For a finite subset $`A` of an additive monoid $`G` and a complex character
$`\psi \colon \operatorname{AddChar}(G, \mathbb{C})`, the character sum {forward}`Finset.charSum`,
$`\operatorname{charSum}(A, \psi) = \sum_{a \in A} \psi(a)`, sums $`\psi` over $`A`. Using the
conjugate Fourier convention
$`\hat{f}(\chi) = \sum_{x} f(x) \cdot \overline{\chi(x)}`, when $`G` is a finite abelian group this
equals the unnormalized Fourier coefficient of the indicator of $`A` at $`-\psi`; working
unnormalized keeps character-sum counts integral and avoids $`|G|^{-1}` factors when establishing
Parseval's identity and the nontrivial Parseval mass used to bound character-sum contributions in
additive combinatorics, such as counting three-term arithmetic progressions.

## Main definitions

* {forward}`Finset.charSum`: the character sum $`\sum_{a \in A} \psi(a)` of a finite set $`A` at
  $`\psi`.

## Main results

* {forward}`Finset.charSum_def`: defining formula
  $`\operatorname{charSum}(A, \psi) = \sum_{a \in A} \psi(a)`.
* {forward}`Finset.norm_charSum_sq_eq_sum`: for a finite additive group $`G`,
  $`\|\operatorname{charSum}(A, \psi)\|^2 = \sum_{a \in A} \sum_{b \in A} \psi(a - b)` in
  $`\mathbb{C}`.
* {forward}`Finset.sum_norm_charSum_sq`: Parseval's identity for a finite set,
  $`\sum_{\psi \colon \operatorname{AddChar}(G, \mathbb{C})} \|\operatorname{charSum}(A, \psi)\|^2 = |G| \cdot |A|`.
* {forward}`Finset.sum_erase_zero_norm_charSum_sq`: nontrivial Parseval mass,
  $`\sum_{\psi \in \operatorname{univ} \setminus \{0\}} \|\operatorname{charSum}(A, \psi)\|^2 = |G| \cdot |A| - |A|^2`.

## References

* Y. Zhao, _Graph Theory and Additive Combinatorics: Exploring Structure and Randomness_,
  Cambridge University Press, 2023, Theorem 6.1.3.
-/

public section

open scoped ComplexConjugate

namespace Finset

/-- The character sum {lean}`∑ a ∈ A, ψ a` of a finite set {lean}`A` at an additive character
{lean}`ψ`; when {lean}`G` is a finite abelian group, this is the unnormalized Fourier coefficient of
the indicator of {lean}`A` at $`-\psi` under the conjugate convention
$`\hat{f}(\chi) = \sum_{x} f(x) \cdot \overline{\chi(x)}`. -/
def charSum {G : Type*} [AddMonoid G] (A : Finset G) (ψ : AddChar G ℂ) : ℂ :=
  ∑ a ∈ A, ψ a

/-- Defining formula for {name}`Finset.charSum`. -/
theorem charSum_def {G : Type*} [AddMonoid G] (A : Finset G) (ψ : AddChar G ℂ) :
    charSum A ψ = ∑ a ∈ A, ψ a := by
  rfl

/-- The character sum of the empty set is zero. -/
@[simp]
theorem charSum_empty {G : Type*} [AddMonoid G] (ψ : AddChar G ℂ) :
    charSum (∅ : Finset G) ψ = 0 := by
  rw [charSum_def, sum_empty]

/-- The character sum of a singleton {lean}`({a} : Finset G)` at {lean}`ψ` is {lean}`ψ a`. -/
@[simp]
theorem charSum_singleton {G : Type*} [AddMonoid G] (a : G) (ψ : AddChar G ℂ) :
    charSum ({a} : Finset G) ψ = ψ a := by
  rw [charSum_def, sum_singleton]

/-- Inserting a fresh element adds its character value to {name}`charSum`. -/
@[simp]
theorem charSum_insert {G : Type*} [AddMonoid G] [DecidableEq G] {a : G} {A : Finset G}
    (ha : a ∉ A) (ψ : AddChar G ℂ) :
    charSum (insert a A) ψ = ψ a + charSum A ψ := by
  rw [charSum_def, sum_insert ha, charSum_def]

/-- The character sum of {lean}`A` at the trivial character is {lean}`#A`. -/
@[simp]
theorem charSum_zero {G : Type*} [AddMonoid G] (A : Finset G) :
    charSum A (0 : AddChar G ℂ) = #A := by
  rw [charSum_def]
  simp

/-- For a finite abelian group {lean}`G`, negating the character conjugates the character sum. -/
@[simp]
theorem charSum_neg {G : Type*} [AddCommGroup G] [Finite G] (A : Finset G) (ψ : AddChar G ℂ) :
    charSum A (-ψ) = conj (charSum A ψ) := by
  rw [charSum_def, charSum_def, map_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [AddChar.neg_apply, AddChar.map_neg_eq_conj]

/-- For a finite additive group {lean}`G`, the squared modulus of {lean}`charSum A ψ` expands as the
double sum {lean}`∑ a ∈ A, ∑ b ∈ A, ψ (a - b)`. -/
theorem norm_charSum_sq_eq_sum {G : Type*} [AddGroup G] [Finite G] (A : Finset G)
    (ψ : AddChar G ℂ) :
    (‖charSum A ψ‖ : ℂ) ^ 2 = ∑ a ∈ A, ∑ b ∈ A, ψ (a - b) := by
  rw [← Complex.mul_conj', charSum_def, map_sum, sum_mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul,
    sub_eq_add_neg]

/-- *Parseval's identity for a finite set*: for every finite subset {lean}`A` of a finite abelian
group {lean}`G`,
$`\sum_{\psi \colon \operatorname{AddChar}(G, \mathbb{C})} \|\operatorname{charSum}(A, \psi)\|^2 = |G| \cdot |A|`.
-/
theorem sum_norm_charSum_sq {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖charSum A ψ‖ ^ 2 = (Fintype.card G : ℝ) * #A := by
  classical
  refine Complex.ofReal_injective ?_
  push_cast
  simp_rw [norm_charSum_sq_eq_sum]
  have hprod (ψ : AddChar G ℂ) :
      ∑ a ∈ A, ∑ b ∈ A, ψ (a - b) = ∑ p ∈ A ×ˢ A, ψ (p.1 - p.2) :=
    (sum_product' A A fun a b ↦ ψ (a - b)).symm
  simp_rw [hprod, AddChar.sum_sum_apply_eq_card_mul_card_filter]
  have hcard : #{p ∈ A ×ˢ A | p.1 - p.2 = 0} = #A := by
    rw [← diag_card A, diag_eq_filter]
    exact congrArg card (filter_congr fun _ _ ↦ sub_eq_zero)
  rw [hcard]

/-- *Nontrivial Parseval mass*: the sum of $`\|\operatorname{charSum}(A, \psi)\|^2` over nontrivial
characters $`\psi` equals $`|G| \cdot |A| - |A|^2`. -/
theorem sum_erase_zero_norm_charSum_sq {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    ∑ ψ ∈ univ.erase (0 : AddChar G ℂ), ‖charSum A ψ‖ ^ 2 =
      (Fintype.card G : ℝ) * #A - (#A : ℝ) ^ 2 := by
  classical
  have h := sum_norm_charSum_sq A
  rw [← add_sum_erase _ _ (mem_univ (0 : AddChar G ℂ)), charSum_zero,
    Complex.norm_natCast] at h
  linarith

end Finset
