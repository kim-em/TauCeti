/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Piecewise
public import Mathlib.InformationTheory.Hamming
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.InformationTheory.Hamming
import scripts.DocRoles

set_option doc.verso true

/-!
# The discrete cube

The vertices of the discrete cube of dimension $`k` are the tuples
{forward_lean (ns := TauCeti.DiscreteCube)}`(ω : Fin k → Bool)`, the value {name}`true` standing for
the digit $`1`; most of this file allows an arbitrary finite index type $`\iota` in place of
{forward_lean}`Fin k`. The weight $`|\omega|` of a vertex, its number of coordinates equal to
{name}`true`, is Mathlib's $`\operatorname{hammingNorm}(\omega)` ({name}`Bool` is a Boolean ring
with {lean}`0 = false`), and the vertex {lean}`fun _ ↦ false` is $`0`. This file defines the data
attached to a vertex through which Gowers norms and box norms are written:

* {forward}`TauCeti.DiscreteCube.conjPow` ω, the ring endomorphism $`C^{|\omega|}` of $`\mathbb{C}`,
  which is complex conjugation when $`|\omega|` is odd and the identity when $`|\omega|` is even;
* $`\operatorname{shift}(\omega, h) = \sum_{i,\ \omega(i)} h(i)`, written $`\omega \cdot h`, an
  additive monoid homomorphism in $`h : \iota \to G`;
* {forward}`TauCeti.DiscreteCube.select` ω x⁰ x¹, the point of a product $`\prod_{i} X(i)` whose
  $`i`-th coordinate is $`x^1 i` when $`\omega i` and $`x^0 i` otherwise.

With these, the $`2^k`-th power of the Gowers $`U^k` norm of $`f : G \to \mathbb{C}` is the average
over $`x : G` and {forward_lean (ns := TauCeti.DiscreteCube)}`(h : Fin k → G)` of
$`\prod_{\omega} \operatorname{conjPow}(\omega, f(x + \operatorname{shift}(\omega, h)))`, and the
$`2^k`-th power of the box norm of $`F : \left(\prod_{i} X(i)\right) \to \mathbb{C}` is the average
over $`x^0, x^1` of
$`\prod_{\omega} \operatorname{conjPow}(\omega, F(\operatorname{select}(\omega, x^0, x^1)))`.

Inductive arguments split the cube {forward_lean}`Fin (k + 1) → Bool` along its first coordinate: a
product over the cube is the product of the two halves {forward_lean}`Fin.cons false ω` and
{forward_lean}`Fin.cons true ω` ({forward}`TauCeti.DiscreteCube.prod_cons`), and
{forward (full := TauCeti.DiscreteCube.conjPow)}`conjPow`,
{forward (full := TauCeti.DiscreteCube.shift)}`shift` and
{forward (full := TauCeti.DiscreteCube.select)}`select` are computed on {forward_lean}`Fin.cons b ω`
from their values on $`\omega` ({forward}`TauCeti.DiscreteCube.conjPow_cons`,
{forward}`TauCeti.DiscreteCube.shift_cons`, {forward}`TauCeti.DiscreteCube.select_cons`), as the
weight is by {name}`TauCeti.hammingNorm_cons`.

## References

* W. T. Gowers, _A new proof of Szemerédi's theorem_, Geom. Funct. Anal. 11 (2001) 465–588.
* B. Green and T. Tao, _Linear equations in primes_, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B.
-/

public section

open Finset ComplexConjugate

namespace TauCeti.DiscreteCube

/-! ### Splitting the cube along its first coordinate -/

/-- A product over the vertices of the cube {lean}`Fin (k + 1) → Bool` is the product over the half
whose first coordinate is {name}`false` times the product over the half whose first coordinate is
{name}`true`. -/
@[to_additive /-- A sum over the vertices of the cube {lean}`Fin (k + 1) → Bool` is the sum over the
half whose first coordinate is {name}`false` plus the sum over the half whose first coordinate is
{name}`true`. -/]
theorem prod_cons {M : Type*} [CommMonoid M] {k : ℕ} (F : (Fin (k + 1) → Bool) → M) :
    ∏ ω, F ω =
      (∏ ω : Fin k → Bool, F (Fin.cons false ω)) * ∏ ω : Fin k → Bool, F (Fin.cons true ω) := by
  rw [Fintype.prod_piFinSucc, Fintype.prod_bool, mul_comm]

/-! ### Conjugating according to the parity of the weight -/

section ConjPow

variable {ι : Type*} [Fintype ι]

/-- The weight of a vertex is the number of its coordinates equal to {name}`true`. -/
theorem hammingNorm_eq_card_filter (ω : ι → Bool) :
    hammingNorm ω = #{i | ω i = true} := by
  simp only [hammingNorm, Bool.zero_eq_false, Bool.ne_false_iff]

/-- The ring endomorphism $`C^{|\omega|}` of $`\mathbb{C}`: complex conjugation when the weight
{lean}`hammingNorm ω` of the vertex {lean}`ω` is odd, and the identity when it is even. -/
noncomputable def conjPow (ω : ι → Bool) : ℂ →+* ℂ :=
  if Even (hammingNorm ω) then RingHom.id ℂ else starRingEnd ℂ

/-- At even weight, {lean}`conjPow ω` is the identity endomorphism. -/
theorem conjPow_of_even {ω : ι → Bool} (h : Even (hammingNorm ω)) : conjPow ω = RingHom.id ℂ :=
  ite_eq_left h

/-- At odd weight, {lean}`conjPow ω` is the complex conjugation endomorphism. -/
theorem conjPow_of_odd {ω : ι → Bool} (h : Odd (hammingNorm ω)) : conjPow ω = starRingEnd ℂ :=
  ite_eq_right (Nat.not_even_iff_odd.mpr h)

/-- At the all-false vertex, {name}`conjPow` is the identity endomorphism. -/
@[simp]
theorem conjPow_const_false : conjPow (fun _ : ι ↦ false) = RingHom.id ℂ :=
  conjPow_of_even (by simp [hammingNorm_eq_card_filter])

/-- Evaluating {lean}`conjPow ω` leaves its argument unchanged at even weight and conjugates it at
odd weight. This is a rewrite lemma rather than a simp rule, so that {tactic}`simp` can use the norm
and conjugation rules without expanding an unknown parity into an {tactic}`if`. -/
theorem conjPow_apply (ω : ι → Bool) (z : ℂ) :
    conjPow ω z = if Even (hammingNorm ω) then z else conj z := by
  unfold conjPow
  split_ifs <;> rfl

/-- At even weight, applying {lean}`conjPow ω` leaves its argument unchanged. -/
@[simp]
theorem conjPow_apply_of_even {ω : ι → Bool} (h : Even (hammingNorm ω)) (z : ℂ) :
    conjPow ω z = z := by
  simp [conjPow_apply, h]

/-- At odd weight, applying {lean}`conjPow ω` conjugates its argument. -/
@[simp]
theorem conjPow_apply_of_odd {ω : ι → Bool} (h : Odd (hammingNorm ω)) (z : ℂ) :
    conjPow ω z = conj z := by
  simp [conjPow_apply, Nat.not_even_iff_odd.2 h]

theorem conjPow_zero (z : ℂ) : conjPow (0 : ι → Bool) z = z :=
  conjPow_apply_of_even (by simp) z

@[simp]
theorem conjPow_conjPow (ω : ι → Bool) (z : ℂ) : conjPow ω (conjPow ω z) = z := by
  simp only [conjPow_apply]
  split_ifs <;> simp

/-- The endomorphism {lean}`conjPow ω` commutes with complex conjugation. -/
@[simp]
theorem conjPow_conj (ω : ι → Bool) (z : ℂ) : conjPow ω (conj z) = conj (conjPow ω z) := by
  simp only [conjPow_apply]
  split_ifs <;> rfl

/-- The endomorphism {lean}`conjPow ω` preserves the complex norm. -/
@[simp]
theorem norm_conjPow (ω : ι → Bool) (z : ℂ) : ‖conjPow ω z‖ = ‖z‖ := by
  simp only [conjPow_apply]
  split_ifs <;> simp

/-- The endomorphism {lean}`conjPow ω` of $`\mathbb{C}` is continuous. -/
@[fun_prop]
theorem continuous_conjPow (ω : ι → Bool) : Continuous (conjPow ω) := by
  simp_rw [funext (conjPow_apply ω)]
  split_ifs <;> fun_prop

@[simp]
theorem conjPow_ofReal (ω : ι → Bool) (x : ℝ) : conjPow ω x = x := by
  simp only [conjPow_apply]
  split_ifs <;> simp

/-- Relabelling the coordinates of a vertex preserves its conjugation endomorphism. -/
@[simp]
theorem conjPow_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (ω : ι → Bool) :
    conjPow (ω ∘ e) = conjPow ω := by
  simp only [conjPow, Equiv.hammingNorm_comp]

/-- On {forward_lean}`Fin.cons b ω`, {name}`conjPow` is that of {lean}`ω`, followed by a conjugation
if {lean}`b = true`. -/
theorem conjPow_cons {k : ℕ} (b : Bool) (ω : Fin k → Bool) (z : ℂ) :
    conjPow (Fin.cons b ω : Fin (k + 1) → Bool) z =
      if b then conj (conjPow ω z) else conjPow ω z := by
  cases b <;> by_cases h : Even (hammingNorm ω) <;>
    simp [conjPow_apply, hammingNorm_cons, Bool.zero_eq_false, h, Nat.even_add_one]

end ConjPow

/-! ### The shift $`\omega \cdot h` -/

section Shift

variable {ι : Type*} [Fintype ι] {G : Type*} [AddCommMonoid G]

/-- $`\omega \cdot h`: the sum of the $`h(i)` over the coordinates $`i` where
$`\omega(i) = \operatorname{true}`, as an additive monoid homomorphism in $`h`. -/
def shift (ω : ι → Bool) : (ι → G) →+ G where
  toFun h := ∑ i, if ω i then h i else 0
  map_zero' := by simp
  map_add' h h' := by
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by split_ifs <;> simp

theorem shift_apply (ω : ι → Bool) (h : ι → G) : shift ω h = ∑ i, if ω i then h i else 0 :=
  (rfl)

@[simp]
theorem shift_zero (h : ι → G) : shift (0 : ι → Bool) h = 0 := by
  simp [shift_apply, Bool.zero_eq_false]

@[simp]
theorem shift_true (h : ι → G) : shift (fun _ ↦ true) h = ∑ i, h i := by
  simp [shift_apply]

/-- Additive monoid homomorphisms commute with {name}`shift` ω. -/
theorem map_shift {H F : Type*} [AddCommMonoid H] [FunLike F G H] [AddMonoidHomClass F G H]
    (φ : F) (ω : ι → Bool) (h : ι → G) : φ (shift ω h) = shift ω (φ ∘ h) := by
  simp [shift_apply, map_sum, apply_ite φ]

/-- On {forward_lean}`Fin.cons b ω` and {forward_lean}`Fin.cons h₀ h`, the shift is that of
{lean}`ω` and {lean}`h`, plus {lean}`h₀` if {lean}`b = true`. -/
theorem shift_cons {k : ℕ} (b : Bool) (ω : Fin k → Bool) (h₀ : G) (h : Fin k → G) :
    shift (Fin.cons b ω : Fin (k + 1) → Bool) (Fin.cons h₀ h : Fin (k + 1) → G) =
      (if b then h₀ else 0) + shift ω h := by
  simp [shift_apply, Fin.sum_univ_succ]

end Shift

/-! ### Selecting a vertex of a box -/

section Select

variable {ι : Type*} {X : ι → Type*}

/-- The vertex selected by {lean}`ω` of the box spanned by two points $`x^0, x^1 : \prod_{i} X(i)`:
its {lean}`i`-th coordinate is $`x^1 i` where {lean}`ω i = true` and $`x^0 i` elsewhere. It is
{name}`Set.piecewise` along the set of coordinates where {lean}`ω` is {name}`true`. -/
def select (ω : ι → Bool) (x₀ x₁ : ∀ i, X i) : ∀ i, X i :=
  {i | ω i = true}.piecewise x₁ x₀

/-- The vertex {name}`select` ω x⁰ x¹ is {name}`Set.piecewise` along the coordinates where {lean}`ω`
is {name}`true`. -/
theorem select_eq_piecewise (ω : ι → Bool) (x₀ x₁ : ∀ i, X i) :
    select ω x₀ x₁ = {i | ω i = true}.piecewise x₁ x₀ :=
  (rfl)

theorem select_apply (ω : ι → Bool) (x₀ x₁ : ∀ i, X i) (i : ι) :
    select ω x₀ x₁ i = if ω i then x₁ i else x₀ i := by
  simp [select, Set.piecewise]

/-- Restricting or relabelling coordinates commutes with selecting a box vertex. -/
@[simp]
theorem select_comp {κ : Type*} (e : κ → ι) (ω : ι → Bool) (x₀ x₁ : ∀ i, X i) :
    select (ω ∘ e) (fun i ↦ x₀ (e i)) (fun i ↦ x₁ (e i)) =
      fun i ↦ select ω x₀ x₁ (e i) := by
  ext i
  simp only [select_apply, Function.comp_apply]

@[simp]
theorem select_zero (x₀ x₁ : ∀ i, X i) : select (0 : ι → Bool) x₀ x₁ = x₀ := by
  ext i
  simp [select_apply, Bool.zero_eq_false]

@[simp]
theorem select_true (x₀ x₁ : ∀ i, X i) : select (fun _ ↦ true) x₀ x₁ = x₁ := by
  ext i
  simp [select_apply]

@[simp]
theorem select_self (ω : ι → Bool) (x : ∀ i, X i) : select ω x x = x := by
  ext i
  simp [select_apply]

/-- Selecting by the complementary vertex exchanges the two points spanning the box. -/
theorem select_not (ω : ι → Bool) (x₀ x₁ : ∀ i, X i) :
    select (fun i ↦ !ω i) x₀ x₁ = select ω x₁ x₀ := by
  ext i
  cases h : ω i <;> simp [select_apply, h]

/-- Selecting by {forward_lean}`Fin.cons b ω` in a box spanned by {lean}`Fin.cons a₀ x₀` and
{lean}`Fin.cons a₁ x₁` selects {lean}`a₁` or {lean}`a₀` in the first coordinate according to
{lean}`b`, and selects by {lean}`ω` in the others. -/
theorem select_cons {k : ℕ} {X : Fin (k + 1) → Type*} (b : Bool) (ω : Fin k → Bool) (a₀ a₁ : X 0)
    (x₀ x₁ : ∀ i : Fin k, X i.succ) :
    select (Fin.cons b ω : Fin (k + 1) → Bool) (Fin.cons a₀ x₀) (Fin.cons a₁ x₁) =
      Fin.cons (if b then a₁ else a₀) (select ω x₀ x₁) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [select_apply]

end Select

end TauCeti.DiscreteCube
