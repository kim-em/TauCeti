/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Localization.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear independence over $`\mathbb{Q}` and integer relations

In a (nonassociative) ring $`A` that is a $`\mathbb{Q}`-module, a finite family $`\alpha` is
linearly independent over $`\mathbb{Q}` exactly when it satisfies no nontrivial integer relation
$`\sum_i x_i \alpha_i = 0` with $`x : \iota \to \mathbb{Z}`. In particular the family
$`1, \alpha_1, \ldots, \alpha_n` is linearly independent over $`\mathbb{Q}` exactly when
$`x_0 + \sum_i x_i \alpha_i = 0` with integers $`x_i` forces $`x = 0`. This is the form of the
hypothesis of Kronecker's approximation theorem
({name (scope := "TauCeti.NumberTheory.DiophantineApproximation.Kronecker")}`TauCeti.kronecker_approximation`).

## Main results

* {forward}`TauCeti.linearIndependent_rat_iff`: a finite family is $`\mathbb{Q}`-linearly
  independent if and only if it has no nontrivial integer relation.
* {forward}`TauCeti.linearIndependent_rat_option_one_iff`: the family $`1, \alpha` indexed by
  {forward_lean}`Option ι`.
* {forward}`TauCeti.linearIndependent_rat_finCons_one_iff`: the family $`1, \alpha` built
  with {name}`Fin.cons`, indexed by {forward_lean}`Fin (n + 1)`.
* {forward}`LinearIndependent.sum_nsmul_injective`: the natural coefficients $`t` of a
  $`\mathbb{Q}`-linearly independent finite family $`x` are recoverable from
  $`\sum_i t(i) \cdot x(i)`.
-/

public section

namespace TauCeti

variable {A : Type*} [NonAssocRing A] [Module ℚ A]

/-- A finite family in a $`\mathbb{Q}`-module ring is linearly independent over $`\mathbb{Q}` if and
only if it satisfies no nontrivial integer relation. -/
theorem linearIndependent_rat_iff {ι : Type*} [Fintype ι] (α : ι → A) :
    LinearIndependent ℚ α ↔ ∀ x : ι → ℤ, ∑ i, (x i : A) * α i = 0 → x = 0 := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  simp [zsmul_eq_mul, funext_iff]

/-- The family $`1, \alpha` indexed by {lean}`Option ι` is linearly independent over $`\mathbb{Q}`
if and only if $`1` and the $`\alpha i` satisfy no nontrivial integer relation. -/
theorem linearIndependent_rat_option_one_iff {ι : Type*} [Fintype ι] (α : ι → A) :
    LinearIndependent ℚ (Option.elim' (1 : A) α) ↔
      ∀ x : ℤ × (ι → ℤ), (x.1 : A) + ∑ i, (x.2 i : A) * α i = 0 → x = 0 := by
  rw [linearIndependent_rat_iff]
  constructor
  · intro h x hx
    have := h (Option.elim' x.1 x.2) (by simpa [Fintype.sum_option] using hx)
    exact Prod.ext (by simpa using congrFun this none)
      (funext fun i ↦ by simpa using congrFun this (some i))
  · intro h g hg
    have := h (g none, fun i ↦ g (some i)) (by simpa [Fintype.sum_option] using hg)
    funext i
    cases i with
    | none => simpa using congrArg Prod.fst this
    | some j => simpa using congrFun (congrArg Prod.snd this) j

/-- $`1, \alpha_1, \ldots, \alpha_n` are linearly independent over $`\mathbb{Q}` if and only if they
satisfy no nontrivial integer relation. -/
theorem linearIndependent_rat_finCons_one_iff {n : ℕ} (α : Fin n → A) :
    LinearIndependent ℚ (Fin.cons (1 : A) α : Fin (n + 1) → A) ↔
      ∀ x : ℤ × (Fin n → ℤ), (x.1 : A) + ∑ i, (x.2 i : A) * α i = 0 → x = 0 := by
  rw [← linearIndependent_rat_option_one_iff,
    ← linearIndependent_equiv (finSuccEquiv n).symm]
  congr! 1
  ext i
  cases i <;> simp

end TauCeti

/-- The natural coefficients $`t` of a $`\mathbb{Q}`-linearly independent finite family {lean}`x`
are recoverable from the combination $`\sum_i t(i) \cdot x(i)`. -/
theorem LinearIndependent.sum_nsmul_injective {M κ : Type*} [AddCommGroup M] [Module ℚ M]
    [Fintype κ] {x : κ → M} (hx : LinearIndependent ℚ x) :
    Function.Injective fun t : κ → ℕ ↦ ∑ i, t i • x i := fun t u htu ↦
  funext <| Fintype.linearIndependent_iffₛ.1 (hx.restrict_scalars' ℕ) t u htu
