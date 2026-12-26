/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Multilinear.Basic
import TauCeti.LinearAlgebra.FreeAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Multilinear polynomials

For a family $`\alpha : \operatorname{Perm}(\operatorname{Fin}(d)) \to R` of coefficients in a
commutative semiring $`R`, the _multilinear polynomial_ with coefficients $`\alpha` is the
noncommutative polynomial $`\sum_\sigma \alpha(\sigma) x_{\sigma(0)} \cdots x_{\sigma(d-1)}` in the
letters $`x_0, \ldots, x_{d-1}`, the sum over all permutations $`\sigma` of {forward_lean}`Fin d`
({forward}`TauCeti.multilinearPolynomial`). Each of its words contains each letter exactly once.

## Main definitions

* {forward}`TauCeti.multilinearPolynomial`: the multilinear polynomial with coefficient family
  $`\alpha`.

## Main statements

* {forward}`TauCeti.lift_multilinearPolynomial`: the evaluation at
  $`x : \operatorname{Fin}(d) \to A` in an $`R`-algebra $`A` is the sum
  $`\sum_\sigma \alpha(\sigma) x_{\sigma(0)} \cdots x_{\sigma(d-1)}` computed in $`A`.
* {forward}`TauCeti.lift_multilinearPolynomial_eq_sum_domDomCongr`: this evaluation is the
  $`R`-multilinear map
  $`\sum_\sigma \alpha(\sigma) \cdot (a \mapsto a_{\sigma(0)} \cdots a_{\sigma(d-1)})`.
* {forward}`TauCeti.multilinearPolynomial_eq_linearCombination`: the multilinear polynomial is the
  linear combination of the words $`x_{\sigma(0)} \cdots x_{\sigma(d-1)}` with weights $`\alpha`, so
  it is $`R`-linear in $`\alpha` ({forward}`TauCeti.multilinearPolynomial_zero`,
  {forward}`TauCeti.multilinearPolynomial_add`, {forward}`TauCeti.multilinearPolynomial_smul`).
* {forward}`TauCeti.multilinearPolynomial_fin_zero`: for $`d = 0` the multilinear polynomial is the
  constant $`\alpha(1)`.
* {forward}`TauCeti.basisFreeMonoid_repr_multilinearPolynomial`: the coefficient of the word
  $`x_{\sigma(0)} \cdots x_{\sigma(d-1)}` in $`\operatorname{multilinearPolynomial}(\alpha)` is
  $`\alpha(\sigma)`, so the multilinear polynomial is injective in $`\alpha`
  ({forward}`TauCeti.multilinearPolynomial_injective`,
  {forward}`TauCeti.multilinearPolynomial_eq_zero_iff`).

## References

* R. Bezrukavnikov, _18.706 Noncommutative Algebra_, lecture notes, MIT OpenCourseWare, Spring
  2023, Lecture 22.
-/

public section

open Equiv FreeAlgebra

namespace TauCeti

section CommSemiring

variable {R : Type*} [CommSemiring R] {d : ℕ}

/-- The _multilinear polynomial_ $`\sum_\sigma \alpha(\sigma) x_{\sigma(0)} \cdots x_{\sigma(d-1)}`
with coefficient family {lean}`α` in the free algebra on {lean}`d` letters over {lean}`R`, the sum
over all permutations $`\sigma` of {lean}`Fin d`. -/
noncomputable def multilinearPolynomial (α : Perm (Fin d) → R) : FreeAlgebra R (Fin d) :=
  ∑ σ : Perm (Fin d), α σ • (List.ofFn fun i => ι R (σ i)).prod

/-- Unfolding {name}`TauCeti.multilinearPolynomial`. -/
theorem multilinearPolynomial_def (α : Perm (Fin d) → R) :
    multilinearPolynomial α = ∑ σ : Perm (Fin d), α σ • (List.ofFn fun i => ι R (σ i)).prod :=
  (rfl)

/-- The multilinear polynomial with coefficient family {lean}`α` is the linear combination of the
words $`x_{\sigma(0)} \cdots x_{\sigma(d-1)}` with weights {lean}`α`. In particular it is
{lean}`R`-linear in {lean}`α`. -/
theorem multilinearPolynomial_eq_linearCombination (α : Perm (Fin d) → R) :
    multilinearPolynomial α =
      Fintype.linearCombination R (fun σ : Perm (Fin d) => (List.ofFn fun i => ι R (σ i)).prod)
        α := by
  rw [multilinearPolynomial_def, Fintype.linearCombination_apply]

/-- The multilinear polynomial with the zero coefficient family is $`0`. -/
@[simp]
theorem multilinearPolynomial_zero : multilinearPolynomial (0 : Perm (Fin d) → R) = 0 := by
  simp [multilinearPolynomial_eq_linearCombination]

/-- The multilinear polynomial is additive in the coefficient family. -/
@[simp]
theorem multilinearPolynomial_add (α β : Perm (Fin d) → R) :
    multilinearPolynomial (α + β) = multilinearPolynomial α + multilinearPolynomial β := by
  simp [multilinearPolynomial_eq_linearCombination]

/-- The multilinear polynomial commutes with scalar multiplication of the coefficient family. -/
@[simp]
theorem multilinearPolynomial_smul (c : R) (α : Perm (Fin d) → R) :
    multilinearPolynomial (c • α) = c • multilinearPolynomial α := by
  simp [multilinearPolynomial_eq_linearCombination]

/-- The multilinear polynomial in no letters is the constant {lean}`α 1`. -/
@[simp]
theorem multilinearPolynomial_fin_zero (α : Perm (Fin 0) → R) :
    multilinearPolynomial α = algebraMap R (FreeAlgebra R (Fin 0)) (α 1) := by
  rw [multilinearPolynomial_def, Fintype.sum_subsingleton _ 1, List.ofFn_zero, List.prod_nil,
    Algebra.algebraMap_eq_smul_one]

/-- The coefficient of the word $`x_{\sigma(0)} \cdots x_{\sigma(d-1)}` in the multilinear
polynomial with coefficient family {lean}`α` is {lean}`α σ`. -/
theorem basisFreeMonoid_repr_multilinearPolynomial (α : Perm (Fin d) → R) (σ : Perm (Fin d)) :
    (basisFreeMonoid R (Fin d)).repr (multilinearPolynomial α) (FreeMonoid.ofList (List.ofFn σ)) =
      α σ := by
  have hw (τ : Perm (Fin d)) : (List.ofFn fun i => ι R (τ i)).prod =
      basisFreeMonoid R (Fin d) (FreeMonoid.ofList (List.ofFn τ)) := by
    rw [basisFreeMonoid_apply, FreeMonoid.toList_ofList, List.map_ofFn, Function.comp_def]
  classical
  simp only [multilinearPolynomial_def, hw, map_sum, map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_apply]

/-- The multilinear polynomial determines its coefficient family. -/
theorem multilinearPolynomial_injective :
    Function.Injective (multilinearPolynomial : (Perm (Fin d) → R) → FreeAlgebra R (Fin d)) :=
  fun α β h => funext fun σ => by
    rw [← basisFreeMonoid_repr_multilinearPolynomial α σ, h,
      basisFreeMonoid_repr_multilinearPolynomial]

/-- The multilinear polynomial vanishes exactly when its coefficient family vanishes. -/
@[simp]
theorem multilinearPolynomial_eq_zero_iff {α : Perm (Fin d) → R} :
    multilinearPolynomial α = 0 ↔ α = 0 :=
  multilinearPolynomial_injective.eq_iff' multilinearPolynomial_zero

variable {A : Type*} [Semiring A] [Algebra R A]

/-- The evaluation of the multilinear polynomial with coefficient family {lean}`α` at {lean}`x` is
the sum $`\sum_\sigma \alpha(\sigma) x_{\sigma(0)} \cdots x_{\sigma(d-1)}` computed in {lean}`A`. -/
theorem lift_multilinearPolynomial (α : Perm (Fin d) → R) (x : Fin d → A) :
    lift R x (multilinearPolynomial α) =
      ∑ σ : Perm (Fin d), α σ • (List.ofFn fun i => x (σ i)).prod := by
  simp [multilinearPolynomial_def, map_list_prod, List.map_ofFn, Function.comp_def]

variable (A) in
/-- The evaluation {lean}`fun x : Fin d → A => lift R x (multilinearPolynomial α)` in {lean}`A` is
the {lean}`R`-multilinear map
$`\sum_\sigma \alpha(\sigma) \cdot (a \mapsto a_{\sigma(0)} \cdots a_{\sigma(d-1)})`. -/
theorem lift_multilinearPolynomial_eq_sum_domDomCongr (α : Perm (Fin d) → R) :
    (fun x : Fin d → A => lift R x (multilinearPolynomial α)) =
      ⇑(∑ σ : Perm (Fin d), α σ • (MultilinearMap.mkPiAlgebraFin R d A).domDomCongr σ) := by
  ext x
  simp [lift_multilinearPolynomial]

end CommSemiring

end TauCeti
