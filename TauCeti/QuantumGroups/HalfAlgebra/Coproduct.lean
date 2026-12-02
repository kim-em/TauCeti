/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading

import TauCeti.Algebra.FreeAlgebra

/-!
# The braided coproduct of the free algebra on the simple generators

Let `T = R⟨θᵢ : i ∈ I⟩` be graded by `Q⁺ = I →₀ ℕ` (`TauCeti.freeHalfGrading`) and let
`χ : I → I → R` record a bicharacter on the simple roots, `χ i j = χ(αᵢ, αⱼ)`. It extends to the
bicharacter `TauCeti.halfBraiding χ` of `Q⁺`, and `T ⊗ T` with the multiplication

`(x ⊗ y)(x' ⊗ y') = χ(|x'|, |y|) xx' ⊗ yy'`

on homogeneous elements is the braided tensor product `T ⊗_χ T`
(`TauCeti.BraidedTensorProduct`). Lusztig's braided coproduct is the algebra map
`r : T → T ⊗_χ T` with `r(θᵢ) = θᵢ ⊗ 1 + 1 ⊗ θᵢ`. It preserves the `Q⁺`-grading, is coassociative,
and has the constant term as a two-sided counit. None of this needs `χ` to be symmetric or
invertible.

The order of the arguments of `χ` is chosen so that braiding `1 ⊗ y` past `x' ⊗ 1` costs the scalar
by which the diagonal scaling `TauCeti.freeHalfScale (χ i)` acts on `y` when `x' = θᵢ`, matching the
convention of the skew derivative `TauCeti.freeRemove χ i`. For symmetric `χ` the order does not
matter.

## Main definitions

* `TauCeti.halfBraiding χ`: the bicharacter of `Q⁺` with `χ(αᵢ, αⱼ) = χ i j`.
* `TauCeti.freeHalfDelta χ`: the braided coproduct `r : T → T ⊗_χ T`, as a graded algebra map.

## Main results

* `TauCeti.freeHalfDelta_ι`: `r(θᵢ) = θᵢ ⊗ 1 + 1 ⊗ θᵢ`.
* `TauCeti.freeHalfDelta_coassoc`: `(r ⊗ id) ∘ r = (id ⊗ r) ∘ r`, up to the associator.
* `TauCeti.augmentLeft_freeHalfDelta`, `TauCeti.augmentRight_freeHalfDelta`:
  `(ε ⊗ id) ∘ r = id = (id ⊗ ε) ∘ r` for the constant term `ε`.
* `TauCeti.freeHalfDelta_ι_sq`: in rank one, `r(θᵢ²) = θᵢ² ⊗ 1 + (1 + χ i i) θᵢ ⊗ θᵢ + 1 ⊗ θᵢ²`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.2 and Lemma 1.4.1.
* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), §4.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra BraidedTensorProduct

section Braiding

variable {R I : Type*} [CommSemiring R] (χ : I → I → R)

/-- The bicharacter of `Q⁺ = I →₀ ℕ` determined by `χ(αᵢ, αⱼ) = χ i j`: its value at
`(β, γ)` is `∏ᵢ (∏ⱼ χ i j ^ βⱼ) ^ γᵢ`. The outer argument `β` is the degree that is braided past,
so that in `T ⊗_χ T` one has `(1 ⊗ y)(θᵢ ⊗ 1) = χ(αᵢ, |y|) θᵢ ⊗ y`, where `χ(αᵢ, |y|)` is the
scalar by which `TauCeti.freeHalfScale (χ i)` acts on `y`. -/
def halfBraiding : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R) where
  toFun β := GradedAlgebra.rescaleCharNat fun i ↦ GradedAlgebra.rescaleCharNat (χ i) β
  map_zero_eq_one' := by
    simp only [AddChar.map_zero_eq_one]
    exact map_one GradedAlgebra.rescaleCharNat
  map_add_eq_mul' β γ := by
    simp only [AddChar.map_add_eq_mul]
    exact map_mul GradedAlgebra.rescaleCharNat _ _

theorem halfBraiding_apply (β γ : I →₀ ℕ) :
    halfBraiding χ β γ =
      GradedAlgebra.rescaleCharNat (fun i ↦ GradedAlgebra.rescaleCharNat (χ i) β) γ :=
  (rfl)

/-- Braiding past a simple root: `χ(αᵢ, β) = ∏ⱼ χ i j ^ βⱼ`. -/
@[simp]
theorem halfBraiding_apply_single (β : I →₀ ℕ) (i : I) :
    halfBraiding χ β (Finsupp.single i 1) = GradedAlgebra.rescaleCharNat (χ i) β := by
  simp [halfBraiding_apply]

/-- On simple roots, `halfBraiding χ (αⱼ) (αᵢ) = χ i j`. -/
theorem halfBraiding_single_single (i j : I) :
    halfBraiding χ (Finsupp.single j 1) (Finsupp.single i 1) = χ i j := by
  simp

end Braiding

section Coproduct

variable {R I : Type*} [CommSemiring R] [DecidableEq I] (χ : I → I → R)

/-- The images `θᵢ ⊗ 1 + 1 ⊗ θᵢ` of the generators under the braided coproduct have degree
`αᵢ`. -/
private theorem freeHalfDelta_ι_mem (i : I) :
    lift R (fun j ↦ tmul (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ) (ι R j) 1 +
        tmul (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ) 1 (ι R j)) (ι R i) ∈
      grading (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ)
        (Finsupp.single i 1) := by
  rw [lift_ι_apply]
  refine add_mem ?_ ?_
  · simpa using tmul_mem_grading (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ)
      (ι_mem_freeHalfGrading i) (SetLike.GradedOne.one_mem (A := freeHalfGrading R I))
  · simpa using tmul_mem_grading (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ)
      (SetLike.GradedOne.one_mem (A := freeHalfGrading R I)) (ι_mem_freeHalfGrading i)

/-- **Lusztig's braided coproduct** `r : T → T ⊗_χ T`: the graded algebra map with
`r(θᵢ) = θᵢ ⊗ 1 + 1 ⊗ θᵢ`, where `T ⊗_χ T` carries the multiplication twisted by
`TauCeti.halfBraiding χ`. -/
def freeHalfDelta :
    freeHalfGrading R I →ₐᵍ[R]
      grading (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ) :=
  GradedAlgHom.ofAdjoinRangeEqTop
    (lift R fun j ↦ tmul (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ) (ι R j) 1 +
      tmul (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ) 1 (ι R j))
    (adjoin_range_ι R I) ι_mem_freeHalfGrading (freeHalfDelta_ι_mem χ)

/-- The braided coproduct of a generator: `r(θᵢ) = θᵢ ⊗ 1 + 1 ⊗ θᵢ`. -/
@[simp]
theorem freeHalfDelta_ι (i : I) :
    freeHalfDelta χ (ι R i) =
      tmul (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ) (ι R i) 1 +
        tmul (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ) 1 (ι R i) := by
  rw [freeHalfDelta, GradedAlgHom.coe_ofAdjoinRangeEqTop, lift_ι_apply]

/-- **Coassociativity of the braided coproduct**: `(r ⊗ id) ∘ r` and `(id ⊗ r) ∘ r` agree after
the associator `(T ⊗_χ T) ⊗_χ T ≅ T ⊗_χ (T ⊗_χ T)`. -/
theorem freeHalfDelta_coassoc :
    (assocGraded (freeHalfGrading R I) (freeHalfGrading R I) (freeHalfGrading R I)
        (halfBraiding χ)).comp
        ((mapGraded (halfBraiding χ) (freeHalfDelta χ) (.id R (freeHalfGrading R I))).comp
          (freeHalfDelta χ)) =
      (mapGraded (halfBraiding χ) (.id R (freeHalfGrading R I)) (freeHalfDelta χ)).comp
        (freeHalfDelta χ) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  ext i
  simp [add_assoc]

/-- **The left counit identity** `(ε ⊗ id) ∘ r = id`, for the constant term `ε`. -/
@[simp]
theorem augmentLeft_freeHalfDelta (x : FreeAlgebra R I) :
    augmentLeft (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ) algebraMapInv
        (fun _ hβ _ hx ↦ algebraMapInv_eq_zero_of_mem_freeHalfGrading hβ hx)
        (freeHalfDelta χ x) = x := by
  have h : (augmentLeft (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ)
      algebraMapInv (fun _ hβ _ hx ↦ algebraMapInv_eq_zero_of_mem_freeHalfGrading hβ hx)).comp
        (freeHalfDelta χ).toAlgHom = AlgHom.id R (FreeAlgebra R I) := by
    ext i
    simp
  exact AlgHom.congr_fun h x

/-- **The right counit identity** `(id ⊗ ε) ∘ r = id`, for the constant term `ε`. -/
@[simp]
theorem augmentRight_freeHalfDelta (x : FreeAlgebra R I) :
    augmentRight (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ) algebraMapInv
        (fun _ hβ _ hx ↦ algebraMapInv_eq_zero_of_mem_freeHalfGrading hβ hx)
        (freeHalfDelta χ x) = x := by
  have h : (augmentRight (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ)
      algebraMapInv (fun _ hβ _ hx ↦ algebraMapInv_eq_zero_of_mem_freeHalfGrading hβ hx)).comp
        (freeHalfDelta χ).toAlgHom = AlgHom.id R (FreeAlgebra R I) := by
    ext i
    simp
  exact AlgHom.congr_fun h x

/-- In rank one, `r(θᵢ²) = θᵢ² ⊗ 1 + (1 + χ i i) θᵢ ⊗ θᵢ + 1 ⊗ θᵢ²`; for `χ i i = qᵢ²` the middle
coefficient is `1 + qᵢ²`. -/
theorem freeHalfDelta_ι_sq (i : I) :
    freeHalfDelta χ (ι R i ^ 2) =
      tmul (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ) (ι R i ^ 2) 1 +
        (1 + χ i i) • tmul (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ)
          (ι R i) (ι R i) +
        tmul (freeHalfGrading R I) (freeHalfGrading R I) (halfBraiding χ) 1 (ι R i ^ 2) := by
  have hι := ι_mem_freeHalfGrading (R := R) i
  rw [map_pow, freeHalfDelta_ι, sq, add_mul, mul_add, mul_add,
    one_tmul_mul_tmul_one_of_mem _ _ _ hι hι, halfBraiding_single_single]
  simp only [tmul_one_mul_tmul, tmul_mul_one_tmul, one_mul, add_smul, one_smul, sq]
  abel

end Coproduct

end TauCeti
