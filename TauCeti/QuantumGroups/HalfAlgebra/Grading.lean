/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative
public import TauCeti.RingTheory.GradedAlgebra.Generators
public import TauCeti.RingTheory.GradedAlgebra.Rescale

import TauCeti.Algebra.FreeAlgebra

/-!
# The multidegree grading of the free algebra on the simple generators

Let `T = R⟨θᵢ : i ∈ I⟩` be the free algebra on the simple generators of a quantum group. Giving
`θᵢ` the degree `αᵢ = Finsupp.single i 1` grades `T` by the positive root monoid `Q⁺ = I →₀ ℕ`:
the piece `freeHalfGrading R I β` is spanned by the words of multidegree `β`. This is the grading
for which Lusztig's braided coproduct `r : T → T ⊗ T` is an algebra map, once `T ⊗ T` carries the
multiplication twisted by a bicharacter on `Q⁺`.

## Main definitions

* `TauCeti.freeHalfGrading R I`: the pieces of the `Q⁺`-grading of the free algebra, with its
  `GradedAlgebra` instance.

## Main results

* `TauCeti.ι_mem_freeHalfGrading`: `θᵢ` has degree `αᵢ`.
* `TauCeti.freeHalfScale_eq_rescale`: the diagonal scaling `θⱼ ↦ cⱼ θⱼ` multiplies the piece of
  degree `β` by `c^β = ∏ cᵢ^βᵢ`.
* `TauCeti.algebraMapInv_eq_zero_of_mem_freeHalfGrading`: the constant term vanishes on every
  piece of nonzero degree.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.1.1 and §1.2.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra

section Pieces

variable (R I : Type*) [CommSemiring R]

/-- The `Q⁺`-grading of the free algebra on the simple generators: the piece of degree
`β : I →₀ ℕ` is spanned by the words `θᵢ₁ ⋯ θᵢₙ` with `αᵢ₁ + ⋯ + αᵢₙ = β`. -/
def freeHalfGrading (β : I →₀ ℕ) : Submodule R (FreeAlgebra R I) :=
  GradedAlgebra.wordSpan R (ι R) (fun i ↦ Finsupp.single i 1) β

instance instGradedMonoidFreeHalfGrading : SetLike.GradedMonoid (freeHalfGrading R I) :=
  inferInstanceAs (SetLike.GradedMonoid
    (GradedAlgebra.wordSpan R (ι R) (fun i : I ↦ Finsupp.single i 1)))

variable {R I}

/-- The simple generator `θᵢ` has degree `αᵢ`. -/
theorem ι_mem_freeHalfGrading (i : I) : ι R i ∈ freeHalfGrading R I (Finsupp.single i 1) :=
  GradedAlgebra.mem_wordSpan_self _ _ i

end Pieces

section Decomposition

variable (R I : Type*) [CommSemiring R] [DecidableEq I]

/-- The decomposition of the free algebra into its pieces, sending `θᵢ` to its summand. -/
private def freeHalfDecompose : FreeAlgebra R I →ₐ[R] DirectSum (I →₀ ℕ) fun β ↦
    freeHalfGrading R I β :=
  lift R fun i ↦ DirectSum.of (fun β ↦ freeHalfGrading R I β) (Finsupp.single i 1)
    ⟨ι R i, ι_mem_freeHalfGrading i⟩

private theorem freeHalfDecompose_ι (i : I) :
    freeHalfDecompose R I (ι R i) = DirectSum.of (fun β ↦ freeHalfGrading R I β)
      (Finsupp.single i 1) ⟨ι R i, ι_mem_freeHalfGrading i⟩ :=
  lift_ι_apply _ _

private theorem coeAlgHom_comp_freeHalfDecompose :
    (DirectSum.coeAlgHom (freeHalfGrading R I)).comp (freeHalfDecompose R I) =
      AlgHom.id R (FreeAlgebra R I) := by
  ext i
  simp [freeHalfDecompose]

/-- The pieces of the `Q⁺`-grading form an internal direct sum, over any commutative semiring. -/
theorem isInternal_freeHalfGrading : DirectSum.IsInternal (freeHalfGrading R I) := by
  let := GradedAlgebra.ofAlgHom _ (freeHalfDecompose R I) (coeAlgHom_comp_freeHalfDecompose R I)
    fun _ x ↦ GradedAlgebra.algHom_apply_of_mem_wordSpan (freeHalfDecompose R I)
      (AlgHom.congr_fun (coeAlgHom_comp_freeHalfDecompose R I))
      (fun i ↦ by
        change freeHalfDecompose R I (ι R i) ∈
          DirectSum.summand R (fun β ↦ freeHalfGrading R I β) (Finsupp.single i 1)
        rw [freeHalfDecompose_ι]
        exact DirectSum.of_mem_summand (R := R) _ _)
      x.property
  exact DirectSum.Decomposition.isInternal _

instance instGradedAlgebraFreeHalfGrading : GradedAlgebra (freeHalfGrading R I) :=
  (isInternal_freeHalfGrading R I).gradedAlgebra

variable {R I}

/-- The diagonal scaling `θⱼ ↦ cⱼ θⱼ` is the degreewise rescaling by the character
`β ↦ c^β = ∏ cᵢ^βᵢ`. -/
theorem freeHalfScale_eq_rescale (c : I → R) :
    freeHalfScale c =
      (GradedAlgebra.rescale (freeHalfGrading R I) (GradedAlgebra.rescaleCharNat c)).toAlgHom := by
  ext i
  simp [GradedAlgebra.rescale_of_mem _ _ (ι_mem_freeHalfGrading i)]

end Decomposition

section Degree

variable {R I : Type*} [CommSemiring R]

/-- On the piece of degree `β`, the diagonal scaling `θⱼ ↦ cⱼ θⱼ` multiplies by `c^β`. -/
theorem freeHalfScale_of_mem {c : I → R} {β : I →₀ ℕ} {x : FreeAlgebra R I}
    (hx : x ∈ freeHalfGrading R I β) :
    freeHalfScale c x = GradedAlgebra.rescaleCharNat c β • x := by
  classical
  rw [freeHalfScale_eq_rescale]
  exact GradedAlgebra.rescale_of_mem _ _ hx

/-- The constant term vanishes on every piece of nonzero degree. -/
theorem algebraMapInv_eq_zero_of_mem_freeHalfGrading {β : I →₀ ℕ} (hβ : β ≠ 0)
    {x : FreeAlgebra R I} (hx : x ∈ freeHalfGrading R I β) : algebraMapInv x = 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hβ
  have h0 : GradedAlgebra.rescaleCharNat (0 : I → R) β = 0 := by
    rw [GradedAlgebra.rescaleCharNat_apply]
    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
  rw [← algebraMapInv_freeHalfScale 0, freeHalfScale_of_mem hx, h0, zero_smul, map_zero]

end Degree

end TauCeti
