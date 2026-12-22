/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Homology.SquareZero
import scripts.DocRoles

set_option doc.verso true

/-!
# Computing the homology of a square-zero map from a rectangular matrix

A differential on a finite coordinate space can act through a smaller matrix. Restrict the input to
the coordinates indexing its rows, multiply on the right and extend by zero from the coordinates
indexing its columns. The two sets of coordinates may overlap.
{forward}`LinearMap.finrank_homology_add_two_mul_rank_of_extend_vecMul` computes the dimension of
the homology from the rank of this matrix.
-/

public section

open scoped Matrix

namespace LinearMap

/-- Suppose that in coordinates given by {lean}`e`, the differential {lean}`d` restricts a row
vector along {lean}`i`, multiplies by {lean}`D` and extends by zero along {lean}`j`. If both index
maps are injective, the homology has dimension {lean}`Fintype.card X - 2 * D.rank`. Indeed,
restriction is surjective and extension is injective, so the image of the differential has dimension
$`\operatorname{rank} D`.
-/
theorem finrank_homology_add_two_mul_rank_of_extend_vecMul {K X I J W : Type*} [Field K]
    [Fintype X] [Fintype I] [AddCommGroup W] [Module K W]
    (d : W →ₗ[K] W) (hd : d ∘ₗ d = 0) (e : W ≃ₗ[K] (X → K))
    (D : Matrix I J K) {i : I → X} {j : J → X}
    (hi : Function.Injective i) (hj : Function.Injective j)
    (h : ∀ ψ, e (d (e.symm ψ)) = Function.extend j ((ψ ∘ i) ᵥ* D) 0) :
    Module.finrank K (d.homology hd) + 2 * D.rank = Fintype.card X := by
  have : Finite J := Finite.of_injective _ hj
  have hconj : (e : W →ₗ[K] X → K) ∘ₗ d ∘ₗ (e.symm : (X → K) →ₗ[K] W) =
      Function.ExtendByZero.linearMap K K j ∘ₗ D.vecMulLinear ∘ₗ funLeft K K i := by
    refine LinearMap.ext fun ψ ↦ funext fun x ↦ ?_
    have hiψ : funLeft K K i ψ = ψ ∘ i := funext (funLeft_apply K K i ψ)
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, h, Function.ExtendByZero.linearMap_apply,
      Matrix.vecMulLinear_apply, hiψ]
  rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_transpose,
    finrank_homology_add_two_mul_finrank_range_of_conj d _ e D.vecMulLinear
      (Function.extend_injective hj _) (funLeft_surjective_of_injective K K _ hi) hconj,
    Module.finrank_fintype_fun_eq_card]

end LinearMap
