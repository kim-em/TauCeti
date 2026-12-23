/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Star.SelfAdjoint
import TauCeti.LinearAlgebra.Matrix.DotProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The Heisenberg datum of a skew-hermitian form

Let $`A` be a topological ring with a continuous star operation, $`\psi` a continuous additive
character of $`A` with values in the unit circle that is trivial on the skew-adjoint elements
({forward_lean}`star a = -a`), and $`S` a skew-hermitian matrix over $`A` ($`S^{\mathsf{H}} = -S`).
Then

$`\beta(x, y) = \psi(y^* S x)`, with $`y^* S x = \operatorname{star}(y) \cdot (S x)`,

is a Heisenberg datum on $`\iota \to A`: it is additive in $`x` and, as {name}`star` is additive, in
$`y`; it has values of modulus one; and $`\beta (x, x) = 1` since $`x^* S x` is skew-adjoint.

Over the adeles of a CM field $`E` with the standard character $`\psi`, this gives the adelic
Heisenberg datum $`\psi(\tfrac{1}{2} j \cdot y^* \varepsilon x)` of a purely imaginary $`j \in E`
and a hermitian matrix $`\varepsilon`, from which the reproducing model of the adelic Weil
representation is built.

## Main definitions

* {forward}`TauCeti.HeisenbergDatum.ofSkewHermitian` applied to ψ, hψ, hψ₁, S and hS: the Heisenberg
  datum $`(x, y) \mapsto \psi(y^* S x)` on $`\iota \to A`.

## References

* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), 143–211.
-/

public section

open Matrix

namespace TauCeti

namespace HeisenbergDatum

variable {ι A : Type*} [Fintype ι] [Ring A] [StarRing A] [TopologicalSpace A]
  [IsTopologicalSemiring A] [ContinuousStar A]

/-- The Heisenberg datum $`\beta(x, y) = \psi(y^* S x)` on $`\iota \to A` of a skew-hermitian matrix
{lean}`S`, for a continuous additive character $`\psi : A \to \mathbb{S}^1` that is trivial on the
skew-adjoint elements. -/
noncomputable def ofSkewHermitian (ψ : AddChar A Circle) (hψ : Continuous ψ)
    (hψ₁ : ∀ a ∈ skewAdjoint A, ψ a = 1) (S : Matrix ι ι A)
    (hS : S ∈ skewAdjoint (Matrix ι ι A)) : HeisenbergDatum (ι → A) where
  toFun x y := ψ (star y ⬝ᵥ S *ᵥ x)
  map_add_left' x x' y := by
    rw [mulVec_add, dotProduct_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  map_add_right' x y y' := by
    rw [star_add, add_dotProduct, AddChar.map_add_eq_mul, Circle.coe_mul]
  apply_self' x := by
    rw [hψ₁ _ (star_dotProduct_mulVec_self_mem_skewAdjoint hS x), Circle.coe_one]
  norm_apply' x y := Circle.norm_coe _
  continuous_uncurry' := by
    have hS' : Continuous fun _ : (ι → A) × (ι → A) ↦ S := continuous_const
    exact continuous_subtypeVal.comp <| hψ.comp <|
      (continuous_star.comp continuous_snd).dotProduct (hS'.matrix_mulVec continuous_fst)

variable (ψ : AddChar A Circle) (hψ : Continuous ψ) (hψ₁ : ∀ a ∈ skewAdjoint A, ψ a = 1)
  (S : Matrix ι ι A) (hS : S ∈ skewAdjoint (Matrix ι ι A))

@[simp]
theorem ofSkewHermitian_apply (x y : ι → A) :
    ofSkewHermitian ψ hψ hψ₁ S hS x y = ψ (star y ⬝ᵥ S *ᵥ x) :=
  (rfl)

end HeisenbergDatum

end TauCeti
