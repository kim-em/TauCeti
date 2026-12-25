/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.DotProduct
public import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.RootDatum
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# The weights of the standard representation of $`\operatorname{SO}_{2n}`

The split group $`\operatorname{SO}_{2n}`, with root datum
{name}`TauCeti.DynkinType.typeDClassicalRootDatum` on $`X = X^\vee = \mathbb{Z}^n`
({forward_lean}`Fin n → ℤ`), paired by the dot product, is its own dual. Its standard
representation, on the $`2n`-dimensional quadratic space in which the diagonal torus
$`\operatorname{diag}(t_1, \ldots, t_n, t_n^{-1}, \ldots, t_1^{-1})` acts, has the weights
$`\pm e_a`, each once ({forward}`TauCeti.DynkinType.typeDClassicalStandardWeights`). These are the
integral vectors of norm one, so they are permuted by the Weyl group, whose reflections
$`y \mapsto y - (y \cdot x)\, x` in the roots $`x` of norm two preserve the dot product. They number
$`2n`, the degree of the standard representation, and they sum to zero: the determinant of the
standard representation is trivial on the torus.

For $`n = 1` there are no roots, and the two weights $`\pm e_0` of
$`\operatorname{SO}_2 \cong \mathbb{G}_m` lie in different Weyl orbits.

## Main definitions

* {forward}`TauCeti.DynkinType.typeDClassicalStandardWeights`: the weights $`\pm e_a` of the
  standard representation of $`\operatorname{SO}_{2n}`.

## Main results

* {forward}`TauCeti.DynkinType.mem_typeDClassicalStandardWeights`: they are the vectors $`\pm e_a`.
* {forward}`TauCeti.DynkinType.mem_typeDClassicalStandardWeights_iff_dotProduct_self_eq_one`: they
  are the vectors of norm one.
* {forward}`TauCeti.DynkinType.weylGroup_smul_mem_typeDClassicalStandardWeights_iff`: they are
  permuted by the Weyl group.
* {forward}`TauCeti.DynkinType.card_typeDClassicalStandardWeights`: there are $`2n` of them.
* {forward}`TauCeti.DynkinType.sum_typeDClassicalStandardWeights`: they sum to zero.

## References

* A. Borel, _Automorphic L-functions_, Proc. Sympos. Pure Math. 33, part 2 (1979), §2 and §I.2.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 7–9_, Ch. VIII, §13.4.
-/

public section

open Finset Matrix

namespace TauCeti.DynkinType

variable (n : ℕ)

/-- The weights $`\pm e_a` of the standard representation of $`\operatorname{SO}_{2n}`, in the
character lattice $`\mathbb{Z}^n` of its diagonal torus: the signed coordinate vectors. -/
def typeDClassicalStandardWeights : Finset (Fin n → ℤ) :=
  signedCoordinateVectors (Fin n)

/-- The standard weights of $`\operatorname{SO}_{2n}` are the signed coordinate vectors. -/
theorem typeDClassicalStandardWeights_def :
    typeDClassicalStandardWeights n = signedCoordinateVectors (Fin n) :=
  (rfl)

variable {n}

/-- The standard weights of $`\operatorname{SO}_{2n}` are the vectors $`e_a` and $`-e_a`. -/
theorem mem_typeDClassicalStandardWeights {y : Fin n → ℤ} :
    y ∈ typeDClassicalStandardWeights n ↔ ∃ a, y = Pi.single a 1 ∨ y = -Pi.single a 1 :=
  mem_signedCoordinateVectors

/-- The standard weights of $`\operatorname{SO}_{2n}` are the integral vectors of norm one. -/
theorem mem_typeDClassicalStandardWeights_iff_dotProduct_self_eq_one {y : Fin n → ℤ} :
    y ∈ typeDClassicalStandardWeights n ↔ y ⬝ᵥ y = 1 :=
  mem_signedCoordinateVectors_iff_dotProduct_self_eq_one

/-- The vector $`e_a` is a standard weight of $`\operatorname{SO}_{2n}`. -/
@[simp]
theorem single_mem_typeDClassicalStandardWeights (a : Fin n) :
    Pi.single a 1 ∈ typeDClassicalStandardWeights n :=
  mem_typeDClassicalStandardWeights.2 ⟨a, .inl rfl⟩

/-- The vector $`-e_a` is a standard weight of $`\operatorname{SO}_{2n}`. -/
@[simp]
theorem neg_single_mem_typeDClassicalStandardWeights (a : Fin n) :
    -Pi.single a 1 ∈ typeDClassicalStandardWeights n :=
  mem_typeDClassicalStandardWeights.2 ⟨a, .inr rfl⟩

/-- *The degree of the standard representation of $`\operatorname{SO}_{2n}` is $`2n`.* -/
@[simp]
theorem card_typeDClassicalStandardWeights : #(typeDClassicalStandardWeights n) = 2 * n := by
  rw [typeDClassicalStandardWeights, card_signedCoordinateVectors, Fintype.card_fin]

/-- *The standard representation of $`\operatorname{SO}_{2n}` has trivial determinant*: its weights
sum to zero. -/
@[simp]
theorem sum_typeDClassicalStandardWeights : ∑ y ∈ typeDClassicalStandardWeights n, y = 0 :=
  sum_signedCoordinateVectors

/-- *The Weyl group of $`\operatorname{SO}_{2n}` permutes the weights of its standard
representation.* -/
@[simp]
theorem weylGroup_smul_mem_typeDClassicalStandardWeights_iff
    (w : (typeDClassicalRootDatum n).weylGroup) {y : Fin n → ℤ} :
    w • y ∈ typeDClassicalStandardWeights n ↔ y ∈ typeDClassicalStandardWeights n := by
  refine RootPairing.weylGroup.smul_mem_iff_of_forall_mapsTo
    (S := (typeDClassicalStandardWeights n : Set (Fin n → ℤ)))
    (fun x y hy ↦ ?_) w
  simp only [mem_coe, mem_typeDClassicalStandardWeights_iff_dotProduct_self_eq_one,
    dotProduct_self_typeDClassicalRootDatum_reflection] at hy ⊢
  exact hy

/-! ### Checks -/

/-- `SO₄` has a standard representation of degree `4`. -/
example : #(typeDClassicalStandardWeights 2) = 4 := by simp

/-- The weight `e₀ + e₁` is not a standard weight of `SO₄`: it has norm two, it is a root. -/
example : (Pi.single 0 1 + Pi.single 1 1 : Fin 2 → ℤ) ∉ typeDClassicalStandardWeights 2 := by
  rw [mem_typeDClassicalStandardWeights_iff_dotProduct_self_eq_one]
  decide

end TauCeti.DynkinType
