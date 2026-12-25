/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finitely generated projective right modules from column ranges of idempotent matrices

Let $`R` be a semiring. A matrix {forward_lean}`(M : Matrix m n R)` acts on column vectors
$`n \to R` on the left by $`v \mapsto M \ast_{v} v`, which is linear for the right $`R`-module
structure ({forward_lean}`Module Rᵐᵒᵖ`), given by {name}`Matrix.mulVecBilin` of M with scalar rings
R and Rᵐᵒᵖ. Transferring across {name}`Matrix.rangeVecMulLinearTransposeMapOpEquiv`, this file
proves projectivity of the column range of an idempotent matrix
({forward}`IsIdempotentElem.mem_range_mulVecBilin_iff`,
{forward}`IsIdempotentElem.projective_range_mulVecBilin`,
{forward}`IsIdempotentElem.eq_sum_smul_col`) and the projective presentation
{forward}`Module.Finite.exists_linearEquiv_range_mulVecBilin`.

## References

* J. Rosenberg, _Algebraic K-Theory and Its Applications_, §1.2.
* C. A. Weibel, _The K-book_, Chapter I, §2, and Chapter II, §2.
* B. Blackadar, _K-Theory for Operator Algebras_, §4.6.
-/

public section

open LinearMap Matrix MulOpposite

section ColumnRange

variable {R : Type*} [Semiring R] {ι : Type*} [Fintype ι]

/-- The column range of an idempotent matrix {lean}`e` consists of the column vectors fixed by
{lean}`e`. -/
theorem IsIdempotentElem.mem_range_mulVecBilin_iff {e : Matrix ι ι R} (he : IsIdempotentElem e)
    {v : ι → R} : v ∈ range (e.mulVecBilin R Rᵐᵒᵖ) ↔ e *ᵥ v = v :=
  (he.mulVecBilin R Rᵐᵒᵖ).mem_range_iff

/-- The column range of an idempotent matrix over {lean}`R` is a projective right {lean}`R`-module.
-/
theorem IsIdempotentElem.projective_range_mulVecBilin {e : Matrix ι ι R}
    (he : IsIdempotentElem e) : Module.Projective Rᵐᵒᵖ (range (e.mulVecBilin R Rᵐᵒᵖ)) :=
  letI : Module.Projective Rᵐᵒᵖ (range (e.transpose.map op).vecMulLinear) :=
    he.matrix_transpose_map_op.projective_range_vecMulLinear
  Module.Projective.of_equiv (rangeVecMulLinearTransposeMapOpEquiv e)

/-- Every vector {lean}`v` in the column range of an idempotent matrix {lean}`e` is the right-linear
combination {lean}`∑ j, op ((v : ι → R) j) • e.col j` of the columns of {lean}`e`. -/
theorem IsIdempotentElem.eq_sum_smul_col {e : Matrix ι ι R} (he : IsIdempotentElem e)
    (v : range (e.mulVecBilin R Rᵐᵒᵖ)) :
    v = ∑ j, op ((v : ι → R) j) •
      (⟨e.col j, e.col_mem_range_mulVecBilin j⟩ : range (e.mulVecBilin R Rᵐᵒᵖ)) := by
  ext1
  rw [Submodule.coe_sum]
  simp_rw [Submodule.coe_smul]
  exact (he.mem_range_mulVecBilin_iff.mp v.property).symm.trans (Matrix.mulVec_eq_sum _ _)

end ColumnRange

namespace Module.Finite

variable (R P : Type*) [Semiring R] [AddCommMonoid P] [Module Rᵐᵒᵖ P] [Module.Finite Rᵐᵒᵖ P]
  [Module.Projective Rᵐᵒᵖ P]

/-- *Finitely generated projective right modules come from idempotent matrices.* Every finitely
generated projective right {lean}`R`-module is $`R^{mop}`-linearly isomorphic to the column range of
an idempotent square matrix over {lean}`R`. -/
theorem exists_linearEquiv_range_mulVecBilin :
    ∃ (n : ℕ) (e : Matrix (Fin n) (Fin n) R), IsIdempotentElem e ∧
      Nonempty (P ≃ₗ[Rᵐᵒᵖ] LinearMap.range (e.mulVecBilin R Rᵐᵒᵖ)) := by
  obtain ⟨n, e', he', ⟨ψ⟩⟩ := exists_linearEquiv_range_vecMulLinear Rᵐᵒᵖ P
  let e : Matrix (Fin n) (Fin n) R := (RingEquiv.mopMatrix e').unop
  have he : IsIdempotentElem e := by
    rw [IsIdempotentElem, ← op_inj, op_mul, op_unop]
    exact (he'.map RingEquiv.mopMatrix).eq
  have htr : e.transpose.map op = e' := by
    ext i j; simp [e]
  exact ⟨n, e, he, ⟨ψ.trans (htr ▸ rangeVecMulLinearTransposeMapOpEquiv e)⟩⟩

end Module.Finite
