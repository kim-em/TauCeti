/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonal complements from dual bases

Let $`B` be a nondegenerate bilinear form on a finite-dimensional vector space $`V`, let $`c` be a
basis of $`V` indexed by $`\iota \oplus \kappa`, and let $`b` =
{name}`LinearMap.BilinForm.dualBasis` applied to the flip of $`B` ({name}`LinearMap.flip`), the
nondegeneracy hB.flip of that flip, and $`c` be the basis with
$`B(c(i), b(j)) = \text{if } i = j \text{ then } 1 \text{ else } 0`. Then the $`B`-orthogonal
complement $`W^\perp = \{y \mid \forall w \in W,\ B(w, y) = 0\}` ({name}`Submodule.orthogonalBilin`)
of the span $`W` of the $`\iota`-vectors of $`c` is the span of the $`\kappa`-vectors of $`b`. So a
basis of $`V` extending a basis of $`W` gives, through its dual basis, a basis of $`W^\perp`.

No symmetry of $`B` is assumed: $`W^\perp` uses the chirality of {name}`Submodule.orthogonalBilin`,
with $`W` in the first argument of $`B`.

## Main results

* {forward}`LinearMap.BilinForm.span_range_flip_dualBasis_inr`: the $`\kappa`-vectors of the
  ({name}`LinearMap.flip` of $`B`)-dual basis of $`c` span the orthogonal complement of the span of
  the $`\iota`-vectors of $`c`.
-/

public section

open Module

namespace LinearMap.BilinForm

variable {K V ι κ : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

/-- For a basis {lean}`c` of {lean}`V` indexed by $`\iota \oplus \kappa`, the {lean}`κ`-vectors of
the basis $`b` with $`B(c(i), b(j)) = \text{if } i = j \text{ then } 1 \text{ else } 0` span the
orthogonal complement $`\{y \mid \forall w \in W,\ B(w, y) = 0\}` of the span $`W` of the
{lean}`ι`-vectors of {lean}`c`. -/
theorem span_range_flip_dualBasis_inr [Finite ι] [Finite κ] [DecidableEq ι] [DecidableEq κ]
    (hB : B.Nondegenerate) (c : Basis (ι ⊕ κ) K V) :
    Submodule.span K (Set.range (B.flip.dualBasis hB.flip c ∘ Sum.inr)) =
      (Submodule.span K (Set.range (c ∘ Sum.inl))).orthogonalBilin B := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  set b := B.flip.dualBasis hB.flip c
  have hcb (j j' : ι ⊕ κ) : B (c j) (b j') = if j = j' then 1 else 0 := by
    simpa [b] using apply_dualBasis_left (B := B.flip) hB.flip c j' j
  refine le_antisymm (Submodule.span_le.2 ?_) fun y hy ↦ ?_
  · rintro _ ⟨k, rfl⟩
    simp [hcb]
  · rw [← b.sum_repr y, Fintype.sum_sum_type]
    have h0 (i : ι) : b.repr y (.inl i) = 0 := by
      simpa [b, dualBasis_repr_apply] using hy (c (.inl i)) (Submodule.subset_span ⟨i, rfl⟩)
    simp only [h0, zero_smul, Finset.sum_const_zero, zero_add]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end LinearMap.BilinForm
