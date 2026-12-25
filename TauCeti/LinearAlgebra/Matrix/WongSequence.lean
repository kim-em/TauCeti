/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.LinearAlgebra.Matrix.ToLin
import scripts.DocRoles

set_option doc.verso true

/-!
# The Wong sequence of a matrix pencil

For matrices $`B` and $`A` of the same shape, the _Wong sequence_ of the pencil $`\lambda B + A` is
the increasing sequence of submodules of the domain

  $`\mathcal{W}_0 = 0`, $`\mathcal{W}_{k+1} = B^{-1}(A \mathcal{W}_k)`,

where $`B^{-1}` is the preimage under $`x \mapsto B x`. Its first term after $`0` is the kernel of
$`B`. The sequence transforms under $`(B, A) \mapsto (P B Q, P A Q)` by the change of coordinates
$`Q` when $`P` and $`Q` are invertible. Quantities preserved by this coordinate isomorphism are
therefore invariants of the pencil. For a regular pencil of square matrices over a field, its union
is the space of the nilpotent part of the Weierstrass form, and the index at which it becomes
stationary is the nilpotency index.

This matrix specialization uses the general construction {name}`LinearMap.iterateMapComap` for
linear maps between arbitrary modules.

## Main definitions

* {forward}`Matrix.wongSequence` applied to $`B`, $`A` and $`k`: the $`k`-th term $`\mathcal{W}_k`
  of the Wong sequence.

## Main results

* {forward}`Matrix.mem_wongSequence_succ`: $`x \in \mathcal{W}_{k+1}` exactly when $`B x = A z` for
  some $`z \in \mathcal{W}_k`.
* {forward}`Matrix.wongSequence_one`: $`\mathcal{W}_1` is the kernel of $`B`.
* {forward}`Matrix.monotone_wongSequence`: the sequence is increasing.

## References

* K.-T. Wong, _The eigenvalue problem $`\lambda T x + S x`_, J. Differential Equations 16 (1974),
  270–280.
* T. Berger, A. Ilchmann, S. Trenn, _The quasi-Weierstraß form for regular matrix pencils_,
  Linear Algebra Appl. 436 (2012), 4052–4069.
-/

public section

namespace Matrix

variable {K m n : Type*} [CommSemiring K] [Fintype n]

/-- The _Wong sequence_ of the pencil $`\lambda B + A`: the submodules $`\mathcal{W}_0 = 0` and
$`\mathcal{W}_{k+1} = B^{-1}(A \mathcal{W}_k)` of the domain, the preimage under $`x \mapsto B x` of
the image of $`\mathcal{W}_k` under $`x \mapsto A x`. -/
def wongSequence (B A : Matrix m n K) (k : ℕ) : Submodule K (n → K) :=
  B.mulVecLin.iterateMapComap A.mulVecLin k ⊥

variable (B A : Matrix m n K)

/-- The Wong sequence starts at the zero submodule. -/
@[simp]
theorem wongSequence_zero : wongSequence B A 0 = ⊥ := (rfl)

/-- The recursion of the Wong sequence: $`\mathcal{W}_{k+1} = B^{-1}(A \mathcal{W}_k)`. -/
theorem wongSequence_succ (k : ℕ) :
    wongSequence B A (k + 1) = ((wongSequence B A k).map A.mulVecLin).comap B.mulVecLin := by
  simp only [wongSequence, LinearMap.iterateMapComap, Function.iterate_succ_apply']

variable {B A} in
/-- A vector {lean}`x` lies in $`\mathcal{W}_{k+1}` exactly when $`B x = A z` for some
$`z \in \mathcal{W}_k`. -/
theorem mem_wongSequence_succ {k : ℕ} {x : n → K} :
    x ∈ wongSequence B A (k + 1) ↔ ∃ z ∈ wongSequence B A k, A *ᵥ z = B *ᵥ x := by
  simp only [wongSequence_succ, Submodule.mem_comap, Submodule.mem_map, mulVecLin_apply]

/-- The first term of the Wong sequence after $`0` is the kernel of {lean}`B`. -/
@[simp]
theorem wongSequence_one : wongSequence B A 1 = LinearMap.ker B.mulVecLin := by
  rw [wongSequence_succ, wongSequence_zero, Submodule.map_bot, Submodule.comap_bot]

/-- The Wong sequence is increasing. -/
theorem monotone_wongSequence : Monotone (wongSequence B A) := by
  exact monotone_nat_of_le_succ (B.mulVecLin.iterateMapComap_le_succ A.mulVecLin ⊥ (by simp))

end Matrix
