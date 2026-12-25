/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing
import scripts.DocRoles

set_option doc.verso true

/-!
# The row stabiliser of an embedding

Let $`\varphi` from $`R` to $`S` be a ring homomorphism, $`e : r \hookrightarrow n` an embedding of
index types with $`n` finite and $`w` a matrix over $`S` with columns indexed by $`n`. The subgroup
$`\operatorname{embRowStabilizer}(\varphi, w, e)` of $`\operatorname{GL}(n, R)` consists of the
invertible matrices $`A` whose columns off {forward_lean}`Set.range e` are those of the identity
matrix (that is,
$`A \in \operatorname{columnRowFixingSubgroup}(R, (\operatorname{range} e)^c, \emptyset)`) and which
fix $`w` after base change along $`\varphi`: $`w \cdot \operatorname{map}(A, \varphi) = w`.

For such $`A`, the condition $`w \cdot \operatorname{map}(A, \varphi) = w` holds automatically on
the columns off $`e`, so membership only depends on the columns $`e` of $`A`.

This subgroup is unrelated to the finite adelic row stabiliser of a lattice,
the separate finite adelic row stabiliser definition.

## Main definitions

* $`\operatorname{embRowStabilizer}(\varphi, w, e)`: the row stabiliser $`H(\varphi, w, e)`.

## Main results

* {forward}`TauCeti.mem_embRowStabilizer_iff_of_mem_columnRowFixingSubgroup`: for $`z` with standard
  columns off $`e`, membership in the row stabiliser depends only on the columns $`e` of $`z`.

## References

The definition follows the formal proof in the folder grh of https://github.com/lsernau/grh-lean at
commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
[New/OneLift/ComparisonOperator/OneExchange.lean][OneExchange] (the source's row stabiliser
definition).

[OneExchange]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/ComparisonOperator/OneExchange.lean
-/

public section

open Matrix

namespace TauCeti

variable {n r m R S : Type*} [Fintype n] [DecidableEq n] [Semiring R] [Semiring S]

/-- The row stabiliser $`H(\varphi, w, e)`: the invertible matrices $`A` over {lean}`R` whose
columns off the image of {lean}`e` are those of the identity matrix and with
$`w \cdot \operatorname{map}(A, \varphi) = w`. -/
def embRowStabilizer (φ : R →+* S) (w : Matrix m n S) (e : r ↪ n) : Subgroup (GL n R) where
  carrier := {A | A ∈ columnRowFixingSubgroup R (Set.range e)ᶜ ∅ ∧
    w * (A : Matrix n n R).map φ = w}
  one_mem' := ⟨one_mem _, by simp [Matrix.map_one φ φ.map_zero φ.map_one]⟩
  mul_mem' {A B} hA hB := ⟨mul_mem hA.1 hB.1, by
    rw [Units.val_mul, Matrix.map_mul, ← Matrix.mul_assoc, hA.2, hB.2]⟩
  inv_mem' {A} hA := ⟨inv_mem hA.1, by
    conv_lhs => rw [← hA.2]
    rw [Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one φ φ.map_zero φ.map_one, Matrix.mul_one]⟩

variable {φ : R →+* S} {w : Matrix m n S} {e : r ↪ n}

/-- Membership in the row stabiliser: standard columns off the image of {lean}`e`, and
{lean}`w * (A : Matrix n n R).map φ = w`. -/
theorem mem_embRowStabilizer_iff {A : GL n R} :
    A ∈ embRowStabilizer φ w e ↔
      A ∈ columnRowFixingSubgroup R (Set.range e)ᶜ ∅ ∧ w * (A : Matrix n n R).map φ = w :=
  Iff.rfl

/-- For {lean}`z` whose columns off the image of {lean}`e` are those of the identity matrix,
{lean}`z` lies in the row stabiliser exactly when {lean}`w` times the columns {lean}`e` of
{lean}`(z : Matrix n n R).map φ` are the columns {lean}`e` of {lean}`w`. -/
@[simp]
theorem mem_embRowStabilizer_iff_of_mem_columnRowFixingSubgroup {z : GL n R}
    (hz : z ∈ columnRowFixingSubgroup R (Set.range e)ᶜ ∅) :
    z ∈ embRowStabilizer φ w e ↔
      w * ((z : Matrix n n R).submatrix id e).map φ = w.submatrix id e := by
  have hcol := (mem_columnRowFixingSubgroup_iff.mp hz).1
  rw [mem_embRowStabilizer_iff, and_iff_right hz]
  constructor
  · intro h
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun h i) (e j)
  · intro h
    ext i k
    by_cases hk : k ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hk
      simpa [Matrix.mul_apply] using congrFun (congrFun h i) j
    · have hk' : ∀ l, (z : Matrix n n R).map φ l k = (1 : Matrix n n S) l k := fun l ↦ by
        simp [hcol k hk l, Matrix.one_apply, apply_ite φ]
      simp only [Matrix.mul_apply, hk']
      rw [← Matrix.mul_apply, Matrix.mul_one]

/-- A scalar matrix fixes the coordinate row at {lean}`i` exactly when its scalar is one. -/
@[simp]
theorem scalar_mem_embRowStabilizer_iff (i : n) (u : Rˣ) :
    GeneralLinearGroup.scalar n u ∈ embRowStabilizer (RingHom.id R)
      (Matrix.of fun _ : Unit ↦ Pi.single i 1) (Function.Embedding.refl n) ↔ u = 1 := by
  constructor
  · intro h
    apply Units.ext
    have hi := congrFun (congrFun (mem_embRowStabilizer_iff.mp h).2 ()) i
    simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mul_diagonal] using hi
  · rintro rfl
    rw [map_one]
    exact one_mem _

/-- In a product of coordinate-row stabilisers, a scalar component at any index has
scalar equal to one. -/
theorem eq_one_of_mem_pi_embRowStabilizer {σ : Type*} {A : σ → Type*} [∀ j, Semiring (A j)]
    (i : σ) (e : n) {x : ∀ j, GL n (A j)}
    (hx : x ∈ Subgroup.pi Set.univ fun j ↦ embRowStabilizer (RingHom.id (A j))
      (Matrix.of fun _ : Unit ↦ Pi.single e 1) (Function.Embedding.refl n))
    {u : (A i)ˣ} (hu : x i = GeneralLinearGroup.scalar n u) : u = 1 := by
  have h := (Subgroup.mem_pi Set.univ).1 hx i (Set.mem_univ _)
  rw [hu] at h
  exact (scalar_mem_embRowStabilizer_iff e u).1 h

end TauCeti
