/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Reachable
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariance of the reachable subspace under feedback and coordinate changes

For a linear time-invariant control system with state matrix
{forward_lean (ns := Matrix)}`(A : Matrix n n R)` and input matrix
{forward_lean (ns := Matrix)}`(B : Matrix n m R)`, the reachable subspace
{forward}`Matrix.reachableSubspace` of $`(A, B)` and controllability
{forward}`Matrix.IsControllable` of $`(A, B)` are invariant under the feedback group:

* State feedback $`u = F x`, replacing $`A` by $`A + B \cdot F`, leaves the reachable subspace
  unchanged over any commutative ring (and never enlarges it over any commutative semiring).
* An invertible change of input coordinates $`G`, replacing $`B` by $`B \cdot G` (or more generally
  right-multiplying $`B` by any matrix with surjective {name}`Matrix.mulVecLin`), leaves the
  reachable subspace unchanged over any commutative semiring.
* Any intertwining map $`M` satisfying $`A' \cdot M = M \cdot A` maps
  {forward}`Matrix.reachableSubspace` of $`(A, B)` onto {forward}`Matrix.reachableSubspace` of
  $`(A', M \cdot B)`; in particular, a change of state coordinates $`P` maps the reachable subspace
  by {name}`Matrix.mulVecLin` of $`P` and preserves controllability.

Combining the three actions shows that $`(P (A + B F) P^{-1}, P B G)` is controllable if and only if
$`(A, B)` is, over any commutative ring.

## Main results

* {forward}`Matrix.reachableSubspace_add_mul_le`: state feedback cannot enlarge the reachable
  subspace over a commutative semiring.
* {forward}`Matrix.reachableSubspace_mul_right_of_surjective`,
  {forward}`Matrix.reachableSubspace_mul_units`: right-multiplying $`B` by a surjective matrix or a
  unit preserves the reachable subspace.
* {forward}`Matrix.reachableSubspace_mul_of_mul_eq`, {forward}`Matrix.reachableSubspace_units_conj`:
  equivariance of the reachable subspace under intertwining maps and changes of state coordinates.
* {forward}`Matrix.feedback_pow_sub_mem_reachableSubspace`: two feedback trajectories from the same
  state differ by a reachable state at every step.
* {forward}`Matrix.reachableSubspace_add_mul`: state feedback leaves the reachable subspace
  unchanged over a commutative ring.
* {forward}`Matrix.isControllable_units_conj_iff`: controllability is invariant under changes of
  state and input coordinates and state feedback.

## References

* Eduardo D. Sontag, _Mathematical Control Theory: Deterministic Finite Dimensional Systems_,
  second edition, Springer, 1998: Lemma/Exercise 5.1.2 (p. 184) and Lemma/Exercise 5.1.8 (p. 185).
-/

public section

namespace Matrix

variable {R : Type*} {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

section CommSemiring

variable [CommSemiring R]

/-- Adding state feedback $`B \cdot F` cannot enlarge the reachable subspace. -/
theorem reachableSubspace_add_mul_le (A : Matrix n n R) (B : Matrix n m R) (F : Matrix m n R) :
    reachableSubspace (A + B * F) B ≤ reachableSubspace A B :=
  reachableSubspace_le (mulVec_mem_reachableSubspace (A := A) (B := B)) fun x hx => by
    rw [add_mulVec, ← mulVec_mulVec]
    exact add_mem (mulVec_mem_reachableSubspace_of_mem hx) (mulVec_mem_reachableSubspace _)

/-- Right-multiplying the input matrix {lean}`B` by any matrix {lean}`M` can only shrink the
reachable subspace. -/
theorem reachableSubspace_mul_right_le {m' : Type*} [Fintype m']
    (A : Matrix n n R) (B : Matrix n m R) (M : Matrix m m' R) :
    reachableSubspace A (B * M) ≤ reachableSubspace A B :=
  reachableSubspace_le
    (fun v => by rw [← mulVec_mulVec]; exact mulVec_mem_reachableSubspace _)
    fun _ => mulVec_mem_reachableSubspace_of_mem

/-- Right-multiplying the input matrix {lean}`B` by a matrix with surjective {name}`mulVecLin`
preserves the reachable subspace. -/
theorem reachableSubspace_mul_right_of_surjective {m' : Type*} [Fintype m']
    (A : Matrix n n R) (B : Matrix n m R) {M : Matrix m m' R}
    (hM : Function.Surjective M.mulVecLin) :
    reachableSubspace A (B * M) = reachableSubspace A B :=
  le_antisymm (reachableSubspace_mul_right_le A B M) <|
    reachableSubspace_le (fun v => by
      obtain ⟨w, hw⟩ := hM v
      rw [← hw, mulVecLin_apply, mulVec_mulVec]
      exact mulVec_mem_reachableSubspace (A := A) (B := B * M) w)
      fun _ => mulVec_mem_reachableSubspace_of_mem

/-- An invertible change of input coordinates {lean}`G` preserves the reachable subspace.
The simplifier removes the input change before simplifying either matrix. -/
@[simp↓]
theorem reachableSubspace_mul_units [DecidableEq m] (A : Matrix n n R) (B : Matrix n m R)
    (G : (Matrix m m R)ˣ) :
    reachableSubspace A (B * (G : Matrix m m R)) = reachableSubspace A B :=
  reachableSubspace_mul_right_of_surjective A B fun v =>
    ⟨(↑G⁻¹ : Matrix m m R) *ᵥ v, by simp [mulVec_mulVec]⟩

/-- An invertible change of input coordinates {lean}`G` preserves controllability. -/
@[simp↓]
theorem isControllable_mul_units_iff [DecidableEq m] (A : Matrix n n R) (B : Matrix n m R)
    (G : (Matrix m m R)ˣ) :
    IsControllable A (B * (G : Matrix m m R)) ↔ IsControllable A B := by
  simp only [isControllable_iff, reachableSubspace_mul_units]

/-- If {lean}`M` intertwines {lean}`A` and {lean}`A'` ($`A' \cdot M = M \cdot A`), then
{lean}`M.mulVecLin` maps the reachable subspace of $`(A, B)` onto that of $`(A', M \cdot B)`. -/
theorem reachableSubspace_mul_of_mul_eq {n' : Type*} [Fintype n'] [DecidableEq n']
    {A : Matrix n n R} {A' : Matrix n' n' R} (B : Matrix n m R) {M : Matrix n' n R}
    (hMA : A' * M = M * A) :
    reachableSubspace A' (M * B) = (reachableSubspace A B).map M.mulVecLin := by
  refine le_antisymm ?_ ?_
  · refine reachableSubspace_le (fun v => ?_) ?_
    · rw [← mulVec_mulVec]
      exact Submodule.mem_map_of_mem (mulVec_mem_reachableSubspace v)
    · rintro _ ⟨x, hx, rfl⟩
      rw [mulVecLin_apply, mulVec_mulVec, hMA, ← mulVec_mulVec]
      exact Submodule.mem_map_of_mem (mulVec_mem_reachableSubspace_of_mem hx)
  · rw [Submodule.map_le_iff_le_comap]
    refine reachableSubspace_le (fun v => ?_) fun x hx => ?_
    · rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec]
      exact mulVec_mem_reachableSubspace v
    · rw [Submodule.mem_comap, mulVecLin_apply] at hx ⊢
      rw [mulVec_mulVec, ← hMA, ← mulVec_mulVec]
      exact mulVec_mem_reachableSubspace_of_mem hx

/-- If {lean}`M` intertwines {lean}`A` and {lean}`A'` ($`A' \cdot M = M \cdot A`) and
{lean}`M.mulVecLin` is bijective, then $`(A', M \cdot B)` is controllable if and only if $`(A, B)`
is. -/
theorem isControllable_mul_of_mul_eq_iff {n' : Type*} [Fintype n'] [DecidableEq n']
    {A : Matrix n n R} {A' : Matrix n' n' R} (B : Matrix n m R) {M : Matrix n' n R}
    (hMA : A' * M = M * A) (hM : Function.Bijective M.mulVecLin) :
    IsControllable A' (M * B) ↔ IsControllable A B := by
  rw [isControllable_iff, isControllable_iff, reachableSubspace_mul_of_mul_eq B hMA]
  exact map_eq_top_iff (Submodule.orderIsoMapComapOfBijective M.mulVecLin hM)

/-- Under a change of state coordinates {lean}`P`, the reachable subspace transforms by
{name}`Matrix.mulVecLin` of $`P`. The simplifier applies this before rewriting the coerced inverse.
-/
@[simp↓]
theorem reachableSubspace_units_conj (A : Matrix n n R) (B : Matrix n m R)
    (P : (Matrix n n R)ˣ) :
    reachableSubspace ((P : Matrix n n R) * A * ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R))
        ((P : Matrix n n R) * B) =
      (reachableSubspace A B).map (P : Matrix n n R).mulVecLin :=
  reachableSubspace_mul_of_mul_eq B (by simp [Matrix.mul_assoc])

/-- A change of state coordinates {lean}`P` preserves controllability. -/
@[simp↓]
theorem isControllable_units_conj_mul_iff (A : Matrix n n R) (B : Matrix n m R)
    (P : (Matrix n n R)ˣ) :
    IsControllable ((P : Matrix n n R) * A * ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R))
        ((P : Matrix n n R) * B) ↔
      IsControllable A B :=
  isControllable_mul_of_mul_eq_iff B (by simp [Matrix.mul_assoc]) <|
    Function.bijective_iff_has_inverse.2
      ⟨((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R).mulVecLin,
        fun x => by simp [mulVec_mulVec], fun x => by simp [mulVec_mulVec]⟩

end CommSemiring

section CommRing

variable [CommRing R]

/-- Powers of any two feedback matrices induce the same map modulo the reachable subspace. -/
theorem feedback_pow_sub_mem_reachableSubspace
    (A : Matrix n n R) (B : Matrix n m R)
    (F G : Matrix m n R) (k : ℕ) (x : n → R) :
    (A + B * F) ^ k *ᵥ x - (A + B * G) ^ k *ᵥ x ∈ reachableSubspace A B := by
  induction k with
  | zero => simp
  | succ k ih =>
    let y := (A + B * F) ^ k *ᵥ x
    let z := (A + B * G) ^ k *ᵥ x
    have h : A *ᵥ (y - z) + B *ᵥ (F *ᵥ y - G *ᵥ z) ∈ reachableSubspace A B :=
      add_mem (mulVec_mem_reachableSubspace_of_mem ih) (mulVec_mem_reachableSubspace _)
    simpa only [pow_succ', ← mulVec_mulVec, add_mulVec, add_sub_add_comm, mulVec_sub, y, z] using h

/-- State feedback does not change the reachable subspace:
{lean}`reachableSubspace (A + B * F) B = reachableSubspace A B` for every {lean}`F`. -/
@[simp]
theorem reachableSubspace_add_mul (A : Matrix n n R) (B : Matrix n m R) (F : Matrix m n R) :
    reachableSubspace (A + B * F) B = reachableSubspace A B :=
  le_antisymm (reachableSubspace_add_mul_le A B F) <| by
    simpa [Matrix.mul_neg, add_neg_cancel_right] using
      reachableSubspace_add_mul_le (A + B * F) B (-F)

/-- State feedback preserves controllability. -/
@[simp]
theorem isControllable_add_mul_iff (A : Matrix n n R) (B : Matrix n m R) (F : Matrix m n R) :
    IsControllable (A + B * F) B ↔ IsControllable A B := by
  simp only [isControllable_iff, reachableSubspace_add_mul]

/-- Controllability is invariant under a change of state coordinates {lean}`P`, an invertible change
of input coordinates {lean}`G` and state feedback {lean}`F`. -/
theorem isControllable_units_conj_iff [DecidableEq m] (A : Matrix n n R) (B : Matrix n m R)
    (P : (Matrix n n R)ˣ) (G : (Matrix m m R)ˣ) (F : Matrix m n R) :
    IsControllable
        ((P : Matrix n n R) * (A + B * F) * ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R))
        ((P : Matrix n n R) * B * (G : Matrix m m R)) ↔
      IsControllable A B := by
  rw [isControllable_mul_units_iff, isControllable_units_conj_mul_iff, isControllable_add_mul_iff]

end CommRing

end Matrix
