/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Lagrangians of a matrix

Let $`A` be a square matrix on $`n` over a commutative semiring with involution, and consider the
sesquilinear form $`\langle x, y \rangle = \operatorname{star}(x) \cdot_v (A *_v y)`
({name}`Matrix.toLinearMap₂'Aux` applied to {name}`starRingEnd` $`R`, {name}`RingHom.id` $`R` and
$`A`). A **Lagrangian** of $`A` ({forward}`Matrix.IsLagrangian` $`A` $`L`) is a submodule $`L` of
$`R^n` equal to its orthogonal for this form.

The orthogonal of the column span of a frame {forward_lean}`(k : Matrix n p R)` is the kernel of
$`k^{\mathsf{H}} A` ({forward}`Matrix.orthogonalBilin_range_mulVecLin`), so the column span of $`k`
is a Lagrangian exactly when it is that kernel.

This is the matrix counterpart of
{name (scope := "TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Lagrangian")}`TauCeti.SignedHermitianSpace.IsLagrangian`,
which asks for a left-separating hermitian form; here no assumption is made on $`A`. The form is
taken as {name}`Matrix.toLinearMap₂'Aux` rather than {name}`Matrix.toLinearMapₛₗ₂'`, which is the
same map but needs {forward_lean}`DecidableEq n` (as Mathlib does for
{name (scope := "Mathlib.LinearAlgebra.Matrix.BilinearForm")}`Matrix.toBilin'Aux`).

## Main definitions

* {forward}`Matrix.IsLagrangian` $`A` $`L`: $`L` is equal to its orthogonal for the form of $`A`.

## Main results

* {forward}`Matrix.orthogonalBilin_range_mulVecLin`: the orthogonal of the column span of $`k` is
  the kernel of $`k^{\mathsf{H}} A`.
* {forward}`Matrix.IsLagrangian.mem_iff`: a vector lies in a Lagrangian $`L` exactly when it is
  orthogonal to $`L`.
-/

public section

open Matrix

variable {R : Type*} [CommSemiring R] [StarRing R] {n p : Type*} [Fintype n] [Fintype p]

namespace Matrix

/-- *The orthogonal of the column span of a frame*: a vector $`y` is orthogonal to the columns of
{lean}`k` for the form of {lean}`A` exactly when {forward_lean}`kᴴ A y = 0`. -/
theorem orthogonalBilin_range_mulVecLin (A : Matrix n n R) (k : Matrix n p R) :
    (LinearMap.range k.mulVecLin).orthogonalBilin (toLinearMap₂'Aux (S₁ := R) (starRingEnd R)
      (RingHom.id R) A) = LinearMap.ker (kᴴ * A).mulVecLin := by
  ext y
  simp only [Submodule.mem_orthogonalBilin_range, mulVecLin_apply,
    toLinearMap₂'Aux_star_apply, star_mulVec_dotProduct, mulVec_mulVec, LinearMap.mem_ker]
  -- Test against `star w` for every `w`.
  exact ⟨fun h ↦ dotProduct_eq_zero_iff.1 fun w ↦ by rw [dotProduct_comm, ← h (star w), star_star],
    fun h a ↦ by rw [h, dotProduct_zero]⟩

/-- A *Lagrangian* of the matrix {lean}`A`: a submodule {lean}`L` of $`R^n` equal to its orthogonal
for the form $`\langle x, y \rangle = \operatorname{star}(x) \cdot_v (A *_v y)`. -/
def IsLagrangian (A : Matrix n n R) (L : Submodule R (n → R)) : Prop :=
  L.orthogonalBilin (toLinearMap₂'Aux (S₁ := R) (starRingEnd R) (RingHom.id R) A) = L

variable {A : Matrix n n R} {L : Submodule R (n → R)}

/-- The defining self-orthogonality condition for a Lagrangian. -/
theorem isLagrangian_def :
    A.IsLagrangian L ↔
      L.orthogonalBilin (toLinearMap₂'Aux (S₁ := R) (starRingEnd R) (RingHom.id R) A) = L :=
  Iff.rfl

/-- {lean}`L` is a Lagrangian of {lean}`A` when $`y \in L` exactly if
$`\operatorname{star}(x) \cdot_v (A *_v y) = 0` for all $`x \in L`. -/
theorem isLagrangian_iff :
    A.IsLagrangian L ↔ ∀ y, y ∈ L ↔ ∀ x ∈ L, star x ⬝ᵥ A *ᵥ y = 0 := by
  simp only [isLagrangian_def, SetLike.ext_iff, Submodule.mem_orthogonalBilin,
    toLinearMap₂'Aux_star_apply]
  exact forall_congr' fun _ ↦ Iff.comm

/-- A vector lies in a Lagrangian {lean}`L` exactly when it is orthogonal to {lean}`L`. -/
theorem IsLagrangian.mem_iff (hL : A.IsLagrangian L) {y : n → R} :
    y ∈ L ↔ ∀ x ∈ L, star x ⬝ᵥ A *ᵥ y = 0 :=
  isLagrangian_iff.1 hL y

/-- The form of {lean}`A` vanishes on pairs of vectors of a Lagrangian. -/
theorem IsLagrangian.dotProduct_eq_zero (hL : A.IsLagrangian L) {x y : n → R} (hx : x ∈ L)
    (hy : y ∈ L) : star x ⬝ᵥ A *ᵥ y = 0 :=
  hL.mem_iff.1 hy x hx

end Matrix
