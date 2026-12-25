/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Comap
public import TauCeti.GroupTheory.TitsSystem.TypeA
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Monomial
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard Tits systems of the special linear groups

Let $`B` be the subgroup of upper-triangular matrices in $`\operatorname{SL}_{n+1}(k)` and let $`N`
be the subgroup of determinant-one monomial matrices. Over every field, these form a Tits system
whose Weyl group is the symmetric group on the coordinates, with the adjacent transpositions
$`(i\ i{+}1)` as simple reflections. In particular, the general Bruhat decomposition of a Tits
system applies to $`\operatorname{SL}_{n+1}(k)`.

The Tits system is pulled back from the standard Tits system of $`\operatorname{GL}_{n+1}(k)` along
the inclusion $`\operatorname{SL}_{n+1}(k) \to \operatorname{GL}_{n+1}(k)`: every invertible matrix
is a determinant-one matrix times the diagonal matrix $`\operatorname{diag}(\det g, 1, \ldots, 1)`,
which lies in $`B \cap N` for $`\operatorname{GL}_{n+1}(k)`.

When the determinant-one diagonal torus separates coordinates, as it does over every field with a
unit whose square is not one, $`N` is the normalizer of the diagonal torus of
$`\operatorname{SL}_{n+1}(k)` ({forward}`TauCeti.slTitsSystem_subgroupN_eq_normalizer`). Without
that hypothesis the normalizer can be larger: over $`\mathbb{F}_3` the diagonal torus of
$`\operatorname{SL}_2` is the centre $`\{\pm 1\}`, whose normalizer is all of
$`\operatorname{SL}_2(\mathbb{F}_3)`, while the monomial matrices still give a Tits system.

## Main declarations

* {forward}`TauCeti.slTitsSystem`: the standard Tits system of $`\operatorname{SL}_{n+1}(k)`.
* {forward}`TauCeti.mem_slTitsSystem_subgroupB_iff`: its $`B` consists of the upper-triangular
  matrices.
* {forward}`TauCeti.slTitsSystem_subgroupN_eq_normalizer`: its $`N` is the normalizer of the
  diagonal torus when that torus separates coordinates.
* {forward}`TauCeti.slTitsSystemWeylGroupMulEquivPerm`: its Weyl group is the symmetric group on the
  coordinates.
* {forward}`TauCeti.slTitsSystem_simple`: its simple reflections are the adjacent transpositions.
* {forward}`TauCeti.slTitsSystem_subgroupB_inf_subgroupN`: its $`B \cap N` is the diagonal torus.
* {forward}`TauCeti.normalCore_slTitsSystem_subgroupB`: the normal core of its $`B` is the preimage
  of the normal core of the upper-triangular subgroup of $`\operatorname{GL}_{n+1}(k)`.
* {forward}`TauCeti.isIrreducible_slTitsSystem`: its Weyl group is irreducible.

## References

* J. E. Humphreys, _Linear Algebraic Groups_ (1975), Sections 29.1 and 29.2.
* R. Steinberg, _Lectures on Chevalley Groups_, Section 3.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4–6_, Chapter IV, §2.
-/

public section

open Matrix

namespace TauCeti

universe u

noncomputable section

variable (k : Type u) [Field k] (n : ℕ)

/-- Every invertible matrix is a determinant-one matrix times an element of $`B \cap N` for the
standard $`\operatorname{GL}_{n+1}` Tits system. -/
private theorem exists_toGL_mul_mem_inf (g : GL (Fin (n + 1)) k) :
    ∃ x : SpecialLinearGroup (Fin (n + 1)) k,
      ∃ t ∈ (glTitsSystem k n).subgroupB ⊓ (glTitsSystem k n).subgroupN,
        SpecialLinearGroup.toGL x * t = g := by
  obtain ⟨x, u, hxu⟩ := g.exists_toGL_mul_eq
  refine ⟨x, GeneralLinearGroup.diagonal u, ?_, hxu⟩
  rw [glTitsSystem_subgroupB_inf_subgroupN]
  exact mem_diagonalTorus_iff_exists_diagGL.mpr ⟨u, rfl⟩

/-- The standard Tits system of $`\operatorname{SL}_{n+1}(k)`: $`B` is the upper-triangular
subgroup, $`N` is the subgroup of monomial matrices, and the simple reflections are the classes
corresponding to the adjacent transpositions $`(i\ i{+}1)`. It is the pullback of the standard Tits
system of $`\operatorname{GL}_{n+1}(k)` along the inclusion
$`\operatorname{SL}_{n+1}(k) \to \operatorname{GL}_{n+1}(k)`. -/
def slTitsSystem : TitsSystem (SpecialLinearGroup (Fin (n + 1)) k) :=
  (glTitsSystem k n).comap SpecialLinearGroup.toGL (exists_toGL_mul_mem_inf k n)

/-- The $`B` subgroup of the standard $`\operatorname{SL}_{n+1}` Tits system is the preimage of the
upper-triangular subgroup of $`\operatorname{GL}_{n+1}`. -/
theorem slTitsSystem_subgroupB :
    (slTitsSystem k n).subgroupB =
      (upperTriangularGroup (Fin (n + 1)) k).comap SpecialLinearGroup.toGL := by
  rw [slTitsSystem, TitsSystem.comap_subgroupB, glTitsSystem_subgroupB]

/-- An element of $`\operatorname{SL}_{n+1}(k)` lies in the $`B` subgroup of the standard Tits
system exactly when it is upper triangular. -/
@[simp]
theorem mem_slTitsSystem_subgroupB_iff {g : SpecialLinearGroup (Fin (n + 1)) k} :
    g ∈ (slTitsSystem k n).subgroupB ↔
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) k).IsUpperTriangular := by
  rw [slTitsSystem_subgroupB, Subgroup.mem_comap, UpperTriangularGroup.mem_iff,
    SpecialLinearGroup.coe_GL_coe_matrix]

/-- The $`N` subgroup of the standard $`\operatorname{SL}_{n+1}` Tits system is the preimage of the
monomial subgroup of $`\operatorname{GL}_{n+1}`, that is, the subgroup of determinant-one monomial
matrices. -/
@[simp]
theorem slTitsSystem_subgroupN :
    (slTitsSystem k n).subgroupN = (monomialGL k (n + 1)).comap SpecialLinearGroup.toGL := by
  rw [slTitsSystem, TitsSystem.comap_subgroupN, glTitsSystem_subgroupN]

/-- When the determinant-one diagonal torus separates coordinates, the $`N` subgroup of the standard
$`\operatorname{SL}_{n+1}` Tits system is the normalizer of the diagonal torus of
$`\operatorname{SL}_{n+1}`. -/
theorem slTitsSystem_subgroupN_eq_normalizer
    (hsep : SpecialLinearGroup.DiagonalTorusSeparatesCoordinates k (n + 1)) :
    (slTitsSystem k n).subgroupN =
      Subgroup.normalizer
        (SpecialLinearGroup.diagonalTorus k (n + 1) :
          Set (SpecialLinearGroup (Fin (n + 1)) k)) := by
  rw [slTitsSystem_subgroupN, SpecialLinearGroup.normalizer_diagonalTorus_eq_comap_monomialGL hsep]

/-- The Weyl group of the standard $`\operatorname{SL}_{n+1}` Tits system is the permutation group
of its coordinates. It is the Weyl group of the standard $`\operatorname{GL}_{n+1}` Tits system,
transported along the inclusion. -/
def slTitsSystemWeylGroupMulEquivPerm :
    (slTitsSystem k n).WeylGroup ≃* Equiv.Perm (Fin (n + 1)) :=
  ((glTitsSystem k n).comapWeylGroupMulEquiv _ _).trans (glTitsSystemWeylGroupMulEquivPerm k n)

/-- The Weyl-group identification of $`\operatorname{SL}_{n+1}` factors through that of
$`\operatorname{GL}_{n+1}`: the class of a determinant-one monomial matrix goes to the permutation
of its class in the $`\operatorname{GL}_{n+1}` Weyl group. -/
@[simp]
theorem slTitsSystemWeylGroupMulEquivPerm_mk (g : (slTitsSystem k n).subgroupN) :
    slTitsSystemWeylGroupMulEquivPerm k n (QuotientGroup.mk g) =
      glTitsSystemWeylGroupMulEquivPerm k n
        (QuotientGroup.mk ⟨SpecialLinearGroup.toGL (g : SpecialLinearGroup (Fin (n + 1)) k), by
          simpa only [slTitsSystem_subgroupN, Subgroup.mem_comap, glTitsSystem_subgroupN]
            using g.property⟩) :=
  -- `slTitsSystem` is by definition the pullback of `glTitsSystem` along `toGL`.
  congrArg (glTitsSystemWeylGroupMulEquivPerm k n)
    ((glTitsSystem k n).comapWeylGroupMulEquiv_mk _ (exists_toGL_mul_mem_inf k n) g)

/-- The simple reflections of the standard $`\operatorname{SL}_{n+1}` Tits system correspond to the
adjacent transpositions $`(i\ i{+}1)`. -/
@[simp]
theorem slTitsSystem_simple :
    (slTitsSystem k n).simple =
      slTitsSystemWeylGroupMulEquivPerm k n ⁻¹'
        Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ := by
  have h := (glTitsSystem k n).comap_simple _ (exists_toGL_mul_mem_inf k n)
  rw [glTitsSystem_simple_eq_preimage, ← Set.preimage_comp] at h
  exact h

/-- In the standard $`\operatorname{SL}_{n+1}` Tits system, $`B \cap N` is the diagonal torus of
$`\operatorname{SL}_{n+1}(k)`: a monomial matrix that is upper triangular is diagonal. -/
theorem slTitsSystem_subgroupB_inf_subgroupN :
    (slTitsSystem k n).subgroupB ⊓ (slTitsSystem k n).subgroupN =
      SpecialLinearGroup.diagonalTorus k (n + 1) := by
  ext g
  rw [slTitsSystem_subgroupB, slTitsSystem_subgroupN, ← Subgroup.comap_inf,
    UpperTriangularGroup.inf_monomialGL_eq, Subgroup.mem_comap,
    SpecialLinearGroup.mem_diagonalTorus_iff_toGL_mem]

/-- The normal core $`\bigcap g B g^{-1}` of the $`B` subgroup of the standard
$`\operatorname{SL}_{n+1}` Tits system is the preimage of the normal core of the upper-triangular
subgroup of $`\operatorname{GL}_{n+1}(k)`. -/
theorem normalCore_slTitsSystem_subgroupB :
    (slTitsSystem k n).subgroupB.normalCore =
      (upperTriangularGroup (Fin (n + 1)) k).normalCore.comap SpecialLinearGroup.toGL := by
  rw [slTitsSystem, TitsSystem.normalCore_comap_subgroupB, glTitsSystem_subgroupB]

/-- *The Weyl group of the standard $`\operatorname{SL}_{n+1}` Tits system is irreducible*: it is
the symmetric group on the coordinates, with the adjacent transpositions as simple reflections. -/
theorem isIrreducible_slTitsSystem : (slTitsSystem k n).IsIrreducible :=
  (slTitsSystem k n).isIrreducible_of_simple_eq_preimage_range_swap
    (slTitsSystemWeylGroupMulEquivPerm k n) (slTitsSystem_simple k n)

end

end TauCeti
