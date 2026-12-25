/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.symplecticGroup`, `Matrix.J`, and the `SymplecticGroup` lemmas occur in the
-- statements below.
public import TauCeti.LinearAlgebra.SymplecticGroup
-- This module supplies general-linear-group reindexing and re-exports the `GL` notation and its
-- matrix coercion.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
-- `GLSymplectic.upperUnipotent` is built from `Matrix.upperBlockGL`, which its compiled body uses.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic group as a subgroup of the general linear group

For a commutative ring $`R` and a finite index type $`l`, the matrices $`M` with $`M J M^T = J` form
Mathlib's {name}`Matrix.symplecticGroup` of $`l` and $`R`, a {name}`Submonoid` of the matrix monoid
whose elements happen to be invertible: its inverse is a separate {name}`Inv` instance, and its
{name}`Group` structure is built by hand. The algebraic-group development instead needs the
symplectic group *inside the general linear group* — the concrete target that the points of the
symplectic group scheme will be identified with, the way
{name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel")}`TauCeti.GL2Borel` is the
concrete target for the Borel coordinate Hopf algebra.

{forward}`TauCeti.GLSymplectic` is that subgroup of $`\operatorname{GL} (l \oplus l) R`. Its carrier
is literally membership of the underlying matrix in {name}`Matrix.symplecticGroup` of $`l` and $`R`,
so the defining conditions $`M J M^T = J` and $`M^T J M = J` transfer directly, and
{forward}`TauCeti.GLSymplectic.mulEquivSymplecticGroup` identifies the subgroup with Mathlib's group
so that neither view is reproved from the other. Invertibility costs nothing: Mathlib's symplectic
group is a group, so {name}`MonoidHom.toHomUnits` reads it into the general linear group, which is
what makes the two carriers agree, and closure under the unit inverse is Mathlib's computation
$`M^{-1} = (-J) M^T J` ({name}`SymplecticGroup.inv_eq_symplectic_inv`) transported across
{name}`Matrix.coe_units_inv`.

Everything works over an arbitrary commutative ring, including the zero ring; there is no
nontriviality, rank, or characteristic hypothesis. {forward}`TauCeti.GLSymplectic` is indexed by
$`l \oplus l` for an arbitrary finite type $`l` (possibly empty), matching {name}`Matrix.J`;
{forward}`TauCeti.JFin` and {forward}`TauCeti.GLSymplecticFin` are indexed by
{forward_lean}`Fin (m + m)` for an arbitrary $`m : \mathbb{N}`.

The elementary one-parameter root subgroups in {forward_lean}`Fin (m + m)` coordinates live in
{module -checked}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Long`,
{module -checked}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Short`,
and
{module -checked}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Index`.
The symplectic coordinate Hopf algebra and group scheme live in
{module -checked}`TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic`; their root-subgroup morphisms
live in {module -checked}`TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Basic`.

## Main declarations

* {forward}`TauCeti.GLSymplectic`: the symplectic matrices as a subgroup of
  $`\operatorname{GL} (l \oplus l) R`.
* {forward}`TauCeti.GLSymplectic.mem_iff` and {forward}`TauCeti.GLSymplectic.mem_iff'`: the two
  standard forms of the defining condition, $`M J M^T = J` and $`M^T J M = J`.
* {forward}`TauCeti.GLSymplectic.star_mem`: the subgroup is closed under transposition.
* {forward}`TauCeti.GLSymplectic.ofSymplecticGroup`: Mathlib's symplectic group, read into the
  general linear group as a monoid homomorphism.
* {forward}`TauCeti.GLSymplectic.mulEquivSymplecticGroup`: the group identification with
  {name}`Matrix.symplecticGroup`.
* {forward}`TauCeti.GLSymplectic.symJ`: the standard alternating form, as an element of the
  subgroup.
* {forward}`TauCeti.GLSymplectic.upperUnipotent`: the upper unipotent element
  $`\begin{pmatrix} 1 & B \\ 0 & 1 \end{pmatrix}` for a symmetric block $`B`.
* {forward}`TauCeti.GLSymplectic.map`: the group morphism induced by a ring morphism of value rings,
  restricting {name}`Matrix.GeneralLinearGroup.map`.
* {forward}`TauCeti.JFin` and {forward}`TauCeti.GLSymplecticFin`: the alternating form and the
  symplectic subgroup in {forward_lean}`Fin (m + m)` coordinates, transported along
  {name}`finSumFinEquiv`, with {forward}`TauCeti.GLSymplecticFin.mulEquivGLSymplectic` identifying
  the two presentations. The {name}`Fin`-indexed form is what the symplectic coordinate Hopf algebra
  cuts out of $`\operatorname{GL}_{m+m}`, whose coordinate ring is {name}`Fin`-indexed.
* {forward}`TauCeti.toMatrix_reindex_toBilin'_JFin`: the form in the sum-indexed coordinate basis
  has Gram matrix {name}`Matrix.J`.
* {forward}`TauCeti.GLSymplecticFin.toIsometryEquiv`: the isometry of the standard alternating form
  associated with a symplectic matrix.
* {forward}`TauCeti.nondegenerate_JFin`: the transported alternating form is nondegenerate.
* {forward}`TauCeti.det_JFin`, {forward}`TauCeti.JFin_mem_orthogonalGroup`: the transported
  alternating form has determinant one and is orthogonal.
* {forward}`TauCeti.GLSymplecticFin.det_eq_one`: a {name}`Fin`-indexed symplectic matrix has
  determinant one.

## References

* J. S. Milne, _Algebraic Groups_ (2017), 2.10(c), where $`\operatorname{Sp}_{2n}` is introduced as
  the subgroup of $`\operatorname{GL}_{2n}` preserving a nondegenerate alternating form.

The identification with Mathlib's {name}`Matrix.symplecticGroup` is routine and is not adapted from
the reference.
-/

public section

open Matrix

namespace TauCeti

universe u

variable (l : Type*) [DecidableEq l] [Fintype l] (R : Type u) [CommRing R]

/-- The *symplectic group* as a subgroup of {lean}`GL (l ⊕ l) R`: the invertible matrices whose
underlying matrix satisfies $`M J M^T = J`. {forward}`TauCeti.GLSymplectic.mulEquivSymplecticGroup`
identifies it with Mathlib's submonoid form {name}`Matrix.symplecticGroup`. -/
def GLSymplectic : Subgroup (GL (l ⊕ l) R) where
  carrier := {M | (M : Matrix (l ⊕ l) (l ⊕ l) R) ∈ Matrix.symplecticGroup l R}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at ha hb ⊢
    exact Submonoid.mul_mem _ ha hb
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Units.val_one]
    exact Submonoid.one_mem _
  inv_mem' {M} hM := by
    simp only [Set.mem_ofPred_eq] at hM ⊢
    rw [Matrix.coe_units_inv, SymplecticGroup.inv_eq_symplectic_inv _ hM]
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (SymplecticGroup.neg_mem (SymplecticGroup.J_mem l R))
        (SymplecticGroup.transpose_mem hM)) (SymplecticGroup.J_mem l R)

namespace GLSymplectic

variable {l R}

/-- An invertible matrix lies in the symplectic subgroup exactly when its underlying matrix lies in
Mathlib's {name}`Matrix.symplecticGroup`. -/
@[simp]
theorem mem_iff_mem_symplecticGroup {M : GL (l ⊕ l) R} :
    M ∈ GLSymplectic l R ↔ (M : Matrix (l ⊕ l) (l ⊕ l) R) ∈ Matrix.symplecticGroup l R :=
  Iff.rfl

/-- Membership in the symplectic subgroup, in the form $`M J M^T = J`. -/
theorem mem_iff {M : GL (l ⊕ l) R} :
    M ∈ GLSymplectic l R ↔
      (M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ = J l R :=
  SymplecticGroup.mem_iff

/-- Membership in the symplectic subgroup, in the transposed form $`M^T J M = J`. -/
theorem mem_iff' {M : GL (l ⊕ l) R} :
    M ∈ GLSymplectic l R ↔
      (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R) = J l R :=
  SymplecticGroup.mem_iff'

/-- The symplectic subgroup is closed under transposition, written {name}`star` on the units of a
matrix ring over a ring with trivial star. -/
theorem star_mem [StarRing R] [TrivialStar R] {M : GL (l ⊕ l) R} (hM : M ∈ GLSymplectic l R) :
    star M ∈ GLSymplectic l R := by
  rw [mem_iff_mem_symplecticGroup, Units.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]
  exact SymplecticGroup.transpose_mem (mem_iff_mem_symplecticGroup.1 hM)

/-- The symplectic subgroup is closed under negation. -/
theorem neg_mem {M : GL (l ⊕ l) R} (hM : M ∈ GLSymplectic l R) : -M ∈ GLSymplectic l R := by
  rw [mem_iff_mem_symplecticGroup, Units.val_neg]
  exact SymplecticGroup.neg_mem (mem_iff_mem_symplecticGroup.1 hM)

variable (l R)

/-- Mathlib's symplectic group, read into the general linear group: {name}`MonoidHom.toHomUnits` of
the inclusion of {name}`Matrix.symplecticGroup` into the matrix monoid, whose inverses are the
symplectic group's own. -/
def ofSymplecticGroup : Matrix.symplecticGroup l R →* GL (l ⊕ l) R :=
  (Matrix.symplecticGroup l R).subtype.toHomUnits

/-- A symplectic matrix, read into the general linear group, has itself as underlying matrix. -/
@[simp]
theorem coe_ofSymplecticGroup (S : Matrix.symplecticGroup l R) :
    (ofSymplecticGroup l R S : Matrix (l ⊕ l) (l ⊕ l) R) =
      (S : Matrix (l ⊕ l) (l ⊕ l) R) :=
  MonoidHom.coe_toHomUnits _ S

/-- Reading Mathlib's symplectic group into the general linear group is injective. -/
theorem ofSymplecticGroup_injective : Function.Injective (ofSymplecticGroup l R) := fun S T h ↦
  Subtype.ext <| by rw [← coe_ofSymplecticGroup, h, coe_ofSymplecticGroup]

/-- A symplectic matrix, read into the general linear group, lies in the symplectic subgroup. -/
theorem ofSymplecticGroup_mem (S : Matrix.symplecticGroup l R) :
    ofSymplecticGroup l R S ∈ GLSymplectic l R := by
  simpa only [mem_iff_mem_symplecticGroup, coe_ofSymplecticGroup] using S.property

/-- The canonical inclusion of the matrix symplectic group has range {name}`GLSymplectic`. -/
@[simp]
theorem range_ofSymplecticGroup :
    (ofSymplecticGroup l R).range = GLSymplectic l R := by
  ext A
  rw [MonoidHom.mem_range, mem_iff_mem_symplecticGroup]
  constructor
  · rintro ⟨X, rfl⟩
    simpa only [coe_ofSymplecticGroup] using X.property
  · intro hA
    exact ⟨⟨(A : Matrix (l ⊕ l) (l ⊕ l) R), hA⟩,
      Units.ext (coe_ofSymplecticGroup l R _)⟩

/-- *The symplectic subgroup of the general linear group is Mathlib's symplectic group.* The
two carriers agree because a symplectic matrix is invertible in Mathlib's symplectic group, so the
equivalence is the identity on underlying matrices; its content is that the two group structures
match. -/
def mulEquivSymplecticGroup : GLSymplectic l R ≃* Matrix.symplecticGroup l R where
  toFun M := ⟨((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R), M.property⟩
  invFun S := ⟨ofSymplecticGroup l R S, ofSymplecticGroup_mem l R S⟩
  left_inv M := by
    refine Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j => ?_)
    simp
  right_inv S := by
    refine Subtype.ext ?_
    simp
  map_mul' M N := rfl

/-- The equivalence with Mathlib's symplectic group keeps the underlying matrix. -/
@[simp]
theorem coe_mulEquivSymplecticGroup (M : GLSymplectic l R) :
    ((mulEquivSymplecticGroup l R M : Matrix.symplecticGroup l R) :
        Matrix (l ⊕ l) (l ⊕ l) R) =
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) := by
  simp [mulEquivSymplecticGroup]

/-- The standard alternating form {name}`Matrix.J`, as an element of the symplectic subgroup. -/
def symJ : GLSymplectic l R :=
  ⟨ofSymplecticGroup l R (SymplecticGroup.symJ l R),
    ofSymplecticGroup_mem l R (SymplecticGroup.symJ l R)⟩

/-- The underlying matrix of {name}`symJ` is the standard alternating form {name}`Matrix.J`. -/
@[simp]
theorem coe_symJ : ((symJ l R : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) = J l R := by
  simp [symJ, SymplecticGroup.symJ]

variable {l R} in
/-- The *upper unipotent* element $`n(B) = \begin{pmatrix} 1 & B \\ 0 & 1 \end{pmatrix}` of the
symplectic group, for a symmetric block {lean}`B`; for real {lean}`B` it acts on the Siegel upper
half space as the translation $`\Omega \mapsto \Omega + B`. It is the block unipotent matrix
{lean}`Matrix.upperBlockGL B`, which is symplectic because {lean}`B` is symmetric. This is the
$`l \oplus l`-indexed counterpart of
{name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.UnipotentGeneration")}`TauCeti.GLSymplecticFin.upperUnipotent`.
-/
def upperUnipotent (B : Matrix l l R) (hB : B.IsSymm) : GLSymplectic l R :=
  ⟨upperBlockGL B, by
    rw [mem_iff_mem_symplecticGroup, coe_upperBlockGL]
    exact SymplecticGroup.fromBlocks_upper_mem_iff.mpr hB⟩

variable {l R} in
/-- The underlying matrix of {lean}`upperUnipotent B` is
$`\begin{pmatrix} 1 & B \\ 0 & 1 \end{pmatrix}`. -/
@[simp]
theorem coe_upperUnipotent (B : Matrix l l R) (hB : B.IsSymm) :
    ((upperUnipotent B hB : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) = fromBlocks 1 B 0 1 :=
  coe_upperBlockGL B

variable {l R} in
/-- Equality of upper unipotent elements is equivalent to equality of their symmetric blocks. -/
@[simp]
theorem upperUnipotent_inj {B C : Matrix l l R} (hB : B.IsSymm) (hC : C.IsSymm) :
    upperUnipotent B hB = upperUnipotent C hC ↔ B = C := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have h' := congrArg (fun M : GLSymplectic l R ↦
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₂) h
  simpa using h'

variable {l R} in
/-- Upper unipotent elements turn addition of symmetric blocks into multiplication. -/
@[simp]
theorem upperUnipotent_add {B C : Matrix l l R} (hB : B.IsSymm) (hC : C.IsSymm) :
    upperUnipotent (B + C) (hB.add hC) = upperUnipotent B hB * upperUnipotent C hC :=
  Subtype.ext (upperBlockGL_add B C)

variable {l R} in
/-- The upper unipotent element of the zero block is the identity. -/
@[simp]
theorem upperUnipotent_zero : upperUnipotent (0 : Matrix l l R) isSymm_zero = 1 :=
  Subtype.ext upperBlockGL_zero

variable {l R} in
/-- The inverse of an upper unipotent element is the upper unipotent element of the negated
block. -/
@[simp]
theorem inv_upperUnipotent {B : Matrix l l R} (hB : B.IsSymm) :
    (upperUnipotent B hB)⁻¹ = upperUnipotent (-B) hB.neg :=
  Subtype.ext (upperBlockGL_inv B)

section Map

variable {l R} {S : Type*} [CommRing S]

/-- A ring morphism of value rings carries symplectic matrices to symplectic matrices. -/
theorem map_mem (f : R →+* S) {M : GL (l ⊕ l) R} (hM : M ∈ GLSymplectic l R) :
    Matrix.GeneralLinearGroup.map f M ∈ GLSymplectic l S :=
  SymplecticGroup.map_mem hM f

variable (l) in
/-- The group morphism between symplectic subgroups induced by a ring morphism of value rings:
the restriction of {name}`Matrix.GeneralLinearGroup.map`, which acts entrywise. -/
def map (f : R →+* S) : GLSymplectic l R →* GLSymplectic l S where
  toFun M := ⟨Matrix.GeneralLinearGroup.map f M, map_mem f M.property⟩
  map_one' := Subtype.ext (map_one (Matrix.GeneralLinearGroup.map f))
  map_mul' M N := Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map f) M.val N.val)

/-- The underlying general-linear value of the induced morphism is
{name}`Matrix.GeneralLinearGroup.map`. -/
@[simp]
theorem coe_map (f : R →+* S) (M : GLSymplectic l R) :
    ((map l f M : GLSymplectic l S) : GL (l ⊕ l) S) =
      Matrix.GeneralLinearGroup.map f (M : GL (l ⊕ l) R) := by
  simp [map]

/-- The map induced by the identity ring morphism is the identity. -/
@[simp]
theorem map_id : map l (RingHom.id R) = MonoidHom.id (GLSymplectic l R) := by
  refine MonoidHom.ext fun M => Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j => ?_)
  simp

/-- The map induced by a composite of ring morphisms is the composite of the induced maps. -/
@[simp]
theorem map_comp {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T) :
    map l (g.comp f) = (map l g).comp (map l f) := by
  refine MonoidHom.ext fun M => Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j => ?_)
  simp

/-- Entrywise application of an injective ring morphism is injective on symplectic matrices. -/
theorem map_injective {f : R →+* S} (hf : Function.Injective f) : Function.Injective (map l f) :=
  fun M N h ↦ Subtype.ext <| Matrix.GeneralLinearGroup.map_injective hf <| by
    rw [← coe_map, ← coe_map, h]

/-- A ring morphism carries the upper unipotent element $`n(B)` to $`n(f(B))`. -/
@[simp]
theorem map_upperUnipotent (f : R →+* S) (B : Matrix l l R) (hB : B.IsSymm) :
    map l f (upperUnipotent B hB) = upperUnipotent (B.map f) (hB.map f) := by
  refine Subtype.ext (Units.ext ?_)
  simp [fromBlocks_map]

end Map

/-- The inverse algebraic equivalence sends a symplectic matrix to its canonical unit. -/
@[simp]
theorem coe_mulEquivSymplecticGroup_symm_apply (A : Matrix.symplecticGroup l R) :
    ((mulEquivSymplecticGroup l R).symm A : GL (l ⊕ l) R) =
      ofSymplecticGroup l R A := by
  apply Units.ext
  have h := coe_mulEquivSymplecticGroup l R
    ((mulEquivSymplecticGroup l R).symm A)
  rw [MulEquiv.apply_symm_apply] at h
  simpa only [coe_ofSymplecticGroup] using h.symm

section Map

variable {S : Type*} [CommRing S]

/-- The reduction along {lean}`f` of a symplectic matrix read into the general linear group has the
entrywise image as underlying matrix. -/
theorem coe_map_ofSymplecticGroup (f : R →+* S) (A : Matrix.symplecticGroup l R) :
    (Matrix.GeneralLinearGroup.map f (ofSymplecticGroup l R A) : Matrix (l ⊕ l) (l ⊕ l) S) =
      (A : Matrix (l ⊕ l) (l ⊕ l) R).map f := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, coe_ofSymplecticGroup, Matrix.map_apply]

/-- The reduction along {lean}`f` of a symplectic matrix, read into {name}`TauCeti.GLSymplectic`,
has the entrywise image as underlying matrix. -/
theorem coe_map_mulEquivSymplecticGroup_symm (f : R →+* S) (A : Matrix.symplecticGroup l R) :
    ((map l f ((mulEquivSymplecticGroup l R).symm A) : GL (l ⊕ l) S) :
        Matrix (l ⊕ l) (l ⊕ l) S) =
      (A : Matrix (l ⊕ l) (l ⊕ l) R).map f := by
  rw [coe_map, coe_mulEquivSymplecticGroup_symm_apply, coe_map_ofSymplecticGroup]

end Map


end GLSymplectic

/-! ### The {name}`Fin`-indexed presentation

The coordinate ring of $`\operatorname{GL}_n` is indexed by {forward_lean}`Fin n`, so the symplectic
group scheme cuts its subgroup out of $`\operatorname{GL}(\operatorname{Fin}(m + m), A)` rather than
$`\operatorname{GL}(\operatorname{Fin}(m) \oplus \operatorname{Fin}(m), A)`. This section transports
the alternating form and the subgroup along {name}`finSumFinEquiv` and records that nothing is lost.
-/

section FinIndex

variable (m : ℕ) (R : Type u)

-- `Matrix.J` and `Matrix.map_J` are stated for commutative rings, so the form and the
-- subgroup require `[CommRing R]` even though `Equiv.reindexGL` does not.
variable [CommRing R]

/-- The standard alternating form in {lean}`Fin (m + m)` coordinates: {name}`Matrix.J`, transported
along {name}`finSumFinEquiv`. -/
def JFin : Matrix (Fin (m + m)) (Fin (m + m)) R :=
  (J (Fin m) R).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

variable {R} in
/-- Entrywise application of a ring morphism, or of any map preserving addition and $`1`, carries
the transported alternating form to the transported alternating form. -/
@[simp]
theorem JFin_map {S F : Type*} [CommRing S] [FunLike F R S] [AddMonoidHomClass F R S]
    [OneHomClass F R S] (f : F) : (JFin m R).map f = JFin m S := by
  have h := Matrix.map_J (l := Fin m) (R := R) (S := S) f
  ext i j
  simpa [JFin] using congrFun (congrFun h (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)

/-- Transporting back along {name}`finSumFinEquiv` recovers {name}`Matrix.J`. -/
@[simp]
theorem JFin_submatrix :
    (JFin m R).submatrix finSumFinEquiv finSumFinEquiv = J (Fin m) R := by
  ext i j
  simp [JFin]

/-- The Gram matrix of the transported symplectic form in the sum-indexed coordinate
basis is {name}`Matrix.J`. -/
@[simp]
theorem toMatrix_reindex_toBilin'_JFin :
    LinearMap.BilinForm.toMatrix
      ((Pi.basisFun R (Fin (m + m))).reindex finSumFinEquiv.symm)
      (Matrix.toBilin' (JFin m R)) = Matrix.J (Fin m) R := by
  rw [LinearMap.BilinForm.toMatrix_reindex, LinearMap.BilinForm.toMatrix_basisFun,
    LinearMap.BilinForm.toMatrix'_toBilin', Matrix.reindex_apply, Equiv.symm_symm]
  exact JFin_submatrix m R

/-- The transported alternating form is {name}`Matrix.J` with rows and columns reindexed along
{name}`finSumFinEquiv`. -/
theorem JFin_eq_submatrix :
    JFin m R = (J (Fin m) R).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
  (rfl)

variable {m R} in
/-- *The standard alternating form is nondegenerate*: {name}`J` is invertible, its determinant being
that of Mathlib's {name}`Matrix.J`. -/
theorem nondegenerate_JFin : (JFin m R).Nondegenerate :=
  .of_det_mem_nonZeroDivisors <| by
    rw [JFin_eq_submatrix, det_submatrix_equiv_self]
    exact (isUnit_det_J _ _).mem_nonZeroDivisors

/-- The transported alternating form has determinant one, as {name}`Matrix.det_J` gives for
{name}`J`. -/
@[simp]
theorem det_JFin : (JFin m R).det = 1 := by
  rw [JFin_eq_submatrix, det_submatrix_equiv_self, det_J]

/-- The transported alternating form of $`\operatorname{Sp}_4`, written out. -/
theorem JFin_two_eq : JFin 2 R = !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JFin, Matrix.J, finSumFinEquiv, Fin.addCases, Matrix.fromBlocks]

/-- The transported alternating form squares to $`-1`, which is Mathlib's {name}`Matrix.J_squared`
read through the reindexing. -/
theorem JFin_mul_self : JFin m R * JFin m R = -1 := by
  simp [JFin, Matrix.J_squared, Matrix.submatrix_neg]

/-- The transported alternating form is antisymmetric, which is Mathlib's {name}`Matrix.J_transpose`
read through the reindexing. -/
@[simp]
theorem JFin_transpose : (JFin m R)ᵀ = -JFin m R := by
  exact Matrix.transpose_submatrix_of_transpose_eq_neg (Matrix.J_transpose (Fin m) R) _

/-- The transported alternating form is orthogonal: $`J J^T = -J J = 1`. -/
theorem JFin_mem_orthogonalGroup : JFin m R ∈ orthogonalGroup (Fin (m + m)) R := by
  rw [mem_orthogonalGroup_iff, JFin_transpose, Matrix.mul_neg, JFin_mul_self, neg_neg]

variable {m R} in
/-- The transported alternating form vanishes on the diagonal: $`v^T J v = 0`. -/
@[simp]
theorem dotProduct_JFin_mulVec_self (v : Fin (m + m) → R) : v ⬝ᵥ (JFin m R *ᵥ v) = 0 := by
  -- Read the form in `Fin m ⊕ Fin m` coordinates, where `J` is the block matrix `[0, -1; 1, 0]`.
  have hv : v = (v ∘ finSumFinEquiv) ∘ finSumFinEquiv.symm := by
    ext; simp
  rw [JFin, hv, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
    finSumFinEquiv.self_comp_symm, Function.comp_id]
  simp only [dotProduct, Function.comp_apply]
  rw [← finSumFinEquiv.sum_comp]
  simp [Fintype.sum_sum_type, J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Function.comp_def,
    mul_comm]

/-- The standard symplectic form in {name}`Fin` coordinates is alternating over any commutative
ring. -/
theorem isAlt_toBilin'_JFin : (Matrix.toBilin' (JFin m R)).IsAlt := by
  intro v
  rw [Matrix.toBilin'_apply', dotProduct_JFin_mulVec_self]

variable {m R} in
/-- The transported alternating form is antisymmetric: $`w^T J u = -(u^T J w)`. -/
theorem dotProduct_JFin_mulVec_eq_neg (u w : Fin (m + m) → R) :
    w ⬝ᵥ (JFin m R *ᵥ u) = -(u ⬝ᵥ (JFin m R *ᵥ w)) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.vecMul_transpose, JFin_transpose,
    Matrix.vecMul_neg, dotProduct_neg, neg_neg]

/-- The transported alternating form is invertible. -/
theorem isUnit_JFin : IsUnit (JFin m R) := by
  -- Mathlib's `Matrix.isUnit_J` read through `JFin_eq_submatrix`.
  rw [JFin_eq_submatrix, Matrix.isUnit_submatrix_equiv]
  exact Matrix.isUnit_J (Fin m) R

variable {m R} in
/-- A matrix preserving the transported alternating form is a symplectic matrix in Mathlib's
sum-indexed coordinates. This is how a consumer reads off what the symplectic condition gives
beyond the defining equation, rather than reproving it in {lean}`Fin (m + m)` coordinates. -/
theorem submatrix_mem_symplecticGroup {g : Matrix (Fin (m + m)) (Fin (m + m)) R}
    (hg : g * JFin m R * gᵀ = JFin m R) :
    g.submatrix finSumFinEquiv finSumFinEquiv ∈ Matrix.symplecticGroup (Fin m) R := by
  rw [SymplecticGroup.mem_iff, ← JFin_submatrix m (R := R), Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hg]

variable {m R} in
/-- Conversely, a matrix that is symplectic in Mathlib's sum-indexed coordinates preserves the
transported alternating form. -/
theorem mul_JFin_mul_transpose_of_submatrix_mem_symplecticGroup
    {g : Matrix (Fin (m + m)) (Fin (m + m)) R}
    (hg : g.submatrix finSumFinEquiv finSumFinEquiv ∈ Matrix.symplecticGroup (Fin m) R) :
    g * JFin m R * gᵀ = JFin m R := by
  rw [SymplecticGroup.mem_iff, ← JFin_submatrix m (R := R), Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv] at hg
  have h' := congrArg (fun M => M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) hg
  simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h'

variable {m R} in
/-- The symplectic adjoint, read in Mathlib's sum-indexed coordinates, is the adjoint of the
reindexed matrix. This is the transport that identifies it with the inverse in
{name}`Matrix.symplecticGroup`. -/
theorem submatrix_neg_JFin_mul_transpose_mul_JFin
    {g : Matrix (Fin (m + m)) (Fin (m + m)) R} :
    (-(JFin m R * gᵀ * JFin m R)).submatrix finSumFinEquiv finSumFinEquiv =
      -Matrix.J (Fin m) R * (g.submatrix finSumFinEquiv finSumFinEquiv)ᵀ *
        Matrix.J (Fin m) R := by
  rw [Matrix.submatrix_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.transpose_submatrix,
    ← JFin_submatrix m (R := R), Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

variable {m R} in
/-- *The symplectic adjoint of a matrix preserving the transported alternating form preserves it
too.* The adjoint is the inverse, and Mathlib's symplectic matrices are closed under
inversion. -/
theorem neg_JFin_mul_transpose_mul_JFin_mul_JFin_mul_transpose
    {g : Matrix (Fin (m + m)) (Fin (m + m)) R} (hg : g * JFin m R * gᵀ = JFin m R) :
    -(JFin m R * gᵀ * JFin m R) * JFin m R * (-(JFin m R * gᵀ * JFin m R))ᵀ = JFin m R := by
  refine mul_JFin_mul_transpose_of_submatrix_mem_symplecticGroup ?_
  have hinv := (⟨_, submatrix_mem_symplecticGroup hg⟩ :
    Matrix.symplecticGroup (Fin m) R)⁻¹.property
  rw [SymplecticGroup.coe_inv] at hinv
  rwa [submatrix_neg_JFin_mul_transpose_mul_JFin]

variable {m R} in
/-- The column form of the symplectic condition, which is Mathlib's {name}`SymplecticGroup.mem_iff'`
read through the reindexing. -/
theorem transpose_mul_JFin_mul_self {g : Matrix (Fin (m + m)) (Fin (m + m)) R}
    (hg : g * JFin m R * gᵀ = JFin m R) : gᵀ * JFin m R * g = JFin m R := by
  have h := SymplecticGroup.mem_iff'.mp (submatrix_mem_symplecticGroup hg)
  rw [← JFin_submatrix m (R := R), Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv] at h
  have h' := congrArg (fun M => M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) h
  simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h'

/-- The symplectic subgroup of {lean}`GL (Fin (m + m)) R`: the pullback of
{name}`TauCeti.GLSymplectic` along the reindexing isomorphism. -/
def GLSymplecticFin : Subgroup (GL (Fin (m + m)) R) :=
  (GLSymplectic (Fin m) R).comap
    (Equiv.reindexGL finSumFinEquiv.symm R).toMonoidHom

namespace GLSymplecticFin

variable {m R}

/-- The symplectic group in rank zero is trivial over every commutative ring. -/
theorem subsingleton_zero (R : Type u) [CommRing R] : Subsingleton (GLSymplecticFin 0 R) := by
  have : Subsingleton (Matrix.GeneralLinearGroup (Fin 0) R) := Units.val_injective.subsingleton
  exact Subtype.val_injective.subsingleton (α := GLSymplecticFin 0 R)

/-- Membership in the {name}`Fin`-indexed symplectic subgroup is membership of the reindexed matrix
in {name}`GLSymplectic`. -/
theorem mem_iff_reindexGL {M : GL (Fin (m + m)) R} :
    M ∈ GLSymplecticFin m R ↔
      Equiv.reindexGL finSumFinEquiv.symm R M ∈ GLSymplectic (Fin m) R :=
  Iff.rfl

/-- Membership in the {name}`Fin`-indexed symplectic subgroup is the defining condition
$`M J M^T = J` against the transported alternating form. -/
@[simp]
theorem mem_iff {M : GL (Fin (m + m)) R} :
    M ∈ GLSymplecticFin m R ↔
      (M : Matrix (Fin (m + m)) (Fin (m + m)) R) * JFin m R *
          (M : Matrix (Fin (m + m)) (Fin (m + m)) R)ᵀ =
        JFin m R := by
  rw [GLSymplecticFin, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    GLSymplectic.mem_iff_mem_symplecticGroup, Equiv.coe_reindexGL, Equiv.symm_symm]
  constructor
  · intro h
    exact mul_JFin_mul_transpose_of_submatrix_mem_symplecticGroup h
  · intro h
    exact submatrix_mem_symplecticGroup h

/-- Membership in the {name}`Fin`-indexed symplectic subgroup, in the transposed form
$`M^T J M = J`. -/
theorem mem_iff' {M : GL (Fin (m + m)) R} :
    M ∈ GLSymplecticFin m R ↔
      (M : Matrix (Fin (m + m)) (Fin (m + m)) R)ᵀ * JFin m R *
          (M : Matrix (Fin (m + m)) (Fin (m + m)) R) =
        JFin m R := by
  rw [GLSymplecticFin, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, GLSymplectic.mem_iff',
    Equiv.coe_reindexGL, Equiv.symm_symm, ← JFin_submatrix m (R := R),
    Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  constructor
  · intro h
    have := congrArg (fun N => N.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) h
    simpa [Matrix.submatrix_submatrix, JFin] using this
  · intro h
    rw [h]

/-- The linear isometry of the standard alternating form associated with a symplectic matrix. -/
noncomputable def toIsometryEquiv (a : GLSymplecticFin m R) :
    (Matrix.toBilin' (JFin m R)).IsometryEquiv (Matrix.toBilin' (JFin m R)) where
  toLinearEquiv := (Matrix.GeneralLinearGroup.toLin a.val).toLinearEquiv
  map_app' v w := by
    -- The bilinear form of the two transformed vectors is the pullback along their
    -- linear maps; the underlying linear map of `toLin` is matrix multiplication.
    have h : (Matrix.GeneralLinearGroup.toLin a.val).toLinearEquiv.toLinearMap =
        a.val.val.mulVecLin := Matrix.GeneralLinearGroup.coe_toLin a.val
    change ((Matrix.toBilin' (JFin m R)).comp
      (Matrix.GeneralLinearGroup.toLin a.val).toLinearEquiv.toLinearMap
      (Matrix.GeneralLinearGroup.toLin a.val).toLinearEquiv.toLinearMap) v w = _
    rw [h, Matrix.toBilin'_comp, GLSymplecticFin.mem_iff'.mp a.property]

/-- The underlying linear equivalence of the symplectic isometry is the usual general-linear
matrix action. -/
@[simp]
theorem toIsometryEquiv_toLinearEquiv (a : GLSymplecticFin m R) :
    (toIsometryEquiv a).toLinearEquiv = (Matrix.GeneralLinearGroup.toLin a.val).toLinearEquiv := by
  rw [toIsometryEquiv]

/-- A symplectic matrix acts on the standard module by matrix multiplication. -/
@[simp]
theorem toIsometryEquiv_apply (a : GLSymplecticFin m R) (v : Fin (m + m) → R) :
    toIsometryEquiv a v = a.val.val.mulVec v := by
  rw [← LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv, toIsometryEquiv_toLinearEquiv,
    LinearMap.GeneralLinearGroup.coe_toLinearEquiv, Matrix.GeneralLinearGroup.toLin_apply,
    Matrix.mulVecLin_apply]

/-- The identity matrix induces the identity isometry. -/
@[simp]
theorem toIsometryEquiv_one : toIsometryEquiv (1 : GLSymplecticFin m R) = .refl _ := by
  apply LinearMap.BilinForm.IsometryEquiv.toLinearEquiv_injective
  rw [toIsometryEquiv_toLinearEquiv, LinearMap.BilinForm.IsometryEquiv.toLinearEquiv_refl,
    Subgroup.coe_one, map_one]
  exact (map_one (LinearMap.GeneralLinearGroup.generalLinearEquiv R _)).trans
    LinearEquiv.one_eq_refl

/-- The product of symplectic matrices induces the corresponding composite isometry. -/
@[simp]
theorem toIsometryEquiv_mul (a b : GLSymplecticFin m R) :
    toIsometryEquiv (a * b) = (toIsometryEquiv b).trans (toIsometryEquiv a) := by
  apply LinearMap.BilinForm.IsometryEquiv.toLinearEquiv_injective
  rw [LinearMap.BilinForm.IsometryEquiv.toLinearEquiv_trans, toIsometryEquiv_toLinearEquiv,
    toIsometryEquiv_toLinearEquiv, toIsometryEquiv_toLinearEquiv, Subgroup.coe_mul, map_mul,
    LinearMap.GeneralLinearGroup.toLinearEquiv_mul, LinearEquiv.mul_eq_trans]

/-- The inverse matrix induces the inverse isometry. -/
@[simp]
theorem toIsometryEquiv_inv (a : GLSymplecticFin m R) :
    toIsometryEquiv a⁻¹ = (toIsometryEquiv a).symm := by
  apply LinearMap.BilinForm.IsometryEquiv.toLinearEquiv_injective
  rw [LinearMap.BilinForm.IsometryEquiv.toLinearEquiv_symm, toIsometryEquiv_toLinearEquiv,
    toIsometryEquiv_toLinearEquiv, Subgroup.coe_inv, map_inv,
    LinearMap.GeneralLinearGroup.toLinearEquiv_inv, LinearEquiv.symm_eq_inv]

/-- The upper basis row times {name}`JFin` is the negative of its paired lower basis row. -/
@[simp↓] theorem single_inl_vecMul_JFin (i : Fin m) :
    Pi.single (finSumFinEquiv (Sum.inl i)) (1 : R) ᵥ* JFin m R =
      -Pi.single (finSumFinEquiv (Sum.inr i)) 1 := by
  ext b
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  rw [single_one_vecMul, row_apply, JFin_eq_submatrix m R, submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Pi.neg_apply, Pi.single_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  cases b <;> simp [J, Matrix.one_apply, eq_comm]

/-- The lower basis row times {name}`JFin` is its paired upper basis row. -/
@[simp↓] theorem single_inr_vecMul_JFin (i : Fin m) :
    Pi.single (finSumFinEquiv (Sum.inr i)) (1 : R) ᵥ* JFin m R =
      Pi.single (finSumFinEquiv (Sum.inl i)) 1 := by
  ext b
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  rw [single_one_vecMul, row_apply, JFin_eq_submatrix m R, submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Pi.single_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  cases b <;> simp [J, Matrix.one_apply, eq_comm]

/-- A symplectic matrix fixing a standard column fixes the paired standard row. -/
theorem row_finAddFlip_eq_of_column_eq {g : GLSymplecticFin m R} {i : Fin (m + m)}
    (hi : ∀ j, g.val.val j i = (1 : Matrix (Fin (m + m)) (Fin (m + m)) R) j i) (j : Fin (m + m)) :
    g.val.val (finAddFlip i) j = (1 : Matrix (Fin (m + m)) (Fin (m + m)) R) (finAddFlip i) j := by
  have he : (g.val.val)ᵀ * JFin m R * g.val.val = JFin m R := mem_iff'.mp g.property
  have hc : (g.val.val).col i = Pi.single i 1 := by
    rw [show (g.val.val).col i = (1 : Matrix (Fin (m + m)) (Fin (m + m)) R).col i from funext hi,
      ← Matrix.mulVec_single_one, Matrix.one_mulVec]
  have h := congrArg (fun M ↦ Pi.single i 1 ᵥ* M) he
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose,
    Matrix.mulVec_single_one, hc] at h
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl k =>
    rw [single_inl_vecMul_JFin, Matrix.neg_vecMul, neg_inj, Matrix.single_one_vecMul] at h
    simpa only [Matrix.row_apply, Pi.single_apply, Matrix.one_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, finAddFlip_apply_castAdd, eq_comm] using congrFun h j
  | inr k =>
    rw [single_inr_vecMul_JFin, Matrix.single_one_vecMul] at h
    simpa only [Matrix.row_apply, Pi.single_apply, Matrix.one_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, finAddFlip_apply_natAdd, eq_comm] using congrFun h j

variable (m R)

/-- The two presentations of the symplectic subgroup agree: reindexing along {name}`finSumFinEquiv`
identifies the {lean}`Fin (m + m)`-indexed subgroup with the {lean}`Fin m ⊕ Fin m`-indexed one. -/
def mulEquivGLSymplectic : GLSymplecticFin m R ≃* GLSymplectic (Fin m) R where
  toFun M := ⟨Equiv.reindexGL finSumFinEquiv.symm R M, M.property⟩
  invFun N := ⟨(Equiv.reindexGL finSumFinEquiv.symm R).symm N, by
    rw [GLSymplecticFin, Subgroup.mem_comap]
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
    exact N.property⟩
  left_inv M := Subtype.ext (by simp)
  right_inv N := Subtype.ext (by simp)
  map_mul' M N := Subtype.ext
    (map_mul (Equiv.reindexGL finSumFinEquiv.symm R) _ _)

/-- The identification of the two presentations reindexes the underlying invertible matrix along
{name}`finSumFinEquiv`. -/
@[simp]
theorem coe_mulEquivGLSymplectic (M : GLSymplecticFin m R) :
    ((mulEquivGLSymplectic m R M : GLSymplectic (Fin m) R) : GL (Fin m ⊕ Fin m) R) =
      Equiv.reindexGL finSumFinEquiv.symm R (M : GL (Fin (m + m)) R) := by
  simp [mulEquivGLSymplectic]

/-- The inverse of the identification of the two presentations reindexes the underlying invertible
matrix back along {name}`finSumFinEquiv`. -/
@[simp]
theorem coe_mulEquivGLSymplectic_symm_apply (N : GLSymplectic (Fin m) R) :
    (((mulEquivGLSymplectic m R).symm N : GLSymplecticFin m R) : GL (Fin (m + m)) R) =
      Equiv.reindexGL finSumFinEquiv R (N : GL (Fin m ⊕ Fin m) R) := by
  simp [mulEquivGLSymplectic]

variable {m R} in
/-- *A {name}`Fin`-indexed symplectic matrix has determinant one.* So the determinant denominators
of rational functions on $`\operatorname{GL} (m + m)` disappear when they are restricted to the
symplectic group. -/
theorem det_eq_one (M : GLSymplecticFin m R) :
    ((M : GL (Fin (m + m)) R) : Matrix (Fin (m + m)) (Fin (m + m)) R).det = 1 := by
  -- Reindex along `finSumFinEquiv`, which preserves the determinant, and apply Mathlib's
  -- `SymplecticGroup.det_eq_one` in sum coordinates.
  have h := GLSymplectic.mem_iff_mem_symplecticGroup.mp (mulEquivGLSymplectic m R M).property
  rw [coe_mulEquivGLSymplectic, Equiv.coe_reindexGL, Equiv.symm_symm] at h
  rw [← SymplecticGroup.det_eq_one h, Matrix.det_submatrix_equiv_self]

/-- A ring morphism carries {name}`Fin`-indexed symplectic matrices to symplectic matrices. -/
def map {S : Type*} [CommRing S] (f : R →+* S) :
    GLSymplecticFin m R →* GLSymplecticFin m S where
  toFun M := ⟨Matrix.GeneralLinearGroup.map f M, by
    have hM := M.property
    rw [mem_iff] at hM ⊢
    -- Membership stores the same matrix equation through the `GL` and subtype coercions;
    -- no public lemma exposes all of those wrappers at once.
    change M.val.val.map f * JFin m S * (M.val.val.map f)ᵀ = JFin m S
    simpa only [Matrix.map_mul, Matrix.transpose_map, JFin_map] using
      congrArg (fun X => X.map f) hM⟩
  map_one' := Subtype.ext (map_one (Matrix.GeneralLinearGroup.map f))
  map_mul' M N := Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map f) M.val N.val)

/-- The underlying general-linear element of a mapped symplectic matrix is its entrywise map. -/
@[simp]
theorem coe_map {S : Type*} [CommRing S] (f : R →+* S) (M : GLSymplecticFin m R) :
    ((GLSymplecticFin.map m R f M : GLSymplecticFin m S) : GL (Fin (m + m)) S) =
      Matrix.GeneralLinearGroup.map f (M : GL (Fin (m + m)) R) :=
  (rfl)

/-- The map induced by the identity ring morphism is the identity. -/
@[simp]
theorem map_id : map m R (RingHom.id R) = MonoidHom.id (GLSymplecticFin m R) := by
  refine MonoidHom.ext fun M => Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j => ?_)
  simp

/-- The map induced by a composite of ring morphisms is the composite of the induced maps. -/
@[simp]
theorem map_comp {S T : Type*} [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) :
    map m R (g.comp f) = (map m S g).comp (map m R f) := by
  refine MonoidHom.ext fun M => Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j => ?_)
  simp

/-- The identification of the two presentations commutes with extension of the value ring. -/
@[simp]
theorem mulEquivGLSymplectic_map {S : Type*} [CommRing S] (f : R →+* S) (M : GLSymplecticFin m R) :
    mulEquivGLSymplectic m S (map m R f M) =
      GLSymplectic.map (Fin m) f (mulEquivGLSymplectic m R M) := by
  refine Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j => ?_)
  simp [Matrix.GeneralLinearGroup.map_apply]

/-- The inverse of the identification of the two presentations commutes with extension of the
value ring. -/
@[simp]
theorem mulEquivGLSymplectic_symm_map {S : Type*} [CommRing S] (f : R →+* S)
    (N : GLSymplectic (Fin m) R) :
    (mulEquivGLSymplectic m S).symm (GLSymplectic.map (Fin m) f N) =
      map m R f ((mulEquivGLSymplectic m R).symm N) :=
  (mulEquivGLSymplectic m S).symm_apply_eq.2 (by rw [mulEquivGLSymplectic_map,
    MulEquiv.apply_symm_apply])

variable {m R} in
/-- Entrywise application of an injective ring morphism is injective on {name}`Fin`-indexed
symplectic matrices. -/
theorem map_injective {S : Type*} [CommRing S] {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (GLSymplecticFin.map m R f) := fun _ _ h =>
  Subtype.ext (Matrix.GeneralLinearGroup.map_injective hf (congrArg Subtype.val h))

end GLSymplecticFin

end FinIndex

end TauCeti
