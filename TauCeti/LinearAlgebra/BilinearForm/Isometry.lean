/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.Algebra.Module.Equiv.AutCongr
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
public import TauCeti.LinearAlgebra.Matrix.IsometryMatrices.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The isometry group of a bilinear form

An endomorphism $`f` of a module $`M` is an _isometry_ of a bilinear form $`B` when
$`B(f(x), f(y)) = B(x, y)`. The isometry group of $`B` is {name}`LinearMap.isometryGroup` of $`B`,
the isometry group of $`B` as a sesquilinear form, defined in
{module}`TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup`. This file links it to the predicate
{name}`TauCeti.BilinForm.IsIsometry` from the dependency-light module
{module}`TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic`
({forward}`LinearMap.BilinForm.mem_isometryGroup`) and adds the bilinear-specific API a consumer of
the group needs: a Gram-matrix criterion, the resulting constraint $`(\det f)^2 = 1`, functoriality
in the module and in the base ring, and stability of orthogonal complements.

Mathlib has the notion in three forms: as a bundled map, $`B_1 \to b_i B_2`, as a bundled
equivalence, {name}`LinearMap.BilinForm.IsometryEquiv` from $`B_1` to $`B_2`, and as the unbundled
predicate {name}`LinearMap.IsOrthogonal` over a commutative ring, which
{name}`TauCeti.BilinForm.IsIsometry` agrees with by {name}`Iff.rfl`. The predicate here is stated
over a commutative semiring and an additive commutative monoid. The bridge to the bundled map
({name}`TauCeti.BilinForm.IsIsometry.toIsometry`, {name}`TauCeti.BilinForm.isIsometry_toLinearMap`)
lives with the predicate; the bridge to the bundled equivalence is
{forward}`LinearMap.BilinForm.isometryGroupEquivIsometryEquiv` here, an equivalence of _types_
between the subgroup and {name}`LinearMap.BilinForm.IsometryEquiv` from $`B` to $`B`. The group
structure on the isometric automorphisms, needed as soon as one wants subgroups of it, group
homomorphisms into it, or a group action, none of which a bare type of bundled equivalences
provides, comes from the subgroup {name}`LinearMap.isometryGroup` of $`B`. What this file adds is
this equivalence with {name}`LinearMap.BilinForm.IsometryEquiv` from $`B` to $`B`, the
automatic-invertibility theorem below, which turns "preserves $`B`" on an endomorphism one already
has into membership of the group, and the bilinear API above.

Two statements are worth singling out.

* Over an integral domain, isometries of a left-separating form on a finite free module are
  _automatically_ invertible, so they already form elements of the group
  ({forward}`TauCeti.BilinForm.IsIsometry.toIsometryGroup`,
  {forward}`TauCeti.BilinForm.IsIsometry.bijective`): preserving $`B` forces $`(\det f)^2 = 1`, so
  $`\det f` is a unit. For a $`\mathbb{Z}`-lattice this says that a form-preserving endomorphism of
  the lattice already lies in the arithmetic group $`\operatorname{Aut}(V, Q)`, which is how such an
  automorphism usually presents itself — as an integer matrix satisfying $`A^T \cdot G \cdot A = G`.
* Base change along an algebra $`R \to A` is a group homomorphism from $`\operatorname{Aut}(M, B)`
  to $`\operatorname{Aut}(A \otimes_R M, B_A)`
  ({forward}`LinearMap.BilinForm.isometryGroupBaseChange`). For $`R = \mathbb{Z}` and
  $`A = \mathbb{C}` this is the action of $`\operatorname{Aut}(V, Q)` on the complexification of the
  lattice. When $`Q` is preserved by monodromy, the monodromy of a variation of Hodge structure acts
  through this map.

## Main definitions

* {forward}`LinearMap.BilinForm.isometryGroupEquivIsometryEquiv`: the isometry group as a type,
  equivalent to Mathlib's self-isometries {name}`LinearMap.BilinForm.IsometryEquiv` from $`B` to
  $`B`.
* {forward}`Module.Basis.isometryEquivOfToMatrixEq`: two bilinear forms with the same matrix in some
  bases are isometric.
* {forward}`LinearMap.BilinForm.specialIsometryGroup`: the determinant-one isometry group of $`B`.
* {forward}`LinearMap.BilinForm.isometryDet`: the determinant of an isometry, as a homomorphism to
  $`R^x`.
* {forward}`TauCeti.BilinForm.IsIsometry.toIsometryGroup`: an isometry of a left-separating form on
  a finite free module over an integral domain, as an element of the isometry group.
* {forward}`LinearMap.BilinForm.isometryGroupBaseChange`: base change of isometries, as a group
  homomorphism.
* {forward}`LinearMap.BilinForm.specialIsometryGroupBaseChange`: base change of determinant-one
  isometries.
* {forward}`LinearMap.BilinForm.isometryGroupCongr`: transport of the isometry group along a linear
  equivalence.
* {forward}`LinearMap.BilinForm.specialIsometryGroupCongr`: the corresponding transport of its
  determinant-one subgroup.

## Main results

* {forward}`TauCeti.BilinForm.isIsometry_iff_toMatrix`: the Gram-matrix criterion
  $`A^T \cdot G \cdot A = G`.
* {forward}`TauCeti.BilinForm.isIsometry_toLin_iff_mem_isometryMatrices`: the same criterion, as
  membership of a matrix in {name}`Matrix.isometryMatrices` of the Gram matrix.
* {forward}`TauCeti.BilinForm.IsIsometry.det_sq_eq_one`: $`(\det f)^2 = 1` for an isometry of a form
  whose Gram determinant is a non-zero-divisor.
* {forward}`TauCeti.BilinForm.IsIsometry.det_eq_one_of_isSquare`: over a linearly ordered ring, an
  isometry of a left-separating form that is the square of an endomorphism has determinant $`1`.
* {forward}`TauCeti.BilinForm.IsIsometry.toMatrix_mem_symplecticGroup`: the matrix of an isometry in
  a basis in which $`B` has the standard symplectic matrix {name}`Matrix.J` is symplectic.
* {forward}`TauCeti.BilinForm.IsIsometry.det_eq_one_of_isAlt`: an isometry of a nondegenerate
  alternating form on a vector space has determinant $`1` (by convention when the space is
  infinite-dimensional).
* {forward}`LinearMap.BilinForm.Isometry.injective`: an isometric embedding of a left-separating
  form is injective.
* {forward}`TauCeti.BilinForm.IsIsometry.bijective`: over an integral domain, an isometry of a
  left-separating form on a finite free module is bijective.
* {forward}`TauCeti.BilinForm.IsIsometry.map_orthogonal`: a surjective isometry carries
  $`B`-orthogonal complements to $`B`-orthogonal complements.
* {forward}`LinearMap.BilinForm.equivalent_of_toMatrix_eq_isotropic`: binary forms with Gram
  matrices {forward_lean}`!![0, β; β, γ]` and
  $`\begin{pmatrix} 0 & \beta \\ \beta & 2t\mu\beta + \mu^2\gamma \end{pmatrix}`, for a unit $`\mu`,
  are isometric.

## Implementation notes

The API is laid out by hypothesis strength: the imported predicate and elementary bridge to Mathlib,
the group, transport along a linear equivalence, the Gram-matrix criterion, and base change need
only a {name}`CommSemiring` and additive monoids, which is where every Mathlib ingredient they
consume is stated; injectivity needs subtraction in $`M`; the determinant results need $`M` to be an
additive group over a {name}`CommRing`; the automatic invertibility of an isometry of a
left-separating form needs an integral domain and a finite free module; determinant one for an
isometry of a nondegenerate alternating form needs a field, over which such a form has a symplectic
basis.

This is the bilinear-form counterpart of
{name (scope := "TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic")}`TauCeti.QuadraticMap.orthogonalGroup`
in {module -checked}`TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic`, whose API it
follows; for a quadratic form $`Q` over a ring in which $`2` is a regular scalar the orthogonal
group of $`Q` is the isometry group of its polar bilinear form {name}`QuadraticMap.polarBilin`,
{name (scope := "TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic")}`TauCeti.QuadraticMap.orthogonalGroup_eq_isometryGroup_polarBilin`.
-/

public section

/-! ### Isometric embeddings -/

namespace LinearMap.BilinForm.Isometry

variable {R M M' : Type*} [CommSemiring R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] {B : LinearMap.BilinForm R M} {B' : LinearMap.BilinForm R M'}

/-- An isometric embedding of a left-separating form is injective: a vector in its kernel pairs
trivially with everything. -/
theorem injective (ι : B →bᵢ B') (hB : B.SeparatingLeft) : Function.Injective ι := by
  intro x y hxy
  rw [← sub_eq_zero]
  refine hB (x - y) fun z => ?_
  rw [← ι.map_app, map_sub, hxy, sub_self, LinearMap.map_zero₂]

end LinearMap.BilinForm.Isometry

namespace TauCeti

open Module
open LinearMap (BilinForm)
open scoped Matrix TensorProduct

namespace BilinForm

section CommSemiring

variable {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M']

variable {B : BilinForm R M} {f g : M →ₗ[R] M}

namespace IsIsometry

/-- An isometry preserving a submodule restricts to an isometry of the restricted form. -/
theorem restrict {N : Submodule R M} (hf : IsIsometry B f) (hN : ∀ x ∈ N, f x ∈ N) :
    IsIsometry (B.restrict N) (f.restrict hN) := isIsometry_iff.mpr fun x y => by
  simp only [LinearMap.BilinForm.restrict_apply, LinearMap.coe_restrict_apply]
  exact hf.apply x y

/-- An isometry maps the {lean}`B`-orthogonal complement of {lean}`N` into the {lean}`B`-orthogonal
complement of the image of {lean}`N`. -/
theorem map_orthogonal_le (hf : IsIsometry B f) (N : Submodule R M) :
    (B.orthogonal N).map f ≤ B.orthogonal (N.map f) := by
  rintro - ⟨x, hx, rfl⟩
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rintro - ⟨n, hn, rfl⟩
  rw [hf.apply n x]
  exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) n hn

/-- A surjective isometry carries {lean}`B`-orthogonal complements to {lean}`B`-orthogonal
complements. -/
theorem map_orthogonal (hf : IsIsometry B f) (hsurj : Function.Surjective f) (N : Submodule R M) :
    (B.orthogonal N).map f = B.orthogonal (N.map f) := by
  refine le_antisymm (hf.map_orthogonal_le N) fun x hx => ?_
  obtain ⟨z, rfl⟩ := hsurj x
  refine Submodule.mem_map_of_mem ?_
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro n hn
  rw [← hf.apply n z]
  exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) _ ⟨n, hn, rfl⟩

end IsIsometry

end CommSemiring

end BilinForm

end TauCeti

/-! ### The isometry group

The isometry group $`\operatorname{Aut}(M, B)` of a bilinear form $`B`, a subgroup of the
$`R`-linear automorphisms of $`M`, is the isometry group {name}`LinearMap.isometryGroup` of $`B` as
a sesquilinear form. The declarations below, specific to
bilinear forms, live in Mathlib's {name}`LinearMap.BilinForm` namespace so that dot notation such as
{forward}`LinearMap.BilinForm.isometryGroupEquivIsometryEquiv` (applied to $`B`) works on a bilinear
form $`B`.

For a finite free $`\mathbb{Z}`-module $`V` carrying an integral form $`Q` this group is the
arithmetic group $`\operatorname{Aut}(V, Q)`; when $`Q` is preserved by monodromy, a variation of
Hodge structure has its monodromy representation land in this group and act on the complexification
through {forward}`LinearMap.BilinForm.isometryGroupBaseChange`. -/

namespace LinearMap.BilinForm

open TauCeti.BilinForm
open LinearMap (BilinForm)

section CommSemiring

variable {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M'] {B : BilinForm R M}

/-- Membership in the isometry group $`\operatorname{Aut}(M, B)` = {lean}`LinearMap.isometryGroup B`
of a bilinear form is the isometry predicate. -/
theorem mem_isometryGroup {e : M ≃ₗ[R] M} :
    e ∈ isometryGroup B ↔ IsIsometry B (e : M →ₗ[R] M) :=
  mem_isometryGroup_iff.trans isIsometry_iff.symm

/-- Membership in $`\operatorname{Aut}(M, B)` is exactly Mathlib's notion of a self-isometry of
{lean}`B`: the subgroup {lean}`LinearMap.isometryGroup B` and the type
{lean}`LinearMap.BilinForm.IsometryEquiv B B` carry the same data, the subgroup adding the group
structure. -/
def isometryGroupEquivIsometryEquiv (B : BilinForm R M) :
    isometryGroup B ≃ B.IsometryEquiv B where
  toFun e := ⟨e.val, fun x y => (mem_isometryGroup.mp e.property).apply x y⟩
  invFun e := ⟨e.toLinearEquiv,
    mem_isometryGroup.mpr (isIsometry_iff.mpr fun x y => e.map_app y x)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The isometry equivalence attached to an element of $`\operatorname{Aut}(M, B)` has the same
underlying function. -/
@[simp]
theorem coe_isometryGroupEquivIsometryEquiv (B : BilinForm R M) (e : isometryGroup B) :
    ⇑(isometryGroupEquivIsometryEquiv B e) = ⇑(e : M ≃ₗ[R] M) := (rfl)

/-- The element of $`\operatorname{Aut}(M, B)` attached to an isometry equivalence has the same
underlying function. -/
@[simp]
theorem coe_isometryGroupEquivIsometryEquiv_symm (B : BilinForm R M) (e : B.IsometryEquiv B) :
    (((isometryGroupEquivIsometryEquiv B).symm e : M ≃ₗ[R] M) : M → M) = ⇑e := (rfl)

section Congr

/-- Transporting a bilinear form along a linear equivalence transports its isometry group:
conjugation by {lean}`e : M ≃ₗ[R] M'` carries $`\operatorname{Aut}(M, B)` onto
$`\operatorname{Aut}(M', B \circ e^{-1})`. -/
def isometryGroupCongr (B : BilinForm R M) (e : M ≃ₗ[R] M') :
    isometryGroup B ≃* isometryGroup (LinearMap.BilinForm.congr e B) :=
  LinearMap.isometryGroupCongr e fun x y ↦ by simp

/-- Conjugation by {lean}`e` acts on $`\operatorname{Aut}(M, B)` as $`x \mapsto e(a(e^{-1}(x)))`. -/
@[simp]
theorem coe_isometryGroupCongr_apply (B : BilinForm R M) (e : M ≃ₗ[R] M') (a : isometryGroup B)
    (x : M') : (isometryGroupCongr B e a : M' ≃ₗ[R] M') x = e ((a : M ≃ₗ[R] M) (e.symm x)) := by
  simp [isometryGroupCongr]

/-- The inverse of conjugation by {lean}`e` acts as $`x \mapsto e^{-1}(a(e(x)))`. -/
@[simp]
theorem coe_isometryGroupCongr_symm_apply (B : BilinForm R M) (e : M ≃ₗ[R] M')
    (a : isometryGroup (LinearMap.BilinForm.congr e B)) (x : M) :
    ((isometryGroupCongr B e).symm a : M ≃ₗ[R] M) x
      = e.symm ((a : M' ≃ₗ[R] M') (e x)) := by
  simp [isometryGroupCongr]

end Congr

end CommSemiring

end LinearMap.BilinForm

namespace TauCeti

open Module
open LinearMap (BilinForm)
open scoped Matrix TensorProduct

namespace BilinForm

section CommSemiring

variable {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M']

variable {B : BilinForm R M} {f g : M →ₗ[R] M}

/-! ### The Gram-matrix criterion -/

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B' : BilinForm R M'}

/-- Two bilinear forms with the same matrix in bases {lean}`v` and {lean}`w` are isometric, through
the linear equivalence {lean}`v.equiv w (Equiv.refl ι)` carrying {lean}`v` to {lean}`w`. -/
noncomputable def _root_.Module.Basis.isometryEquivOfToMatrixEq (v : Basis ι R M)
    (w : Basis ι R M') (h : LinearMap.BilinForm.toMatrix v B = LinearMap.BilinForm.toMatrix w B') :
    B.IsometryEquiv B' where
  __ := v.equiv w (Equiv.refl ι)
  map_app' x y := by
    have key : B'.comp (v.equiv w (Equiv.refl ι) : M →ₗ[R] M') (v.equiv w (Equiv.refl ι)) = B :=
      LinearMap.BilinForm.ext_basis v fun i j => by
        simpa [LinearMap.BilinForm.toMatrix_apply] using (congrFun₂ h i j).symm
    simpa using LinearMap.congr_fun₂ key x y

/-- The linear equivalence underlying {name}`Module.Basis.isometryEquivOfToMatrixEq` is the one
sending the basis {lean}`v` to the basis {lean}`w`. -/
@[simp]
theorem _root_.Module.Basis.toLinearEquiv_isometryEquivOfToMatrixEq (v : Basis ι R M)
    (w : Basis ι R M') (h : LinearMap.BilinForm.toMatrix v B = LinearMap.BilinForm.toMatrix w B') :
    (v.isometryEquivOfToMatrixEq w h : M ≃ₗ[R] M') = v.equiv w (Equiv.refl ι) := (rfl)

/-- {name}`Module.Basis.isometryEquivOfToMatrixEq` agrees with the basis equivalence
{lean}`v.equiv w (Equiv.refl ι)` on every vector. -/
@[simp]
theorem _root_.Module.Basis.isometryEquivOfToMatrixEq_apply (v : Basis ι R M) (w : Basis ι R M')
    (h : LinearMap.BilinForm.toMatrix v B = LinearMap.BilinForm.toMatrix w B') (x : M) :
    v.isometryEquivOfToMatrixEq w h x = v.equiv w (Equiv.refl ι) x := (rfl)

/-- The isometry attached to an equality of matrices carries the basis {lean}`v` to the basis
{lean}`w`. -/
theorem _root_.Module.Basis.isometryEquivOfToMatrixEq_apply_basis (v : Basis ι R M)
    (w : Basis ι R M') (h : LinearMap.BilinForm.toMatrix v B = LinearMap.BilinForm.toMatrix w B')
    (i : ι) : v.isometryEquivOfToMatrixEq w h (v i) = w i := by
  simp

/-- An endomorphism is an isometry of {lean}`B` exactly when its matrix $`A` in a basis {lean}`b`
satisfies $`A^T \cdot G \cdot A = G` for the Gram matrix $`G` of {lean}`B` in {lean}`b`. -/
theorem isIsometry_iff_toMatrix (b : Basis ι R M) :
    IsIsometry B f ↔
      (LinearMap.toMatrix b b f)ᵀ * LinearMap.BilinForm.toMatrix b B * LinearMap.toMatrix b b f
        = LinearMap.BilinForm.toMatrix b B := by
  rw [isIsometry_iff_comp, ← (LinearMap.BilinForm.toMatrix b).injective.eq_iff,
    LinearMap.BilinForm.toMatrix_comp b b B f f]

/-- A matrix {lean}`X` preserves the Gram matrix of {lean}`B` in a basis {lean}`b` exactly when the
endomorphism it represents in {lean}`b` is an isometry of {lean}`B`. -/
theorem isIsometry_toLin_iff_mem_isometryMatrices (b : Basis ι R M) {X : Matrix ι ι R} :
    IsIsometry B (Matrix.toLin b b X) ↔
      X ∈ Matrix.isometryMatrices (LinearMap.BilinForm.toMatrix b B) := by
  rw [isIsometry_iff_toMatrix b, LinearMap.toMatrix_toLin, Matrix.mem_isometryMatrices]

end Matrix

/-! ### Base change -/

section BaseChange

variable (A : Type*) [CommSemiring A] [Algebra R A]

/-- Base change along an {lean}`R`-algebra {lean}`A` carries an isometry of {lean}`B` to an isometry
of the base-changed form. -/
theorem IsIsometry.baseChange (hf : IsIsometry B f) :
    IsIsometry (LinearMap.BilinForm.baseChange A B) (f.baseChange A) :=
  isIsometry_iff.mpr (LinearMap.BilinForm.baseChange_baseChange_baseChange (A := A) hf.apply)

end BaseChange

end CommSemiring

end BilinForm

end TauCeti

namespace LinearMap.BilinForm

open TauCeti.BilinForm
open LinearMap (BilinForm)
open scoped TensorProduct

section BaseChange

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  (A : Type*) [CommSemiring A] [Algebra R A]

/-- Base change along an {lean}`R`-algebra {lean}`A` is a group homomorphism from
$`\operatorname{Aut}(M, B)` to $`\operatorname{Aut}(A \otimes_R M, B_A)`. For $`R = \mathbb{Z}` and
$`A = \mathbb{C}` this is the action of the arithmetic group $`\operatorname{Aut}(V, Q)` on the
complexification of the lattice, through which monodromy acts when it preserves $`Q`. -/
def isometryGroupBaseChange (B : BilinForm R M) :
    isometryGroup B →* isometryGroup (LinearMap.BilinForm.baseChange A B) where
  toFun e := ⟨LinearEquiv.baseChange R A M M (e : M ≃ₗ[R] M),
    mem_isometryGroup.mpr (IsIsometry.baseChange A (mem_isometryGroup.mp e.property))⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [_root_.LinearEquiv.baseChange_mul])

/-- Base change of an element of $`\operatorname{Aut}(M, B)` is the base change of its underlying
linear equivalence. -/
@[simp]
theorem coe_isometryGroupBaseChange (B : BilinForm R M) (e : isometryGroup B) :
    (isometryGroupBaseChange A B e : A ⊗[R] M ≃ₗ[A] A ⊗[R] M)
      = LinearEquiv.baseChange R A M M (e : M ≃ₗ[R] M) := (rfl)

end BaseChange

end LinearMap.BilinForm

namespace TauCeti

open Module
open LinearMap (BilinForm)
open scoped Matrix TensorProduct

namespace BilinForm

section AddCommGroup

variable {R M : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]
  {B : BilinForm R M} {f : M →ₗ[R] M}

/-- An isometry of a left-separating form is injective: it cannot collapse a vector that pairs
nontrivially with something. -/
theorem IsIsometry.injective (hB : B.SeparatingLeft) (hf : IsIsometry B f) :
    Function.Injective f :=
  LinearMap.BilinForm.Isometry.injective ⟨f, hf.apply⟩ hB

end AddCommGroup

/-! ### Determinants -/

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}
  {f : M →ₗ[R] M}

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace IsIsometry

/-- For an isometry {lean}`f` of {lean}`B`, the Gram determinant $`\det G` of {lean}`B` in any basis
satisfies $`(\det f)^2 \cdot \det G = \det G`. -/
theorem det_sq_mul_det_toMatrix_self (b : Basis ι R M) (hf : IsIsometry B f) :
    LinearMap.det f ^ 2 * (LinearMap.BilinForm.toMatrix b B).det =
      (LinearMap.BilinForm.toMatrix b B).det := by
  have h := congrArg Matrix.det ((isIsometry_iff_toMatrix b).mp hf)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at h
  linear_combination h

/-- An isometry of a bilinear form whose Gram determinant is a non-zero-divisor has determinant
squaring to $`1`; over $`\mathbb{Z}` this says its determinant is $`\pm1`. -/
theorem det_sq_eq_one (b : Basis ι R M)
    (hG : (LinearMap.BilinForm.toMatrix b B).det ∈ nonZeroDivisors R)
    (hf : IsIsometry B f) : LinearMap.det f ^ 2 = 1 :=
  (mul_cancel_right_mem_nonZeroDivisors hG).mp
    ((hf.det_sq_mul_det_toMatrix_self b).trans (one_mul _).symm)

/-- An isometry of a bilinear form whose Gram determinant is a non-zero-divisor has unit
determinant, its square being $`1`. -/
theorem isUnit_det (b : Basis ι R M)
    (hG : (LinearMap.BilinForm.toMatrix b B).det ∈ nonZeroDivisors R)
    (hf : IsIsometry B f) : IsUnit (LinearMap.det f) :=
  IsUnit.of_mul_eq_one _ (by rw [← sq]; exact hf.det_sq_eq_one b hG)

/-- *The matrix of an isometry in a symplectic basis is symplectic*: if the matrix of {lean}`B` in a
basis {lean}`b` is the standard symplectic matrix {name}`Matrix.J`, the matrix in {lean}`b` of an
isometry of {lean}`B` lies in the symplectic group. -/
theorem toMatrix_mem_symplecticGroup {l : Type*} [Fintype l] [DecidableEq l]
    (b : Basis (l ⊕ l) R M) (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J l R)
    (hf : IsIsometry B f) : LinearMap.toMatrix b b f ∈ Matrix.symplecticGroup l R := by
  have h := (isIsometry_iff_toMatrix b).mp hf
  rwa [hb, ← SymplecticGroup.mem_iff'] at h

/-- An isometry of a form whose matrix in some basis is the standard symplectic matrix
{name}`Matrix.J` has determinant $`1`: its matrix in that basis is symplectic. -/
theorem det_eq_one_of_toMatrix_eq_J {l : Type*} [Fintype l] [DecidableEq l]
    (b : Basis (l ⊕ l) R M) (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J l R)
    (hf : IsIsometry B f) : LinearMap.det f = 1 := by
  rw [← LinearMap.det_toMatrix b,
    SymplecticGroup.det_eq_one (hf.toMatrix_mem_symplecticGroup b hb)]

end IsIsometry

end Matrix

section UnitDeterminant

variable [Module.Free R M] [Module.Finite R M]

namespace IsIsometry

/-- An isometry whose underlying endomorphism has unit determinant, as an element of the isometry
group. -/
noncomputable def toIsometryGroupOfIsUnitDet (hf : IsIsometry B f)
    (hdet : IsUnit (LinearMap.det f)) : B.isometryGroup :=
  ⟨LinearMap.equivOfIsUnitDet hdet,
    LinearMap.BilinForm.mem_isometryGroup.mpr
      (isIsometry_iff.mpr fun x y => by simpa using hf.apply x y)⟩

/-- The linear map underlying the isometry built from a determinant unit is the original map. -/
@[simp]
theorem coe_toIsometryGroupOfIsUnitDet (hf : IsIsometry B f)
    (hdet : IsUnit (LinearMap.det f)) :
    ((hf.toIsometryGroupOfIsUnitDet hdet : B.isometryGroup) : M →ₗ[R] M) = f :=
  LinearMap.coe_equivOfIsUnitDet hdet

/-- The element of $`\operatorname{Aut}(M, B)` built from a determinant unit acts as the original
map. -/
@[simp]
theorem toIsometryGroupOfIsUnitDet_apply (hf : IsIsometry B f)
    (hdet : IsUnit (LinearMap.det f)) (x : M) :
    (hf.toIsometryGroupOfIsUnitDet hdet : M ≃ₗ[R] M) x = f x :=
  LinearMap.equivOfIsUnitDet_apply hdet x

end IsIsometry

end UnitDeterminant

section SeparatingLeft

variable [IsDomain R] [Module.Free R M] [Module.Finite R M]

namespace IsIsometry

/-- An isometry of a left-separating form on a finite free module over an integral domain has unit
determinant. -/
theorem isUnit_det_of_separatingLeft (hB : B.SeparatingLeft) (hf : IsIsometry B f) :
    IsUnit (LinearMap.det f) :=
  hf.isUnit_det (Module.Free.chooseBasis R M)
    (mem_nonZeroDivisors_of_ne_zero ((LinearMap.separatingLeft_iff_det_ne_zero _).mp hB))

/-- Over an integral domain, an endomorphism of a finite free module preserving a left-separating
bilinear form is automatically invertible, hence an element of the isometry group. This is how an
element of $`\operatorname{Aut}(V, Q)` usually presents itself: as an endomorphism of the lattice
$`V` preserving $`Q`, with invertibility a consequence rather than a hypothesis. -/
noncomputable def toIsometryGroup (hB : B.SeparatingLeft) (hf : IsIsometry B f) :
    B.isometryGroup :=
  hf.toIsometryGroupOfIsUnitDet (hf.isUnit_det_of_separatingLeft hB)

/-- For a left-separating form, the linear map underlying the element of $`\operatorname{Aut}(M, B)`
built from an isometry is the original map. -/
@[simp]
theorem coe_toIsometryGroup (hB : B.SeparatingLeft) (hf : IsIsometry B f) :
    ((hf.toIsometryGroup hB : B.isometryGroup) : M →ₗ[R] M) = f :=
  LinearMap.coe_equivOfIsUnitDet (hf.isUnit_det_of_separatingLeft hB)

/-- For a left-separating form, the element of $`\operatorname{Aut}(M, B)` built from an isometry
acts as the original map. -/
@[simp]
theorem toIsometryGroup_apply (hB : B.SeparatingLeft) (hf : IsIsometry B f) (x : M) :
    (hf.toIsometryGroup hB : M ≃ₗ[R] M) x = f x :=
  LinearMap.equivOfIsUnitDet_apply (hf.isUnit_det_of_separatingLeft hB) x

/-- Over an integral domain, an endomorphism of a finite free module preserving a left-separating
bilinear form is automatically bijective. -/
theorem bijective (hB : B.SeparatingLeft) (hf : IsIsometry B f) : Function.Bijective f :=
  (Module.End.isUnit_iff f).mp
    ((LinearMap.isUnit_iff_isUnit_det f).mpr (hf.isUnit_det_of_separatingLeft hB))

end IsIsometry

end SeparatingLeft

section LinearOrder

variable [LinearOrder R] [IsStrictOrderedRing R] [Module.Free R M] [Module.Finite R M]

/-- Over a linearly ordered commutative ring, an isometry of a left-separating form on a finite
free module that is the square of an endomorphism has determinant $`1`. For a representation of a
group in which every element is a square, such as the unitary group $`U(n)`, by isometries of such
a form, this says the representation preserves every orientation. -/
theorem IsIsometry.det_eq_one_of_isSquare (hB : B.SeparatingLeft) (hf : IsIsometry B f)
    (hsq : IsSquare f) : LinearMap.det f = 1 := by
  have h1 : LinearMap.det f ^ 2 = 1 :=
    hf.det_sq_eq_one (Module.Free.chooseBasis R M)
      (mem_nonZeroDivisors_of_ne_zero ((LinearMap.separatingLeft_iff_det_ne_zero _).mp hB))
  obtain ⟨g, rfl⟩ := hsq
  rw [map_mul] at h1 ⊢
  exact (pow_eq_one_iff_of_nonneg (mul_self_nonneg _) two_ne_zero).mp h1

end LinearOrder

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {B : BilinForm K V} {f : V →ₗ[K] V}

/-- *Isometries of a nondegenerate alternating form have determinant one.* On a
finite-dimensional space the form has a symplectic basis, in which the matrix of an isometry is
symplectic. On an infinite-dimensional space the determinant is $`1` by convention. -/
theorem IsIsometry.det_eq_one_of_isAlt (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hf : IsIsometry B f) :
    LinearMap.det f = 1 := by
  by_cases h : Module.Finite K V
  · obtain ⟨m, b, hb⟩ := hB.exists_basis_toMatrix_eq_J hnd
    exact hf.det_eq_one_of_toMatrix_eq_J b hb
  · exact LinearMap.det_eq_one_of_not_module_finite h f

end Field

end BilinForm

end TauCeti

/-! ### The determinant-one isometry group

These declarations live in Mathlib's {name}`LinearMap.BilinForm` namespace so that dot notation such
as {forward}`LinearMap.BilinForm.specialIsometryGroup` (applied to $`B`) works on a bilinear form
$`B`. -/

namespace LinearMap.BilinForm

open Module TauCeti.BilinForm
open LinearMap (BilinForm)
open scoped TensorProduct

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}

/-- The determinant-one isometry group of a bilinear form.

The determinant is Mathlib's {name}`LinearEquiv.det`, which is $`1` by convention on a module that
is not finite free; on such a module this subgroup is therefore all of {lean}`isometryGroup B`. -/
noncomputable def specialIsometryGroup (B : BilinForm R M) : Subgroup (M ≃ₗ[R] M) :=
  isometryGroup B ⊓ (LinearEquiv.det (R := R) (M := M)).ker

/-- A self-equivalence lies in the special isometry group exactly when it is an isometry of
determinant one. -/
@[simp]
theorem mem_specialIsometryGroup_iff {e : M ≃ₗ[R] M} :
    e ∈ specialIsometryGroup B ↔ e ∈ isometryGroup B ∧ LinearEquiv.det e = 1 :=
  Iff.rfl

/-- Every determinant-one isometry is an isometry. -/
theorem specialIsometryGroup_le_isometryGroup (B : BilinForm R M) :
    specialIsometryGroup B ≤ isometryGroup B :=
  inf_le_left

/-- The determinant-one isometry group is normal in the full isometry group. -/
instance specialIsometryGroup_normal (B : BilinForm R M) :
    ((specialIsometryGroup B).subgroupOf (isometryGroup B)).Normal := by
  rw [specialIsometryGroup, Subgroup.inf_subgroupOf_left]
  infer_instance

/-- The determinant of an isometry, as a homomorphism to the units of the base ring. -/
noncomputable def isometryDet (B : BilinForm R M) : isometryGroup B →* Rˣ :=
  LinearEquiv.det.comp (isometryGroup B).subtype

/-- The determinant homomorphism on $`\operatorname{Aut}(M, B)` is the determinant of the underlying
linear equivalence. -/
@[simp]
theorem isometryDet_apply (g : isometryGroup B) :
    isometryDet B g = LinearEquiv.det (g : M ≃ₗ[R] M) := (rfl)

/-- The determinant-one subgroup regarded as a subgroup of the full isometry group. -/
noncomputable def specialIsometryWithin (B : BilinForm R M) : Subgroup (isometryGroup B) :=
  (isometryDet B).ker

/-- An element of $`\operatorname{Aut}(M, B)` lies in {lean}`specialIsometryWithin B` exactly when
its determinant is one. -/
@[simp]
theorem mem_specialIsometryWithin_iff {g : isometryGroup B} :
    g ∈ specialIsometryWithin B ↔ LinearEquiv.det (g : M ≃ₗ[R] M) = 1 :=
  Iff.rfl

/-- The two ambient-group presentations of the determinant-one isometry group agree. -/
theorem specialIsometryWithin_eq_subgroupOf :
    specialIsometryWithin B = (specialIsometryGroup B).subgroupOf (isometryGroup B) := by
  ext g
  simp [Subgroup.mem_subgroupOf, g.property]

/-- The inclusion from determinant-one isometries to all isometries. -/
noncomputable def specialIsometryToIsometry (B : BilinForm R M) :
    specialIsometryGroup B →* isometryGroup B :=
  Subgroup.inclusion (specialIsometryGroup_le_isometryGroup B)

/-- Forgetting the determinant-one condition does not change the underlying linear equivalence. -/
@[simp]
theorem coe_specialIsometryToIsometry (g : specialIsometryGroup B) :
    ((specialIsometryToIsometry B g : isometryGroup B) : M ≃ₗ[R] M) = g := (rfl)

/-- The determinant of a determinant-one isometry is one. -/
@[simp]
theorem det_coe_specialIsometryGroup (g : specialIsometryGroup B) :
    LinearEquiv.det (g : M ≃ₗ[R] M) = 1 :=
  (mem_specialIsometryGroup_iff.mp g.property).2

/-- Inclusion of determinant-one isometries into all isometries is injective. -/
theorem specialIsometryToIsometry_injective :
    Function.Injective (specialIsometryToIsometry B) :=
  Subgroup.inclusion_injective _

/-- The image of the determinant-one isometry group in the full isometry group is the determinant
kernel. -/
@[simp]
theorem range_specialIsometryToIsometry :
    (specialIsometryToIsometry B).range = specialIsometryWithin B := by
  rw [specialIsometryWithin_eq_subgroupOf, specialIsometryToIsometry,
    Subgroup.inclusion_range]

/-- The determinant kernel inside the isometry group is canonically isomorphic to the
determinant-one subgroup of the ambient linear automorphism group. -/
noncomputable def specialIsometryWithinEquiv (B : BilinForm R M) :
    specialIsometryWithin B ≃* specialIsometryGroup B :=
  (MulEquiv.subgroupCongr specialIsometryWithin_eq_subgroupOf).trans
    (Subgroup.subgroupOfEquivOfLe (specialIsometryGroup_le_isometryGroup B))

/-- The equivalence {name}`specialIsometryWithinEquiv` does not change the underlying linear
equivalence. -/
@[simp]
theorem coe_specialIsometryWithinEquiv_apply (g : specialIsometryWithin B) :
    ((specialIsometryWithinEquiv B g : specialIsometryGroup B) : M ≃ₗ[R] M) =
      ((g : isometryGroup B) : M ≃ₗ[R] M) := by
  simp [specialIsometryWithinEquiv, Subgroup.subgroupOfEquivOfLe]

/-- Followed by the inclusion into $`\operatorname{Aut}(M, B)`, the inverse of
{name}`specialIsometryWithinEquiv` agrees with {name}`specialIsometryToIsometry`. -/
@[simp]
theorem coe_specialIsometryWithinEquiv_symm_apply (g : specialIsometryGroup B) :
    (((specialIsometryWithinEquiv B).symm g : specialIsometryWithin B) : isometryGroup B) =
      specialIsometryToIsometry B g := by
  ext1
  simp [specialIsometryWithinEquiv, Subgroup.subgroupOfEquivOfLe]

/-- On a subsingleton module every isometry has determinant one. -/
theorem specialIsometryWithin_eq_top [Subsingleton M] : specialIsometryWithin B = ⊤ :=
  Subsingleton.elim _ _

section Congr

variable {M' : Type*} [AddCommGroup M'] [Module R M']

private theorem map_specialIsometryGroup (B : BilinForm R M) (e : M ≃ₗ[R] M') :
    (specialIsometryGroup B).map (LinearEquiv.autCongr e : _ →* _) =
      specialIsometryGroup (LinearMap.BilinForm.congr e B) := by
  refine (Subgroup.map_inf_eq _ _ _ (LinearEquiv.autCongr e).injective).trans
    (congrArg₂ (· ⊓ ·) (LinearMap.map_isometryGroup_autCongr e fun x y ↦ by simp) ?_)
  rw [Subgroup.map_equiv_eq_comap_symm, MonoidHom.comap_ker]
  congr 1
  ext g
  simpa [LinearEquiv.autCongr_apply] using LinearMap.det_conj (g : M' →ₗ[R] M') e.symm

/-- Transporting a bilinear form along a linear equivalence transports its determinant-one
isometry group. -/
noncomputable def specialIsometryGroupCongr (B : BilinForm R M) (e : M ≃ₗ[R] M') :
    specialIsometryGroup B ≃* specialIsometryGroup (LinearMap.BilinForm.congr e B) :=
  TauCeti.Subgroup.congrOfMapEq (LinearEquiv.autCongr e) (map_specialIsometryGroup B e)

/-- Conjugation by {lean}`e` acts on the special isometry group by $`x \mapsto e(g(e^{-1}(x)))`. -/
@[simp]
theorem coe_specialIsometryGroupCongr_apply (B : BilinForm R M) (e : M ≃ₗ[R] M')
    (g : specialIsometryGroup B) :
    (specialIsometryGroupCongr B e g : M' ≃ₗ[R] M') =
      (e.symm.trans (g : M ≃ₗ[R] M)).trans e := by
  rw [specialIsometryGroupCongr, TauCeti.Subgroup.coe_congrOfMapEq_apply,
    LinearEquiv.autCongr_apply]

/-- The inverse of conjugation by {lean}`e` acts on the special isometry group by
$`x \mapsto e^{-1}(g(e(x)))`. -/
@[simp]
theorem coe_specialIsometryGroupCongr_symm_apply (B : BilinForm R M) (e : M ≃ₗ[R] M')
    (g : specialIsometryGroup (LinearMap.BilinForm.congr e B)) :
    ((specialIsometryGroupCongr B e).symm g : M ≃ₗ[R] M) =
      (e.trans (g : M' ≃ₗ[R] M')).trans e.symm := by
  ext x
  simp [specialIsometryGroupCongr, TauCeti.Subgroup.coe_congrOfMapEq_symm_apply]

end Congr

section BaseChange

variable (A : Type*) [CommRing A] [Algebra R A] [Module.Free R M] [Module.Finite R M]

/-- Base change preserves determinant-one isometries. -/
def specialIsometryGroupBaseChange (B : BilinForm R M) :
    specialIsometryGroup B →* specialIsometryGroup (LinearMap.BilinForm.baseChange A B) where
  toFun g := ⟨isometryGroupBaseChange A B
      ⟨g, specialIsometryGroup_le_isometryGroup B g.property⟩, by
    refine mem_specialIsometryGroup_iff.mpr ⟨(isometryGroupBaseChange A B _).property, ?_⟩
    rw [coe_isometryGroupBaseChange, LinearEquiv.det_baseChange,
      (mem_specialIsometryGroup_iff.mp g.property).2, map_one]⟩
  map_one' := Subtype.ext (by simp [isometryGroupBaseChange])
  map_mul' g h := Subtype.ext (by simp [isometryGroupBaseChange, LinearEquiv.baseChange_mul])

/-- Base change of a determinant-one isometry is the base change of its underlying linear
equivalence. -/
@[simp]
theorem coe_specialIsometryGroupBaseChange (B : BilinForm R M)
    (g : specialIsometryGroup B) :
    (specialIsometryGroupBaseChange A B g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M) =
      LinearEquiv.baseChange R A M M (g : M ≃ₗ[R] M) := (rfl)

end BaseChange

end CommRing

end LinearMap.BilinForm

/-! ### Binary forms with an isotropic basis vector -/

namespace LinearMap.BilinForm

open Module
open LinearMap (BilinForm)

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M']

/-- *Binary forms with an isotropic first basis vector.* Suppose that {lean}`B` and {lean}`B'` have
Gram matrices {lean}`!![0, β; β, γ]` and {lean}`!![0, β; β, γ']` in bases {lean}`v` and {lean}`w`.
If $`\gamma' = 2t\mu\beta + \mu^2\gamma` for a unit {lean}`μ`, then {lean}`B` and {lean}`B'` are
isometric. -/
theorem equivalent_of_toMatrix_eq_isotropic {B : BilinForm R M} {B' : BilinForm R M'}
    (v : Basis (Fin 2) R M) (w : Basis (Fin 2) R M') {β γ γ' t : R} (μ : Rˣ)
    (hB : toMatrix v B = !![0, β; β, γ]) (hB' : toMatrix w B' = !![0, β; β, γ'])
    (h : γ' = 2 * t * μ * β + μ ^ 2 * γ) : B.Equivalent B' := by
  -- In the basis `μ⁻¹ v₀, t v₀ + μ v₁` the form `B` has the Gram matrix of `B'`.
  let P : Matrix (Fin 2) (Fin 2) R := !![((μ⁻¹ : Rˣ) : R), t; 0, μ]
  have hP : IsUnit P.det := by simp [P, Matrix.det_fin_two_of]
  let E := v.map (Matrix.toLinearEquiv v P hP)
  have hE0 : E 0 = ((μ⁻¹ : Rˣ) : R) • v 0 := by
    simp [E, P, Matrix.toLinearEquiv_apply, Matrix.toLin_self, Fin.sum_univ_two]
  have hE1 : E 1 = t • v 0 + (μ : R) • v 1 := by
    simp [E, P, Matrix.toLinearEquiv_apply, Matrix.toLin_self, Fin.sum_univ_two]
  have hv (i j : Fin 2) : B (v i) (v j) = !![0, β; β, γ] i j := by
    rw [← hB, toMatrix_apply]
  refine ⟨E.isometryEquivOfToMatrixEq w ?_⟩
  rw [hB', h]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [toMatrix_apply, hE0, hv]
  · simp [toMatrix_apply, hE0, hE1, hv]
  · simp [toMatrix_apply, hE0, hE1, hv]
  · -- The `(1, 1)` entry is `B (t v₀ + μ v₁) (t v₀ + μ v₁) = 2tμβ + μ²γ`.
    simp [toMatrix_apply, hE1, hv]
    ring

end LinearMap.BilinForm
