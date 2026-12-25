/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Eigenspace.Decomposition
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup
import TauCeti.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.End.Prod
import TauCeti.LinearAlgebra.Submodule.EqOn
import TauCeti.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.LinearAlgebra.Matrix.Transpose
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenvectors of matrices, the spectrum and conjugation

Mathlib identifies the spectrum of a square matrix with that of the endomorphism
{name}`Matrix.toLin'` it defines ({name}`Matrix.spectrum_mulVecLin`), and the spectrum of an
endomorphism of a finite-dimensional vector space with its eigenvalues
({name}`Module.End.hasEigenvalue_iff_mem_spectrum`). This file records the composite in matrix
language: a scalar lies in the spectrum of a matrix over a field exactly when the matrix has a
nonzero eigenvector for it, and exactly when it is a root of the minimal polynomial of the matrix.
Over any nontrivial commutative ring a diagonal entry whose column vanishes off the diagonal lies in
the spectrum. Over a domain, the roots of the characteristic polynomial are exactly the scalars with
a nonzero eigenvector, and exactly those with a nonzero left eigenvector. A left and a right
eigenvector of a simple eigenvalue, a root of multiplicity one of the characteristic polynomial, are
never orthogonal for the dot product. Since the characteristic polynomial commutes with
{name}`algebraMap`, a scalar $`r` lies in the spectrum of a matrix $`A` over a field $`K` exactly
when $`\operatorname{algebraMap}(K, L, r)` lies in the spectrum of the image of $`A` under
{name}`Matrix.map` with {name}`algebraMap`, over any field extension $`L`. The eigenspace at
$`\mu` is trivial when $`A - \mu \cdot 1` is invertible. It also records that conjugate matrices
have generalized eigenspaces of the same dimension, and that an
endomorphism and its matrix in a basis have eigenspaces of the same dimension; the coordinates of
the basis identify the eigenspace of the endomorphism at $`\mu` with the kernel of its matrix minus
$`\mu \cdot 1`. Finally, an eigenvalue of the image of a matrix $`M` over $`A` in an $`A`-algebra
that is a domain is a root of the characteristic polynomial of $`M`, and so is integral over $`A`.
For generalized eigenspaces, it records transport along intertwiners and to the inverse of an
invertible matrix, the orthogonality of generalized eigenvectors of $`A` and $`A^T` for distinct
eigenvalues, and an extensionality principle when the generalized eigenspaces span. The generalized
eigenspaces of a block-diagonal matrix $`\operatorname{fromBlocks}(A, 0, 0, B)` span when those of
$`A` and of $`B` do, and spanning is preserved by conjugation by an invertible matrix and by passing
to the inverse of an invertible matrix.

## Main results

* {forward}`Matrix.mem_spectrum_iff_exists_mulVec_eq_smul`: $`\mu \in \operatorname{spectrum}(K, A)`
  if and only if $`A v = \mu v` for some nonzero vector $`v`.
* {forward}`Matrix.mem_roots_minpoly_iff_hasEigenvalue`: the roots of the minimal polynomial of $`A`
  are exactly the eigenvalues of the linear map {name}`Matrix.mulVecLin` $`A`.
* {forward}`Matrix.exists_common_eigenvector`: a nonzero eigenspace invariant under a second matrix
  contains a common eigenvector over an algebraically closed field.
* {forward}`Matrix.diag_mem_spectrum_of_forall_ne_eq_zero`: a diagonal entry whose column vanishes
  off the diagonal lies in the spectrum.
* {forward}`Matrix.isRoot_charpoly_iff_exists_mulVec_eq_smul`,
  {forward}`Matrix.isRoot_charpoly_iff_exists_vecMul_eq_smul`: over a domain, $`\mu` is a root of
  the characteristic polynomial of $`A` if and only if $`A v = \mu v`, respectively
  $`v A = \mu v`, for some nonzero vector $`v`.
* {forward}`Matrix.dotProduct_ne_zero_of_rootMultiplicity_eq_one`: if $`\mu` is a simple eigenvalue
  of $`A`, $`A x = \mu x` and $`w A = \mu w` with $`x` and $`w` nonzero, then $`w \cdot x \ne 0`.
* {forward}`Matrix.eventually_isUnit_det_smul_one_sub`: the pencil $`s \cdot 1 - A` is invertible
  outside a finite set of scalars.
* {forward}`Matrix.algebraMap_mem_spectrum_map_iff`: $`r` lies in the spectrum of $`A` over $`K`
  exactly when its image lies in the spectrum of the image of $`A` under {name}`Matrix.map` with
  {name}`algebraMap`, over a field extension $`L`.
* {forward}`Matrix.finrank_eigenspace_toLin'_eq_zero`: if $`A - \mu \cdot 1` is invertible, the
  eigenspace of $`A` at $`\mu` is zero-dimensional.
* {forward}`Matrix.finrank_genEigenspace_toLin'_conj`: the generalized eigenspaces of $`P X P^{-1}`
  and of $`X` have the same dimension.
* {forward}`LinearMap.finrank_eigenspace_toLin'_toMatrix`: the eigenspaces of an endomorphism and of
  its matrix in a basis have the same dimension.
* {forward}`Matrix.aeval_charpoly_eq_zero_of_hasEigenvalue_map`: an eigenvalue of
  the image of $`M` under {name}`Matrix.map` with {name}`algebraMap` into $`K` is a root of the
  characteristic polynomial {name}`Matrix.charpoly` of $`M`.
* {forward}`Matrix.isIntegral_of_hasEigenvalue_map`: such an eigenvalue is integral over $`A`.
* {forward}`Matrix.mulVec_mem_maxGenEigenspace_of_mul_eq`: an intertwiner $`P \cdot A = B \cdot P`
  maps generalized eigenvectors of $`A` to generalized eigenvectors of $`B` for the same eigenvalue.
* {forward}`Matrix.eq_of_dotProduct_comp_eq_of_iSup_maxGenEigenspace_eq_top`,
  {forward}`Matrix.eq_of_mulVec_comp_eq_of_iSup_maxGenEigenspace_eq_top`,
  {forward}`Matrix.eq_of_mulVec_kronecker_eq_of_iSup_maxGenEigenspace_eq_top`: when the generalized
  eigenspaces of $`A` (and $`B`) span, vectors and matrices over a $`K`-algebra are determined by
  their dot-product or multiplication action on them.
* {forward}`Matrix.dotProduct_eq_zero_of_mem_maxGenEigenspace_transpose`: generalized eigenvectors
  of $`A` and of $`A^T` for distinct eigenvalues are orthogonal.
* {forward}`Matrix.iSup_maxGenEigenspace_transpose_eq_top_iff`: the generalized eigenspaces of
  $`A^T` span if and only if those of $`A` span.
* {forward}`Matrix.iSup_maxGenEigenspace_fromBlocks_eq_top`: if the generalized eigenspaces of $`A`
  and of $`B` span, so do those of $`\operatorname{fromBlocks}(A, 0, 0, B)`.
* {forward}`Matrix.GeneralLinearGroup.mem_maxGenEigenspace_inv_of_mem`: a generalized
  $`\mu`-eigenvector of $`A : \operatorname{GL}(n, K)` is a generalized $`\mu^{-1}`-eigenvector of
  $`A^{-1}`.
* {forward}`Matrix.GeneralLinearGroup.iSup_maxGenEigenspace_eq_top_of_mul_eq`: if
  $`Q \cdot X = Y \cdot Q` for $`Q : \operatorname{GL}(n, K)` and the generalized eigenspaces of
  $`X` span, so do those of $`Y`.
* {forward}`Matrix.GeneralLinearGroup.iSup_maxGenEigenspace_inv_eq_top`: if the generalized
  eigenspaces of $`A : \operatorname{GL}(n, K)` span, so do those of $`A^{-1}`.

## Main definitions

* {forward}`Module.Basis.eigenspaceEquivKer`: the coordinates of a basis $`b` identify the
  eigenspace of an endomorphism $`f` at $`\mu` with the kernel of $`[f]_b - \mu \cdot 1`.
-/

public section

open Polynomial
open scoped Matrix

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- The action of $`(A - r I)(A - s I)` on an eigenvector of {lean}`A` with eigenvalue {lean}`θ`. -/
theorem sub_mul_sub_mulVec {R : Type*} [CommRing R] {A : Matrix n n R} {u : n → R}
    {θ r s : R} (h : A *ᵥ u = θ • u) :
    ((A - r • 1) * (A - s • 1)) *ᵥ u = ((θ - r) * (θ - s)) • u := by
  have shift (x : R) : (A - x • 1) *ᵥ u = (θ - x) • u := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, h, sub_smul]
  rw [← mulVec_mulVec, shift, mulVec_smul, shift, smul_smul, mul_comm]

/-- A scalar {lean}`μ` lies in the spectrum of a square matrix {lean}`A` over a field exactly when
{lean}`A` has a nonzero eigenvector for {lean}`μ`. -/
theorem mem_spectrum_iff_exists_mulVec_eq_smul {A : Matrix n n K} {μ : K} :
    μ ∈ spectrum K A ↔ ∃ v : n → K, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [← spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum,
    Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  simp only [Module.End.mem_eigenspace_iff, mulVecLin_apply, and_comm]

/-- A scalar {lean}`μ` is a root of the minimal polynomial of a square matrix {lean}`A` over a field
exactly when it is an eigenvalue of {lean}`A.mulVecLin`. -/
theorem mem_roots_minpoly_iff_hasEigenvalue {A : Matrix n n K} {μ : K} :
    μ ∈ (minpoly K A).roots ↔ Module.End.HasEigenvalue A.mulVecLin μ := by
  rw [mem_roots (minpoly.ne_zero (Matrix.isIntegral A)), ← minpoly_mulVecLin,
    Module.End.hasEigenvalue_iff_isRoot]

/-- Over an algebraically closed field, if {lean}`P` preserves the eigenspace of {lean}`D` at an
eigenvalue {lean}`μ`, then that eigenspace contains an eigenvector of {lean}`P`. -/
theorem exists_common_eigenvector [IsAlgClosed K] {D P : Matrix n n K} {μ : K}
    (hμ : μ ∈ spectrum K D)
    (h : ∀ w, D *ᵥ w = μ • w → D *ᵥ (P *ᵥ w) = μ • (P *ᵥ w)) :
    ∃ w : n → K, w ≠ 0 ∧ D *ᵥ w = μ • w ∧ ∃ c : K, P *ᵥ w = c • w := by
  let W := Module.End.eigenspace D.mulVecLin μ
  have he (w : n → K) : w ∈ W ↔ D *ᵥ w = μ • w := by
    simp only [W, Module.End.mem_eigenspace_iff, mulVecLin_apply]
  have : Nontrivial W := by
    rw [Submodule.nontrivial_iff_ne_bot]
    rwa [← spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum,
      Module.End.hasEigenvalue_iff] at hμ
  -- The restriction of P acts on a nonzero finite-dimensional space.
  let L : Module.End K W :=
    P.mulVecLin.restrict fun w hw => (he _).mpr (h w ((he w).mp hw))
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue L
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  exact ⟨w, fun ew => hw.2 (Subtype.ext ew), (he w).mp w.property, c,
    congrArg Subtype.val hw.apply_eq_smul⟩

/-- If column {lean}`i` of a square matrix {lean}`A` over a nontrivial commutative ring vanishes off
the diagonal, the diagonal entry {lean}`A i i` lies in the spectrum of {lean}`A`:
{lean}`A i i • 1 - A` sends the {lean}`i`-th standard basis vector to zero, so it is not invertible.
-/
theorem diag_mem_spectrum_of_forall_ne_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {A : Matrix n n R} {i : n} (h : ∀ p, p ≠ i → A p i = 0) : A i i ∈ spectrum R A := by
  refine spectrum.mem_iff.mpr fun hu ↦ ?_
  have hv : (algebraMap R (Matrix n n R) (A i i) - A) *ᵥ Pi.single i 1 = 0 := by
    ext p
    simp only [mulVec_single_one, col_apply, Matrix.sub_apply, algebraMap_matrix_apply,
      Pi.zero_apply]
    by_cases hp : p = i
    · subst hp
      simp
    · simp [hp, h p hp]
  simpa using congrFun (mulVec_injective_of_isUnit hu (hv.trans (mulVec_zero _).symm)) i

/-- If $`A - \mu \cdot 1` is invertible, the eigenspace of the square matrix {lean}`A` at {lean}`μ`
is trivial. -/
theorem finrank_eigenspace_toLin'_eq_zero {A : Matrix n n K} {μ : K} (h : IsUnit (A - μ • 1)) :
    Module.finrank K (Module.End.eigenspace (toLin' A) μ) = 0 := by
  refine Submodule.finrank_eq_zero.2 ((Submodule.eq_bot_iff _).2 fun v hv ↦ ?_)
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', mulVecLin_apply] at hv
  refine mulVec_injective_iff_isUnit.2 h ?_
  rw [sub_mulVec, hv, smul_mulVec, one_mulVec, sub_self, mulVec_zero]

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over a domain, {lean}`μ` is a root of the characteristic polynomial of {lean}`A` exactly when
{lean}`A` has a nonzero eigenvector for {lean}`μ`. -/
theorem isRoot_charpoly_iff_exists_mulVec_eq_smul {A : Matrix n n R} {μ : R} :
    A.charpoly.IsRoot μ ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [Polynomial.IsRoot.def, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp [sub_mulVec, sub_eq_zero, eq_comm]

/-- Over a domain, {lean}`μ` is a root of the characteristic polynomial of {lean}`A` exactly when
{lean}`A` has a nonzero left eigenvector for {lean}`μ`. -/
theorem isRoot_charpoly_iff_exists_vecMul_eq_smul {A : Matrix n n R} {μ : R} :
    A.charpoly.IsRoot μ ↔ ∃ v ≠ 0, v ᵥ* A = μ • v := by
  rw [← charpoly_transpose, isRoot_charpoly_iff_exists_mulVec_eq_smul]
  simp only [mulVec_transpose]

end IsDomain

/-- Over a field only finitely many shifts of a square matrix are singular. -/
theorem eventually_isUnit_det_smul_one_sub (A : Matrix n n K) :
    ∀ᶠ s : K in Filter.cofinite, IsUnit (s • (1 : Matrix n n K) - A).det := by
  filter_upwards [A.finite_spectrum.compl_mem_cofinite] with s hs
  have h : s ∉ spectrum K A := hs
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at h
  exact (isUnit_iff_isUnit_det _).mp h

/-- *Left and right eigenvectors of a simple eigenvalue are not orthogonal.* If {lean}`μ` is a
simple eigenvalue of a square matrix {lean}`A` over a field, a root of multiplicity one of its
characteristic polynomial, then {lean}`w ⬝ᵥ x ≠ 0` for every nonzero right eigenvector {lean}`x`,
{lean}`A *ᵥ x = μ • x`, and every nonzero left eigenvector {lean}`w`, {lean}`w ᵥ* A = μ • w`.

See Saad, _Numerical Methods for Large Eigenvalue Problems_, 2nd ed., §3.3.1, where this is
recalled for complex matrices with $`w = y^H`. -/
theorem dotProduct_ne_zero_of_rootMultiplicity_eq_one {A : Matrix n n K} {μ : K}
    (hμ : A.charpoly.rootMultiplicity μ = 1) {x w : n → K} (hx : A *ᵥ x = μ • x) (hx0 : x ≠ 0)
    (hw : w ᵥ* A = μ • w) (hw0 : w ≠ 0) : w ⬝ᵥ x ≠ 0 := by
  -- For the dot product, `Aᵀ` is the adjoint of `A`, and `w` is an eigenvector of `Aᵀ`.
  have hadj : LinearMap.IsAdjointPair (dotProductBilin K K) (dotProductBilin K K) Aᵀ.mulVecLin
      A.mulVecLin := fun u v ↦ by
    simp [dotProduct_mulVec]
  refine hadj.apply_ne_zero_of_rootMultiplicity_eq_one separatingLeft_dotProductBilin
    (by rwa [charpoly_mulVecLin])
    (Module.End.eigenspace_le_maxGenEigenspace ?_) hw0
    (Module.End.eigenspace_le_maxGenEigenspace ?_) hx0
  · simpa [Module.End.mem_eigenspace_iff, mulVec_transpose] using hw
  · simpa [Module.End.mem_eigenspace_iff] using hx

/-- A scalar {lean}`r` lies in the spectrum of a square matrix {lean}`A` over a field {lean}`K`
exactly when its image lies in the spectrum of {lean}`A.map (algebraMap K L)` over a field extension
{lean}`L`: both say that {lean}`r` is a root of the characteristic polynomial of {lean}`A`. -/
theorem algebraMap_mem_spectrum_map_iff {L : Type*} [Field L] [Algebra K L] {A : Matrix n n K}
    {r : K} : algebraMap K L r ∈ spectrum L (A.map (algebraMap K L)) ↔ r ∈ spectrum K A := by
  rw [mem_spectrum_iff_exists_mulVec_eq_smul, mem_spectrum_iff_exists_mulVec_eq_smul,
    ← isRoot_charpoly_iff_exists_mulVec_eq_smul, ← isRoot_charpoly_iff_exists_mulVec_eq_smul,
    charpoly_map, Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.eval_map_apply,
    map_eq_zero]

section Conj

variable {R : Type*} [CommRing R]

/-- *Conjugate matrices have generalized eigenspaces of the same dimension*: {lean}`P` maps each
generalized eigenspace of {name}`X` onto the corresponding one of $`P X P^{-1}`. -/
theorem finrank_genEigenspace_toLin'_conj (P : GL n R) (X : Matrix n n R) (μ : R) (k : ℕ∞) :
    Module.finrank R (Module.End.genEigenspace
        (toLin' ((P : Matrix n n R) * X * ((P⁻¹ : GL n R) : Matrix n n R))) μ k) =
      Module.finrank R (Module.End.genEigenspace (toLin' X) μ k) := by
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv (GeneralLinearGroup.toLin P)
  -- `P` intertwines `X` with `P X P⁻¹`, so it carries each generalized eigenspace onto the other.
  have h := TauCeti.map_genEigenspace_eq_of_intertwine (e := e.toLinearMap) e.injective
    (f := toLin' X) (g := toLin' ((P : Matrix n n R) * X * ((P⁻¹ : GL n R) : Matrix n n R)))
    (fun x ↦ by simp [e, mulVec_mulVec, Matrix.mul_assoc]) μ k
  rw [LinearEquiv.range, top_inf_eq] at h
  rw [← h, LinearEquiv.finrank_map_eq]

end Conj

section Map

variable {A R : Type*} [CommRing A] [CommRing R] [IsDomain R] [Algebra A R] {M : Matrix n n A}
  {μ : R}

/-- An eigenvalue of the image of a matrix {lean}`M` over {lean}`A` in a domain {lean}`R` that is an
{lean}`A`-algebra is a root of the characteristic polynomial of {lean}`M`. -/
theorem aeval_charpoly_eq_zero_of_hasEigenvalue_map
    (hμ : Module.End.HasEigenvalue (M.map (algebraMap A R)).mulVecLin μ) :
    aeval μ M.charpoly = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin, charpoly_map] at hμ
  rwa [aeval_def, ← eval_map]

omit [DecidableEq n] in
/-- An eigenvalue of the image of a matrix {lean}`M` over {lean}`A` in a domain {lean}`R` that is an
{lean}`A`-algebra is integral over {lean}`A`: it is a root of the monic polynomial
{name}`Matrix.charpoly` of $`M`. -/
theorem isIntegral_of_hasEigenvalue_map
    (hμ : Module.End.HasEigenvalue (M.map (algebraMap A R)).mulVecLin μ) : IsIntegral A μ := by
  classical
  exact ⟨_, M.charpoly_monic, by
    rw [← aeval_def]; exact aeval_charpoly_eq_zero_of_hasEigenvalue_map hμ⟩

end Map

section GenEigenspace

open Module.End

variable {m R : Type*} [Fintype m] [CommSemiring R] [Algebra K R]

omit [DecidableEq n] in
/-- An intertwiner $`P \cdot A = B \cdot P` maps generalized {lean}`μ`-eigenvectors of {lean}`A` to
generalized {lean}`μ`-eigenvectors of {lean}`B`. -/
theorem mulVec_mem_maxGenEigenspace_of_mul_eq {A : Matrix n n K} {B : Matrix m m K}
    {P : Matrix m n K} (hP : P * A = B * P) {μ : K} {v : n → K}
    (hv : v ∈ maxGenEigenspace A.mulVecLin μ) :
    P *ᵥ v ∈ maxGenEigenspace B.mulVecLin μ :=
  mapsTo_genEigenspace_of_comp P.mulVecLin
    (LinearMap.ext fun x ↦ by simp only [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, hP])
    μ ⊤ hv

omit [Fintype m] [DecidableEq n] in
/-- If the generalized eigenspaces of {lean}`A : Matrix n n K` span $`n \to K`, two vectors over a
{lean}`K`-algebra {lean}`R` having the same dot product with the image of every generalized
eigenvector of {lean}`A` are equal. -/
theorem eq_of_dotProduct_comp_eq_of_iSup_maxGenEigenspace_eq_top
    {A : Matrix n n K} (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) {x y : n → R}
    (h : ∀ μ : K, ∀ v ∈ maxGenEigenspace A.mulVecLin μ,
      x ⬝ᵥ (algebraMap K R ∘ v) = y ⬝ᵥ (algebraMap K R ∘ v)) : x = y := by
  classical
  let lift := (Algebra.linearMap K R).compLeft n
  let f := (dotProductBilin R R x).restrictScalars K ∘ₗ lift
  let g := (dotProductBilin R R y).restrictScalars K ∘ₗ lift
  have heq : f = g := Submodule.hom_ext_of_iSup_eq_top hA h
  ext j
  have hj : x ⬝ᵥ (algebraMap K R ∘ Pi.single j (1 : K)) =
      y ⬝ᵥ (algebraMap K R ∘ Pi.single j (1 : K)) := LinearMap.congr_fun heq _
  have hsingle : algebraMap K R ∘ Pi.single j (1 : K) = Pi.single j (1 : R) := by
    ext k
    by_cases hk : k = j <;> simp [hk]
  simpa only [hsingle, dotProduct_single, mul_one] using hj

omit [Fintype m] [DecidableEq n] in
/-- If the generalized eigenspaces of {lean}`A : Matrix n n K` span $`n \to K`, two matrices over a
{lean}`K`-algebra {lean}`R` agreeing on the images of all generalized eigenvectors of {lean}`A` are
equal. -/
theorem eq_of_mulVec_comp_eq_of_iSup_maxGenEigenspace_eq_top
    {A : Matrix n n K} (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) {M N : Matrix m n R}
    (h : ∀ μ : K, ∀ v ∈ maxGenEigenspace A.mulVecLin μ,
      M *ᵥ (algebraMap K R ∘ v) = N *ᵥ (algebraMap K R ∘ v)) : M = N := by
  classical
  exact Matrix.ext fun i j ↦
    congrFun (eq_of_dotProduct_comp_eq_of_iSup_maxGenEigenspace_eq_top hA fun μ v hv ↦
      congrFun (h μ v hv) i) j

omit [DecidableEq n] in
/-- If the generalized eigenspaces of {lean}`A : Matrix m m K` and of {lean}`B : Matrix n n K` span,
two matrices over a {lean}`K`-algebra {lean}`R` agreeing on the tensor products of generalized
eigenvectors of {lean}`A` and {lean}`B` are equal. -/
theorem eq_of_mulVec_kronecker_eq_of_iSup_maxGenEigenspace_eq_top
    {p : Type*} {A : Matrix m m K} {B : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤)
    (hB : ⨆ ν, maxGenEigenspace B.mulVecLin ν = ⊤)
    {M N : Matrix p (m × n) R}
    (h : ∀ μ ν : K, ∀ v ∈ maxGenEigenspace A.mulVecLin μ, ∀ w ∈ maxGenEigenspace B.mulVecLin ν,
      M *ᵥ (fun q : m × n ↦ algebraMap K R (v q.1 * w q.2)) =
        N *ᵥ (fun q : m × n ↦ algebraMap K R (v q.1 * w q.2))) : M = N := by
  ext i ⟨a, b⟩
  have h1 (μ : K) (v : m → K) (hv : v ∈ maxGenEigenspace A.mulVecLin μ) :
      (fun b' ↦ ∑ a', M i (a', b') * algebraMap K R (v a')) =
        (fun b' ↦ ∑ a', N i (a', b') * algebraMap K R (v a')) := by
    refine eq_of_dotProduct_comp_eq_of_iSup_maxGenEigenspace_eq_top hB fun ν w hw ↦ ?_
    have hi := congrFun (h μ ν v hv w hw) i
    simpa [mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc,
      map_mul] using hi
  exact congrFun (eq_of_dotProduct_comp_eq_of_iSup_maxGenEigenspace_eq_top hA fun μ v hv ↦
    congrFun (h1 μ v hv) b) a

/-- An invertible matrix has trivial generalized zero eigenspace. -/
theorem eq_zero_of_mem_maxGenEigenspace_zero_of_isUnit {A : Matrix n n K}
    (hA : IsUnit A) {v : n → K} (hv : v ∈ maxGenEigenspace A.mulVecLin 0) : v = 0 := by
  rwa [maxGenEigenspace_zero_eq_bot_of_injective (Matrix.mulVec_injective_of_isUnit hA),
    Submodule.mem_bot] at hv

omit [Fintype m] in
/-- For an invertible matrix it suffices to test equality on the generalized eigenvectors
with unit eigenvalues, provided the generalized eigenspaces span. -/
theorem eq_of_mulVec_comp_eq_of_isUnit {A : Matrix n n K} (ha : IsUnit A)
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) {M N : Matrix m n R}
    (h : ∀ μ : Kˣ, ∀ v ∈ maxGenEigenspace A.mulVecLin (μ : K),
      M *ᵥ (algebraMap K R ∘ v) = N *ᵥ (algebraMap K R ∘ v)) : M = N := by
  refine eq_of_mulVec_comp_eq_of_iSup_maxGenEigenspace_eq_top hA fun μ v hv ↦ ?_
  by_cases hμ : μ = 0
  · subst hμ
    rw [eq_zero_of_mem_maxGenEigenspace_zero_of_isUnit ha hv]
    ext i
    simp [mulVec, dotProduct]
  exact h (Units.mk0 μ hμ) v hv

/-- Tensor products of generalized eigenvectors with unit eigenvalues test equality
when the two matrices are invertible and their generalized eigenspaces span. -/
theorem eq_of_mulVec_kronecker_eq_of_isUnit [DecidableEq m] {p : Type*}
    {A : Matrix m m K} {B : Matrix n n K} (ha : IsUnit A) (hb : IsUnit B)
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤)
    (hB : ⨆ ν, maxGenEigenspace B.mulVecLin ν = ⊤)
    {M N : Matrix p (m × n) R}
    (h : ∀ μ ν : Kˣ, ∀ v ∈ maxGenEigenspace A.mulVecLin (μ : K),
      ∀ w ∈ maxGenEigenspace B.mulVecLin (ν : K),
      M *ᵥ (fun q : m × n ↦ algebraMap K R (v q.1 * w q.2)) =
        N *ᵥ (fun q : m × n ↦ algebraMap K R (v q.1 * w q.2))) : M = N := by
  refine eq_of_mulVec_kronecker_eq_of_iSup_maxGenEigenspace_eq_top hA hB fun μ ν v hv w hw ↦ ?_
  by_cases hμ : μ = 0
  · subst hμ
    rw [eq_zero_of_mem_maxGenEigenspace_zero_of_isUnit ha hv]
    ext i
    simp [mulVec, dotProduct]
  by_cases hν : ν = 0
  · subst hν
    rw [eq_zero_of_mem_maxGenEigenspace_zero_of_isUnit hb hw]
    ext i
    simp [mulVec, dotProduct]
  exact h (Units.mk0 μ hμ) (Units.mk0 ν hν) v hv w hw

omit [DecidableEq n] in
/-- A generalized {lean}`μ`-eigenvector of {lean}`A` and a generalized {lean}`ν`-eigenvector of
$`A^T` are orthogonal for the dot product when $`\mu \ne \nu`. -/
theorem dotProduct_eq_zero_of_mem_maxGenEigenspace_transpose
    {A : Matrix n n K} {μ ν : K} (hμν : μ ≠ ν) {v w : n → K}
    (hv : v ∈ maxGenEigenspace A.mulVecLin μ) (hw : w ∈ maxGenEigenspace Aᵀ.mulVecLin ν) :
    v ⬝ᵥ w = 0 := by
  have hadj : LinearMap.IsAdjointPair (dotProductBilin K K) (dotProductBilin K K)
      A.mulVecLin Aᵀ.mulVecLin := fun u v ↦ by
    simp only [dotProductBilin_apply_apply, mulVecLin_apply, mulVec_transpose]
    rw [dotProduct_comm (A *ᵥ u), dotProduct_mulVec, dotProduct_comm (v ᵥ* A)]
  exact hadj.apply_eq_zero_of_mem_genEigenspace (sub_ne_zero.mpr hμν).isUnit hv hw

omit [Fintype m] [DecidableEq n] in
/-- The generalized eigenspaces of $`A^T` span if and only if those of {lean}`A` span. -/
theorem iSup_maxGenEigenspace_transpose_eq_top_iff {A : Matrix n n K} :
    (⨆ μ, maxGenEigenspace Aᵀ.mulVecLin μ = ⊤) ↔
      ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤ := by
  classical
  rw [iSup_maxGenEigenspace_eq_top_iff_splits_minpoly,
    iSup_maxGenEigenspace_eq_top_iff_splits_minpoly,
    minpoly_mulVecLin, minpoly_mulVecLin, minpoly_transpose]

omit [DecidableEq n] in
/-- If the generalized eigenspaces of {lean}`A` and {lean}`B` span, then those of
{lean}`fromBlocks A 0 0 B` span. -/
theorem iSup_maxGenEigenspace_fromBlocks_eq_top
    {A : Matrix m m K} {B : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤)
    (hB : ⨆ μ, maxGenEigenspace B.mulVecLin μ = ⊤) :
    ⨆ μ, maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin μ = ⊤ := by
  classical
  let e := LinearEquiv.sumArrowLequivProdArrow m n K K
  have he (x : m ⊕ n → K) :
      e ((fromBlocks A 0 0 B).mulVecLin x) = (A.mulVecLin.prodMap B.mulVecLin) (e x) := by
    have hfst : (e x).1 = x ∘ Sum.inl := funext (LinearEquiv.sumArrowLequivProdArrow_apply_fst x)
    have hsnd : (e x).2 = x ∘ Sum.inr := funext (LinearEquiv.sumArrowLequivProdArrow_apply_snd x)
    ext i <;> simp [hfst, hsnd, e, fromBlocks_mulVec]
  have hgen (μ : K) :
      maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin μ =
        (maxGenEigenspace (A.mulVecLin.prodMap B.mulVecLin) μ).map e.symm.toLinearMap := by
    rw [maxGenEigenspace, maxGenEigenspace,
      TauCeti.genEigenspace_eq_comap_of_intertwine e.injective he μ ⊤,
      Submodule.comap_equiv_eq_map_symm]
  simp_rw [hgen, ← Submodule.map_iSup, Module.End.iSup_maxGenEigenspace_prodMap, hA, hB,
    Submodule.prod_top, Submodule.map_top, LinearEquiv.range]

namespace GeneralLinearGroup

/-- A generalized {lean}`μ`-eigenvector of an invertible matrix {lean}`A` is a generalized
$`\mu^{-1}`-eigenvector of $`A^{-1}`. -/
theorem mem_maxGenEigenspace_inv_of_mem (A : GL n K) {μ : K} {v : n → K}
    (hv : v ∈ maxGenEigenspace (A : Matrix n n K).mulVecLin μ) :
    v ∈ maxGenEigenspace ((A⁻¹ : GL n K) : Matrix n n K).mulVecLin μ⁻¹ := by
  rw [← GeneralLinearGroup.coe_toLin A⁻¹, map_inv, maxGenEigenspace,
    LinearMap.GeneralLinearGroup.genEigenspace_inv]
  simpa [GeneralLinearGroup.coe_toLin] using hv

/-- If $`Q \cdot X = Y \cdot Q` for an invertible matrix {lean}`Q` and the generalized eigenspaces
of {name}`X` span, then those of {lean}`Y` span as well. -/
theorem iSup_maxGenEigenspace_eq_top_of_mul_eq (Q : GL n K) {X Y : Matrix n n K}
    (hXY : (Q : Matrix n n K) * X = Y * Q) (hX : ⨆ μ, maxGenEigenspace X.mulVecLin μ = ⊤) :
    ⨆ μ, maxGenEigenspace Y.mulVecLin μ = ⊤ := by
  have hsurj : Function.Surjective (Q : Matrix n n K).mulVecLin :=
    (GeneralLinearGroup.toLin Q).toLinearEquiv.surjective
  have hmap (μ : K) : (maxGenEigenspace X.mulVecLin μ).map (Q : Matrix n n K).mulVecLin =
      maxGenEigenspace Y.mulVecLin μ :=
    TauCeti.map_maxGenEigenspace_eq_of_intertwine hsurj
      (fun x ↦ by simp only [mulVecLin_apply, mulVec_mulVec, hXY]) hX μ
  simp_rw [← hmap, ← Submodule.map_iSup, hX, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hsurj

/-- If the generalized eigenspaces of {lean}`A : GL n K` span, then those of $`A^{-1}` span as well.
-/
theorem iSup_maxGenEigenspace_inv_eq_top (A : GL n K)
    (hA : ⨆ μ, maxGenEigenspace (A : Matrix n n K).mulVecLin μ = ⊤) :
    ⨆ μ, maxGenEigenspace ((A⁻¹ : GL n K) : Matrix n n K).mulVecLin μ = ⊤ := by
  simp_rw [← GeneralLinearGroup.coe_toLin A⁻¹, map_inv,
    LinearMap.GeneralLinearGroup.iSup_maxGenEigenspace_inv, GeneralLinearGroup.coe_toLin]
  exact hA

end GeneralLinearGroup

end GenEigenspace

end Matrix

namespace LinearMap

variable {n R M : Type*} [Fintype n] [DecidableEq n] [CommRing R] [AddCommGroup M] [Module R M]

/-- An endomorphism and its matrix in a basis have eigenspaces of the same dimension: the
coordinates of the basis intertwine the two. -/
theorem finrank_eigenspace_toLin'_toMatrix (b : Module.Basis n R M) (f : Module.End R M) (μ : R) :
    Module.finrank R (Module.End.eigenspace (Matrix.toLin' (LinearMap.toMatrix b b f)) μ) =
      Module.finrank R (Module.End.eigenspace f μ) := by
  rw [TauCeti.eigenspace_eq_comap_of_intertwine (e := b.equivFun)
    (g := Matrix.toLin' (LinearMap.toMatrix b b f)) (fun x ↦ by
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Module.Basis.equivFun_apply,
          Module.Basis.equivFun_apply,
        LinearMap.toMatrix_mulVec_repr]) μ,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

end LinearMap

namespace Module.Basis

variable {n R M : Type*} [Fintype n] [DecidableEq n] [CommRing R] [AddCommGroup M] [Module R M]

/-- The coordinates of a basis {lean}`b` carry the eigenspace of an endomorphism {lean}`f` at
{lean}`μ` onto the kernel of $`[f]_b - \mu \cdot 1`, the eigenvectors of the matrix of {lean}`f` in
{lean}`b`. -/
noncomputable def eigenspaceEquivKer (b : Basis n R M) (f : Module.End R M) (μ : R) :
    Module.End.eigenspace f μ ≃ₗ[R]
      LinearMap.ker (LinearMap.toMatrix b b f - μ • 1).mulVecLin :=
  b.equivFun.ofSubmodules _ _ <| by
    rw [TauCeti.eigenspace_eq_comap_of_intertwine (e := b.equivFun)
      (g := Matrix.toLin' (LinearMap.toMatrix b b f))
      (fun x ↦ by simp [LinearMap.toMatrix_mulVec_repr]) μ,
      Submodule.map_comap_eq_of_surjective b.equivFun.surjective]
    ext x
    simp [sub_eq_zero]

/-- {name}`Module.Basis.eigenspaceEquivKer` takes an eigenvector to its coordinates. -/
@[simp]
theorem coe_eigenspaceEquivKer_apply (b : Basis n R M) (f : Module.End R M) (μ : R)
    (v : Module.End.eigenspace f μ) : (b.eigenspaceEquivKer f μ v : n → R) = b.repr v :=
  (rfl)

/-- The inverse of {name}`Module.Basis.eigenspaceEquivKer` takes coordinates to the corresponding
linear combination of the basis vectors. -/
@[simp]
theorem coe_eigenspaceEquivKer_symm_apply (b : Basis n R M) (f : Module.End R M) (μ : R)
    (x : LinearMap.ker (LinearMap.toMatrix b b f - μ • 1).mulVecLin) :
    ((b.eigenspaceEquivKer f μ).symm x : M) = ∑ i, (x : n → R) i • b i :=
  b.equivFun_symm_apply x

end Module.Basis
