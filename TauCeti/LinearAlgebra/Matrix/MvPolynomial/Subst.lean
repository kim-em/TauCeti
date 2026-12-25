/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import scripts.DocRoles

set_option doc.verso true

/-!
# Substituting $`A \cdot X \cdot B` for the generic matrix

Let $`R` be a commutative semiring and $`m`, $`n` finite index types. For matrices
{forward_lean}`(A : Matrix m m R)` and {forward_lean}`(B : Matrix n n R)`, the substitution
$`f \mapsto f(A \cdot X \cdot B)` is an algebra endomorphism of the polynomial functions
$`\operatorname{MvPolynomial}(m \times n, R)` in the entries of an $`m \times n` matrix. It
preserves homogeneous components, and composing two substitutions multiplies the outer factors. For
a finite index type $`\iota` (the case $`m = n = \iota`),
$`\operatorname{GL}_{\iota}(R) \times \operatorname{GL}_{\iota}(R)` acts on
$`\operatorname{MvPolynomial}(\iota \times \iota, R)` by

$`((g_1, g_2) \cdot f)(X) = f(g_1^{-1} \cdot X \cdot g_2)`.

## Main definitions

* {forward}`Matrix.mvPolynomialSubst` $`A` $`B`: the algebra endomorphism
  $`f \mapsto f(A \cdot X \cdot B)` of $`\operatorname{MvPolynomial}(m \times n, R)`.
* {forward_lean}`TauCeti.mvPolynomialMatrixRep R ι`: the representation of
  $`\operatorname{GL} \iota R \times \operatorname{GL} \iota R` on
  $`\operatorname{MvPolynomial}(\iota \times \iota, R)` by
  $`(g_1, g_2) \cdot f = f(g_1^{-1} \cdot X \cdot g_2)`.

## Main results

* {forward}`Matrix.aeval_mvPolynomialSubst`: evaluating $`f(A \cdot X \cdot B)` at $`Z` evaluates
  $`f` at $`A \cdot Z \cdot B`.
* {forward}`Matrix.mvPolynomialSubst_comp_mvPolynomialSubst`: composition of substitutions.
* {forward}`MvPolynomial.IsHomogeneous.mvPolynomialSubst`: substitution preserves homogeneous
  components.
-/

public section

open MvPolynomial

namespace Matrix

variable {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]

/-- The substitution of $`A \cdot X \cdot B` for the generic matrix {name}`X`: the algebra
endomorphism of the polynomial functions in the entries of an $`m \times n` matrix sending $`f` to
$`X \mapsto f(A \cdot X \cdot B)`. -/
noncomputable def mvPolynomialSubst (A : Matrix m m R) (B : Matrix n n R) :
    MvPolynomial (m × n) R →ₐ[R] MvPolynomial (m × n) R :=
  aeval fun p ↦ (A.map C * mvPolynomialX m n R * B.map C : Matrix m n (MvPolynomial (m × n) R))
    p.1 p.2

/-- The defining formula of {name}`Matrix.mvPolynomialSubst`. -/
theorem mvPolynomialSubst_apply (A : Matrix m m R) (B : Matrix n n R) (f : MvPolynomial (m × n) R) :
    mvPolynomialSubst A B f = aeval (fun p ↦
      (A.map C * mvPolynomialX m n R * B.map C : Matrix m n (MvPolynomial (m × n) R)) p.1 p.2)
        f := (rfl)

/-- Substitution replaces the variable $`X(i, j)` by the $`(i, j)` entry of $`A \cdot X \cdot B`. -/
@[simp]
theorem mvPolynomialSubst_X (A : Matrix m m R) (B : Matrix n n R) (p : m × n) :
    mvPolynomialSubst A B (X p) =
      (A.map C * mvPolynomialX m n R * B.map C : Matrix m n (MvPolynomial (m × n) R)) p.1 p.2 :=
  aeval_X _ _

/-- Evaluating $`f(A \cdot X \cdot B)` at a matrix {lean}`Z` evaluates {lean}`f` at
$`A \cdot Z \cdot B`. -/
theorem aeval_mvPolynomialSubst {S : Type*} [CommSemiring S] [Algebra R S] (A : Matrix m m R)
    (B : Matrix n n R) (Z : Matrix m n S) (f : MvPolynomial (m × n) R) :
    aeval (fun p ↦ Z p.1 p.2) (mvPolynomialSubst A B f) =
      aeval (fun p ↦ (A.map (algebraMap R S) * Z * B.map (algebraMap R S)) p.1 p.2) f := by
  rw [mvPolynomialSubst_apply, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext p
  simp [Matrix.mul_apply, Finset.sum_mul]

/-- The entries of $`A \cdot X \cdot B` are linear forms. -/
theorem isHomogeneous_map_mul_mvPolynomialX_mul_map_apply (A : Matrix m m R) (B : Matrix n n R)
    (i : m) (j : n) :
    (A.map C * mvPolynomialX m n R * B.map C : Matrix m n (MvPolynomial (m × n) R)) i j
      |>.IsHomogeneous 1 := by
  simp only [Matrix.mul_apply, Matrix.map_apply, mvPolynomialX_apply]
  exact IsHomogeneous.sum _ _ _ fun k _ ↦ by
    simpa using (IsHomogeneous.sum _ _ _ fun l _ ↦
      (isHomogeneous_C_mul_X (A i l) (l, k))).mul (isHomogeneous_C _ (B k j))

/-- Substitution sends the generic matrix {name}`X` to $`A \cdot X \cdot B`. -/
@[simp]
theorem mvPolynomialX_map_mvPolynomialSubst (A : Matrix m m R) (B : Matrix n n R) :
    (mvPolynomialX m n R).map (mvPolynomialSubst A B) =
      A.map C * mvPolynomialX m n R * B.map C := by
  ext i j
  simp only [map_apply, mvPolynomialX_apply, mvPolynomialSubst_X]

/-- Substituting $`1 \cdot X \cdot 1` is the identity. -/
@[simp]
theorem mvPolynomialSubst_one_one [DecidableEq m] [DecidableEq n] :
    mvPolynomialSubst (1 : Matrix m m R) (1 : Matrix n n R) =
      AlgHom.id R (MvPolynomial (m × n) R) := by
  refine algHom_ext fun p ↦ ?_
  rw [mvPolynomialSubst_X, ← RingHom.mapMatrix_apply, map_one, ← RingHom.mapMatrix_apply, map_one,
    Matrix.one_mul, Matrix.mul_one]
  simp

/-- Applying {lean}`mvPolynomialSubst A B` entrywise fixes any constant matrix {lean}`M.map C`. -/
theorem map_map_C_mvPolynomialSubst {k l : Type*} (A : Matrix m m R) (B : Matrix n n R)
    (M : Matrix k l R) :
    (M.map (C (σ := m × n))).map (mvPolynomialSubst A B) = M.map C :=
  Matrix.ext fun _ _ ↦ by simp

/-- Substituting $`A' \cdot X \cdot B'` and then $`A \cdot X \cdot B` substitutes
$`A' \cdot A \cdot X \cdot B \cdot B'`. -/
theorem mvPolynomialSubst_comp_mvPolynomialSubst (A : Matrix m m R) (B : Matrix n n R)
    (A' : Matrix m m R) (B' : Matrix n n R) :
    (mvPolynomialSubst A B).comp (mvPolynomialSubst A' B') =
      mvPolynomialSubst (A' * A) (B * B') := by
  refine algHom_ext fun p ↦ ?_
  have hmat :
      (A'.map (C (σ := m × n)) * mvPolynomialX m n R * B'.map (C (σ := m × n))).map
          (mvPolynomialSubst A B) =
        (A' * A).map C * mvPolynomialX m n R * (B * B').map C := by
    rw [← AlgHom.coe_toRingHom, Matrix.map_mul, Matrix.map_mul, AlgHom.coe_toRingHom,
      map_map_C_mvPolynomialSubst, map_map_C_mvPolynomialSubst,
      mvPolynomialX_map_mvPolynomialSubst, Matrix.map_mul, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
  rw [AlgHom.comp_apply, mvPolynomialSubst_X, mvPolynomialSubst_X,
    ← Matrix.map_apply (f := mvPolynomialSubst A B), hmat]

end Matrix

namespace MvPolynomial.IsHomogeneous

open Matrix

variable {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]

/-- Substitution of $`A \cdot X \cdot B` for the generic matrix preserves homogeneous polynomials
and their degree. -/
theorem mvPolynomialSubst {f : MvPolynomial (m × n) R} {d : ℕ} (hf : f.IsHomogeneous d)
    (A : Matrix m m R) (B : Matrix n n R) : (mvPolynomialSubst A B f).IsHomogeneous d := by
  rw [mvPolynomialSubst_apply]
  simpa only [one_mul] using
    hf.aeval _ fun p ↦ isHomogeneous_map_mul_mvPolynomialX_mul_map_apply A B p.1 p.2

end MvPolynomial.IsHomogeneous

namespace TauCeti

open Matrix

variable (R ι : Type*) [CommSemiring R] [Fintype ι] [DecidableEq ι]

/-- The representation of {lean}`GL ι R × GL ι R` on the polynomial functions in the entries of an
$`\iota \times \iota` matrix by $`((g_1, g_2) \cdot f)(X) = f(g_1^{-1} \cdot X \cdot g_2)`. -/
noncomputable def mvPolynomialMatrixRep :
    Representation R (GL ι R × GL ι R) (MvPolynomial (ι × ι) R) where
  toFun g := (mvPolynomialSubst (g.1⁻¹ : GL ι R) (g.2 : Matrix ι ι R)).toLinearMap
  map_one' := LinearMap.ext fun f ↦ by simp
  map_mul' g h := LinearMap.ext fun f ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      ← AlgHom.comp_apply, mvPolynomialSubst_comp_mvPolynomialSubst]
    simp

variable {R ι}

/-- The defining formula of {name}`TauCeti.mvPolynomialMatrixRep`. -/
theorem mvPolynomialMatrixRep_apply (g : GL ι R × GL ι R) (f : MvPolynomial (ι × ι) R) :
    mvPolynomialMatrixRep R ι g f =
      mvPolynomialSubst (g.1⁻¹ : GL ι R) (g.2 : Matrix ι ι R) f := (rfl)

/-- The representation acts by algebra automorphisms. -/
@[simp]
theorem mvPolynomialMatrixRep_apply_mul (g : GL ι R × GL ι R) (f f' : MvPolynomial (ι × ι) R) :
    mvPolynomialMatrixRep R ι g (f * f') =
      mvPolynomialMatrixRep R ι g f * mvPolynomialMatrixRep R ι g f' := by
  simp only [mvPolynomialMatrixRep_apply, map_mul]

/-- Evaluating $`(g_1, g_2) \cdot f` at a matrix {lean}`Z` evaluates {lean}`f` at
$`g_1^{-1} \cdot Z \cdot g_2`. -/
theorem eval_mvPolynomialMatrixRep (g : GL ι R × GL ι R) (f : MvPolynomial (ι × ι) R)
    (Z : Matrix ι ι R) :
    eval (fun p ↦ Z p.1 p.2) (mvPolynomialMatrixRep R ι g f) =
      eval (fun p ↦ ((g.1⁻¹ : GL ι R) * Z * (g.2 : Matrix ι ι R) : Matrix ι ι R) p.1 p.2) f := by
  simpa [mvPolynomialMatrixRep_apply] using
    aeval_mvPolynomialSubst (S := R) (g.1⁻¹ : GL ι R) (g.2 : Matrix ι ι R) Z f

/-- The representation preserves homogeneous polynomials and their degree. -/
theorem isHomogeneous_mvPolynomialMatrixRep {f : MvPolynomial (ι × ι) R} {d : ℕ}
    (hf : f.IsHomogeneous d) (g : GL ι R × GL ι R) :
    (mvPolynomialMatrixRep R ι g f).IsHomogeneous d :=
  hf.mvPolynomialSubst _ _

end TauCeti
