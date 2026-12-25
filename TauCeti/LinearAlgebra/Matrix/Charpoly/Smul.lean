/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.Polynomial.ScaleRoots
import TauCeti.RingTheory.PolynomialLaw.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic polynomial of a scalar multiple

Scaling a matrix or an endomorphism by $`c` scales the roots of its characteristic polynomial by
$`c`: $`\chi(c \cdot M) = \operatorname{scaleRoots}(\chi(M), c)` for every scalar $`c : R`.
Integrally, substituting $`c X` for $`X` in $`\chi(c M)` gives $`c^n \chi(M)`, since
$`c X - c M = c (X - M)`; for the general scalar-multiple identity without requiring $`c` to be a
unit, we deduce the coefficient formula directly from the determinant-law lemma
{name}`TauCeti.Determinant.coeff_charpoly_smul`, and when $`c` is a unit the integral identity also
yields $`\chi(c M) = c^n \chi(M)(c^{-1} X)`.

## Main results

* {forward}`Matrix.charpoly_smul_comp_C_mul_X`: $`\chi(c \cdot M)(c X) = c^n \chi(M)`.
* {forward}`Matrix.charpoly_smul_eq_scaleRoots`:
  $`\chi(c \cdot M) = \operatorname{scaleRoots}(\chi(M), c)` for every $`c : R`.
* {forward}`LinearMap.charpoly_smul_comp_C_mul_X`: the integral identity for an endomorphism of a
  finite free module, with $`n` its rank.
* {forward}`LinearMap.charpoly_smul_eq_scaleRoots`:
  $`\chi(c \cdot f) = \operatorname{scaleRoots}(\chi(f), c)` for every $`c : R`.
* {forward}`LinearMap.charpoly_units_smul`: for a unit $`c`,
  $`\chi(c \cdot f) = c^n \chi(f)(c^{-1} X)`.
-/

public section

open Polynomial

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- *Characteristic polynomial of a scalar multiple*, integrally: substituting $`c X` for {name}`X`
in $`\chi(c \cdot M)` gives $`c^n \cdot \chi(M)`. -/
theorem charpoly_smul_comp_C_mul_X (M : Matrix n n R) (c : R) :
    (c • M).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * M.charpoly := by
  have h : (compRingHom (C c * X)).mapMatrix (c • M).charmatrix = C c • M.charmatrix := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [charmatrix_apply_eq, mul_sub]
    · simp [charmatrix_apply_ne _ _ _ hij]
  rw [charpoly, charpoly, ← coe_compRingHom_apply, RingHom.map_det, h, det_smul, ← C_pow]

/-- *Characteristic polynomial of a scalar multiple* in terms of {name}`Polynomial.scaleRoots`:
{lean}`(c • M).charpoly = M.charpoly.scaleRoots c` for every scalar $`c : R`. -/
theorem charpoly_smul_eq_scaleRoots (M : Matrix n n R) (c : R) :
    (c • M).charpoly = M.charpoly.scaleRoots c := by
  nontriviality R
  ext j
  have h := TauCeti.Determinant.coeff_charpoly_smul
    (TauCeti.Determinant.algHomDet (AlgHom.id R (Matrix n n R))) c M j
  simp only [TauCeti.Determinant.charpoly_algHomDet, AlgHom.id_apply] at h
  rw [h, coeff_scaleRoots, charpoly_natDegree_eq_dim, mul_comm]

end Matrix

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- *Characteristic polynomial of a scalar multiple*, integrally: substituting $`c X` for {name}`X`
in $`\chi(c \cdot f)` gives $`c^n \cdot \chi(f)` for $`n` the rank. -/
theorem charpoly_smul_comp_C_mul_X (f : Module.End R M) (c : R) :
    (c • f).charpoly.comp (C c * X) = C (c ^ Module.finrank R M) * f.charpoly := by
  nontriviality R
  let b := Module.Free.chooseBasis R M
  rw [← charpoly_toMatrix (c • f) b, ← charpoly_toMatrix f b, map_smul,
    Matrix.charpoly_smul_comp_C_mul_X, Module.finrank_eq_card_chooseBasisIndex]

/-- *Characteristic polynomial of a scalar multiple* in terms of {name}`Polynomial.scaleRoots`:
{lean}`(c • f).charpoly = f.charpoly.scaleRoots c` for every scalar $`c : R`. -/
theorem charpoly_smul_eq_scaleRoots (f : Module.End R M) (c : R) :
    (c • f).charpoly = f.charpoly.scaleRoots c := by
  nontriviality R
  let b := Module.Free.chooseBasis R M
  rw [← charpoly_toMatrix (c • f) b, ← charpoly_toMatrix f b, map_smul,
    Matrix.charpoly_smul_eq_scaleRoots]

/-- *Characteristic polynomial of a scalar multiple* by a unit {lean}`c`:
$`\chi(c \cdot f) = c^n \chi(f)(c^{-1} X)`, so the roots are scaled by {lean}`c`. -/
theorem charpoly_units_smul (f : Module.End R M) (c : Rˣ) :
    ((c : R) • f).charpoly =
      C ((c : R) ^ Module.finrank R M) * f.charpoly.comp (C ((c⁻¹ : Rˣ) : R) * X) := by
  have h := congrArg (fun p : R[X] ↦ p.comp (C ((c⁻¹ : Rˣ) : R) * X))
    (charpoly_smul_comp_C_mul_X f c)
  simp only [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    ← mul_assoc, ← Polynomial.C_mul, Units.mul_inv, Polynomial.C_1, one_mul,
    Polynomial.comp_X] at h
  exact h

end LinearMap
