/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial coordinates inside the general linear coordinate algebra

The inclusion of polynomial matrix coordinates in determinant-localized coordinates
preserves comultiplication and counit. It therefore restricts rational matrix-monoid
actions to rational general-linear actions, including over finite fields.

This bundles {name}`TauCeti.GeneralLinear.coordinateRingMap` using the matrix-multiplication
bialgebra of {name}`TauCeti.MatrixMonoid.coordinateBialgebra`. See J. A. Green,
_Polynomial Representations of GLₙ_, §1, for the coefficient-algebra viewpoint.

The comultiplication and the counit of the function of a polynomial $`p` are its values at a product
of two generic matrices and at the identity matrix
({forward}`TauCeti.GeneralLinear.map_comul_coordinateRingMap` and
{forward}`TauCeti.GeneralLinear.counit_coordinateHopfAlgebraAlgEquiv_coordinateRingMap`), the
restrictions of the matrix-monoid formulas {name}`TauCeti.MatrixMonoid.map_comul_apply` and
{name}`TauCeti.MatrixMonoid.counit_apply`. The image of the function of $`p` under an algebra map is
the value of $`p` at the image of the generic matrix
({forward}`TauCeti.GeneralLinear.aeval_map_genericMatrix`).

Conversely, every coordinate function on $`\operatorname{GL}_n` becomes polynomial after
multiplication by a power of the determinant
({forward}`TauCeti.GeneralLinear.exists_mul_det_genericMatrix_pow_eq`).

For this inclusion the bundled coordinate algebra of $`\operatorname{GL}_n` is an algebra over the
bundled polynomial coordinates ({forward}`TauCeti.GeneralLinear.polynomialCoordinateAlgebra`), and
it is their localization away from the determinant
({forward}`TauCeti.GeneralLinear.isLocalization_away_polynomialCoordinateAlgebra`).
-/

public section

open scoped TensorProduct

namespace TauCeti.GeneralLinear

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The determinant localization map is injective over every commutative ring,
including the zero ring and matrices of size zero. -/
theorem coordinateRingMap_injective : Function.Injective (coordinateRingMap R n) := by
  intro p q h
  apply IsLocalization.injective (CoordinateRing R n)
    (Submonoid.powers_le.mpr (Matrix.det_mvPolynomialX_mem_nonZeroDivisors
      (R := R) (n := Fin n)))
  simpa only [coordinateRingMap_apply] using h

/-- The determinant localization map transported across the bundled coordinate algebras. -/
private noncomputable def polynomialCoordinateAlgHom :
    MatrixMonoid.coordinateBialgebra R (Fin n) →ₐ[R] coordinateHopfAlgebra R n :=
  ((coordinateHopfAlgebraAlgEquiv R n).toAlgHom.comp (coordinateRingMap R n)).comp
    (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)).symm.toAlgHom

@[simp]
private theorem polynomialCoordinateAlgHom_apply (p : MatrixMonoid.CoordinateRing R (Fin n)) :
    polynomialCoordinateAlgHom R n (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n) p) =
      coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p) := by
  simp [polynomialCoordinateAlgHom]

/-- The tensor square of the transported map is the transported localization tensor square. -/
private theorem polynomialCoordinateAlgHom_tensorSquare :
    (Algebra.TensorProduct.map (polynomialCoordinateAlgHom R n)
      (polynomialCoordinateAlgHom R n)).comp
        (Algebra.TensorProduct.map (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)).toAlgHom
          (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)).toAlgHom) =
      (Algebra.TensorProduct.map (coordinateHopfAlgebraAlgEquiv R n).toAlgHom
        (coordinateHopfAlgebraAlgEquiv R n).toAlgHom).comp
          (Algebra.TensorProduct.map (coordinateRingMap R n) (coordinateRingMap R n)) := by
  ext p <;> simp

/-- Polynomial matrix coordinates included in the coordinate Hopf algebra of $`\operatorname{GL}_n`.
This is the coordinate morphism of the open inclusion
$`\operatorname{GL}_n \to \operatorname{Mat}_n`. -/
noncomputable def polynomialCoordinateBialgHom :
    MatrixMonoid.coordinateBialgebra R (Fin n) →ₐc[R] coordinateHopfAlgebra R n :=
  BialgHom.ofAlgHom (polynomialCoordinateAlgHom R n)
    (by
      apply (AlgHom.cancel_right
          (f := (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)).toAlgHom)
          (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)).surjective).mp
      ext p
      simp)
    (by
      apply (AlgHom.cancel_right
          (f := (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)).toAlgHom)
          (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)).surjective).mp
      apply AlgHom.ext
      intro p
      simpa [comul_coordinateRingMap] using
        DFunLike.congr_fun (polynomialCoordinateAlgHom_tensorSquare R n)
          (MatrixMonoid.comul R (Fin n) p))

/-- The polynomial coordinate inclusion is the determinant localization map under the
canonical coordinate-algebra identifications. -/
@[simp]
theorem polynomialCoordinateBialgHom_apply (p : MatrixMonoid.CoordinateRing R (Fin n)) :
    polynomialCoordinateBialgHom R n (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n) p) =
      coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p) := by
  simp [polynomialCoordinateBialgHom]

/-- Over every commutative ring, polynomial matrix coordinates inject into
determinant-localized coordinates. This includes size zero and the zero ring. -/
theorem polynomialCoordinateBialgHom_injective :
    Function.Injective (polynomialCoordinateBialgHom R n) := by
  intro x y h
  obtain ⟨p, rfl⟩ := (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)).surjective x
  obtain ⟨q, rfl⟩ := (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)).surjective y
  rw [polynomialCoordinateBialgHom_apply, polynomialCoordinateBialgHom_apply] at h
  exact congrArg (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n))
    (coordinateRingMap_injective R n ((coordinateHopfAlgebraAlgEquiv R n).injective h))

/-- The polynomial function of a polynomial {lean}`p` in the matrix coordinates is the value of
{lean}`p` at the generic matrix of $`\operatorname{GL}_n`. -/
theorem aeval_genericMatrix (p : MatrixMonoid.CoordinateRing R (Fin n)) :
    MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ genericMatrix R n ij.1 ij.2) p =
      coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p) := by
  have h : MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ genericMatrix R n ij.1 ij.2) =
      (coordinateHopfAlgebraAlgEquiv R n).toAlgHom.comp (coordinateRingMap R n) :=
    MvPolynomial.algHom_ext fun ij ↦ by simp [genericMatrix_apply]
  exact congr($h p)

/-- The image under an algebra map {lean}`f` of the polynomial function of a polynomial {lean}`p` in
the matrix coordinates is the value of {lean}`p` at the image of the generic matrix of
$`\operatorname{GL}_n` under {lean}`f`. -/
theorem aeval_map_genericMatrix {A : Type*} [CommSemiring A] [Algebra R A]
    (f : coordinateHopfAlgebra R n →ₐ[R] A) (p : MatrixMonoid.CoordinateRing R (Fin n)) :
    MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ (genericMatrix R n).map f ij.1 ij.2) p =
      f (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p)) := by
  rw [← aeval_genericMatrix, MvPolynomial.comp_aeval_apply]
  simp only [Matrix.map_apply]

/-- *The comultiplication of a polynomial function.* For algebra maps {lean}`f` and {lean}`g` out of
the coordinate algebra of $`\operatorname{GL}_n`, the image under $`f \otimes g` of the
comultiplication of the function of a polynomial {lean}`p` in the matrix coordinates is the value of
{lean}`p` at the product of the images of the generic matrix under {lean}`f` and {lean}`g`: on
points, $`(\Delta p)(x, y) = p(x y)`. -/
theorem map_comul_coordinateRingMap {A B : Type*} [CommSemiring A] [Algebra R A]
    [CommSemiring B] [Algebra R B] (f : coordinateHopfAlgebra R n →ₐ[R] A)
    (g : coordinateHopfAlgebra R n →ₐ[R] B) (p : MatrixMonoid.CoordinateRing R (Fin n)) :
    Algebra.TensorProduct.map f g (Coalgebra.comul (R := R)
        (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p))) =
      MvPolynomial.aeval (fun ij : Fin n × Fin n ↦
        (((genericMatrix R n).map f).map (Algebra.TensorProduct.includeLeft (R := R) (S := R)) *
          ((genericMatrix R n).map g).map (Algebra.TensorProduct.includeRight (R := R)) :
            Matrix (Fin n) (Fin n) (A ⊗[R] B)) ij.1 ij.2) p := by
  -- Restrict the matrix-monoid formula along the inclusion of the polynomial coordinates, which
  -- sends the matrix of variables to the generic matrix.
  have hf : (Matrix.mvPolynomialX (Fin n) (Fin n) R).map
      ((f.comp (coordinateHopfAlgebraAlgEquiv R n).toAlgHom).comp (coordinateRingMap R n)) =
        (genericMatrix R n).map f := by
    ext i j
    simp [Matrix.mvPolynomialX_apply]
  have hg : (Matrix.mvPolynomialX (Fin n) (Fin n) R).map
      ((g.comp (coordinateHopfAlgebraAlgEquiv R n).toAlgHom).comp (coordinateRingMap R n)) =
        (genericMatrix R n).map g := by
    ext i j
    simp [Matrix.mvPolynomialX_apply]
  rw [coordinateHopfAlgebra_comul_apply, comul_coordinateRingMap, ← AlgHom.comp_apply,
    ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
    MatrixMonoid.map_comul_apply, hf, hg]

/-- *The counit of a polynomial function.* The counit of the coordinate algebra of
$`\operatorname{GL}_n` sends the function of a polynomial {lean}`p` in the matrix coordinates to the
value of {lean}`p` at the identity matrix. -/
theorem counit_coordinateHopfAlgebraAlgEquiv_coordinateRingMap
    (p : MatrixMonoid.CoordinateRing R (Fin n)) :
    Coalgebra.counit (R := R) (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p)) =
      MvPolynomial.eval (fun ij : Fin n × Fin n ↦ (1 : Matrix (Fin n) (Fin n) R) ij.1 ij.2) p := by
  rw [coordinateHopfAlgebra_counit_apply, counit_coordinateRingMap, MatrixMonoid.counit_apply]

/-- The polynomial function of the determinant of the matrix of variables is the determinant of
the generic matrix of $`\operatorname{GL}_n`. -/
theorem coordinateRingMap_det_mvPolynomialX :
    coordinateHopfAlgebraAlgEquiv R n
        (coordinateRingMap R n (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))) =
      (genericMatrix R n).det := by
  have hgen : genericMatrix R n =
      ((coordinateHopfAlgebraAlgEquiv R n).toAlgHom.comp (coordinateRingMap R n)).mapMatrix
        (Matrix.mvPolynomialX (Fin n) (Fin n) R) := by
    ext i j
    simp [genericMatrix_apply]
  rw [hgen, ← AlgHom.map_det]
  rfl

/-- *Every coordinate function on $`\operatorname{GL}_n` is polynomial up to a power of the
determinant.* Multiplying an element of the coordinate Hopf algebra by a suitable power of the
generic determinant lands in the polynomial matrix coordinates. -/
theorem exists_mul_det_genericMatrix_pow_eq (f : coordinateHopfAlgebra R n) :
    ∃ (m : ℕ) (p : MatrixMonoid.CoordinateRing R (Fin n)),
      f * (genericMatrix R n).det ^ m =
        coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p) := by
  obtain ⟨m, p, hmp⟩ := IsLocalization.Away.surj
    (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))
    ((coordinateHopfAlgebraAlgEquiv R n).symm f)
  refine ⟨m, p, ?_⟩
  rw [← coordinateRingMap_det_mvPolynomialX]
  simpa using congr(coordinateHopfAlgebraAlgEquiv R n $hmp)

/-! ## The coordinate algebra of $`\operatorname{GL}_n` as an algebra over the polynomial
coordinates -/

/-- The algebra structure of the coordinate Hopf algebra of $`\operatorname{GL}_n` over the
coordinate bialgebra of the matrix monoid, given by the inclusion of polynomial coordinates. It is a
definition and not an instance: use it as a local instance where $`O(\operatorname{GL}_n)` is
studied as an $`O(\operatorname{Mat}_n)`-algebra. -/
@[implicit_reducible]
noncomputable def polynomialCoordinateAlgebra :
    Algebra (MatrixMonoid.coordinateBialgebra R (Fin n)) (coordinateHopfAlgebra R n) :=
  (polynomialCoordinateBialgHom R n : MatrixMonoid.coordinateBialgebra R (Fin n) →ₐ[R]
    coordinateHopfAlgebra R n).toRingHom.toAlgebra

attribute [local instance] polynomialCoordinateAlgebra

/-- The structure map of {name}`TauCeti.GeneralLinear.polynomialCoordinateAlgebra` is the inclusion
of polynomial coordinates. -/
@[simp]
theorem algebraMap_polynomialCoordinateAlgebra (a : MatrixMonoid.coordinateBialgebra R (Fin n)) :
    algebraMap (MatrixMonoid.coordinateBialgebra R (Fin n)) (coordinateHopfAlgebra R n) a =
      polynomialCoordinateBialgHom R n a :=
  (rfl)

/-- The structure maps of $`R \to O(\operatorname{Mat}_n) \to O(\operatorname{GL}_n)` are
compatible. -/
theorem isScalarTower_polynomialCoordinateAlgebra :
    IsScalarTower R (MatrixMonoid.coordinateBialgebra R (Fin n)) (coordinateHopfAlgebra R n) :=
  IsScalarTower.of_algHom (polynomialCoordinateBialgHom R n :
    MatrixMonoid.coordinateBialgebra R (Fin n) →ₐ[R] coordinateHopfAlgebra R n)

/-- *$`O(\operatorname{GL}_n)` is the localization of $`O(\operatorname{Mat}_n)` away from the
determinant*, for the bundled coordinate algebras and the inclusion of polynomial coordinates. -/
theorem isLocalization_away_polynomialCoordinateAlgebra :
    IsLocalization.Away
      (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)
        (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R)))
      (coordinateHopfAlgebra R n) := by
  refine (isLocalization_iff _ _).mpr ⟨?_, fun z ↦ ?_, fun {x y} h ↦ ⟨1, ?_⟩⟩
  · intro s
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp s.property
    rw [algebraMap_polynomialCoordinateAlgebra, ← hm, ← map_pow,
      polynomialCoordinateBialgHom_apply, coordinateRingMap_apply, map_pow]
    exact ((IsLocalization.Away.algebraMap_isUnit _).pow m).map (coordinateHopfAlgebraAlgEquiv R n)
  · obtain ⟨m, p, hp⟩ := IsLocalization.Away.surj
      (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))
      ((coordinateHopfAlgebraAlgEquiv R n).symm z)
    refine ⟨(MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n) p,
      ⟨_, pow_mem (Submonoid.mem_powers _) m⟩), ?_⟩
    simp only [algebraMap_polynomialCoordinateAlgebra]
    rw [← map_pow,
      polynomialCoordinateBialgHom_apply, polynomialCoordinateBialgHom_apply,
      coordinateRingMap_apply, coordinateRingMap_apply, ← hp, map_mul, AlgEquiv.apply_symm_apply,
      map_pow]
  · rw [algebraMap_polynomialCoordinateAlgebra, algebraMap_polynomialCoordinateAlgebra] at h
    rw [polynomialCoordinateBialgHom_injective R n h]

end TauCeti.GeneralLinear
