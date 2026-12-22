/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Invariants
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Restriction
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.ClassFunction
import TauCeti.RingTheory.MvPolynomial.Localization.AwayProdX.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Vieta
import TauCeti.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# Chevalley restriction for $`\operatorname{GL}_n` and the characteristic polynomial on
$`\operatorname{Conj}_{\operatorname{GL}_n}`

Let $`R` be an integral domain. A regular class function of $`\operatorname{GL}_n` over $`R` is
determined by its restriction to the diagonal torus
({forward}`TauCeti.GeneralLinear.eq_zero_of_mem_classFunctions_of_diagonalTorusCoordinateMap_eq_zero`),
so the Chevalley restriction map from the class functions to the Weyl-invariant functions on the
torus is injective
({forward}`TauCeti.GeneralLinear.classFunctionsRestrict_diagonalTorusCoordinateMap_injective`). The
proof evaluates a class function at the generic point of $`\operatorname{GL}_n`, with values in an
algebraic closure $`L` of the fraction field of $`O(\operatorname{GL}_n)`. The generic matrix has
nonzero discriminant, since it specializes to a diagonal matrix with distinct entries, so over $`L`
its characteristic polynomial is separable and the generic point is conjugate to a diagonal point
({forward}`TauCeti.GeneralLinear.exists_eq_mul_diagonalPoint_mul_inv_of_separable`). A class
function takes the same value at conjugate points, and the generic point determines the function.

From this the conjugation invariants of $`\operatorname{GL}_n` are computed, for $`n \ge 1`: the
coefficients $`c_0, \ldots, c_{n-1}` of the characteristic polynomial of the generic matrix, with
$`c_0 = (-1)^n \det` inverted, are algebraically independent over every commutative ring
({forward}`TauCeti.GeneralLinear.charpolyCoeffAlgHom_injective`) and, over a domain, generate the
invariants ({forward}`TauCeti.GeneralLinear.charpolyCoeffAlgHom_surjective`), so

$`O(\operatorname{GL}_n)^{\operatorname{GL}_n} \cong R[c_0^{\pm1}, c_1, \ldots, c_{n-1}]`

({forward}`TauCeti.GeneralLinear.charpolyCoeffAlgEquiv`), and the characteristic polynomial
$`\operatorname{Conj}_{\operatorname{GL}_n} \longrightarrow \mathbb{A}^{n-1} \times \mathbb{G}_m` is
an isomorphism of schemes ({forward}`TauCeti.GeneralLinear.isIso_charpolyQuotientMap`). Both halves
are read at the generic diagonal point, with values in $`R[t_1^{\pm1}, \ldots, t_n^{\pm1}]`: there
the characteristic polynomial coefficients become the coefficients of $`\prod_j (T - t_j)`, which
are algebraically independent; and the value of a class function, cleared of a power of
$`t_1 \cdots t_n`, is a symmetric polynomial, hence a polynomial in those coefficients
({name}`MvPolynomial.range_vietaAlgHom`).

## Main declarations

* {forward}`TauCeti.GeneralLinear.exists_eq_mul_diagonalPoint_mul_inv_of_separable`: a point with
  values in a field, whose characteristic polynomial splits and is separable, is conjugate to a
  diagonal point.
* {forward}`TauCeti.GeneralLinear.discr_genericMatrix_ne_zero`: over a domain, the generic matrix of
  $`\operatorname{GL}_n` has nonzero discriminant.
* {forward}`TauCeti.GeneralLinear.classFunctionsRestrict_diagonalTorusCoordinateMap_injective`: the
  Chevalley restriction map of $`\operatorname{GL}_n` over a domain is injective.
* {forward}`TauCeti.GeneralLinear.charpolyCoeffAlgEquiv`:
  $`R[c_0^{\pm1}, c_1, \ldots, c_{n-1}] \simeq O(\operatorname{GL}_n)^{\operatorname{GL}_n}`.
* {forward}`TauCeti.GeneralLinear.instIsNoetherianRingClassFunctions`: over a noetherian domain, the
  class functions of $`\operatorname{GL}_n` form a noetherian ring.
* {forward}`TauCeti.GeneralLinear.isIso_charpolyQuotientMap`:
  $`\operatorname{Conj}_{\operatorname{GL}_n} \cong \mathbb{A}^{n-1} \times \mathbb{G}_m`.
* {forward}`TauCeti.GeneralLinear.algHom_ext_conjugationInvariants`: over a domain, algebra maps out
  of the conjugation invariants are determined by their values on $`c_0, \ldots, c_{n-1}`.
* {forward}`TauCeti.GeneralLinear.comp_val_eq_iff_charpoly_eq`: on points with values in any algebra
  over a domain, the quotient map
  $`\chi : \operatorname{GL}_n \longrightarrow \operatorname{Conj}_{\operatorname{GL}_n}` is the
  characteristic polynomial: two points have the same image exactly when their matrices have the
  same characteristic polynomial, also stated for the invertible matrices as
  {forward (full := TauCeti.GeneralLinear.comp_val_eq_iff_charpoly_pointToGeneralLinear_eq)}`comp_val_eq_iff_charpoly_pointToGeneralLinear_eq`.

## References

* G. Böckle, M. Harris, C. Khare, J. A. Thorne, arXiv:1609.03491v2, §3.
* R. Steinberg, _Regular elements of semisimple algebraic groups_, Publ. Math. IHÉS *25* (1965),
  §6.
-/

public section

open WithConv Polynomial

namespace TauCeti.GeneralLinear

universe u

section Ring

variable {R : Type u} [CommRing R] {n : ℕ}

/-- At $`\operatorname{diagonalPoint}(t)`, the coefficients of the characteristic polynomial are
those of $`\prod_j (T - t_j)`. -/
theorem diagonalPoint_apply_coeff_charpoly {A : Type*} [CommRing A] [Algebra R A]
    (t : Fin n → Aˣ) (k : ℕ) :
    (diagonalPoint (R := R) t).ofConv ((genericMatrix R n).charpoly.coeff k) =
      (∏ j, (Polynomial.X - Polynomial.C (t j : A))).coeff k := by
  rw [ofConv_charpoly_coeff_genericMatrix, map_genericMatrix_diagonalPoint,
    Matrix.charpoly_diagonal]

/-- *A point of $`\operatorname{GL}_n` with split separable characteristic polynomial is conjugate
to a diagonal point.* -/
theorem exists_eq_mul_diagonalPoint_mul_inv_of_separable {L : Type*} [Field L] [Algebra R L]
    (x : WithConv (coordinateHopfAlgebra R n →ₐ[R] L))
    (hs : ((genericMatrix R n).map x.ofConv).charpoly.Splits)
    (hx : ((genericMatrix R n).map x.ofConv).charpoly.Separable) :
    ∃ (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] L)) (s : Fin n → Lˣ),
      x = g * diagonalPoint (R := R) s * g⁻¹ := by
  set M := (genericMatrix R n).map x.ofConv
  obtain ⟨P, d, hPd⟩ := M.exists_mul_eq_mul_diagonal_of_separable hs hx
  have hM : (pointsMulEquiv n x : Matrix (Fin n) (Fin n) L) = M := by
    rw [pointsMulEquiv_apply, ← toConv_ofConv x, ← map_genericMatrix_eq_coe_pointToGeneralLinear,
      ofConv_toConv]
  have hd := Matrix.isUnit_of_mul_eq_mul_diagonal (hM ▸ Units.isUnit _) hPd
  refine ⟨(pointsMulEquiv (R := R) (A := L) n).symm P, fun i ↦ (hd i).unit, ?_⟩
  apply (pointsMulEquiv (R := R) (A := L) n).injective
  rw [map_mul, map_mul, map_inv, pointsMulEquiv_diagonalPoint, MulEquiv.apply_symm_apply]
  apply Units.ext
  simp only [hM, Units.val_mul, Matrix.GeneralLinearGroup.coe_diagonal_apply, IsUnit.unit_spec]
  rw [← hPd, mul_assoc, Units.mul_inv, mul_one]

end Ring

section Domain

variable {R : Type u} [CommRing R] [IsDomain R] {n : ℕ}

/-- *The generic matrix of $`\operatorname{GL}_n` has nonzero discriminant*: it specializes to a
diagonal matrix with distinct entries over an algebraic closure of the fraction field of {lean}`R`.
-/
theorem discr_genericMatrix_ne_zero : (genericMatrix R n).discr ≠ 0 := by
  let L := AlgebraicClosure (FractionRing R)
  let e := Infinite.natEmbedding L
  have he (i : Fin n) : e (i + 1) - e 0 ≠ 0 := sub_ne_zero.2 (fun h ↦ by simpa using e.injective h)
  let t : Fin n → Lˣ := fun i ↦ Units.mk0 _ (he i)
  intro h0
  have h := congrArg (diagonalPoint (R := R) t).ofConv h0
  rw [map_zero, ← AlgHom.coe_toRingHom, ← Matrix.discr_map] at h
  refine (Matrix.discr_diagonal_ne_zero_iff (d := fun i ↦ (t i : L))).2 ?_ ?_
  · intro i j hij
    simp only [t, Units.val_mk0] at hij
    simpa [Fin.val_inj] using e.injective (sub_left_injective hij)
  · simpa [map_genericMatrix_diagonalPoint] using h

/-- A class function of $`\operatorname{GL}_n` over a domain vanishing at every diagonal point with
values in an algebraic closure of the fraction field of $`O(\operatorname{GL}_n)` vanishes. -/
private theorem eq_zero_of_forall_diagonalPoint {f : coordinateHopfAlgebra R n}
    (hf : f ∈ HopfAlgebra.classFunctions R (coordinateHopfAlgebra R n))
    (h : ∀ t : Fin n → (AlgebraicClosure (FractionRing (coordinateHopfAlgebra R n)))ˣ,
      (diagonalPoint (R := R) t).ofConv f = 0) : f = 0 := by
  let O := coordinateHopfAlgebra R n
  let L := AlgebraicClosure (FractionRing O)
  let x₀ : O →ₐ[R] L := IsScalarTower.toAlgHom R O L
  have hx₀ : Function.Injective x₀ := by
    simp only [x₀, IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_eq O (FractionRing O) L,
      RingHom.coe_comp]
    exact (algebraMap (FractionRing O) L).injective.comp (IsFractionRing.injective O _)
  -- The generic point `x₀` has separable characteristic polynomial, since the generic matrix has
  -- nonzero discriminant and `x₀` is injective.
  have hsep : ((genericMatrix R n).map x₀).charpoly.Separable := by
    have hdiscr := (map_ne_zero_iff _ hx₀).2 (discr_genericMatrix_ne_zero (R := R) (n := n))
    rw [← AlgHom.coe_toRingHom, ← Matrix.discr_map, Matrix.discr, AlgHom.coe_toRingHom] at hdiscr
    exact ((genericMatrix R n).map x₀).charpoly_monic.discr_ne_zero_iff.1 hdiscr
  obtain ⟨g, s, hconj⟩ :=
    exists_eq_mul_diagonalPoint_mul_inv_of_separable (toConv x₀) (IsAlgClosed.splits _) hsep
  have hval := HopfAlgebra.apply_mul_mul_inv_of_mem_classFunctions hf g (diagonalPoint s)
  rw [← hconj, ofConv_toConv, h s] at hval
  exact hx₀ (hval.trans (map_zero x₀).symm)

/-- *A class function of $`\operatorname{GL}_n` over a domain is determined by its restriction to
the diagonal torus*: if the restriction vanishes, so does the class function. -/
theorem eq_zero_of_mem_classFunctions_of_diagonalTorusCoordinateMap_eq_zero
    {f : coordinateHopfAlgebra R n}
    (hf : f ∈ HopfAlgebra.classFunctions R (coordinateHopfAlgebra R n))
    (h : (diagonalTorusCoordinateMap (R := R) (N := n)).hom f = 0) : f = 0 := by
  refine eq_zero_of_forall_diagonalPoint hf fun t ↦ ?_
  let L := AlgebraicClosure (FractionRing (coordinateHopfAlgebra R n))
  let t' := (SplitTorus.pointsMulEquiv (R := R) (A := L) (σ := ULift.{u} (Fin n))).symm
    fun i ↦ t i.down
  have ht : diagonalTorusPoints t' = diagonalPoint (R := R) t := by
    rw [diagonalTorusPoints_eq_diagonalPoint, MulEquiv.apply_symm_apply]
    congr 1
    funext i
    exact diagonalTorusCoordinates_apply _ i
  have h' := mapPointsFunctor_diagonalTorusCoordinateMap_app (R := R) (N := n)
    (CommAlgCat.of R L) t'
  rw [← ht, ← h', CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply, h, map_zero]

/-- *Chevalley restriction for $`\operatorname{GL}_n` over a domain is injective*: restriction from
the class functions of $`\operatorname{GL}_n` to the Weyl-invariant functions on the diagonal torus
is injective. -/
theorem classFunctionsRestrict_diagonalTorusCoordinateMap_injective :
    Function.Injective (BialgHom.classFunctionsRestrict
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom
      (diagonalTorusCoordinateMap_surjective R n)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  refine Subtype.ext (eq_zero_of_mem_classFunctions_of_diagonalTorusCoordinateMap_eq_zero
    f.property ?_)
  simpa using congrArg Subtype.val hf

end Domain

/-! ### The generic diagonal point -/

section GenericDiagonal

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The ring $`R[t_1^{\pm1}, \ldots, t_n^{\pm1}]`, the localization of the polynomial ring at
$`t_1 \cdots t_n`. -/
private abbrev DiagRing (R : Type u) [CommRing R] (n : ℕ) :=
  Localization.Away (∏ i : Fin n, MvPolynomial.X i : MvPolynomial (Fin n) R)

/-- The diagonal entries $`t_i` of the generic diagonal point. -/
private noncomputable def genericUnit (i : Fin n) : (DiagRing R n)ˣ :=
  (IsLocalization.Away.isUnit_of_dvd (S := DiagRing R n)
    (∏ i : Fin n, MvPolynomial.X i : MvPolynomial (Fin n) R)
    (Finset.dvd_prod_of_mem MvPolynomial.X (Finset.mem_univ i))).unit

/-- Specializing the generic diagonal entries to units {lean}`t` of {lean}`A`. -/
private noncomputable def specialize {A : Type*} [CommRing A] [Algebra R A] (t : Fin n → Aˣ) :
    DiagRing R n →ₐ[R] A :=
  IsLocalization.Away.liftAlgHom (∏ i : Fin n, MvPolynomial.X i)
    (f := MvPolynomial.aeval fun i ↦ (t i : A)) (by simp [map_prod])

@[simp]
private theorem specialize_algebraMap {A : Type*} [CommRing A] [Algebra R A] (t : Fin n → Aˣ)
    (p : MvPolynomial (Fin n) R) :
    specialize t (algebraMap (MvPolynomial (Fin n) R) (DiagRing R n) p) =
      MvPolynomial.aeval (fun i ↦ (t i : A)) p := by
  simp [specialize, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]

private theorem specialize_genericUnit {A : Type*} [CommRing A] [Algebra R A]
    (t : Fin n → Aˣ) (i : Fin n) :
    specialize t (genericUnit (R := R) i : DiagRing R n) = t i := by
  simp [genericUnit]

private theorem diagonalPoint_apply_eq_specialize {A : Type*} [CommRing A] [Algebra R A]
    (t : Fin n → Aˣ) (f : coordinateHopfAlgebra R n) :
    (diagonalPoint (R := R) t).ofConv f =
      specialize t ((diagonalPoint (R := R) (genericUnit (R := R) (n := n))).ofConv f) := by
  have h : diagonalPoint (R := R) t = AlgHom.mapValue (H := coordinateHopfAlgebra R n)
      (specialize t) (diagonalPoint (R := R) (genericUnit (R := R) (n := n))) := by
    rw [mapValue_diagonalPoint]
    congr 1
    funext i
    ext
    simp [specialize_genericUnit]
  rw [h, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]

private theorem genericDiagonal_coeff_charpoly (k : ℕ) :
    (diagonalPoint (R := R) (genericUnit (R := R) (n := n))).ofConv
        ((genericMatrix R n).charpoly.coeff k) =
      algebraMap (MvPolynomial (Fin n) R) (DiagRing R n)
        ((∏ j : Fin n,
          (Polynomial.X - Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin n) R))).coeff k) := by
  rw [diagonalPoint_apply_coeff_charpoly, ← Polynomial.coeff_map, Polynomial.map_prod]
  simp [genericUnit]

private theorem genericDiagonal_aeval (p : MvPolynomial (Fin n) R) :
    (diagonalPoint (R := R) (genericUnit (R := R) (n := n))).ofConv
        (MvPolynomial.aeval (fun i : Fin n ↦ (genericMatrix R n).charpoly.coeff i) p) =
      algebraMap (MvPolynomial (Fin n) R) (DiagRing R n)
        (MvPolynomial.vietaAlgHom R n p) := by
  have h : (diagonalPoint (R := R) (genericUnit (R := R) (n := n))).ofConv.comp
        (MvPolynomial.aeval fun i : Fin n ↦ (genericMatrix R n).charpoly.coeff i) =
      (IsScalarTower.toAlgHom R (MvPolynomial (Fin n) R) (DiagRing R n)).comp
        (MvPolynomial.vietaAlgHom R n) :=
    MvPolynomial.algHom_ext fun i ↦ by
      simpa using genericDiagonal_coeff_charpoly (R := R) (n := n) i
  exact AlgHom.congr_fun h p

private theorem specialize_algebraMap_rename (σ : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) R) :
    specialize (fun i ↦ genericUnit (R := R) (n := n) (σ i))
        (algebraMap (MvPolynomial (Fin n) R) (DiagRing R n) p) =
      algebraMap (MvPolynomial (Fin n) R) (DiagRing R n) (MvPolynomial.rename σ p) := by
  have h : MvPolynomial.aeval (fun i ↦ (genericUnit (R := R) (n := n) (σ i) : DiagRing R n)) =
      (IsScalarTower.toAlgHom R (MvPolynomial (Fin n) R) (DiagRing R n)).comp
        (MvPolynomial.rename σ) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [genericUnit]
  rw [specialize_algebraMap, h, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]

/-- At the generic diagonal point, {name}`charpolyCoeffAlgHom` reads a polynomial {lean}`p` in the
characteristic polynomial coefficients as {lean}`p` evaluated at the coefficients of
$`\prod_j (T - t_j)`.
-/
private theorem genericDiagonal_charpolyCoeffAlgHom_algebraMap [NeZero n]
    (p : MvPolynomial (Fin n) R) :
    (diagonalPoint (R := R) (genericUnit (R := R) (n := n))).ofConv
        (charpolyCoeffAlgHom R n (algebraMap (MvPolynomial (Fin n) R) _ p) :
          coordinateHopfAlgebra R n) =
      algebraMap (MvPolynomial (Fin n) R) (DiagRing R n) (MvPolynomial.vietaAlgHom R n p) := by
  rw [coe_charpolyCoeffAlgHom_algebraMap, genericDiagonal_aeval]

/-- The value of a class function at the generic diagonal point, cleared of denominators, is a
symmetric polynomial. -/
private theorem mem_symmetricSubalgebra_of_genericDiagonal {f : coordinateHopfAlgebra R n}
    (hf : f ∈ HopfAlgebra.classFunctions R (coordinateHopfAlgebra R n)) {m : ℕ}
    {p : MvPolynomial (Fin n) R}
    (hp : (diagonalPoint (R := R) (genericUnit (R := R) (n := n))).ofConv f *
        algebraMap (MvPolynomial (Fin n) R) (DiagRing R n) (∏ i : Fin n, MvPolynomial.X i) ^ m =
      algebraMap (MvPolynomial (Fin n) R) (DiagRing R n) p) :
    p ∈ MvPolynomial.symmetricSubalgebra (Fin n) R := by
  rw [MvPolynomial.mem_symmetricSubalgebra]
  intro σ
  have hprod : MvPolynomial.rename σ (∏ i : Fin n, MvPolynomial.X i : MvPolynomial (Fin n) R) =
      ∏ i, MvPolynomial.X i := by
    simp only [map_prod, MvPolynomial.rename_X]
    exact Equiv.prod_comp σ MvPolynomial.X
  have h := congrArg (specialize fun i ↦ genericUnit (R := R) (n := n) (σ i)) hp
  rw [map_mul, map_pow, specialize_algebraMap_rename, specialize_algebraMap_rename, hprod,
    ← diagonalPoint_apply_eq_specialize, diagonalPoint_apply_comp_perm_of_mem_classFunctions hf,
    hp] at h
  exact (MvPolynomial.algebraMap_injective_of_isLocalizationAway_prod_X (DiagRing R n)
    Finset.univ h).symm

/-! ### The conjugation invariants of $`\operatorname{GL}_n` -/

/-- *The characteristic polynomial coefficients are algebraically independent on
$`\operatorname{GL}_n`* over every commutative ring. -/
theorem charpolyCoeffAlgHom_injective [NeZero n] :
    Function.Injective (charpolyCoeffAlgHom R n) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨m, p, hp⟩ :=
    IsLocalization.Away.surj (MvPolynomial.X (0 : Fin n) : MvPolynomial (Fin n) R) q
  have h1 : charpolyCoeffAlgHom R n (algebraMap (MvPolynomial (Fin n) R) _ p) = 0 := by
    rw [← hp, map_mul, hq, zero_mul]
  have h2 := genericDiagonal_charpolyCoeffAlgHom_algebraMap (R := R) p
  rw [h1, ZeroMemClass.coe_zero, map_zero] at h2
  have hp0 : p = 0 := MvPolynomial.vietaAlgHom_injective R n
    (MvPolynomial.algebraMap_injective_of_isLocalizationAway_prod_X (DiagRing R n) Finset.univ
      (by rw [← h2, map_zero, map_zero]))
  rw [hp0, map_zero] at hp
  exact ((IsLocalization.Away.algebraMap_isUnit _).pow m).mul_left_eq_zero.1 hp

end GenericDiagonal

section Domain

variable {R : Type u} [CommRing R] [IsDomain R] {n : ℕ}

/-- *A class function of $`\operatorname{GL}_n` over a domain is determined by its value at the
generic diagonal point.* -/
private theorem eq_of_genericDiagonal {f g : coordinateHopfAlgebra R n}
    (hf : f ∈ HopfAlgebra.classFunctions R (coordinateHopfAlgebra R n))
    (hg : g ∈ HopfAlgebra.classFunctions R (coordinateHopfAlgebra R n))
    (h : (diagonalPoint (R := R) (genericUnit (R := R) (n := n))).ofConv f =
      (diagonalPoint (R := R) (genericUnit (R := R) (n := n))).ofConv g) : f = g := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_diagonalPoint (Subalgebra.sub_mem _ hf hg) fun t ↦ ?_
  rw [diagonalPoint_apply_eq_specialize, map_sub, h, sub_self, map_zero]

variable [NeZero n]

/-- *The characteristic polynomial coefficients generate the class functions of
$`\operatorname{GL}_n`.* -/
theorem charpolyCoeffAlgHom_surjective : Function.Surjective (charpolyCoeffAlgHom R n) := by
  rintro ⟨f, hf₀⟩
  have hf : f ∈ HopfAlgebra.classFunctions R (coordinateHopfAlgebra R n) :=
    HopfAlgebra.conjugationInvariants_eq_classFunctions R (coordinateHopfAlgebra R n) ▸ hf₀
  let δ := diagonalPoint (R := R) (genericUnit (R := R) (n := n))
  have hδ (q : MvPolynomial (Fin n) R) :
      δ.ofConv (charpolyCoeffAlgHom R n (algebraMap _ _ q) : coordinateHopfAlgebra R n) =
        algebraMap _ (DiagRing R n) (MvPolynomial.vietaAlgHom R n q) :=
    genericDiagonal_charpolyCoeffAlgHom_algebraMap q
  -- At the generic diagonal point, `f` is `p / (t₁ ⋯ tₙ)^m` with `p` a symmetric polynomial, so
  -- `p` is `vietaAlgHom Q` for a polynomial `Q` in the characteristic polynomial coefficients.
  obtain ⟨m, p, hp⟩ := IsLocalization.Away.surj
    (∏ i : Fin n, MvPolynomial.X i : MvPolynomial (Fin n) R) (δ.ofConv f)
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 <| MvPolynomial.range_vietaAlgHom R n ▸
    mem_symmetricSubalgebra_of_genericDiagonal hf hp
  -- Since `c₀ = (-1)ⁿ t₁ ⋯ tₙ` at the generic diagonal point, the preimage of `f` is
  -- `(-1)^(nm) Q / c₀^m`. Both it and `f` are class functions, so it suffices to compare their
  -- values at `δ`.
  refine ⟨algebraMap _ _ ((-1) ^ (n * m) * Q) *
      IsLocalization.Away.invSelf (MvPolynomial.X 0 : MvPolynomial (Fin n) R) ^ m,
    Subtype.ext (eq_of_genericDiagonal ?_ hf ?_)⟩
  · exact HopfAlgebra.conjugationInvariants_eq_classFunctions R (coordinateHopfAlgebra R n) ▸
      Subtype.property _
  set F := charpolyCoeffAlgHom R n (algebraMap _ _ ((-1) ^ (n * m) * Q) *
    IsLocalization.Away.invSelf (MvPolynomial.X 0 : MvPolynomial (Fin n) R) ^ m) with hF_def
  have hF : F * charpolyCoeffAlgHom R n
        (algebraMap _ _ (MvPolynomial.X 0 : MvPolynomial (Fin n) R)) ^ m =
      charpolyCoeffAlgHom R n (algebraMap _ _ ((-1) ^ (n * m) * Q)) := by
    rw [hF_def, ← map_pow, ← map_mul, mul_assoc, ← mul_pow,
      mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  have hx : MvPolynomial.vietaAlgHom R n (MvPolynomial.X 0) =
      (-1) ^ n * ∏ j : Fin n, MvPolynomial.X j := by
    rw [MvPolynomial.vietaAlgHom_X, Fin.val_zero, MvPolynomial.prod_X_sub_C_coeff_zero,
      Fintype.card_fin]
  -- Read `hF` at `δ`: `δ(F) · ((-1)ⁿ t₁ ⋯ tₙ)^m = (-1)^(nm) p`.
  have h1 := congrArg (fun y : HopfAlgebra.conjugationInvariants R (coordinateHopfAlgebra R n) ↦
    δ.ofConv (y : coordinateHopfAlgebra R n)) hF
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_neg, Subalgebra.coe_one,
    map_mul, map_pow, map_neg, map_one, hδ, hx, hQ] at h1
  -- Comparing with `hp`, `δ(F) - δ(f)` is killed by a unit.
  have key : (δ.ofConv F - δ.ofConv f) * ((-1) ^ (n * m) *
        algebraMap (MvPolynomial (Fin n) R) (DiagRing R n) (∏ i : Fin n, MvPolynomial.X i) ^ m) =
      0 := by
    linear_combination h1 - (-1) ^ (n * m) * hp
  have hu : IsUnit ((-1 : DiagRing R n) ^ (n * m) *
      algebraMap (MvPolynomial (Fin n) R) (DiagRing R n) (∏ i : Fin n, MvPolynomial.X i) ^ m) :=
    (isUnit_one.neg.pow _).mul ((IsLocalization.Away.algebraMap_isUnit _).pow m)
  exact sub_eq_zero.1 (hu.mul_left_eq_zero.1 key)

/-- *The conjugation invariants of $`\operatorname{GL}_n` over a domain are
$`R[c_0^{\pm1}, c_1, \ldots, c_{n-1}]`*: the polynomial ring in the coefficients
$`c_0, \ldots, c_{n-1}` of the characteristic polynomial with only the constant coefficient
$`c_0 = (-1)^n \det` inverted. -/
noncomputable def charpolyCoeffAlgEquiv :
    Localization.Away (MvPolynomial.X (0 : Fin n) : MvPolynomial (Fin n) R) ≃ₐ[R]
      HopfAlgebra.conjugationInvariants R (coordinateHopfAlgebra R n) :=
  AlgEquiv.ofBijective (charpolyCoeffAlgHom R n)
    ⟨charpolyCoeffAlgHom_injective, charpolyCoeffAlgHom_surjective⟩

/-- {name}`charpolyCoeffAlgEquiv` is {name}`charpolyCoeffAlgHom`. -/
@[simp]
theorem charpolyCoeffAlgEquiv_apply
    (x : Localization.Away (MvPolynomial.X (0 : Fin n) : MvPolynomial (Fin n) R)) :
    charpolyCoeffAlgEquiv x = charpolyCoeffAlgHom R n x :=
  AlgEquiv.ofBijective_apply _ _ x

open _root_.AlgebraicGeometry _root_.CategoryTheory in
/-- *$`\operatorname{Conj}_{\operatorname{GL}_n} \cong \mathbb{A}^{n-1} \times \mathbb{G}_m` over a
domain*: the characteristic polynomial on the conjugation quotient is an isomorphism of schemes. -/
instance isIso_charpolyQuotientMap : IsIso (charpolyQuotientMap R n) := by
  rw [charpolyQuotientMap_eq]
  have : IsIso (CommRingCat.ofHom (charpolyCoeffAlgHom R n).toRingHom) :=
    (RingEquiv.toCommRingCatIso (charpolyCoeffAlgEquiv (R := R) (n := n)).toRingEquiv).isIso_hom
  infer_instance

end Domain

section Noetherian

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] {n : ℕ}

/-- Over a noetherian domain, the class functions of $`\operatorname{GL}_n` form a noetherian ring:
for $`n \ge 1` they are the Laurent polynomial ring $`R[c_0^{\pm1}, c_1, \ldots, c_{n-1}]` in the
coefficients of the characteristic polynomial, and for $`n = 0` they are the scalars. -/
instance instIsNoetherianRingClassFunctions :
    IsNoetherianRing (HopfAlgebra.classFunctions R (coordinateHopfAlgebra R n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine isNoetherianRing_of_surjective R _ (algebraMap R _) fun f ↦ ?_
    obtain ⟨r, hr⟩ :=
      algebraMap_coordinateHopfAlgebra_zero_surjective R (f : coordinateHopfAlgebra R 0)
    exact ⟨r, Subtype.ext hr⟩
  · have : NeZero n := ⟨hn⟩
    exact isNoetherianRing_of_ringEquiv _ ((charpolyCoeffAlgEquiv (R := R) (n := n)).trans
      (Subalgebra.equivOfEq _ _
        (HopfAlgebra.conjugationInvariants_eq_classFunctions R _))).toRingEquiv

end Noetherian

/-! ### Points of $`\operatorname{Conj}_{\operatorname{GL}_n}` -/

section Points

variable {R : Type u} [CommRing R] {n : ℕ} {A : Type*} [CommRing A] [Algebra R A]

/-- Over a domain, two algebra maps out of the conjugation invariants of $`\operatorname{GL}_n`
agree as soon as they agree on the characteristic polynomial coefficients $`c_0, \ldots, c_{n-1}`,
which generate the invariants. -/
@[ext]
theorem algHom_ext_conjugationInvariants [IsDomain R]
    {φ ψ : HopfAlgebra.conjugationInvariants R (coordinateHopfAlgebra R n) →ₐ[R] A}
    (h : ∀ i : Fin n, φ (charpolyCoeffInvariant R n i) = ψ (charpolyCoeffInvariant R n i)) :
    φ = ψ := by
  rcases eq_zero_or_neZero n with rfl | _
  · ext f
    obtain ⟨r, hr⟩ :=
      algebraMap_coordinateHopfAlgebra_zero_surjective R (f : coordinateHopfAlgebra R 0)
    obtain rfl : f = algebraMap R _ r := Subtype.ext hr.symm
    rw [AlgHom.commutes, AlgHom.commutes]
  · refine (AlgHom.cancel_right (charpolyCoeffAlgHom_surjective (R := R) (n := n))).1 ?_
    ext i
    exact (congrArg φ (charpolyCoeffAlgHom_X R n i)).trans
      ((h i).trans (congrArg ψ (charpolyCoeffAlgHom_X R n i)).symm)

/-- *The quotient map
$`\chi : \operatorname{GL}_n \longrightarrow \operatorname{Conj}_{\operatorname{GL}_n}` on points is
the characteristic polynomial*, over a domain: two points of $`\operatorname{GL}_n` with values in
any {lean}`R`-algebra have the same image in $`\operatorname{Conj}_{\operatorname{GL}_n}`, that is,
agree on the conjugation invariants, exactly when their matrices have the same characteristic
polynomial. -/
theorem comp_val_eq_iff_charpoly_eq [IsDomain R]
    {x y : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)} :
    x.ofConv.comp (HopfAlgebra.conjugationInvariants R (coordinateHopfAlgebra R n)).val =
        y.ofConv.comp (HopfAlgebra.conjugationInvariants R (coordinateHopfAlgebra R n)).val ↔
      ((genericMatrix R n).map x.ofConv).charpoly =
        ((genericMatrix R n).map y.ofConv).charpoly :=
  ⟨charpoly_eq_of_comp_val_eq, fun h ↦ algHom_ext_conjugationInvariants fun i ↦ by simp [h]⟩

/-- {name}`TauCeti.GeneralLinear.comp_val_eq_iff_charpoly_eq` for the invertible matrices of the
points: two points of $`\operatorname{GL}_n` over a domain have the same image in
$`\operatorname{Conj}_{\operatorname{GL}_n}` exactly when their invertible matrices have the same
characteristic polynomial. -/
theorem comp_val_eq_iff_charpoly_pointToGeneralLinear_eq [IsDomain R]
    {x y : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)} :
    x.ofConv.comp (HopfAlgebra.conjugationInvariants R (coordinateHopfAlgebra R n)).val =
        y.ofConv.comp (HopfAlgebra.conjugationInvariants R (coordinateHopfAlgebra R n)).val ↔
      (pointToGeneralLinear n x : Matrix (Fin n) (Fin n) A).charpoly =
        (pointToGeneralLinear n y : Matrix (Fin n) (Fin n) A).charpoly := by
  rw [comp_val_eq_iff_charpoly_eq, map_genericMatrix_eq_coe_pointToGeneralLinear,
    map_genericMatrix_eq_coe_pointToGeneralLinear, toConv_ofConv, toConv_ofConv]

end Points

end TauCeti.GeneralLinear
