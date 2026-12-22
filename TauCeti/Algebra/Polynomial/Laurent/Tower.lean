/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import scripts.DocRoles

set_option doc.verso true

/-!
# The tower module $`R[U, U^{-1}] / U R[U]`

The tower $`T^+ = R[U, U^{-1}] / U \cdot R[U]` is the $`R[U]`-module with an $`R`-basis
$`1, U^{-1}, U^{-2}, \ldots`, on which $`U` acts by $`U \cdot U^{-d-1} = U^{-d}` and
$`U \cdot 1 = 0`. It is the coefficient module of $`HF^+`-type theories: every element is killed by
a power of $`U`. With $`U^{-d}` placed in degree $`2 d` it is the graded module $`T^+_0` of
Némethi's lattice cohomology (Némethi, §3.1.2), the target of its cochains.

Here $`U` is the polynomial variable $`X`, acting on the Laurent polynomials $`R[T;T^{-1}]` through
{name}`Polynomial.toLaurent`, and the tower is the quotient {forward}`TauCeti.TowerPlus` $`R` of
$`R[T;T^{-1}]` by the $`R[X]`-span of $`T(1)` ({forward}`TauCeti.towerPlusSubmodule`). A Laurent
polynomial lies in that span exactly when its coefficients in nonpositive degrees vanish
({forward}`TauCeti.mem_towerPlusSubmodule_iff`), so the coefficients of $`T(-d)` for
$`d : \mathbb{N}` descend to the tower ({forward}`TauCeti.TowerPlus.coeff`) and determine its
elements ({forward}`TauCeti.TowerPlus.ext`). The classes {forward}`TauCeti.TowerPlus.single` $`d`
$`a` of $`a T(-d)` are the elements $`a U^{-d}`, and multiplication by $`U` shifts the coefficients
down ({forward}`TauCeti.TowerPlus.coeff_X_smul`).

The homogeneous elements of degree $`n` ({forward}`TauCeti.TowerPlus.piece`) are the multiples of
$`U^{-d}` with $`2 d = n`; in particular the pieces of odd or negative degree are zero, and $`U`
lowers degrees by two ({forward}`TauCeti.TowerPlus.X_smul_mem_piece`).

The tower is the principal-part module $`R[T;T^{-1}] / R[X]` (used for $`HF^+` in
{module -checked}`TauCeti.LowDimTopology.Heegaard.Flavor.EpsilonTower`) shifted by one: multiplying
representatives by $`T(-1)` identifies the two ({forward}`TauCeti.TowerPlus.principalPartsEquiv`),
sending $`1` to the class of $`T(-1)`. The tower keeps Némethi's normalization, in which the
generator killed by $`U` is $`1 = U^0`, of degree $`0`.

## Main definitions

* {forward}`TauCeti.towerPlusSubmodule`: the submodule $`U \cdot R[U]` of $`R[U, U^{-1}]`.
* {forward}`TauCeti.TowerPlus`: the tower $`R[U, U^{-1}] / U \cdot R[U]`.
* {forward}`TauCeti.TowerPlus.single`: the element $`a U^{-d}`, linear in $`a`.
* {forward}`TauCeti.TowerPlus.coeff`: the coefficient of $`U^{-d}`.
* {forward}`TauCeti.TowerPlus.piece`: the homogeneous elements of degree $`n`, with $`U^{-d}` in
  degree $`2 d`.
* {forward}`TauCeti.TowerPlus.principalPartsEquiv`: the identification with the principal parts,
  multiplying representatives by $`T(-1)`.

## Main results

* {forward}`TauCeti.mem_towerPlusSubmodule_iff`: membership in $`U \cdot R[U]` by the nonpositive
  coefficients.
* {forward}`TauCeti.TowerPlus.ext`: elements with the same coefficients are equal.
* {forward}`TauCeti.TowerPlus.coeff_X_smul`: multiplication by $`U` shifts the coefficients.
* {forward}`TauCeti.TowerPlus.X_pow_smul_single_of_le` and
  {forward}`TauCeti.TowerPlus.X_pow_smul_single_of_lt`: $`U^j \cdot a U^{-d} = a U^{-(d-j)}` for
  $`j \le d`, and $`0` for $`j > d`.
* {forward}`TauCeti.TowerPlus.mem_piece_iff`: the homogeneous elements of degree $`2 d` are the
  $`a U^{-d}`.
* {forward}`TauCeti.TowerPlus.X_pow_smul_mem_piece`: $`U^j` lowers degrees by $`2 j`.

## References

* A. Némethi, _Lattice cohomology of normal surface singularities_, Publ. RIMS *44* (2008),
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), §3.1.2 (the graded modules $`T^+_0`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The submodule $`U \cdot R[U]` of the Laurent polynomials $`R[U, U^{-1}]`, as an $`R[U]`-module:
the $`R[X]`-span of $`T(1)`. -/
noncomputable def towerPlusSubmodule : Submodule R[X] R[T;T⁻¹] :=
  Submodule.span R[X] {T 1}

variable {R}

/-- A Laurent polynomial lies in $`U \cdot R[U]` exactly when its coefficients in nonpositive
degrees vanish. -/
theorem mem_towerPlusSubmodule_iff {f : R[T;T⁻¹]} :
    f ∈ towerPlusSubmodule R ↔ ∀ n : ℤ, n ≤ 0 → f.coeff n = 0 := by
  rw [towerPlusSubmodule, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨p, rfl⟩ n hn
    rw [smul_eq_toLaurent_mul, coeff_mul_T]
    exact coeff_toLaurent_eq_zero_of_neg p (by omega)
  · intro h
    obtain ⟨p, hp⟩ := (exists_toLaurent_eq_iff (p := f * T (-1))).mpr fun n hn => by
      rw [coeff_mul_T]
      exact h _ (by omega)
    refine ⟨p, ?_⟩
    rw [smul_eq_toLaurent_mul, hp, mul_assoc, ← T_add, neg_add_cancel, T_zero, mul_one]

variable (R) in
/-- The *tower* $`T^+ = R[U, U^{-1}] / U \cdot R[U]`, an $`R[U]`-module with {lean}`R`-basis
$`1, U^{-1}, U^{-2}, \ldots`, on which $`U` lowers the exponent by one and kills $`1`. -/
abbrev TowerPlus : Type _ :=
  R[T;T⁻¹] ⧸ towerPlusSubmodule R

namespace TowerPlus

/-- The positive powers of $`U` vanish in the tower. -/
theorem mk_T_of_pos {n : ℤ} (hn : 0 < n) :
    (Submodule.Quotient.mk (T n) : TowerPlus R) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, mem_towerPlusSubmodule_iff]
  intro m hm
  have h := coeff_C_mul_T (1 : R) n m
  rw [map_one, one_mul] at h
  rw [h, ite_eq_right_iff]
  omega

/-- Multiplication by $`U` on the tower is multiplication by $`T(1)` on representatives. -/
theorem X_smul_mk (f : R[T;T⁻¹]) :
    (X : R[X]) • (Submodule.Quotient.mk f : TowerPlus R) = Submodule.Quotient.mk (T 1 * f) := by
  rw [← Submodule.Quotient.mk_smul, X_smul_eq_T_one_mul]

/-- The coefficient of $`U^{-d}` of an element of the tower: the coefficient of $`T(-d)` of any
representative. -/
noncomputable def coeff (d : ℕ) : TowerPlus R →ₗ[R] R :=
  ((towerPlusSubmodule R).restrictScalars R).liftQ
      { toFun := fun f => f.coeff (-(d : ℤ))
        map_add' := fun f g => by simp
        map_smul' := fun a f => by simp }
      (fun f hf => mem_towerPlusSubmodule_iff.mp hf _ (by omega)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R (towerPlusSubmodule R)).symm.toLinearMap

/-- The coefficient of $`U^{-d}` of the class of a Laurent polynomial is its coefficient of
$`T(-d)`. -/
@[simp]
theorem coeff_mk (d : ℕ) (f : R[T;T⁻¹]) :
    coeff d (Submodule.Quotient.mk f : TowerPlus R) = f.coeff (-(d : ℤ)) := by
  simp only [coeff, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk]
  -- `simp` cannot use `Submodule.liftQ_apply` here: the class `mk f` is stated in the quotient by
  -- the `R[X]`-submodule, which only unifies with the restricted-scalars quotient up to defeq.
  exact Submodule.liftQ_apply _ _ f

/-- *Elements of the tower are determined by their coefficients.* -/
@[ext]
theorem ext {x y : TowerPlus R} (h : ∀ d : ℕ, coeff d x = coeff d y) : x = y := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Submodule.Quotient.eq, mem_towerPlusSubmodule_iff]
  intro n hn
  have := h n.natAbs
  simp only [coeff_mk] at this
  rw [AddMonoidAlgebra.coeff_sub_apply, show n = -(n.natAbs : ℤ) by omega, this, sub_self]

/-- *$`U` shifts the coefficients down*: the coefficient of $`U^{-d}` in $`U x` is the coefficient
of $`U^{-(d+1)}` in {lean}`x`. -/
@[simp]
theorem coeff_X_smul (d : ℕ) (x : TowerPlus R) :
    coeff d ((X : R[X]) • x) = coeff (d + 1) x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [X_smul_mk, coeff_mk, coeff_mk, T_mul, coeff_mul_T]
  congr 1
  push_cast
  ring

/-- $`U^j` shifts the coefficients down by {lean}`j`. -/
@[simp]
theorem coeff_X_pow_smul (j d : ℕ) (x : TowerPlus R) :
    coeff d ((X : R[X]) ^ j • x) = coeff (d + j) x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_smul, ih, coeff_X_smul, add_assoc]

/-- Scalars of {lean}`R` act on the tower through the constant polynomials. -/
theorem C_smul (a : R) (x : TowerPlus R) : (Polynomial.C a : R[X]) • x = a • x := by
  rw [← Polynomial.algebraMap_eq, algebraMap_smul]

/-- A sign $`(-1)^i` of $`R[X]` acts on the tower as the sign $`(-1)^i` of {lean}`R`. -/
theorem neg_one_pow_smul (i : ℕ) (x : TowerPlus R) :
    (-1 : R[X]) ^ i • x = (-1 : R) ^ i • x := by
  rw [show (-1 : R[X]) ^ i = Polynomial.C ((-1 : R) ^ i) by simp, C_smul]

/-- The coefficients of $`(-1)^i x` are those of {lean}`x` times $`(-1)^i`. -/
theorem coeff_neg_one_pow_smul (d i : ℕ) (x : TowerPlus R) :
    coeff d ((-1 : R[X]) ^ i • x) = (-1 : R) ^ i * coeff d x := by
  rw [neg_one_pow_smul, map_smul, smul_eq_mul]

/-- The element $`a U^{-d}` of the tower, as an {lean}`R`-linear function of $`a`. -/
noncomputable def single (d : ℕ) : R →ₗ[R] TowerPlus R where
  toFun a := Submodule.Quotient.mk (LaurentPolynomial.C a * T (-(d : ℤ)))
  map_add' a b := by rw [map_add, add_mul, Submodule.Quotient.mk_add]
  map_smul' a b := ext fun e => by
    simp only [RingHom.id_apply, map_smul, coeff_mk, coeff_C_mul_T, smul_eq_mul]
    split_ifs <;> simp

/-- $`a U^{-d}` is the class of $`a T(-d)`. -/
theorem single_apply (d : ℕ) (a : R) :
    single d a = Submodule.Quotient.mk (LaurentPolynomial.C a * T (-(d : ℤ))) :=
  (rfl)

/-- The coefficients of $`a U^{-d}`. -/
theorem coeff_single (d e : ℕ) (a : R) :
    coeff e (single d a) = if d = e then a else 0 := by
  rw [single_apply, coeff_mk, coeff_C_mul_T]
  simp only [neg_inj, Nat.cast_inj]

@[simp]
theorem coeff_single_self (d : ℕ) (a : R) : coeff d (single d a) = a := by
  simp [coeff_single]

theorem coeff_single_of_ne {d e : ℕ} (h : d ≠ e) (a : R) : coeff e (single d a) = 0 := by
  simp [coeff_single, h]

/-- The map $`a \mapsto a U^{-d}` is injective. -/
theorem single_injective (d : ℕ) : Function.Injective (single (R := R) d) := fun a b h => by
  simpa using congrArg (coeff d) h

@[simp]
theorem single_eq_zero_iff {d : ℕ} {a : R} : single d a = 0 ↔ a = 0 :=
  (injective_iff_map_eq_zero' _).mp (single_injective d) a

/-- *$`U^j \cdot a U^{-d} = a U^{-(d-j)}`* for $`j \le d`. -/
theorem X_pow_smul_single_of_le {j d : ℕ} (h : j ≤ d) (a : R) :
    (X : R[X]) ^ j • single d a = single (d - j) a :=
  ext fun e => by
    rw [coeff_X_pow_smul, coeff_single, coeff_single]
    exact if_congr (by omega) rfl rfl

/-- $`U^j` kills $`a U^{-d}` when $`j > d`. -/
theorem X_pow_smul_single_of_lt {j d : ℕ} (h : d < j) (a : R) :
    (X : R[X]) ^ j • single d a = 0 :=
  ext fun e => by
    rw [coeff_X_pow_smul, coeff_single, map_zero, ite_eq_right_iff]
    omega

/-! ### The grading -/

/-- The homogeneous elements of degree {lean}`n` of the tower, with $`U^{-d}` in degree $`2 d`: the
elements whose coefficients of $`U^{-d}` vanish unless $`2 d = n`. The pieces of odd or negative
degree are zero. -/
def piece (n : ℤ) : Submodule R (TowerPlus R) where
  carrier := {x | ∀ d : ℕ, 2 * (d : ℤ) ≠ n → coeff d x = 0}
  add_mem' hx hy d hd := by rw [map_add, hx d hd, hy d hd, add_zero]
  zero_mem' d _ := map_zero _
  smul_mem' a x hx d hd := by rw [map_smul, hx d hd, smul_zero]

theorem mem_piece_iff_coeff_eq_zero {n : ℤ} {x : TowerPlus R} :
    x ∈ piece n ↔ ∀ d : ℕ, 2 * (d : ℤ) ≠ n → coeff d x = 0 :=
  Iff.rfl

/-- *The homogeneous elements of degree $`2 d` are the multiples $`a U^{-d}`.* -/
theorem mem_piece_iff {d : ℕ} {x : TowerPlus R} : x ∈ piece (2 * d) ↔ x = single d (coeff d x) := by
  refine ⟨fun hx => ext fun e => ?_, fun hx e he => ?_⟩
  · rw [coeff_single]
    split_ifs with h
    · rw [h]
    · exact hx e (by omega)
  · rw [hx, coeff_single_of_ne (by omega)]

theorem single_mem_piece (d : ℕ) (a : R) : single d a ∈ piece (2 * d) :=
  fun e he => coeff_single_of_ne (by omega) a

/-- An element of a piece of degree not of the form $`2 d` with $`d : \mathbb{N}` vanishes. -/
theorem eq_zero_of_mem_piece {n : ℤ} (hn : ∀ d : ℕ, 2 * (d : ℤ) ≠ n) {x : TowerPlus R}
    (hx : x ∈ piece n) : x = 0 :=
  ext fun d => by rw [hx d (hn d), map_zero]

/-- *$`U^j` lowers degrees by $`2 j`.* -/
theorem X_pow_smul_mem_piece {n : ℤ} {x : TowerPlus R} (hx : x ∈ piece n) (j : ℕ) :
    (X : R[X]) ^ j • x ∈ piece (n - 2 * j) := fun d hd => by
  rw [coeff_X_pow_smul]
  exact hx _ (by push_cast; omega)

/-- $`U` lowers degrees by two. -/
theorem X_smul_mem_piece {n : ℤ} {x : TowerPlus R} (hx : x ∈ piece n) :
    (X : R[X]) • x ∈ piece (n - 2) := by
  simpa using X_pow_smul_mem_piece hx 1

/-- A sign $`(-1)^i` of $`R[X]` preserves the homogeneous pieces. -/
theorem neg_one_pow_smul_mem_piece {n : ℤ} {x : TowerPlus R} (hx : x ∈ piece n) (i : ℕ) :
    (-1 : R[X]) ^ i • x ∈ piece n := by
  rw [neg_one_pow_smul]
  exact Submodule.smul_mem _ _ hx

/-! ### Comparison with the principal parts -/

-- A Laurent polynomial is a polynomial exactly when its product with `T 1` lies in `U · R[U]`.
private theorem T_one_mul_mem_towerPlusSubmodule_iff {g : R[T;T⁻¹]} :
    T 1 * g ∈ towerPlusSubmodule R ↔ g ∈ LinearMap.range (Algebra.linearMap R[X] R[T;T⁻¹]) := by
  simp only [mem_towerPlusSubmodule_iff, LinearMap.mem_range, coe_algebraLinearMap_eq_toLaurent,
    exists_toLaurent_eq_iff, T_mul, coeff_mul_T]
  exact ⟨fun h n hn => by simpa using h (n + 1) (by omega), fun h n hn => h _ (by omega)⟩

-- Multiplication by `T (-1)` carries `U · R[U]` onto the polynomials.
private theorem map_mulLeftLinearEquiv_towerPlusSubmodule :
    (towerPlusSubmodule R).map
        ((genericUnit R)⁻¹.mulLeftLinearEquiv R[X] R[T;T⁻¹]).toLinearMap =
      LinearMap.range (Algebra.linearMap R[X] R[T;T⁻¹]) := by
  ext g
  rw [Submodule.mem_map_equiv, Units.symm_mulLeftLinearEquiv_apply, inv_inv, genericUnit_val]
  exact T_one_mul_mem_towerPlusSubmodule_iff

/-- *The tower is the principal-part module shifted by one.* Multiplying representatives by $`T(-1)`
identifies the tower $`R[T;T^{-1}] / U \cdot R[U]` with the principal parts $`R[T;T^{-1}] / R[X]`,
sending $`1` to the class of $`T(-1)`; the inverse multiplies representatives by $`T(1)`. -/
noncomputable def principalPartsEquiv :
    TowerPlus R ≃ₗ[R[X]] R[T;T⁻¹] ⧸ LinearMap.range (Algebra.linearMap R[X] R[T;T⁻¹]) :=
  Submodule.Quotient.equiv _ _ ((genericUnit R)⁻¹.mulLeftLinearEquiv R[X] R[T;T⁻¹])
    map_mulLeftLinearEquiv_towerPlusSubmodule

/-- The identification with the principal parts multiplies representatives by $`T(-1)`. -/
@[simp]
theorem principalPartsEquiv_mk (f : R[T;T⁻¹]) :
    principalPartsEquiv (Submodule.Quotient.mk f : TowerPlus R) =
      Submodule.Quotient.mk (T (-1) * f) := by
  simp only [principalPartsEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    LinearEquiv.coe_toLinearMap, Units.mulLeftLinearEquiv_apply, genericUnit_inv]

/-- The inverse of the identification with the principal parts multiplies representatives by
$`T(1)`. -/
@[simp]
theorem principalPartsEquiv_symm_mk (f : R[T;T⁻¹]) :
    principalPartsEquiv.symm
        (Submodule.Quotient.mk f : R[T;T⁻¹] ⧸ LinearMap.range (Algebra.linearMap R[X] R[T;T⁻¹])) =
      (Submodule.Quotient.mk (T 1 * f) : TowerPlus R) := by
  rw [LinearEquiv.symm_apply_eq, principalPartsEquiv_mk, ← mul_assoc, ← T_add, neg_add_cancel,
    T_zero, one_mul]

end TowerPlus

end TauCeti
