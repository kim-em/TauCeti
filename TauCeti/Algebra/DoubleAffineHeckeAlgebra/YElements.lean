/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DoubleAffineHeckeAlgebra.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.ExtendedAffine
import TauCeti.Algebra.BigOperators.Group.List
import scripts.DocRoles

set_option doc.verso true

/-!
# The commuting {forward (full := TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y)}`Y`-elements of the
type-A double affine Hecke algebra

Let $`d` be a family of units $`X 0, \ldots, X n`, $`T 0, \ldots, T (n - 1)` and $`\pi` of a
$`k`-algebra $`A` satisfying the relations of the cyclic presentation of the double affine Hecke
algebra of $`\operatorname{GL} (n + 1)` ({name}`TauCeti.DoubleAffineHeckeAlgebra.CyclicData`). With
$`\omega = \pi^{-1}`, the normalized
{forward (full := TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y)}`Y`-elements of $`d` are
$`Y i = t^{i - n} T i \cdots T (n - 1) \omega (T 0)^{-1} \cdots (T (i - 1))^{-1}` for
$`0 \le i \le n`.

The units $`T` and $`\pi` satisfy the relations of the extended affine braid group of
$`\operatorname{GL} (n + 1)`, so they form a {name}`TauCeti.CyclicBraidData` in the group $`A^x`,
and $`Y i` is $`t^{i - n}` times its element {name}`TauCeti.CyclicBraidData.Y`. The cross relation,
the distant commutations and the pairwise commutation of the $`Y i` follow from those of the
extended affine braid group. They use neither the quadratic relations nor any relation involving the
$`X`'s. For $`n = 0` there is a single element $`Y 0 = \omega`.

## Main definitions

* {forward}`TauCeti.DoubleAffineHeckeAlgebra.CyclicData.toCyclicBraidData`: the images $`T` and
  $`\pi` of the extended affine braid generators in $`A^x`.
* {forward}`TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y`: the normalized
  {forward (full := TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y)}`Y`-elements.

## Main results

* {forward}`TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_eq_algebraMap_mul_prod_mul_inv_mul_prod`:
  $`Y i` through ordered products of units.
* {forward}`TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_eq_algebraMap_mul`: $`Y i` is $`t^{i - n}`
  times the Cherednik element of these data, coerced from $`A^x` to $`A`.
* {forward}`TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_zero`,
  {forward}`TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_last`: the two ends,
  $`Y 0 = t^{-n} T 0 \cdots T (n - 1) \pi^{-1}` and
  $`Y n = \pi^{-1} (T 0)^{-1} \cdots (T (n - 1))^{-1}`.
* {forward}`TauCeti.DoubleAffineHeckeAlgebra.CyclicData.isUnit_Y`: the
  {forward (full := TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y)}`Y`-elements are invertible.
* {forward}`TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_cross`:
  $`(T i)^{-1} Y i (T i)^{-1} = t^{-1} Y (i + 1)`.
* {forward}`TauCeti.DoubleAffineHeckeAlgebra.CyclicData.commute_T_Y`: $`T j` commutes with $`Y i`
  unless $`j + 1 = i` or $`j = i`.
* {forward}`TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_commute`: the
  {forward (full := TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y)}`Y`-elements pairwise commute.
* {forward}`TauCeti.DoubleAffineHeckeAlgebra.lift_Y`: the universal property
  {forward}`TauCeti.DoubleAffineHeckeAlgebra.lift` applied to $`d` maps the
  {forward (full := TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y)}`Y`-elements of the generators to
  those of $`d`.

## References

* I. G. Macdonald, _Affine Hecke algebras and orthogonal polynomials_, Cambridge Tracts in
  Mathematics 157, Cambridge University Press, 2003, §§3.4–3.5, §§4.6–4.7.
-/

public section

noncomputable section

namespace TauCeti.DoubleAffineHeckeAlgebra.CyclicData

variable {k A : Type*} [CommRing k] [Semiring A] [Algebra k A] {q t : kˣ} {n : ℕ}

/-- The normalized {name}`Y`-element
$`Y i = t^{i - n} T i \cdots T (n - 1) \pi^{-1} (T 0)^{-1} \cdots (T (i - 1))^{-1}`, with increasing
products. -/
def Y (d : CyclicData k A q t n) (i : Fin (n + 1)) : A :=
  algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) *
    ((List.finRange n).filter (fun j => i.val ≤ j.val)).foldl
      (fun a j => a * (d.T j : A)) 1 * ((d.π⁻¹ : Aˣ) : A) *
    ((List.finRange n).filter (fun j => j.val < i.val)).foldl
      (fun a j => a * (((d.T j)⁻¹ : Aˣ) : A)) 1

/-- The defining formula of {name}`CyclicData.Y`. -/
theorem Y_def (d : CyclicData k A q t n) (i : Fin (n + 1)) :
    d.Y i = algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) *
      ((List.finRange n).filter (fun j => i.val ≤ j.val)).foldl
        (fun a j => a * (d.T j : A)) 1 * ((d.π⁻¹ : Aˣ) : A) *
      ((List.finRange n).filter (fun j => j.val < i.val)).foldl
        (fun a j => a * (((d.T j)⁻¹ : Aˣ) : A)) 1 := (rfl)

variable (d : CyclicData k A q t n)

/-! ### The extended affine braid group -/

/-- The units {name}`T` and {name}`π` satisfy the relations of the extended affine braid group of
$`\operatorname{GL} (n + 1)`. -/
def toCyclicBraidData : CyclicBraidData Aˣ n where
  T := d.T
  comm i j h := d.distant i j h
  braid := d.braid
  π := d.π
  cyclic i j h := mul_inv_eq_iff_eq_mul.2 (d.cyclic_T i j h)
  wrap i j hi hj := mul_inv_eq_iff_eq_mul.2 (d.wrap_T i j hi hj)

/-- The braid generators of {name}`CyclicData.toCyclicBraidData` are the units {name}`T`. -/
@[simp]
theorem toCyclicBraidData_T : d.toCyclicBraidData.T = d.T := (rfl)

/-- The rotation of {name}`CyclicData.toCyclicBraidData` is {name}`π`. -/
@[simp]
theorem toCyclicBraidData_π : d.toCyclicBraidData.π = d.π := (rfl)

/-! ### Product formulas -/

/-- Express $`Y i` using ordered products of units on either side of $`\pi^{-1}`. -/
theorem Y_eq_algebraMap_mul_prod_mul_inv_mul_prod (i : Fin (n + 1)) :
    d.Y i = algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) *
      (↑(((List.finRange n).filter fun j => i.val ≤ j.val).map d.T).prod : A) *
      ((d.π⁻¹ : Aˣ) : A) *
      (↑(((List.finRange n).filter fun j => j.val < i.val).map fun j => (d.T j)⁻¹).prod : A) := by
  rw [Y, Units.val_list_prod_map, Units.val_list_prod_map, List.prod_eq_foldl, List.prod_eq_foldl,
    List.foldl_map, List.foldl_map]

/-- *The normalized {name}`Y`-elements and the extended affine braid group.* $`Y i` is $`t^{i - n}`
times the element {name}`TauCeti.CyclicBraidData.Y` of the units {name}`T` and {name}`π`. -/
theorem Y_eq_algebraMap_mul (i : Fin (n + 1)) :
    d.Y i = algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) * (d.toCyclicBraidData.Y i : A) := by
  rw [Y_eq_algebraMap_mul_prod_mul_inv_mul_prod, CyclicBraidData.Y_def,
    CyclicBraidData.braidHom_prodSigmaIco, CyclicBraidData.invBraidHom_prodSigmaIco,
    toCyclicBraidData_T, toCyclicBraidData_π]
  simp only [Units.val_mul, mul_assoc]

/-- The first element $`Y 0 = t^{-n} T 0 \cdots T (n - 1) \pi^{-1}`. -/
theorem Y_zero :
    d.Y 0 = algebraMap k A (↑(t ^ (-(n : ℤ))) : k) * (↑((List.finRange n).map d.T).prod : A) *
      ((d.π⁻¹ : Aˣ) : A) := by
  rw [Y_eq_algebraMap_mul, CyclicBraidData.Y_zero, CyclicBraidData.braidHom_prodSigmaIco]
  simp [mul_assoc]

/-- The last element $`Y n = \pi^{-1} (T 0)^{-1} \cdots (T (n - 1))^{-1}`. -/
theorem Y_last :
    d.Y (Fin.last n) =
      ((d.π⁻¹ : Aˣ) : A) * (↑((List.finRange n).map fun j => (d.T j)⁻¹).prod : A) := by
  rw [Y_eq_algebraMap_mul, CyclicBraidData.Y_last, CyclicBraidData.invBraidHom_prodSigmaIco]
  simp

/-- Every normalized {name}`Y`-element is invertible. -/
theorem isUnit_Y (i : Fin (n + 1)) : IsUnit (d.Y i) := by
  rw [Y_eq_algebraMap_mul]
  exact ((Units.isUnit _).map (algebraMap k A)).mul (Units.isUnit _)

/-! ### The relations -/

/-- *The cross relation for the normalized {name}`Y`-elements.* For $`i < n`,
$`(T i)^{-1} Y i (T i)^{-1} = t^{-1} Y (i + 1)`. -/
theorem Y_cross (i : Fin n) :
    (((d.T i)⁻¹ : Aˣ) : A) * d.Y i.castSucc * (((d.T i)⁻¹ : Aˣ) : A) =
      algebraMap k A (↑(t⁻¹) : k) * d.Y i.succ := by
  have hexp : (i : ℤ) - n = -1 + (((i + 1 : ℕ) : ℤ) - n) := by
    push_cast
    ring
  have hc : algebraMap k A (↑(t⁻¹) : k) * algebraMap k A (↑(t ^ (((i + 1 : ℕ) : ℤ) - n)) : k) =
      algebraMap k A (↑(t ^ ((i : ℤ) - n)) : k) := by
    rw [hexp, zpow_add, zpow_neg_one, Units.val_mul, map_mul]
  have hscalar (x : A) := (Algebra.commute_algebraMap_right
    (↑(t ^ ((i : ℤ) - n)) : k) x).left_comm
  rw [Y_eq_algebraMap_mul, Y_eq_algebraMap_mul, Fin.val_succ, Fin.val_castSucc,
    ← mul_assoc (algebraMap k A (↑(t⁻¹) : k)), hc]
  simp only [CyclicBraidData.Y_succ, toCyclicBraidData_T, Units.val_mul, mul_assoc, hscalar]

/-- *Distant commutation.* $`T j` commutes with $`Y i` unless $`j + 1 = i` or $`j = i`. -/
theorem commute_T_Y {i : Fin (n + 1)} {j : Fin n} (h1 : j.castSucc ≠ i) (h2 : j.succ ≠ i) :
    Commute (d.T j : A) (d.Y i) := by
  have h := d.toCyclicBraidData.commute_T_Y (i := i) (j := j) (by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega)
  rw [toCyclicBraidData_T] at h
  rw [Y_eq_algebraMap_mul]
  exact (Algebra.commute_algebraMap_right _ _).mul_right h.units_val

/-- *The {name}`Y`-elements commute.* -/
theorem Y_commute (i j : Fin (n + 1)) : d.Y i * d.Y j = d.Y j * d.Y i := by
  have h := (d.toCyclicBraidData.commute_Y i j).units_val
  rw [Y_eq_algebraMap_mul, Y_eq_algebraMap_mul]
  have hc (r : k) (x : A) : Commute (algebraMap k A r) x := Algebra.commute_algebraMap_left r x
  exact ((hc _ _).mul_left ((hc _ _).symm.mul_right h)).eq

end TauCeti.DoubleAffineHeckeAlgebra.CyclicData

namespace TauCeti.DoubleAffineHeckeAlgebra

variable {k A : Type*} [CommRing k] [Semiring A] [Algebra k A] {q t : kˣ} {n : ℕ}
  (d : CyclicData k A q t n)

/-- The universal property maps the
{name (full := TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y)}`Y`-elements of the generators to
those of {lean}`d`. -/
@[simp]
theorem lift_Y (i : Fin (n + 1)) : lift d ((generators q t n).Y i) = d.Y i := by
  rw [CyclicData.Y_eq_algebraMap_mul_prod_mul_inv_mul_prod,
    CyclicData.Y_eq_algebraMap_mul_prod_mul_inv_mul_prod,
    map_mul, map_mul, map_mul, AlgHom.commutes, lift_inv_π]
  simp only [Units.val_list_prod_map, map_list_prod, List.map_map, Function.comp_def, lift_T,
    lift_inv_T]

end TauCeti.DoubleAffineHeckeAlgebra
