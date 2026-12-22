/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.RootSubgroup.BinaryForm
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Character
import TauCeti.Algebra.AlgebraicGroup.CharacterValue
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.UnipotentCharts
import scripts.DocRoles

set_option doc.verso true

/-!
# Binary forms are the induced modules of $`\operatorname{SL}_2`

Let $`B \subseteq \operatorname{SL}_2` be the subgroup scheme of upper-triangular matrices over a
commutative ring $`R`, and let $`\chi` be its first diagonal character,
$`\chi [[t, u], [0, t^{-1}]] = t`
({forward_lean}`TauCeti.SpecialLinear.UpperTriangular.diagonalGroupLike R 2 0`). For an integer
$`n`, the functions $`f` on $`\operatorname{SL}_2` with

```
f(g b) = χ(b)ⁿ f(g),        (a • f)(g) = f(a⁻¹ g),
```

form the rational $`\operatorname{SL}_2`-module induced from the character $`\chi^{-n}` of $`B`.
This file computes it for every $`n`, over every commutative ring:

* for $`n = d \ge 0` it is the module of binary forms of degree $`d`: the functions are the
  polynomials $`p(a, c)` in the first column $`(a, c)` of the generic matrix, with $`p` homogeneous
  of degree $`d`
  ({forward (full := TauCeti.SpecialLinear.binaryFormFunctions_eq_rightWeightSubcomodule)}`binaryFormFunctions_eq_rightWeightSubcomodule`);
* for $`n < 0` it is zero
  ({forward (full := TauCeti.SpecialLinear.rightWeightSubcomodule_diagonalGroupLike_zpow_eq_bot_of_neg)}`rightWeightSubcomodule_diagonalGroupLike_zpow_eq_bot_of_neg`).

Consequently evaluation at the first column, composed with the antipode, is an isomorphism of
comodules from the binary forms $`R[x, y]_d`, with $`(g \cdot f)(v) = f(g^{-1} v)`, onto the
comodule induced from $`\chi^{-d}` in the sense of the cotensor product
({forward (full := TauCeti.SpecialLinear.binaryFormsInducedHom)}`binaryFormsInducedHom`,
{forward (full := TauCeti.SpecialLinear.binaryFormsInducedHom_bijective)}`binaryFormsInducedHom_bijective`),
and the comodule induced from $`\chi^n` with $`n > 0` is zero
({forward (full := TauCeti.SpecialLinear.induced_diagonalGroupLike_zpow_eq_bot_of_pos)}`induced_diagonalGroupLike_zpow_eq_bot_of_pos`).
Under this isomorphism the counit of Frobenius reciprocity, evaluation at the identity, is
$`f \mapsto f(1, 0)`
({forward (full := TauCeti.SpecialLinear.inducedEval_binaryFormsInducedHom)}`inducedEval_binaryFormsInducedHom`).

This file works with the upper-triangular subgroup $`B` throughout. The other common normalization
takes the roots of the opposite, lower-triangular Borel subgroup $`B^-` as negative and induces from
$`B^-`. Conjugation by the Weyl element $`[[0, -1], [1, 0]]` carries the results of this file to
that normalization: this is proved in
{module -checked}`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Induced.Opposite`, where
the module induced from the $`n`-th power of the fundamental dominant weight of $`B^-` is shown to
be zero for $`n < 0` and to be the module of binary forms of degree $`d` for $`n = d \ge 0`, over
every commutative ring.

## Main declarations

* {forward}`TauCeti.SpecialLinear.binaryFormFunctions_eq_rightWeightSubcomodule`: the degree-$`d`
  polynomials in the first column are exactly the functions with $`f(g b) = \chi(b)^d f(g)`.
* {forward}`TauCeti.SpecialLinear.rightWeightSubcomodule_diagonalGroupLike_zpow_eq_bot_of_neg`:
  there is no nonzero function with $`f(g b) = \chi(b)^n f(g)` when $`n < 0`.
* {forward}`TauCeti.SpecialLinear.not_isOfFinOrder_diagonalGroupLike_two_zero`: the character
  $`\chi` has infinite order over a nonzero ring.
* {forward}`TauCeti.SpecialLinear.binaryFormsInducedHom`, with
  {forward}`TauCeti.SpecialLinear.binaryFormsInducedHom_bijective`: the isomorphism of comodules
  from the binary forms of degree $`d` onto the comodule induced from the character $`\chi^{-d}`.
* {forward}`TauCeti.SpecialLinear.inducedEval_binaryFormsInducedHom`: evaluation at the identity is
  $`f \mapsto f(1, 0)`.
* {forward}`TauCeti.SpecialLinear.induced_diagonalGroupLike_zpow_eq_bot_of_pos`: the comodule
  induced from $`\chi^n` with $`n > 0` is zero.

## Implementation notes

A function with $`f(g b) = \chi(b)^n f(g)` is invariant under right translation by the upper
unipotent subgroup $`N^+`, on which $`\chi` is trivial, so it is a polynomial $`p(a, c)` in the
first column ({name}`TauCeti.SpecialLinear.range_columnOrbitHom_two_zero_eq_coinvariants`).
Translating the generic point by the generic diagonal point $`\operatorname{diag}(T, T^{-1})` over
the Laurent polynomial ring $`O(\operatorname{SL}_2)[T, T^{-1}]` multiplies the degree-$`e` part of
$`p(a, c)` by $`T^e` and $`f` by $`T^n`; comparing coefficients, $`p` is homogeneous of degree $`n`,
and is zero when $`n < 0`.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., II.2.16 and Proposition II.2.6.
* J. S. Milne, _Algebraic Groups_ (2017), Definition 22.21 and Proposition 22.27.
-/

public section

open WithConv
open scoped TensorProduct

attribute [local instance] TauCeti.Comodule.cofree

namespace TauCeti.SpecialLinear

universe u v

variable {R : Type u} [CommRing R]

attribute [local instance] GeneralLinear.standardComodule standardComodule

/-! ### Functions of weight $`\chi^n` -/

/-- Right translation by an upper-triangular point with first diagonal entry {lean}`t` multiplies a
function of right weight $`\chi^n` by $`t^n`. -/
private theorem ofConv_mul_of_mem_rightWeightSubcomodule_zpow {A : Type v} [CommRing A]
    [Algebra R A] {n : ℤ} {F : coordinateHopfAlgebra R 2}
    (hF : F ∈ (UpperTriangular.diagonalGroupLike R 2 0 ^ n).rightWeightSubcomodule
      (UpperTriangular.coordinateMap R 2).hom)
    (x h : WithConv (coordinateHopfAlgebra R 2 →ₐ[R] A)) (t : Aˣ)
    (hh₀ : (pointsMulEquiv (R := R) (A := A) 2 h : Matrix (Fin 2) (Fin 2) A) 0 0 = t)
    (hh₁ : (pointsMulEquiv (R := R) (A := A) 2 h : Matrix (Fin 2) (Fin 2) A) 1 0 = 0) :
    (x * h).ofConv F = x.ofConv F * ((t ^ n : Aˣ) : A) := by
  -- The point `h` factors through the upper-triangular subgroup.
  have hmem : h ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R 2)
      (UpperTriangular.definingHopfIdeal R 2) (CommAlgCat.of R A) := by
    rw [UpperTriangular.mem_definingPointsSubgroup_iff, UpperTriangularGroup.mem_iff,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨h', rfl⟩ := hmem
  -- The value of the diagonal character at the factored point is `t`.
  have hval : (UpperTriangular.diagonalGroupLike R 2 0).characterValue A h' = t := by
    refine Units.ext ?_
    rw [UpperTriangular.val_characterValue_diagonalGroupLike, ← UpperTriangular.pointsMulEquiv_coe,
      hh₀]
  have key := GroupLike.ofConv_mul_comp_apply_of_mem_rightWeightSubcomodule hF x h'.ofConv
  rw [← GroupLike.val_characterValue, GroupLike.characterValue_zpow, hval] at key
  rw [CommHopfAlgCat.quotientPointsHom_apply]
  exact key

/-- A function of right weight $`\chi^n` is invariant under right translation by the upper unipotent
subgroup, on which the diagonal character is trivial. -/
private theorem mem_coinvariants_of_mem_rightWeightSubcomodule_zpow {n : ℤ}
    {F : coordinateHopfAlgebra R 2}
    (hF : F ∈ (UpperTriangular.diagonalGroupLike R 2 0 ^ n).rightWeightSubcomodule
      (UpperTriangular.coordinateMap R 2).hom) :
    F ∈ (rootSubgroupHopfIdeal (R := R) (zero_ne_one : (0 : Fin 2) ≠ 1)).coinvariants := by
  rw [HopfIdeal.mem_coinvariants_iff_forall_mul]
  intro A g m hm
  obtain ⟨t, ht⟩ := (mem_quotientPointsSubgroup_rootSubgroupHopfIdeal_iff zero_ne_one m).mp hm
  have h := ofConv_mul_of_mem_rightWeightSubcomodule_zpow hF g m 1
    (by simp [ht, Matrix.SpecialLinearGroup.transvection_coe])
    (by simp [ht, Matrix.SpecialLinearGroup.transvection_coe])
  rw [one_zpow, Units.val_one, mul_one] at h
  exact h

open scoped LaurentPolynomial in
/-- If $`p(a, c)` has right weight $`\chi^n`, then {lean}`p` has no homogeneous component of a
degree other than {lean}`n`. -/
private theorem homogeneousComponent_eq_zero_of_columnOrbitHom_mem_rightWeightSubcomodule_zpow
    {n : ℤ} {p : MvPolynomial (Fin 2) R}
    (hp : letI := polynomialComodule R 2
      letI := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
      columnOrbitHom R 2 0 p ∈
        (UpperTriangular.diagonalGroupLike R 2 0 ^ n).rightWeightSubcomodule
          (UpperTriangular.coordinateMap R 2).hom)
    {e : ℕ} (he : (e : ℤ) ≠ n) : MvPolynomial.homogeneousComponent e p = 0 := by
  let _ := polynomialComodule R 2
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
  -- Translate the generic point `x` by the generic diagonal point `h = diag(T, T⁻¹)`.
  let x : WithConv (coordinateHopfAlgebra R 2 →ₐ[R] (coordinateHopfAlgebra R 2)[T;T⁻¹]) :=
    toConv (IsScalarTower.toAlgHom R (coordinateHopfAlgebra R 2) (coordinateHopfAlgebra R 2)[T;T⁻¹])
  let h : WithConv (coordinateHopfAlgebra R 2 →ₐ[R] (coordinateHopfAlgebra R 2)[T;T⁻¹]) :=
    (pointsMulEquiv (R := R) (A := (coordinateHopfAlgebra R 2)[T;T⁻¹]) 2).symm
      (Matrix.SpecialLinearGroup.upperLeftSection
        (LaurentPolynomial.genericUnit (coordinateHopfAlgebra R 2)) 0)
  have hh : (pointsMulEquiv (R := R) (A := (coordinateHopfAlgebra R 2)[T;T⁻¹]) 2 h :
      Matrix (Fin 2) (Fin 2) (coordinateHopfAlgebra R 2)[T;T⁻¹]) =
      !![((LaurentPolynomial.genericUnit (coordinateHopfAlgebra R 2) :
        (coordinateHopfAlgebra R 2)[T;T⁻¹]ˣ) : (coordinateHopfAlgebra R 2)[T;T⁻¹]), 0; 0,
        (((LaurentPolynomial.genericUnit (coordinateHopfAlgebra R 2))⁻¹ :
          (coordinateHopfAlgebra R 2)[T;T⁻¹]ˣ) : (coordinateHopfAlgebra R 2)[T;T⁻¹])] := by
    rw [MulEquiv.apply_symm_apply, Matrix.SpecialLinearGroup.coe_upperLeftSection]
  have hx (G : coordinateHopfAlgebra R 2) : x.ofConv G = LaurentPolynomial.C G := by
    simp [x, ← LaurentPolynomial.C_eq_algebraMap]
  -- The translate of `p(a, c)` is `p(a, c) Tⁿ`, and that of its degree-`k` part is that part
  -- times `Tᵏ`.
  have h1 : (x * h).ofConv (columnOrbitHom R 2 0 p) =
      LaurentPolynomial.C (columnOrbitHom R 2 0 p) * LaurentPolynomial.T n := by
    rw [ofConv_mul_of_mem_rightWeightSubcomodule_zpow hp x h
      (LaurentPolynomial.genericUnit (coordinateHopfAlgebra R 2)) (by simp [hh]) (by simp [hh]),
      LaurentPolynomial.genericUnit_zpow_val, hx]
  have h2 (k : ℕ) :
      (x * h).ofConv (columnOrbitHom R 2 0 (MvPolynomial.homogeneousComponent k p)) =
        LaurentPolynomial.C (columnOrbitHom R 2 0 (MvPolynomial.homogeneousComponent k p)) *
          LaurentPolynomial.T k := by
    rw [ofConv_mul_columnOrbitHom_two_zero_of_diagonal x h _ hh
      (mem_binaryForms.mpr (MvPolynomial.homogeneousComponent_isHomogeneous k p)),
      LaurentPolynomial.genericUnit_val, LaurentPolynomial.T_pow, mul_one, mul_comm, hx]
  have h3 : ∑ k ∈ Finset.range (p.totalDegree + 1),
      LaurentPolynomial.C (columnOrbitHom R 2 0 (MvPolynomial.homogeneousComponent k p)) *
        LaurentPolynomial.T k =
      LaurentPolynomial.C (columnOrbitHom R 2 0 p) * LaurentPolynomial.T n := by
    rw [← h1]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (h2 k).symm
  -- Compare the coefficients of `Tᵉ`.
  by_cases hle : p.totalDegree < e
  · exact MvPolynomial.homogeneousComponent_eq_zero e p hle
  · have h4 := congrArg (fun P : (coordinateHopfAlgebra R 2)[T;T⁻¹] ↦ P.coeff (e : ℤ)) h3
    simp only [AddMonoidAlgebra.coeff_sum, sum_apply,
      LaurentPolynomial.coeff_C_mul_T, Nat.cast_inj, Finset.sum_ite_eq', Finset.mem_range] at h4
    rw [ite_eq_left (Nat.lt_succ_iff.mpr (not_lt.mp hle)), ite_eq_right he.symm] at h4
    exact columnOrbitHom_two_zero_injective (h4.trans (map_zero _).symm)

/-- A function of right weight $`\chi^n` is a polynomial $`p(a, c)` in the first column, and $`p`
has no homogeneous component of a degree other than {lean}`n`. -/
private theorem exists_columnOrbitHom_eq_of_mem_rightWeightSubcomodule_zpow {n : ℤ}
    {F : coordinateHopfAlgebra R 2}
    (hF : F ∈ (UpperTriangular.diagonalGroupLike R 2 0 ^ n).rightWeightSubcomodule
      (UpperTriangular.coordinateMap R 2).hom) :
    letI := polynomialComodule R 2
    letI := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
    ∃ p : MvPolynomial (Fin 2) R, columnOrbitHom R 2 0 p = F ∧
      ∀ e : ℕ, (e : ℤ) ≠ n → MvPolynomial.homogeneousComponent e p = 0 := by
  let _ := polynomialComodule R 2
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
  obtain ⟨p, rfl⟩ : F ∈ LinearMap.range (columnOrbitHom R 2 0).toLinearMap := by
    rw [range_columnOrbitHom_two_zero_eq_coinvariants]
    exact mem_coinvariants_of_mem_rightWeightSubcomodule_zpow hF
  exact ⟨p, rfl, fun e he ↦
    homogeneousComponent_eq_zero_of_columnOrbitHom_mem_rightWeightSubcomodule_zpow hF he⟩

/-- *Binary forms are the functions of weight $`\chi^d`.* The polynomials of degree {lean}`d` in the
first column $`(a, c)` of the generic matrix of $`\operatorname{SL}_2` are exactly the functions
$`f` with $`f(g b) = \chi(b)^d f(g)` for $`b` in the upper-triangular subgroup, where $`\chi` is its
first diagonal character. This holds over every commutative ring. -/
theorem binaryFormFunctions_eq_rightWeightSubcomodule (d : ℕ) :
    binaryFormFunctions R d =
      (UpperTriangular.diagonalGroupLike R 2 0 ^ d).rightWeightSubcomodule
        (UpperTriangular.coordinateMap R 2).hom := by
  let _ := polynomialComodule R 2
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
  refine SetLike.ext fun F ↦ ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · obtain ⟨f, hf, rfl⟩ := mem_binaryFormFunctions.mp hF
    rw [columnOrbitHom_apply]
    exact GroupLike.aeval_mem_rightWeightSubcomodule
      (fun i ↦ UpperTriangular.genericMatrix_col_zero_mem_rightWeightSubcomodule i) hf
  · rw [← zpow_natCast] at hF
    obtain ⟨p, rfl, hp⟩ := exists_columnOrbitHom_eq_of_mem_rightWeightSubcomodule_zpow hF
    refine mem_binaryFormFunctions.mpr ⟨p, ?_, rfl⟩
    -- Only the component of degree `d` of `p` survives.
    rw [← MvPolynomial.sum_homogeneousComponent p,
      Finset.sum_eq_single d (fun e _ he ↦ hp e (mod_cast he)) fun hd ↦
        MvPolynomial.homogeneousComponent_eq_zero d p (by simpa using hd)]
    exact MvPolynomial.homogeneousComponent_isHomogeneous d p

/-- *No functions of negative weight.* For $`n < 0` the only function $`f` on $`\operatorname{SL}_2`
with $`f(g b) = \chi(b)^n f(g)` for $`b` in the upper-triangular subgroup is zero. -/
theorem rightWeightSubcomodule_diagonalGroupLike_zpow_eq_bot_of_neg {n : ℤ} (hn : n < 0) :
    (UpperTriangular.diagonalGroupLike R 2 0 ^ n).rightWeightSubcomodule
      (UpperTriangular.coordinateMap R 2).hom = ⊥ := by
  let _ := polynomialComodule R 2
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
  refine SetLike.ext fun F ↦ ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · obtain ⟨p, rfl, hp⟩ := exists_columnOrbitHom_eq_of_mem_rightWeightSubcomodule_zpow hF
    have hp0 : p = 0 := by
      rw [← MvPolynomial.sum_homogeneousComponent p]
      exact Finset.sum_eq_zero fun e _ ↦ hp e (by omega)
    rw [hp0, map_zero]
    exact zero_mem _
  · rw [Subcomodule.mem_bot.mp hF]
    exact zero_mem _

/-- *The first diagonal character of the upper-triangular subgroup of $`\operatorname{SL}_2` has
infinite order* over a nonzero ring: the function $`a^d` has weight $`\chi^d`, and it is not
constant for $`d > 0`. So the powers $`\chi^n`, $`n : \mathbb{Z}`, are pairwise distinct
({name}`injective_zpow_iff_not_isOfFinOrder`). -/
theorem not_isOfFinOrder_diagonalGroupLike_two_zero [Nontrivial R] :
    ¬IsOfFinOrder (UpperTriangular.diagonalGroupLike R 2 0) := by
  let _ := polynomialComodule R 2
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨d, hd, h⟩
  -- The function `aᵈ` has weight `χᵈ = 1 = χ⁰`, so it is a polynomial of degree `0` in `(a, c)`.
  have hmem : columnOrbitHom R 2 0 (MvPolynomial.X 0 ^ d) ∈ binaryFormFunctions R 0 := by
    rw [binaryFormFunctions_eq_rightWeightSubcomodule, pow_zero, ← h,
      ← binaryFormFunctions_eq_rightWeightSubcomodule]
    exact mem_binaryFormFunctions.mpr ⟨_, MvPolynomial.isHomogeneous_X_pow 0 d, rfl⟩
  obtain ⟨f, hf, hfd⟩ := mem_binaryFormFunctions.mp hmem
  rw [columnOrbitHom_two_zero_injective hfd] at hf
  refine hd.ne' ((MvPolynomial.isHomogeneous_X_pow 0 d).inj_right hf ?_)
  rw [MvPolynomial.X_pow_eq_monomial]
  exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero

/-! ### The induced comodules -/

variable (R) in
/-- *Binary forms are induced from the upper-triangular subgroup.* The comodule morphism
$`f \mapsto 1 \otimes S (f(a, c))` from the binary forms of degree {lean}`d` to the comodule induced
from the character $`\chi^{-d}` of the upper-triangular subgroup of $`\operatorname{SL}_2`, where
$`(a, c)` is the first column of the generic matrix and $`S` the antipode. It is bijective
({forward}`binaryFormsInducedHom_bijective`). -/
noncomputable def binaryFormsInducedHom (d : ℕ) :
    letI := polynomialComodule R 2
    letI := Comodule.groupLike (R := R) (C := UpperTriangular.coordinateHopfAlgebra R 2) (M := R)
      (UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹
    Comodule.Hom R (coordinateHopfAlgebra R 2) (binaryForms R d)
      (Comodule.induced (UpperTriangular.coordinateMap R 2).hom.toCoalgHom R) :=
  letI := polynomialComodule R 2
  letI := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
  (Comodule.inducedGroupLikeLeftRegularInv ((UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹)
    (UpperTriangular.coordinateMap R 2).hom).comp
    (((columnOrbitHom R 2 0).comp (Subcomodule.subtype (binaryForms R d))).codRestrict _ fun f ↦ by
      rw [Comodule.Hom.comp_apply, Subcomodule.subtype_apply, inv_inv,
        ← binaryFormFunctions_eq_rightWeightSubcomodule]
      exact mem_binaryFormFunctions.mpr ⟨f, mem_binaryForms.mp f.property, rfl⟩)

/-- The comparison {name}`binaryFormsInducedHom` sends a binary form {lean}`f` to
$`1 \otimes S (f(a, c))`. -/
theorem coe_binaryFormsInducedHom_apply {d : ℕ} (f : binaryForms R d) :
    letI := polynomialComodule R 2
    letI := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
    letI := Comodule.groupLike (R := R) (C := UpperTriangular.coordinateHopfAlgebra R 2) (M := R)
      (UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹
    (binaryFormsInducedHom R d f : R ⊗[R] coordinateHopfAlgebra R 2) =
      (1 : R) ⊗ₜ[R] HopfAlgebra.antipode R (columnOrbitHom R 2 0 (f : MvPolynomial (Fin 2) R)) := by
  let _ := polynomialComodule R 2
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
  rw [binaryFormsInducedHom, Comodule.Hom.comp_apply,
    Comodule.coe_inducedGroupLikeLeftRegularInv_apply, Comodule.Hom.codRestrict_apply,
    Comodule.Hom.comp_apply, Subcomodule.subtype_apply]

/-- *The binary forms of degree {lean}`d` are the comodule induced from $`\chi^{-d}`*: the
comparison {name}`binaryFormsInducedHom` is bijective, over every commutative ring. -/
theorem binaryFormsInducedHom_bijective (d : ℕ) :
    letI := polynomialComodule R 2
    letI := Comodule.groupLike (R := R) (C := UpperTriangular.coordinateHopfAlgebra R 2) (M := R)
      (UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹
    Function.Bijective (binaryFormsInducedHom R d) := by
  let _ := polynomialComodule R 2
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
  let _ := Comodule.groupLike (R := R) (C := UpperTriangular.coordinateHopfAlgebra R 2) (M := R)
    (UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹
  refine ⟨fun f f' h ↦ Subtype.ext (columnOrbitHom_two_zero_injective ?_), fun t ↦ ?_⟩
  · have h1 := congrArg Subtype.val h
    rw [coe_binaryFormsInducedHom_apply, coe_binaryFormsInducedHom_apply] at h1
    have h2 := congrArg (fun s ↦ HopfAlgebra.antipode R
      (TensorProduct.lid R (coordinateHopfAlgebra R 2) s)) h1
    simpa [TauCeti.HopfAlgebra.antipode_antipode] using h2
  · -- The function attached to `t` has weight `χᵈ`, so it is a binary form in `(a, c)`.
    obtain ⟨g, hg⟩ : ∃ g : coordinateHopfAlgebra R 2, g = Comodule.inducedGroupLikeLeftRegularHom
        ((UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹) (UpperTriangular.coordinateMap R 2).hom
          t := ⟨_, rfl⟩
    have ht : g ∈ binaryFormFunctions R d := by
      rw [binaryFormFunctions_eq_rightWeightSubcomodule,
        ← inv_inv (UpperTriangular.diagonalGroupLike R 2 0 ^ d), hg]
      exact Subtype.property _
    obtain ⟨f, hf, hft⟩ := mem_binaryFormFunctions.mp ht
    refine ⟨⟨f, mem_binaryForms.mpr hf⟩, Subtype.ext ?_⟩
    rw [coe_binaryFormsInducedHom_apply, hft, hg,
      ← Comodule.coe_inducedGroupLikeLeftRegularInv_apply,
      Comodule.inducedGroupLikeLeftRegularInv_inducedGroupLikeLeftRegularHom]

/-- *Evaluation at the identity.* Under {name}`binaryFormsInducedHom`, the counit of Frobenius
reciprocity {name}`Comodule.inducedEval` is the value $`f(1, 0)` of a binary form at the first basis
vector, that is, its coefficient of $`x^d`. -/
theorem inducedEval_binaryFormsInducedHom {d : ℕ} (f : binaryForms R d) :
    letI := polynomialComodule R 2
    letI := Comodule.groupLike (R := R) (C := UpperTriangular.coordinateHopfAlgebra R 2) (M := R)
      (UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹
    letI := Comodule.Corestrict
      (M := Comodule.induced (UpperTriangular.coordinateMap R 2).hom.toCoalgHom R)
      (UpperTriangular.coordinateMap R 2).hom.toCoalgHom
    Comodule.inducedEval (UpperTriangular.coordinateMap R 2).hom.toCoalgHom
        (binaryFormsInducedHom R d f) =
      MvPolynomial.eval ![1, 0] (f : MvPolynomial (Fin 2) R) := by
  let _ := polynomialComodule R 2
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
  -- The function attached to the image of `f` is `f(a, c)`.
  have hf : (Comodule.inducedGroupLikeLeftRegularHom
      ((UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹) (UpperTriangular.coordinateMap R 2).hom
        (binaryFormsInducedHom R d f) : coordinateHopfAlgebra R 2) =
      columnOrbitHom R 2 0 (f : MvPolynomial (Fin 2) R) := by
    rw [Comodule.coe_inducedGroupLikeLeftRegularHom_apply, coe_binaryFormsInducedHom_apply]
    simp [TauCeti.HopfAlgebra.antipode_antipode]
  rw [← Comodule.counit_inducedGroupLikeLeftRegularHom, hf, counit_columnOrbitHom]
  refine congrArg (MvPolynomial.eval · (f : MvPolynomial (Fin 2) R)) (funext fun i ↦ ?_)
  fin_cases i <;> simp

/-- *Induction from a positive power of the diagonal character vanishes.* For $`n > 0` the comodule
induced from the character $`\chi^n` of the upper-triangular subgroup of $`\operatorname{SL}_2` is
zero: its functions satisfy $`f(g b) = \chi(b)^{-n} f(g)`. -/
theorem induced_diagonalGroupLike_zpow_eq_bot_of_pos {n : ℤ} (hn : 0 < n) :
    letI := Comodule.groupLike (R := R) (C := UpperTriangular.coordinateHopfAlgebra R 2) (M := R)
      (UpperTriangular.diagonalGroupLike R 2 0 ^ n)
    Comodule.induced (UpperTriangular.coordinateMap R 2).hom.toCoalgHom R = ⊥ := by
  rw [Comodule.induced_groupLike_eq_bot_iff, ← zpow_neg]
  exact rightWeightSubcomodule_diagonalGroupLike_zpow_eq_bot_of_neg (neg_neg_of_pos hn)

end TauCeti.SpecialLinear
