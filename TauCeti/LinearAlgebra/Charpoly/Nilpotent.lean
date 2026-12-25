/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.RingTheory.Polynomial.Nilpotent
import TauCeti.LinearAlgebra.Matrix.Charpoly.Adjugate
import scripts.DocRoles

set_option doc.verso true

/-!
# Characteristic polynomials of scalar plus nilpotent endomorphisms

On a finite free module over a reduced commutative ring, an endomorphism whose difference from
$`\mu \cdot 1` is nilpotent has characteristic polynomial $`(X - \mu)^{\operatorname{finrank}_R M}`.
Its reversed characteristic polynomial is $`(1 - \mu X)^{\operatorname{finrank}_R M}`, including
$`\mu = 0`. These formulas identify the determinant factor contributed by a generalised eigenspace.

The case $`\mu = 0`, {forward}`LinearMap.charpoly_eq_X_pow_finrank_of_isNilpotent`, generalizes
Mathlib's
{name (scope := "Mathlib.LinearAlgebra.Eigenspace.Zero")}`IsNilpotent.charpoly_eq_X_pow_finrank`
from integral domains to reduced rings. Reducedness is needed: over $`k[\varepsilon]` with
$`\varepsilon^2 = 0`, the nilpotent scalar $`\varepsilon` has characteristic polynomial
$`X - \varepsilon` on $`k[\varepsilon]`, not $`X`.

The reversed formula fails similarly over a general commutative ring: on
$`R = K[\varepsilon]/(\varepsilon^2)` the endomorphism $`\mu + N` of $`R^2` with
$`N = [[0, 1], [\varepsilon, 0]]` has $`N^4 = 0` but
$`\det (1 - X (\mu + N)) = (1 - \mu X)^2 - \varepsilon X^2`. Suppose instead that $`f` is an
endomorphism of a finite projective module with $`f - \mu \cdot 1` nilpotent and $`\mu a = 1`, and
that the Taylor coefficient of order $`h` at $`a` of $`Q = \det(1 - X(f))` is a unit. Then $`M` has
constant rank $`h` on $`\operatorname{Spec} R`
({forward}`LinearMap.rankAtStalk_eq_of_isNilpotent_sub_smul`): in every residue field $`Q` becomes
$`(1 - \mu X)^r` with $`r` the local rank, whose only nonzero Taylor coefficient at $`a` has order
$`r`. If moreover the Taylor coefficients of order less than $`h` vanish, the degree bound by the
rank forces $`Q = (1 - \mu X)^h`
({forward}`LinearMap.projectiveCharpolyRev_eq_pow_of_isNilpotent_sub_smul_of_isUnit`). These are the
rank and determinant of the spectral summand at a good zero of order $`h` of a Fredholm determinant,
over coefficient rings with nilpotents.

On a finite projective module, nilpotence of $`f` alone makes $`\det(1 - X(f))` a unit polynomial
({forward}`LinearMap.isUnit_projectiveCharpolyRev_of_isNilpotent`), hence equal to $`1` over a
reduced ring ({forward}`LinearMap.projectiveCharpolyRev_eq_one_of_isNilpotent`), without assuming
the module free. Thus, over a reduced ring, a nilpotent summand contributes nothing to a Fredholm
determinant.

Conversely, over any commutative ring, the Cayley–Hamilton theorem turns a characteristic polynomial
$`(X - \mu)^n` into the explicit bound $`(f - \mu \cdot 1)^n = 0`
({forward}`LinearMap.sub_smul_pow_eq_zero_of_charpoly_eq`), and a matrix with characteristic
polynomial $`X^n` satisfies $`A^n = 0` ({forward}`Matrix.pow_eq_zero_of_charpoly_eq_X_pow`). No
reducedness is needed in this direction.

Over a reduced ring, evaluating the characteristic polynomial shows that a scalar $`a` minus a
nilpotent matrix has determinant $`a^{\operatorname{card} \iota}`
({forward}`Matrix.det_smul_one_sub_of_isNilpotent`). For a scalar plus a nilpotent endomorphism of a
free module, the determinant is the scalar raised to the rank
({forward}`LinearMap.det_eq_pow_of_isNilpotent_sub_smul`).

More generally, over a reduced ring, adding a commuting nilpotent does not change the characteristic
polynomial ({forward}`Matrix.charpoly_add_of_commute_of_isNilpotent`,
{forward}`LinearMap.charpoly_add_of_commute_of_isNilpotent`), nor the determinant
({forward}`Matrix.det_add_of_commute_of_isNilpotent`,
{forward}`LinearMap.det_add_of_commute_of_isNilpotent`). The proof applies to $`P = X \cdot 1 - A`
over $`R[X]`, whose determinant is monic, hence a non-zero-divisor, the identity
$`\operatorname{adj}(P) \cdot (P - N) = \det P \cdot 1 - \operatorname{adj}(P) \cdot N`, in which
$`\operatorname{adj}(P) \cdot N` is nilpotent because $`N` commutes with $`\operatorname{adj}(P)`
({name}`Commute.adjugate_left`). Commutation is needed: $`[[0, 1], [0, 0]]` is nilpotent, but adding
it to $`[[0, 0], [1, 0]]` changes the characteristic polynomial from $`X^2` to $`X^2 - 1`.
-/

public section

open Polynomial

namespace Matrix

/-- *Cayley–Hamilton bound for a nilpotent matrix.* Over any commutative ring, a square matrix
with characteristic polynomial $`X^n` satisfies $`A^n = 0`. -/
theorem pow_eq_zero_of_charpoly_eq_X_pow {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : Matrix ι ι R} {n : ℕ} (h : A.charpoly = X ^ n) : A ^ n = 0 := by
  simpa [h] using A.aeval_self_charpoly

/-- Over a reduced commutative ring, a scalar {lean}`a` minus a nilpotent matrix has determinant
$`a^{\operatorname{card} \iota}`. Reducedness is needed: over $`K[\varepsilon]/(\varepsilon^2)` the
nilpotent $`1 \times 1` matrix $`\varepsilon` gives
$`\det (a \cdot 1 - \varepsilon) = a - \varepsilon`. -/
theorem det_smul_one_sub_of_isNilpotent {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [IsReduced R] {B : Matrix ι ι R} (hB : IsNilpotent B) (a : R) :
    (a • 1 - B).det = a ^ Fintype.card ι := by
  have h := (isNilpotent_charpoly_sub_pow_of_isNilpotent hB).map (Polynomial.evalRingHom a)
  rw [map_sub, coe_evalRingHom, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at h
  simpa [sub_eq_zero] using h.eq_zero

/-- Over a reduced commutative ring, subtracting a commuting nilpotent matrix from a matrix whose
determinant is a non-zero-divisor does not change the determinant. The general statement, without
the regularity hypothesis, is {forward}`Matrix.det_add_of_commute_of_isNilpotent`. -/
private theorem det_sub_of_commute_of_isNilpotent_of_isRegular {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] [IsReduced R] {P N : Matrix ι ι R} (hPN : Commute P N)
    (hN : IsNilpotent N) (hP : IsRegular P.det) : (P - N).det = P.det := by
  -- `adj P * (P - N) = det P • 1 - adj P * N`, with `adj P * N` nilpotent since `N` commutes
  -- with `adj P`.
  have h := congrArg det (show P.adjugate * (P - N) = P.det • 1 - P.adjugate * N by
    rw [mul_sub, adjugate_mul])
  rw [det_mul, det_smul_one_sub_of_isNilpotent (hPN.adjugate_left.isNilpotent_mul_left hN),
    det_adjugate] at h
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hι | hι
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hι
    simp
  · exact (hP.pow (Fintype.card ι - 1)).left (h.trans (pow_sub_one_mul hι.ne' _).symm)

/-- Over a reduced commutative ring, adding a commuting nilpotent matrix does not change the
characteristic polynomial. -/
theorem charpoly_add_of_commute_of_isNilpotent {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsReduced R] {A N : Matrix ι ι R} (hAN : Commute A N) (hN : IsNilpotent N) :
    (A + N).charpoly = A.charpoly := by
  have hc : charmatrix (A + N) = charmatrix A - N.map C := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [hij] <;> ring
  have hAN' : Commute A.charmatrix (N.map C) := by
    simpa [charmatrix] using ((scalar_commute (X : R[X]) (Commute.all X) _).sub_left
      (hAN.map (C : R →+* R[X]).mapMatrix))
  rw [charpoly, hc, det_sub_of_commute_of_isNilpotent_of_isRegular hAN'
    (hN.map (C : R →+* R[X]).mapMatrix) A.charpoly_monic.isRegular, charpoly]

/-- Over a reduced commutative ring, adding a commuting nilpotent matrix does not change the
determinant. -/
theorem det_add_of_commute_of_isNilpotent {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsReduced R] {A N : Matrix ι ι R} (hAN : Commute A N) (hN : IsNilpotent N) :
    (A + N).det = A.det := by
  rw [det_eq_sign_charpoly_coeff, charpoly_add_of_commute_of_isNilpotent hAN hN,
    ← det_eq_sign_charpoly_coeff]

end Matrix

namespace LinearMap

open Module

/-- A scalar plus a nilpotent endomorphism of a free module over a reduced commutative
ring has determinant {lean}`μ ^ finrank R M`. If the module has no finite basis, the determinant
is one and the finite rank is zero. -/
theorem det_eq_pow_of_isNilpotent_sub_smul {R M : Type*} [CommRing R] [IsReduced R]
    [AddCommGroup M] [Module R M] [Module.Free R M] (f : Module.End R M) (μ : R)
    (hf : IsNilpotent (f - μ • 1)) : LinearMap.det f = μ ^ finrank R M := by
  nontriviality R
  by_cases h : Module.Finite R M
  · have hn : IsNilpotent (μ • 1 - f) := by simpa using hf.neg
    have hm := (LinearMap.isNilpotent_toMatrix_iff (Module.finBasis R M) _).mpr hn
    simpa using Matrix.det_smul_one_sub_of_isNilpotent hm μ
  · rw [LinearMap.det_eq_one_of_not_module_finite h, Module.finrank_of_not_finite h, pow_zero]

/-- Over a reduced commutative ring, a unipotent endomorphism has determinant one.
This holds even for a module with no basis. -/
theorem det_eq_one_of_isNilpotent_sub_one {R M : Type*} [CommRing R] [IsReduced R]
    [AddCommGroup M] [Module R M] {f : Module.End R M}
    (hf : IsNilpotent (f - 1)) : LinearMap.det f = 1 := by
  by_contra hd
  have := Module.Free.of_det_ne_one hd
  have hn : IsNilpotent (f - (1 : R) • 1) := by simpa using hf
  exact hd ((det_eq_pow_of_isNilpotent_sub_smul f 1 hn).trans (one_pow _))

section Free

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- *Cayley–Hamilton bound for a scalar plus a nilpotent endomorphism.* Over any commutative ring,
an endomorphism {lean}`f` of a finite free module with characteristic polynomial $`(X - \mu)^n`
satisfies $`(f - \mu \cdot 1)^n = 0`. This converse of
{forward}`LinearMap.charpoly_eq_pow_of_isNilpotent_sub_smul` needs no reducedness. -/
theorem sub_smul_pow_eq_zero_of_charpoly_eq {f : Module.End R M} {μ : R} {n : ℕ}
    (h : f.charpoly = (X - C μ) ^ n) : (f - μ • 1) ^ n = 0 := by
  simpa [h, Algebra.algebraMap_eq_smul_one] using f.aeval_self_charpoly

end Free

section Reduced

variable {R M : Type*} [CommRing R] [IsReduced R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- Over a reduced commutative ring, a nilpotent endomorphism of a finite free module has
characteristic polynomial {lean}`(X ^ finrank R M : R[X])`. -/
theorem charpoly_eq_X_pow_finrank_of_isNilpotent {f : Module.End R M} (hf : IsNilpotent f) :
    f.charpoly = X ^ finrank R M := by
  -- This follows Mathlib's `IsNilpotent.charpoly_eq_X_pow_finrank`, replacing its final domain
  -- step by the coefficientwise criterion `Polynomial.isNilpotent_iff`.
  nontriviality R
  let b := Free.chooseBasis R M
  have hP :=
    Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ((isNilpotent_toMatrix_iff b f).2 hf)
  rw [charpoly_toMatrix, ← finrank_eq_card_chooseBasisIndex] at hP
  rw [← sub_eq_zero]
  ext i
  simpa using (Polynomial.isNilpotent_iff.mp hP i).eq_zero

/-- A scalar plus a nilpotent endomorphism has only that scalar in its characteristic
polynomial, counted with the full rank of the module. -/
theorem charpoly_eq_pow_of_isNilpotent_sub_smul (f : Module.End R M) (μ : R)
    (hf : IsNilpotent (f - μ • 1)) :
    f.charpoly = (X - C μ) ^ finrank R M := by
  have h := congrArg (fun p : R[X] ↦ p.comp (X - C μ))
    (charpoly_eq_X_pow_finrank_of_isNilpotent hf)
  rw [charpoly_sub_smul] at h
  simpa [Polynomial.comp_assoc, sub_eq_add_neg] using h

/-- The determinant $`\det(1 - X(f))` of a scalar plus a nilpotent endomorphism, including
the nilpotent case $`\mu = 0` and the zero module. -/
theorem projectiveCharpolyRev_eq_pow_of_isNilpotent_sub_smul (f : Module.End R M) (μ : R)
    (hf : IsNilpotent (f - μ • 1)) :
    f.projectiveCharpolyRev = (1 - C μ * X) ^ finrank R M := by
  nontriviality R
  rw [projectiveCharpolyRev_eq_reverse_charpoly, Polynomial.reverse, charpoly_natDegree,
    charpoly_eq_pow_of_isNilpotent_sub_smul f μ hf]
  have hlinear : (X - C μ : R[X]).reflect 1 = 1 - C μ * X := by
    rw [reflect_sub, reflect_one_X, reflect_C, pow_one]
  calc
    _ = (X - C μ : R[X]).reflect 1 ^ finrank R M := by
      simpa only [Nat.mul_one] using
        reflect_pow (X - C μ) (N := 1) (by simp) (finrank R M)
    _ = _ := congrArg (fun p : R[X] ↦ p ^ finrank R M) hlinear

/-- Over a reduced commutative ring, adding a commuting nilpotent endomorphism of a finite free
module does not change the characteristic polynomial. -/
theorem charpoly_add_of_commute_of_isNilpotent {f g : Module.End R M} (hfg : Commute f g)
    (hg : IsNilpotent g) : (f + g).charpoly = f.charpoly := by
  let b := Free.chooseBasis R M
  rw [← charpoly_toMatrix f b, ← charpoly_toMatrix (f + g) b, map_add]
  exact Matrix.charpoly_add_of_commute_of_isNilpotent
    (hfg.map (LinearMap.toMatrixAlgEquiv b)) ((isNilpotent_toMatrix_iff b g).2 hg)

/-- Over a reduced commutative ring, adding a commuting nilpotent endomorphism of a finite free
module does not change the determinant. -/
theorem det_add_of_commute_of_isNilpotent {f g : Module.End R M} (hfg : Commute f g)
    (hg : IsNilpotent g) : (f + g).det = f.det := by
  let b := Free.chooseBasis R M
  rw [← det_toMatrix b, ← det_toMatrix b, map_add]
  exact Matrix.det_add_of_commute_of_isNilpotent
    (hfg.map (LinearMap.toMatrixAlgEquiv b)) ((isNilpotent_toMatrix_iff b g).2 hg)

end Reduced

section CommRing

open scoped TensorProduct

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M]

/-- On a finite projective module, $`\det(1 - X(f))` is a unit polynomial when {lean}`f` is
nilpotent. -/
theorem isUnit_projectiveCharpolyRev_of_isNilpotent {f : Module.End R M} (hf : IsNilpotent f) :
    IsUnit (projectiveCharpolyRev f) := by
  obtain ⟨k, hk⟩ := hf
  have hg : IsNilpotent (f.baseChange R[X]) := ⟨k, by rw [← baseChange_pow, hk, baseChange_zero]⟩
  rw [projectiveCharpolyRev_def]
  exact ((hg.smul (X : R[X])).isUnit_one_sub).map projectiveDet

/-- Over a reduced ring, a nilpotent endomorphism of a finite projective module has
$`\det(1 - X(f)) = 1`. Reducedness is needed: over $`K[\varepsilon]/(\varepsilon^2)` the nilpotent
scalar $`\varepsilon` on a line has $`\det(1 - X \varepsilon) = 1 - \varepsilon X`. -/
theorem projectiveCharpolyRev_eq_one_of_isNilpotent [IsReduced R] {f : Module.End R M}
    (hf : IsNilpotent f) : projectiveCharpolyRev f = 1 := by
  have hnil := (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.1
    (isUnit_projectiveCharpolyRev_of_isNilpotent hf)).2
  ext (_ | k)
  · simp
  · simpa [coeff_one] using (hnil (k + 1) k.succ_ne_zero).eq_zero

/-- *Constant rank from a unit Taylor coefficient.* Let $`f - \mu \cdot 1` be nilpotent with
$`\mu a = 1`. If the Taylor coefficient of order {lean}`h` at {lean}`a` of $`\det(1 - X(f))` is a
unit, then {lean}`M` has rank {lean}`h` at every point of $`\operatorname{Spec} R`. -/
theorem rankAtStalk_eq_of_isNilpotent_sub_smul (f : Module.End R M) {μ a : R} (hμa : μ * a = 1)
    (hf : IsNilpotent (f - μ • 1)) {h : ℕ}
    (hh : IsUnit ((taylor a (projectiveCharpolyRev f)).coeff h)) (p : PrimeSpectrum R) :
    rankAtStalk M p = h := by
  let k := p.asIdeal.ResidueField
  let φ := algebraMap R k
  have hg : IsNilpotent (f.baseChange k - φ μ • 1) := by
    obtain ⟨n, hn⟩ := hf
    refine ⟨n, ?_⟩
    rw [algebraMap_smul, ← baseChange_one R M, ← baseChange_smul, ← baseChange_sub,
      ← baseChange_pow, hn, baseChange_zero]
  -- in the residue field, `det (1 - X f)` is `(1 - μ X) ^ r` with `r` the rank at `p`
  have hQ : (projectiveCharpolyRev f).map φ = (1 - C (φ μ) * X) ^ finrank k (k ⊗[R] M) := by
    rw [← projectiveCharpolyRev_baseChange]
    exact projectiveCharpolyRev_eq_pow_of_isNilpotent_sub_smul _ _ hg
  have hlin : taylor (φ a) (1 - C (φ μ) * X) = C (-φ μ) * X := by
    have hC : C (φ μ) * C (φ a) = (1 : k[X]) := by rw [← C_mul, ← map_mul, hμa, map_one, C_1]
    rw [map_sub, taylor_one, taylor_mul, taylor_C, taylor_X, map_neg, C_1]
    linear_combination -hC
  have hc : φ ((taylor a (projectiveCharpolyRev f)).coeff h) =
      (taylor (φ a) ((projectiveCharpolyRev f).map φ)).coeff h := by
    rw [← coeff_map]
    simp [taylor_apply, map_comp]
  rw [hQ, taylor_pow, hlin, mul_pow, ← C_pow, coeff_C_mul_X_pow] at hc
  rw [rankAtStalk_eq]
  split_ifs at hc with hr
  · exact hr.symm
  · exact absurd hc (hh.map φ).ne_zero

/-- *The determinant at a good zero.* Let $`f - \mu \cdot 1` be nilpotent with $`\mu a = 1`. If the
Taylor coefficients at {lean}`a` of $`\det(1 - X(f))` vanish below order {lean}`h` and the one of
order {lean}`h` is a unit, then $`\det (1 - X f) = (1 - \mu X)^h`. The vanishing hypothesis is
needed: over $`R = K[\varepsilon]/(\varepsilon^2)`, the scalar $`f = \mu + \varepsilon` on {lean}`R`
has a unit Taylor coefficient of order one, but $`\det(1 - X f) = 1 - (\mu + \varepsilon) X`. -/
theorem projectiveCharpolyRev_eq_pow_of_isNilpotent_sub_smul_of_isUnit (f : Module.End R M)
    {μ a : R} (hμa : μ * a = 1) (hf : IsNilpotent (f - μ • 1)) {h : ℕ}
    (hlt : ∀ j < h, (taylor a (projectiveCharpolyRev f)).coeff j = 0)
    (hh : IsUnit ((taylor a (projectiveCharpolyRev f)).coeff h)) :
    projectiveCharpolyRev f = (1 - C μ * X) ^ h := by
  set Q := projectiveCharpolyRev f with hQdef
  set c := (taylor a Q).coeff h
  have hdeg : Q.natDegree ≤ h := natDegree_projectiveCharpolyRev_le
    (fun p ↦ (rankAtStalk_eq_of_isNilpotent_sub_smul f hμa hf hh p).le) f
  -- the Taylor expansion of `Q` at `a` has the single term `c (X - a) ^ h`
  have hT : taylor a Q = C c * X ^ h := by
    ext n
    rw [coeff_C_mul_X_pow]
    split_ifs with hn
    · rw [hn]
    · rcases lt_or_gt_of_ne hn with hn | hn
      · exact hlt n hn
      · exact coeff_eq_zero_of_natDegree_lt ((natDegree_taylor Q a).trans_le hdeg |>.trans_lt hn)
  have hQ : Q = C c * (X - C a) ^ h := by
    have := congrArg (taylor (-a)) hT
    rwa [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_C, taylor_X_pow, map_neg,
      ← sub_eq_add_neg] at this
  -- the normalisation `Q(0) = 1` determines `c`
  have h0 : c * (-a) ^ h = 1 := by
    have := coeff_projectiveCharpolyRev_zero f
    rw [← hQdef, hQ, coeff_zero_eq_eval_zero] at this
    simpa using this
  have hc : c = (-μ) ^ h := by
    calc c = c * ((-a) * (-μ)) ^ h := by rw [neg_mul_neg, mul_comm a μ, hμa, one_pow, mul_one]
      _ = c * (-a) ^ h * (-μ) ^ h := by rw [mul_pow, mul_assoc]
      _ = (-μ) ^ h := by rw [h0, one_mul]
  have hC : C μ * C a = (1 : R[X]) := by rw [← C_mul, hμa, C_1]
  rw [hQ, hc, C_pow, ← mul_pow, map_neg]
  congr 1
  linear_combination hC

end CommRing

end LinearMap
