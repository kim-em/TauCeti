/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.RingTheory.AdjoinRoot.Trace
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import scripts.DocRoles

set_option doc.verso true

/-!
# Weil powers of a monic polynomial

For a monic polynomial $`P` over a commutative ring $`R` and a natural number $`r`, the _Weil power_
{forward}`TauCeti.weilPower` applied to hP and $`r` is the characteristic polynomial of
multiplication by $`\operatorname{root}(P)^r` on {name}`AdjoinRoot` $`P`, in the power basis
{name}`AdjoinRoot.powerBasis'` applied to hP, and $`\operatorname{weilPowerSum}(hP, r)` is the trace
of that multiplication. Both are defined over $`R` without choosing roots. When $`P` splits over a
field $`K`, with roots $`\alpha_1, \ldots, \alpha_n` counted with multiplicity, the Weil power is
$`\prod_i (X - \alpha_i^r)` and the power sum is $`\sum_i \alpha_i^r`
({forward}`TauCeti.map_weilPower_of_splits`, {forward}`TauCeti.weilPowerSum_eq_of_splits`).

If $`P` is the characteristic polynomial of the Frobenius of a curve or an abelian variety over a
field with $`q` elements, then {forward}`TauCeti.weilPower` applied to hP and $`r` is that of the
Frobenius over the extension of degree $`r`, and for a curve $`q^r + 1` minus
{forward}`TauCeti.weilPowerSum` applied to hP and $`r` is its number of points over that extension.
On the polynomial side, the $`r`-th Weil power of a Weil $`q`-polynomial is a Weil
$`q^r`-polynomial, and conversely for positive $`r`
({forward}`TauCeti.isWeilPolynomial_weilPower_iff`).

## Main results

* {forward}`TauCeti.weilPower_eq_charpoly_companion_pow`, {forward}`TauCeti.weilPower_eq_resultant`:
  the Weil power is the characteristic polynomial of the $`r`-th power of the companion matrix of
  $`P`, and the resultant $`\operatorname{Res}_Y(P(Y), X - Y^r)`.
* {forward}`TauCeti.weilPower_one`, {forward}`TauCeti.weilPower_zero`: the first power is $`P` and
  the zeroth is $`(X - 1)^{\operatorname{natDegree}(P)}`.
* {forward}`TauCeti.weilPower_mul`, {forward}`TauCeti.weilPower_weilPower`: Weil powers are
  multiplicative in $`P` and compose by multiplying exponents.
* {forward}`TauCeti.aroots_weilPower`, {forward}`TauCeti.weilPowerSum_eq`: over an algebraically
  closed field the roots of the Weil power are the $`r`-th powers of the roots of $`P`, and the
  power sum is their sum, with multiplicity.
* {forward}`TauCeti.prod_nthRootsFinset_comp_weilPower`: for $`0 < r`,
  $`\prod_{\mu^r = 1} P(\mu X) = (-1)^{(r - 1) n} P^{(r)}(X^r)` over any field containing a
  primitive $`r`-th root of unity, such as $`\mathbb{C}`, where $`n = \operatorname{natDegree}(P)`.
* {forward}`TauCeti.isWeilPolynomial_weilPower_iff`: for $`0 < r`, the Weil power is a Weil
  $`q^r`-polynomial exactly when $`P` is a Weil $`q`-polynomial.

## References

* W. C. Waterhouse, _Abelian varieties over finite fields_, Ann. Sci. École Norm. Sup. (4) 2
  (1969), Chapter 2.
* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., Graduate Texts in Mathematics
  254, Springer (2009), §5.1 (the $`L`-polynomial of a constant field extension).
-/

public section

namespace TauCeti

open Polynomial

variable {R : Type*} [CommRing R] {P : R[X]}

/-- The {lean}`r`-th Weil power of a monic polynomial {lean}`P`: the characteristic polynomial of
multiplication by $`\operatorname{root}(P)^r` on {lean}`AdjoinRoot P`, in the power basis
{lean}`AdjoinRoot.powerBasis' hP`. Its roots are the {lean}`r`-th powers of the roots of {lean}`P`,
with multiplicity ({forward}`aroots_weilPower`). -/
noncomputable def weilPower (hP : P.Monic) (r : ℕ) : R[X] :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hP).basis (AdjoinRoot.root P ^ r)).charpoly

/-- The {lean}`r`-th power sum of the roots of a monic polynomial {lean}`P`: the trace of
multiplication by $`\operatorname{root}(P)^r` on {lean}`AdjoinRoot P`. It is the sum of the
{lean}`r`-th powers of the roots of {lean}`P`, with multiplicity ({forward}`weilPowerSum_eq`). -/
noncomputable def weilPowerSum (hP : P.Monic) (r : ℕ) : R :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hP).basis (AdjoinRoot.root P ^ r)).trace

/-- The defining formula of {name}`weilPower`. -/
theorem weilPower_def (hP : P.Monic) (r : ℕ) :
    weilPower hP r =
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hP).basis
        (AdjoinRoot.root P ^ r)).charpoly := by
  rw [weilPower]

/-- The defining formula of {name}`weilPowerSum`. -/
theorem weilPowerSum_def (hP : P.Monic) (r : ℕ) :
    weilPowerSum hP r =
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hP).basis
        (AdjoinRoot.root P ^ r)).trace := by
  rw [weilPowerSum]

/-- The Weil power is the characteristic polynomial of the {lean}`r`-th power of the companion
matrix of {lean}`P`. -/
theorem weilPower_eq_charpoly_companion_pow (hP : P.Monic) (r : ℕ) :
    weilPower hP r = (P.companion ^ r).charpoly := by
  rw [weilPower, map_pow, leftMulMatrix_root_eq_companion hP]
  -- The two sides differ only in the index type `Fin (powerBasis' hP).dim` of the matrix, which is
  -- `Fin P.natDegree` by definition of `AdjoinRoot.powerBasis'`.
  rfl

/-- The power sum is the algebra trace of $`\operatorname{root}(P)^r` in {lean}`AdjoinRoot P` over
{lean}`R`. -/
theorem weilPowerSum_eq_trace (hP : P.Monic) (r : ℕ) :
    weilPowerSum hP r = Algebra.trace R (AdjoinRoot P) (AdjoinRoot.root P ^ r) := by
  classical
  rw [weilPowerSum, Algebra.trace_eq_matrix_trace (AdjoinRoot.powerBasis' hP).basis]

/-- The power sum is the trace of the {lean}`r`-th power of the companion matrix of {lean}`P`. -/
theorem weilPowerSum_eq_trace_companion_pow (hP : P.Monic) (r : ℕ) :
    weilPowerSum hP r = (P.companion ^ r).trace := by
  rw [weilPowerSum_eq_trace, ← AdjoinRoot.mk_X, ← map_pow,
    AdjoinRoot.trace_mk_eq_trace_aeval_companion hP, aeval_X_pow]

/-- The first Weil power of {lean}`P` is {lean}`P`. -/
@[simp]
theorem weilPower_one (hP : P.Monic) : weilPower hP 1 = P := by
  rw [weilPower_eq_charpoly_companion_pow, pow_one, charpoly_companion hP]

/-- The zeroth Weil power of {lean}`P` is $`(X - 1)^{\operatorname{natDegree}(P)}`. -/
@[simp]
theorem weilPower_zero (hP : P.Monic) : weilPower hP 0 = (X - 1) ^ P.natDegree := by
  rw [weilPower_eq_charpoly_companion_pow, pow_zero, Matrix.charpoly_one, Fintype.card_fin]

/-- The Weil powers of a monic polynomial are monic. -/
theorem monic_weilPower (hP : P.Monic) (r : ℕ) : (weilPower hP r).Monic :=
  Matrix.charpoly_monic _

/-- The Weil powers of {lean}`P` have the degree of {lean}`P`. -/
@[simp]
theorem natDegree_weilPower (hP : P.Monic) (r : ℕ) :
    (weilPower hP r).natDegree = P.natDegree := by
  cases subsingleton_or_nontrivial R
  · simp only [natDegree_of_subsingleton]
  · rw [weilPower_eq_charpoly_companion_pow, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- The zeroth power sum of {lean}`P` is its degree. -/
@[simp]
theorem weilPowerSum_zero (hP : P.Monic) : weilPowerSum hP 0 = P.natDegree := by
  rw [weilPowerSum_eq_trace_companion_pow, pow_zero, Matrix.trace_one, Fintype.card_fin]

/-- The power sum is minus the next-to-leading coefficient of the Weil power. -/
theorem weilPowerSum_eq_neg_nextCoeff (hP : P.Monic) (r : ℕ) :
    weilPowerSum hP r = -(weilPower hP r).nextCoeff := by
  rw [weilPowerSum_eq_trace_companion_pow, weilPower_eq_charpoly_companion_pow,
    Matrix.trace_eq_neg_charpoly_nextCoeff]

/-- The first power sum of {lean}`P` is minus its next-to-leading coefficient. -/
@[simp]
theorem weilPowerSum_one (hP : P.Monic) : weilPowerSum hP 1 = -P.nextCoeff := by
  rw [weilPowerSum_eq_neg_nextCoeff, weilPower_one]

/-- *The Weil power as a resultant.* The {lean}`r`-th Weil power of {lean}`P` is
$`\operatorname{Res}_Y(P(Y), X - Y^r)`, computed in $`R[X][Y]` with degree bounds
{lean}`natDegree P` and {lean}`r`. -/
theorem weilPower_eq_resultant (hP : P.Monic) (r : ℕ) :
    weilPower hP r = (P.map C).resultant (C X - (X ^ r : R[X]).map C) P.natDegree r := by
  rw [weilPower_eq_charpoly_companion_pow, ← aeval_X_pow (R := R),
    Matrix.charpoly_aeval_eq_resultant _ _ (natDegree_X_pow_le r), charpoly_companion hP,
    Fintype.card_fin]

/-- *Composition of Weil powers.* The {lean}`s`-th Weil power of the {lean}`r`-th Weil power of
{lean}`P` is its $`r \cdot s`-th Weil power. -/
@[simp]
theorem weilPower_weilPower (hP : P.Monic) (r s : ℕ) :
    weilPower (monic_weilPower hP r) s = weilPower hP (r * s) := by
  rw [weilPower_eq_resultant, natDegree_weilPower, weilPower_eq_charpoly_companion_pow hP (r * s),
    pow_mul, ← aeval_X_pow (R := R) (x := P.companion ^ r),
    Matrix.charpoly_aeval_eq_resultant _ _ (natDegree_X_pow_le s),
    ← weilPower_eq_charpoly_companion_pow, Fintype.card_fin]

/-- *Weil powers are multiplicative.* The {lean}`r`-th Weil power of a product of monic polynomials
is the product of their {lean}`r`-th Weil powers. -/
@[simp]
theorem weilPower_mul {Q : R[X]} (hP : P.Monic) (hQ : Q.Monic) (r : ℕ) :
    weilPower (hP.mul hQ) r = weilPower hP r * weilPower hQ r := by
  nontriviality R
  have hdeg : (C X - (X ^ r : R[X]).map C).natDegree ≤ r :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_map_le.trans (natDegree_X_pow_le r)))
  have hmap (S : R[X]) : (S.map (C : R →+* R[X])).natDegree = S.natDegree :=
    natDegree_map_eq_of_injective C_injective S
  rw [weilPower_eq_resultant, weilPower_eq_resultant, weilPower_eq_resultant, hP.natDegree_mul hQ,
    Polynomial.map_mul, ← hmap P, ← hmap Q, resultant_mul_left _ _ _ _ hdeg]

/-- The power sum of the {lean}`r`-th Weil power of {lean}`P` at {lean}`s` is the power sum of
{lean}`P` at $`r \cdot s`. -/
@[simp]
theorem weilPowerSum_weilPower (hP : P.Monic) (r s : ℕ) :
    weilPowerSum (monic_weilPower hP r) s = weilPowerSum hP (r * s) := by
  rw [weilPowerSum_eq_neg_nextCoeff, weilPowerSum_eq_neg_nextCoeff, weilPower_weilPower]

/-- Power sums are additive: the power sum of a product of monic polynomials is the sum of their
power sums. -/
@[simp]
theorem weilPowerSum_mul {Q : R[X]} (hP : P.Monic) (hQ : Q.Monic) (r : ℕ) :
    weilPowerSum (hP.mul hQ) r = weilPowerSum hP r + weilPowerSum hQ r := by
  rw [weilPowerSum_eq_trace, weilPowerSum_eq_trace, weilPowerSum_eq_trace,
    AdjoinRoot.trace_root_pow_mul hP hQ]

/-- *Base change of Weil powers.* Mapping the {lean}`r`-th Weil power of {lean}`P` along a ring
homomorphism {lean}`f` gives the {lean}`r`-th Weil power of the image of {lean}`P`. -/
@[simp]
theorem map_weilPower {S : Type*} [CommRing S] (f : R →+* S) (hP : P.Monic) (r : ℕ) :
    (weilPower hP r).map f = weilPower (hP.map f) r := by
  nontriviality S
  rw [weilPower_eq_charpoly_companion_pow, weilPower_eq_charpoly_companion_pow,
    ← Matrix.charpoly_map, Matrix.map_pow, map_companion hP, ← Matrix.coe_reindexAlgEquiv S S,
    ← map_pow, Matrix.coe_reindexAlgEquiv, Matrix.charpoly_reindex]

/-- *Base change of power sums.* Mapping the {lean}`r`-th power sum of {lean}`P` along a ring
homomorphism {lean}`f` gives the {lean}`r`-th power sum of the image of {lean}`P`. -/
@[simp]
theorem map_weilPowerSum {S : Type*} [CommRing S] (f : R →+* S) (hP : P.Monic) (r : ℕ) :
    f (weilPowerSum hP r) = weilPowerSum (hP.map f) r := by
  nontriviality S
  rw [weilPowerSum_eq_neg_nextCoeff, weilPowerSum_eq_neg_nextCoeff, ← map_weilPower, map_neg,
    nextCoeff_map_eq_of_isUnit_leadingCoeff f (by simp [monic_weilPower hP r])]

section Roots

variable {K : Type*} [Field K] [Algebra R K]

/-- If {lean}`P` splits over a field {lean}`K`, the {lean}`r`-th Weil power of {lean}`P` splits over
{lean}`K` as $`\prod (X - \alpha^r)`, the product running over the roots $`\alpha` of {lean}`P` in
{lean}`K` with multiplicity. -/
theorem map_weilPower_of_splits (hP : P.Monic) (hs : (P.map (algebraMap R K)).Splits) (r : ℕ) :
    (weilPower hP r).map (algebraMap R K) = ((P.aroots K).map fun α ↦ X - C (α ^ r)).prod := by
  have hc : (P.companion.map (algebraMap R K)).charpoly = P.map (algebraMap R K) := by
    rw [Matrix.charpoly_map, charpoly_companion hP]
  rw [weilPower_eq_charpoly_companion_pow, ← Matrix.charpoly_map, Matrix.map_pow,
    ← aeval_X_pow (R := K), Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits (hc ▸ hs), hc,
    aroots_def]
  simp

/-- If {lean}`P` splits over a field {lean}`K`, the roots in {lean}`K` of the {lean}`r`-th Weil
power of {lean}`P` are the {lean}`r`-th powers of the roots of {lean}`P`, with multiplicity. -/
theorem aroots_weilPower_of_splits (hP : P.Monic) (hs : (P.map (algebraMap R K)).Splits)
    (r : ℕ) : (weilPower hP r).aroots K = (P.aroots K).map (· ^ r) := by
  have h := roots_multiset_prod_X_sub_C ((P.aroots K).map (· ^ r))
  rw [Multiset.map_map, Function.comp_def] at h
  rw [aroots_def, map_weilPower_of_splits hP hs, h]

/-- If {lean}`P` splits over a field {lean}`K`, the {lean}`r`-th power sum of {lean}`P` is the sum
in {lean}`K` of the {lean}`r`-th powers of the roots of {lean}`P`, with multiplicity. -/
theorem weilPowerSum_eq_of_splits (hP : P.Monic) (hs : (P.map (algebraMap R K)).Splits)
    (r : ℕ) : algebraMap R K (weilPowerSum hP r) = ((P.aroots K).map (· ^ r)).sum := by
  rw [weilPowerSum_eq_trace, ← AdjoinRoot.mk_X, ← map_pow,
    AdjoinRoot.map_trace_mk_eq_sum_roots_of_splits _ hP hs, aroots_def]
  simp

/-- *The Weil power and roots of unity.* If a field {lean}`K` contains a primitive {lean}`r`-th root
of unity, with $`0 < r`, then $`\prod_{\mu^r = 1} P(\mu X) = (-1)^{(r - 1) n} P^{(r)}(X^r)` over
{lean}`K`, where $`n` is the degree of {lean}`P` and $`P^{(r)}` its {lean}`r`-th Weil power. Over
$`\mathbb{C}`, take $`\zeta = \exp(2 \pi i / r)` ({name}`Complex.isPrimitiveRoot_exp`). -/
theorem prod_nthRootsFinset_comp_weilPower (hP : P.Monic) {r : ℕ} (hr : 0 < r) {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) :
    ∏ μ ∈ nthRootsFinset r (1 : K), (P.map (algebraMap R K)).comp (C μ * X) =
      (-1) ^ ((r - 1) * P.natDegree) * ((weilPower hP r).map (algebraMap R K)).comp (X ^ r) := by
  -- First prove the identity over an algebraic closure `L` of `K`, where `P` splits, root by root.
  let L := AlgebraicClosure K
  have hs : (P.map (algebraMap R L)).Splits := IsAlgClosed.splits _
  have hη := hζ.map_of_injective (algebraMap K L).injective
  have split : ∏ μ ∈ nthRootsFinset r (1 : L), (P.map (algebraMap R L)).comp (C μ * X) =
      (-1) ^ ((r - 1) * P.natDegree) * ((weilPower hP r).map (algebraMap R L)).comp (X ^ r) := by
    have hcard : Multiset.card (P.aroots L) = P.natDegree := by
      rw [aroots_def, ← hs.natDegree_eq_card_roots, hP.natDegree_map]
    rw [map_weilPower_of_splits hP hs, hs.eq_prod_roots_of_monic (hP.map _), ← aroots_def, ← hcard]
    exact hη.prod_nthRootsFinset_multiset_prod_comp hr _
  -- Then descend to `K`, comparing both products as products over `μ = ζ ^ j`.
  have hi : (algebraMap K L).comp (algebraMap R K) = algebraMap R L :=
    (IsScalarTower.algebraMap_eq _ _ _).symm
  rw [hη.prod_nthRootsFinset_eq_prod_range] at split
  apply map_injective (algebraMap K L) (algebraMap K L).injective
  rw [hζ.prod_nthRootsFinset_eq_prod_range]
  simp only [Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_pow,
    Polynomial.map_neg, Polynomial.map_one, Polynomial.map_map, hi, Polynomial.map_C,
    Polynomial.map_X, map_pow] at split ⊢
  exact split

variable [IsAlgClosed K]

/-- Over an algebraically closed field {lean}`K`, the roots of the {lean}`r`-th Weil power of
{lean}`P` are the {lean}`r`-th powers of the roots of {lean}`P`, with multiplicity. -/
@[simp]
theorem aroots_weilPower (hP : P.Monic) (r : ℕ) :
    (weilPower hP r).aroots K = (P.aroots K).map (· ^ r) :=
  aroots_weilPower_of_splits hP (IsAlgClosed.splits _) r

/-- Over an algebraically closed field {lean}`K`, the {lean}`r`-th power sum of {lean}`P` is the sum
of the {lean}`r`-th powers of the roots of {lean}`P`, with multiplicity. -/
theorem weilPowerSum_eq (hP : P.Monic) (r : ℕ) :
    algebraMap R K (weilPowerSum hP r) = ((P.aroots K).map (· ^ r)).sum :=
  weilPowerSum_eq_of_splits hP (IsAlgClosed.splits _) r

end Roots

/-- The {lean}`r`-th Weil power of a Weil {lean}`q`-polynomial is a Weil $`q^r`-polynomial. -/
theorem IsWeilPolynomial.weilPower {q : ℕ} {P : ℤ[X]} (h : IsWeilPolynomial q P) (r : ℕ) :
    IsWeilPolynomial (q ^ r) (TauCeti.weilPower h.monic r) := by
  refine ⟨monic_weilPower h.monic r, fun z hz ↦ ?_⟩
  rw [aroots_weilPower (K := ℂ)] at hz
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hz
  rw [norm_pow, h.norm_eq_of_mem_aroots hα, Nat.cast_pow, Real.sqrt_pow_eq_rpow (Nat.cast_nonneg q),
    Real.pow_sqrt_eq_rpow (Nat.cast_nonneg q)]

/-- *Weil powers of Weil polynomials.* For $`0 < r`, the {lean}`r`-th Weil power of a monic integer
polynomial {lean}`P` is a Weil $`q^r`-polynomial if and only if {lean}`P` is a Weil
{lean}`q`-polynomial. -/
theorem isWeilPolynomial_weilPower_iff {q : ℕ} {P : ℤ[X]} (hP : P.Monic) {r : ℕ}
    (hr : 0 < r) :
    IsWeilPolynomial (q ^ r) (weilPower hP r) ↔ IsWeilPolynomial q P := by
  refine ⟨fun h ↦ ⟨hP, fun z hz ↦ ?_⟩, fun h ↦ h.weilPower r⟩
  have hz' : z ^ r ∈ (weilPower hP r).aroots ℂ := by
    rw [aroots_weilPower (K := ℂ)]
    exact Multiset.mem_map_of_mem _ hz
  have := h.norm_eq_of_mem_aroots hz'
  rwa [norm_pow, Nat.cast_pow, Real.sqrt_pow_eq_rpow (Nat.cast_nonneg q),
    ← Real.pow_sqrt_eq_rpow (Nat.cast_nonneg q),
    pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg _) hr.ne'] at this

end TauCeti
