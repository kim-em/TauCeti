/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import Mathlib.Algebra.Group.Torsion
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import scripts.DocRoles

set_option doc.verso true

/-!
# One-row bideterminants, Gram matrix, hook number, and multinomial span

When a Young diagram $`\mu` has at most one row ($`\operatorname{colLen}(\mu, 0) \le 1`), every
column minor of a filling $`T` is a $`1 \times 1` determinant, so
$`\operatorname{bideterminant}(R, \mu, h\mu, T)` is a single monomial in the first column of
variables with exponent {forward_lean (ns := TauCeti.DualWeylModule)}`rowEntryCount μ T a` at
$`(a, 0)` ({forward}`TauCeti.DualWeylModule.bideterminant_eq_monomial_of_colLen_le_one`). Its Fock
(jet) pairing with another one-row bideterminant is
{forward_lean (ns := TauCeti.DualWeylModule)}`∏ a, Nat.factorial (rowEntryCount μ T a)` when the
row-multiplicity vectors agree and $`0` otherwise
({forward}`TauCeti.DualWeylModule.jetPairing_bideterminant_of_colLen_le_one`).

Expanding the one-row Weyl kernel
$`\left(\sum_a y_{a,0} \, x_{a,0}\right)^{\operatorname{rowLen}(\mu, 0)}` by the multinomial theorem
and applying {name}`TauCeti.DualWeylModule.gramMatrix_eq_iff` shows that
$`\operatorname{gramMatrix}(R, N, \mu)` is diagonal with diagonal entries
{forward_lean (ns := TauCeti.DualWeylModule)}`Nat.multinomial Finset.univ (rowEntryCount μ (ssytFilling U))`
({forward}`TauCeti.DualWeylModule.gramMatrix_of_colLen_le_one`). Consequently:
* the one-row hook number equals $`\operatorname{rowLen}(\mu, 0)!`
  ({forward}`TauCeti.DualWeylModule.jetPairing_bideterminant_highest_of_colLen_le_one`);
* pairing $`P_{\mu}(\xi) := \sum_U (\operatorname{gramMatrix}(R, N, \mu) *_{v} \xi)(U) \bullet b_U`
  against $`b_V` recovers $`\operatorname{rowLen}(\mu, 0)! \cdot \xi(V)`
  ({forward}`TauCeti.DualWeylModule.jetPairing_sum_gramMatrix_mulVec_bideterminant_of_colLen_le_one`);
* over an additively torsion-free commutative ring $`R` with a subring $`A`, $`P_{\mu}(\xi)` lies in
  the $`A`-span of the multinomial-weighted standard bideterminants iff every coordinate $`\xi U`
  lies in $`A` ({forward}`TauCeti.DualWeylModule.mem_span_multinomial_bideterminant_iff`).

## Main definitions

* {forward}`TauCeti.DualWeylModule.rowEntryCount`: multiplicity of row index $`a` of type
  {forward_lean}`Fin N` in row $`0` of $`T`.

## Main results

* {forward}`TauCeti.DualWeylModule.rowEntryCount_def`: defining formula for
  {forward (full := TauCeti.DualWeylModule.rowEntryCount)}`rowEntryCount`.
* {forward}`TauCeti.DualWeylModule.sum_rowEntryCount`:
  {forward_lean (ns := TauCeti.DualWeylModule)}`∑ a, rowEntryCount μ T a = μ.rowLen 0`.
* {forward}`TauCeti.DualWeylModule.rowEntryCount_ssytFilling`:
  {forward (full := TauCeti.DualWeylModule.rowEntryCount)}`rowEntryCount` agrees with
  {name}`SemistandardYoungTableau.content` on one-row tableaux.
* {forward}`TauCeti.DualWeylModule.bideterminant_eq_monomial_of_colLen_le_one`: one-row
  bideterminant as a monomial.
* {forward}`TauCeti.DualWeylModule.rowEntryCount_ssytFilling_injective`: injectivity of
  {forward (full := TauCeti.DualWeylModule.rowEntryCount)}`rowEntryCount` on one-row
  {forward_lean (ns := TauCeti.DualWeylModule)}`BoundedSSYT`.
* {forward}`TauCeti.DualWeylModule.jetPairing_bideterminant_of_colLen_le_one`: one-row Fock pairing.
* {forward}`TauCeti.DualWeylModule.jetPairing_bideterminant_highest_of_colLen_le_one`: one-row hook
  number.
* {forward}`TauCeti.DualWeylModule.weylKernel_of_colLen_le_one`: one-row Weyl kernel as a power of a
  dot product.
* {forward}`TauCeti.DualWeylModule.exists_boundedSSYT_rowEntryCount_eq`: every composition of
  $`\operatorname{rowLen}(\mu, 0)` arises as the first-row multiplicities of a one-row
  {forward_lean (ns := TauCeti.DualWeylModule)}`BoundedSSYT`.
* {forward}`TauCeti.DualWeylModule.gramMatrix_of_colLen_le_one`: one-row Gram matrix is diagonal
  with multinomial entries.
* {forward}`TauCeti.DualWeylModule.jetPairing_sum_gramMatrix_mulVec_bideterminant_of_colLen_le_one`:
  one-row Fock pairing of $`P_{\mu}(\xi)` against $`b_V` equals
  $`\operatorname{rowLen}(\mu, 0)! \cdot \xi(V)`.
* {forward}`TauCeti.DualWeylModule.mem_span_multinomial_bideterminant_iff`: $`P_{\mu}(\xi)` lies in
  the $`A`-span of the multinomial-weighted standard bideterminants iff every coordinate $`\xi U`
  lies in $`A`.

## References

* J. C. Jantzen, _Representations of algebraic groups_, 2nd ed., Math. Surveys Monogr. *107*,
  Amer. Math. Soc. (2003): the contravariant form on Weyl modules.

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC),
[src/Lib/GLn/SchurModule/GramMatrix.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/GLn/SchurModule/GramMatrix.lean)
(the source's one-row tableau-polynomial product lemma, the source's one-row hook-number lemma, the
source's multinomial-monomial span membership lemma).
-/

public section

open MvPolynomial Finset Nat Matrix

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} {N n : ℕ}

/-- The multiplicity of row index {lean}`a : Fin N` in the first row of a filling {lean}`T` of
{lean}`μ`. -/
def rowEntryCount (μ : YoungDiagram) (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (a : Fin N) : ℕ :=
  (Finset.univ.filter fun j : Fin (μ.rowLen 0) ↦
    T 0 j (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt) = a).card

/-- Defining formula for {name}`rowEntryCount`. -/
theorem rowEntryCount_def (μ : YoungDiagram) (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (a : Fin N) :
    rowEntryCount μ T a = (Finset.univ.filter fun j : Fin (μ.rowLen 0) ↦
      T 0 j (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt) = a).card :=
  (rfl)

/-- The first-row entry multiplicities of any filling {lean}`T` sum to {lean}`μ.rowLen 0`. -/
@[simp]
theorem sum_rowEntryCount (μ : YoungDiagram) (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    ∑ a : Fin N, rowEntryCount μ T a = μ.rowLen 0 := by
  simpa [rowEntryCount_def] using (Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
    (t := Finset.univ) (f := fun j : Fin (μ.rowLen 0) ↦
      T 0 j (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- For a one-row Young diagram, {name}`rowEntryCount` of a bounded semistandard tableau agrees with
{name}`SemistandardYoungTableau.content`. -/
theorem rowEntryCount_ssytFilling {μ : YoungDiagram} (hrow : μ.colLen 0 ≤ 1)
    (U : BoundedSSYT N μ) (a : Fin N) :
    rowEntryCount μ (ssytFilling U) a = SemistandardYoungTableau.content U.val a := by
  rw [← BoundedSSYT.weight_apply, BoundedSSYT.weight_apply_eq_count hrow,
    BoundedSSYT.rowMultiset_def, Multiset.count_map]
  simp [rowEntryCount_def, Finset.card, Finset.filter_val, Fin.ext_iff, eq_comm]

variable (R) in
/-- For a Young diagram with at most one row ({lean}`μ.colLen 0 ≤ 1`),
{lean}`bideterminant R μ hμ T` is the first-column monomial with exponent
{forward_lean}`rowEntryCount μ T a` at $`(a, 0)`. -/
theorem bideterminant_eq_monomial_of_colLen_le_one [CommRing R] {μ : YoungDiagram}
    (hrow : μ.colLen 0 ≤ 1) (hμ : μ.colLen 0 ≤ n) (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    bideterminant R μ hμ T =
      monomial (Finsupp.equivFunOnFinite.symm fun p : Fin N × Fin n ↦
        if (p.snd : ℕ) = 0 then rowEntryCount μ T p.fst else 0) 1 := by
  have hexp : (∑ j : Fin (μ.rowLen 0), Finsupp.single
      (T 0 j (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt),
        ⟨0, lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
          (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt))
          ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ)⟩) 1) =
      Finsupp.equivFunOnFinite.symm fun p : Fin N × Fin n ↦
        if (p.snd : ℕ) = 0 then rowEntryCount μ T p.fst else 0 := by
    refine Finsupp.ext fun ⟨a, b⟩ ↦ ?_
    by_cases hp : (b : ℕ) = 0
    · simp [Finsupp.single_apply, Fin.ext_iff, hp, rowEntryCount_def, eq_comm]
    · simp [Fin.ext_iff, hp]
  rw [← hexp, bideterminant_eq_prod_univ, MvPolynomial.monomial_sum_one]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hcol : μ.colLen j = 1 := YoungDiagram.colLen_eq_one_of_colLen_le_one hrow j.isLt
  have : Unique (Fin (μ.colLen j)) := hcol ▸ inferInstance
  have hdef : ((default : Fin (μ.colLen j)) : ℕ) = 0 := by
    have := (default : Fin (μ.colLen j)).isLt; omega
  rw [columnMinor_def, Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_unique]
  simp only [Matrix.submatrix_apply, Matrix.mvPolynomialX_apply, MvPolynomial.X, hdef]
  congr 3
  exact Prod.ext rfl (Fin.ext (by simp [hdef]))

/-- For a one-row Young diagram, a bounded semistandard tableau is uniquely determined by its
first-row entry multiplicities. -/
theorem rowEntryCount_ssytFilling_injective {μ : YoungDiagram} (hrow : μ.colLen 0 ≤ 1) :
    Function.Injective fun U : BoundedSSYT N μ ↦ rowEntryCount μ (ssytFilling U) := by
  intro U V h
  refine (BoundedSSYT.rowMultisetEquiv hrow).injective (Sym.ext (Multiset.ext.mpr fun a ↦ ?_))
  have h' := congrFun h a
  simp only [rowEntryCount_ssytFilling hrow, ← BoundedSSYT.weight_apply,
    BoundedSSYT.weight_apply_eq_count hrow] at h'
  simpa only [BoundedSSYT.rowMultisetEquiv_apply_coe] using h'

variable (R) in
/-- Exact Fock pairing of two one-row bideterminants: {lean}`∏ a, (rowEntryCount μ T a)!` when their
first-row multiplicities agree, and $`0` otherwise. -/
theorem jetPairing_bideterminant_of_colLen_le_one [CommRing R] {μ : YoungDiagram}
    (hrow : μ.colLen 0 ≤ 1) (hμ : μ.colLen 0 ≤ n) (T T' : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    jetPairing (bideterminant R μ hμ T)
      (bideterminant R μ hμ T' : MvPowerSeries (Fin N × Fin n) R) =
      if rowEntryCount μ T = rowEntryCount μ T' then
        ∏ a : Fin N, ((rowEntryCount μ T a)! : R)
      else 0 := by
  rw [bideterminant_eq_monomial_of_colLen_le_one R hrow hμ T,
    bideterminant_eq_monomial_of_colLen_le_one R hrow hμ T',
    jetPairing_monomial, MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial]
  by_cases hc : rowEntryCount μ T = rowEntryCount μ T'
  · simp only [hc, ↓reduceIte, one_mul, mul_one]
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    by_cases hn : 0 < n
    · rw [Finset.prod_eq_single ⟨0, hn⟩ (fun b _ hb ↦ by simp [Fin.ext_iff.not.mp hb]) (by simp)]
      simp
    · obtain rfl : n = 0 := by omega
      simp [rowEntryCount_def, YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)]
  · have hne : (Finsupp.equivFunOnFinite.symm fun p : Fin N × Fin n ↦
        if (p.snd : ℕ) = 0 then rowEntryCount μ T p.fst else 0) ≠
      Finsupp.equivFunOnFinite.symm fun p : Fin N × Fin n ↦
        if (p.snd : ℕ) = 0 then rowEntryCount μ T' p.fst else 0 := fun h ↦ hc <| funext fun a ↦ by
      by_cases hn : 0 < n
      · simpa using DFunLike.congr_fun h (a, ⟨0, hn⟩)
      · have h0 : μ.rowLen 0 = 0 := YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)
        simp [rowEntryCount_def, h0]
    simp [hne, hc]

variable (R) in
/-- *One-row hook number.* For {lean}`μ.colLen 0 ≤ 1`, the Fock self-pairing of the highest-weight
bideterminant equals {lean}`(μ.rowLen 0)!`. -/
theorem jetPairing_bideterminant_highest_of_colLen_le_one [CommRing R] {μ : YoungDiagram}
    (hrow : μ.colLen 0 ≤ 1) (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    jetPairing (bideterminant R μ hμ fun i j hij ↦
        ⟨i, (YoungDiagram.mem_iff_lt_colLen.mp hij).trans_le
          ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hN)⟩)
      ((bideterminant R μ hμ fun i j hij ↦
        ⟨i, (YoungDiagram.mem_iff_lt_colLen.mp hij).trans_le
          ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hN)⟩ : MvPolynomial (Fin N × Fin n) R) :
        MvPowerSeries (Fin N × Fin n) R) = ((μ.rowLen 0)! : R) := by
  rw [jetPairing_bideterminant_of_colLen_le_one R hrow hμ, ite_eq_left rfl]
  by_cases h0 : 0 < N
  · rw [Finset.prod_eq_single ⟨0, h0⟩ (fun a _ ha ↦ by
      have ha' : (0 : ℕ) ≠ a.val := fun h ↦ ha (Fin.ext h.symm)
      simp [rowEntryCount_def, Fin.ext_iff, ha']) (by simp)]
    simp [rowEntryCount_def]
  · obtain rfl : N = 0 := by omega
    simp [YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)]

variable (R) in
/-- For a Young diagram with at most one row ({lean}`μ.colLen 0 ≤ 1`), the Weyl kernel of two
$`N \times 1` matrices is the {lean}`μ.rowLen 0`-th power of the dot product of their columns. -/
theorem weylKernel_of_colLen_le_one [CommRing R] {μ : YoungDiagram} (hrow : μ.colLen 0 ≤ 1)
    (x y : Matrix (Fin N) (Fin 1) R) :
    weylKernel μ hrow x y = (∑ a : Fin N, y a 0 * x a 0) ^ (μ.rowLen 0) := by
  rw [weylKernel_def, Finset.prod_eq_pow_card (b := ∑ a : Fin N, y a 0 * x a 0)]
  · simp
  · intro j _
    have hcol : μ.colLen j = 1 := YoungDiagram.colLen_eq_one_of_colLen_le_one hrow j.isLt
    have : Unique (Fin (μ.colLen j)) := hcol ▸ inferInstance
    rw [Matrix.det_unique]
    simp [Matrix.mul_apply, Fin.eq_zero]

/-- Every multiplicity vector {lean}`c : Fin N → ℕ` summing to {lean}`μ.rowLen 0` is realized as the
first-row entry counts of a bounded semistandard Young tableau when {lean}`μ.colLen 0 ≤ 1`. -/
theorem exists_boundedSSYT_rowEntryCount_eq {μ : YoungDiagram} (hrow : μ.colLen 0 ≤ 1)
    {c : Fin N → ℕ} (hc : ∑ a : Fin N, c a = μ.rowLen 0) :
    ∃ U : BoundedSSYT N μ, rowEntryCount μ (ssytFilling U) = c := by
  let s : Multiset (Fin N) := ∑ a : Fin N, c a • ({a} : Multiset (Fin N))
  have hs : Multiset.card s = μ.rowLen 0 := by simp [s, hc]
  refine ⟨BoundedSSYT.ofRowMultiset hrow s hs, funext fun a ↦ ?_⟩
  rw [rowEntryCount_ssytFilling hrow, ← BoundedSSYT.weight_apply,
    BoundedSSYT.weight_apply_eq_count hrow, BoundedSSYT.rowMultiset_ofRowMultiset]
  simp [s, Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]

variable (R) in
/-- *One-row Gram matrix.* For a Young diagram {lean}`μ` with at most one row
({lean}`μ.colLen 0 ≤ 1`), {lean}`gramMatrix R N μ` is diagonal with diagonal entries given by the
multinomial coefficients of the first-row entry multiplicities. -/
theorem gramMatrix_of_colLen_le_one [CommRing R] {μ : YoungDiagram}
    [DecidableEq (BoundedSSYT N μ)] (hrow : μ.colLen 0 ≤ 1) :
    gramMatrix R N μ = Matrix.diagonal fun U : BoundedSSYT N μ ↦
      (Nat.multinomial Finset.univ (rowEntryCount μ (ssytFilling U)) : R) := by
  suffices hℤ : gramMatrix ℤ N μ = Matrix.diagonal fun U : BoundedSSYT N μ ↦
      (Nat.multinomial Finset.univ (rowEntryCount μ (ssytFilling U)) : ℤ) by
    rw [← gramMatrix_map (Int.castRingHom R), hℤ, Matrix.diagonal_map (map_zero _)]
    congr 1; ext U; simp
  rw [gramMatrix_eq_iff (R := ℤ) (n := 1) hrow]
  intro x y
  have hev (z : Matrix (Fin N) (Fin 1) ℤ) (U : BoundedSSYT N μ) :
      evalVector μ hrow z U = ∏ a : Fin N, (z a 0) ^ (rowEntryCount μ (ssytFilling U) a) := by
    rw [evalVector_apply, bideterminant_eq_monomial_of_colLen_le_one ℤ hrow hrow,
      MvPolynomial.eval_monomial,
      one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ ↦ by simp
  rw [weylKernel_of_colLen_le_one ℤ hrow, Finset.sum_pow_eq_sum_piAntidiag, dotProduct]
  simp only [Matrix.mulVec_diagonal]
  refine (Finset.sum_bij (fun U _ ↦ rowEntryCount μ (ssytFilling U)) ?_ ?_ ?_ ?_).symm
  · intro U _
    exact Finset.mem_piAntidiag.mpr
      ⟨sum_rowEntryCount μ (ssytFilling U), fun _ _ ↦ Finset.mem_univ _⟩
  · exact fun _ _ _ _ hUV ↦ rowEntryCount_ssytFilling_injective hrow hUV
  · intro c hc
    obtain ⟨U, hU⟩ := exists_boundedSSYT_rowEntryCount_eq hrow (Finset.mem_piAntidiag.mp hc).left
    exact ⟨U, Finset.mem_univ _, hU⟩
  · intro U _
    rw [hev x U, hev y U, mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun a _ ↦ by rw [← mul_pow, mul_comm]

variable (R) in
/-- *One-row dual pairing.* Pairing
$`P_{\mu}(\xi) := \sum_U (\operatorname{gramMatrix}(R, N, \mu) *_{v} \xi)(U) \bullet b_U` against
$`b_V` recovers {lean}`(μ.rowLen 0)! * ξ V`. -/
theorem jetPairing_sum_gramMatrix_mulVec_bideterminant_of_colLen_le_one [CommRing R]
    {μ : YoungDiagram} (hrow : μ.colLen 0 ≤ 1) (hμ : μ.colLen 0 ≤ n) (ξ : BoundedSSYT N μ → R)
    (V : BoundedSSYT N μ) :
    jetPairing (∑ U : BoundedSSYT N μ,
      (gramMatrix R N μ *ᵥ ξ) U • bideterminant R μ hμ (ssytFilling U))
      (bideterminant R μ hμ (ssytFilling V) : MvPowerSeries (Fin N × Fin n) R) =
      ((μ.rowLen 0)! : R) * ξ V := by
  classical
  rw [gramMatrix_of_colLen_le_one R hrow, map_sum, LinearMap.sum_apply,
    Finset.sum_eq_single V (fun U _ hUV ↦ by
      simp only [Matrix.mulVec_diagonal, map_smul, LinearMap.smul_apply, smul_eq_mul,
        jetPairing_bideterminant_of_colLen_le_one R hrow hμ]
      have hne : rowEntryCount μ (ssytFilling U) ≠ rowEntryCount μ (ssytFilling V) :=
        fun h ↦ hUV (rowEntryCount_ssytFilling_injective hrow h)
      simp [hne]) (by simp)]
  simp only [Matrix.mulVec_diagonal, map_smul, LinearMap.smul_apply, smul_eq_mul,
    jetPairing_bideterminant_of_colLen_le_one R hrow hμ, ↓reduceIte]
  have hspec := congrArg (Nat.cast (R := R))
    (Nat.multinomial_spec Finset.univ (rowEntryCount μ (ssytFilling V)))
  simp only [Nat.cast_mul, Nat.cast_prod, sum_rowEntryCount] at hspec
  rw [mul_right_comm, mul_comm (Nat.multinomial _ _ : R), hspec]

variable (R) in
/-- *Integrality in the one-row multinomial basis.* Over an additively torsion-free commutative ring
{lean}`R` with a subring {lean}`A`,
$`P_{\mu}(\xi) := \sum_U (\operatorname{gramMatrix}(R, N, \mu) *_{v} \xi)(U) \bullet b_U` lies in
the {lean}`A`-span of the multinomial-weighted standard bideterminants iff every coordinate $`\xi U`
lies in {lean}`A`. -/
theorem mem_span_multinomial_bideterminant_iff [CommRing R] [IsAddTorsionFree R]
    {μ : YoungDiagram} (hrow : μ.colLen 0 ≤ 1) (hμ : μ.colLen 0 ≤ n) (A : Subring R)
    (ξ : BoundedSSYT N μ → R) :
    (∑ U : BoundedSSYT N μ,
      (gramMatrix R N μ *ᵥ ξ) U • bideterminant R μ hμ (ssytFilling U)) ∈
      Submodule.span A (Set.range fun U : BoundedSSYT N μ ↦
        (Nat.multinomial Finset.univ (rowEntryCount μ (ssytFilling U)) : R) •
          bideterminant R μ hμ (ssytFilling U)) ↔
      ∀ U : BoundedSSYT N μ, ξ U ∈ A := by
  classical
  simp only [gramMatrix_of_colLen_le_one R hrow, Matrix.mulVec_diagonal]
  constructor
  · intro hmem U
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have heq : (∑ V : BoundedSSYT N μ,
          ((Nat.multinomial Finset.univ (rowEntryCount μ (ssytFilling V)) : R) * (c V : R)) •
            bideterminant R μ hμ (ssytFilling V)) =
        ∑ V : BoundedSSYT N μ,
          ((Nat.multinomial Finset.univ (rowEntryCount μ (ssytFilling V)) : R) * ξ V) •
            bideterminant R μ hμ (ssytFilling V) := by
      simp only [Subring.smul_def, smul_smul] at hc
      rw [← hc]
      exact Finset.sum_congr rfl fun V _ ↦ by rw [mul_comm]
    have hcoeff := congrFun
      ((linearIndependent_bideterminant_ssytFilling R N μ hμ).fintypeLinearCombination_injective
        (by simpa only [Fintype.linearCombination_apply] using heq)) U
    simp only [← nsmul_eq_mul] at hcoeff
    exact (((AddCommute.all _ _).nsmul_right_inj (Nat.multinomial_pos _ _).ne').mp hcoeff) ▸
      (c U).property
  · intro hξ
    refine Submodule.sum_mem _ fun U _ ↦ ?_
    rw [mul_comm, mul_smul]
    exact Submodule.smul_mem _ (⟨ξ U, hξ U⟩ : A) (Submodule.subset_span ⟨U, rfl⟩)

end DualWeylModule

end TauCeti
