/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauCeti.RingTheory.PowerSeries.Entire.Division
public import TauCeti.RingTheory.PowerSeries.Entire.Eval
import Mathlib.Tactic.LinearCombination
import TauCeti.Topology.Algebra.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Resultants of monic polynomials and entire power series

Let $`P` be a monic polynomial of degree $`d` over a complete normed commutative ring $`R`. Division
by $`P` sends an entire series $`F` to a remainder $`F \bmod P` of degree less than $`d`
({name}`PowerSeries.modByMonic`), and hence to an element of the finite free $`R`-algebra
$`R[X] / (P)` $`=` {name}`AdjoinRoot` $`P` of rank $`d`. The _entire resultant_
$`\operatorname{Res}(P, F)` is the determinant of multiplication by this element, that is, its norm
{name}`Algebra.norm` over $`R`. For a polynomial $`F` it is the classical resultant of $`P` and
$`F`, and if $`P = \prod (X - a_i)` it is the product $`\prod F(a_i)` of the values of $`F` at the
roots of $`P`.

Over an ultrametric ring with $`\|1\| = 1`, division is unique, so reduction modulo $`P` is a ring
homomorphism from entire series onto {name}`AdjoinRoot` $`P` with kernel $`P` times the entire
series ({name}`PowerSeries.IsEntire.mkAdjoinRoot`, in
{module}`TauCeti.RingTheory.PowerSeries.Entire.Division`), and the entire resultant is the norm of
this reduction. It is then multiplicative in $`F`, depends only on $`F` modulo $`P`, and is a unit
exactly when $`P` and $`F` are coprime in the ring of entire series. It satisfies a Bézout identity
$`\operatorname{Res}(P, F) = P \cdot G + H \cdot F` with $`G` entire and $`H` a polynomial of degree
less than $`d`.

These are the algebraic identities through which entire series, such as the Fredholm
determinants of compact operators, are reduced modulo polynomial factors.

## Main definitions

* {forward}`Polynomial.entireResultant`: the resultant $`\operatorname{Res}(P, F)` of a polynomial
  and a power series.

## Main results

* {forward}`Polynomial.entireResultant_coe`: on polynomials, the entire resultant is the polynomial
  resultant, read at any degree bound for the second argument.
* {forward}`Polynomial.entireResultant_eq_prod_evalAt`: if $`P = \prod (X - a_i)`, then
  $`\operatorname{Res}(P, F) = \prod F(a_i)`; in particular $`\operatorname{Res}(X - a, F) = F(a)`
  ({forward}`Polynomial.entireResultant_X_sub_C`).
* {forward}`Polynomial.entireResultant_map`: compatibility with continuous coefficient
  homomorphisms.
* {forward}`Polynomial.tendsto_entireResultant_trunc`: the entire resultant is the limit of the
  resultants of the polynomial truncations.
* {forward}`Polynomial.entireResultant_add_mul` and {forward}`Polynomial.entireResultant_mul`:
  invariance modulo $`P` and multiplicativity in $`F`.
* {forward}`Polynomial.exists_C_entireResultant_eq`: the Bézout identity
  $`\operatorname{Res}(P, F) = P \cdot G + H \cdot F`.
* {forward}`Polynomial.isUnit_entireResultant_iff`: $`\operatorname{Res}(P, F)` is a unit exactly
  when $`P` and $`F` are coprime in the ring of entire series.

## References

* R. F. Coleman, _p-adic Banach spaces and families of modular forms_, Invent. Math. 127 (1997),
  Appendix A3.
-/

public section

open scoped PowerSeries

open PowerSeries (IsEntire)

namespace Polynomial

section TopologicalRing

variable {R : Type*} [CommRing R] [TopologicalSpace R] {P : R[X]}

/-- The _entire resultant_ $`\operatorname{Res}(P, F)` of a polynomial {lean}`P` and a power series
{lean}`F`: the norm over {lean}`R` of the class of the remainder {lean}`F.modByMonic P` in
{lean}`AdjoinRoot P`, that is, the determinant of multiplication by that remainder on $`R[X] / (P)`.
It is meaningful for monic {lean}`P` and entire {lean}`F`, when {lean}`F` is congruent to its
remainder modulo {lean}`P` ({name}`PowerSeries.IsEntire.modByMonic_add_divByMonic`). -/
noncomputable def entireResultant (P : R[X]) (F : R⟦X⟧) : R :=
  Algebra.norm R (AdjoinRoot.mk P (F.modByMonic P))

/-- The entire resultant is the norm of the class of the remainder. -/
theorem entireResultant_def (P : R[X]) (F : R⟦X⟧) :
    entireResultant P F = Algebra.norm R (AdjoinRoot.mk P (F.modByMonic P)) :=
  (rfl)

/-- For monic {lean}`P`, the entire resultant of {lean}`P` and {lean}`F` is the polynomial resultant
of {lean}`P` and the remainder of {lean}`F`. -/
theorem entireResultant_eq_resultant (hP : P.Monic) (F : R⟦X⟧) :
    entireResultant P F = P.resultant (F.modByMonic P) :=
  AdjoinRoot.norm_mk_eq_resultant hP _

/-- For monic {lean}`P`, the entire resultant of {lean}`P` and {lean}`F` is the polynomial resultant
of {lean}`P` and the remainder of {lean}`F`, read at any degree bound for the remainder. -/
theorem entireResultant_eq_resultant_of_natDegree_le (hP : P.Monic) {F : R⟦X⟧} {n : ℕ}
    (hn : (F.modByMonic P).natDegree ≤ n) :
    entireResultant P F = P.resultant (F.modByMonic P) P.natDegree n :=
  AdjoinRoot.norm_mk_eq_resultant_of_natDegree_le hP hn

/-- The resultant with the polynomial $`1` is $`1`: the quotient algebra $`R[X] / (1)` has rank
zero. This holds for every {lean}`F`, including $`F = 0`. -/
@[simp]
theorem entireResultant_one_left (F : R⟦X⟧) : entireResultant 1 F = 1 := by
  simp [entireResultant_eq_resultant monic_one]

/-- The resultant of a monic {lean}`P` with $`0` is $`0^{\deg P}`: it vanishes unless $`P = 1`. -/
@[simp]
theorem entireResultant_zero_right (hP : P.Monic) : entireResultant P 0 = 0 ^ P.natDegree := by
  simp [entireResultant_eq_resultant hP]

/-- *Agreement with the polynomial resultant.* For monic {lean}`P` and a polynomial {lean}`g`, the
entire resultant is the resultant of {lean}`P` and {lean}`g`, read at any degree bound {lean}`n` for
{lean}`g`. -/
theorem entireResultant_coe (hP : P.Monic) (g : R[X]) {n : ℕ} (hn : g.natDegree ≤ n) :
    entireResultant P g = P.resultant g P.natDegree n := by
  rw [entireResultant_def, PowerSeries.modByMonic_coe g hP, AdjoinRoot.mk_modByMonic,
    AdjoinRoot.norm_mk_eq_resultant_of_natDegree_le hP hn]

/-- The resultant of a monic {lean}`P` with $`1` is $`1`: multiplication by $`1` has determinant
$`1`. -/
@[simp]
theorem entireResultant_one_right (hP : P.Monic) : entireResultant P 1 = 1 := by
  rw [entireResultant_def, ← Polynomial.coe_one, PowerSeries.modByMonic_coe _ hP,
    AdjoinRoot.mk_modByMonic, map_one, map_one]

/-- The resultant of a monic {lean}`P` with itself is $`0^{\deg P}`: it vanishes unless $`P = 1`. -/
@[simp]
theorem entireResultant_self (hP : P.Monic) : entireResultant P P = 0 ^ P.natDegree := by
  rw [entireResultant_coe hP P le_rfl, resultant_self]

end TopologicalRing

section Normed

variable {R : Type*} [NormedCommRing R] [CompleteSpace R] {P : R[X]} {F : R⟦X⟧}

/-- *The entire resultant at a split polynomial.* If $`P = \prod_i (X - a_i)`, then
$`\operatorname{Res}(P, F)` is the product $`\prod_i F(a_i)` of the values of the entire series
{lean}`F` at the roots of {lean}`P`. The roots may repeat. -/
theorem entireResultant_eq_prod_evalAt {ι : Type*} [Fintype ι] {a : ι → R}
    (hP : P = ∏ i, (X - C (a i))) (hF : F.IsEntire) :
    entireResultant P F = ∏ i, F.evalAt (a i) := by
  have hm : P.Monic := hP ▸ monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (a i)
  rw [entireResultant_def, AdjoinRoot.norm_mk_eq_prod_eval hP]
  refine Finset.prod_congr rfl fun i _ ↦ (hF.evalAt_eq_eval_modByMonic hm ?_).symm
  rw [hP, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- The resultant with a linear factor is a value: $`\operatorname{Res}(X - a, F) = F(a)` for entire
{lean}`F`. -/
@[simp]
theorem entireResultant_X_sub_C (a : R) (hF : F.IsEntire) :
    entireResultant (X - C a) F = F.evalAt a := by
  simpa using entireResultant_eq_prod_evalAt (ι := Unit) (a := fun _ ↦ a) (by simp) hF

/-- *Base change.* A continuous coefficient homomorphism {lean}`φ` carries the entire resultant of
{lean}`P` and {lean}`F` to that of their images. -/
theorem entireResultant_map {S : Type*} [CommRing S] [TopologicalSpace S] [T2Space S]
    (hP : P.Monic) (hF : F.IsEntire) (φ : R →+* S) (hφ : Continuous φ) :
    entireResultant (P.map φ) (PowerSeries.map φ F) = φ (entireResultant P F) := by
  nontriviality S
  rw [entireResultant_eq_resultant hP,
    entireResultant_eq_resultant_of_natDegree_le (hP.map φ)
      (n := (F.modByMonic P).natDegree) (by
        rw [hF.map_modByMonic hP φ hφ]
        exact natDegree_map_le),
    hF.map_modByMonic hP φ hφ, hP.natDegree_map, resultant_map_map]

/-- *Continuity along truncations.* For monic {lean}`P` and entire {lean}`F`, the resultants of
{lean}`P` with the polynomial truncations of {lean}`F` converge to $`\operatorname{Res}(P, F)`. -/
theorem tendsto_entireResultant_trunc (hP : P.Monic) (hF : F.IsEntire) :
    Filter.Tendsto (fun N ↦ entireResultant P (PowerSeries.trunc N F)) Filter.atTop
      (nhds (entireResultant P F)) := by
  have hdeg (G : R⟦X⟧) : (G.modByMonic P).natDegree ≤ P.natDegree := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
    rw [PowerSeries.coeff_modByMonic, ite_eq_right (by omega)]
  simp only [entireResultant_eq_resultant_of_natDegree_le hP (hdeg _)]
  exact tendsto_resultant (fun _ _ ↦ tendsto_const_nhds)
    fun k _ ↦ hF.tendsto_coeff_modByMonic_trunc P k

/-- *The Bézout identity for the entire resultant.* For monic {lean}`P` and entire {lean}`F` there
are an entire series $`G` and a polynomial $`H` of degree less than $`\deg P` with
$`\operatorname{Res}(P, F) = P \cdot G + H \cdot F`. -/
theorem exists_C_entireResultant_eq (hP : P.Monic) (hF : F.IsEntire) :
    ∃ G : R⟦X⟧, G.IsEntire ∧ ∃ H : R[X], H.degree < P.natDegree ∧
      (PowerSeries.C (entireResultant P F) : R⟦X⟧) = P * G + H * F := by
  have hdiv := hF.modByMonic_add_divByMonic hP
  set r := F.modByMonic P
  set q := F.divByMonic P
  by_cases hd : P.natDegree = 0
  · -- Here `P = 1`, the resultant is `1`, and `1 = P * 1 + 0 * F`.
    obtain rfl := eq_one_of_monic_natDegree_zero hP hd
    exact ⟨1, PowerSeries.isEntire_one, 0, by simp, by simp⟩
  obtain ⟨u, v, -, hv, huv⟩ :=
    exists_mul_add_mul_eq_C_resultant P r le_rfl le_rfl (Or.inl hd)
  refine ⟨u - q * v, (PowerSeries.isEntire_coe u).sub ((hF.divByMonic P).mul
    (PowerSeries.isEntire_coe v)), v, ?_, ?_⟩
  · exact hv
  · rw [entireResultant_eq_resultant hP, ← Polynomial.coe_C, ← huv, ← hdiv]
    push_cast
    ring

end Normed

section Ultrametric

variable {R : Type*} [NormedCommRing R] [CompleteSpace R] [IsUltrametricDist R] [NormOneClass R]
  {P : R[X]} {F G : R⟦X⟧}

/-- The entire resultant of {lean}`P` and {lean}`F` is the norm of the reduction of {lean}`F` modulo
{lean}`P`. -/
theorem entireResultant_eq_norm_mkAdjoinRoot (hP : P.Monic) (F : IsEntire.subring R) :
    entireResultant P F = Algebra.norm R (IsEntire.mkAdjoinRoot hP F) := by
  rw [IsEntire.mkAdjoinRoot_apply, entireResultant_def]

/-- *Invariance modulo {lean}`P`.* The entire resultant $`\operatorname{Res}(P, F)` depends only on
{lean}`F` modulo {lean}`P`. -/
theorem entireResultant_add_mul (hP : P.Monic) (hF : F.IsEntire) (hG : G.IsEntire) :
    entireResultant P (F + P * G) = entireResultant P F := by
  have hdiv := hF.modByMonic_add_divByMonic hP
  rw [entireResultant_def, entireResultant_def, ← hdiv, add_assoc, ← mul_add,
    ((hF.divByMonic P).add hG).modByMonic_coe_add_coe_mul hP, AdjoinRoot.mk_modByMonic, hdiv]

/-- *Multiplicativity.*
$`\operatorname{Res}(P, F \cdot G) = \operatorname{Res}(P, F) \cdot \operatorname{Res}(P, G)` for
entire {lean}`F` and {lean}`G`. -/
theorem entireResultant_mul (hP : P.Monic) (hF : F.IsEntire) (hG : G.IsEntire) :
    entireResultant P (F * G) = entireResultant P F * entireResultant P G := by
  have h := map_mul ((Algebra.norm R).comp (IsEntire.mkAdjoinRoot hP).toMonoidHom)
    ⟨F, IsEntire.mem_subring.mpr hF⟩ ⟨G, IsEntire.mem_subring.mpr hG⟩
  simpa [entireResultant_def] using h

/-- *The entire resultant detects coprimality.* For monic {lean}`P` and entire {lean}`F`,
$`\operatorname{Res}(P, F)` is a unit exactly when {lean}`P` and {lean}`F` are coprime in the ring
of entire series. -/
theorem isUnit_entireResultant_iff (hP : P.Monic) (hF : F.IsEntire) :
    IsUnit (entireResultant P F) ↔
      IsCoprime (IsEntire.polynomialHom P) ⟨F, IsEntire.mem_subring.mpr hF⟩ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- A polynomial Bézout relation `u * P + v * r = 1` for the remainder `r` gives an entire one.
    rw [entireResultant_eq_resultant hP, isUnit_resultant_iff_isCoprime hP] at h
    obtain ⟨u, v, huv⟩ := h
    have hdiv := hF.modByMonic_add_divByMonic hP
    refine ⟨⟨u - v * F.divByMonic P, IsEntire.mem_subring.mpr ((PowerSeries.isEntire_coe u).sub
      ((PowerSeries.isEntire_coe v).mul (hF.divByMonic P)))⟩,
      IsEntire.polynomialHom v, Subtype.ext ?_⟩
    have huv' := congrArg (fun p : R[X] ↦ (p : R⟦X⟧)) huv
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one] at huv'
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one, IsEntire.coe_polynomialHom]
    linear_combination huv' - (v : R⟦X⟧) * hdiv
  · -- Coprimality makes the reduction of `F` modulo `P` a unit, hence also its norm.
    rw [entireResultant_eq_norm_mkAdjoinRoot hP ⟨F, IsEntire.mem_subring.mpr hF⟩]
    exact ((IsEntire.isCoprime_polynomialHom_iff_isUnit_mkAdjoinRoot hP).mp h).map
      (Algebra.norm R)

end Ultrametric

end Polynomial
