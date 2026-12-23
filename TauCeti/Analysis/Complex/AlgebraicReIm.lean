/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.Relrank
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.Analysis.Complex.Minpoly
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraicity and degrees of the real and imaginary parts of an algebraic number

The complex conjugate and the real and imaginary parts of an algebraic complex number $`x` are
algebraic, and the degrees over $`\mathbb{Q}` of the real and imaginary parts are controlled by that
of $`x`: $`[\mathbb{Q}(\operatorname{Re} x) : \mathbb{Q}] \le [\mathbb{Q}(x) : \mathbb{Q}]^2` and
$`[\mathbb{Q}(\operatorname{Im} x) : \mathbb{Q}] \le [\mathbb{Q}(x) : \mathbb{Q}]^2`.

The parts come from $`\operatorname{Re} x = (x + \operatorname{conj}(x)) / 2` and
$`\operatorname{Im} x = (x - \operatorname{conj}(x)) / (2 i)`. For the degree, both parts are real
numbers in the field $`L = \mathbb{Q}(x, \operatorname{conj}(x), i)` of degree at most
$`2 [\mathbb{Q}(x) : \mathbb{Q}]^2`. Since $`i \in L` is not real, a real element of $`L` generates
a proper subfield of $`L`, of degree at most $`[L : \mathbb{Q}] / 2`.

## Main results

* {forward}`Complex.isAlgebraic_conj`: complex conjugation preserves algebraicity.
* {forward}`Complex.isAlgebraic_re`, {forward}`Complex.isAlgebraic_im`: the parts of an algebraic
  number are algebraic.
* {forward}`Complex.natDegree_minpoly_re_le`, {forward}`Complex.natDegree_minpoly_im_le`: the degree
  bounds.
* {forward}`Complex.two_mul_natDegree_minpoly_le_finrank`: a real number in a finite extension $`L`
  of $`\mathbb{Q}` inside $`\mathbb{C}` containing $`i` has degree at most $`[L : \mathbb{Q}] / 2`.

## References

* J. Tsimerman, _The André–Oort conjecture for $`A_g`_, Ann. of Math. 187 (2018), §6.2, for the
  passage to real and imaginary parts in point counting.
-/

public section

open ComplexConjugate IntermediateField Module Polynomial

namespace Complex

/-- The complex conjugate of an algebraic complex number is algebraic. -/
theorem isAlgebraic_conj {R : Type*} [CommRing R] [Algebra R ℝ] {x : ℂ} (hx : IsAlgebraic R x) :
    IsAlgebraic R (conj x) :=
  hx.algHom (conjAe.toAlgHom.restrictScalars R)

/-- The real part of an algebraic complex number is algebraic. -/
theorem isAlgebraic_re (x : ℂ) (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ x.re := by
  have h : IsAlgebraic ℚ ((x + conj x) * 2⁻¹) :=
    (hx.add (isAlgebraic_conj hx)).mul (isAlgebraic_algebraMap (2 : ℚ)).inv
  rw [← div_eq_mul_inv, ← re_eq_add_conj] at h
  exact (isAlgebraic_algHom_iff ofRealHom.toRatAlgHom ofReal_injective).mp h

/-- The imaginary part of an algebraic complex number is algebraic. -/
theorem isAlgebraic_im (x : ℂ) (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ x.im := by
  have h : IsAlgebraic ℚ ((x - conj x) * (2 * I)⁻¹) :=
    (hx.sub (isAlgebraic_conj hx)).mul
      ((isAlgebraic_algebraMap (2 : ℚ)).mul (isIntegral_I ℚ).isAlgebraic).inv
  rw [← div_eq_mul_inv, ← im_eq_sub_conj] at h
  exact (isAlgebraic_algHom_iff ofRealHom.toRatAlgHom ofReal_injective).mp h

/-- A real number lying, as a complex number, in a finite extension {lean}`L` of $`\mathbb{Q}`
inside $`\mathbb{C}` that contains $`i` has degree at most $`[L : \mathbb{Q}] / 2`: the subfield of
{lean}`L` it generates lies in $`\mathbb{R}`, so it misses $`i` and is a proper subfield. -/
theorem two_mul_natDegree_minpoly_le_finrank {L : IntermediateField ℚ ℂ} [FiniteDimensional ℚ L]
    (hI : I ∈ L) {r : ℝ} (hr : (r : ℂ) ∈ L) :
    2 * (minpoly ℚ r).natDegree ≤ finrank ℚ L := by
  have hint : IsIntegral ℚ (r : ℂ) :=
    (IntermediateField.isIntegral_iff (x := (⟨r, hr⟩ : L))).mp (Algebra.IsIntegral.isIntegral _)
  have hdeg : (minpoly ℚ r).natDegree = finrank ℚ ℚ⟮(r : ℂ)⟯ := by
    rw [adjoin.finrank hint, ← minpoly.algHom_eq ofRealHom.toRatAlgHom ofReal_injective r,
      RingHom.toRatAlgHom_apply, ofRealHom_eq_coe]
  -- `ℚ(r)` lies in the real subfield of `ℂ`, so it does not contain `i`.
  have hIr : I ∉ ℚ⟮(r : ℂ)⟯ := by
    have hle : ℚ⟮(r : ℂ)⟯ ≤ (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange :=
      adjoin_simple_le_iff.mpr ⟨r, rfl⟩
    rintro h
    obtain ⟨t, ht⟩ := hle h
    simpa using congrArg im ht
  have hle : ℚ⟮(r : ℂ)⟯ ≤ L := adjoin_simple_le_iff.mpr hr
  have hmul := finrank_bot_mul_relfinrank hle
  have hne : relfinrank ℚ⟮(r : ℂ)⟯ L ≠ 1 := fun h ↦ hIr (relfinrank_eq_one_iff.mp h hI)
  have hpos : 0 < relfinrank ℚ⟮(r : ℂ)⟯ L := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    rw [h, mul_zero] at hmul
    exact finrank_pos.ne' hmul.symm
  rw [hdeg, ← hmul, mul_comm 2]
  exact Nat.mul_le_mul_left _ (show 2 ≤ relfinrank ℚ⟮(r : ℂ)⟯ L by omega)

/-- The field $`\mathbb{Q}(x, \operatorname{conj}(x), i)` generated by an algebraic number
{lean}`x`, its complex conjugate and $`i` has degree at most $`2 [\mathbb{Q}(x) : \mathbb{Q}]^2` and
contains the real and imaginary parts of {lean}`x`. -/
private theorem exists_intermediateField (x : ℂ) (hx : IsAlgebraic ℚ x) :
    ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧
      finrank ℚ L ≤ 2 * (minpoly ℚ x).natDegree ^ 2 ∧ I ∈ L ∧ (x.re : ℂ) ∈ L ∧ (x.im : ℂ) ∈ L := by
  have hc : IsIntegral ℚ (conj x) := hx.isIntegral.star
  have hI : IsIntegral ℚ I := isIntegral_I ℚ
  have := adjoin.finiteDimensional hx.isIntegral
  have := adjoin.finiteDimensional hc
  have := adjoin.finiteDimensional hI
  have hxL : x ∈ ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯ :=
    (le_sup_left.trans le_sup_left : ℚ⟮x⟯ ≤ ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯)
      (mem_adjoin_simple_self ℚ x)
  have hcL : conj x ∈ ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯ :=
    (le_sup_right.trans le_sup_left : ℚ⟮conj x⟯ ≤ ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯)
      (mem_adjoin_simple_self ℚ (conj x))
  have hIL : I ∈ ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯ :=
    (le_sup_right : ℚ⟮I⟯ ≤ ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯) (mem_adjoin_simple_self ℚ I)
  have h2L : (2 : ℂ) ∈ ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯ := ofNat_mem _ 2
  refine ⟨ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯, inferInstance, ?_, hIL, ?_, ?_⟩
  · have hdx : finrank ℚ ℚ⟮x⟯ = (minpoly ℚ x).natDegree := adjoin.finrank hx.isIntegral
    have hdc : finrank ℚ ℚ⟮conj x⟯ = (minpoly ℚ x).natDegree := by
      rw [adjoin.finrank hc, ← minpoly.algHom_eq (starRingEnd ℂ).toRatAlgHom
        (starRingEnd ℂ).injective x, RingHom.toRatAlgHom_apply]
    have hdI : finrank ℚ ℚ⟮I⟯ = 2 := by
      rw [adjoin.finrank hI, minpoly_I (irreducible_X_sq_add_one ℚ)]
      compute_degree!
    calc finrank ℚ ↥(ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯)
        ≤ finrank ℚ ↥(ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯) * finrank ℚ ℚ⟮I⟯ := finrank_sup_le _ _
      _ ≤ finrank ℚ ℚ⟮x⟯ * finrank ℚ ℚ⟮conj x⟯ * finrank ℚ ℚ⟮I⟯ :=
        Nat.mul_le_mul_right _ (finrank_sup_le _ _)
      _ = 2 * (minpoly ℚ x).natDegree ^ 2 := by rw [hdx, hdc, hdI]; ring
  · rw [re_eq_add_conj]
    exact div_mem (add_mem hxL hcL) h2L
  · rw [im_eq_sub_conj]
    exact div_mem (sub_mem hxL hcL) (mul_mem h2L hIL)

/-- *Degree of the real part.* The degree over $`\mathbb{Q}` of the real part of an algebraic
complex number {lean}`x` is at most the square of the degree of {lean}`x`. -/
theorem natDegree_minpoly_re_le (x : ℂ) (hx : IsAlgebraic ℚ x) :
    (minpoly ℚ x.re).natDegree ≤ (minpoly ℚ x).natDegree ^ 2 := by
  obtain ⟨L, _, hL, hI, hre, -⟩ := exists_intermediateField x hx
  have := two_mul_natDegree_minpoly_le_finrank hI hre
  omega

/-- *Degree of the imaginary part.* The degree over $`\mathbb{Q}` of the imaginary part of an
algebraic complex number {lean}`x` is at most the square of the degree of {lean}`x`. -/
theorem natDegree_minpoly_im_le (x : ℂ) (hx : IsAlgebraic ℚ x) :
    (minpoly ℚ x.im).natDegree ≤ (minpoly ℚ x).natDegree ^ 2 := by
  obtain ⟨L, _, hL, hI, -, him⟩ := exists_intermediateField x hx
  have := two_mul_natDegree_minpoly_le_finrank hI him
  omega

end Complex
