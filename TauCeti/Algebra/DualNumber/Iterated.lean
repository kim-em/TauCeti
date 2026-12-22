/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.DualNumber.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterated dual numbers $`R[\varepsilon][\varepsilon]`

Applying the dual-number construction twice to a semiring $`R` produces the algebra
$`\operatorname{DualNumber}(\operatorname{DualNumber}(R)) = R[\varepsilon][\varepsilon]` generated
over $`R` by two commuting square-zero elements: the inner generator
$`\varepsilon_1 = \operatorname{inl}(\varepsilon)` and the outer generator
$`\varepsilon_2 = \varepsilon`, whose product is
$`\varepsilon_1 \varepsilon_2 = \operatorname{inl}(\varepsilon) \cdot \varepsilon = \varepsilon \bullet \varepsilon = \operatorname{inr}(\varepsilon)`.

As an $`R`-module, $`R[\varepsilon][\varepsilon]` is free of rank four on the basis
$`\{1, \operatorname{inl}(\varepsilon), \varepsilon, \varepsilon \bullet \varepsilon\}` indexed by
{lean}`Fin 2 × Fin 2` ({forward}`TauCeti.iteratedDualNumberBasis`), assembled as the tower product
of {name}`TauCeti.dualNumberBasis` applied to $`R` and to $`R[\varepsilon]`. In
particular, the $`\varepsilon_1 \varepsilon_2` coordinate
$`\operatorname{snd}(\operatorname{snd}(z))` of
$`z = r \bullet (\operatorname{inl}(\varepsilon) \cdot \varepsilon)` recovers $`r` without
zero-divisor or characteristic hypotheses on $`R`.

Over a commutative semiring $`R`, evaluating {name}`MvPolynomial` (variables indexed by
{lean}`Fin 2`, coefficients in $`R`) at $`(\operatorname{inl}(\varepsilon), \varepsilon)` has kernel
$`(X 0^2, X 1^2)` ({forward}`TauCeti.ker_aeval_inl_eps_eps`). Over a commutative ring $`R`, this
yields the presentation
$`R[X_0, X_1] / (X_0^2, X_1^2) \simeq_{R\text{-alg}} R[\varepsilon][\varepsilon]`
({forward}`TauCeti.iteratedDualNumberMvPolynomialQuotientAlgEquiv`).

## Main definitions

* {forward}`TauCeti.iteratedDualNumberBasis`: the $`R`-module basis
  $`\{1, \operatorname{inl}(\varepsilon), \varepsilon, \varepsilon \bullet \varepsilon\}` of
  $`R[\varepsilon][\varepsilon]` indexed by {lean}`Fin 2 × Fin 2` (for a semiring $`R`).
* {forward}`TauCeti.iteratedDualNumberMvPolynomialQuotientAlgEquiv`: for a commutative ring $`R`,
  the $`R`-algebra equivalence
  $`\operatorname{MvPolynomial}(\operatorname{Fin}(2), R) / \operatorname{span}\{X(0)^2, X(1)^2\} \simeq_{R\text{-alg}} R[\varepsilon][\varepsilon]`.

## Main results

* {forward}`TauCeti.inl_eps_pow_two`, {forward}`TauCeti.inl_eps_mul_eps`:
  $`\operatorname{inl}(\varepsilon)^2 = 0` and
  $`\operatorname{inl}(\varepsilon) \cdot \varepsilon = \varepsilon \bullet \varepsilon` in
  $`R[\varepsilon][\varepsilon]`.
* {forward}`TauCeti.finrank_iteratedDualNumber`:
  $`\operatorname{finrank}_R(R[\varepsilon][\varepsilon]) = 4` under {name}`StrongRankCondition` for
  $`R`.
* {forward}`TauCeti.ker_aeval_inl_eps_eps`: over a commutative semiring $`R`, the kernel of
  $`\operatorname{aeval}(\operatorname{inl}(\varepsilon), \varepsilon)` is {name}`Ideal.span` of
  $`\{X(0)^2, X(1)^2\}`.
-/

public section

open DualNumber TrivSqZeroExt

namespace TauCeti

section Semiring

variable {R : Type*} [Semiring R]

/-- The inner infinitesimal generator {lean}`(inl ε : R[ε][ε])` of $`R[\varepsilon][\varepsilon]`
squares to zero. -/
@[simp]
theorem inl_eps_mul_inl_eps :
    (inl (ε : R[ε]) * inl (ε : R[ε]) : R[ε][ε]) = 0 := by
  ext <;> simp

/-- The inner infinitesimal generator {lean}`(inl ε : R[ε][ε])` of $`R[\varepsilon][\varepsilon]`
satisfies $`\operatorname{inl}(\varepsilon)^2 = 0`. -/
theorem inl_eps_pow_two : (inl (ε : R[ε]) : R[ε][ε]) ^ 2 = 0 := by
  simp

/-- The product of the inner generator {lean}`(inl ε : R[ε][ε])` and the outer generator
$`\varepsilon` of $`R[\varepsilon][\varepsilon]` is {lean}`(ε : R[ε]) • (ε : R[ε][ε]) = inr ε`. -/
theorem inl_eps_mul_eps : (inl (ε : R[ε]) : R[ε][ε]) * ε = (ε : R[ε]) • ε := by
  ext <;> simp

/-- Reversed product of the outer generator $`\varepsilon` and the inner generator
{lean}`(inl ε : R[ε][ε])` of $`R[\varepsilon][\varepsilon]`. -/
theorem eps_mul_inl_eps : (ε : R[ε][ε]) * inl (ε : R[ε]) = (ε : R[ε]) • ε := by
  rw [(commute_eps_left _).eq, inl_eps_mul_eps]

/-- The product {lean}`(inl ε : R[ε][ε]) * ε` in $`R[\varepsilon][\varepsilon]` squares to zero. -/
@[simp]
theorem inl_eps_mul_eps_pow_two : ((inl (ε : R[ε]) : R[ε][ε]) * ε) ^ 2 = 0 := by
  rw [inl_eps_mul_eps, ← inr_eq_smul_eps, sq, inr_mul_inr]

/-- Extracting the $`\varepsilon_1 \varepsilon_2` coordinate of
$`r \bullet (\operatorname{inl}(\varepsilon) \cdot \varepsilon)` recovers {lean}`r`. -/
theorem snd_snd_smul_inl_eps_mul_eps (r : R) :
    (r • ((inl (ε : R[ε]) : R[ε][ε]) * ε)).snd.snd = r := by
  simp

/-- Scalar multiplication on {lean}`(inl ε : R[ε][ε]) * ε` in $`R[\varepsilon][\varepsilon]` is
injective over any semiring {lean}`R`. -/
theorem smul_inl_eps_mul_eps_injective :
    Function.Injective fun r : R ↦ r • ((inl (ε : R[ε]) : R[ε][ε]) * ε) := fun r₁ r₂ h ↦ by
  simpa using congrArg (fun z : R[ε][ε] ↦ z.snd.snd) h

/-- Over a nontrivial semiring, the top infinitesimal monomial {lean}`(inl ε : R[ε][ε]) * ε` in
$`R[\varepsilon][\varepsilon]` is nonzero. -/
theorem inl_eps_mul_eps_ne_zero [Nontrivial R] :
    (inl (ε : R[ε]) : R[ε][ε]) * ε ≠ 0 := fun h ↦
  one_ne_zero (α := R) (by simpa using congrArg (fun z : R[ε][ε] ↦ z.snd.snd) h)

end Semiring

section Basis

variable (R : Type*) [Semiring R]

/-- The {lean}`R`-module basis
$`\{1, \operatorname{inl}(\varepsilon), \varepsilon, \varepsilon \bullet \varepsilon\}` of the
iterated dual numbers $`R[\varepsilon][\varepsilon]`, indexed by {lean}`Fin 2 × Fin 2` via
$`(i, j) \mapsto \operatorname{inl}(\varepsilon)^i \cdot \varepsilon^j`.
-/
noncomputable def iteratedDualNumberBasis : Module.Basis (Fin 2 × Fin 2) R R[ε][ε] :=
  (dualNumberBasis R).smulTower (dualNumberBasis R[ε])

/-- Over a semiring satisfying the strong rank condition, the iterated dual numbers
$`R[\varepsilon][\varepsilon]` have {lean}`R`-rank four. -/
@[simp]
theorem finrank_iteratedDualNumber [StrongRankCondition R] :
    Module.finrank R R[ε][ε] = 4 := by
  simp [Module.finrank_eq_card_basis (iteratedDualNumberBasis R)]

/-- The $`(0, 0)` basis element of {name}`TauCeti.iteratedDualNumberBasis` is $`1`. -/
@[simp]
theorem iteratedDualNumberBasis_zero_zero : iteratedDualNumberBasis R (0, 0) = 1 := by
  simp [iteratedDualNumberBasis]

/-- The $`(1, 0)` basis element of {name}`TauCeti.iteratedDualNumberBasis` is
{lean}`(inl ε : R[ε][ε])`. -/
@[simp]
theorem iteratedDualNumberBasis_one_zero :
    iteratedDualNumberBasis R (1, 0) = inl (ε : R[ε]) := by
  simp [iteratedDualNumberBasis, ← inl_mul_eq_smul]

/-- The $`(0, 1)` basis element of {name}`TauCeti.iteratedDualNumberBasis` is $`\varepsilon`. -/
@[simp]
theorem iteratedDualNumberBasis_zero_one : iteratedDualNumberBasis R (0, 1) = ε := by
  simp [iteratedDualNumberBasis]

/-- The $`(1, 1)` basis element of {name}`TauCeti.iteratedDualNumberBasis` is
{lean}`(ε : R[ε]) • (ε : R[ε][ε]) = inl ε * ε`.
-/
@[simp]
theorem iteratedDualNumberBasis_one_one :
    iteratedDualNumberBasis R (1, 1) = (ε : R[ε]) • (ε : R[ε][ε]) := by
  simp [iteratedDualNumberBasis]

variable {R}

/-- The $`(0, 0)` coordinate of $`z : R[\varepsilon][\varepsilon]` is {lean}`z.fst.fst`. -/
@[simp]
theorem _root_.DualNumber.iteratedDualNumberBasis_repr_zero_zero (z : R[ε][ε]) :
    (iteratedDualNumberBasis R).repr z (0, 0) = z.fst.fst := by
  simp [iteratedDualNumberBasis]

/-- The $`(1, 0)` coordinate of $`z : R[\varepsilon][\varepsilon]` (along {lean}`(inl ε : R[ε][ε])`)
is {lean}`z.fst.snd`. -/
@[simp]
theorem _root_.DualNumber.iteratedDualNumberBasis_repr_one_zero (z : R[ε][ε]) :
    (iteratedDualNumberBasis R).repr z (1, 0) = z.fst.snd := by
  simp [iteratedDualNumberBasis]

/-- The $`(0, 1)` coordinate of $`z : R[\varepsilon][\varepsilon]` (along $`\varepsilon`) is
{lean}`z.snd.fst`. -/
@[simp]
theorem _root_.DualNumber.iteratedDualNumberBasis_repr_zero_one (z : R[ε][ε]) :
    (iteratedDualNumberBasis R).repr z (0, 1) = z.snd.fst := by
  simp [iteratedDualNumberBasis]

/-- The $`(1, 1)` coordinate of $`z : R[\varepsilon][\varepsilon]` (along
{lean}`(inl ε : R[ε][ε]) * ε`) is {lean}`z.snd.snd`. -/
@[simp]
theorem _root_.DualNumber.iteratedDualNumberBasis_repr_one_one (z : R[ε][ε]) :
    (iteratedDualNumberBasis R).repr z (1, 1) = z.snd.snd := by
  simp [iteratedDualNumberBasis]

/-- An {lean}`R`-linear map out of $`R[\varepsilon][\varepsilon]` is determined by its values on
$`1`, {lean}`(inl ε : R[ε][ε])`, $`\varepsilon`, and {lean}`(inl ε : R[ε][ε]) * ε`. -/
theorem iteratedDualNumber_linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    ⦃f g : R[ε][ε] →ₗ[R] M⦄ (h00 : f 1 = g 1) (h10 : f (inl ε) = g (inl ε))
    (h01 : f ε = g ε) (h11 : f (inl ε * ε) = g (inl ε * ε)) : f = g :=
  (iteratedDualNumberBasis R).ext fun ⟨i, j⟩ ↦ by
    fin_cases i <;> fin_cases j <;> simpa [← inl_eps_mul_eps]

end Basis

end TauCeti

namespace MvPolynomial

section DualNumber

variable {R : Type*} [CommSemiring R]

/-- Evaluating a bivariate polynomial {lean}`p` at $`(\operatorname{inl}(\varepsilon), \varepsilon)`
in $`R[\varepsilon][\varepsilon]` keeps its four coefficients of degrees $`\le 1` in each variable.
-/
theorem aeval_inl_eps_eps (p : MvPolynomial (Fin 2) R) :
    aeval ![inl (ε : R[ε]), (ε : R[ε][ε])] p =
      algebraMap R R[ε][ε] (p.coeff 0) +
        p.coeff (Finsupp.single 0 1) • inl (ε : R[ε]) +
        p.coeff (Finsupp.single 1 1) • (ε : R[ε][ε]) +
        p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) • ((ε : R[ε]) • (ε : R[ε][ε])) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply,
      add_smul]
    abel
  | monomial d r =>
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, FunLike.coe_zero,
      FunLike.coe_add, Pi.zero_apply, Pi.add_apply, Finsupp.single_apply, Fin.isValue,
      zero_ne_one, one_ne_zero, ↓reduceIte, add_zero, zero_add]
    rcases d 0 with _ | _ | k₀ <;> rcases d 1 with _ | _ | k₁ <;>
      ext <;> simp [pow_add, mul_assoc, TauCeti.inl_eps_mul_inl_eps, algebraMap_eq_inl']

@[simp]
theorem fst_fst_aeval_inl_eps_eps (p : MvPolynomial (Fin 2) R) :
    (aeval ![inl (ε : R[ε]), (ε : R[ε][ε])] p).fst.fst = p.coeff 0 := by
  simp [aeval_inl_eps_eps, algebraMap_eq_inl']

@[simp]
theorem snd_fst_aeval_inl_eps_eps (p : MvPolynomial (Fin 2) R) :
    (aeval ![inl (ε : R[ε]), (ε : R[ε][ε])] p).fst.snd =
      p.coeff (Finsupp.single 0 1) := by
  simp [aeval_inl_eps_eps, algebraMap_eq_inl']

@[simp]
theorem fst_snd_aeval_inl_eps_eps (p : MvPolynomial (Fin 2) R) :
    (aeval ![inl (ε : R[ε]), (ε : R[ε][ε])] p).snd.fst =
      p.coeff (Finsupp.single 1 1) := by
  simp [aeval_inl_eps_eps, algebraMap_eq_inl']

@[simp]
theorem snd_snd_aeval_inl_eps_eps (p : MvPolynomial (Fin 2) R) :
    (aeval ![inl (ε : R[ε]), (ε : R[ε][ε])] p).snd.snd =
      p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) := by
  simp [aeval_inl_eps_eps, algebraMap_eq_inl']

end DualNumber

end MvPolynomial

namespace TauCeti

section MvPolynomial

variable {R : Type*} [CommSemiring R]

private theorem aeval_inl_eps_eps_repr (z : R[ε][ε]) :
    MvPolynomial.aeval ![inl (ε : R[ε]), (ε : R[ε][ε])]
        (MvPolynomial.C z.fst.fst + MvPolynomial.C z.fst.snd * MvPolynomial.X 0 +
          MvPolynomial.C z.snd.fst * MvPolynomial.X 1 +
          MvPolynomial.C z.snd.snd * MvPolynomial.X 0 * MvPolynomial.X 1) = z := by
  ext <;> simp [algebraMap_eq_inl']

/-- Evaluating bivariate polynomials over {lean}`R` at
$`(\operatorname{inl}(\varepsilon), \varepsilon)` is surjective onto $`R[\varepsilon][\varepsilon]`.
-/
theorem aeval_inl_eps_eps_surjective :
    Function.Surjective
      (MvPolynomial.aeval ![inl (ε : R[ε]), (ε : R[ε][ε])] :
        MvPolynomial (Fin 2) R →ₐ[R] R[ε][ε]) :=
  fun z ↦ ⟨_, aeval_inl_eps_eps_repr z⟩

/-- Evaluating bivariate polynomials over {lean}`R` at
$`(\operatorname{inl}(\varepsilon), \varepsilon)` in $`R[\varepsilon][\varepsilon]` has kernel
$`(X 0^2, X 1^2)`. -/
@[simp]
theorem ker_aeval_inl_eps_eps :
    RingHom.ker
        ((MvPolynomial.aeval ![inl (ε : R[ε]), (ε : R[ε][ε])] :
          MvPolynomial (Fin 2) R →ₐ[R] R[ε][ε]) : MvPolynomial (Fin 2) R →+* R[ε][ε]) =
      Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} := by
  have hspan :
      ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) R)) =
        (fun s ↦ MvPolynomial.monomial s (1 : R)) ''
          {Finsupp.single 0 2, Finsupp.single 1 2} := by
    simp [MvPolynomial.X_pow_eq_monomial]
  refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [RingHom.mem_ker] at hp
    rw [hspan, MvPolynomial.mem_ideal_span_monomial_image]
    intro d hd
    by_contra! hlt
    have hd0 : d 0 < 2 := by
      have := hlt (Finsupp.single 0 2) (Or.inl rfl)
      rw [Finsupp.single_le_iff] at this
      omega
    have hd1 : d 1 < 2 := by
      have := hlt (Finsupp.single 1 2) (Or.inr rfl)
      rw [Finsupp.single_le_iff] at this
      omega
    refine MvPolynomial.mem_support_iff.mp hd ?_
    rcases hp0 : d 0 with _ | _ | _ <;> rcases hp1 : d 1 with _ | _ | _ <;> try omega
    · have hdeq : d = 0 := by ext i; fin_cases i <;> assumption
      simpa [hdeq] using congrArg (fun z : R[ε][ε] ↦ z.fst.fst) hp
    · have hdeq : d = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp_all
      simpa [hdeq] using congrArg (fun z : R[ε][ε] ↦ z.snd.fst) hp
    · have hdeq : d = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp_all
      simpa [hdeq] using congrArg (fun z : R[ε][ε] ↦ z.fst.snd) hp
    · have hdeq : d = Finsupp.single 0 1 + Finsupp.single 1 1 := by
        ext i; fin_cases i <;> simp_all
      simpa [hdeq] using congrArg (fun z : R[ε][ε] ↦ z.snd.snd) hp
  · rintro _ (rfl | rfl) <;> simp [RingHom.mem_ker]

end MvPolynomial

section MvPolynomialQuotient

variable (R : Type*) [CommRing R]

/-- The bivariate polynomial presentation
$`R[X_0, X_1] / (X_0^2, X_1^2) \simeq_{R\text{-alg}} R[\varepsilon][\varepsilon]` of the iterated
dual numbers, sending the residue class of {lean}`(MvPolynomial.X 0 : MvPolynomial (Fin 2) R)` to
{lean}`(inl ε : R[ε][ε])` and the residue class of
{lean}`(MvPolynomial.X 1 : MvPolynomial (Fin 2) R)` to $`\varepsilon`. -/
noncomputable def iteratedDualNumberMvPolynomialQuotientAlgEquiv :
    (MvPolynomial (Fin 2) R ⧸
        Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ 2, MvPolynomial.X 1 ^ 2}) ≃ₐ[R]
      R[ε][ε] :=
  (Ideal.quotientEquivAlgOfEq R (ker_aeval_inl_eps_eps (R := R)).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective aeval_inl_eps_eps_surjective)

variable {R}

/-- {name}`TauCeti.iteratedDualNumberMvPolynomialQuotientAlgEquiv` evaluates a residue class at
$`(\operatorname{inl}(\varepsilon), \varepsilon)`. -/
@[simp]
theorem _root_.MvPolynomial.iteratedDualNumberMvPolynomialQuotientAlgEquiv_mk
    (p : MvPolynomial (Fin 2) R) :
    iteratedDualNumberMvPolynomialQuotientAlgEquiv R
        (Ideal.Quotient.mk (Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2}) p) =
      MvPolynomial.aeval ![inl (ε : R[ε]), (ε : R[ε][ε])] p := by
  simp only [iteratedDualNumberMvPolynomialQuotientAlgEquiv, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk]

/-- {name}`TauCeti.iteratedDualNumberMvPolynomialQuotientAlgEquiv` sends the residue class of
{lean}`(MvPolynomial.X 0 : MvPolynomial (Fin 2) R)` to {lean}`(inl ε : R[ε][ε])`. -/
theorem iteratedDualNumberMvPolynomialQuotientAlgEquiv_mk_X_zero :
    iteratedDualNumberMvPolynomialQuotientAlgEquiv R
        (Ideal.Quotient.mk (Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2})
          (MvPolynomial.X 0)) =
      inl (ε : R[ε]) := by
  simp

/-- {name}`TauCeti.iteratedDualNumberMvPolynomialQuotientAlgEquiv` sends the residue class of
{lean}`(MvPolynomial.X 1 : MvPolynomial (Fin 2) R)` to $`\varepsilon`. -/
theorem iteratedDualNumberMvPolynomialQuotientAlgEquiv_mk_X_one :
    iteratedDualNumberMvPolynomialQuotientAlgEquiv R
        (Ideal.Quotient.mk (Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2})
          (MvPolynomial.X 1)) =
      (ε : R[ε][ε]) := by
  simp

/-- The inverse of {name}`TauCeti.iteratedDualNumberMvPolynomialQuotientAlgEquiv` sends
{lean}`(inl ε : R[ε][ε])` to the residue class of
{lean}`(MvPolynomial.X 0 : MvPolynomial (Fin 2) R)`. -/
@[simp]
theorem iteratedDualNumberMvPolynomialQuotientAlgEquiv_symm_inl_eps :
    (iteratedDualNumberMvPolynomialQuotientAlgEquiv R).symm (inl (ε : R[ε])) =
      Ideal.Quotient.mk (Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2})
        (MvPolynomial.X 0) := by
  rw [AlgEquiv.symm_apply_eq, iteratedDualNumberMvPolynomialQuotientAlgEquiv_mk_X_zero]

/-- The inverse of {name}`TauCeti.iteratedDualNumberMvPolynomialQuotientAlgEquiv` sends
$`\varepsilon` to the residue class of {lean}`(MvPolynomial.X 1 : MvPolynomial (Fin 2) R)`. -/
@[simp]
theorem iteratedDualNumberMvPolynomialQuotientAlgEquiv_symm_eps :
    (iteratedDualNumberMvPolynomialQuotientAlgEquiv R).symm (ε : R[ε][ε]) =
      Ideal.Quotient.mk (Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2})
        (MvPolynomial.X 1) := by
  rw [AlgEquiv.symm_apply_eq, iteratedDualNumberMvPolynomialQuotientAlgEquiv_mk_X_one]

/-- The inverse of {name}`TauCeti.iteratedDualNumberMvPolynomialQuotientAlgEquiv` sends
{lean}`(ε : R[ε]) • (ε : R[ε][ε]) = inl ε * ε` to the residue class of $`X(0) \cdot X(1)`. -/
@[simp]
theorem iteratedDualNumberMvPolynomialQuotientAlgEquiv_symm_smul_eps :
    (iteratedDualNumberMvPolynomialQuotientAlgEquiv R).symm ((ε : R[ε]) • (ε : R[ε][ε])) =
      Ideal.Quotient.mk (Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2})
        (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  rw [← inl_eps_mul_eps, map_mul, iteratedDualNumberMvPolynomialQuotientAlgEquiv_symm_inl_eps,
    iteratedDualNumberMvPolynomialQuotientAlgEquiv_symm_eps, map_mul]

/-- The inverse of {name}`TauCeti.iteratedDualNumberMvPolynomialQuotientAlgEquiv` expands
$`z : R[\varepsilon][\varepsilon]` into the residue class of its four-term multilinear
representative. -/
theorem _root_.DualNumber.iteratedDualNumberMvPolynomialQuotientAlgEquiv_symm_apply
    (z : R[ε][ε]) :
    (iteratedDualNumberMvPolynomialQuotientAlgEquiv R).symm z =
      Ideal.Quotient.mk (Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2})
        (MvPolynomial.C z.fst.fst + MvPolynomial.C z.fst.snd * MvPolynomial.X 0 +
          MvPolynomial.C z.snd.fst * MvPolynomial.X 1 +
          MvPolynomial.C z.snd.snd * MvPolynomial.X 0 * MvPolynomial.X 1) := by
  rw [AlgEquiv.symm_apply_eq, MvPolynomial.iteratedDualNumberMvPolynomialQuotientAlgEquiv_mk,
    aeval_inl_eps_eps_repr]

end MvPolynomialQuotient

end TauCeti
