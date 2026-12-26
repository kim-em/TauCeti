/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Lazard.Evaluation
import scripts.DocRoles

set_option doc.verso true

/-!
# Lazard valuations at points over a base point

Let $`f` be a polynomial in the variables $`X_0, \ldots, X_n` over a commutative ring $`R`, and
single out the last variable $`X_n`, which is the least significant one for the lexicographic order.
Moving it into the coefficients ({name}`MvPolynomial.optionEquivRight` after renaming along
{name}`finSuccEquivLast`) turns $`f` into a polynomial $`g` in the base variables
$`X_0, \ldots, X_{n-1}` with coefficients in $`R[X_n]`. For a base point $`\alpha \in R^n`, Lazard
evaluation of $`g` at the constant polynomials $`C \alpha_i` divides out the base variables and
leaves a univariate polynomial $`q = ` {name}`MvPolynomial.lazardEval` of $`g` at $`C \circ \alpha`,
the Lazard evaluation of $`f` over $`\alpha`, which is nonzero when $`f \ne 0`; it records the
removed base exponents $`u = ` {name}`MvPolynomial.lazardExponent` of $`g` at $`C \circ \alpha`.

This file describes the Lazard invariants of $`f` at a point $`(\alpha, \beta)` above $`\alpha`. The
vector of exponents removed by Lazard evaluation of $`f`, and for $`f \ne 0` its Lazard valuation,
is $`u` with the root multiplicity of $`\beta` in $`q` appended as last entry
({forward}`MvPolynomial.lazardExponent_snoc`, {forward}`MvPolynomial.lazardValuation_snoc`). The
Lazard evaluation of $`f` at $`(\alpha, \beta)` is obtained from $`q` by one more step of division:
it is the trailing coefficient of the Taylor expansion of $`q` at $`\beta`
({forward}`MvPolynomial.lazardEval_snoc`); for $`f \ne 0` this is its lowest nonzero coefficient,
and for $`f = 0` both sides are $`0`.

So, for $`f \ne 0`, at the points of a root section $`\beta = \theta(\alpha)` of the Lazard
evaluations $`q`, the Lazard valuation of $`f` is the removed base exponent vector followed by the
multiplicity of the root, and in a sector between root sections it is the removed base exponent
vector followed by $`0`. Constancy of the removed base exponents and of the root multiplicities over
a base set thus makes the Lazard valuation of a nonzero $`f` constant on each section and sector
above it. This is how Lazard's lifting theorem passes valuation-invariance from the base to the
cylinder.

## Main results

* {forward}`MvPolynomial.lazardExponent_snoc`, {forward}`MvPolynomial.lazardValuation_snoc`: at
  $`(\alpha, \beta)` the removed exponents of $`f`, and for $`f \ne 0` its Lazard valuation, are the
  removed exponents of $`g` at $`\alpha`, followed by the root multiplicity of $`\beta` in the
  Lazard evaluation of $`g` at $`\alpha`.
* {forward}`MvPolynomial.lazardEval_snoc`: the Lazard evaluation of $`f` at $`(\alpha, \beta)` is
  the trailing coefficient of the Taylor expansion at $`\beta` of the Lazard evaluation of $`g` at
  $`\alpha`.
* {forward}`MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map`,
  {forward}`MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map_iff`: the Lazard
  evaluation over $`\alpha` is the ordinary fibre of $`f` over $`\alpha` exactly when that fibre is
  nonzero or $`f = 0`.
* {forward}`MvPolynomial.coeff_lazardEval_optionEquivRight_rename_finSuccEquivLast`: the
  coefficients of the Lazard evaluation of $`g` at $`\alpha` are Taylor coefficients of $`f` at
  $`(\alpha, 0)`.
* {forward}`MvPolynomial.lazardValuation_map_constantCoeff_eq_iff`: $`0` is not a root of the Lazard
  evaluation of $`g` at $`\alpha` exactly when the constant coefficients of $`g` have Lazard
  valuation at $`\alpha` equal to the removed base exponents.

## References

* S. McCallum, A. Parusiński, L. Paunescu, *Validity proof of Lazard's method for CAD
  construction*, Journal of Symbolic Computation 92 (2019), 52–69, Section 2.
-/

public section

open Finsupp

namespace MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ} {f : MvPolynomial (Fin (n + 1)) R}

/-- The exponent obtained by appending the root multiplicity at {lean}`β` of the Lazard evaluation
over {lean}`α` to the base exponents removed there characterizes the Lazard invariants of {lean}`f`
at {forward_lean}`Fin.snoc α β`: the Taylor coefficient of {lean}`f` at that exponent is nonzero,
and those at lexicographically smaller exponents vanish. -/
private theorem coeff_taylor_snoc_lazardExponent_ne_zero_and (hf : f ≠ 0) (α : Fin n → R)
    (β : R) :
    (taylor (Fin.snoc α β) f).coeff
        (snoc ((optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardExponent
          (Polynomial.C ∘ α))
        (((optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardEval
          (Polynomial.C ∘ α)).rootMultiplicity β)) ≠ 0 ∧
      ∀ d, toLex d < toLex (snoc ((optionEquivRight R (Fin n)
          (rename finSuccEquivLast f)).lazardExponent (Polynomial.C ∘ α))
        (((optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardEval
          (Polynomial.C ∘ α)).rootMultiplicity β)) →
        (taylor (Fin.snoc α β) f).coeff d = 0 := by
  set g := optionEquivRight R (Fin n) (rename finSuccEquivLast f)
  have hg : g ≠ 0 := (map_ne_zero_iff _ (optionEquivRight R (Fin n)).injective).2
    ((map_ne_zero_iff _ (rename_injective _ finSuccEquivLast.injective)).2 hf)
  refine ⟨?_, fun d hd ↦ ?_⟩
  · rw [coeff_taylor_snoc, coeff_taylor_lazardExponent, Polynomial.coeff_taylor_rootMultiplicity]
    exact Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero β (lazardEval_ne_zero hg _)
  · rw [← snoc_init_self d, coeff_taylor_snoc]
    rw [← snoc_init_self d, toLex_snoc_lt_toLex_snoc_iff] at hd
    obtain hd | ⟨hd, hk⟩ := hd
    · -- the base exponent is below the removed one, so the whole coefficient in `Xₙ` vanishes
      rw [coeff_taylor_eq_zero_of_lt_lazardExponent hd, map_zero, Polynomial.coeff_zero]
    · -- the base exponent is the removed one, and `Xₙ ^ k` is below the root multiplicity
      rw [hd, coeff_taylor_lazardExponent]
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
        (by rwa [Polynomial.natTrailingDegree_taylor])

/-- The Lazard evaluation of {lean}`f` over a base point {lean}`α`, after moving the last variable
into the coefficients, vanishes exactly when {lean}`f` does. -/
theorem lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_zero_iff (α : Fin n → R) :
    (optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardEval (Polynomial.C ∘ α) = 0 ↔
      f = 0 := by
  rw [lazardEval_eq_zero_iff, EmbeddingLike.map_eq_zero_iff,
    rename_eq_zero_iff_of_injective _ finSuccEquivLast.injective]

/-- *Agreement with ordinary specialization over a base point.* Where the ordinary fibre of
{lean}`f` over {lean}`α`, the univariate polynomial
$`t \mapsto f(\operatorname{snoc}(\alpha, t))`, is nonzero, the Lazard evaluation of {lean}`f`
over {lean}`α` is that fibre. -/
theorem lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map {α : Fin n → R}
    (h : (optionEquivLeft R (Fin n) (rename finSuccEquivLast f)).map (eval α) ≠ 0) :
    (optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardEval (Polynomial.C ∘ α) =
      (optionEquivLeft R (Fin n) (rename finSuccEquivLast f)).map (eval α) := by
  rw [← eval_optionEquivRight] at h ⊢
  exact lazardEval_eq_eval h

/-- The Lazard evaluation of {lean}`f` over a base point {lean}`α` is the ordinary fibre of
{lean}`f` over {lean}`α` exactly when that fibre is nonzero or {lean}`f` is zero. A nonzero
{lean}`f` whose fibre over {lean}`α` vanishes identically has a nonzero Lazard evaluation there. -/
theorem lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map_iff {α : Fin n → R} :
    (optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardEval (Polynomial.C ∘ α) =
        (optionEquivLeft R (Fin n) (rename finSuccEquivLast f)).map (eval α) ↔
      (optionEquivLeft R (Fin n) (rename finSuccEquivLast f)).map (eval α) ≠ 0 ∨ f = 0 := by
  refine ⟨fun h ↦ (ne_or_eq _ 0).imp_right fun h0 ↦ ?_, fun h ↦ ?_⟩
  · rwa [h0, lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_zero_iff] at h
  · obtain h | rfl := h
    · exact lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map h
    · simp

/-- If the ordinary fibre of {lean}`f` over {lean}`α` vanishes only when {lean}`f` is zero, then the
Lazard evaluation of {lean}`f` over {lean}`α` agrees with that fibre. -/
theorem lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map_of_nullified {α : Fin n → R}
    (hnull : (optionEquivLeft R (Fin n) (rename finSuccEquivLast f)).map (eval α) = 0 → f = 0) :
    (optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardEval (Polynomial.C ∘ α) =
      (optionEquivLeft R (Fin n) (rename finSuccEquivLast f)).map (eval α) :=
  lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map_iff.2 ((ne_or_eq _ 0).imp_right hnull)

/-- *Lazard evaluation at a point over a base point.* The exponents removed by Lazard evaluation of
{lean}`f` at {forward_lean}`Fin.snoc α β` are those removed over the base point {lean}`α`, after
moving the last variable into the coefficients, followed by the multiplicity of {lean}`β` as a root
of the resulting Lazard evaluation over {lean}`α`. -/
theorem lazardExponent_snoc (f : MvPolynomial (Fin (n + 1)) R) (α : Fin n → R) (β : R) :
    f.lazardExponent (Fin.snoc α β) =
      snoc ((optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardExponent
          (Polynomial.C ∘ α))
        (((optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardEval
          (Polynomial.C ∘ α)).rootMultiplicity β) := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  exact (lazardExponent_eq_iff hf).2 (coeff_taylor_snoc_lazardExponent_ne_zero_and hf α β)

/-- *The Lazard valuation at a point over a base point.* For $`f \ne 0`, the Lazard valuation of
{lean}`f` at {forward_lean}`Fin.snoc α β` is the vector of base exponents removed by Lazard
evaluation over {lean}`α`, after moving the last variable into the coefficients, with the
multiplicity of {lean}`β` as a root of the resulting Lazard evaluation over {lean}`α` appended. In
particular it is the removed base exponents followed by $`0` when {lean}`β` is not a root. -/
theorem lazardValuation_snoc (hf : f ≠ 0) (α : Fin n → R) (β : R) :
    f.lazardValuation (Fin.snoc α β) =
      toLex (snoc ((optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardExponent
          (Polynomial.C ∘ α))
        (((optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardEval
          (Polynomial.C ∘ α)).rootMultiplicity β)) :=
  lazardValuation_eq_coe_iff.2 (coeff_taylor_snoc_lazardExponent_ne_zero_and hf α β)

/-- The Lazard evaluation of {lean}`f` at {forward_lean}`Fin.snoc α β` is the trailing coefficient
of the Taylor expansion at {lean}`β` of the Lazard evaluation over the base point {lean}`α`, after
moving the last variable into the coefficients. By {name}`Polynomial.trailingCoeff_taylor`, this is
one more step of Lazard's successive division: divide by the largest power of $`X_n - \beta` and
evaluate at {lean}`β`. -/
theorem lazardEval_snoc (f : MvPolynomial (Fin (n + 1)) R) (α : Fin n → R) (β : R) :
    f.lazardEval (Fin.snoc α β) =
      (Polynomial.taylor β ((optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardEval
        (Polynomial.C ∘ α))).trailingCoeff := by
  rw [Polynomial.trailingCoeff_taylor, ← Polynomial.coeff_taylor_rootMultiplicity,
    ← coeff_taylor_lazardExponent, lazardExponent_snoc, coeff_taylor_snoc,
    coeff_taylor_lazardExponent]

/-- The coefficient of $`X_n^k` in the Lazard evaluation of {lean}`f` over the base point {lean}`α`,
after moving the last variable into the coefficients, is the Taylor coefficient of {lean}`f` at
{lean}`(Fin.snoc α 0 : Fin (n + 1) → R)` whose exponent is the vector of base exponents removed over
{lean}`α` followed by {lean}`k`. So over a set of base points where the removed exponents are
constant, the coefficients of the Lazard evaluations are polynomial functions of the base point. -/
theorem coeff_lazardEval_optionEquivRight_rename_finSuccEquivLast
    (f : MvPolynomial (Fin (n + 1)) R) (α : Fin n → R) (k : ℕ) :
    ((optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardEval
        (Polynomial.C ∘ α)).coeff k =
      (taylor (Fin.snoc α 0) f).coeff
        (snoc ((optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardExponent
          (Polynomial.C ∘ α)) k) := by
  rw [coeff_taylor_snoc, Polynomial.taylor_zero, coeff_taylor_lazardExponent]

/-- On a stratum with fixed removed base exponents, Lazard evaluation in the last variable
is specialization of a single polynomial family. Its coefficients are polynomial in the base
point, including where the ordinary fiber is nullified. The coefficient ring need not be a
domain. -/
theorem exists_polynomial_map_eq_lazardEval (f : MvPolynomial (Fin (n + 1)) R)
    (e : Fin n →₀ ℕ) :
    ∃ P : Polynomial (MvPolynomial (Fin n) R), ∀ α : Fin n → R,
      (optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardExponent
        (Polynomial.C ∘ α) = e →
      P.map (eval α) =
        (optionEquivRight R (Fin n) (rename finSuccEquivLast f)).lazardEval
          (Polynomial.C ∘ α) := by
  classical
  let T := taylor (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) (map C f)
  let c (j : ℕ) : MvPolynomial (Fin n) R :=
    eval₂ C (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin n) R) X 0) (T.coeff (snoc e j))
  have hc (α : Fin n → R) (j : ℕ) :
      eval α (c j) = (taylor (Fin.snoc α 0) f).coeff (snoc e j) := by
    have hcoords :
        (fun i ↦ eval α (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin n) R) X 0 i)) =
          Fin.snoc α 0 := by
      ext i
      cases i using Fin.lastCases <;> simp
    have hC : (eval α).comp (C : R →+* MvPolynomial (Fin n) R) = RingHom.id R := by
      ext r
      simp
    simp only [c, eval_eval₂, hC, hcoords, eval₂_id, T,
      eval_coeff_taylor_map_C]
  refine ⟨∑ j ∈ Finset.range (f.degreeOf (Fin.last n) + 1), Polynomial.monomial j (c j),
    fun α hα ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun j ↦ ?_⟩
  rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]
  rw [coeff_lazardEval_optionEquivRight_rename_finSuccEquivLast, hα]
  split_ifs with hj
  · exact hc α j
  · symm
    apply notMem_support_iff.1
    apply notMem_support_of_degreeOf_lt (Fin.last n)
    rw [degreeOf_taylor, snoc_last]
    omega

section ConstantCoeff

/-- The Taylor coefficients of the constant coefficients of {lean}`g`, taken coefficientwise, are
the constant coefficients of the Taylor coefficients of {lean}`g` at the corresponding constant
polynomials. -/
theorem coeff_taylor_map_constantCoeff (g : MvPolynomial (Fin n) (Polynomial R)) (α : Fin n → R)
    (d : Fin n →₀ ℕ) :
    (taylor α (map Polynomial.constantCoeff g)).coeff d =
      ((taylor (Polynomial.C ∘ α) g).coeff d).coeff 0 := by
  rw [← Polynomial.constantCoeff_apply, ← coeff_map, map_taylor]
  simp

/-- *The root $`0` of a Lazard evaluation.* Let {lean}`g` be a polynomial in the base variables with
univariate polynomial coefficients. Its Lazard evaluation over {lean}`α` does not vanish at $`0`
exactly when the Lazard valuation at {lean}`α` of the polynomial of constant coefficients of
{lean}`g` is the vector of base exponents removed by that evaluation. Otherwise this valuation is
lexicographically larger. -/
theorem lazardValuation_map_constantCoeff_eq_iff (g : MvPolynomial (Fin n) (Polynomial R))
    (α : Fin n → R) :
    (map Polynomial.constantCoeff g).lazardValuation α =
        toLex (g.lazardExponent (Polynomial.C ∘ α)) ↔
      ¬(g.lazardEval (Polynomial.C ∘ α)).IsRoot 0 := by
  rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
    ← coeff_taylor_lazardExponent, ← coeff_taylor_map_constantCoeff]
  refine ⟨coeff_taylor_ne_zero_of_lazardValuation_eq, fun h ↦ lazardValuation_eq_coe_iff.2
    ⟨h, fun d hd ↦ ?_⟩⟩
  rw [coeff_taylor_map_constantCoeff, coeff_taylor_eq_zero_of_lt_lazardExponent hd,
    Polynomial.coeff_zero]

end ConstantCoeff

end MvPolynomial
