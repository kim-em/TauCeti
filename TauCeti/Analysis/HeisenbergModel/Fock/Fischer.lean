/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Moment
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Analysis.Complex.Basic
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fischer pairing of polynomial vectors in the Fock model

Let $`\omega_{\varepsilon}` be the Weil representation of $`U(\varepsilon)` on the Fock space
$`\mathcal{F}(\varepsilon)` and $`v_P` the polynomial vector of a complex polynomial $`P`
({name}`TauCeti.Fock.polyVector`). This file computes the inner products of polynomial vectors and
the matrix coefficients of $`\omega_{\varepsilon}` between them, and shows that the polynomial
vectors are dense.

* _Commutation rules._ The raising and lowering operators $`A_j`, $`B_j` move across
  $`\omega_{\varepsilon}(u)` in a matrix coefficient:
  $`\langle v_Q, \omega_{\varepsilon}(u) v_{A_j P}\rangle = \sum_i u_{ij} \varepsilon_i \langle v_{B_i Q}, \omega_{\varepsilon}(u) v_P\rangle`
  and
  $`\langle v_Q, \omega_{\varepsilon}(u) v_{B_j P}\rangle = \varepsilon_j \sum_i \operatorname{conj}(u_{ij}) \langle v_{A_i Q}, \omega_{\varepsilon}(u) v_P\rangle`.
* _The Fischer pairing._ Multiplication by $`X_i` is adjoint to $`\partial_i`, so
  $`\langle v_P, v_Q\rangle` is the constant term of $`(\operatorname{conj}(P))(\partial) Q`, with
  $`\operatorname{conj}(P)` the polynomial with conjugate coefficients: the jet pairing
  {name}`MvPolynomial.jetPairing`. The vectors of distinct monomials are orthogonal and
  $`\langle v_{X^{\mu}}, v_{X^{\mu}}\rangle = \mu!`. A linear substitution of the variables by a
  matrix $`g` is adjoint to the substitution by $`g^{\mathsf{H}}`.
* _Density._ The polynomial vectors are dense in $`\mathcal{F}(\varepsilon)`.

The commutation rules come from differentiating, at $`t = 0`, the identity
$`\langle v_Q, \omega_{\varepsilon}(u) \varrho(t x) v_P\rangle = \operatorname{conj}\langle \omega_{\varepsilon}(u) v_P, \varrho(-t u x) v_Q\rangle`,
which holds because $`\omega_{\varepsilon}(u)` moves $`\varrho(x)` to $`\varrho(u x)` and
$`\varrho(-y)` is the adjoint of $`\varrho(y)`; the Heisenberg derivatives of polynomial vectors are
{name}`TauCeti.Fock.hasDerivAt_heisenbergRep_polyVector`. Taking $`x = c e_j` with $`c = 1` and
$`c = I` separates the two rules, and $`u = 1` gives the adjointness of $`X_i` and $`\partial_i`.
Density holds because every translate $`\varrho(y) e` of the vacuum has finite moments, so is a
limit of polynomial vectors ({name}`TauCeti.Fock.exists_tendsto_moment`), and a bounded map is
determined by its values on these translates ({name}`TauCeti.ReproducingModel.hom_ext`).

## Main results

* {forward}`TauCeti.Fock.innerSL_weilRep_raiseOp`, {forward}`TauCeti.Fock.innerSL_weilRep_lowerOp`:
  the commutation rules.
* {forward}`TauCeti.Fock.innerSL_polyVector_raiseOp`,
  {forward}`TauCeti.Fock.innerSL_polyVector_lowerOp`: $`A_i` is adjoint to $`\varepsilon_i B_i`, and
  $`B_i` to $`\varepsilon_i A_i`.
* {forward}`TauCeti.Fock.innerSL_polyVector_X_mul`:
  $`\langle v_{X_i P}, v_Q\rangle = \langle v_P, v_{\partial_i Q}\rangle`.
* {forward}`TauCeti.Fock.innerSL_polyVector`:
  $`\langle v_P, v_Q\rangle = ((\operatorname{conj}(P))(\partial) Q)(0)`.
* {forward}`TauCeti.Fock.innerSL_polyVector_monomial`: the monomial vectors are orthogonal with
  squared norms $`\mu!`.
* {forward}`TauCeti.Fock.innerSL_polyVector_polynomialAction`:
  $`\langle v_Q, v_{g \cdot P}\rangle = \langle v_{g^{\mathsf{H}} \cdot Q}, v_P\rangle`.
* {forward}`TauCeti.Fock.denseRange_polyVector`,
  {forward}`TauCeti.Fock.eq_zero_of_forall_innerSL_polyVector_eq_zero`: the polynomial vectors are
  dense, so a vector orthogonal to all of them is zero.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit 72fead1, Apache 2.0, Copyright
2026 Anthropic, PBC), file
[src/Lib/Weil/Fock/PolynomialVectors.lean](https://github.com/lsernau/grh-lean/blob/72fead1/src/Lib/Weil/Fock/PolynomialVectors.lean)
(New.Fock.fockMatrixCoeff_raiseOp, New.Fock.fockMatrixCoeff_lowerOp, New.Fock.fockInner_X_mul,
New.Fock.fockInner_polyVector, New.Fock.fockInner_polyVector_monomial,
New.Fock.denseRange_polyVector); its New.Fock.realWeil_vacVector_apply_zero is
{name}`TauCeti.Fock.weilRep_vacuum_apply_zero` in
{module}`TauCeti.Analysis.HeisenbergModel.Fock.Basic`. The source's fockPairing of two polynomials
is here the jet pairing of a polynomial with a polynomial viewed as a power series, and its lowering
rule is stated with the sign on the right.
{forward}`TauCeti.Fock.innerSL_polyVector_polynomialAction` is the Fock form of
New.fockPairing_linSubst in
[src/Lib/GLn/SchurModule/Basic.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/GLn/SchurModule/Basic.lean)
of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6, Apache 2.0).

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  part I*, Comm. Pure Appl. Math. 14 (1961), 187–214.
* G. B. Folland, _Harmonic analysis in phase space_, Ann. of Math. Stud. 122 (1989), Chapter 1.
-/

public noncomputable section

open MeasureTheory Complex Finset MvPolynomial
open scoped ComplexConjugate Matrix

namespace TauCeti.Fock

open ReproducingModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-! ### Commutation rules -/

/-- The derivative at $`t = 0` of
$`\langle v_Q, \omega_{\varepsilon}(u) \varrho(t x) v_P\rangle = \operatorname{conj}\langle \omega_{\varepsilon}(u) v_P, \varrho(-t u x) v_Q\rangle`.
-/
private theorem innerSL_weilRep_heisenbergDeriv (u : unitaryGroup ε) (x : ι → ℂ)
    (P Q : MvPolynomial ι ℂ) :
    ReproducingModel.innerSL (polyVector ε Q)
        (weilRep ε u (polyVector ε (heisenbergDeriv ε x P))) =
      conj (ReproducingModel.innerSL (weilRep ε u (polyVector ε P))
        (polyVector ε (heisenbergDeriv ε (-(u • x)) Q))) := by
  have h_move (t : ℝ) :
      ReproducingModel.innerSL (polyVector ε Q)
          (weilRep ε u (heisenbergRep (t • x) (polyVector ε P))) =
        conj (ReproducingModel.innerSL (weilRep ε u (polyVector ε P))
          (heisenbergRep (t • -(u • x)) (polyVector ε Q))) := by
    rw [weilRep_heisenbergRep, ← conj_innerSL, innerSL_heisenbergRep_left, smul_def, smul_def,
      Matrix.mulVec_smul, smul_neg]
  have h₁ := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((ReproducingModel.innerSL (polyVector ε Q)).comp (weilRep ε u)).restrictScalars
      ℝ).hasFDerivAt (hasDerivAt_heisenbergRep_polyVector x P)
  have h₂ := (HasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((ReproducingModel.innerSL (weilRep ε u (polyVector ε P))).restrictScalars ℝ).hasFDerivAt
      (hasDerivAt_heisenbergRep_polyVector (-(u • x)) Q)).star
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.comp_apply, h_move, starRingEnd_apply] at h₁
  rw [starRingEnd_apply]
  exact h₁.unique h₂

/-- Both commutation rules, as the vanishing of their two differences. -/
private theorem commutation_rules (u : unitaryGroup ε) (P Q : MvPolynomial ι ℂ) (j : ι) :
    ReproducingModel.innerSL (polyVector ε Q) (weilRep ε u (polyVector ε (raiseOp ε j P))) -
        ∑ i, ((u : GL ι ℂ) : Matrix ι ι ℂ) i j * ((ε i : ℤ) : ℂ) *
          ReproducingModel.innerSL (polyVector ε (lowerOp ε i Q))
            (weilRep ε u (polyVector ε P)) = 0 ∧
      ((ε j : ℤ) : ℂ) * ReproducingModel.innerSL (polyVector ε Q)
          (weilRep ε u (polyVector ε (lowerOp ε j P))) -
        ∑ i, conj (((u : GL ι ℂ) : Matrix ι ι ℂ) i j) *
          ReproducingModel.innerSL (polyVector ε (raiseOp ε i Q))
            (weilRep ε u (polyVector ε P)) = 0 := by
  refine Complex.eq_zero_of_forall_mul_eq_conj_mul fun c ↦ ?_
  have h := innerSL_weilRep_heisenbergDeriv u (Pi.single j c) P Q
  simp only [heisenbergDeriv_single, smul_def, heisenbergDeriv_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, map_sub, map_smul, map_sum, smul_eq_mul, Pi.neg_apply,
    Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ite_true, conj_innerSL, map_mul, map_neg, conj_conj, conj_sign] at h
  set U := ((u : GL ι ℂ) : Matrix ι ι ℂ)
  -- `h` reads `c a₁ - conj c ε_j a₂ = ∑ i, (-(conj (U i j) conj c) b₁ i - -(U i j c) ε i b₂ i)`.
  have h_sum : ∑ i, (-(conj (U i j) * conj c) *
        ReproducingModel.innerSL (polyVector ε (raiseOp ε i Q)) (weilRep ε u (polyVector ε P)) -
      -(U i j * c) * ((ε i : ℤ) : ℂ) *
        ReproducingModel.innerSL (polyVector ε (lowerOp ε i Q)) (weilRep ε u (polyVector ε P))) =
      c * ∑ i, U i j * ((ε i : ℤ) : ℂ) *
          ReproducingModel.innerSL (polyVector ε (lowerOp ε i Q)) (weilRep ε u (polyVector ε P)) -
        conj c * ∑ i, conj (U i j) *
          ReproducingModel.innerSL (polyVector ε (raiseOp ε i Q))
            (weilRep ε u (polyVector ε P)) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  linear_combination h + h_sum

/-- *The raising rule.* The raising operator $`A_j` on the right of a matrix coefficient of
$`\omega_{\varepsilon}(u)` becomes $`\sum_i u_{ij} \varepsilon_i B_i` on the left:
$`\langle v_Q, \omega_{\varepsilon}(u) v_{A_j P}\rangle = \sum_i u_{ij} \varepsilon_i \langle v_{B_i Q}, \omega_{\varepsilon}(u) v_P\rangle`.
-/
theorem innerSL_weilRep_raiseOp (u : unitaryGroup ε) (P Q : MvPolynomial ι ℂ) (j : ι) :
    ReproducingModel.innerSL (polyVector ε Q) (weilRep ε u (polyVector ε (raiseOp ε j P))) =
      ∑ i, ((u : GL ι ℂ) : Matrix ι ι ℂ) i j * ((ε i : ℤ) : ℂ) *
        ReproducingModel.innerSL (polyVector ε (lowerOp ε i Q)) (weilRep ε u (polyVector ε P)) :=
  sub_eq_zero.1 (commutation_rules u P Q j).1

/-- *The lowering rule.* The lowering operator $`B_j` on the right of a matrix coefficient of
$`\omega_{\varepsilon}(u)` becomes $`\varepsilon_j \sum_i \operatorname{conj}(u_{ij}) A_i` on the
left:
$`\langle v_Q, \omega_{\varepsilon}(u) v_{B_j P}\rangle = \varepsilon_j \sum_i \operatorname{conj}(u_{ij}) \langle v_{A_i Q}, \omega_{\varepsilon}(u) v_P\rangle`.
-/
theorem innerSL_weilRep_lowerOp (u : unitaryGroup ε) (P Q : MvPolynomial ι ℂ) (j : ι) :
    ReproducingModel.innerSL (polyVector ε Q) (weilRep ε u (polyVector ε (lowerOp ε j P))) =
      ((ε j : ℤ) : ℂ) * ∑ i, conj (((u : GL ι ℂ) : Matrix ι ι ℂ) i j) *
        ReproducingModel.innerSL (polyVector ε (raiseOp ε i Q)) (weilRep ε u (polyVector ε P)) := by
  rw [← sub_eq_zero.1 (commutation_rules u P Q j).2, ← mul_assoc, sign_mul_sign, one_mul]

/-- The raising operator $`A_i` is adjoint to $`\varepsilon_i B_i`:
$`\langle v_Q, v_{A_i P}\rangle = \varepsilon_i \langle v_{B_i Q}, v_P\rangle`, the case $`u = 1` of
the raising rule. -/
theorem innerSL_polyVector_raiseOp (P Q : MvPolynomial ι ℂ) (i : ι) :
    ReproducingModel.innerSL (polyVector ε Q) (polyVector ε (raiseOp ε i P)) =
      ((ε i : ℤ) : ℂ) *
        ReproducingModel.innerSL (polyVector ε (lowerOp ε i Q)) (polyVector ε P) := by
  simpa [Matrix.one_apply] using innerSL_weilRep_raiseOp (ε := ε) 1 P Q i

/-- The lowering operator $`B_i` is adjoint to $`\varepsilon_i A_i`:
$`\langle v_Q, v_{B_i P}\rangle = \varepsilon_i \langle v_{A_i Q}, v_P\rangle`, the case $`u = 1` of
the lowering rule. -/
theorem innerSL_polyVector_lowerOp (P Q : MvPolynomial ι ℂ) (i : ι) :
    ReproducingModel.innerSL (polyVector ε Q) (polyVector ε (lowerOp ε i P)) =
      ((ε i : ℤ) : ℂ) *
        ReproducingModel.innerSL (polyVector ε (raiseOp ε i Q)) (polyVector ε P) := by
  simpa [Matrix.one_apply] using innerSL_weilRep_lowerOp (ε := ε) 1 P Q i

/-! ### The Fischer pairing -/

/-- Multiplication by $`X_i` is adjoint to $`\partial_i`:
$`\langle v_{X_i P}, v_Q\rangle = \langle v_P, v_{\partial_i Q}\rangle`. -/
theorem innerSL_polyVector_X_mul (P Q : MvPolynomial ι ℂ) (i : ι) :
    ReproducingModel.innerSL (polyVector ε (X i * P)) (polyVector ε Q) =
      ReproducingModel.innerSL (polyVector ε P) (polyVector ε (pderiv i Q)) := by
  -- The adjointness of `B_i` if `ε i = 1` and of `A_i` if `ε i = -1`.
  rcases Int.units_eq_one_or (ε i) with hε | hε
  · simpa [hε] using (innerSL_polyVector_lowerOp (ε := ε) Q P i).symm
  · simpa [hε] using (innerSL_polyVector_raiseOp (ε := ε) Q P i).symm

/-- *The Fischer pairing*: $`\langle v_P, v_Q\rangle = ((\operatorname{conj}(P))(\partial) Q)(0)`,
the jet pairing of {lean}`Q` with the polynomial $`\operatorname{conj}(P)` with conjugate
coefficients. -/
theorem innerSL_polyVector (P Q : MvPolynomial ι ℂ) :
    ReproducingModel.innerSL (polyVector ε P) (polyVector ε Q) =
      jetPairing (map (starRingEnd ℂ) P) (Q : MvPowerSeries ι ℂ) := by
  induction P using MvPolynomial.induction_on generalizing Q with
  | C a =>
    have h_C : polyVector ε (C a) = a • vacuum := by
      rw [C_eq_smul_one, map_smul, polyVector_one]
    have h_zero : holomorphicCoord ε 0 = 0 := by
      ext i
      simp [holomorphicCoord_apply]
    simp [h_C, h_zero, gaussian_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPolynomial.coeff_coe, eval_zero, constantCoeff_eq]
  | add P P' hP hP' => simp [hP, hP']
  | mul_X P i hP =>
    rw [mul_comm P (X i), innerSL_polyVector_X_mul, hP, ← MvPowerSeries.pderiv_coe,
      ← jetPairing_mul_X, mul_comm (X i) P, map_mul (MvPolynomial.map (starRingEnd ℂ)), map_X]

/-- The vectors of distinct monomials are orthogonal, and
$`\langle v_{X^{\mu}}, v_{X^{\mu}}\rangle = \mu!`. -/
theorem innerSL_polyVector_monomial (μ μ' : ι →₀ ℕ) :
    ReproducingModel.innerSL (polyVector ε (monomial μ 1)) (polyVector ε (monomial μ' 1)) =
      if μ = μ' then μ.prod fun _ n ↦ (n.factorial : ℂ) else 0 := by
  rw [innerSL_polyVector, map_monomial, map_one, jetPairing_monomial, MvPolynomial.coeff_coe,
    coeff_monomial]
  simp

/-- The substitution $`X_b \mapsto \sum_a g_{ab} X_a` ({lean}`TauCeti.polynomialAction g`) is
adjoint to the substitution by the conjugate transpose:
$`\langle v_Q, v_{g \cdot P}\rangle = \langle v_{g^{\mathsf{H}} \cdot Q}, v_P\rangle`. -/
theorem innerSL_polyVector_polynomialAction (g : Matrix ι ι ℂ) (P Q : MvPolynomial ι ℂ) :
    ReproducingModel.innerSL (polyVector ε Q) (polyVector ε (polynomialAction g P)) =
      ReproducingModel.innerSL (polyVector ε (polynomialAction gᴴ Q)) (polyVector ε P) := by
  -- In the jet pairing, `linearSubst gᵀ` moves across as `linearSubst g`, and conjugating the
  -- coefficients of `linearSubst gᴴᵀ Q` gives `linearSubst g` of the conjugated `Q`.
  have h_map : (gᴴᵀ).map (starRingEnd ℂ) = g := by
    ext i j
    simp
  simp only [innerSL_polyVector, polynomialAction_eq_linearSubst_transpose, jetPairing_linearSubst,
    map_linearSubst, h_map, Matrix.transpose_transpose]

/-! ### Density -/

/-- *Density*: the polynomial vectors are dense in the Fock space. -/
theorem denseRange_polyVector : DenseRange (polyVector ε) := by
  -- The closure `V` of the range contains every translate of the vacuum: it has finite moments,
  -- so it is a limit of polynomial vectors in the moment of order `0`, which is the norm.
  let V := (LinearMap.range (polyVector ε)).topologicalClosure
  -- The quotient by `V` is a Banach space because `V` is closed.
  have hV : IsClosed (V : Set (FockSpace ε)) := Submodule.isClosed_topologicalClosure _
  have h_mem (y : ι → ℂ) : heisenbergRep y (vacuum : FockSpace ε) ∈ V := by
    obtain ⟨P, hP⟩ := exists_tendsto_moment (hasFiniteMoments_vacuum.heisenbergRep y)
    have h_tendsto : Filter.Tendsto (fun n ↦ polyVector ε (P n)) Filter.atTop
        (nhds (heisenbergRep y vacuum)) := by
      simpa [moment_zero, eNorm_sub_rev, tendsto_iff_eNorm_sub_tendsto_zero] using hP 0
    exact mem_closure_of_tendsto h_tendsto
      (.of_forall fun n ↦ LinearMap.mem_range_self _ (P n))
  -- A bounded map is determined by its values on these translates, so the quotient map vanishes.
  have h_zero : V.mkQL = 0 := hom_ext fun y ↦ by simpa using h_mem y
  intro v
  have hv : v ∈ V := (Submodule.Quotient.mk_eq_zero _).1 congr($h_zero v)
  rwa [← LinearMap.coe_range]

/-- A Fock vector orthogonal to every polynomial vector is zero, since the polynomial vectors
are dense. -/
theorem eq_zero_of_forall_innerSL_polyVector_eq_zero {w : FockSpace ε}
    (h : ∀ Q, ReproducingModel.innerSL (polyVector ε Q) w = 0) : w = 0 :=
  eq_zero_of_innerSL_self <|
    denseRange_polyVector.induction_on (p := fun v ↦ ReproducingModel.innerSL v w = 0) w
    (isClosed_eq (ReproducingModel.innerSL.continuous.clm_apply continuous_const)
      continuous_const) h

end TauCeti.Fock
