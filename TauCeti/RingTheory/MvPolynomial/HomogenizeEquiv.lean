/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.MvPolynomial.Block.Homogenize
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Fixed-degree homogenization of bounded-degree polynomials

Adjoin one homogenizing variable $`X_0`, the variable {name}`none`, to the affine variables $`X_j`,
the variables {forward_lean}`some j`. Homogenization in degree $`d` sends a polynomial $`f` of total
degree at most $`d` to the form $`X_0^d f(X / X_0)` of degree $`d`: the monomial $`c X^\alpha` with
$`|\alpha| \le d` becomes $`c X_0^{d - |\alpha|} X^\alpha`. It is the one-block case of
{name}`MvPolynomial.blockHomogenize`, with the block variable renamed to {name}`none` and the affine
variables to {name}`some`.

Homogenization in degree $`d` is a linear equivalence {forward}`MvPolynomial.homogenizeEquiv`
applied to $`\sigma`, $`R` and $`d`, written MvPolynomial.homogenizeEquiv σ R d from the polynomials
of total degree at most $`d` onto the homogeneous polynomials of degree $`d`, whose inverse sets
$`X_0 = 1`. It identifies the coefficient space of bounded affine polynomials with the space of
forms of degree $`d` in one more variable, and it turns products of bounded polynomials into
products of forms, $`H_{d+e}(f g) = H_d(f) H_e(g)`.

## Main definitions

* {forward}`MvPolynomial.homogenizeEquiv` applied to $`\sigma`, $`R` and $`d`, written
  MvPolynomial.homogenizeEquiv σ R d: homogenization in degree $`d`, as a linear equivalence between
  $`\operatorname{restrictTotalDegree}(\sigma, R, d)` and
  $`\operatorname{homogeneousSubmodule}(\operatorname{Option}(\sigma), R, d)`.

## Main results

* {forward}`MvPolynomial.homogenizeEquiv_monomial`: $`c X^\alpha` maps to
  $`c X_0^{d - |\alpha|} X^\alpha`.
* {forward}`MvPolynomial.coeff_homogenizeEquiv`: the coefficients of a homogenization are those of
  the original polynomial, at the exponents of degree $`d`.
* {forward}`MvPolynomial.coe_homogenizeEquiv_symm_apply`: the inverse sets $`X_0 = 1`.
* {forward}`MvPolynomial.homogenizeEquiv_mul`: homogenization is multiplicative, adding the degrees.
* {forward}`MvPolynomial.aeval_aeval_option_elim_one_X`,
  {forward}`MvPolynomial.pderiv_aeval_option_elim_one_X`: setting $`X_0 = 1` and then evaluating at
  $`w` is evaluating at $`(1, w)`, and it commutes with the partial derivatives in the affine
  variables.

## References

* J.-M. Couveignes, _Enumerating number fields_, Ann. of Math. 192 (2020), §3.
-/

public section

namespace MvPolynomial

open Finsupp

variable {σ R : Type*} [CommSemiring R]

/-- The variables {lean}`Option σ` as the one-block variables {lean}`Unit ⊕ σ`: {name}`none` is the
homogenizing variable and {forward_lean}`some j` is the affine variable $`j`. -/
private def homogenizeVarEquiv : Option σ ≃ Unit ⊕ σ :=
  (Equiv.optionEquivSumPUnit σ).trans (Equiv.sumComm _ _)

private theorem coe_homogenizeVarEquiv_symm :
    ⇑(homogenizeVarEquiv (σ := σ)).symm = Sum.elim (fun _ ↦ none) some := by
  funext v
  rcases v with ⟨⟩ | j <;> rfl

private theorem sumElim_none_some_injective :
    Function.Injective (Sum.elim (fun _ : Unit ↦ (none : Option σ)) some) := by
  rw [← coe_homogenizeVarEquiv_symm]
  exact Equiv.injective _

private theorem option_elim_comp_sumElim {S : Type*} [One S] (x : σ → S) :
    Option.elim' 1 x ∘ Sum.elim (fun _ : Unit ↦ none) some = Sum.elim (fun _ : Unit ↦ 1) x := by
  funext v
  rcases v with ⟨⟩ | j <;> rfl

/-- With a single block, block homogeneity is ordinary homogeneity. -/
private theorem isWeightedHomogeneous_unit_iff {F : MvPolynomial (Unit ⊕ σ) R} {d : ℕ} :
    F.IsWeightedHomogeneous
        (fun v ↦ if Sum.elim id (fun _ : σ ↦ ()) v = () then 1 else 0) d ↔
      F.IsHomogeneous d := by
  -- Every variable lies in the single block, so the block weight is the constant weight `1`.
  have hw : (fun v : Unit ⊕ σ ↦ if Sum.elim id (fun _ : σ ↦ ()) v = () then 1 else 0) =
      (1 : Unit ⊕ σ → ℕ) :=
    _root_.funext fun _ ↦ by simp
  rw [hw]
  rfl

/-- Renamed to {lean}`Option σ`, the exponent of the one-block homogenization of $`X^\alpha` in
degree {lean}`d` is $`\alpha` with $`d - |\alpha|` at {name}`none`. -/
private theorem mapDomain_blockHomogenizeExponent_unit (d : ℕ) (s : σ →₀ ℕ) :
    (blockHomogenizeExponent (fun _ : σ ↦ ()) (fun _ ↦ d) s).mapDomain
        (Sum.elim (fun _ ↦ none) some) = single none (d - s.degree) + s.mapDomain some := by
  ext v
  rcases v with _ | j
  · refine (mapDomain_apply_of_injective sumElim_none_some_injective _ (Sum.inl ())).trans ?_
    simp [mapDomain_apply_eq_degree, mapDomain_of_notMem_range]
  · refine (mapDomain_apply_of_injective sumElim_none_some_injective _ (Sum.inr j)).trans ?_
    simp [mapDomain_apply_of_injective (Option.some_injective σ)]

/-- The underlying polynomial map of homogenization in degree {lean}`d`. -/
private noncomputable def homogenizeFun (d : ℕ) (f : MvPolynomial σ R) :
    MvPolynomial (Option σ) R :=
  rename (Sum.elim (fun _ ↦ none) some) (blockHomogenize (fun _ : σ ↦ ()) (fun _ ↦ d) f)

private theorem isHomogeneous_homogenizeFun (d : ℕ) (f : MvPolynomial σ R) :
    (homogenizeFun d f).IsHomogeneous d := by
  classical
  exact (isWeightedHomogeneous_unit_iff.1
    (isWeightedHomogeneous_blockHomogenize (fun _ : σ ↦ ()) (fun _ ↦ d) f ())).rename_isHomogeneous

private theorem aeval_homogenizeFun_one_X {d : ℕ} {f : MvPolynomial σ R}
    (hf : f ∈ restrictTotalDegree σ R d) :
    aeval (R := R) (Option.elim' 1 X) (homogenizeFun d f) = f := by
  rw [homogenizeFun, aeval_rename, option_elim_comp_sumElim]
  refine aeval_blockHomogenize_one_X _ _ fun e he _ ↦ ?_
  rw [mapDomain_apply_eq_degree]
  exact (le_totalDegree he).trans ((mem_restrictTotalDegree σ d f).1 hf)

private theorem homogenizeFun_aeval_one_X {d : ℕ} {F : MvPolynomial (Option σ) R}
    (hF : F.IsHomogeneous d) :
    homogenizeFun d (aeval (R := R) (Option.elim' 1 X) F) = F := by
  classical
  have hG : rename (Sum.elim (fun _ ↦ none) some) (rename homogenizeVarEquiv F) = F := by
    rw [rename_rename, ← coe_homogenizeVarEquiv_symm, Equiv.symm_comp_self, rename_id_apply]
  conv_lhs => rw [← hG, aeval_rename, option_elim_comp_sumElim]
  rw [homogenizeFun, blockHomogenize_aeval_one_X _ _ fun _ ↦
    isWeightedHomogeneous_unit_iff.2 hF.rename_isHomogeneous, hG]

variable (σ R) in
/-- Homogenization in degree {lean}`d`: the linear equivalence from the polynomials of total degree
at most {lean}`d` in the variables {lean}`σ` to the homogeneous polynomials of degree {lean}`d` in
the variables {lean}`Option σ`, sending $`c X^\alpha` to $`c X_0^{d - |\alpha|} X^\alpha`, where
$`X_0` = {lean}`(X none : MvPolynomial (Option σ) R)` and $`X_j = X(\operatorname{some}(j))`. Its
inverse sets $`X_0 = 1`. -/
noncomputable def homogenizeEquiv (d : ℕ) :
    restrictTotalDegree σ R d ≃ₗ[R] homogeneousSubmodule (Option σ) R d where
  toFun f := ⟨homogenizeFun d f.val, isHomogeneous_homogenizeFun d f.val⟩
  invFun F := ⟨aeval (R := R) (Option.elim' 1 X) F.val,
    aeval_option_elim_one_X_mem_restrictTotalDegree
      (homogeneousSubmodule_le_restrictTotalDegree _ _ le_rfl F.property)⟩
  map_add' f g := Subtype.ext <| by
    simp only [Submodule.coe_add, homogenizeFun, blockHomogenize_add, map_add]
  map_smul' c f := Subtype.ext <| by
    simp only [SetLike.val_smul, homogenizeFun, blockHomogenize_smul, map_smul, RingHom.id_apply]
  left_inv f := Subtype.ext (aeval_homogenizeFun_one_X (d := d) (f := f.val) f.property)
  right_inv F := Subtype.ext (homogenizeFun_aeval_one_X (d := d) (F := F.val) F.property)

/-- Homogenization in degree {lean}`d` is the one-block block homogenization with block degree
{lean}`d`, with the homogenizing variable renamed to {name}`none` and the affine variable $`j` to
{forward_lean}`some j`. -/
theorem coe_homogenizeEquiv_apply {d : ℕ} (f : restrictTotalDegree σ R d) :
    (homogenizeEquiv σ R d f : MvPolynomial (Option σ) R) =
      rename (Sum.elim (fun _ ↦ none) some)
        (blockHomogenize (fun _ : σ ↦ ()) (fun _ ↦ d) (f : MvPolynomial σ R)) :=
  (rfl)

/-- The inverse of homogenization sets the homogenizing variable $`X_0` =
{lean}`(X none : MvPolynomial (Option σ) R)` to $`1`. -/
@[simp]
theorem coe_homogenizeEquiv_symm_apply {d : ℕ} (F : homogeneousSubmodule (Option σ) R d) :
    ((homogenizeEquiv σ R d).symm F : MvPolynomial σ R) =
      aeval (Option.elim' 1 X) (F : MvPolynomial (Option σ) R) :=
  (rfl)

/-- Setting $`X_0 = 1` in the homogenization of {lean}`f` recovers {lean}`f`. -/
@[simp]
theorem aeval_homogenizeEquiv_one_X {d : ℕ} (f : restrictTotalDegree σ R d) :
    aeval (Option.elim' 1 X) (homogenizeEquiv σ R d f : MvPolynomial (Option σ) R) =
      (f : MvPolynomial σ R) := by
  rw [← coe_homogenizeEquiv_symm_apply, LinearEquiv.symm_apply_apply]

/-- A homogeneous polynomial of degree {lean}`d` is the homogenization of the polynomial obtained by
setting $`X_0 = 1`. -/
theorem homogenizeEquiv_aeval_one_X {d : ℕ} {F : MvPolynomial (Option σ) R}
    (hF : F.IsHomogeneous d) :
    (homogenizeEquiv σ R d ⟨aeval (Option.elim' 1 X) F,
        aeval_option_elim_one_X_mem_restrictTotalDegree
          (homogeneousSubmodule_le_restrictTotalDegree _ _ le_rfl hF)⟩ :
        MvPolynomial (Option σ) R) = F :=
  congrArg Subtype.val ((homogenizeEquiv σ R d).apply_symm_apply ⟨F, hF⟩)

/-- The coefficient of the homogenization of {lean}`f` in degree {lean}`d` at an exponent {lean}`n`
of degree {lean}`d` is the coefficient of {lean}`f` at the restriction {lean}`n.some` of {lean}`n`
to the affine variables. At exponents of any other degree it is zero. -/
theorem coeff_homogenizeEquiv {d : ℕ} (f : restrictTotalDegree σ R d) (n : Option σ →₀ ℕ) :
    (homogenizeEquiv σ R d f : MvPolynomial (Option σ) R).coeff n =
      if n.degree = d then (f : MvPolynomial σ R).coeff n.some else 0 := by
  split_ifs with hn
  · have hdeg : n.degree = n none + n.some.degree := by
      simpa using degree_optionElim n.some (n none)
    have hn' : n = (blockHomogenizeExponent (fun _ : σ ↦ ()) (fun _ ↦ d) n.some).mapDomain
        (Sum.elim (fun _ ↦ none) some) := by
      rw [mapDomain_blockHomogenizeExponent_unit]
      ext v
      rcases v with _ | j
      · simp [mapDomain_of_notMem_range]
        omega
      · simp [mapDomain_apply_of_injective (Option.some_injective σ)]
    conv_lhs => rw [hn']
    rw [coe_homogenizeEquiv_apply, coeff_rename_mapDomain _ sumElim_none_some_injective,
      coeff_blockHomogenizeExponent_blockHomogenize _ _ _ fun _ ↦ by
        rw [mapDomain_apply_eq_degree]
        omega]
  · exact (homogenizeEquiv σ R d f).property.coeff_eq_zero hn

/-- Homogenization in degree {lean}`d` sends the monomial $`c X^\alpha`, $`|\alpha| \le d`, to
$`c X_0^{d - |\alpha|} X^\alpha`. -/
theorem homogenizeEquiv_monomial {d : ℕ} {s : σ →₀ ℕ} (hs : s.degree ≤ d) (c : R) :
    (homogenizeEquiv σ R d ⟨monomial s c, monomial_mem_restrictTotalDegree hs c⟩ :
        MvPolynomial (Option σ) R) =
      X none ^ (d - s.degree) * monomial (s.mapDomain Option.some) c := by
  rw [coe_homogenizeEquiv_apply, blockHomogenize_monomial, ite_eq_left fun _ ↦ by
    rw [mapDomain_apply_eq_degree]; exact hs, rename_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, one_mul, mapDomain_blockHomogenizeExponent_unit]

/-- Homogenization in degree {lean}`d` sends the constant {lean}`c` to $`c X_0^d`. -/
@[simp]
theorem homogenizeEquiv_C {d : ℕ} (c : R) :
    (homogenizeEquiv σ R d ⟨C c, monomial_mem_restrictTotalDegree (by simp) c⟩ :
        MvPolynomial (Option σ) R) = C c * X none ^ d := by
  simpa [mul_comm] using homogenizeEquiv_monomial (σ := σ) (d := d) (s := 0) (by simp) c

/-- Homogenization is multiplicative: for {lean}`f` of total degree at most {lean}`d` and {lean}`g`
of total degree at most {lean}`e`, the homogenization of $`f g` in degree $`d + e` is the product of
the homogenizations of {lean}`f` in degree {lean}`d` and of {lean}`g` in degree {lean}`e`. -/
theorem homogenizeEquiv_mul {d e : ℕ} (f : restrictTotalDegree σ R d)
    (g : restrictTotalDegree σ R e) :
    (homogenizeEquiv σ R (d + e) ⟨f * g, mul_mem_restrictTotalDegree f.property g.property⟩ :
        MvPolynomial (Option σ) R) =
      homogenizeEquiv σ R d f * homogenizeEquiv σ R e g := by
  have hFG : ((homogenizeEquiv σ R d f : MvPolynomial (Option σ) R) *
      homogenizeEquiv σ R e g).IsHomogeneous (d + e) :=
    (homogenizeEquiv σ R d f).property.mul (homogenizeEquiv σ R e g).property
  rw [← homogenizeEquiv_aeval_one_X hFG]
  congr 2
  simp

/-- Evaluating at {lean}`w` after setting $`X_0 = 1` is evaluating at the point $`(1, w)`. -/
@[simp]
theorem aeval_aeval_option_elim_one_X {A : Type*} [CommSemiring A] [Algebra R A] (w : σ → A)
    (F : MvPolynomial (Option σ) R) :
    aeval w (aeval (Option.elim' 1 (X : σ → MvPolynomial σ R)) F) = aeval (Option.elim' 1 w) F := by
  rw [comp_aeval_apply]
  congr 1
  ext (_ | j) <;> simp

/-- Evaluating at {lean}`x` after setting $`X_0 = 1` is evaluating at the point $`(1, x)`. -/
theorem eval_aeval_option_elim_one_X (x : σ → R) (F : MvPolynomial (Option σ) R) :
    eval x (aeval (Option.elim' 1 (X : σ → MvPolynomial σ R)) F) = eval (Option.elim' 1 x) F := by
  simpa only [aeval_eq_eval] using aeval_aeval_option_elim_one_X x F

/-- At a point where the substituted homogenizing variable {lean}`d` is nonzero, evaluating the
homogenized substitution multiplies the affine evaluation at coordinates $`g(t) / d` by $`d^N`. -/
theorem eval_aeval_homogenizeEquiv {σ τ K : Type*} [Semifield K] {N : ℕ}
    (p : restrictTotalDegree τ K N) (g : τ → MvPolynomial σ K)
    (d : MvPolynomial σ K) {x : σ → K} (hd : eval x d ≠ 0) :
    eval x (aeval (Option.elim' d g)
      (homogenizeEquiv τ K N p : MvPolynomial (Option τ) K)) =
      eval x d ^ N * eval (fun t ↦ eval x (g t) / eval x d) (p : MvPolynomial τ K) := by
  have hcomp : (fun o ↦ aeval x (Option.elim' d g o)) = eval x d •
      Option.elim' 1 (fun t ↦ eval x (g t) / eval x d) := by
    ext (_ | t) <;> simp [aeval_eq_eval, mul_div_cancel₀ _ hd]
  have hscale : eval x (aeval (Option.elim' d g)
      (homogenizeEquiv τ K N p : MvPolynomial (Option τ) K)) =
      eval x d ^ N * eval (Option.elim' 1 (fun t ↦ eval x (g t) / eval x d))
        (homogenizeEquiv τ K N p : MvPolynomial (Option τ) K) := by
    conv_lhs => rw [← aeval_eq_eval, comp_aeval_apply, hcomp, aeval_eq_eval]
    exact (homogenizeEquiv τ K N p).property.eval_smul _ _
  rw [hscale, ← eval_aeval_option_elim_one_X, aeval_homogenizeEquiv_one_X]

/-- Multiplication by the denominator extends the evaluation formula to its zero locus. -/
theorem eval_mul_aeval_homogenizeEquiv {σ τ K : Type*} [Semifield K] {N : ℕ}
    (p : restrictTotalDegree τ K N) (g : τ → MvPolynomial σ K)
    (d : MvPolynomial σ K) (x : σ → K) :
    eval x (d * aeval (Option.elim' d g)
      (homogenizeEquiv τ K N p : MvPolynomial (Option τ) K)) =
      eval x d * eval x d ^ N * eval (fun t ↦ eval x (g t) / eval x d) (p : MvPolynomial τ K) := by
  rw [map_mul, mul_assoc]
  by_cases hd : eval x d = 0
  · simp [hd]
  · rw [eval_aeval_homogenizeEquiv _ _ _ hd]

/-- Differentiating in an affine variable $`X_j` commutes with setting $`X_0 = 1`. -/
@[simp]
theorem pderiv_aeval_option_elim_one_X (j : σ) (F : MvPolynomial (Option σ) R) :
    pderiv j (aeval (Option.elim' 1 X) F) =
      aeval (Option.elim' 1 (X : σ → MvPolynomial σ R)) (pderiv (some j) F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v h =>
    cases v with
    | none => simp [h]
    | some k => simp [h, Pi.single_apply, apply_ite]

section Chart

variable (k : Type*) {ι A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]

/-- The {lean}`k`-algebra evaluation at $`(g i)^{-1} \cdot g` on the affine chart
{lean}`(X i : MvPolynomial ι k) = 1`. -/
noncomputable def coneChartEval (g : ι → A) {i : ι} (hg : IsUnit (g i)) :
    MvPolynomial ι k →ₐ[k] A :=
  aeval ((↑(hg.unit⁻¹) : A) • g)

/-- Defining equation of {name}`coneChartEval`. -/
theorem coneChartEval_def (g : ι → A) {i : ι} (hg : IsUnit (g i)) :
    coneChartEval k g hg = aeval ((↑(hg.unit⁻¹) : A) • g) :=
  (rfl)

variable {k}

@[simp]
theorem coneChartEval_X (g : ι → A) {i : ι} (hg : IsUnit (g i)) (l : ι) :
    coneChartEval k g hg (X l) = (↑(hg.unit⁻¹) : A) * g l := by simp [coneChartEval]

/-- Evaluating the homogenization {lean}`P.homogenizeWith (X i) P.totalDegree` at {lean}`w` (with
{lean}`w i` a unit) is associated to evaluating {lean}`P` at $`(w i)^{-1} \cdot w`. -/
theorem associated_aeval_homogenizeWith_X {w : ι → A} {i : ι} (hwi : IsUnit (w i))
    (P : MvPolynomial ι k) :
    Associated (aeval w (P.homogenizeWith (X i) P.totalDegree)) (coneChartEval k w hwi P) := by
  refine ⟨hwi.unit⁻¹ ^ P.totalDegree, ?_⟩
  rw [coneChartEval_def, ← apply_homogenizeWith_eq_of_map_eq_one
    (aeval ((↑(hwi.unit⁻¹) : A) • w)) (L := X i) (by simp [hwi.val_inv_mul]) le_rfl,
    (isHomogeneous_homogenizeWith (isHomogeneous_X k i)).aeval_smul_of_algebra,
    smul_eq_mul, mul_comm, Units.val_pow_eq_pow_val]

end Chart

end MvPolynomial
