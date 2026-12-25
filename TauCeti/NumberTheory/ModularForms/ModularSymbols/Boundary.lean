/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic
import TauCeti.Algebra.MonoidAlgebra.Basis
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating modular symbols at the cusps

Every cusp $`\alpha \in \mathbb{P}^1(\mathbb{Q})` is represented by a primitive integral vector
$`v_{\alpha}`, unique up to sign: $`(1, 0)` for $`\infty` and
$`(\operatorname{num}(q), \operatorname{den}(q))` for $`q \in \mathbb{Q}`. For
$`g \in \operatorname{SL}(2, \mathbb{Z})` the cusp $`g\infty` is represented by the first column of
$`g`. A binary form $`P` of even degree $`w` takes the same value at $`v` and $`-v`, so
$`P(v_{\alpha})` is a well-defined function of the cusp
({forward}`TauCeti.ModularSymbols.evalCusp`), and it is invariant under
$`\operatorname{SL}(2, \mathbb{Z})`: $`(P \mid g^{-1})(v_{g\alpha}) = P(v_{\alpha})`.

Consequently the functional $`([\alpha] - [\beta]) \otimes P \mapsto P(v_{\alpha}) - P(v_{\beta})`
on degree-zero divisors tensored with binary forms descends to the modular symbols
$`\mathbb{M}_w(\Gamma; R)` for every $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`
({forward}`TauCeti.ModularSymbols.boundaryEval`). It is the boundary map of modular symbols, sending
$`\{\alpha, \beta\} \otimes P` to $`[\alpha] \otimes P - [\beta] \otimes P`, followed by the
evaluation $`[\alpha] \otimes P \mapsto P(v_{\alpha})` on the
$`\operatorname{SL}(2, \mathbb{Z})`-coinvariants of the cusp divisors tensored with binary forms. At
level one, the binary form attached to its values on the symbols $`\{\infty, 0\} \otimes P` is
$`-(X^w - Y^w)`, the negative of the Eisenstein period polynomial
({name (scope := "TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.Eisenstein")}`TauCeti.binaryFormDual_evalCusp_infty_sub_evalCusp_zero`,
in {module -checked}`TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.Eisenstein`).

## Main definitions

* {forward_lean}`TauCeti.ModularSymbols.cuspVector α`: the primitive integral vector $`v_{\alpha}`
  representing a cusp, $`(1, 0)` for $`\infty` and $`(\operatorname{num}(q), \operatorname{den}(q))`
  for $`q \in \mathbb{Q}`.
* {forward}`TauCeti.ModularSymbols.evalCusp` R w α: the value $`P \mapsto P(v_{\alpha})` of binary
  forms at a cusp.
* {forward}`TauCeti.ModularSymbols.boundaryEval` Γ hw: the functional
  $`\{\alpha, \beta\} \otimes P \mapsto P(v_{\alpha}) - P(v_{\beta})` on $`\mathbb{M}_w(\Gamma; R)`,
  for even $`w`.

## Main results

* {forward}`TauCeti.ModularSymbols.cuspVector_mapGL_smul_infty`: for
  $`g \in \operatorname{SL}(2, \mathbb{Z})`, $`v_{g\infty}` is the first column of $`g` up to sign.
* {forward}`TauCeti.ModularSymbols.evalCusp_eq_binaryFormEval`: the value at $`\alpha` is the
  evaluation {name}`TauCeti.binaryFormEval` at $`v_{\alpha}`.
* {forward}`TauCeti.ModularSymbols.evalCusp_infty`, {forward}`TauCeti.ModularSymbols.evalCusp_coe`:
  the values at $`\infty` and at $`q \in \mathbb{Q}` are the values at $`(1, 0)` and at
  $`(\operatorname{num}(q), \operatorname{den}(q))`.
* {forward}`TauCeti.ModularSymbols.evalCusp_mapGL_smul_infty`: for even $`w`, the value at
  $`g\infty` is the value at the first column of $`g`.
* {forward}`TauCeti.ModularSymbols.evalCusp_mapGL_smul`: for even $`w`,
  $`(P \mid g^{-1})(v_{g\alpha}) = P(v_{\alpha})`.
* {forward}`TauCeti.ModularSymbols.boundaryEval_mk`: the value of the functional on the class of
  $`D \otimes P`.
* {forward}`TauCeti.ModularSymbols.boundaryEval_symbol`: the value of the functional on
  $`\{\alpha, \beta\} \otimes P`.

## References

* W. Stein, _Modular Forms: A Computational Approach_, Graduate Studies in Mathematics *79*,
  American Mathematical Society, 2007, §8.4 (boundary modular symbols).
-/

public section

open MonoidAlgebra MvPolynomial Representation TensorProduct
open Matrix.SpecialLinearGroup OnePoint
open scoped MatrixGroups

namespace TauCeti.ModularSymbols

variable {R : Type*} [CommRing R] {w : ℕ}

/-! ### The primitive vector of a cusp -/

/-- The primitive integral vector representing a cusp: $`(1, 0)` for $`\infty`, and
$`(\operatorname{num}(q), \operatorname{den}(q))` for $`q \in \mathbb{Q}`. Every primitive vector
representing the cusp is $`\pm` this one. -/
def cuspVector (α : OnePoint ℚ) : Fin 2 → ℤ :=
  α.elim ![1, 0] fun q ↦ ![q.num, q.den]

@[simp]
theorem cuspVector_infty : cuspVector ∞ = ![1, 0] :=
  (rfl)

@[simp]
theorem cuspVector_coe (q : ℚ) : cuspVector q = ![q.num, q.den] :=
  (rfl)

/-- *The cusp $`g\infty` is represented by the first column of {lean}`g`*, up to sign: for
$`g \in \operatorname{SL}(2, \mathbb{Z})` with first column $`(a, c)`, the vector
{lean}`cuspVector (mapGL ℚ g • ∞)` is $`(a, c)` or $`(-a, -c)`. -/
theorem cuspVector_mapGL_smul_infty (g : SL(2, ℤ)) :
    cuspVector (mapGL ℚ g • ∞) = (fun i ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) i 0) ∨
      cuspVector (mapGL ℚ g • ∞) = -fun i ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) i 0 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rwa [Matrix.det_fin_two] at h
  have he (i j : Fin 2) : (mapGL ℚ g : Matrix (Fin 2) (Fin 2) ℚ) i j = (g i j : ℚ) := by simp
  simp only [smul_infty_eq_ite, he, Int.cast_eq_zero]
  by_cases hc : g 1 0 = 0
  · -- `g` fixes `∞`, so its first column is `(±1, 0)`
    simp only [hc, ↓reduceIte, cuspVector_infty]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by simpa [hc] using hdet : g 0 0 * g 1 1 = 1)
      with h | h
    · left
      ext i
      fin_cases i <;> simp [h, hc]
    · right
      ext i
      fin_cases i <;> simp [h, hc]
  · -- otherwise `g∞ = a / c` with `a` and `c` coprime
    simp only [hc, ↓reduceIte, cuspVector_coe]
    have hcop : Nat.Coprime (g 0 0).natAbs (g 1 0).natAbs := by
      have h := Int.isCoprime_iff_gcd_eq_one.mp (⟨g 1 1, -g 0 1, by linarith⟩ :
        IsCoprime (g 0 0) (g 1 0))
      rwa [Int.gcd_eq_natAbs] at h
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · right
      have hpos' : 0 < -g 1 0 := neg_pos.mpr hneg
      have hcop' : Nat.Coprime (-g 0 0).natAbs (-g 1 0).natAbs := by simpa using hcop
      have hq : ((g 0 0 : ℤ) : ℚ) / (g 1 0 : ℤ) = ((-g 0 0 : ℤ) : ℚ) / (-g 1 0 : ℤ) := by
        push_cast
        rw [neg_div_neg_eq]
      have hnum : (((g 0 0 : ℤ) : ℚ) / (g 1 0 : ℤ)).num = -g 0 0 := by
        rw [hq, Rat.num_div_eq_of_coprime hpos' hcop']
      have hden : ((((g 0 0 : ℤ) : ℚ) / (g 1 0 : ℤ)).den : ℤ) = -g 1 0 := by
        rw [hq, Rat.den_div_eq_of_coprime hpos' hcop']
      ext i
      fin_cases i
      · simp [hnum]
      · simp [hden]
    · left
      ext i
      fin_cases i
      · simp [Rat.num_div_eq_of_coprime hpos hcop]
      · simpa using Rat.den_div_eq_of_coprime hpos hcop

/-! ### Binary forms evaluated at the cusps -/

variable (R w) in
/-- *The value of a binary form at a cusp*: $`P \mapsto P(v_{\alpha})`, where
$`v_{\alpha} = \operatorname{cuspVector}(\alpha)` is the primitive integral vector representing
{lean}`α`: $`(1, 0)` for $`\infty` and $`(\operatorname{num}(q), \operatorname{den}(q))` for
$`q \in \mathbb{Q}` ({forward}`TauCeti.ModularSymbols.evalCusp_infty`,
{forward}`TauCeti.ModularSymbols.evalCusp_coe`). For even {lean}`w` it equals the value at any
primitive vector representing {lean}`α`, in particular at the first column of any
$`g \in \operatorname{SL}(2, \mathbb{Z})` with $`g\infty = \alpha`
({forward}`TauCeti.ModularSymbols.evalCusp_mapGL_smul_infty`). It is the evaluation
{name}`TauCeti.binaryFormEval` at $`v_{\alpha}`
({forward}`TauCeti.ModularSymbols.evalCusp_eq_binaryFormEval`). -/
noncomputable def evalCusp (α : OnePoint ℚ) : homogeneousSubmodule (Fin 2) R w →ₗ[R] R :=
  binaryFormEval R w fun i ↦ (cuspVector α i : R)

/-- The value at a cusp is the evaluation at its primitive vector $`v_{\alpha}`, so the lemmas on
{name}`TauCeti.binaryFormEval` (its pairing, its binary form under {name}`TauCeti.binaryFormDual`)
apply. -/
theorem evalCusp_eq_binaryFormEval (α : OnePoint ℚ) :
    evalCusp R w α = binaryFormEval R w fun i ↦ (cuspVector α i : R) :=
  (rfl)

/-- The value at $`\infty` is the value at $`(1, 0)`, the coefficient of $`X^w`. -/
@[simp]
theorem evalCusp_infty (P : homogeneousSubmodule (Fin 2) R w) :
    evalCusp R w ∞ P = eval ![1, 0] (P : MvPolynomial (Fin 2) R) := by
  have hv : (fun i ↦ (cuspVector ∞ i : R)) = ![1, 0] := by
    ext i
    fin_cases i <;> simp
  rw [evalCusp_eq_binaryFormEval, binaryFormEval_apply, hv]

/-- The value at $`q \in \mathbb{Q}` is the value at
$`(\operatorname{num}(q), \operatorname{den}(q))`. -/
@[simp]
theorem evalCusp_coe (q : ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    evalCusp R w q P = eval ![(q.num : R), (q.den : R)] (P : MvPolynomial (Fin 2) R) := by
  have hv : (fun i ↦ (cuspVector q i : R)) = ![(q.num : R), (q.den : R)] := by
    ext i
    fin_cases i <;> simp
  rw [evalCusp_eq_binaryFormEval, binaryFormEval_apply, hv]

/-- *The value at $`g\infty` is the value at the first column of {lean}`g`*, for even {lean}`w`. -/
theorem evalCusp_mapGL_smul_infty (hw : Even w) (g : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) R w) :
    evalCusp R w (mapGL ℚ g • ∞) P =
      eval (fun i ↦ ((g : Matrix (Fin 2) (Fin 2) ℤ) i 0 : R)) (P : MvPolynomial (Fin 2) R) := by
  rw [evalCusp_eq_binaryFormEval, binaryFormEval_apply]
  rcases cuspVector_mapGL_smul_infty g with h | h
  · rw [h]
  · have hv : (fun i ↦ (cuspVector (mapGL ℚ g • ∞) i : R)) =
        -fun i ↦ ((g : Matrix (Fin 2) (Fin 2) ℤ) i 0 : R) := by
      ext i
      simp [h]
    rw [hv, ((mem_homogeneousSubmodule _ _).1 P.property).eval_neg_of_even hw]

/-- *$`\operatorname{SL}(2, \mathbb{Z})`-invariance of the values at the cusps.* For even {lean}`w`
and $`g \in \operatorname{SL}(2, \mathbb{Z})`, $`(P \mid g^{-1})(v_{g\alpha}) = P(v_{\alpha})`. -/
theorem evalCusp_mapGL_smul (hw : Even w) (g : SL(2, ℤ)) (α : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    evalCusp R w (mapGL ℚ g • α) (binaryFormSLRep R w g P) = evalCusp R w α P := by
  obtain ⟨h, rfl⟩ := exists_mem_SL2 ℤ α
  -- the first column of `g h` is `g` applied to the first column of `h`
  have hcol (M N : Matrix (Fin 2) (Fin 2) ℤ) : (fun i ↦ ((M * N) i 0 : R)) =
      Matrix.mulVec (M.map (Int.cast : ℤ → R)) fun i ↦ (N i 0 : R) := by
    ext i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hinv : ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → R) *
      (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → R) = 1 := by
    have h1 : ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * g = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h2 := congrArg (Int.castRingHom R).mapMatrix h1
    rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at h2
    exact h2
  simp only [smul_smul, ← map_mul, evalCusp_mapGL_smul_infty hw, binaryFormSLRep_apply,
    eval_binaryFormRep_apply, Matrix.SpecialLinearGroup.coe_mul, hcol,
    Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-! ### The functional on modular symbols -/

variable (R w) in
/-- The linear extension $`\sum r_a [\alpha] \mapsto \sum r_a \operatorname{evalCusp}(\alpha)` of
the values at the cusps to the {lean}`R`-divisors on the cusps. -/
private noncomputable def divisorEval :
    R[OnePoint ℚ] →ₗ[R] homogeneousSubmodule (Fin 2) R w →ₗ[R] R :=
  (MonoidAlgebra.basis _ R).constr R (evalCusp R w)

@[simp]
private theorem divisorEval_single (α : OnePoint ℚ) (r : R) :
    divisorEval R w (single α r) = r • evalCusp R w α := by
  rw [divisorEval, basis_constr_single]

private theorem divisorEval_divisorRep (hw : Even w) (g : SL(2, ℤ)) (D : R[OnePoint ℚ])
    (P : homogeneousSubmodule (Fin 2) R w) :
    divisorEval R w (divisorRep R g D) (binaryFormSLRep R w g P) = divisorEval R w D P := by
  induction D using MonoidAlgebra.induction_linear with
  | zero => simp
  | add D E hD hE => simp only [map_add, LinearMap.add_apply, hD, hE]
  | single α r =>
    rw [divisorRep_single, divisorEval_single, divisorEval_single, LinearMap.smul_apply,
      LinearMap.smul_apply, evalCusp_mapGL_smul hw]

/-- The values at the cusps make up an $`\operatorname{SL}(2, \mathbb{Z})`-invariant functional on
$`\operatorname{Div}^0(\mathbb{P}^1(\mathbb{Q})) \otimes_R \operatorname{Sym}^w(R^2)`. -/
private theorem lift_divisorEval_comp_symbolRep (hw : Even w) (g : SL(2, ℤ)) :
    TensorProduct.lift (divisorEval R w ∘ₗ (degreeZero R).subtype) ∘ₗ symbolRep R w g =
      TensorProduct.lift (divisorEval R w ∘ₗ (degreeZero R).subtype) := by
  refine TensorProduct.ext' fun D P ↦ ?_
  simp only [LinearMap.comp_apply, symbolRep_tmul, TensorProduct.lift.tmul, Submodule.coe_subtype,
    coe_degreeZeroRep_apply, divisorEval_divisorRep hw]

variable (Γ : Subgroup SL(2, ℤ))

/-- *Evaluation of modular symbols at the cusps.* For even {lean}`w`, the functional on
$`\mathbb{M}_w(\Gamma; R)` sending $`\{\alpha, \beta\} \otimes P` to
$`P(v_{\alpha}) - P(v_{\beta})`, where $`v_{\alpha}` is the primitive integral vector representing
$`\alpha` ({forward}`TauCeti.ModularSymbols.boundaryEval_symbol`). It is well defined on the
{lean}`Γ`-coinvariants because the values at the cusps are
$`\operatorname{SL}(2, \mathbb{Z})`-invariant ({name}`TauCeti.ModularSymbols.evalCusp_mapGL_smul`).
-/
noncomputable def boundaryEval (hw : Even w) : ModularSymbols R Γ w →ₗ[R] R :=
  Coinvariants.lift _ (TensorProduct.lift (divisorEval R w ∘ₗ (degreeZero R).subtype)) 
    -- `((symbolRep R w).comp Γ.subtype) γ` unfolds to `symbolRep R w γ` (`MonoidHom.comp_apply`)
    (fun γ ↦ lift_divisorEval_comp_symbolRep hw γ)

/-- On the class of $`D \otimes P`, the functional {name}`boundaryEval` is
$`\sum_{\alpha} D(\alpha) P(v_{\alpha})`. -/
@[simp]
theorem boundaryEval_mk (hw : Even w) (D : degreeZero R) (P : homogeneousSubmodule (Fin 2) R w) :
    boundaryEval Γ hw (Coinvariants.mk _ (D ⊗ₜ[R] P)) =
      Finsupp.linearCombination R (fun α ↦ evalCusp R w α P) (MonoidAlgebra.coeff D.val) := by
  simp [boundaryEval, divisorEval, Module.Basis.constr_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, LinearMap.sum_apply]

/-- The functional {name}`boundaryEval` sends $`\{\alpha, \beta\} \otimes P` to
$`P(v_{\alpha}) - P(v_{\beta})`. -/
theorem boundaryEval_symbol (hw : Even w) (α β : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    boundaryEval Γ hw (symbol Γ α β P) = evalCusp R w α P - evalCusp R w β P := by
  simp [symbol_apply, Finsupp.linearCombination_single]

/-- On the symbols $`\{\alpha, \beta\} \otimes P`, as a linear map in $`P`, the functional
{name}`boundaryEval` is {lean}`evalCusp R w α - evalCusp R w β`. -/
theorem boundaryEval_comp_symbol (hw : Even w) (α β : OnePoint ℚ) :
    boundaryEval Γ hw ∘ₗ symbol Γ α β = evalCusp R w α - evalCusp R w β :=
  LinearMap.ext (boundaryEval_symbol Γ hw α β)

end TauCeti.ModularSymbols
