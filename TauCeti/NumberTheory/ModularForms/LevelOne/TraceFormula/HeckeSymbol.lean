/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.PeriodAction
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.PeriodRelation
public import TauCeti.NumberTheory.ModularForms.LevelOne.Hecke
public import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.CuspForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Solutions of the period relation act as Hecke operators

Let $`\mathcal{M}_n` be the projective determinant-$`n` matrix module and
$`\mathcal{R}_n = R[\mathcal{M}_n]`. An element $`\xi = \sum c_M M` of $`\mathcal{R}_n` sends a
binary form $`P` of even degree $`w` to the level-one modular symbol

$`\sum c_M \{\infty, 0\} \otimes (P \mid \operatorname{adj}(M)) \in \mathbb{M}_w(\operatorname{SL}(2, \mathbb{Z}); R)`

({forward}`TauCeti.TraceFormulaMatrixModule.symbolAction`), where $`P \mid \operatorname{adj}(M)` is
the adjugate substitution. Through the duality {name}`TauCeti.binaryFormDual` between binary forms
and functionals on them, this is the transpose of the substitution action
{name}`TauCeti.TraceFormulaMatrixModule.periodAction` of $`\xi` on period polynomials
({forward}`TauCeti.TraceFormulaMatrixModule.periodAction_binaryFormDual`).

Popa and Zagier's Proposition 2 says that every solution $`\xi` of the period relation (A)
$`(1 - S)\cdot\xi - T_n^{\infty}\cdot(1 - S) \in (1 - T)\cdot\mathcal{R}_n` acts on period
polynomials as the classical Hecke operator $`T_n`. On modular symbols this is the identity

$`\sum c_M \{\infty, 0\} \otimes (P \mid \operatorname{adj}(M)) = \sum_{\left(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\right) \in \mathcal{M}_n^{\infty}} \{\infty, b/d\} \otimes \left(P \mid \operatorname{adj}\left(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\right)\right)`

({forward}`TauCeti.TraceFormulaMatrixModule.PeriodRelation.symbolAction_eq`). Its right-hand side
{forward}`TauCeti.TraceFormulaMatrixModule.upperTriangularSymbol` is
$`\sum \{a\infty, a0\} \otimes (P \mid \operatorname{adj}(a))`, the sum of the translates of
$`\{\infty, 0\} \otimes P` by the upper-triangular representatives
$`a = \left(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\right)` of
$`\Gamma \backslash \mathcal{M}_n`; for $`n > 0` these are the matrices with $`ad = n`, $`a > 0` and
$`0 \le b < d`. For $`n > 0` this is the classical Hecke operator $`T_n` applied to
$`\{\infty, 0\} \otimes P`, which runs over all determinant-$`n` double cosets
$`\Gamma \operatorname{diag}(a, d) \Gamma` with $`a \mid d`. Identifying it with the sum of the
double-coset operators
{name (scope := "TauCeti.NumberTheory.ModularForms.ModularSymbols.Hecke.Basic")}`TauCeti.ModularSymbols.heckeSymbol`
over these cosets is not proved here; for non-squarefree $`n` this sum has more terms than the
single double coset $`\Gamma \operatorname{diag}(1, n) \Gamma` of
{name (scope := "TauCeti.NumberTheory.ModularForms.ModularSymbols.Hecke.Basic")}`TauCeti.ModularSymbols.heckeTSymbol`.

The proof applies to the relation (A) the linear map
$`M \mapsto \{\infty, M0\} \otimes (P \mid \operatorname{adj}(M))`. Left multiplication by
$`g \in \operatorname{SL}(2, \mathbb{Z})` replaces its value by
$`\{g^{-1}\infty, M0\} \otimes (P \mid \operatorname{adj}(M))`. For $`g = T` nothing changes, so the
map kills $`(1 - T)\cdot\mathcal{R}_n`; for $`g = S` the value drops by
$`\{\infty, 0\} \otimes (P \mid \operatorname{adj}(M))`, so the map sends $`(1 - S)\cdot\xi` to the
action of $`\xi`. It sends $`T_n^{\infty}` to the right-hand side above and kills
$`T_n^{\infty}\cdot S`, since $`(a S)0 = a\infty = \infty` for upper-triangular $`a`.

The period map of a level-one cusp form $`f` is a functional on
$`\mathbb{M}_w(\operatorname{SL}(2, \mathbb{Z}); \mathbb{C})`, and the binary form attached to its
restriction to the symbols $`\{\infty, 0\} \otimes P` is the period polynomial $`r_f`. So
{forward}`TauCeti.TraceFormulaMatrixModule.PeriodRelation.periodAction_binaryFormDual` expresses the
action of $`\xi` on $`r_f` through the periods of $`f` on the symbols
$`\sum \{a\infty, a0\} \otimes (P \mid \operatorname{adj}(a))`. The substitution $`z \mapsto a z`
turns these into the periods of the slashes $`f \mid[k] a` on $`\{\infty, 0\}`, whose sum is the
classical Hecke transform $`T_n f`, that is, {forward_lean}`TauCeti.heckeTCuspLevelOne k n f`. Hence
$`r_f \mid \xi = r_{T_n f}` for every $`n \ge 1`
({forward}`TauCeti.TraceFormulaMatrixModule.PeriodRelation.periodAction_periodPolynomial`).

## Main definitions

* {forward}`TauCeti.TraceFormulaMatrixModule.symbolAction` applied to a proof hw that $`w` is even:
  the action
  $`\xi \mapsto (P \mapsto \sum c_M \{\infty, 0\} \otimes (P \mid \operatorname{adj}(M)))` of
  $`\mathcal{R}_n` on level-one modular symbols.
* {forward}`TauCeti.TraceFormulaMatrixModule.upperTriangularSymbol` for $`R`, $`n` and $`w`: the map
  $`P \mapsto \sum_{\left(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\right) \in \mathcal{M}_n^{\infty}} \{\infty, b/d\} \otimes \left(P \mid \operatorname{adj}\left(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\right)\right)`.

## Main results

* {forward}`TauCeti.TraceFormulaMatrixModule.upperTriangularSymbol_eq_sum_toGL_smul`: for
  $`n \ne 0`,
  {forward (full := TauCeti.TraceFormulaMatrixModule.upperTriangularSymbol)}`upperTriangularSymbol`
  is $`P \mapsto \sum \{a\infty, a0\} \otimes (P \mid \operatorname{adj}(a))`.
* {forward}`TauCeti.TraceFormulaMatrixModule.periodAction_binaryFormDual`: the substitution action
  of $`\xi` on the binary form attached to $`\varphi \circ \{\infty, 0\}` is the binary form
  attached to $`\varphi \circ \operatorname{symbolAction}(\xi)`.
* {forward}`TauCeti.TraceFormulaMatrixModule.PeriodRelation.symbolAction_eq`: for $`n \ne 0`, a
  solution of the period relation (A) acts on $`\{\infty, 0\}` as
  {forward (full := TauCeti.TraceFormulaMatrixModule.upperTriangularSymbol)}`upperTriangularSymbol`,
  the sum over $`\mathcal{M}_n^{\infty}`.
* {forward}`TauCeti.TraceFormulaMatrixModule.PeriodRelation.periodAction_binaryFormDual`: the same
  statement for the action on binary forms attached to functionals on modular symbols, such as
  period polynomials.
* {forward}`TauCeti.TraceFormulaMatrixModule.PeriodRelation.periodAction_periodPolynomial`: for
  $`n \ge 1`, a solution $`\xi` of the period relation (A) acts on period polynomials of level-one
  cusp forms as the Hecke operator $`T_n`: $`r_f \mid \xi = r_{T_n f}`.

## References

* A. Popa and D. Zagier, _An elementary proof of the Eichler–Selberg trace formula_,
  J. Reine Angew. Math. *762* (2020), 105–122, arXiv:1711.00327, §2, Proposition 2.
* Y. J. Choie and D. Zagier, _Rational period functions for PSL(2, ℤ)_,
  Contemp. Math. *143* (1993), 89–108.
-/

public section

open Matrix MonoidAlgebra MulOpposite MvPolynomial ModularGroup OnePoint Representation
open TauCeti.ModularSymbols
open FixedDetMatrices (toGL toGL_smul)
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups ModularForm RightActions

namespace TauCeti.TraceFormulaMatrixModule

variable {R : Type*} [CommRing R] {n : ℤ} {w : ℕ}

/-! ### The action of $`\mathcal{R}_n` on the Manin symbol $`\{\infty, 0\}` -/

/-- *The action of $`\mathcal{R}_n` on the Manin symbol $`\{\infty, 0\}`.* An element
$`\xi = \sum c_M M` of $`R[\mathcal{M}_n]` sends a binary form $`P` of even degree {lean}`w` to
$`\sum c_M \{\infty, 0\} \otimes (P \mid \operatorname{adj}(M))` in the level-one modular symbols.
Under the duality between binary forms and functionals it is the transpose of the substitution
action {name}`TauCeti.TraceFormulaMatrixModule.periodAction`
({forward}`TauCeti.TraceFormulaMatrixModule.periodAction_binaryFormDual`). -/
noncomputable def symbolAction (hw : Even w) :
    R[TraceFormulaMatrixModule n] →ₗ[R]
      homogeneousSubmodule (Fin 2) R w →ₗ[R] ModularSymbols R ⊤ w :=
  linearLift (fun A ↦ symbol ⊤ ∞ ((0 : ℚ) : OnePoint ℚ) ∘ₗ binaryFormAdjugateRep R w A.val)
    fun A ↦ by rw [TraceFormulaMatrix.val_neg, binaryFormAdjugateRep_neg_of_even hw]

/-- A basis element $`c \cdot [M]` acts by
$`P \mapsto c \cdot \{\infty, 0\} \otimes (P \mid \operatorname{adj}(M))`. -/
@[simp]
theorem symbolAction_single (hw : Even w) (A : TraceFormulaMatrix n) (c : R) :
    symbolAction hw (single (mk A) c) =
      c • (symbol ⊤ ∞ ((0 : ℚ) : OnePoint ℚ) ∘ₗ binaryFormAdjugateRep R w A.val) := by
  rw [symbolAction, linearLift_single]

/-- *The action on modular symbols is the transpose of the action on binary forms.* For a functional
{lean}`φ` on the level-one modular symbols, the substitution action of {lean}`ξ` on the binary form
attached to $`P \mapsto \varphi(\{\infty, 0\} \otimes P)` is the binary form attached to
$`\varphi \circ \operatorname{symbolAction}(\xi)`. For {lean}`φ` the period map of a cusp form $`f`,
the former binary form is the period polynomial $`r_f`. -/
theorem periodAction_binaryFormDual (hw : Even w) (ξ : R[TraceFormulaMatrixModule n])
    (φ : ModularSymbols R ⊤ w →ₗ[R] R) :
    periodAction hw ξ (binaryFormDual R w (φ ∘ₗ symbol ⊤ ∞ ((0 : ℚ) : OnePoint ℚ))) =
      binaryFormDual R w (φ ∘ₗ symbolAction hw ξ) := by
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add ξ η hξ hη => simp only [map_add, LinearMap.add_apply, hξ, hη, LinearMap.comp_add]
  | single x c =>
    induction x using TraceFormulaMatrixModule.induction with | h A => ?_
    rw [periodAction_single, symbolAction_single, binaryFormAction_mk, LinearMap.smul_apply,
      binaryFormRep_binaryFormDual, LinearMap.comp_smul, _root_.map_smul, LinearMap.comp_assoc]

/-! ### The sum over the upper-triangular representatives -/

variable (R n w) in
/-- *The sum over the upper-triangular representatives* of $`\Gamma \backslash \mathcal{M}_n`: the
map sending a binary form $`P` to
$`\sum \{\infty, b/d\} \otimes \left(P \mid \operatorname{adj}\left(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\right)\right)`,
the sum over {lean}`FixedDetMatrices.reps n`. Each summand is the translate
$`\{a\infty, a0\} \otimes (P \mid \operatorname{adj}(a))` of $`\{\infty, 0\} \otimes P` by
$`a = \left(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\right)`. For $`n > 0` this is the
classical Hecke operator $`T_n`, over all determinant-{lean}`n` double cosets, applied to
$`\{\infty, 0\} \otimes P`; its identification with
{name (scope := "TauCeti.NumberTheory.ModularForms.ModularSymbols.Hecke.Basic")}`TauCeti.ModularSymbols.heckeSymbol`
is not proved here. -/
noncomputable def upperTriangularSymbol :
    homogeneousSubmodule (Fin 2) R w →ₗ[R] ModularSymbols R ⊤ w :=
  ∑ A : FixedDetMatrices.reps n,
    symbol ⊤ ∞ (((A.val.val 0 1 : ℚ) / A.val.val 1 1 : ℚ) : OnePoint ℚ) ∘ₗ binaryFormAdjugateRep R w
        A.val.val

/-- The value of {lean}`upperTriangularSymbol R n w` at {lean}`P` is
$`\sum \{\infty, b/d\} \otimes \left(P \mid \operatorname{adj}\left(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\right)\right)`.
-/
theorem upperTriangularSymbol_apply (P : homogeneousSubmodule (Fin 2) R w) :
    upperTriangularSymbol R n w P =
      ∑ A : FixedDetMatrices.reps n,
        symbol ⊤ ∞ (((A.val.val 0 1 : ℚ) / A.val.val 1 1 : ℚ) : OnePoint ℚ)
          (binaryFormAdjugateRep R w A.val.val P) := by
  simp [upperTriangularSymbol]

/-! ### The auxiliary map $`M \mapsto \{\infty, M0\} \otimes (P \mid \operatorname{adj}(M))` -/

/-- The image of the cusp $`0` under a determinant-{lean}`n` matrix
$`\left(\begin{smallmatrix} a & b \\ c & d \end{smallmatrix}\right)` is $`b / d`, or $`\infty` when
$`d = 0`. -/
private theorem toGL_smul_zero (hn : n ≠ 0) (A : TraceFormulaMatrix n) :
    toGL hn A • ((0 : ℚ) : OnePoint ℚ) =
      if A.val 1 1 = 0 then ∞ else (((A.val 0 1 : ℚ) / A.val 1 1 : ℚ) : OnePoint ℚ) := by
  rw [OnePoint.smul_some_eq_ite]
  simp

/-- *The sum over $`\mathcal{M}_n^{\infty}` as a sum of translates.* For $`n \ne 0`,
{lean}`upperTriangularSymbol R n w` sends $`P` to
$`\sum \{a\infty, a0\} \otimes (P \mid \operatorname{adj}(a))`, the sum over the upper-triangular
representatives $`a` of $`\Gamma \backslash \mathcal{M}_n` acting on the cusps through
{name}`FixedDetMatrices.toGL`. -/
theorem upperTriangularSymbol_eq_sum_toGL_smul (hn : n ≠ 0) :
    upperTriangularSymbol R n w = ∑ A : FixedDetMatrices.reps n,
      symbol ⊤ (toGL hn A.val • ∞) (toGL hn A.val • ((0 : ℚ) : OnePoint ℚ)) ∘ₗ
        binaryFormAdjugateRep R w A.val.val := by
  rw [upperTriangularSymbol]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  -- `|b| < |d|` forces `d ≠ 0`, and `c = 0` means that `a` fixes `∞`
  have hd : A.val.val 1 1 ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt A.property.2.2.2)
  rw [toGL_smul_zero, OnePoint.smul_infty_eq_self_iff.2 (by simp [A.property.1])]
  simp only [hd, ↓reduceIte]

/-- The symbol $`\{\infty, M0\} \otimes (P \mid \operatorname{adj}(M))` of a representative $`M`, as
a linear map in $`P`. -/
private noncomputable def cuspSymbol (hn : n ≠ 0) (A : TraceFormulaMatrix n) :
    homogeneousSubmodule (Fin 2) R w →ₗ[R] ModularSymbols R ⊤ w :=
  symbol ⊤ ∞ (toGL hn A • ((0 : ℚ) : OnePoint ℚ)) ∘ₗ binaryFormAdjugateRep R w A.val

/-- The symbol $`\{\infty, M0\} \otimes (P \mid \operatorname{adj}(M))` depends only on the class of
$`M` modulo sign. -/
private theorem cuspSymbol_neg (hn : n ≠ 0) (hw : Even w) (A : TraceFormulaMatrix n) :
    cuspSymbol (R := R) (w := w) hn (-A) = cuspSymbol hn A := by
  rw [cuspSymbol, cuspSymbol, TraceFormulaMatrix.val_neg, binaryFormAdjugateRep_neg_of_even hw,
    toGL_smul_zero, toGL_smul_zero]
  simp [neg_div_neg_eq]

/-- *Left multiplication changes the symbol by a symbol from $`g^{-1}\infty` to $`\infty`*:
$`\{\infty, gM0\} \otimes (P \mid \operatorname{adj}(gM)) = \{g^{-1}\infty, M0\} \otimes (P \mid \operatorname{adj}(M))`.
-/
private theorem cuspSymbol_smul (hn : n ≠ 0) (g : SL(2, ℤ)) (A : TraceFormulaMatrix n) :
    cuspSymbol (R := R) (w := w) hn (g • A) =
      symbol ⊤ (Matrix.SpecialLinearGroup.mapGL ℚ g⁻¹ • ∞) (toGL hn A • ((0 : ℚ) : OnePoint ℚ)) ∘ₗ
        binaryFormAdjugateRep R w A.val := by
  have hinf : (∞ : OnePoint ℚ) =
      Matrix.SpecialLinearGroup.mapGL ℚ g • Matrix.SpecialLinearGroup.mapGL ℚ g⁻¹ • ∞ := by
    rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  ext P
  rw [cuspSymbol, LinearMap.comp_apply, LinearMap.comp_apply, toGL_smul, mul_smul,
    FixedDetMatrices.smul_coe, map_mul, mul_apply_eq_comp, binaryFormAdjugateRep_coe]
  nth_rw 1 [hinf]
  rw [symbol_mapGL_smul ⊤ (Subgroup.mem_top g), binaryFormRep_binaryFormSLRep]

/-- The linear extension of $`M \mapsto \{\infty, M0\} \otimes (P \mid \operatorname{adj}(M))` to
$`R[\mathcal{M}_n]`. -/
private noncomputable def cuspSymbolAction (hn : n ≠ 0) (hw : Even w) :
    R[TraceFormulaMatrixModule n] →ₗ[R]
      homogeneousSubmodule (Fin 2) R w →ₗ[R] ModularSymbols R ⊤ w :=
  linearLift (cuspSymbol hn) (cuspSymbol_neg hn hw)

private theorem cuspSymbolAction_single (hn : n ≠ 0) (hw : Even w) (A : TraceFormulaMatrix n)
    (c : R) : cuspSymbolAction hn hw (single (mk A) c) = c • cuspSymbol (w := w) hn A :=
  linearLift_single _ _ A c

/-- The auxiliary map kills $`(1 - T)\cdot\mathcal{R}_n`: left multiplication by {name}`T` does not
change it. -/
private theorem cuspSymbolAction_ofMulAction_T (hn : n ≠ 0) (hw : Even w)
    (ζ : R[TraceFormulaMatrixModule n]) :
    cuspSymbolAction hn hw (ofMulAction R SL(2, ℤ) (TraceFormulaMatrixModule n) T ζ) =
      cuspSymbolAction (w := w) hn hw ζ := by
  induction ζ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add ξ η hξ hη => simp only [map_add, hξ, hη]
  | single x c =>
    induction x using TraceFormulaMatrixModule.induction with | h A => ?_
    rw [ofMulAction_single, smul_mk, cuspSymbolAction_single, cuspSymbolAction_single,
      cuspSymbol_smul, map_inv, inv_smul_eq_iff.2 mapGL_T_smul_infty.symm, cuspSymbol]

/-- The auxiliary map sends $`(1 - S)\cdot\xi` to the action of {lean}`ξ` on $`\{\infty, 0\}`. -/
private theorem cuspSymbolAction_sub_ofMulAction_S (hn : n ≠ 0) (hw : Even w)
    (ξ : R[TraceFormulaMatrixModule n]) :
    cuspSymbolAction hn hw ξ -
        cuspSymbolAction hn hw (ofMulAction R SL(2, ℤ) (TraceFormulaMatrixModule n) S ξ) =
      symbolAction (R := R) (w := w) hw ξ := by
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add ξ η hξ hη => rw [map_add, map_add, map_add, map_add, ← hξ, ← hη]; abel
  | single x c =>
    induction x using TraceFormulaMatrixModule.induction with | h A => ?_
    rw [ofMulAction_single, smul_mk, cuspSymbolAction_single, cuspSymbolAction_single,
      cuspSymbol_smul, map_inv, inv_smul_eq_iff.2 mapGL_S_smul_zero.symm, symbolAction_single,
      cuspSymbol, ← smul_sub, ← LinearMap.sub_comp,
      ← symbol_add_symbol ⊤ ∞ ((0 : ℚ) : OnePoint ℚ), add_sub_cancel_right]

/-- The auxiliary map sends $`T_n^{\infty}` to {name}`upperTriangularSymbol`, the sum over
$`\mathcal{M}_n^{\infty}`. -/
private theorem cuspSymbolAction_upperTriangularSum (hn : n ≠ 0) (hw : Even w) :
    cuspSymbolAction hn hw (upperTriangularSum R n) = upperTriangularSymbol R n w := by
  rw [upperTriangularSum_eq_sum_reps, map_sum, upperTriangularSymbol]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  -- `|b| < |d|` forces `d ≠ 0`
  have hd : A.val.val 1 1 ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt A.property.2.2.2)
  rw [cuspSymbolAction_single, one_smul, cuspSymbol, toGL_smul_zero]
  simp only [hd, ↓reduceIte]

/-- The auxiliary map kills $`T_n^{\infty}\cdot S`: for $`a \in \mathcal{M}_n^{\infty}`
upper-triangular, $`(a S)0 = a\infty = \infty`. -/
private theorem cuspSymbolAction_ofMulAction_op_S_upperTriangularSum (hn : n ≠ 0)
    (hw : Even w) :
    cuspSymbolAction (w := w) hn hw
        (ofMulAction R PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) (op (S : PSL(2, ℤ)))
          (upperTriangularSum R n)) = 0 := by
  rw [upperTriangularSum_eq_sum_reps, map_sum, map_sum]
  refine Finset.sum_eq_zero fun A _ ↦ ?_
  -- the lower-right entry of `a S` is minus the lower-left entry of `a`, which vanishes
  have hd : (traceFormulaMatrixRight S⁻¹ A.val).val 1 1 = 0 := by
    simp [A.property.1, coe_S, Matrix.mul_apply, Fin.sum_univ_two]
  rw [ofMulAction_single, op_smul_mk, cuspSymbolAction_single, one_smul, cuspSymbol,
    toGL_smul_zero]
  simp only [hd, ↓reduceIte, symbol_self, LinearMap.zero_comp]

/-! ### Popa–Zagier's Proposition 2 on modular symbols -/

/-- *Popa–Zagier, Proposition 2, on modular symbols.* For $`n \ne 0`, every solution
$`\xi = \sum c_M M` of the period relation (A) satisfies

$`\sum c_M \{\infty, 0\} \otimes (P \mid \operatorname{adj}(M)) = \sum_{\left(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\right)} \{\infty, b/d\} \otimes \left(P \mid \operatorname{adj}\left(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\right)\right)`,

the sum {lean}`upperTriangularSymbol R n w` on the right running over the upper-triangular
representatives {lean}`FixedDetMatrices.reps n` of $`\Gamma \backslash \mathcal{M}_n`, on which
$`\left(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\right)` sends $`\infty` to $`\infty`
and $`0` to $`b/d`. -/
theorem PeriodRelation.symbolAction_eq (hn : n ≠ 0) (hw : Even w)
    {ξ : R[TraceFormulaMatrixModule n]} (h : PeriodRelation R n ξ) :
    symbolAction hw ξ = upperTriangularSymbol R n w := by
  obtain ⟨ζ, hζ⟩ := periodRelation_iff.1 h
  have hΞ := congrArg (cuspSymbolAction (w := w) hn hw) hζ
  simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub,
    cuspSymbolAction_ofMulAction_T, sub_self,
    cuspSymbolAction_ofMulAction_op_S_upperTriangularSum, sub_zero] at hΞ
  rw [← cuspSymbolAction_sub_ofMulAction_S hn hw, ← cuspSymbolAction_upperTriangularSum hn hw,
    ← sub_eq_zero, ← hΞ]

/-- *Popa–Zagier, Proposition 2.* Let $`n \ne 0`, let {lean}`ξ` be a solution of the period relation
(A), and let {lean}`φ` be a functional on the level-one modular symbols. The substitution action of
{lean}`ξ` on the binary form attached to $`P \mapsto \varphi(\{\infty, 0\} \otimes P)` is the binary
form attached to {lean}`φ ∘ upperTriangularSymbol R n w`, that is, to
$`P \mapsto \varphi\left(\sum \{\infty, b/d\} \otimes \left(P \mid \operatorname{adj}\left(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\right)\right)\right)`,
the sum over the upper-triangular representatives
$`\left(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\right)` of
$`\Gamma \backslash \mathcal{M}_n`. For {lean}`φ` the period map of a level-one cusp form $`f`, the
former binary form is the period polynomial $`r_f`. -/
theorem PeriodRelation.periodAction_binaryFormDual (hn : n ≠ 0) (hw : Even w)
    {ξ : R[TraceFormulaMatrixModule n]} (h : PeriodRelation R n ξ)
    (φ : ModularSymbols R ⊤ w →ₗ[R] R) :
    periodAction hw ξ (binaryFormDual R w (φ ∘ₗ symbol ⊤ ∞ ((0 : ℚ) : OnePoint ℚ))) =
      binaryFormDual R w (φ ∘ₗ upperTriangularSymbol R n w) := by
  rw [TraceFormulaMatrixModule.periodAction_binaryFormDual, h.symbolAction_eq hn hw]

/-! ### Popa–Zagier's Proposition 2 on period polynomials of cusp forms -/

/-- *The periods of $`T_n f` on $`\{\infty, 0\}`.* For a level-one cusp form {lean}`f` of weight
$`w + 2`, the period of $`T_n f` on $`\{\infty, 0\} \otimes P` is the period of {lean}`f` on
$`\sum \{a\infty, a0\} \otimes (P \mid \operatorname{adj}(a))`, the sum over the upper-triangular
representatives $`a` of $`\Gamma \backslash \mathcal{M}_n`: the substitution $`z \mapsto a z` in
each summand of $`\int_0^{i\infty} (T_n f)(z) P(z, 1)\, dz`. Here {lean}`F` and {lean}`G` are
{lean}`f` and $`T_n f` viewed as cusp forms for the image of {lean}`⊤ : Subgroup SL(2, ℤ)`, the
group of the period map. -/
private theorem periodMap_symbol_heckeTCuspLevelOne {k : ℤ} (hk : k = w + 2) (n : ℕ) [NeZero n]
    (f : CuspForm 𝒮ℒ k) {F G : CuspForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) k}
    (hF : ⇑F = ⇑f) (hG : ⇑G = ⇑(heckeTCuspLevelOne k n f))
    (P : homogeneousSubmodule (Fin 2) ℂ w) :
    periodMap ℂ ⊤ hk G (symbol ⊤ ∞ ((0 : ℚ) : OnePoint ℚ) P) =
      periodMap ℂ ⊤ hk F (upperTriangularSymbol ℂ n w P) := by
  have hn : ((n : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne n)
  have hpos (A : FixedDetMatrices.reps (n : ℤ)) :
      0 < ((toGL hn A.val : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det := by
    rw [FixedDetMatrices.det_toGL]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hA (A : FixedDetMatrices.reps (n : ℤ)) := FixedDetMatrices.coe_toGL hn A.val
  -- the period of `Tₙ f` is the sum of the periods of the slashes `f ∣[k] a` along `{∞, 0}`; the
  -- summands are integrable there, being periods of `f` along the geodesics moved by `a`
  have hsum := cuspIntegral_sum (g := 1) Finset.univ
    (F := fun A : FixedDetMatrices.reps (n : ℤ) ↦ periodIntegrand (⇑f ∣[k] toGL hn A.val) P)
    fun A _ ↦ by
      rw [SlashAction.slash_one, ← periodIntegrand_adjugate_slash hk f P (hA A) (hpos A)]
      exact integrableOn_resToImagAxis_periodIntegrand_slash f hk _ (hpos A)
  simp only [one_smul] at hsum
  rw [periodMap_symbol, hG, coe_heckeTCuspLevelOne, heckeSlashLevelOne_def,
    periodIntegrand_sum_left, hsum, upperTriangularSymbol_eq_sum_toGL_smul hn,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  -- each summand is the substitution `z ↦ a z`
  rw [LinearMap.comp_apply, periodMap_symbol, hF, binaryFormAdjugateRep_apply,
    cuspIntegral_periodIntegrand_slash hk f P (hA A) (hpos A)]

/-- *Popa–Zagier, Proposition 2, on period polynomials.* Let $`n \ge 1` and let {lean}`ξ` be a
solution of the period relation (A). For every level-one cusp form {lean}`f` of weight $`w + 2`, the
action of {lean}`ξ` on the period polynomial of {lean}`f` is the period polynomial of the Hecke
transform:

$`r_f \mid \xi = r_{T_n f}`,

with $`T_n`, that is, {lean}`TauCeti.heckeTCuspLevelOne (w + 2) n`, the classical Hecke operator,
the sum over all of $`\operatorname{SL}(2, \mathbb{Z}) \backslash \mathcal{M}_n`. -/
theorem PeriodRelation.periodAction_periodPolynomial {k : ℤ} (hk : k = w + 2) (hw : Even w)
    (n : ℕ) [NeZero n] {ξ : ℂ[TraceFormulaMatrixModule n]} (h : PeriodRelation ℂ n ξ)
    (f : CuspForm 𝒮ℒ k) :
    periodAction hw ξ (periodPolynomial hk f : homogeneousSubmodule (Fin 2) ℂ w) =
      periodPolynomial hk (heckeTCuspLevelOne k n f) := by
  have hΓ : (⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ) = 𝒮ℒ := (MonoidHom.range_eq_map _).symm
  rw [coe_periodPolynomial_eq_binaryFormDual hk f (F := CuspForm.mcast rfl f hΓ) (rfl),
    coe_periodPolynomial_eq_binaryFormDual hk _
      (F := CuspForm.mcast rfl (heckeTCuspLevelOne k n f) hΓ) (rfl),
    h.periodAction_binaryFormDual (Int.natCast_ne_zero.2 (NeZero.ne n)) hw]
  congr 1
  exact LinearMap.ext fun P ↦
    (periodMap_symbol_heckeTCuspLevelOne hk n f (rfl) (rfl) P).symm

end TauCeti.TraceFormulaMatrixModule
