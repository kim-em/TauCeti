/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.UpperTriangular.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# The Popa–Zagier period relation

Popa and Zagier's proof of the Eichler–Selberg trace formula starts from an element $`\xi` of the
group ring $`\mathcal{R}_n = \mathbb{Q}[\mathcal{M}_n]` (written $`T_n` with a tilde in their paper)
satisfying the _period relation_
$`(A) (1 - S)\cdot\xi - T_n^{\infty}\cdot(1 - S) \in (1 - T)\cdot\mathcal{R}_n`, where
$`S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}` and
$`T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}` act on $`\mathcal{M}_n` by left and right
multiplication and $`T_n^{\infty}` is the formal sum of the upper-triangular representatives of
$`\Gamma \backslash \mathcal{M}_n`. This file defines the predicate
{forward}`TauCeti.TraceFormulaMatrixModule.PeriodRelation` applied to $`k`, $`n` and $`\xi` (written
PeriodRelation k n ξ) expressing (A) for $`\xi \in \mathcal{R}_n` and proves that it has a solution
for every $`n`.

By Popa–Zagier's Proposition 2, every solution of (A) acts on period polynomials as the Hecke
operator $`T_n`. Solutions exist for every $`n`; as in Popa–Zagier, who say that they exist "as in
\[CZ\]", this is an existence statement, without an explicit solution. Two solutions differ by an
element $`\eta` with $`(1 - S)\cdot\eta \in (1 - T)\cdot\mathcal{R}_n`. Popa and Zagier also give an
explicit solution, their eq. (15), and deduce (A) for it from the exchange relations (B) and the
coset identity $`\langle\xi, K\rangle = -1`. That deduction is
{name (scope := "TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.PeriodRelation")}`TauCeti.TraceFormulaMatrixModule.periodRelation_popaZagierElement`.

Membership in $`(1 - T)\cdot\mathcal{R}_n` is decided by the criterion of Popa–Zagier §3: an element
of $`\mathcal{R}_n` lies in $`(1 - T)\cdot\mathcal{R}_n` if and only if its coefficients sum to zero
along every orbit of $`\Gamma_{\infty} = \langle T\rangle` on $`\mathcal{M}_n`.

## Main definitions

* {forward}`TauCeti.TraceFormulaMatrixModule.PeriodRelation` applied to $`k`, $`n` and $`\xi`
  (written PeriodRelation k n ξ): the element $`\xi \in \mathcal{R}_n` satisfies the period relation
  (A).

## Main results

* {forward}`TauCeti.TraceFormulaMatrixModule.mem_range_one_sub_T_iff`: an element of
  $`k[\mathcal{M}_n]` lies in $`(1 - T)\cdot k[\mathcal{M}_n]` if and only if its coefficient sums
  along the $`\langle T\rangle`-orbits vanish.
* {forward}`TauCeti.TraceFormulaMatrixModule.one_sub_ofMulAction_T_injective`: for $`n \ne 0`, left
  multiplication by $`1 - T` is injective on $`k[\mathcal{M}_n]`.
* {forward}`TauCeti.TraceFormulaMatrixModule.PeriodRelation.add` and
  {forward}`TauCeti.TraceFormulaMatrixModule.PeriodRelation.sub_mem`: solutions of (A) are
  determined up to elements $`\eta` with $`(1 - S)\cdot\eta \in (1 - T)\cdot\mathcal{R}_n`.
* {forward}`TauCeti.TraceFormulaMatrixModule.exists_periodRelation`: the period relation (A) has a
  solution for every $`n`.

## Implementation notes

The products in (A) are permutation representations on $`\mathcal{R}_n`. The left products are the
representation of $`\operatorname{SL}(2, \mathbb{Z})`: $`S\cdot\xi` is
{forward_lean (ns := TauCeti)}`Representation.ofMulAction ℚ (Matrix.SpecialLinearGroup (Fin 2) ℤ)
(TraceFormulaMatrixModule n) ModularGroup.S ξ`, and similarly for $`T`. This is the simp-normal form
of the left representation of $`\operatorname{PSL}(2, \mathbb{Z})` at the classes of $`S` and $`T`
(by
{name (scope := "TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.PermutationModule")}`TauCeti.TraceFormulaMatrixModule.ofMulAction_coe`).
The right product $`\xi\cdot S` is
{forward_lean (ns := TauCeti)}`Representation.ofMulAction ℚ
(Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n)
(MulOpposite.op ModularGroup.S) ξ`, the right representation of
$`\operatorname{PSL}(2, \mathbb{Z})` from
{module -checked}`TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.PermutationModule`, with
$`S` viewed in $`\operatorname{PSL}(2, \mathbb{Z})`. The matrices $`S` and $`T` are Mathlib's
{name}`ModularGroup.S` and {name}`ModularGroup.T`; they are Popa–Zagier's $`S` and $`T`.

## References

* A. Popa and D. Zagier, _An elementary proof of the Eichler–Selberg trace formula_, J. Reine Angew.
  Math. *762* (2020), 105–122, arXiv:1711.00327. The period relation (A) is stated in §1; the
  criterion for membership in $`(1 - T)\cdot\mathcal{R}_n` is in §3, which also notes that solutions
  of (A) exist "as in \[CZ\]".
* \[CZ\] Y. J. Choie and D. Zagier, _Rational period functions for PSL(2, ℤ)_,
  Contemp. Math. *143* (1993), 89–108.
-/

public section

open MonoidAlgebra Representation ModularGroup
open scoped MatrixGroups

namespace TauCeti.TraceFormulaMatrixModule

variable {k : Type*} [CommRing k] {n : ℤ}

variable (k n) in
/-- *Popa–Zagier's period relation (A)* for $`\xi \in k[\mathcal{M}_n]` (Popa–Zagier take
$`k = \mathbb{Q}`, $`\mathcal{R}_n = \mathbb{Q}[\mathcal{M}_n]`):
$`(1 - S)\cdot\xi - T_n^{\infty}\cdot(1 - S) \in (1 - T)\cdot\mathcal{R}_n`, where $`(1 - S)\cdot`
and $`(1 - T)\cdot` are left multiplications and $`\cdot(1 - S)` is right multiplication. -/
def PeriodRelation (ξ : k[TraceFormulaMatrixModule n]) : Prop :=
  (1 - ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) S) ξ -
      (1 - ofMulAction k PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) (.op (S : PSL(2, ℤ))))
        (upperTriangularSum k n) ∈
    LinearMap.range (1 - ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) T)

/-- Unfolding {name}`PeriodRelation`. -/
theorem periodRelation_iff {ξ : k[TraceFormulaMatrixModule n]} : PeriodRelation k n ξ ↔
    (1 - ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) S) ξ -
        (1 - ofMulAction k PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) (.op (S : PSL(2, ℤ))))
          (upperTriangularSum k n) ∈
      LinearMap.range (1 - ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) T) :=
  Iff.rfl

/-- *Popa–Zagier's criterion for $`(1 - T)\cdot\mathcal{R}_n`.* An element of $`k[\mathcal{M}_n]`
lies in the range of left multiplication by $`1 - T` if and only if its coefficients sum to zero
along every orbit of $`\Gamma_{\infty} = \langle T\rangle`. -/
theorem mem_range_one_sub_T_iff {ζ : k[TraceFormulaMatrixModule n]} :
    ζ ∈ LinearMap.range (1 - ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) T) ↔
      mapDomainLinearMap k k (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers T) _)) ζ = 0 := by
  rw [← neg_sub, LinearMap.range_neg, Module.End.one_eq_id, mem_range_ofMulAction_sub_id_iff]

/-- For $`n \ne 0`, left multiplication by $`1 - T` is injective on $`k[\mathcal{M}_n]`: the orbits
of $`\langle T\rangle` on $`\mathcal{M}_n` are infinite, and elements of $`k[\mathcal{M}_n]` are
finitely supported. In particular the witness of the period relation (A) is unique. -/
theorem one_sub_ofMulAction_T_injective (hn : n ≠ 0) :
    Function.Injective
      (1 - ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) T : Module.End k _) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  rw [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hv
  have hinv (x : TraceFormulaMatrixModule n) : v.coeff (T⁻¹ • x) = v.coeff x := by
    rw [← coeff_ofMulAction, ← hv]
  have hzpow (m : ℤ) (x : TraceFormulaMatrixModule n) : v.coeff (T ^ m • x) = v.coeff x := by
    induction m using Int.induction_on generalizing x with
    | zero => simp
    | succ m ih => rw [zpow_add_one, mul_smul, ih, ← hinv, inv_smul_smul]
    | pred m ih => rw [zpow_sub_one, mul_smul, ih, hinv]
  ext x
  by_contra hx
  -- `m ↦ T ^ m • x` is injective, with values in the finite support of `v`
  refine v.coeff.support.finite_toSet.not_infinite (Set.infinite_of_injective_forall_mem
    (f := fun m : ℤ ↦ T ^ m • x) (fun m m' h ↦ ?_) fun m ↦ by simpa [hzpow] using hx)
  have h' : T ^ (m - m') • T ^ m' • x = T ^ m' • x := by
    rw [← mul_smul, ← zpow_add, sub_add_cancel]
    exact h
  rcases eq_one_or_eq_neg_one_of_smul_eq hn h' with h1 | h1
  · have := congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h1
    simpa [coe_T_zpow, sub_eq_zero] using this
  · have := congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h1
    simp [coe_T_zpow] at this

/-- Adding to a solution of the period relation an element {lean}`η` with
$`(1 - S)\cdot\eta \in (1 - T)\cdot\mathcal{R}_n` gives another solution. -/
theorem PeriodRelation.add {ξ η : k[TraceFormulaMatrixModule n]} (h : PeriodRelation k n ξ)
    (hη : (1 - ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) S) η ∈
      LinearMap.range (1 - ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) T)) :
    PeriodRelation k n (ξ + η) := by
  rw [periodRelation_iff, map_add, add_sub_right_comm]
  exact add_mem h hη

/-- Two solutions of the period relation differ by an element $`\eta` with
$`(1 - S)\cdot\eta \in (1 - T)\cdot\mathcal{R}_n`. -/
theorem PeriodRelation.sub_mem {ξ ξ' : k[TraceFormulaMatrixModule n]} (h : PeriodRelation k n ξ)
    (h' : PeriodRelation k n ξ') :
    (1 - ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) S) (ξ - ξ') ∈
      LinearMap.range (1 - ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) T) := by
  simpa only [map_sub, sub_sub_sub_cancel_right] using _root_.sub_mem h h'

variable (k) in
/-- *Existence of a solution of the period relation (A)* (Popa–Zagier, "as in \[CZ\]"): for every
{lean}`n` there is $`\xi \in \mathcal{R}_n` with
$`(1 - S)\cdot\xi - T_n^{\infty}\cdot(1 - S) \in (1 - T)\cdot\mathcal{R}_n`. -/
theorem exists_periodRelation (n : ℤ) : ∃ ξ, PeriodRelation k n ξ := by
  -- `Tₙ^∞·S` is the formal sum of another set of representatives of `Γ \ ℳₙ`, so `Tₙ^∞·(1 - S)`
  -- lies in the coinvariant kernel of the left action of `SL(2, ℤ)`. As `S` and `T` generate
  -- `SL(2, ℤ)`, that kernel is `(S - 1)·ℛₙ + (T - 1)·ℛₙ`: write
  -- `Tₙ^∞·(1 - S) = (S - 1)·x + (T - 1)·y` and take `ξ = -x`.
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxy⟩ := Submodule.mem_sup.1 <|
    ((coinvariantsKer_eq_iSup_range _ SpecialLinearGroup.SL2Z_generators).trans iSup_pair).le
      (one_sub_ofMulAction_op_upperTriangularSum_mem (k := k) (n := n) (S : PSL(2, ℤ)))
  refine ⟨-x, periodRelation_iff.2 ⟨y, ?_⟩⟩
  rw [← hxy]
  simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.id_apply, map_neg]
  abel

end TauCeti.TraceFormulaMatrixModule
