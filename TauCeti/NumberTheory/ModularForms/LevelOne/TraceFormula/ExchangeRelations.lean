/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.PeriodRelation
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.PermutationModule
import TauCeti.Algebra.Group.Semiconj
import TauCeti.LinearAlgebra.End.OrderTwoThree
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.NumberTheory.Modular.Relations
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.Acyclicity
import scripts.DocRoles

set_option doc.verso true

/-!
# The exchange relations of Popa and Zagier

Let $`\mathcal{R}_n = k[\mathcal{M}_n]` be the free $`k`-module on the projective determinant-$`n`
matrix module {forward_lean}`ℳₙ = TauCeti.TraceFormulaMatrixModule n`, with the left and right
actions of $`\Gamma = \operatorname{PSL}(2, \mathbb{Z})`. Write
$`S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}`,
$`T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}` and
$`U = T S = \begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix}`, so that $`S^2 = U^3 = 1` in $`\Gamma`.
An element $`\xi \in \mathcal{R}_n` satisfies Popa and Zagier's _exchange relations_ (B) if

  $`\xi (1 + S) \in (1 + U + U^2) \mathcal{R}_n` and $`\xi (1 + U + U^2) \in (1 + S) \mathcal{R}_n`,

where $`\xi \gamma` and $`\gamma \xi` denote the right and left actions of $`\gamma \in k[\Gamma]`
on $`\mathcal{R}_n`, induced by the right and left actions of $`\Gamma` on $`\mathcal{M}_n`. Over
$`\mathbb{Q}`, (B) says that $`\xi` lies in the set $`\mathcal{B}` of §3, eq. (6).

For a right coset $`K = M \Gamma` of a matrix $`M \in \mathcal{M}_n` and $`\xi = \sum c_M M`, let
$`\langle\xi, K\rangle = \sum_{M \in K} c_M`. Left multiplication by $`g \in \Gamma` permutes the
right cosets. §3 Theorem 2(a) states that if $`\xi` satisfies (B), then
$`\langle\xi, g K\rangle = \langle\xi, K\rangle` for every $`g \in \Gamma` and every right coset
$`K`; hence $`\langle\xi, K\rangle` is the same for all right cosets $`K` in a double coset
$`\Gamma M \Gamma`.

Solutions of (B) that also satisfy the period relation (A) exist (§1, proved in §3). Let
$`\mathcal{I} = (1 + S) \mathcal{R}_n + (1 + U + U^2) \mathcal{R}_n`, the right ideal of §3, eq.
(5), and
$`\mathcal{A} = \{\xi \mid \xi (1 + S) \in \mathcal{I},\ \xi (1 + U + U^2) \in \mathcal{I}\}`. For
$`n \ne 0`, every solution of (A) lies in $`\mathcal{A}`, by the Choie–Zagier criterion (§3, Lemma
1); Lemma 3 then corrects it by an element of $`\mathcal{I}` to a solution of both (A) and (B).

## Main definitions and results

* {forward}`TauCeti.TraceFormulaMatrixModule.ExchangeRelations`: the exchange relations (B).
* {forward}`TauCeti.TraceFormulaMatrixModule.ExchangeRelations.mapDomain_orbitRel_mk_coeff_smul`:
  §3 Theorem 2(a), the right coset sums of a solution of (B) are invariant under left
  multiplication.
* {forward}`TauCeti.TraceFormulaMatrixModule.ExchangeRelations.mapDomain_orbitRel_mk_coeff_smul_op_smul`:
  they are constant on every double coset.
* {forward}`TauCeti.TraceFormulaMatrixModule.PeriodRelation.one_add_S_apply_mem_sup`,
  {forward}`TauCeti.TraceFormulaMatrixModule.PeriodRelation.one_add_U_add_U_sq_apply_mem_sup`: for
  $`n \ne 0`, every solution of the period relation (A) lies in $`\mathcal{A}`.
* {forward}`TauCeti.TraceFormulaMatrixModule.exists_periodRelation_and_exchangeRelations`: some
  $`\xi \in \mathcal{R}_n` satisfies both (A) and (B).

## Implementation notes

Right multiplication by $`g \in \Gamma` on $`\mathcal{R}_n` is the representation
{name}`Representation.ofMulAction` of $`\operatorname{PSL}(2, \mathbb{Z})^{mop}` on
$`k[\mathcal{M}_n]` at {forward_lean}`MulOpposite.op g`; $`U` is written
$`(T : \operatorname{PSL}(2, \mathbb{Z})) \cdot S` there. Left multiplication by the class of
$`g \in \operatorname{SL}(2, \mathbb{Z})` is
{forward_lean (ns := TauCeti)}`fun [Semiring k] => Representation.ofMulAction k (Matrix.SpecialLinearGroup (Fin 2) ℤ) (TraceFormulaMatrixModule n) g`,
the simp-normal form given by {name}`TauCeti.TraceFormulaMatrixModule.ofMulAction_coe`.

The right coset $`M \Gamma` is the orbit of $`M` under $`\operatorname{PSL}(2, \mathbb{Z})^{mop}`,
that is, its class in the quotient by
{forward_lean (ns := TauCeti)}`MulAction.orbitRel (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n)`.
The coset sums $`K \mapsto \langle\xi, K\rangle` form the finitely supported function
{forward_lean (ns := TauCeti)}`fun [Semiring k] (ξ : MonoidAlgebra k (TraceFormulaMatrixModule n)) => ξ.coeff.mapDomain (Quotient.mk (MulAction.orbitRel (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n)))`
of $`\xi`, the coefficients of the
orbit-sum map {name}`MonoidAlgebra.mapDomainLinearMap` in simp-normal form.

Popa and Zagier work over $`\mathbb{Q}`. Theorem 2(a) only needs $`2` and $`3` to be cancellable in
$`k`, which is assumed as $`2` being {name}`IsSMulRegular` on $`k` and $`3` being
{name}`IsSMulRegular` on $`k`; this holds, for instance, if $`k` is torsion-free or if $`2` and $`3`
are invertible in $`k`.

The ideal $`\mathcal{I}` is the sum of the ranges of left multiplication by $`1 + S` and by
$`1 + U + U^2`, with $`U` written $`T \cdot S` in $`\operatorname{SL}(2, \mathbb{Z})`.

## References

* A. Popa and D. Zagier, _An elementary proof of the Eichler–Selberg trace formula_, J. Reine Angew.
  Math. *762* (2020), 105–122, arXiv:1711.00327: the relations (A) and (B), the coset sums
  $`\langle\xi, K\rangle` and the existence of solutions of (A) and (B) in §1; the ideal
  $`\mathcal{I}`, eq. (5), the set $`\mathcal{A}`, the set $`\mathcal{B}`, eq. (6), Lemmas 1–3 and
  Theorem 2(a) in §3.
-/

public section

open MonoidAlgebra MulAction Representation ModularGroup TauCeti.Matrix.SpecialLinearGroup
open scoped MatrixGroups RightActions

namespace TauCeti.TraceFormulaMatrixModule

variable {k : Type*} {n : ℤ}

local notation "ℳ" => TraceFormulaMatrixModule
local notation "ρL" => ofMulAction k SL(2, ℤ) (ℳ n)
local notation "ρR" => ofMulAction k PSL(2, ℤ)ᵐᵒᵖ (ℳ n)

section Semiring

variable [Semiring k]

variable (k n) in
/-- The *exchange relations* (B) of Popa and Zagier for $`\xi \in k[\mathcal{M}_n]`:
$`\xi (1 + S) \in (1 + U + U^2) k[\mathcal{M}_n]` and
$`\xi (1 + U + U^2) \in (1 + S) k[\mathcal{M}_n]`, where $`U = T S` and the products are right
multiplication by $`1 + S`, $`1 + U + U^2` and left multiplication by $`1 + U + U^2`, $`1 + S`. -/
structure ExchangeRelations (ξ : k[ℳ n]) : Prop where
  /-- $`\xi (1 + S) \in (1 + U + U^2) k[\mathcal{M}_n]`. -/
  one_add_S : (1 + ρR (.op ↑S)) ξ ∈ LinearMap.range (1 + ρL (T * S) + ρL (T * S) ^ 2)
  /-- $`\xi (1 + U + U^2) \in (1 + S) k[\mathcal{M}_n]`. -/
  one_add_U_add_U_sq : (1 + ρR (.op ((T : PSL(2, ℤ)) * S)) + ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 :
    Module.End k k[ℳ n]) ξ ∈ LinearMap.range (1 + ρL S)

private theorem ExchangeRelations.mapDomain_orbitRel_mk_coeff_S_smul {ξ : k[ℳ n]}
    (hξ : ExchangeRelations k n ξ) (h3 : IsSMulRegular k 3) (x : ℳ n) :
    ξ.coeff.mapDomain (Quotient.mk (orbitRel PSL(2, ℤ)ᵐᵒᵖ (ℳ n))) ⟦S • x⟧ =
      ξ.coeff.mapDomain (Quotient.mk (orbitRel PSL(2, ℤ)ᵐᵒᵖ (ℳ n))) ⟦x⟧ := by
  -- by the second relation, `ξ (1 + U + U²) = (1 + S) η` is fixed by `S` on the left, as
  -- `S (1 + S) = 1 + S`; right multiplication preserves every right coset, so the right coset
  -- sums of `ξ (1 + U + U²)` are three times those of `ξ`
  obtain ⟨η, hη⟩ := hξ.one_add_U_add_U_sq
  refine mapDomain_orbitRel_mk_coeff_smul_of_ofMulAction_sum (s := Finset.range 3)
    (h := fun i ↦ MulOpposite.op ((T : PSL(2, ℤ)) * S) ^ i) (by simpa using h3) ?_ x
  have hsum : ∑ i ∈ Finset.range 3, ρR (.op ((T : PSL(2, ℤ)) * S) ^ i) ξ = (1 + ρL S) η := by
    simp [Finset.sum_range_succ, hη]
  rw [hsum]
  simp [← mul_apply_eq_comp, ← sq, add_comm]

private theorem ExchangeRelations.mapDomain_orbitRel_mk_coeff_T_mul_S_smul {ξ : k[ℳ n]}
    (hξ : ExchangeRelations k n ξ) (h2 : IsSMulRegular k 2) (x : ℳ n) :
    ξ.coeff.mapDomain (Quotient.mk (orbitRel PSL(2, ℤ)ᵐᵒᵖ (ℳ n))) ⟦(T * S) • x⟧ =
      ξ.coeff.mapDomain (Quotient.mk (orbitRel PSL(2, ℤ)ᵐᵒᵖ (ℳ n))) ⟦x⟧ := by
  -- by the first relation, `ξ (1 + S) = (1 + U + U²) η` is fixed by `U` on the left, as
  -- `U (1 + U + U²) = U + U² + U³ = 1 + U + U²`; right multiplication preserves every right
  -- coset, so the right coset sums of `ξ (1 + S)` are twice those of `ξ`
  obtain ⟨η, hη⟩ := hξ.one_add_S
  refine mapDomain_orbitRel_mk_coeff_smul_of_ofMulAction_sum (s := Finset.range 2)
    (h := fun i ↦ MulOpposite.op (S : PSL(2, ℤ)) ^ i) (by simpa using h2) ?_ x
  have hsum : ∑ i ∈ Finset.range 2, ρR (.op (S : PSL(2, ℤ)) ^ i) ξ =
      (1 + ρL (T * S) + ρL (T * S) ^ 2 : Module.End k k[ℳ n]) η := by
    rw [hη]
    simp [Finset.sum_range_succ]
  have hU : ρL (T * S) ^ 3 = 1 := by simp
  rw [hsum, ← mul_apply_eq_comp, mul_add, mul_add, mul_one, ← sq, ← pow_succ', hU,
    ← add_rotate]

/-- *Popa–Zagier, §3 Theorem 2(a).* If {lean}`ξ` satisfies the exchange relations (B) and $`2`, $`3`
are cancellable in {lean}`k`, then the right coset sums of {lean}`ξ` are invariant under left
multiplication: $`\langle\xi, g K\rangle = \langle\xi, K\rangle` for every
$`g \in \operatorname{SL}(2, \mathbb{Z})` and every right coset $`K`. -/
theorem ExchangeRelations.mapDomain_orbitRel_mk_coeff_smul {ξ : k[ℳ n]}
    (hξ : ExchangeRelations k n ξ) (h2 : IsSMulRegular k 2) (h3 : IsSMulRegular k 3) (g : SL(2, ℤ))
    (x : ℳ n) :
    ξ.coeff.mapDomain (Quotient.mk (orbitRel PSL(2, ℤ)ᵐᵒᵖ (ℳ n))) ⟦g • x⟧ =
      ξ.coeff.mapDomain (Quotient.mk (orbitRel PSL(2, ℤ)ᵐᵒᵖ (ℳ n))) ⟦x⟧ := by
  set f := ξ.coeff.mapDomain (Quotient.mk (orbitRel PSL(2, ℤ)ᵐᵒᵖ (ℳ n)))
  -- the elements of `SL(2, ℤ)` under which the right coset sums of `ξ` are invariant
  let P : Subgroup SL(2, ℤ) :=
    { carrier := {g | ∀ x, f ⟦g • x⟧ = f ⟦x⟧}
      mul_mem' := fun {a b} ha hb x ↦ by rw [mul_smul, ha, hb]
      one_mem' := fun x ↦ by rw [one_smul]
      inv_mem' := fun {a} ha x ↦ by simpa using (ha (a⁻¹ • x)).symm }
  -- `P` contains `S` and `U = T S`, which generate `SL(2, ℤ)`
  have hP : Subgroup.closure {S, T * S} ≤ P := (Subgroup.closure_le P).2 <| Set.pair_subset
    (hξ.mapDomain_orbitRel_mk_coeff_S_smul h3) (hξ.mapDomain_orbitRel_mk_coeff_T_mul_S_smul h2)
  exact hP (closure_S_T_mul_S ▸ Subgroup.mem_top g) x

/-- The right coset sums of a solution {lean}`ξ` of the exchange relations (B) are constant on every
double coset: $`\langle\xi, g M h \Gamma\rangle = \langle\xi, M \Gamma\rangle` for
$`g \in \operatorname{SL}(2, \mathbb{Z})` and $`h \in \operatorname{PSL}(2, \mathbb{Z})`, if $`2`
and $`3` are cancellable in {lean}`k`. -/
theorem ExchangeRelations.mapDomain_orbitRel_mk_coeff_smul_op_smul {ξ : k[ℳ n]}
    (hξ : ExchangeRelations k n ξ) (h2 : IsSMulRegular k 2) (h3 : IsSMulRegular k 3) (g : SL(2, ℤ))
    (h : PSL(2, ℤ)) (x : ℳ n) :
    ξ.coeff.mapDomain (Quotient.mk (orbitRel PSL(2, ℤ)ᵐᵒᵖ (ℳ n))) ⟦g • x <• h⟧ =
      ξ.coeff.mapDomain (Quotient.mk (orbitRel PSL(2, ℤ)ᵐᵒᵖ (ℳ n))) ⟦x⟧ := by
  -- right multiplication by `h` preserves the right coset of `g • x`
  rw [smul_comm, orbitRel.Quotient.quotient_smul_eq, hξ.mapDomain_orbitRel_mk_coeff_smul h2 h3]

end Semiring

section CommRing

/-! ### Solutions of the period relation and the exchange relations -/

variable [CommRing k]

/-- Left multiplication by {lean}`g` on $`k[\mathcal{M}_n]` commutes with right multiplication by
$`1 + h`. -/
theorem _root_.Matrix.SpecialLinearGroup.commute_ofMulAction_one_add (g : SL(2, ℤ))
    (h : PSL(2, ℤ)) : Commute (ρL g) (1 + ρR (.op h)) :=
  (Commute.one_right _).add_right (commute_ofMulAction _ _)

/-- Left multiplication by {lean}`g` on $`k[\mathcal{M}_n]` commutes with right multiplication by
$`1 + h + h^2`. -/
theorem _root_.Matrix.SpecialLinearGroup.commute_ofMulAction_one_add_add_sq (g : SL(2, ℤ))
    (h : PSL(2, ℤ)) : Commute (ρL g) (1 + ρR (.op h) + ρR (.op h) ^ 2) :=
  (g.commute_ofMulAction_one_add h).add_right ((commute_ofMulAction _ _).pow_right 2)

open _root_.Matrix.SpecialLinearGroup (commute_ofMulAction_one_add
  commute_ofMulAction_one_add_add_sq)

-- applying `f` to (A), `(1 - S) f ξ ∈ (1 - T) k[ℳₙ]`, so `f ξ ∈ 𝓘` by the Choie–Zagier criterion
private theorem PeriodRelation.apply_mem_sup [Invertible (2 : k)] [Invertible (3 : k)] (hn : n ≠ 0)
    {ξ : k[ℳ n]} (h : PeriodRelation k n ξ) {f : Module.End k k[ℳ n]}
    (hf : ∀ g, Commute (ρL g) f)
    (hfT : f ((1 - ρR (.op ↑S)) (upperTriangularSum k n)) ∈ LinearMap.range (1 - ρL T)) :
    f ξ ∈ LinearMap.range (1 + ρL S) ⊔ LinearMap.range (1 + ρL (T * S) + ρL (T * S) ^ 2) := by
  have hr : LinearMap.range (1 - ρL T) ∈ f.invtSubmodule :=
    Function.Semiconj.mapsTo_range ((Commute.one_left f).sub_left (hf T)).apply_apply
  rw [← one_sub_S_apply_mem_range_one_sub_T_iff hn,
    ((Commute.one_left f).sub_left (hf S)).apply_apply]
  simpa using add_mem (hr (periodRelation_iff.1 h)) hfT

/-- *Solutions of (A) lie in $`\mathcal{A}`, the relation for {name}`S`* (Popa–Zagier, §3): for
$`n \ne 0` and $`2`, $`3` invertible in {lean}`k`, if {lean}`ξ` satisfies the period relation (A),
then $`\xi (1 + S) \in (1 + S) k[\mathcal{M}_n] + (1 + U + U^2) k[\mathcal{M}_n]`. -/
theorem PeriodRelation.one_add_S_apply_mem_sup [Invertible (2 : k)] [Invertible (3 : k)]
    (hn : n ≠ 0) {ξ : k[ℳ n]} (h : PeriodRelation k n ξ) :
    (1 + ρR (.op ↑S)) ξ ∈
      LinearMap.range (1 + ρL S) ⊔ LinearMap.range (1 + ρL (T * S) + ρL (T * S) ^ 2) :=
  -- on the right, `(1 + S) (1 - S) = 1 - S² = 0`
  h.apply_mem_sup hn (commute_ofMulAction_one_add · _)
    (by rw [← mul_apply_eq_comp, one_add_mul_one_sub_of_sq_eq_one ofMulAction_op_S_sq,
      LinearMap.zero_apply]; exact zero_mem _)

/-- *Solutions of (A) lie in $`\mathcal{A}`, the relation for $`U`* (Popa–Zagier, §3): for
$`n \ne 0` and $`2`, $`3` invertible in {lean}`k`, if {lean}`ξ` satisfies the period relation (A),
then $`\xi (1 + U + U^2) \in (1 + S) k[\mathcal{M}_n] + (1 + U + U^2) k[\mathcal{M}_n]`. -/
theorem PeriodRelation.one_add_U_add_U_sq_apply_mem_sup [Invertible (2 : k)] [Invertible (3 : k)]
    (hn : n ≠ 0) {ξ : k[ℳ n]} (h : PeriodRelation k n ξ) :
    (1 + ρR (.op ((T : PSL(2, ℤ)) * S)) + ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 :
      Module.End k k[ℳ n]) ξ ∈
      LinearMap.range (1 + ρL S) ⊔ LinearMap.range (1 + ρL (T * S) + ρL (T * S) ^ 2) := by
  have hc (g : SL(2, ℤ)) : Commute (ρL g) _ := commute_ofMulAction_one_add_add_sq g (↑T * ↑S)
  refine h.apply_mem_sup hn hc ?_
  -- on the right, `(1 + U + U²) (1 - S) = -((1 + U + U²) S) (1 - T)`, as `S U = T`
  rw [← mul_apply_eq_comp, one_add_add_sq_mul_one_sub ofMulAction_op_S_sq
    (by simp : ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 3 = 1), ← map_mul, ← MulOpposite.op_mul,
    mul_assoc, ← sq, ModularGroup.coe_S_sq, mul_one, mul_apply_eq_comp]
  have hr {f g : Module.End k k[ℳ n]} (h : Commute f g) : LinearMap.range f ∈ g.invtSubmodule :=
    Function.Semiconj.mapsTo_range (LinearMap.congr_fun h.eq)
  refine hr (((Commute.one_left _).sub_left (hc T)).mul_right ((Commute.one_left _).sub_left
    (commute_ofMulAction _ _))).neg_right ?_
  simpa using one_sub_ofMulAction_op_T_zpow_upperTriangularSum_mem_range (k := k) (n := n) 1

variable (k n) in
/-- *Solutions of both (A) and (B) exist* (Popa–Zagier, §1; proved in §3 after Lemma 3): if $`2` and
$`3` are invertible in {lean}`k`, then for every {lean}`n` some $`\xi \in k[\mathcal{M}_n]`
satisfies both the period relation (A) and the exchange relations (B). -/
theorem exists_periodRelation_and_exchangeRelations [Invertible (2 : k)] [Invertible (3 : k)] :
    ∃ ξ, PeriodRelation k n ξ ∧ ExchangeRelations k n ξ := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- `T₀^∞ = 0`, so `ξ = 0` is a solution
    exact ⟨0, by simp [periodRelation_iff], by constructor <;> simp⟩
  have hr {f g : Module.End k k[ℳ n]} (h : Commute f g) : LinearMap.range f ∈ g.invtSubmodule :=
    Function.Semiconj.mapsTo_range (LinearMap.congr_fun h.eq)
  -- Lemma 3 corrects `ξ` by some `ι ∈ 𝓘` to a solution of (B); by Lemma 1, `ξ - ι` satisfies (A)
  obtain ⟨ξ, hξ⟩ := exists_periodRelation k n
  obtain ⟨ι, hι, h₁, h₂⟩ := End.exists_mem_sup_one_add_apply_sub_mem ofMulAction_op_S_sq
    (by simp) (hr <| (Commute.one_left _).add_left (commute_ofMulAction_one_add_add_sq _ _))
    (hr <| ((Commute.one_left _).add_left (commute_ofMulAction_one_add _ _)).add_left
      ((commute_ofMulAction_one_add _ _).pow_left 2))
    (hξ.one_add_S_apply_mem_sup hn) (hξ.one_add_U_add_U_sq_apply_mem_sup hn)
  refine ⟨ξ - ι, sub_eq_add_neg ξ ι ▸ hξ.add ?_, h₁, h₂⟩
  exact map_neg (1 - ρL S) ι ▸ neg_mem ((one_sub_S_apply_mem_range_one_sub_T_iff hn).2 hι)

end CommRing

end TauCeti.TraceFormulaMatrixModule
