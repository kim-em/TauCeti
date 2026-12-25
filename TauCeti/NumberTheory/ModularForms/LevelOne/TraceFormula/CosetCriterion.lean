/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExchangeRelations
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.UpperTriangular.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Group.Semiconj
import TauCeti.LinearAlgebra.End.OrderTwoThree
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Antitranspose
import TauCeti.NumberTheory.Modular.Relations
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.Acyclicity
import scripts.DocRoles

set_option doc.verso true

/-!
# The coset-sum criterion for the period relation

Let $`\mathcal{R}_n = k[\mathcal{M}_n]`, with $`\mathcal{M}_n` the projective determinant-$`n`
matrix module and $`\Gamma = \operatorname{PSL}(2, \mathbb{Z})` acting on it on both sides. For
$`\xi \in \mathcal{R}_n` and a right coset $`K = M \Gamma`, write
$`\langle\xi, K\rangle = \sum_{M \in K} c_M`. Popa and Zagier's §3 Theorem 2(b) says that a solution
$`\xi` of the exchange relations (B) satisfies the period relation

  (A)  $`(1 - S) \xi - T_n^{\infty} (1 - S) \in (1 - T) \mathcal{R}_n`

if and only if $`\langle\xi, K\rangle = -1` for every right coset $`K`. This is how they deduce (A)
for their explicit element from (B) and its coset identity.

## Proof

Put $`X = (1 - S) \xi - T_n^{\infty} (1 - S)`, $`U = T S`, and let $`S` and $`U` also act on the
right.

* By the first exchange relation, $`\xi (1 + S) = (1 + U + U^2) y` for some $`y`, and
  $`(1 - S) (1 + U + U^2) = (1 - T) (-S (1 + U + U^2))` in $`k[\Gamma]`, so $`X (1 + S) = (1 - T) a`
  with $`a = -S (1 + U + U^2) y`. Since $`\xi (1 + S)` has coset sums $`2 \langle\xi, K\rangle`, the
  coset sums of $`a` are $`\langle a, K\rangle = -2 \langle\xi, S^{-1} K\rangle`.
* By the second exchange relation $`(1 - S) \xi (1 + U + U^2) = 0`. On the right,
  $`(1 - S) (1 + U + U^2) = -(1 - T) S (1 + U + U^2)`, and $`T_n^{\infty} (1 - T) = (1 - T) \nu`,
  where $`\nu` is the sum of the classes of the matrices
  $`\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}` with $`ad = n`, $`a > 0` and $`0 \le b < a`. Hence
  $`X (1 + U + U^2) = (1 - T) b` with $`b = \nu S (1 + U + U^2)`. The matrices in $`\nu` represent
  the right cosets, each once, so $`\langle b, K\rangle = 3`.
* Left multiplication by $`1 - T` is injective on $`\mathcal{R}_n`, as $`\langle T\rangle` acts on
  $`\mathcal{M}_n` with infinite orbits. If $`X = (1 - T) m`, then $`m(1 + S) = a` and
  $`m (1 + U + U^2) = b`, so $`2 \langle m, K\rangle = -2 \langle\xi, S^{-1} K\rangle` and
  $`3 \langle m, K\rangle = 3`; hence $`\langle\xi, K\rangle = -1`.
* Conversely, if $`\langle\xi, K\rangle = -1`, then $`-a / 2 + b / 3` has vanishing coset sums, so
  it lies in $`\mathcal{R}_n (S - 1) + \mathcal{R}_n (U - 1)`, as $`S` and $`U` generate $`\Gamma`.
  This produces $`m` with $`m(1 + S) = -a` and $`m (1 + U + U^2) = -b`. Then $`X + (1 - T) m` is
  killed by $`1 + S` and by $`1 + U + U^2` on the right, so it vanishes by the acyclicity of
  $`\mathcal{R}_n` (Popa–Zagier, Lemma 2), and $`X = (1 - T) (-m)`.

The matrices of $`\nu` are the images of the upper-triangular representatives
$`\mathcal{M}_n^{\infty}` under the anti-involution
$`\begin{pmatrix} a & b \\ c & d \end{pmatrix} \mapsto \begin{pmatrix} d & b \\ c & a \end{pmatrix}`,
which exchanges the left and right actions and fixes $`T`. This gives both the identity
$`T_n^{\infty} (1 - T) = (1 - T) \nu` and the coset sums of $`\nu`.

## Main results

* {forward (full := TauCeti.TraceFormulaMatrixModule.ExchangeRelations.periodRelation_iff_mapDomain_orbitRel_mk_coeff_eq_neg_one)}`ExchangeRelations.periodRelation_iff_mapDomain_orbitRel_mk_coeff_eq_neg_one`:
  §3 Theorem 2(b), for $`n > 0` and $`2`, $`3` invertible in $`k`.

## References

* A. Popa and D. Zagier, _An elementary proof of the Eichler–Selberg trace formula_,
  J. Reine Angew. Math. *762* (2020), 105–122, arXiv:1711.00327, §3, Lemma 2 and Theorem 2.
-/

public section

open MonoidAlgebra MulAction Representation ModularGroup
open Matrix.SpecialLinearGroup (antitranspose commute_ofMulAction_one_add
  commute_ofMulAction_one_add_add_sq)
open scoped MatrixGroups RightActions

namespace TauCeti.TraceFormulaMatrixModule

variable {k : Type*} {n : ℤ}

local notation "ℳ" => TraceFormulaMatrixModule
local notation "ρL" => ofMulAction k SL(2, ℤ) (ℳ n)
local notation "ρR" => ofMulAction k PSL(2, ℤ)ᵐᵒᵖ (ℳ n)
local notation "qR" => Quotient.mk (orbitRel PSL(2, ℤ)ᵐᵒᵖ (ℳ n))

/-! ### The anti-involution
$`\begin{pmatrix} a & b \\ c & d \end{pmatrix} \mapsto \begin{pmatrix} d & b \\ c & a \end{pmatrix}`
on $`\mathcal{M}_n` -/

/-- The anti-involution on determinant-{lean}`n` matrices. -/
private def flipFixedDet (A : TraceFormulaMatrix n) : TraceFormulaMatrix n :=
  ⟨A.val.antitranspose, by rw [Matrix.det_antitranspose, A.property]⟩

private theorem val_flipFixedDet (A : TraceFormulaMatrix n) :
    (flipFixedDet A).val = !![A.val 1 1, A.val 0 1; A.val 1 0, A.val 0 0] :=
  Matrix.antitranspose_fin_two _

/-- The anti-involution on $`\mathcal{M}_n`. -/
private def flip : ℳ n → ℳ n :=
  Quotient.lift (fun A ↦ mk (flipFixedDet A)) fun A B h ↦ by
    rcases h with rfl | rfl
    · rfl
    · refine (congrArg mk (Subtype.ext ?_ : flipFixedDet (-B) = -flipFixedDet B)).trans (mk_neg _)
      rw [TraceFormulaMatrix.val_neg]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [flipFixedDet]

private theorem flip_mk (A : TraceFormulaMatrix n) : flip (mk A) = mk (flipFixedDet A) :=
  lift_mk _ _ A

private theorem flip_flip (x : ℳ n) : flip (flip x) = x := by
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  rw [flip_mk, flip_mk]
  exact congrArg mk
    (Subtype.ext A.val.antitranspose_antitranspose : flipFixedDet (flipFixedDet A) = A)

/-- The anti-involution turns left multiplication by {lean}`g` into right multiplication by its
image. -/
private theorem flip_smul (g : SL(2, ℤ)) (x : ℳ n) :
    flip (g • x) = flip x <• (antitranspose g : PSL(2, ℤ)) := by
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  rw [smul_mk, flip_mk, flip_mk, op_smul_mk]
  refine congrArg mk (Subtype.ext ?_)
  rw [val_traceFormulaMatrixRight, inv_inv]
  simp [flipFixedDet, FixedDetMatrices.smul_coe, Matrix.antitranspose_mul]

/-! ### The right coset representatives $`\nu` -/

open scoped Classical in
variable (k n) in
/-- The sum $`\nu` of the images of $`\mathcal{M}_n^{\infty}` under the anti-involution: the classes
of the matrices $`\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}` with $`ad = n`, $`a > 0` and
$`0 \le b < a`, which represent the right cosets. -/
private noncomputable def flipSum [Semiring k] : k[ℳ n] :=
  ∑ x ∈ (upperTriangularReps n).toFinite.toFinset.image flip, single x 1

open scoped Classical in
private theorem mem_image_flip_iff {y : ℳ n} :
    y ∈ (upperTriangularReps n).toFinite.toFinset.image flip ↔ flip y ∈ upperTriangularReps n := by
  simp only [Finset.mem_image, Set.Finite.mem_toFinset]
  exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [flip_flip], fun h ↦ ⟨flip y, h, flip_flip y⟩⟩

private theorem coeff_flipSum [Semiring k] (y : ℳ n) :
    (flipSum k n).coeff y = (upperTriangularReps n).indicator 1 (flip y) := by
  classical
  simp [flipSum, Finsupp.single_apply, Set.indicator_apply, ← mem_image_flip_iff]

/-- Every right coset sum of $`\nu` is $`1`. -/
private theorem mapDomain_coeff_flipSum_apply [Semiring k] (hn : n ≠ 0) (x : ℳ n) :
    (flipSum k n).coeff.mapDomain qR ⟦x⟧ = 1 := by
  rw [← coeff_mapDomainLinearMap (R := k), flipSum]
  refine coeff_mapDomainLinearMap_orbitRel_sum_single (fun x ↦ ?_) (fun x hx g hg ↦ ?_) 1 _
  · obtain ⟨g, hg⟩ := exists_smul_mem_upperTriangularReps hn (flip x)
    refine ⟨MulOpposite.op (antitranspose g : PSL(2, ℤ)), mem_image_flip_iff.2 ?_⟩
    have h : x <• (antitranspose g : PSL(2, ℤ)) = flip (g • flip x) := by rw [flip_smul, flip_flip]
    rwa [h, flip_flip]
  · -- write `g` as right multiplication by the image of some `h`; then `g • x = flip (h • flip x)`
    obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective g.unop
    have key : g • x = flip (antitranspose g' • flip x) := by
      rw [flip_smul, Matrix.SpecialLinearGroup.antitranspose_antitranspose, flip_flip, hg',
        MulOpposite.op_unop]
    rw [mem_image_flip_iff] at hx hg
    rw [key, flip_flip] at hg
    rw [key, smul_eq_self_of_mem_upperTriangularReps hx hg, flip_flip]

/-- Membership of {lean}`mk A` in $`\mathcal{M}_n^{\infty}` in terms of the entries
$`\begin{pmatrix} a & b \\ c & d \end{pmatrix}` of {lean}`A`. -/
private theorem mk_mem_upperTriangularReps_iff_of_val_eq {A : TraceFormulaMatrix n}
    {a b c d : ℤ} (hA : A.val = !![a, b; c, d]) :
    mk A ∈ upperTriangularReps n ↔
      c = 0 ∧ 0 < a ∧ 0 ≤ b ∧ |b| < |d| ∨ c = 0 ∧ a < 0 ∧ b ≤ 0 ∧ |b| < |d| := by
  simp [mk_mem_upperTriangularReps, FixedDetMatrices.reps, hA]

/-- The image of $`T^{-1} \begin{pmatrix} a & b \\ c & d \end{pmatrix}` under the anti-involution is
$`\begin{pmatrix} d & b - d \\ c & a - c \end{pmatrix}`. -/
private theorem val_flipFixedDet_T_inv_smul (A : TraceFormulaMatrix n) :
    (flipFixedDet (T⁻¹ • A)).val =
      !![A.val 1 1, A.val 0 1 - A.val 1 1; A.val 1 0, A.val 0 0 - A.val 1 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [val_flipFixedDet, FixedDetMatrices.smul_coe, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- The right translate $`\begin{pmatrix} a & b \\ c & d \end{pmatrix} T^{-1}` is
$`\begin{pmatrix} a & b - a \\ c & d - c \end{pmatrix}`. -/
private theorem val_traceFormulaMatrixRight_T (A : TraceFormulaMatrix n) :
    (traceFormulaMatrixRight T A).val =
      !![A.val 0 0, A.val 0 1 - A.val 0 0; A.val 1 0, A.val 1 1 - A.val 1 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [val_traceFormulaMatrixRight, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- *$`T_n^{\infty} (1 - T) = (1 - T) \nu`*: for $`n > 0` the right translate of $`T_n^{\infty}` by
{name}`T` differs from $`T_n^{\infty}` by the left multiple of $`\nu` by $`1 - T`. -/
private theorem one_sub_ofMulAction_T_flipSum [CommRing k] (hn : 0 < n) :
    (1 - ρL T) (flipSum k n) =
      (1 - ρR (.op (T : PSL(2, ℤ)))) (upperTriangularSum k n) := by
  classical
  ext x
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  have hdet : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = n := by
    simpa [Matrix.det_fin_two] using A.property
  simp only [LinearMap.sub_apply, one_apply_eq_self, coeff_sub, FunLike.coe_sub, Pi.sub_apply,
    coeff_ofMulAction, coeff_flipSum, coeff_upperTriangularSum, smul_mk, flip_mk,
    ← MulOpposite.op_inv, ← QuotientGroup.mk_inv, op_smul_mk, inv_inv]
  simp only [Set.indicator_apply, Pi.one_apply,
    mk_mem_upperTriangularReps_iff_of_val_eq (val_flipFixedDet A),
    mk_mem_upperTriangularReps_iff_of_val_eq (val_flipFixedDet_T_inv_smul A),
    mk_mem_upperTriangularReps_iff_of_val_eq (Matrix.eta_fin_two A.val),
    mk_mem_upperTriangularReps_iff_of_val_eq (val_traceFormulaMatrixRight_T A)]
  generalize A.val 0 0 = a, A.val 0 1 = b, A.val 1 0 = c, A.val 1 1 = d at hdet ⊢
  rcases eq_or_ne c 0 with rfl | hc
  · -- the four indicators are those of `0 ≤ b < a`, `d ≤ b < a + d`, `0 ≤ b < d` and
    -- `a ≤ b < a + d` (up to sign), and `[0, a) + [a, a + d) = [0, d) + [d, a + d)`
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos (show 0 < a * d by linarith) with
      ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
    simp only [sub_zero, abs_of_pos, abs_of_neg, ha, hd, abs_lt, true_and] <;>
    split_ifs <;> first | (exfalso; omega) | norm_num
  · simp [hc]

/-! ### The two halves of the period defect -/

section CommRing

variable [CommRing k]

/-- Right multiplication by $`1 + S` sends coset sums to twice themselves. -/
private theorem mapDomain_coeff_one_add_op_S (v : k[ℳ n]) :
    ((1 + ρR (.op ↑S)) v).coeff.mapDomain qR = 2 • v.coeff.mapDomain qR := by
  rw [LinearMap.add_apply, one_apply_eq_self, coeff_add, Finsupp.mapDomain_add,
    mapDomain_orbitRel_mk_coeff_ofMulAction, two_smul]

/-- Right multiplication by $`1 + U + U^2` sends coset sums to three times themselves. -/
private theorem mapDomain_coeff_one_add_op_U_add_op_U_sq (v : k[ℳ n]) :
    ((1 + ρR (.op ((T : PSL(2, ℤ)) * S)) + ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 :
      Module.End k k[ℳ n]) v).coeff.mapDomain qR = 3 • v.coeff.mapDomain qR := by
  rw [← map_pow, LinearMap.add_apply, LinearMap.add_apply, one_apply_eq_self, coeff_add,
    coeff_add, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
    mapDomain_orbitRel_mk_coeff_ofMulAction, mapDomain_orbitRel_mk_coeff_ofMulAction]
  module

/-- If $`\xi (1 + S) = (1 + U + U^2) y`, then right multiplication by $`1 + S` sends the period
defect $`X = (1 - S) \xi - T_n^{\infty} (1 - S)` to $`(1 - T) a` with $`a = -S (1 + U + U^2) y`. -/
private theorem one_add_op_S_apply_periodDefect {ξ y : k[ℳ n]}
    (hy : (1 + ρL (T * S) + ρL (T * S) ^ 2 : Module.End k k[ℳ n]) y = (1 + ρR (.op ↑S)) ξ) :
    (1 + ρR (.op ↑S)) ((1 - ρL S) ξ - (1 - ρR (.op ↑S)) (upperTriangularSum k n)) =
      (1 - ρL T) (-ρL S ((1 + ρL (T * S) + ρL (T * S) ^ 2 : Module.End k k[ℳ n]) y)) := by
  -- `U S = T` on `k[ℳₙ]`, as `S² = -1` acts trivially
  have hUS : ρL (T * S) * ρL S = ρL T := by
    rw [← map_mul, mul_assoc, S_mul_S_eq, mul_neg_one,
      ofMulAction_neg]
  -- right multiplication by `1 + S` commutes with left multiplication by `1 - S`
  have h₁ : (1 + ρR (.op ↑S)) ((1 - ρL S) ξ) = (1 - ρL S) ((1 + ρR (.op ↑S)) ξ) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ((Commute.one_left _).sub_left (commute_ofMulAction_one_add S S)).symm.eq]
  rw [map_sub, h₁, ← mul_apply_eq_comp (1 + _), one_add_mul_one_sub_of_sq_eq_one
    ofMulAction_op_S_sq, LinearMap.zero_apply, sub_zero, ← hy, ← mul_apply_eq_comp,
    one_sub_mul_one_add_add_sq ofMulAction_S_sq (by simp), hUS]
  simp only [mul_apply_eq_comp, LinearMap.neg_apply]

/-- If $`(1 - S) \xi (1 + U + U^2) = 0`, then right multiplication by $`1 + U + U^2` sends the
period defect $`X = (1 - S) \xi - T_n^{\infty} (1 - S)` to $`(1 - T) b` with
$`b = \nu S (1 + U + U^2)`. -/
private theorem one_add_op_U_add_op_U_sq_apply_periodDefect (hn : 0 < n) {ξ z : k[ℳ n]}
    (hz : (1 + ρL S) z = (1 + ρR (.op ((T : PSL(2, ℤ)) * S)) +
      ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 : Module.End k k[ℳ n]) ξ) :
    (1 + ρR (.op ((T : PSL(2, ℤ)) * S)) + ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 :
      Module.End k k[ℳ n]) ((1 - ρL S) ξ - (1 - ρR (.op ↑S)) (upperTriangularSum k n)) =
      (1 - ρL T) ((1 + ρR (.op ((T : PSL(2, ℤ)) * S)) + ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 :
      Module.End k k[ℳ n]) (ρR (.op ↑S) (flipSum k n))) := by
  set υ' : Module.End k k[ℳ n] := ρR (.op ((T : PSL(2, ℤ)) * S))
  -- `S U = T` on the right, as `S² = 1` in `PSL(2, ℤ)`
  have hSU : ρR (.op ↑S) * υ' = ρR (.op ↑T) := by
    rw [← map_mul, ← MulOpposite.op_mul, mul_assoc, ← sq, TauCeti.ModularGroup.coe_S_sq, mul_one]
  -- right multiplications commute with left multiplications
  have hc (g : SL(2, ℤ)) : Commute (ρL g) (1 + υ' + υ' ^ 2) :=
    commute_ofMulAction_one_add_add_sq g _
  have h₁ : (1 + υ' + υ' ^ 2 : Module.End k k[ℳ n]) ((1 - ρL S) ξ) =
      (1 - ρL S) ((1 + υ' + υ' ^ 2 : Module.End k k[ℳ n]) ξ) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ((Commute.one_left _).sub_left (hc S)).symm.eq]
  rw [map_sub, h₁, ← hz, ← mul_apply_eq_comp (1 - _), one_sub_mul_one_add_of_sq_eq_one
    ofMulAction_S_sq, ← mul_apply_eq_comp (1 + υ' + υ' ^ 2), one_add_add_sq_mul_one_sub
    ofMulAction_op_S_sq (by simp [υ']), hSU, LinearMap.zero_apply, zero_sub]
  simp only [LinearMap.neg_apply, neg_neg, mul_apply_eq_comp]
  rw [← one_sub_ofMulAction_T_flipSum hn]
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, mul_assoc (1 - ρL T),
    ((Commute.one_left _).sub_left ((hc T).mul_right (commute_ofMulAction _ _))).eq]

/-- If $`a S = a`, $`b U = b` and $`-a / 2 + b / 3` has vanishing right coset sums, then some $`m`
has $`m(1 + S) = -a` and $`m (1 + U + U^2) = -b`: write $`-a / 2 + b / 3 = (1 - S) u + (1 - U) v`,
as {name}`S` and $`U` generate $`\Gamma`, and take $`m = -a / 2 + (1 - S) u = -b / 3 - (1 - U) v`.
-/
private theorem exists_one_add_op_S_apply_eq_neg_and_one_add_op_U_add_op_U_sq_apply_eq_neg
    [Invertible (2 : k)] [Invertible (3 : k)] {a b : k[ℳ n]} (ha : ρR (.op ↑S) a = a)
    (hb : ρR (.op ((T : PSL(2, ℤ)) * S)) b = b)
    (hw : (⅟2 : k) • (-a) - (⅟3 : k) • (-b) ∈ Coinvariants.ker ρR) :
    ∃ m, (1 + ρR (.op ↑S)) m = -a ∧ (1 + ρR (.op ((T : PSL(2, ℤ)) * S)) +
      ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 : Module.End k k[ℳ n]) m = -b := by
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, huv⟩ := Submodule.mem_sup.1 <|
    ((coinvariantsKer_eq_iSup_range _
      TauCeti.ModularGroup.closure_op_coe_S_op_coe_T_mul_coe_S).trans iSup_pair).le hw
  set σ' : Module.End k k[ℳ n] := ρR (.op ↑S)
  set υ' : Module.End k k[ℳ n] := ρR (.op ((T : PSL(2, ℤ)) * S))
  rw [← Module.End.one_eq_id, ← neg_sub, ← neg_sub 1 υ', LinearMap.neg_apply,
    LinearMap.neg_apply] at huv
  have hb2 : (υ' ^ 2) b = b := by rw [sq, mul_apply_eq_comp, hb, hb]
  refine ⟨(⅟2 : k) • (-a) + (1 - σ') u, ?_, ?_⟩
  · rw [map_add, ← mul_apply_eq_comp _ (1 - σ'), one_add_mul_one_sub_of_sq_eq_one
      ofMulAction_op_S_sq, LinearMap.zero_apply, add_zero]
    simp only [map_smul, map_neg, LinearMap.add_apply, one_apply_eq_self, ha]
    linear_combination (norm := module) -(invOf_mul_self (2 : k) • a)
  · rw [show (⅟2 : k) • (-a) + (1 - σ') u = (⅟3 : k) • (-b) - (1 - υ') v by
        linear_combination (norm := module) -huv,
      map_sub, ← mul_apply_eq_comp _ (1 - υ'),
      one_add_add_sq_mul_one_sub_of_pow_three_eq_one (by simp [υ']), LinearMap.zero_apply,
      sub_zero]
    simp only [map_smul, map_neg, LinearMap.add_apply, one_apply_eq_self, hb, hb2]
    linear_combination (norm := module) -(invOf_mul_self (3 : k) • b)

/-! ### Popa–Zagier's Theorem 2(b) -/

/-- A solution {lean}`ξ` of the exchange relations gives $`a`, $`b` with $`X (1 + S) = (1 - T) a`
and $`X (1 + U + U^2) = (1 - T) b` for the period defect $`X = (1 - S) \xi - T_n^{\infty} (1 - S)`,
whose right coset sums are $`\langle a, S K\rangle = -2 \langle\xi, K\rangle` and
$`\langle b, K\rangle = 3`. -/
private theorem exists_period_defect_data (hn : 0 < n) {ξ : k[ℳ n]}
    (hξ : ExchangeRelations k n ξ) :
    ∃ a b : k[ℳ n],
      (1 + ρR (.op ↑S)) ((1 - ρL S) ξ - (1 - ρR (.op ↑S)) (upperTriangularSum k n)) =
        (1 - ρL T) a ∧
      (1 + ρR (.op ((T : PSL(2, ℤ)) * S)) + ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 :
        Module.End k k[ℳ n]) ((1 - ρL S) ξ - (1 - ρR (.op ↑S)) (upperTriangularSum k n)) =
        (1 - ρL T) b ∧
      ρR (.op ((T : PSL(2, ℤ)) * S)) b = b ∧
      (∀ x : ℳ n, a.coeff.mapDomain qR ⟦S • x⟧ = -(2 * ξ.coeff.mapDomain qR ⟦x⟧)) ∧
      ∀ x : ℳ n, b.coeff.mapDomain qR ⟦x⟧ = 3 := by
  obtain ⟨y, hy⟩ := hξ.one_add_S
  obtain ⟨z, hz⟩ := hξ.one_add_U_add_U_sq
  obtain ⟨a, ha⟩ : ∃ a, a = -ρL S ((1 + ρL (T * S) + ρL (T * S) ^ 2 : Module.End k k[ℳ n]) y) :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (1 + ρR (.op ((T : PSL(2, ℤ)) * S)) +
      ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 : Module.End k k[ℳ n]) (ρR (.op ↑S) (flipSum k n)) :=
    ⟨_, rfl⟩
  refine ⟨a, b, ha ▸ one_add_op_S_apply_periodDefect hy, hb ▸
    one_add_op_U_add_op_U_sq_apply_periodDefect hn hz, ?_, fun x => ?_, fun x => ?_⟩
  · have hυ' : ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 3 = (1 : Module.End k k[ℳ n]) := by simp
    have hυ'mul : ρR (.op ((T : PSL(2, ℤ)) * S)) * (1 + ρR (.op ((T : PSL(2, ℤ)) * S)) +
        ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2) = 1 + ρR (.op ((T : PSL(2, ℤ)) * S)) +
        ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 := by
      linear_combination (norm := noncomm_ring) hυ'
    rw [hb, ← mul_apply_eq_comp, hυ'mul]
  · have h := congr($(mapDomain_coeff_one_add_op_S (k := k) ξ) ⟦x⟧)
    rw [← hy] at h
    rw [ha, ← coeff_mapDomainLinearMap (R := k), map_neg, coeff_neg, _root_.neg_apply,
      coeff_mapDomainLinearMap, mapDomain_orbitRel_mk_coeff_ofMulAction_smul, h,
      _root_.smul_apply, two_smul, two_mul]
  · rw [hb, mapDomain_coeff_one_add_op_U_add_op_U_sq, _root_.smul_apply,
      mapDomain_orbitRel_mk_coeff_ofMulAction, mapDomain_coeff_flipSum_apply hn.ne', nsmul_eq_mul,
      Nat.cast_ofNat, mul_one]

/-- The forward direction of Theorem 2(b): let {lean}`X` satisfy $`X (1 + S) = (1 - T) a` and
$`X (1 + U + U^2) = (1 - T) b`, where the right coset sums of {lean}`a` and {lean}`b` are
$`\langle a, S K\rangle = -2 \langle\xi, K\rangle` and $`\langle b, K\rangle = 3` for all $`K`. If
{lean}`X` lies in $`(1 - T) k[\mathcal{M}_n]`, then $`\langle\xi, K\rangle = -1` for all $`K`. -/
private theorem mapDomain_orbitRel_mk_coeff_eq_neg_one_of_period_defect
    [Invertible (2 : k)] [Invertible (3 : k)] (hn : 0 < n) {ξ a b X m : k[ℳ n]}
    (hXa : (1 + ρR (.op ↑S)) X = (1 - ρL T) a)
    (hXb : (1 + ρR (.op ((T : PSL(2, ℤ)) * S)) + ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 :
      Module.End k k[ℳ n]) X = (1 - ρL T) b)
    (hca : ∀ x : ℳ n, a.coeff.mapDomain qR ⟦S • x⟧ = -(2 * ξ.coeff.mapDomain qR ⟦x⟧))
    (hcb : ∀ x : ℳ n, b.coeff.mapDomain qR ⟦x⟧ = 3) (hm : (1 - ρL T) m = X) (x : ℳ n) :
    ξ.coeff.mapDomain qR ⟦x⟧ = -1 := by
  -- If `X = (1 - T) m`, then `m (1 + S) = a` and `m (1 + U + U²) = b`, so `⟨m, K⟩` is both
  -- `-⟨ξ, S⁻¹ K⟩` and `1`.
  have hcσ' : Commute (1 - ρL T) (1 + ρR (.op ↑S) : Module.End k k[ℳ n]) :=
    (Commute.one_left _).sub_left (commute_ofMulAction_one_add T S)
  have hcυ' : Commute (1 - ρL T) (1 + ρR (.op ((T : PSL(2, ℤ)) * S)) +
      ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 : Module.End k k[ℳ n]) :=
    (Commute.one_left _).sub_left (commute_ofMulAction_one_add_add_sq T _)
  have hma : (1 + ρR (.op ↑S)) m = a := sub_eq_zero.1 <|
    (LinearMap.map_eq_zero_iff _ (one_sub_ofMulAction_T_injective hn.ne')).1 <| by
      rw [map_sub, hcσ'.apply_apply, hm, hXa, sub_self]
  have hmb : (1 + ρR (.op ((T : PSL(2, ℤ)) * S)) + ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 :
      Module.End k k[ℳ n]) m = b := sub_eq_zero.1 <|
    (LinearMap.map_eq_zero_iff _ (one_sub_ofMulAction_T_injective hn.ne')).1 <| by
      rw [map_sub, hcυ'.apply_apply, hm, hXb, sub_self]
  have e₁ := congr($(mapDomain_coeff_one_add_op_S (k := k) m) ⟦S • x⟧)
  have e₂ := congr($(mapDomain_coeff_one_add_op_U_add_op_U_sq (k := k) m) ⟦S • x⟧)
  rw [hma, hca, _root_.smul_apply, two_smul] at e₁
  rw [hmb, hcb, _root_.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at e₂
  have hm1 : m.coeff.mapDomain qR ⟦S • x⟧ = 1 := by
    have := congrArg ((⅟3 : k) * ·) e₂
    simp only [invOf_mul_self, invOf_mul_cancel_left] at this
    exact this.symm
  rw [hm1] at e₁
  linear_combination -(⅟2 : k) * e₁ - (ξ.coeff.mapDomain qR ⟦x⟧ + 1) * invOf_mul_self (2 : k)

/-- The converse direction of Theorem 2(b): let {lean}`X` satisfy $`X (1 + S) = (1 - T) a` and
$`X (1 + U + U^2) = (1 - T) b`, where the right coset sums of {lean}`a` and {lean}`b` are
$`\langle a, S K\rangle = -2 \langle\xi, K\rangle` and $`\langle b, K\rangle = 3` for all $`K`, and
{lean}`b` is invariant under $`U`. If all right coset sums of {lean}`ξ` are $`-1`, then {lean}`X`
lies in $`(1 - T) k[\mathcal{M}_n]`. -/
private theorem exists_one_sub_T_apply_eq_of_mapDomain_orbitRel_mk_coeff_eq_neg_one
    [Invertible (2 : k)] [Invertible (3 : k)] (hn : 0 < n) {ξ a b X : k[ℳ n]}
    (hXa : (1 + ρR (.op ↑S)) X = (1 - ρL T) a)
    (hXb : (1 + ρR (.op ((T : PSL(2, ℤ)) * S)) + ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 :
      Module.End k k[ℳ n]) X = (1 - ρL T) b)
    (hca : ∀ x : ℳ n, a.coeff.mapDomain qR ⟦S • x⟧ = -(2 * ξ.coeff.mapDomain qR ⟦x⟧))
    (hυ'b : ρR (.op ((T : PSL(2, ℤ)) * S)) b = b)
    (hcb : ∀ x : ℳ n, b.coeff.mapDomain qR ⟦x⟧ = 3)
    (hc : ∀ x : ℳ n, ξ.coeff.mapDomain qR ⟦x⟧ = -1) :
    ∃ m, (1 - ρL T) m = X := by
  -- The coset sums give `m` with `m (1 + S) = -a` and `m (1 + U + U²) = -b`, so `X + (1 - T) m` is
  -- killed by `1 + S` and by `1 + U + U²` on the right, and vanishes by acyclicity.
  set σ' : Module.End k k[ℳ n] := ρR (.op ↑S)
  set υ' : Module.End k k[ℳ n] := ρR (.op ((T : PSL(2, ℤ)) * S))
  set τ : Module.End k k[ℳ n] := ρL T
  have hσ' : σ' ^ 2 = 1 := ofMulAction_op_S_sq
  have hτ (f : Module.End k k[ℳ n]) (hf : Commute τ f) : Commute (1 - τ) f :=
    (Commute.one_left f).sub_left hf
  have hcσ' : Commute (1 - τ) (1 + σ') := hτ _ (commute_ofMulAction_one_add T S)
  have hcυ' : Commute (1 - τ) (1 + υ' + υ' ^ 2) := hτ _ (commute_ofMulAction_one_add_add_sq T _)
  have hσ'mul : σ' * (1 + σ') = 1 + σ' := by linear_combination (norm := noncomm_ring) hσ'
  have hσ'a : σ' a = a := sub_eq_zero.1 <|
    (LinearMap.map_eq_zero_iff _ (one_sub_ofMulAction_T_injective hn.ne')).1 <| by
    rw [map_sub, (hτ σ' (commute_ofMulAction _ _)).apply_apply,
      ← hXa, ← mul_apply_eq_comp, hσ'mul, sub_self]
  -- `-a / 2 + b / 3` has vanishing coset sums, so it lies in `ℛₙ (S - 1) + ℛₙ (U - 1)`
  have hw : (⅟2 : k) • (-a) - (⅟3 : k) • (-b) ∈ Coinvariants.ker ρR := by
    rw [coinvariantsKer_ofMulAction_eq_ker, LinearMap.mem_ker, map_sub, map_smul, map_smul,
      map_neg, map_neg]
    ext K
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective K
    have hx := hca (S⁻¹ • x)
    rw [smul_inv_smul, hc] at hx
    simp only [coeff_sub, coeff_smul, coeff_neg, coeff_mapDomainLinearMap, coeff_zero,
      FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_neg, Pi.sub_apply, Pi.smul_apply,
      Pi.neg_apply, FunLike.coe_zero, Pi.zero_apply, hx, hcb, smul_eq_mul]
    linear_combination (invOf_mul_self (3 : k)) - (invOf_mul_self (2 : k))
  obtain ⟨m, hma, hmb⟩ :=
    exists_one_add_op_S_apply_eq_neg_and_one_add_op_U_add_op_U_sq_apply_eq_neg hσ'a hυ'b hw
  have e₁ : (1 + σ') ((1 - τ) m) = (1 - τ) ((1 + σ') m) :=
    LinearMap.congr_fun hcσ'.eq.symm m
  have e₂ : (1 + υ' + υ' ^ 2 : Module.End k k[ℳ n]) ((1 - τ) m) =
      (1 - τ) ((1 + υ' + υ' ^ 2 : Module.End k k[ℳ n]) m) :=
    LinearMap.congr_fun hcυ'.eq.symm m
  have hZ : X + (1 - τ) m = 0 := Submodule.disjoint_def.1
    (disjoint_ker_one_add_op_S_ker_one_add_op_T_mul_S_add_sq (k := k) hn.ne') _
    (by rw [LinearMap.mem_ker, map_add, hXa, e₁, hma, map_neg, add_neg_cancel])
    (by rw [LinearMap.mem_ker, map_add, hXb, e₂, hmb, map_neg, add_neg_cancel])
  exact ⟨-m, by rw [map_neg, eq_neg_of_add_eq_zero_right hZ, neg_neg]⟩

/-- *Popa–Zagier, §3 Theorem 2(b).* For $`n > 0` and $`2`, $`3` invertible in {lean}`k`, a solution
$`\xi \in k[\mathcal{M}_n]` of the exchange relations (B) satisfies the period relation (A),
$`(1 - S) \xi - T_n^{\infty} (1 - S) \in (1 - T) k[\mathcal{M}_n]`, if and only if its coefficients
sum to $`-1` over every right coset of $`\operatorname{PSL}(2, \mathbb{Z})` in $`\mathcal{M}_n`:
$`\langle\xi, K\rangle = -1` for all $`K`. -/
theorem ExchangeRelations.periodRelation_iff_mapDomain_orbitRel_mk_coeff_eq_neg_one
    [Invertible (2 : k)] [Invertible (3 : k)] {ξ : k[ℳ n]} (hξ : ExchangeRelations k n ξ)
    (hn : 0 < n) :
    PeriodRelation k n ξ ↔ ∀ x : ℳ n, ξ.coeff.mapDomain qR ⟦x⟧ = -1 := by
  obtain ⟨a, b, hXa, hXb, hυ'b, hca, hcb⟩ := exists_period_defect_data hn hξ
  refine ⟨fun h x => ?_, fun hc => ?_⟩
  · obtain ⟨m, hm⟩ := TraceFormulaMatrixModule.periodRelation_iff.1 h
    exact mapDomain_orbitRel_mk_coeff_eq_neg_one_of_period_defect hn hXa hXb hca hcb hm x
  · exact TraceFormulaMatrixModule.periodRelation_iff.2
      (exists_one_sub_T_apply_eq_of_mapDomain_orbitRel_mk_coeff_eq_neg_one hn hXa hXb hca hυ'b
        hcb hc)

end CommRing

end TauCeti.TraceFormulaMatrixModule
