/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.UpperTriangular.Basic
public import TauCeti.RepresentationTheory.Coinvariants
import scripts.DocRoles

set_option doc.verso true

/-!
# The element $`T_n^{\infty}` of the group ring $`\mathcal{R}_n`

Popa and Zagier write $`T_n^{\infty}` for the formal sum of the upper-triangular representatives
$`\mathcal{M}_n^{\infty}` $`=`
{forward_lean}`TauCeti.TraceFormulaMatrixModule.upperTriangularReps n` of
$`\Gamma \backslash \mathcal{M}_n`, an element of the group ring
$`\mathcal{R}_n = \mathbb{Q}[\mathcal{M}_n]`. This file defines it, over an arbitrary coefficient
semiring $`k`, as the element {forward}`TauCeti.TraceFormulaMatrixModule.upperTriangularSum` applied
to $`k` and $`n` of $`k[\mathcal{M}_n]`.

Since $`\mathcal{M}_n^{\infty}` is a set of orbit representatives for $`n \ne 0`, every
$`\operatorname{SL}(2, \mathbb{Z})`-orbit sum of the coefficients of $`T_n^{\infty}` equals $`1`.
Right multiplication by $`g \in \operatorname{PSL}(2, \mathbb{Z})` commutes with the left action, so
it permutes the $`\operatorname{SL}(2, \mathbb{Z})`-orbits, and the orbit sums of the right
translate $`T_n^{\infty} \cdot g` are those of $`T_n^{\infty}` permuted; so they equal $`1` too.
Hence $`T_n^{\infty} (1 - g)` lies in the coinvariant kernel of the left action, which is the input
for the existence of a solution of Popa–Zagier's period relation (A). For $`g = T^j` more is true:
right multiplication by $`T^j` keeps matrices upper-triangular, so it permutes the
$`\langle T\rangle`-orbits that meet $`\mathcal{M}_n^{\infty}`. Hence $`T_n^{\infty} \cdot T^j` and
$`T_n^{\infty}` have the same $`\langle T\rangle`-orbit sums, and $`T_n^{\infty} (1 - T^j)` lies in
$`(1 - T)\cdot k[\mathcal{M}_n]`.

## Main definitions

* {forward}`TauCeti.TraceFormulaMatrixModule.upperTriangularSum` applied to $`k` and $`n`: the
  element $`T_n^{\infty}` of $`k[\mathcal{M}_n]`.

## Main results

* {forward}`TauCeti.TraceFormulaMatrixModule.coeff_upperTriangularSum`: $`T_n^{\infty}` is the
  indicator function of $`\mathcal{M}_n^{\infty}`.
* {forward}`TauCeti.TraceFormulaMatrixModule.upperTriangularSum_eq_sum_reps`: $`T_n^{\infty}` as a
  sum over the matrices of {forward_lean}`FixedDetMatrices.reps n`.
* {forward}`TauCeti.TraceFormulaMatrixModule.upperTriangularSum_zero`: $`T_0^{\infty} = 0`.
* {forward}`TauCeti.TraceFormulaMatrixModule.mapDomain_coeff_upperTriangularSum_apply`: for
  $`n \ne 0`, every $`\operatorname{SL}(2, \mathbb{Z})`-orbit sum of $`T_n^{\infty}` is $`1`.
* {forward}`TauCeti.TraceFormulaMatrixModule.one_sub_ofMulAction_op_upperTriangularSum_mem`:
  $`T_n^{\infty} (1 - g)` lies in the coinvariant kernel of the left action of
  $`\operatorname{SL}(2, \mathbb{Z})`.
* {forward}`TauCeti.TraceFormulaMatrixModule.one_sub_ofMulAction_op_T_zpow_upperTriangularSum_mem_range`:
  $`T_n^{\infty} (1 - T^j)` lies in $`(1 - T)\cdot k[\mathcal{M}_n]`.

## References

* A. Popa and D. Zagier, _An elementary proof of the Eichler–Selberg trace formula_, J. Reine Angew.
  Math. *762* (2020), 105–122, arXiv:1711.00327. The element $`T_n^{\infty}` enters the period
  relation (A) of §1; that $`T_n^{\infty} (1 - T)` lies in $`(1 - T)\cdot\mathcal{R}_n` is used in
  §3.
-/

public section

open MonoidAlgebra Representation
open scoped MatrixGroups

namespace TauCeti.TraceFormulaMatrixModule

variable {k : Type*} {n : ℤ}

section Semiring

variable [Semiring k]

variable (k) in
/-- Popa–Zagier's element $`T_n^{\infty}` of the group ring $`k[\mathcal{M}_n]`: the formal sum of
the upper-triangular representatives $`\mathcal{M}_n^{\infty}` of
$`\Gamma \backslash \mathcal{M}_n`. -/
noncomputable def upperTriangularSum (n : ℤ) : k[TraceFormulaMatrixModule n] :=
  ∑ x ∈ (upperTriangularReps n).toFinite.toFinset, single x 1

variable (k n) in
/-- Definition of $`T_n^{\infty}`: the formal sum of the elements of $`\mathcal{M}_n^{\infty}`. -/
theorem upperTriangularSum_def :
    upperTriangularSum k n = ∑ x ∈ (upperTriangularReps n).toFinite.toFinset, single x 1 := by
  rw [upperTriangularSum]

/-- The coefficients of $`T_n^{\infty}` are the indicator function of $`\mathcal{M}_n^{\infty}`. -/
@[simp]
theorem coeff_upperTriangularSum (x : TraceFormulaMatrixModule n) :
    (upperTriangularSum k n).coeff x = (upperTriangularReps n).indicator 1 x := by
  classical
  simp [upperTriangularSum, Finsupp.single_apply, Set.indicator_apply]

variable (k n) in
/-- $`T_n^{\infty}` is the sum of the classes of the matrices
$`\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}` of {lean}`FixedDetMatrices.reps n`. -/
theorem upperTriangularSum_eq_sum_reps :
    upperTriangularSum k n = ∑ A : FixedDetMatrices.reps n, single (mk A.val) 1 := by
  classical
  rw [upperTriangularSum, ← Finset.sum_image (s := Finset.univ) (f := fun x ↦ single x (1 : k))
    (g := fun A : FixedDetMatrices.reps n ↦ mk A.val)
    fun A _ B _ h ↦ Subtype.ext (mk_injOn_reps A.property B.property h)]
  congr 1
  ext x
  simp [mem_upperTriangularReps]

/-- $`T_0^{\infty} = 0`. -/
@[simp]
theorem upperTriangularSum_zero : upperTriangularSum k 0 = 0 := by
  simp [upperTriangularSum]

/-- For $`n \ne 0`, every $`\operatorname{SL}(2, \mathbb{Z})`-orbit sum of the coefficients of
$`T_n^{\infty}` is $`1`. -/
@[simp]
theorem mapDomain_coeff_upperTriangularSum_apply (hn : n ≠ 0)
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) (TraceFormulaMatrixModule n)) :
    (upperTriangularSum k n).coeff.mapDomain (Quotient.mk (MulAction.orbitRel SL(2, ℤ) _)) q =
      1 := by
  rw [← coeff_mapDomainLinearMap (R := k), upperTriangularSum]
  -- `ℳₙ^∞` meets every orbit exactly once
  exact coeff_mapDomainLinearMap_orbitRel_sum_single
    (fun x ↦ (exists_smul_mem_upperTriangularReps hn x).imp fun _ ↦ (Set.Finite.mem_toFinset _).2)
    (by simpa using fun _ hx _ ↦ smul_eq_self_of_mem_upperTriangularReps hx) 1 q

/-- For $`n \ne 0` and $`g \in \operatorname{PSL}(2, \mathbb{Z})`, every
$`\operatorname{SL}(2, \mathbb{Z})`-orbit sum of the coefficients of the right translate
$`T_n^{\infty} \cdot g` is $`1`. -/
@[simp]
theorem mapDomain_coeff_ofMulAction_op_upperTriangularSum_apply (hn : n ≠ 0) (g : PSL(2, ℤ))
    (q : MulAction.orbitRel.Quotient SL(2, ℤ) (TraceFormulaMatrixModule n)) :
    (ofMulAction k PSL(2, ℤ)ᵐᵒᵖ _ (.op g) (upperTriangularSum k n)).coeff.mapDomain
      (Quotient.mk (MulAction.orbitRel SL(2, ℤ) _)) q = 1 := by
  -- right multiplication by `g` commutes with the left action, so permutes the orbits via `e`
  let e := MulAction.orbitRelQuotientCongr (.refl SL(2, ℤ))
    (MulAction.toPerm (MulOpposite.op g) : Equiv.Perm (TraceFormulaMatrixModule n))
    fun γ x ↦ by simpa using (smul_comm γ (MulOpposite.op g) x).symm
  have he : mapDomainLinearMap k k (Quotient.mk (MulAction.orbitRel SL(2, ℤ) _)) ∘ₗ
      ofMulAction k PSL(2, ℤ)ᵐᵒᵖ _ (.op g) =
      mapDomainLinearMap k k e ∘ₗ mapDomainLinearMap k k (Quotient.mk _) := by
    ext x : 2
    simp [e]
  rw [← coeff_mapDomainLinearMap (R := k), ← LinearMap.comp_apply, he, LinearMap.comp_apply,
    coeff_mapDomainLinearMap, Finsupp.mapDomain_equiv_apply, coeff_mapDomainLinearMap,
    mapDomain_coeff_upperTriangularSum_apply hn]

open ModularGroup MulOpposite in
/-- For $`j \in \mathbb{Z}`, the $`\langle T\rangle`-orbit sums of the coefficients of the right
translate $`T_n^{\infty} \cdot T^j` are those of $`T_n^{\infty}`. -/
@[simp]
theorem mapDomainLinearMap_ofMulAction_op_T_zpow_upperTriangularSum (j : ℤ) :
    mapDomainLinearMap k k (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers T) _))
        (ofMulAction k PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) (op (T : PSL(2, ℤ)) ^ j)
          (upperTriangularSum k n)) =
      mapDomainLinearMap k k (Quotient.mk _) (upperTriangularSum k n) := by
  -- right multiplication by `T ^ i` keeps matrices upper-triangular, so for `x ∈ ℳₙ^∞` some
  -- `γ i x ∈ ⟨T⟩` moves `x • T ^ i` back into `ℳₙ^∞`
  have key (i : ℤ) (x) (hx : x ∈ upperTriangularReps n) :
      ∃ γ : Subgroup.zpowers T, γ • op (T : PSL(2, ℤ)) ^ i • x ∈ upperTriangularReps n := by
    obtain ⟨A, hA, rfl⟩ := mem_upperTriangularReps.1 hx
    rw [← op_zpow, ← QuotientGroup.mk_zpow, op_smul_mk]
    exact (exists_T_zpow_smul_mk_mem_upperTriangularReps (by rintro rfl; simp at hA)
      (by simp [coe_T_zpow, Matrix.mul_apply, hA.1])).imp'
        (fun m ↦ ⟨T ^ m, Subgroup.zpow_mem_zpowers T m⟩) fun _ ↦ id
  choose! γ hγ using key
  -- as `ℳₙ^∞` meets each orbit at most once, `φ i x = γ i x • x • T ^ i` permutes `ℳₙ^∞`, with
  -- inverse `φ (-i)`
  let φ (i : ℤ) (x : TraceFormulaMatrixModule n) := γ i x • op (T : PSL(2, ℤ)) ^ i • x
  have inv (i : ℤ) (x) (hx : x ∈ upperTriangularReps n) : φ (-i) (φ i x) = x := by
    have h := hγ (-i) _ (hγ i x hx)
    simp only [φ, ← smul_comm (γ i x), smul_smul, ← zpow_add, neg_add_cancel, zpow_zero,
      one_smul] at h ⊢
    exact smul_eq_self_of_mem_upperTriangularReps hx h
  simp only [upperTriangularSum, map_sum, ofMulAction_single, mapDomainLinearMap_single]
  exact Finset.sum_nbij' (φ j) (φ (-j)) (by simpa [φ] using hγ j) (by simpa [φ] using hγ (-j))
    (by simpa using inv j) (by simpa using inv (-j)) fun _ _ ↦ by simp [φ]

end Semiring

/-- *The right translates of $`T_n^{\infty}` have the same orbit sums.* For
$`g \in \operatorname{PSL}(2, \mathbb{Z})`, the element $`T_n^{\infty} (1 - g)` of
$`k[\mathcal{M}_n]` lies in the coinvariant kernel of the left action of
$`\operatorname{SL}(2, \mathbb{Z})`. -/
theorem one_sub_ofMulAction_op_upperTriangularSum_mem [CommRing k] (g : PSL(2, ℤ)) :
    (1 - ofMulAction k PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) (.op g)) (upperTriangularSum k n) ∈
      Coinvariants.ker (ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  -- `Tₙ^∞` and `Tₙ^∞ · g` have the same orbit sums, all equal to `1`
  simp only [coinvariantsKer_ofMulAction_eq_ker, LinearMap.sub_apply, one_apply_eq_self,
    LinearMap.sub_mem_ker_iff]
  ext q
  simp [hn]

open ModularGroup MulOpposite in
/-- *The right translates of $`T_n^{\infty}` by powers of {name}`T`.* For $`j \in \mathbb{Z}`, the
element $`T_n^{\infty} (1 - T^j)` of $`k[\mathcal{M}_n]` lies in $`(1 - T)\cdot k[\mathcal{M}_n]`,
the range of left multiplication by $`1 - T`. Popa–Zagier state the case $`j = 1`; their §3 uses
$`j = \pm1`. -/
theorem one_sub_ofMulAction_op_T_zpow_upperTriangularSum_mem_range [CommRing k] (j : ℤ) :
    (1 - ofMulAction k PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) (op (T : PSL(2, ℤ)) ^ j))
        (upperTriangularSum k n) ∈
      LinearMap.range (1 - ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) T) := by
  -- `(1 - T)·k[ℳₙ]` is cut out by the `⟨T⟩`-orbit sums, and `Tₙ^∞` and `Tₙ^∞ T ^ j` have the
  -- same `⟨T⟩`-orbit sums
  rw [← neg_sub (ofMulAction k SL(2, ℤ) _ T), LinearMap.range_neg, Module.End.one_eq_id,
    mem_range_ofMulAction_sub_id_iff]
  simp

end TauCeti.TraceFormulaMatrixModule
