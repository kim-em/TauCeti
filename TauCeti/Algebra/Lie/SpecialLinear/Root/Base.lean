/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.Lie.GeneralLinear.Radical
public import TauCeti.Algebra.Lie.SpecialLinear.Character
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.LinearAlgebra.RootSystem.ConsecutiveDifferenceBase
import scripts.DocRoles

set_option doc.verso true

/-!
# The roots and the standard base of
{forward_lean (ns := LieAlgebra.SpecialLinear)}`sl (Fin (r + 1))`

Let $`H` = {name}`TauCeti.specialLinearDiagonalCartan` applied to $`r` and $`K` be the trace-zero
diagonal matrices of $`L = \operatorname{sl}(\operatorname{Fin}(r + 1), K)` over a field $`K`, and
let $`\varepsilon_k` be the coordinate weights {name}`TauCeti.specialLinearEpsilon`. This file
computes the roots of $`L` relative to $`H` and, in characteristic zero, where $`L` has a
non-degenerate Killing form, equips its root system with the standard base. These are the data
$`(H, b)` over which the general highest-weight theory is stated, so that it can be evaluated on
{forward_lean (ns := LieAlgebra.SpecialLinear)}`sl (Fin (r + 1))`.

* The signed matrix units together with the simple coroots form a basis of $`H`-weight vectors
  ({name}`TauCeti.lie_specialLinearDiagonalCartan_specialLinearRootBasis`), so $`L` is
  triangularizable over $`H` over every field, with no algebraic closure assumed.
* The roots are the weights $`\varepsilon_i - \varepsilon_j` for $`i \ne j`
  ({forward}`TauCeti.specialLinearRoot`), with root vector the matrix unit $`E_{ij}`, and every
  nonzero weight is one of them. The coroot of $`\varepsilon_i - \varepsilon_j` is
  $`E_{ii} - E_{jj}`, the $`h` of the standard $`sl_2` triple {name}`TauCeti.isSl2Triple_single`.
* The simple roots $`\alpha_k = \varepsilon_k - \varepsilon_{k+1}`, $`k < r`, form a base
  {forward}`TauCeti.specialLinearPositiveBase` of the root system. Relative to it
  $`\varepsilon_i - \varepsilon_j` has height $`j - i`, so it is positive exactly when $`i < j`: the
  positive root vectors are the strictly upper triangular matrix units, and the simple coroots are
  the basis {name}`TauCeti.specialLinearDiagonalCartanBasis` of $`H`.

## Main definitions

* {forward}`TauCeti.specialLinearRoot`: the root $`\varepsilon_i - \varepsilon_j`, for $`i \ne j`,
  as a weight of $`L`.
* {forward}`TauCeti.specialLinearRootIndex`: the same root as an index of the root system.
* {forward}`TauCeti.specialLinearSimpleRootIndex`: the simple root
  $`\alpha_k = \varepsilon_k - \varepsilon_{k+1}`.
* {forward}`TauCeti.specialLinearPositiveBase`: the base of simple roots.

## Main results

* {forward}`TauCeti.exists_eq_specialLinearRoot`: every nonzero weight of $`L` is a root
  $`\varepsilon_i - \varepsilon_j`.
* {forward}`TauCeti.coe_coroot_specialLinearRoot`: the coroot of $`\varepsilon_i - \varepsilon_j` is
  $`E_{ii} - E_{jj}`.
* {forward}`TauCeti.mem_specialLinearPositiveBase_support_iff`: the simple roots are the
  $`\alpha_k`.
* {forward}`TauCeti.height_specialLinearRootIndex`: the root $`\varepsilon_i - \varepsilon_j` has
  height $`j - i`.
* {forward}`TauCeti.isPos_specialLinearRootIndex_iff`: the root $`\varepsilon_i - \varepsilon_j` is
  positive iff $`i < j`.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §8.1 and §10.1.
* W. Fulton and J. Harris, _Representation Theory: A First Course_, GTM 129, §15.1.
-/

public section

open LieAlgebra LieModule Module LieAlgebra.SpecialLinear

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The roots -/

section Field

variable {r : ℕ} {K : Type*} [Field K]

variable (r K) in
/-- *The root $`\varepsilon_i - \varepsilon_j`* of {lean}`sl (Fin (r + 1)) K`, for $`i \ne j`, as a
weight of the diagonal Cartan subalgebra. Its root space contains the matrix unit $`E_{ij}`
({forward}`TauCeti.single_mem_rootSpace_specialLinearRoot`). -/
def specialLinearRoot (i j : Fin (r + 1)) (hij : i ≠ j) :
    Weight K (specialLinearDiagonalCartan r K) (sl (Fin (r + 1)) K) where
  toFun := specialLinearEpsilon r K i - specialLinearEpsilon r K j
  genWeightSpace_ne_bot' := (genWeightSpace_specialLinear_ne_bot_iff _).mpr
    ⟨.inr ⟨(i, j), hij⟩, by
      rw [specialLinearRootBasisWeight_inr]
      exact funext (LinearMap.sub_apply _ _)⟩

/-- The root $`\varepsilon_i - \varepsilon_j` evaluates as the difference of two diagonal entries.
-/
@[simp]
theorem specialLinearRoot_apply {i j : Fin (r + 1)} (hij : i ≠ j)
    (h : specialLinearDiagonalCartan r K) :
    specialLinearRoot r K i j hij h = specialLinearEpsilon r K i h - specialLinearEpsilon r K j h :=
  (rfl)

/-- The matrix unit $`E_{ij}` is a root vector for the root $`\varepsilon_i - \varepsilon_j`. -/
theorem single_mem_rootSpace_specialLinearRoot {i j : Fin (r + 1)} (hij : i ≠ j) (c : K) :
    single i j hij c ∈
      rootSpace (specialLinearDiagonalCartan r K) (specialLinearRoot r K i j hij) :=
  weightSpace_le_genWeightSpace _ _ ((mem_weightSpace _ _).mpr fun h =>
    lie_specialLinearDiagonalCartan_single h hij c)

/-- The root $`\varepsilon_i - \varepsilon_j` as a linear form on the diagonal Cartan subalgebra. -/
@[simp]
theorem toLinear_specialLinearRoot {i j : Fin (r + 1)} (hij : i ≠ j) :
    (specialLinearRoot r K i j hij).toLinear =
      specialLinearEpsilon r K i - specialLinearEpsilon r K j :=
  LinearMap.ext fun _ => by simp

/-- The weight $`\varepsilon_i - \varepsilon_j` is a root: it is nonzero, as it takes the value $`2`
on $`E_{ii} - E_{jj}`. -/
theorem specialLinearRoot_isNonZero [NeZero (2 : K)] {i j : Fin (r + 1)} (hij : i ≠ j) :
    (specialLinearRoot r K i j hij).IsNonZero := fun h => two_ne_zero (α := K) <| by
  have h2 := congrFun h ⟨_, singleSubSingle_mem_specialLinearDiagonalCartan i j 1⟩
  simp [val_singleSubSingle, hij, hij.symm] at h2
  linear_combination h2

/-- *Every nonzero weight of {lean}`sl (Fin (r + 1)) K` is a root $`\varepsilon_i - \varepsilon_j`.*
-/
theorem exists_eq_specialLinearRoot
    {χ : Weight K (specialLinearDiagonalCartan r K) (sl (Fin (r + 1)) K)} (hχ : χ.IsNonZero) :
    ∃ i j, ∃ hij : i ≠ j, χ = specialLinearRoot r K i j hij := by
  obtain ⟨p | ⟨⟨i, j⟩, hij⟩, hp⟩ :=
    (genWeightSpace_specialLinear_ne_bot_iff χ).mp χ.genWeightSpace_ne_bot
  · exact absurd (funext fun h => by simpa using (congrFun hp h).symm) hχ
  · refine ⟨i, j, hij, Weight.ext fun h => ?_⟩
    rw [← congrFun hp h, specialLinearRootBasisWeight_inr, specialLinearRoot_apply,
      LinearMap.sub_apply]

variable [CharZero K]

/-- The negative of the root $`\varepsilon_i - \varepsilon_j` is the root
$`\varepsilon_j - \varepsilon_i`. -/
@[simp]
theorem neg_specialLinearRoot {i j : Fin (r + 1)} (hij : i ≠ j) :
    -specialLinearRoot r K i j hij = specialLinearRoot r K j i hij.symm :=
  Weight.ext fun h => by simp

/-- *The coroot of $`\varepsilon_i - \varepsilon_j` is $`E_{ii} - E_{jj}`*, the $`h` of the standard
$`sl_2` triple $`(E_{ii} - E_{jj}, E_{ij}, E_{ji})`. -/
@[simp]
theorem coe_coroot_specialLinearRoot {i j : Fin (r + 1)} (hij : i ≠ j) :
    ((IsKilling.coroot (specialLinearRoot r K i j hij) : specialLinearDiagonalCartan r K) :
      sl (Fin (r + 1)) K) = singleSubSingle i j 1 :=
  ((isSl2Triple_single (R := K) hij).h_eq_coroot (specialLinearRoot_isNonZero hij)
    (single_mem_rootSpace_specialLinearRoot hij 1)
    (by
      rw [← Weight.coe_neg, neg_specialLinearRoot]
      exact single_mem_rootSpace_specialLinearRoot hij.symm 1)).symm

/-- The roots $`\varepsilon_i - \varepsilon_j` and $`\varepsilon_k - \varepsilon_l` coincide exactly
when $`i = k` and $`j = l`: their coroots $`E_{ii} - E_{jj}` and $`E_{kk} - E_{ll}` must agree. -/
@[simp]
theorem specialLinearRoot_inj {i j k l : Fin (r + 1)} (hij : i ≠ j) (hkl : k ≠ l) :
    specialLinearRoot r K i j hij = specialLinearRoot r K k l hkl ↔ i = k ∧ j = l := by
  refine ⟨fun h => ?_, fun ⟨hik, hjl⟩ => by subst hik hjl; rfl⟩
  have hc := congrArg (fun α => ((IsKilling.coroot α : specialLinearDiagonalCartan r K) :
    sl (Fin (r + 1)) K)) h
  simp only [coe_coroot_specialLinearRoot] at hc
  have hii := congrArg (fun X : sl (Fin (r + 1)) K => (X : Matrix _ _ K) i i) hc
  have hjj := congrArg (fun X : sl (Fin (r + 1)) K => (X : Matrix _ _ K) j j) hc
  simp [val_singleSubSingle, Matrix.single_apply, hij, hij.symm] at hii hjj
  by_cases hki : k = i
  · by_cases hlj : l = j
    · exact ⟨hki.symm, hlj.symm⟩
    · simp [hki, hij, hlj] at hjj
  · by_cases hli : l = i
    · simp [hki, hli] at hii
      norm_num at hii
    · simp [hki, hli] at hii

variable (r K) in
/-- The root $`\varepsilon_i - \varepsilon_j`, for $`i \ne j`, as an index of the root system of
{lean}`sl (Fin (r + 1)) K`. -/
def specialLinearRootIndex (i j : Fin (r + 1)) (hij : i ≠ j) :
    (specialLinearDiagonalCartan r K).root :=
  ⟨specialLinearRoot r K i j hij, by
    simpa [LieSubalgebra.root] using specialLinearRoot_isNonZero hij⟩

/-- The weight underlying {name}`TauCeti.specialLinearRootIndex` is the root
$`\varepsilon_i - \varepsilon_j`. -/
@[simp]
theorem coe_specialLinearRootIndex {i j : Fin (r + 1)} (hij : i ≠ j) :
    (specialLinearRootIndex r K i j hij :
      Weight K (specialLinearDiagonalCartan r K) (sl (Fin (r + 1)) K)) =
      specialLinearRoot r K i j hij :=
  (rfl)

/-- The roots $`\varepsilon_i - \varepsilon_j` and $`\varepsilon_k - \varepsilon_l` are the same
index exactly when $`i = k` and $`j = l`. -/
@[simp]
theorem specialLinearRootIndex_inj {i j k l : Fin (r + 1)} (hij : i ≠ j) (hkl : k ≠ l) :
    specialLinearRootIndex r K i j hij = specialLinearRootIndex r K k l hkl ↔ i = k ∧ j = l := by
  rw [Subtype.ext_iff, coe_specialLinearRootIndex, coe_specialLinearRootIndex,
    specialLinearRoot_inj]

/-- The root $`\varepsilon_i - \varepsilon_j` of the root system, as a linear form on the diagonal
Cartan subalgebra. -/
theorem rootSystem_root_specialLinearRootIndex {i j : Fin (r + 1)} (hij : i ≠ j) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
        (specialLinearRootIndex r K i j hij) =
      specialLinearEpsilon r K i - specialLinearEpsilon r K j := by
  rw [IsKilling.rootSystem_root_apply, coe_specialLinearRootIndex, toLinear_specialLinearRoot]

/-- Every index of the root system of {lean}`sl (Fin (r + 1)) K` is a root
$`\varepsilon_i - \varepsilon_j`. -/
theorem exists_eq_specialLinearRootIndex (α : (specialLinearDiagonalCartan r K).root) :
    ∃ i j, ∃ hij : i ≠ j, α = specialLinearRootIndex r K i j hij := by
  obtain ⟨i, j, hij, h⟩ := exists_eq_specialLinearRoot (LieSubalgebra.isNonZero_coe_root α)
  exact ⟨i, j, hij, Subtype.ext h⟩

/-- The reflection of $`\varepsilon_i - \varepsilon_j` in itself is
$`\varepsilon_j - \varepsilon_i`. -/
theorem reflectionPerm_specialLinearRootIndex_self {i j : Fin (r + 1)} (hij : i ≠ j) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).reflectionPerm
        (specialLinearRootIndex r K i j hij) (specialLinearRootIndex r K i j hij) =
      specialLinearRootIndex r K j i hij.symm :=
  (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root.injective <| by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
      rootSystem_root_specialLinearRootIndex, rootSystem_root_specialLinearRootIndex, neg_sub]

/-! ### The standard base -/

variable (r K) in
/-- The simple root $`\alpha_k = \varepsilon_k - \varepsilon_{k+1}` of {lean}`sl (Fin (r + 1)) K`,
for $`k < r`. -/
def specialLinearSimpleRootIndex (k : Fin r) : (specialLinearDiagonalCartan r K).root :=
  specialLinearRootIndex r K k.castSucc k.succ Fin.castSucc_lt_succ.ne

/-- The simple root $`\alpha_k` is the root $`\varepsilon_k - \varepsilon_{k+1}`. -/
@[simp]
theorem specialLinearSimpleRootIndex_def (k : Fin r) :
    specialLinearSimpleRootIndex r K k =
      specialLinearRootIndex r K k.castSucc k.succ Fin.castSucc_lt_succ.ne :=
  (rfl)

/-- The coroot of the simple root $`\alpha_k` is the simple coroot $`h_k = E_{kk} - E_{k+1,k+1}`,
the {lean}`k`-th vector of {name}`TauCeti.specialLinearDiagonalCartanBasis`. -/
theorem rootSystem_coroot_specialLinearSimpleRootIndex (k : Fin r) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).coroot
        (specialLinearSimpleRootIndex r K k) =
      specialLinearDiagonalCartanBasis r K k :=
  Subtype.ext <| by
    rw [IsKilling.rootSystem_coroot_apply, specialLinearSimpleRootIndex_def,
      coe_specialLinearRootIndex, coe_coroot_specialLinearRoot,
      specialLinearDiagonalCartanBasis_apply]

/-- Distinct indices give distinct simple roots. -/
theorem specialLinearSimpleRootIndex_injective :
    Function.Injective (specialLinearSimpleRootIndex r K) := fun k l hkl => by
  have h := congrArg (fun α => (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).coroot α)
    hkl
  simpa only [rootSystem_coroot_specialLinearSimpleRootIndex,
    (specialLinearDiagonalCartanBasis r K).injective.eq_iff] using h

/-- Every root is a sum of simple roots or the negative of one. -/
private theorem root_mem_or_neg_mem_closure (α : (specialLinearDiagonalCartan r K).root) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root α ∈
        AddSubmonoid.closure ((IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root ''
          Set.range (specialLinearSimpleRootIndex r K)) ∨
      -(IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root α ∈
        AddSubmonoid.closure ((IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root ''
          Set.range (specialLinearSimpleRootIndex r K)) :=
  RootPairing.root_mem_or_neg_mem_closure_of_forall_exists_eq_sub (specialLinearEpsilon r K)
    (fun k => by rw [specialLinearSimpleRootIndex_def, rootSystem_root_specialLinearRootIndex])
    (fun β => by
      obtain ⟨i, j, hij, rfl⟩ := exists_eq_specialLinearRootIndex β
      exact ⟨i, j, rootSystem_root_specialLinearRootIndex hij⟩) α

variable (r K) in
/-- *The standard base of {lean}`sl (Fin (r + 1)) K`*: the simple roots
$`\alpha_k = \varepsilon_k - \varepsilon_{k+1}`, $`k < r`, whose root vectors are the matrix units
$`E_{k,k+1}` just above the diagonal. -/
noncomputable def specialLinearPositiveBase :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).Base :=
  RootPairing.Base.mk' _ (Set.range (specialLinearSimpleRootIndex r K))
    (RootPairing.linearIndepOn_root_range_of_root_mem_or_neg_mem_closure
      specialLinearSimpleRootIndex_injective root_mem_or_neg_mem_closure <| by
        rw [Subspace.dual_finrank_eq, finrank_eq_card_basis (specialLinearDiagonalCartanBasis r K),
          Fintype.card_fin])
    root_mem_or_neg_mem_closure

/-- The simple roots of the standard base are the $`\alpha_k = \varepsilon_k - \varepsilon_{k+1}`.
-/
@[simp]
theorem mem_specialLinearPositiveBase_support_iff {α : (specialLinearDiagonalCartan r K).root} :
    α ∈ (specialLinearPositiveBase r K).support ↔ ∃ k, specialLinearSimpleRootIndex r K k = α := by
  simp [specialLinearPositiveBase, RootPairing.Base.mk']

/-- Each $`\alpha_k` is a simple root of the standard base. -/
theorem specialLinearSimpleRootIndex_mem_support (k : Fin r) :
    specialLinearSimpleRootIndex r K k ∈ (specialLinearPositiveBase r K).support :=
  mem_specialLinearPositiveBase_support_iff.mpr ⟨k, rfl⟩

/-- For $`i < j`, the root $`\varepsilon_i - \varepsilon_j` has height $`j - i`. -/
private theorem height_specialLinearRootIndex_of_lt {i j : Fin (r + 1)} (hij : i < j) :
    (specialLinearPositiveBase r K).height (specialLinearRootIndex r K i j hij.ne) = j - i := by
  obtain ⟨n, hn⟩ : ∃ n, (j : ℕ) = i + (n + 1) := ⟨j - i - 1, by omega⟩
  induction n generalizing j with
  | zero =>
    have hk : (i : ℕ) < r := by omega
    have hi : (⟨i, hk⟩ : Fin r).castSucc = i := rfl
    have hj : (⟨i, hk⟩ : Fin r).succ = j := Fin.ext (by simp; omega)
    obtain rfl := hj
    have h := RootPairing.Base.height_one_of_mem_support
      (specialLinearSimpleRootIndex_mem_support (K := K) ⟨i, hk⟩)
    rw [specialLinearSimpleRootIndex_def] at h
    simp only [hi] at h
    rw [h]
    simp
  | succ n ih =>
    have hk : (i : ℕ) + (n + 1) < r := by omega
    have hm : i < ⟨i + (n + 1), by omega⟩ := Fin.mk_lt_mk.mpr (by simp)
    have hj : (⟨i + (n + 1), hk⟩ : Fin r).succ = j := Fin.ext (by simp; omega)
    have hroot : (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
          (specialLinearRootIndex r K i j hij.ne) =
        (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
            (specialLinearRootIndex r K i _ hm.ne) +
          (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
            (specialLinearSimpleRootIndex r K ⟨i + (n + 1), hk⟩) := by
      rw [specialLinearSimpleRootIndex_def, rootSystem_root_specialLinearRootIndex,
        rootSystem_root_specialLinearRootIndex, rootSystem_root_specialLinearRootIndex, hj]
      have hc : (⟨i + (n + 1), hk⟩ : Fin r).castSucc = ⟨i + (n + 1), by omega⟩ := rfl
      rw [hc]
      abel
    rw [RootPairing.Base.height_add _ hroot, ih hm rfl,
      RootPairing.Base.height_one_of_mem_support (specialLinearSimpleRootIndex_mem_support _)]
    dsimp only
    omega

/-- *The height of the root $`\varepsilon_i - \varepsilon_j`* relative to the standard base is
$`j - i`. -/
@[simp]
theorem height_specialLinearRootIndex {i j : Fin (r + 1)} (hij : i ≠ j) :
    (specialLinearPositiveBase r K).height (specialLinearRootIndex r K i j hij) =
      (j : ℤ) - i := by
  rcases hij.lt_or_gt with h | h
  · exact height_specialLinearRootIndex_of_lt h
  · have := (specialLinearPositiveBase r K).height_reflectionPerm_self
      (specialLinearRootIndex r K j i h.ne)
    rw [RootPairing.indexNeg_neg, reflectionPerm_specialLinearRootIndex_self,
      height_specialLinearRootIndex_of_lt h] at this
    rw [this]
    ring

/-- *The root $`\varepsilon_i - \varepsilon_j` is positive exactly when $`i < j`*: the positive root
vectors are the strictly upper triangular matrix units. -/
@[simp]
theorem isPos_specialLinearRootIndex_iff {i j : Fin (r + 1)} (hij : i ≠ j) :
    (specialLinearPositiveBase r K).IsPos (specialLinearRootIndex r K i j hij) ↔ i < j := by
  rw [RootPairing.Base.isPos_iff, height_specialLinearRootIndex, sub_pos, Nat.cast_lt,
    Fin.val_fin_lt]

end Field

end TauCeti
