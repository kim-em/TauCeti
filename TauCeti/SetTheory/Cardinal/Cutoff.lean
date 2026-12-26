/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Ordinal.FixedPoint
public import TauCeti.SetTheory.Cardinal.Beth
import scripts.DocRoles

set_option doc.verso true

/-!
# Cutoff cardinals

Sites of perfectoid spaces, such as the pro-étale and v-sites underlying diamonds, are not small.
They are made small by bounding the size of the spaces involved by a cardinal $`\kappa`, and this
bound must survive the constructions performed on the site: power sets, countable unions, and limits
of fewer than $`\kappa` stages of uniformly bounded size. Scholze isolates the cardinals for which
this works (\[ECD\] Lemma 4.1): a _cutoff cardinal_ is an uncountable strong limit cardinal
$`\kappa` of uncountable cofinality such that for every $`c < \kappa` there is a strong limit
cardinal $`\mu < \kappa` of cofinality larger than $`c`. The last clause supplies, between any
cardinal below $`\kappa` and $`\kappa`, a strong limit whose cofinality exceeds any prescribed size
below $`\kappa`; this bounds limits of diagrams with fewer than $`\kappa` arrows.

The cutoff cardinals form a cofinal class: above every cardinal there is one
({forward}`Cardinal.exists_isCutoff_gt`). They exist in ZFC, with no large-cardinal axiom: every
fixed point $`\kappa = \beth_\kappa` of the beth function of uncountable cofinality is a cutoff
cardinal ({forward}`Cardinal.isCutoff_of_beth_ord_eq`), and such fixed points occur above every
cardinal.

## Main definitions

* {forward_lean}`Cardinal.IsCutoff κ`: $`\kappa` is a cutoff cardinal.

## Main results

* {forward}`Cardinal.IsStrongPrelimit.prod_lt_of_le`: a product of fewer than $`\kappa` factors
  uniformly bounded by a cardinal below $`\kappa` is below the strong prelimit cardinal $`\kappa`.
* {forward}`Cardinal.IsCutoff.aleph0_lt`: a cutoff cardinal is uncountable.
* {forward}`Cardinal.IsCutoff.iSup_lt_of_countable`: the supremum of countably many cardinals below
  a cutoff cardinal is below it.
* {forward}`Cardinal.IsCutoff.exists_isStrongLimit_mem_Ico`: between any $`a < \kappa` and a cutoff
  cardinal $`\kappa` there is a strong limit cardinal whose cofinality exceeds any given
  $`c < \kappa`.
* {forward}`Cardinal.isCutoff_of_beth_ord_eq`: a beth fixed point of uncountable cofinality is a
  cutoff cardinal.
* {forward}`Cardinal.exists_isCutoff_gt`: above every cardinal there is a cutoff cardinal.
* {forward}`Cardinal.not_isCutoff_aleph0`, {forward}`Cardinal.not_isCutoff_beth_omega0`:
  {forward_lean}`ℵ₀` and $`\beth_\omega` are strong limit cardinals that are not cutoff cardinals.

## References

* \[ECD\] P. Scholze, _Étale cohomology of diamonds_, arXiv:1709.07343, §4, Lemma 4.1 and the
  discussion following it.
-/

public section

universe u

open Ordinal Order

namespace Cardinal

/-- A product of fewer than {lean}`κ` factors, all bounded by a single cardinal $`a < \kappa`, is
below the strong prelimit cardinal {lean}`κ`. This gives the product bound used for cutoff cardinals
in \[ECD\] §4, in the discussion following Lemma 4.1. -/
theorem IsStrongPrelimit.prod_lt_of_le {κ a : Cardinal.{u}} (hκ : IsStrongPrelimit κ)
    {ι : Type u} {f : ι → Cardinal.{u}} (hι : Cardinal.mk ι < κ) (ha : a < κ)
    (hf : ∀ i, f i ≤ a) : prod f < κ := by
  have hpos : 0 < κ := zero_le.trans_lt ha
  have hlim : IsStrongLimit κ := ⟨hpos.ne', hκ⟩
  have hmul : a * Cardinal.mk ι < κ := mul_lt_of_lt hlim.aleph0_le ha hι
  calc
    prod f ≤ prod (fun _ : ι ↦ a) := prod_le_prod _ _ hf
    _ = a ^ Cardinal.mk ι := prod_const' ι a
    _ ≤ (2 ^ a) ^ Cardinal.mk ι := power_le_power_right (cantor a).le
    _ = 2 ^ (a * Cardinal.mk ι) := power_mul.symm
    _ < κ := hκ hmul

/-- A _cutoff cardinal_ (\[ECD\] Lemma 4.1): a strong limit cardinal {lean}`κ` of uncountable
cofinality such that below {lean}`κ` there are strong limit cardinals of arbitrarily large
cofinality: for every $`c < \kappa` there is a strong limit cardinal $`\mu < \kappa` whose
cofinality exceeds $`c`.

Uncountable cofinality says that a countable family of cardinals below {lean}`κ` has its supremum
below {lean}`κ` ({forward}`Cardinal.IsCutoff.iSup_lt_of_countable`). The uncountability of {lean}`κ`
itself, which \[ECD\] lists as a separate clause, follows ({forward}`Cardinal.IsCutoff.aleph0_lt`).
-/
@[mk_iff]
structure IsCutoff (κ : Cardinal.{u}) : Prop where
  /-- A cutoff cardinal is a strong limit cardinal. -/
  isStrongLimit : IsStrongLimit κ
  /-- A cutoff cardinal has uncountable cofinality. -/
  aleph0_lt_cof_ord : ℵ₀ < κ.ord.cof
  /-- Below a cutoff cardinal there are strong limit cardinals of arbitrarily large cofinality. -/
  exists_isStrongLimit_lt_cof : ∀ c < κ, ∃ μ < κ, IsStrongLimit μ ∧ c < μ.ord.cof

namespace IsCutoff

variable {κ : Cardinal.{u}}

/-- A cutoff cardinal is uncountable. -/
theorem aleph0_lt (h : IsCutoff κ) : ℵ₀ < κ :=
  h.aleph0_lt_cof_ord.trans_le (cof_ord_le κ)

/-- The supremum of a countable family of cardinals below a cutoff cardinal is below it. -/
theorem iSup_lt_of_countable (h : IsCutoff κ) {ι : Type*} [Countable ι] {f : ι → Cardinal.{u}}
    (hf : ∀ i, f i < κ) : ⨆ i, f i < κ := by
  refine lift_iSup_lt_of_lt_cof_ord ?_ hf
  rw [← lift_ord, ← lift_cof]
  exact (lift_le_aleph0.2 mk_le_aleph0).trans_lt (aleph0_lt_lift.2 h.aleph0_lt_cof_ord)

/-- Between any cardinal $`a < \kappa` and a cutoff cardinal {lean}`κ` there is a strong limit
cardinal whose cofinality exceeds any given $`c < \kappa`. -/
theorem exists_isStrongLimit_mem_Ico (h : IsCutoff κ) {a c : Cardinal.{u}} (ha : a < κ)
    (hc : c < κ) : ∃ μ ∈ Set.Ico a κ, IsStrongLimit μ ∧ c < μ.ord.cof := by
  obtain ⟨μ, hμκ, hμ, hcof⟩ := h.exists_isStrongLimit_lt_cof (max a c) (max_lt ha hc)
  exact ⟨μ, ⟨((le_max_left a c).trans hcof.le).trans (cof_ord_le μ), hμκ⟩, hμ,
    (le_max_right a c).trans_lt hcof⟩

end IsCutoff

/-- $`0` is not a cutoff cardinal. -/
@[simp]
theorem not_isCutoff_zero : ¬ IsCutoff 0 :=
  fun h ↦ h.isStrongLimit.ne_zero rfl

/-- {lean}`ℵ₀` is a strong limit cardinal but not a cutoff cardinal, since it is countable. -/
@[simp]
theorem not_isCutoff_aleph0 : ¬ IsCutoff ℵ₀ :=
  fun h ↦ h.aleph0_lt.false

/-- $`\beth_\omega` is an uncountable strong limit cardinal but not a cutoff cardinal, since its
cofinality is countable. -/
theorem not_isCutoff_beth_omega0 : ¬ IsCutoff (ℶ_ ω) := by
  intro h
  have := h.aleph0_lt_cof_ord
  rw [cof_ord_beth isSuccLimit_omega0, cof_omega0] at this
  exact this.false

/-- *Beth fixed points of uncountable cofinality are cutoff cardinals.* If $`\kappa = \beth_\kappa`,
where {lean}`κ` indexes the beth function through its initial ordinal, and {lean}`κ` has uncountable
cofinality, then {lean}`κ` is a cutoff cardinal. -/
theorem isCutoff_of_beth_ord_eq {κ : Cardinal.{u}} (hκ : ℶ_ κ.ord = κ) (hcof : ℵ₀ < κ.ord.cof) :
    IsCutoff κ := by
  have hlim : IsSuccLimit κ.ord := isSuccLimit_ord (hκ ▸ aleph0_le_beth _)
  have hstrong : IsStrongLimit κ := hκ ▸ isStrongLimit_beth.2 hlim.isSuccPrelimit
  refine ⟨hstrong, hcof, fun c hc ↦ ?_⟩
  -- The strong limit `ℶ_ ν.ord` for the regular cardinal `ν = succ (max c ℵ₀)` has cofinality
  -- `ν > c`, and it lies below `κ = ℶ_ κ.ord` because `ν < κ`.
  have hreg : (succ (max c ℵ₀)).IsRegular := isRegular_succ (le_max_right c ℵ₀)
  have hν : succ (max c ℵ₀) < κ :=
    hstrong.isSuccLimit.succ_lt (max_lt hc (hcof.trans_le (cof_ord_le κ)))
  refine ⟨ℶ_ (succ (max c ℵ₀)).ord, ?_, isStrongLimit_beth_ord hreg.aleph0_le, ?_⟩
  · conv_rhs => rw [← hκ]
    exact beth_strictMono (ord_strictMono hν)
  · rw [hreg.cof_ord_beth_ord]
    exact (le_max_left c ℵ₀).trans_lt (lt_succ _)

/-- *Cutoff cardinals are cofinal* (\[ECD\] Lemma 4.1): above every cardinal there is a cutoff
cardinal. -/
theorem exists_isCutoff_gt (c : Cardinal.{u}) : ∃ κ, c < κ ∧ IsCutoff κ := by
  -- Take the fixed point of `o ↦ (ℶ_ o).ord` enumerated at the initial ordinal `a` of the
  -- regular cardinal `succ (max c ℵ₀)`; it lies above `a` and has the cofinality of `a`.
  have hreg : (succ (max c ℵ₀)).IsRegular := isRegular_succ (le_max_right c ℵ₀)
  have ha : IsSuccLimit (succ (max c ℵ₀)).ord := isSuccLimit_ord hreg.aleph0_le
  set δ := deriv (fun o ↦ (ℶ_ o).ord) (succ (max c ℵ₀)).ord
  have hfix : (ℶ_ δ).ord = δ := deriv_fp isNormal_ord_beth _
  refine ⟨ℶ_ δ, ?_, isCutoff_of_beth_ord_eq (by rw [hfix]) ?_⟩
  · rw [← ord_lt_ord, hfix]
    exact (ord_strictMono ((le_max_left c ℵ₀).trans_lt (lt_succ _))).trans_le
      (isNormal_deriv _).strictMono.le_apply
  · rw [hfix, cof_map_of_isNormal (isNormal_deriv _) ha, hreg.cof_ord]
    exact (le_max_right c ℵ₀).trans_lt (lt_succ _)

end Cardinal
