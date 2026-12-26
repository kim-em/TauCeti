/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Ramification.Idx
public import TauCeti.Algebra.Order.Group.InitialIndex
public import Mathlib.Algebra.Group.Subgroup.Order
import TauCeti.RingTheory.Valuation.ValueGroupTransport
import scripts.DocRoles

set_option doc.verso true

/-!
# The initial index of a valuation on an algebra

Let $`w` be a valuation on a $`K`-algebra $`L`, with value group $`\Gamma_L` and with
$`\Gamma_K \le \Gamma_L` the value group of its restriction to $`K`. The _initial index_
$`\varepsilon(\Gamma_L | \Gamma_K)` of $`w` is the initial index ({name}`Subgroup.initialIndex`) of
$`\Gamma_K` in $`\Gamma_L`: in additive notation, the number of $`\gamma \in \Gamma_L` with
$`0 \le \gamma < \alpha` for every positive $`\alpha \in \Gamma_K`. This file specialises the theory
of {module}`TauCeti.Algebra.Order.Group.InitialIndex` to valuations, comparing $`\varepsilon` with
the ramification index $`e = [\Gamma_L : \Gamma_K]` ({name}`Valuation.ramificationIdx`).

The two indices differ in general: for $`\Gamma_K = \mathbb{Z} \times_{\mathrm{lex}} \mathbb{Z}` and
$`\Gamma_L = \tfrac{1}{2}\mathbb{Z} \times_{\mathrm{lex}} \mathbb{Z}`, $`e = 2` and
$`\varepsilon = 1`. For a finite extension of valued fields with valuation rings $`V \subseteq W`,
it is the initial index, not the ramification index, that Cutkosky and Novacoski identify with the
length of $`W / \mathfrak{m}_V W`.

## Main definitions

* {forward}`Valuation.initialIndex`: the initial index $`\varepsilon(\Gamma_L | \Gamma_K)`, $`0`
  when infinite.

## Main results

* {forward}`Valuation.initialIndex_pos` and {forward}`Valuation.initialIndex_le_ramificationIdx`:
  $`1 \le \varepsilon \le e` when $`e` is finite.
* {forward}`Valuation.initialIndex_eq_ramificationIdx_iff`: when $`e` is finite, $`\varepsilon = e`
  exactly when every class of $`\Gamma_L / \Gamma_K` contains an initial value.
* {forward}`Valuation.initialIndex_eq_ramificationIdx_iff_exists_finset`: when $`e` is finite,
  $`\varepsilon = e` exactly when the values $`\le 1` of $`w` are covered by finitely many
  translates $`\gamma_i \cdot (\Gamma_K)_{\le 1}` with $`\gamma_i \le 1`.
* {forward}`Valuation.initialIndex_eq_one_of_denselyOrdered`: if $`\Gamma_K` is densely ordered (it
  has no largest element below $`1`) and $`\Gamma_L / \Gamma_K` is torsion, then $`\varepsilon = 1`.
* {forward}`Valuation.initialIndex_eq_ramificationIdx_of_isCyclic`: if $`\Gamma_K` is cyclic (for
  instance discrete of rank one) and $`\Gamma_L / \Gamma_K` is torsion, then $`\varepsilon = e`.

## References

* S. D. Cutkosky and J. Novacoski, *Essentially finite generation of valuation rings in terms of
  classical invariants*, Math. Nachr. 294 (2021), §1 and Proposition 3.3.
* O. Endler, _Valuation theory_, Springer, 1972, §18.
-/

public section

namespace Valuation

variable {K L Γ : Type*} [CommRing K] [Ring L] [Algebra K L] [LinearOrderedCommMonoidWithZero Γ]
  (w : Valuation L Γ)

variable (K) in
/-- The *initial index* $`\varepsilon(\Gamma_L | \Gamma_K)` of a valuation {lean}`w` on a
{lean}`K`-algebra {lean}`L`: the initial index ({name}`Subgroup.initialIndex`) of the value group
$`\Gamma_K` of the restriction of {lean}`w` to {lean}`K` inside the value group $`\Gamma_L` of
{lean}`w`. It counts the values $`\gamma \le 1` of {lean}`w` with $`\alpha < \gamma` for every value
$`\alpha < 1` of {lean}`K`, and is $`0` when there are infinitely many. -/
noncomputable def initialIndex : ℕ :=
  (((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup).initialIndex

/-- The defining formula of {name}`Valuation.initialIndex`. -/
theorem initialIndex_def :
    w.initialIndex K =
      (((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup).initialIndex :=
  (rfl)

section FiniteRelIndex

variable [((w.comap (algebraMap K L)).valueGroup).IsFiniteRelIndex w.valueGroup]

variable (K) in
/-- *The initial index is positive* when $`[\Gamma_L : \Gamma_K]` is finite:
$`1 \le \varepsilon(\Gamma_L | \Gamma_K)`. -/
theorem initialIndex_pos : 0 < w.initialIndex K :=
  Subgroup.initialIndex_pos _

variable (K) in
/-- *The initial index is at most the ramification index*:
$`\varepsilon(\Gamma_L | \Gamma_K) \le [\Gamma_L : \Gamma_K]` when the latter is finite. -/
theorem initialIndex_le_ramificationIdx : w.initialIndex K ≤ w.ramificationIdx K := by
  rw [initialIndex_def, ramificationIdx_def, Subgroup.relIndex]
  exact Subgroup.initialIndex_le_index _

/-- *When the initial index is the ramification index* (Cutkosky–Novacoski, Proposition 3.3). If
$`[\Gamma_L : \Gamma_K]` is finite, then $`\varepsilon(\Gamma_L | \Gamma_K) = [\Gamma_L : \Gamma_K]`
exactly when every class of $`\Gamma_L / \Gamma_K` contains an initial value. -/
theorem initialIndex_eq_ramificationIdx_iff :
    w.initialIndex K = w.ramificationIdx K ↔ ∀ g : w.valueGroup,
      ∃ γ ∈ (((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup).initialValues,
        (QuotientGroup.mk γ : w.valueGroup ⧸
          ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) =
            QuotientGroup.mk g := by
  rw [initialIndex_def, ramificationIdx_def, Subgroup.relIndex]
  exact Subgroup.initialIndex_eq_index_iff

/-- *When the initial index is the ramification index, by covering* (Cutkosky–Novacoski, Proposition
3.3(ii)). If $`[\Gamma_L : \Gamma_K]` is finite, then
$`\varepsilon(\Gamma_L | \Gamma_K) = [\Gamma_L : \Gamma_K]` exactly when there are finitely many
values $`\gamma_i \le 1` of {lean}`w` such that every value $`\gamma \le 1` of {lean}`w` is
$`\gamma_i \cdot \alpha` for some $`i` and some value $`\alpha \le 1` of {lean}`K`. In additive
notation, $`(\Gamma_L)_{\ge 0} = \bigcup_i (\gamma_i + (\Gamma_K)_{\ge 0})`. -/
theorem initialIndex_eq_ramificationIdx_iff_exists_finset :
    w.initialIndex K = w.ramificationIdx K ↔
      ∃ s : Finset w.valueGroup, (∀ g ∈ s, g ≤ 1) ∧ ∀ γ : w.valueGroup, γ ≤ 1 → ∃ g ∈ s,
        ∃ α ∈ ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup,
          α ≤ 1 ∧ γ = g * α := by
  rw [initialIndex_def, ramificationIdx_def, Subgroup.relIndex]
  exact Subgroup.initialIndex_eq_index_iff_exists_finset

end FiniteRelIndex

section Torsion

variable {w}

/-- *The initial index of a densely ordered value group is $`1`.* If $`\Gamma_K` is densely ordered,
that is, has no largest element below $`1` (in additive notation, no least positive element), and
$`\Gamma_L / \Gamma_K` is torsion, as for an algebraic extension
({name}`Valuation.isMulTorsion_quotient_valueGroup`), then $`\varepsilon(\Gamma_L | \Gamma_K) = 1`.
-/
theorem initialIndex_eq_one_of_denselyOrdered
    [DenselyOrdered (w.comap (algebraMap K L)).valueGroup]
    (ht : IsMulTorsion (w.valueGroup ⧸
      ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup)) :
    w.initialIndex K = 1 := by
  -- `Γ_K` and `Γ_K` viewed inside `Γ_L` carry the same order.
  have : DenselyOrdered (((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) :=
    ⟨fun a b hab ↦ by
      obtain ⟨c, hac, hcb⟩ := exists_between (α := (w.comap (algebraMap K L)).valueGroup)
        (a₁ := ⟨(a : Γˣ), a.property⟩) (a₂ := ⟨(b : Γˣ), b.property⟩) hab
      exact ⟨⟨⟨c, w.valueGroup_comap_le (algebraMap K L) c.property⟩, c.property⟩, hac, hcb⟩⟩
  exact Subgroup.initialIndex_eq_one_of_denselyOrdered ht

/-- *The initial index of a cyclic value group is the ramification index.* If $`\Gamma_K` is cyclic,
as for a discrete valuation of rank one, and $`\Gamma_L / \Gamma_K` is torsion, as for an algebraic
extension ({name}`Valuation.isMulTorsion_quotient_valueGroup`), then
$`\varepsilon(\Gamma_L | \Gamma_K) = [\Gamma_L : \Gamma_K]`. -/
theorem initialIndex_eq_ramificationIdx_of_isCyclic
    [IsCyclic (w.comap (algebraMap K L)).valueGroup]
    (ht : IsMulTorsion (w.valueGroup ⧸
      ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup)) :
    w.initialIndex K = w.ramificationIdx K := by
  have := isCyclic_of_surjective _
    (Subgroup.subgroupOfEquivOfLe (w.valueGroup_comap_le (algebraMap K L))).symm.surjective
  rw [initialIndex_def, ramificationIdx_def, Subgroup.relIndex]
  exact Subgroup.initialIndex_eq_index_of_isCyclic ht

end Torsion

end Valuation
