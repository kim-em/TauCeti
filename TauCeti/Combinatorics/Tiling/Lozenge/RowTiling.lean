/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Height
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
import Mathlib.Order.SuccPred.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# Row tilings

For $`\varepsilon : \mathbb{Z} \to \operatorname{Bool}` the row tiling $`M_{\varepsilon}` fills the
column $`x` of the plane with the type-1 lozenges $`W(x, y) \cup B(x, y - 1)` when $`\varepsilon x`
holds and with the unit squares $`W(x, y) \cup B(x, y)` otherwise, so that $`\varepsilon` is read
along any row. These plane tilings contain no lozenge of type 2; their laws realise the slopes on
the edge $`t = 0` of the slope triangle.

## Main definitions

* {forward}`TauCeti.rowTiling`: the row tiling $`M_{\varepsilon}`, as a configuration
  {forward_lean (ns := TauCeti)}`TriEdge → Bool`.
* {forward_lean}`TauCeti.rowHeight ε x`:
  $`\Sigma_{0 \le i < x} \varepsilon_i - \Sigma_{x \le i < 0} \varepsilon_i`, the height of
  $`M_{\varepsilon}` at $`(x, y)`.

## Main statements

* {forward}`TauCeti.isTiling_rowTiling`: $`M_{\varepsilon}` is a plane tiling.
* {forward}`TauCeti.rowTiling_eq_false_of_k_eq_one`: $`M_{\varepsilon}` contains no edge of
  direction 2.
* {forward}`TauCeti.rowTiling_mk_zero`, {forward}`TauCeti.rowTiling_injective`: $`\varepsilon x` is
  recovered as the membership of the edge $`((x, 0), 1)`, so $`\varepsilon \mapsto M_{\varepsilon}`
  is injective.
* {forward}`TauCeti.continuous_rowTiling`: $`\varepsilon \mapsto M_{\varepsilon}` is continuous for
  the product topologies.
* {forward}`TauCeti.rowTiling_vadd`: translating $`M_{\varepsilon}` by $`w` shifts $`\varepsilon` by
  the first coordinate of $`w`; in particular $`M_{\varepsilon}` is invariant under $`e_2`, and
  $`e_1` shifts $`\varepsilon` to $`x \mapsto \varepsilon (x - 1)`.
* {forward}`TauCeti.tilingHeight_rowTiling`: the height of $`M_{\varepsilon}` is
  $`H_{M_{\varepsilon}}(x, y) = \operatorname{rowHeight}(\varepsilon, x)`, which is
  $`\Sigma_{0 \le i < x} \varepsilon_i` for $`x \ge 0` and $`-\Sigma_{x \le i < 0} \varepsilon_i`
  for $`x < 0`, independent of $`y`.

## References

* V. Gorin, _Lectures on random lozenge tilings_, Cambridge Stud. Adv. Math. 193 (2021),
  Lecture 13.
* R. Kenyon, _Lectures on dimers_, IAS/Park City Math. Ser. 16 (2009), Exercise 13.
-/

public section

namespace TauCeti

/-- The row tiling
$`M_{\varepsilon} = \{((x, y), 1) : \varepsilon(x)\} \cup \{((x, y), 3) : \neg\varepsilon(x)\}`, as
a configuration: the column $`x` is filled with type-1 lozenges when $`\varepsilon x` and with unit
squares otherwise. -/
def rowTiling (ε : ℤ → Bool) (e : TriEdge) : Bool :=
  if e.k = 0 then ε e.v.1 else if e.k = 2 then !ε e.v.1 else false

theorem rowTiling_def (ε : ℤ → Bool) (e : TriEdge) :
    rowTiling ε e = if e.k = 0 then ε e.v.1 else if e.k = 2 then !ε e.v.1 else false := (rfl)

variable {ε : ℤ → Bool}

/-- The edge $`(v, 1)` lies in $`M_{\varepsilon}` exactly when {lean}`ε` holds at the first
coordinate of {lean}`v`. -/
@[simp] theorem rowTiling_mk_zero (ε : ℤ → Bool) (v : ℤ × ℤ) :
    rowTiling ε ⟨v, 0⟩ = ε v.1 := (rfl)

@[simp] theorem rowTiling_mk_one (ε : ℤ → Bool) (v : ℤ × ℤ) : rowTiling ε ⟨v, 1⟩ = false := (rfl)

/-- The edge $`(v, 3)` lies in $`M_{\varepsilon}` exactly when {lean}`ε` fails at the first
coordinate of {lean}`v`. -/
@[simp] theorem rowTiling_mk_two (ε : ℤ → Bool) (v : ℤ × ℤ) :
    rowTiling ε ⟨v, 2⟩ = !ε v.1 := (rfl)

/-- $`M_{\varepsilon}` contains no edge of direction 2, hence no lozenge of type 2. -/
theorem rowTiling_eq_false_of_k_eq_one {e : TriEdge} (he : e.k = 1) : rowTiling ε e = false := by
  obtain ⟨v, k⟩ := e
  obtain rfl : k = 1 := he
  rfl

/-- *Row tilings are plane tilings.* $`W(x, y)` contains $`((x, y), 1)` or $`((x, y), 3)` and
$`B(x, y)` contains $`((x, y + 1), 1)` or $`((x, y), 3)`, according as $`\varepsilon x` holds or
not. -/
theorem isTiling_rowTiling (ε : ℤ → Bool) : IsTiling Set.univ {e | rowTiling ε e = true} := by
  rw [isTiling_univ_iff]
  rintro ⟨v, c⟩
  refine ⟨TriFace.edge ⟨v, c⟩ (if ε v.1 then 0 else 2), ⟨?_, TriFace.edge_mem_edges _ _⟩, ?_⟩
  · cases c <;> cases hε : ε v.1 <;> simp [hε]
  · rintro e ⟨h₁, h₂⟩
    rw [TriFace.mem_edges_iff_edge_eq] at h₂
    rw [← h₂] at h₁ ⊢
    generalize e.k = k at h₁ ⊢
    cases c <;> fin_cases k <;> simp_all

/-- $`\varepsilon \mapsto M_{\varepsilon}` is injective: $`\varepsilon x` is the membership of
$`((x, 0), 1)` in $`M_{\varepsilon}`. -/
theorem rowTiling_injective : Function.Injective rowTiling := fun ε ε' h => funext fun x => by
  simpa using congrFun h ⟨(x, 0), 0⟩

/-- $`\varepsilon \mapsto M_{\varepsilon}` is continuous for the product topologies on
{lean}`ℤ → Bool` and {lean}`TriEdge → Bool`: the membership of each edge depends on one coordinate
of $`\varepsilon`. -/
theorem continuous_rowTiling : Continuous rowTiling :=
  continuous_pi fun e =>
    (continuous_of_discreteTopology (f := fun b : Bool =>
      if e.k = 0 then b else if e.k = 2 then !b else false)).comp (continuous_apply e.v.1)

/-- Translating $`M_{\varepsilon}` by {lean}`w` shifts {lean}`ε` by the first coordinate of
{lean}`w`. -/
theorem rowTiling_vadd (w : ℤ × ℤ) (ε : ℤ → Bool) :
    w +ᵥ rowTiling ε = rowTiling fun x => ε (x - w.1) := by
  ext e
  simp only [vadd_config_apply, rowTiling_def, TriEdge.vadd_k, TriEdge.vadd_v, neg_add_eq_sub,
    Prod.fst_sub]

/-- $`M_{\varepsilon}` is invariant under the translation by $`e_2`. -/
@[simp] theorem rowTiling_vadd_zero_mk (b : ℤ) (ε : ℤ → Bool) :
    ((0, b) : ℤ × ℤ) +ᵥ rowTiling ε = rowTiling ε := by
  simp [rowTiling_vadd]

/-- The translation by $`e_1` shifts {lean}`ε` to $`x \mapsto \varepsilon (x - 1)`. -/
theorem rowTiling_vadd_one_zero (ε : ℤ → Bool) :
    ((1, 0) : ℤ × ℤ) +ᵥ rowTiling ε = rowTiling fun x => ε (x - 1) :=
  rowTiling_vadd _ ε

/-- The constant sequence $`\varepsilon \equiv 1` gives the all-type-1 tiling $`M_1`. -/
theorem rowTiling_true (e : TriEdge) : rowTiling (fun _ => true) e = decide (e.k = 0) := by
  obtain ⟨v, k⟩ := e
  fin_cases k <;> rfl

/-- The constant sequence $`\varepsilon \equiv 0` gives the all-type-3 tiling $`M_3`. -/
theorem rowTiling_false (e : TriEdge) : rowTiling (fun _ => false) e = decide (e.k = 2) := by
  obtain ⟨v, k⟩ := e
  fin_cases k <;> rfl

/-! ### Heights of row tilings -/

/-- The number of $`i` with $`0 \le i < x` and $`\varepsilon i`, minus the number of $`i` with
$`x \le i < 0` and $`\varepsilon i`: one of the two sums is empty. -/
def rowHeight (ε : ℤ → Bool) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.Ico 0 x, (if ε i then 1 else 0) - ∑ i ∈ Finset.Ico x 0, (if ε i then 1 else 0)

theorem rowHeight_def (ε : ℤ → Bool) (x : ℤ) :
    rowHeight ε x =
      ∑ i ∈ Finset.Ico 0 x, (if ε i then 1 else 0) - ∑ i ∈ Finset.Ico x 0, (if ε i then 1 else 0) :=
  (rfl)

@[simp] theorem rowHeight_zero (ε : ℤ → Bool) : rowHeight ε 0 = 0 := by
  simp [rowHeight_def]

theorem rowHeight_of_nonneg (ε : ℤ → Bool) {x : ℤ} (hx : 0 ≤ x) :
    rowHeight ε x = ∑ i ∈ Finset.Ico 0 x, if ε i then 1 else 0 := by
  simp [rowHeight, Finset.Ico_eq_empty_of_le hx]

theorem rowHeight_of_neg (ε : ℤ → Bool) {x : ℤ} (hx : x < 0) :
    rowHeight ε x = -∑ i ∈ Finset.Ico x 0, if ε i then 1 else 0 := by
  simp [rowHeight, Finset.Ico_eq_empty_of_le hx.le]

/-- {lean}`rowHeight ε` increases by $`1` from {lean}`x` to $`x + 1` when {lean}`ε x`, and is
constant otherwise. -/
theorem rowHeight_add_one (ε : ℤ → Bool) (x : ℤ) :
    rowHeight ε (x + 1) = rowHeight ε x + if ε x then 1 else 0 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [rowHeight, rowHeight, Finset.Ico_eq_empty_of_le (by omega : (0 : ℤ) ≤ x + 1),
      Finset.Ico_eq_empty_of_le hx, ← Finset.sum_Ico_add_eq_sum_Ico_add_one hx]
    simp
  · rw [rowHeight, rowHeight, Finset.Ico_eq_empty_of_le (by omega : x + 1 ≤ 0),
      Finset.Ico_eq_empty_of_le hx.le, ← Finset.insert_Ico_add_one_left_eq_Ico hx,
      Finset.sum_insert (by simp)]
    ring

/-- *The height of a row tiling*:
$`H_{M_{\varepsilon}}(x, y) = \Sigma_{0 \le i < x} \varepsilon_i - \Sigma_{x \le i < 0} \varepsilon_i`.
-/
@[simp] theorem tilingHeight_rowTiling (ε : ℤ → Bool) (v : ℤ × ℤ) :
    tilingHeight {e | rowTiling ε e = true} v = rowHeight ε v.1 := by
  refine (congrFun ((isTiling_rowTiling ε).eq_tilingHeight (g := fun v => rowHeight ε v.1)
    (isCochainPrimitiveOn_univ_iff.2 fun e => ?_) (rowHeight_zero ε)) v).symm
  obtain ⟨⟨x, y⟩, k⟩ := e
  by_cases he : rowTiling ε ⟨(x, y), k⟩ = true
  · rw [heightCochain_of_mem he]
    fin_cases k <;> simp_all [rowHeight_add_one]
  · rw [heightCochain_of_notMem he]
    fin_cases k <;> simp_all [rowHeight_add_one]

end TauCeti
