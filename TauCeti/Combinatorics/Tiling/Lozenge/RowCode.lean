/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Frozen
public import TauCeti.Combinatorics.Tiling.Lozenge.RowTiling
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Dynamics.SymbolicDynamics.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# Plane tilings without lozenges of type 2

{forward}`TauCeti.typeTwoFreeTilings` is the set $`\Phi_2` of plane tilings with no lozenge of type
2, as configurations {forward_lean (ns := TauCeti)}`(ω : TriEdge → Bool)` with no edge of direction
$`e_2` (Lean direction $`1`). The row code
{forward_lean (ns := TauCeti)}`TauCeti.rowCode ω = fun x : ℤ => ω ⟨(x, 0), 0⟩` reads the edges of
direction $`e_1` along the row $`y = 0`; it is defined on all configurations.

* Every member of $`\Phi_2` is the row tiling of its row code
  ({forward}`TauCeti.rowTiling_rowCode_of_mem_typeTwoFreeTilings`): on the faces $`W(v)` and $`B(v)`
  the only edges left are $`(v, 1)`, $`(v, 3)` and $`(v + e_2, 1)`, $`(v, 3)`, so the edge $`(v, 1)`
  is in $`\omega` exactly when $`(v + e_2, 1)` is, and each column is constant
  ({forward}`TauCeti.apply_mk_zero_of_mem_typeTwoFreeTilings`). Hence $`\Phi_2` is the range of
  {forward_lean (ns := TauCeti)}`rowTiling`
  ({forward}`TauCeti.typeTwoFreeTilings_eq_range_rowTiling`) and
  {forward (full := TauCeti.rowCode)}`rowCode` restricts to a homeomorphism
  $`\Phi_2 \simeq_{t} (\mathbb{Z} \to \operatorname{Bool})` with inverse
  $`\varepsilon \mapsto M_{\varepsilon}` ({forward}`TauCeti.typeTwoFreeTilingsHomeomorph`). In
  particular $`\Phi_2` is closed ({forward}`TauCeti.isClosed_typeTwoFreeTilings`), hence measurable
  ({forward}`TauCeti.measurableSet_typeTwoFreeTilings`).
* $`\Phi_2` is preserved by the translations ({forward}`TauCeti.vadd_mem_typeTwoFreeTilings`).
  $`\operatorname{rowCode}(a e_1 +_{v} \omega) = (x \mapsto \operatorname{rowCode}(\omega)(x - a))`
  for every configuration ({forward}`TauCeti.rowCode_vadd_mk_zero`); for $`a = 1` this is the shift
  $`\sigma \varepsilon = (x \mapsto \varepsilon (x - 1))`. And
  $`\operatorname{rowCode}(b e_2 +_{v} \omega) = \operatorname{rowCode}(\omega)` on $`\Phi_2`
  ({forward}`TauCeti.rowCode_vadd_zero_mk_of_mem_typeTwoFreeTilings`). In terms of Mathlib's shift
  {name}`SymbolicDynamics.FullShift.shift`, on $`\Phi_2` the row code turns the translation by $`w`
  into the shift by $`-w_1` ({forward}`TauCeti.rowCode_vadd_of_mem_typeTwoFreeTilings`), and a row
  tiling has its translate by $`w` in $`A` exactly when its code shifted by $`-w_1` has its row
  tiling in $`A` ({forward}`TauCeti.preimage_rowTiling_preimage_vadd`).
* The members of $`\Phi_2` are frozen tilings
  ({forward}`TauCeti.isFrozenTiling_of_mem_typeTwoFreeTilings`): a finite change keeps the direction
  $`e_2` absent ({name}`TauCeti.IsTiling.eq_false_of_finite_of_forall_eq_false`), so a plane tiling
  at finite distance from a member of $`\Phi_2` is a row tiling, and two row tilings with different
  codes differ along a whole column.

## References

* R. Kenyon, _Lectures on dimers_, IAS/Park City Math. Ser. 16 (2009), Exercise 13.
* S. Sheffield, _Random surfaces_, Astérisque 304 (2005), Theorem 9.5.1.
-/

public section

open Set

namespace TauCeti

/-- The set $`\Phi_2` of plane tilings with no lozenge of type 2: plane tilings with no edge of
direction $`e_2`. -/
def typeTwoFreeTilings : Set (TriEdge → Bool) :=
  {ω | IsTiling univ {e | ω e = true} ∧ ∀ v, ω ⟨v, 1⟩ = false}

theorem mem_typeTwoFreeTilings {ω : TriEdge → Bool} :
    ω ∈ typeTwoFreeTilings ↔ IsTiling univ {e | ω e = true} ∧ ∀ v, ω ⟨v, 1⟩ = false :=
  Iff.rfl

/-- The row code of a configuration: $`x \mapsto \omega \langle(x, 0), 0\rangle`, the edges of
direction $`e_1` along the row $`y = 0`. -/
def rowCode (ω : TriEdge → Bool) (x : ℤ) : Bool :=
  ω ⟨(x, 0), 0⟩

@[simp] theorem rowCode_apply (ω : TriEdge → Bool) (x : ℤ) : rowCode ω x = ω ⟨(x, 0), 0⟩ :=
  (rfl)

/-- The row code of the row tiling $`M_{\varepsilon}` is {lean}`ε`. -/
@[simp] theorem rowCode_rowTiling (ε : ℤ → Bool) : rowCode (rowTiling ε) = ε :=
  funext fun x => rowTiling_mk_zero ε (x, 0)

/-- The row code is continuous for the product topologies: each value is one coordinate. -/
theorem continuous_rowCode : Continuous rowCode :=
  continuous_pi fun _ => continuous_apply _

/-- The row code is measurable for the product σ-algebras: each value is one coordinate. -/
theorem measurable_rowCode : Measurable rowCode :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem rowTiling_mem_typeTwoFreeTilings (ε : ℤ → Bool) : rowTiling ε ∈ typeTwoFreeTilings :=
  ⟨isTiling_rowTiling ε, rowTiling_mk_one ε⟩

/-- A face of a plane tiling with no edge of direction $`e_2` in {lean}`ω` has exactly one of its
other two edges in {lean}`ω`. -/
private theorem apply_edge_two_of_apply_edge_one_eq_false {ω : TriEdge → Bool}
    (ht : IsTiling univ {e | ω e = true}) (f : TriFace) (hf1 : ω (f.edge 1) = false) :
    ω (f.edge 2) = !ω (f.edge 0) := by
  obtain ⟨j, hj, hu⟩ := isTiling_univ_setOf_iff.1 ht f
  cases h0' : ω (f.edge 0) <;> cases h2' : ω (f.edge 2)
  · exfalso
    fin_cases j <;> simp_all
  · rfl
  · rfl
  · exact absurd ((hu 0 h0').trans (hu 2 h2').symm) (by decide)

/-- On $`W(v)`, a member of $`\Phi_2` contains exactly one of the edges $`(v, 1)` and $`(v, 3)`. -/
theorem apply_mk_two_of_mem_typeTwoFreeTilings {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) (v : ℤ × ℤ) : ω ⟨v, 2⟩ = !ω ⟨v, 0⟩ := by
  simpa using apply_edge_two_of_apply_edge_one_eq_false hω.1 ⟨v, true⟩
    (by simpa using hω.2 (v + (1, 0)))

/-- *The columns of a member of $`\Phi_2` are constant*: the edge $`((x, y), 1)` is in {lean}`ω`
exactly when the row code of {lean}`ω` holds at {lean}`x`. -/
theorem apply_mk_zero_of_mem_typeTwoFreeTilings {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) (x y : ℤ) : ω ⟨(x, y), 0⟩ = rowCode ω x := by
  -- On `B(v)`, `ω` contains exactly one of the edges `(v, 3)` and `(v + e₂, 1)`.
  have hB : ∀ v, ω ⟨v, 2⟩ = !ω ⟨v + (0, 1), 0⟩ := fun v => by
    simpa using apply_edge_two_of_apply_edge_one_eq_false hω.1 ⟨v, false⟩ (by simpa using hω.2 v)
  have hstep : ∀ y, ω ⟨(x, y + 1), 0⟩ = ω ⟨(x, y), 0⟩ := fun y => by
    have h := (apply_mk_two_of_mem_typeTwoFreeTilings hω (x, y)).symm.trans (hB (x, y))
    simp only [Prod.mk_add_mk, add_zero, Bool.not_inj_iff] at h
    exact h.symm
  rw [rowCode_apply]
  induction y using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [hstep, ih]
  | pred i ih => rw [← ih, ← hstep (-(i : ℤ) - 1), sub_add_cancel]

/-- *Members of $`\Phi_2` are row tilings.* A plane tiling with no edge of direction $`e_2` is the
row tiling of its row code. -/
theorem rowTiling_rowCode_of_mem_typeTwoFreeTilings {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) : rowTiling (rowCode ω) = ω := by
  funext ⟨⟨x, y⟩, k⟩
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · rw [rowTiling_mk_zero, apply_mk_zero_of_mem_typeTwoFreeTilings hω]
  · rw [rowTiling_mk_one, hω.2]
  · rw [rowTiling_mk_two, apply_mk_two_of_mem_typeTwoFreeTilings hω,
      apply_mk_zero_of_mem_typeTwoFreeTilings hω]

/-- $`\Phi_2` is the set of row tilings. -/
theorem typeTwoFreeTilings_eq_range_rowTiling : typeTwoFreeTilings = range rowTiling := by
  ext ω
  exact ⟨fun hω => ⟨rowCode ω, rowTiling_rowCode_of_mem_typeTwoFreeTilings hω⟩,
    fun ⟨ε, hε⟩ => hε ▸ rowTiling_mem_typeTwoFreeTilings ε⟩

/-- $`\Phi_2` is closed: it is the range of the continuous map {name}`rowTiling` on a compact space.
-/
theorem isClosed_typeTwoFreeTilings : IsClosed typeTwoFreeTilings := by
  rw [typeTwoFreeTilings_eq_range_rowTiling]
  exact (isCompact_range continuous_rowTiling).isClosed

/-- $`\Phi_2` is measurable, being closed. -/
theorem measurableSet_typeTwoFreeTilings : MeasurableSet typeTwoFreeTilings :=
  isClosed_typeTwoFreeTilings.measurableSet

/-- *The row code is a homeomorphism* from $`\Phi_2` onto {lean}`ℤ → Bool`, with inverse
$`\varepsilon \mapsto M_{\varepsilon}`. -/
def typeTwoFreeTilingsHomeomorph : typeTwoFreeTilings ≃ₜ (ℤ → Bool) where
  toFun ω := rowCode ω
  invFun ε := ⟨rowTiling ε, rowTiling_mem_typeTwoFreeTilings ε⟩
  left_inv ω := Subtype.ext (rowTiling_rowCode_of_mem_typeTwoFreeTilings ω.property)
  right_inv ε := rowCode_rowTiling ε
  continuous_toFun := continuous_rowCode.comp continuous_subtypeVal
  continuous_invFun := continuous_rowTiling.subtype_mk _

@[simp] theorem typeTwoFreeTilingsHomeomorph_apply (ω : typeTwoFreeTilings) :
    typeTwoFreeTilingsHomeomorph ω = rowCode ω :=
  (rfl)

@[simp] theorem coe_typeTwoFreeTilingsHomeomorph_symm_apply (ε : ℤ → Bool) :
    (typeTwoFreeTilingsHomeomorph.symm ε : TriEdge → Bool) = rowTiling ε :=
  (rfl)

/-- $`\Phi_2` is preserved by the translations. -/
theorem vadd_mem_typeTwoFreeTilings (w : ℤ × ℤ) {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) : w +ᵥ ω ∈ typeTwoFreeTilings := by
  rw [typeTwoFreeTilings_eq_range_rowTiling] at hω ⊢
  obtain ⟨ε, rfl⟩ := hω
  exact ⟨_, (rowTiling_vadd w ε).symm⟩

/-- *The translation by $`a e_1` shifts row codes* to $`x \mapsto \varepsilon (x - a)`, for every
configuration; for $`a = 1` this is the shift
$`\sigma \varepsilon = (x \mapsto \varepsilon (x - 1))`. -/
theorem rowCode_vadd_mk_zero (a : ℤ) (ω : TriEdge → Bool) :
    rowCode (((a, 0) : ℤ × ℤ) +ᵥ ω) = fun x => rowCode ω (x - a) := by
  funext x
  simp [sub_eq_neg_add]

/-- On $`\Phi_2` the translations by multiples of $`e_2` do not change the row code. -/
theorem rowCode_vadd_zero_mk_of_mem_typeTwoFreeTilings (b : ℤ) {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) : rowCode (((0, b) : ℤ × ℤ) +ᵥ ω) = rowCode ω := by
  rw [← rowTiling_rowCode_of_mem_typeTwoFreeTilings hω, rowTiling_vadd_zero_mk]

section Shift

open SymbolicDynamics.FullShift

/-- On $`\Phi_2`, the row code turns the translation by {lean}`w` into the shift by {lean}`-w.1`. -/
theorem rowCode_vadd_of_mem_typeTwoFreeTilings (w : ℤ × ℤ) {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) : rowCode (w +ᵥ ω) = shift (-w.1) (rowCode ω) := by
  conv_lhs => rw [← rowTiling_rowCode_of_mem_typeTwoFreeTilings hω]
  rw [rowTiling_vadd, rowCode_rowTiling, shift_neg_eq]

/-- The row tilings whose translate by {lean}`w` lies in {lean}`A` are those whose code, shifted by
{lean}`-w.1`, has its row tiling in {lean}`A`. -/
theorem preimage_rowTiling_preimage_vadd (w : ℤ × ℤ) (A : Set (TriEdge → Bool)) :
    rowTiling ⁻¹' ((w +ᵥ ·) ⁻¹' A) = shift (-w.1) ⁻¹' (rowTiling ⁻¹' A) := by
  ext ε
  simp only [mem_preimage, rowTiling_vadd, shift_neg_eq]

end Shift

/-! ### Frozen tilings -/

/-- *Members of $`\Phi_2` are frozen.* A plane tiling differing on finitely many edges from a plane
tiling with no lozenge of type 2 is equal to it. -/
theorem isFrozenTiling_of_mem_typeTwoFreeTilings {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) : IsFrozenTiling ω := by
  refine ⟨hω.1, fun ω' hω' hfin => ?_⟩
  have hω'mem : ω' ∈ typeTwoFreeTilings :=
    ⟨hω', hω.1.eq_false_of_finite_of_forall_eq_false hω' hfin hω.2⟩
  rw [← rowTiling_rowCode_of_mem_typeTwoFreeTilings hω,
    ← rowTiling_rowCode_of_mem_typeTwoFreeTilings hω'mem]
  congr 1
  -- Two row tilings with different codes at `x` differ along the whole column `x`.
  funext x
  by_contra hx
  have hinf : (range fun y : ℤ => (⟨(x, y), 0⟩ : TriEdge)) ⊆ {e | ω e ≠ ω' e} := by
    rintro _ ⟨y, rfl⟩
    simp only [mem_ofPred_eq, apply_mk_zero_of_mem_typeTwoFreeTilings hω,
      apply_mk_zero_of_mem_typeTwoFreeTilings hω'mem]
    exact Ne.symm hx
  exact infinite_range_of_injective (fun y y' h => by simpa using h) (hfin.subset hinf)

end TauCeti
