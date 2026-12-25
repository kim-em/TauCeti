/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import scripts.DocRoles

set_option doc.verso true

/-!
# Right invariant Haar measures

On a second countable locally compact group whose left Haar measure $`\mu` is also right invariant,
every s-finite right invariant measure is a multiple of $`\mu`
({forward}`MeasureTheory.Measure.exists_eq_smul_of_isMulRightInvariant`). On any measurable group,
an s-finite measure that is left and right invariant, such as this $`\mu`, is invariant under
inversion ({forward}`MeasureTheory.Measure.isInvInvariant_of_isMulRightInvariant`), and every
s-finite left invariant measure $`\eta` satisfies $`\eta K \cdot \mu = \mu K \cdot \eta^{-1}` and
$`\eta K \cdot \mu = \mu K \cdot \eta` for each set $`K`
({forward}`MeasureTheory.Measure.measure_smul_eq_smul_inv`,
{forward}`MeasureTheory.Measure.measure_smul_eq_smul`), by the computation
{name}`MeasureTheory.measure_mul_lintegral_eq` of Halmos. Mathlib's uniqueness theorem for Haar
measures on second countable groups ({name}`MeasureTheory.Measure.haarMeasure_unique`) asks for a
σ-finite left invariant measure; the first statement weakens σ-finiteness to s-finiteness and is
about right invariant measures.

## References

The first statement and its proof are adapted from grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic PBC), [src/Lib/Adelic/QuotientMeasure/Basic.lean][Basic]
([New.exists\_eq\_smul\_haar][Basic-637]). The second statement generalises the instance there for
{name}`MeasureTheory.Measure.IsInvInvariant` of a right invariant Haar measure, with a different
proof. The comparisons with $`\eta` are adapted from the source's lemma comparing a restricted
pushforward with the inverse measure in [src/Lib/General/Measure/HaarModulus.lean][HaarModulus] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean), which states the first for a restricted pushforward.

[Basic]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/QuotientMeasure/Basic.lean
[Basic-637]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/QuotientMeasure/Basic.lean#L637
[HaarModulus]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/General/Measure/HaarModulus.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Set

open scoped ENNReal Pointwise

namespace MeasureTheory.Measure

section Comparison

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (η ν : Measure G) [SFinite η] [η.IsMulLeftInvariant] [SFinite ν] [ν.IsMulLeftInvariant]
  [ν.IsMulRightInvariant]

/-- Let {lean}`η` be an s-finite left invariant measure and {lean}`ν` an s-finite left and right
invariant measure on a group, and {lean}`K` any set. Then {lean}`η K • ν = ν K • η.inv`, where
{lean}`η.inv` is the image of {lean}`η` under inversion. -/
@[to_additive measure_smul_eq_smul_neg /-- Let {lean}`η` be an s-finite left invariant measure and
{lean}`ν` an s-finite left and right invariant measure on an additive group, and {lean}`K` any set.
Then {lean}`η K • ν = ν K • η.neg`, where {lean}`η.neg` is the image of {lean}`η` under negation.
-/]
theorem measure_smul_eq_smul_inv (K : Set G) : η K • ν = ν K • η.inv := by
  -- Pass to a measurable superset `T` of `K` with the same masses, then run Halmos'
  -- computation, in which right invariance of `ν` makes the weight constant.
  obtain ⟨T, -, hT, hηT, hνT⟩ := exists_measurable_superset₂ η ν K
  rw [← hηT, ← hνT]
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have h_int : η T * ∫⁻ y, f y ∂ν = ∫⁻ x, ν ((fun z : G ↦ z * x) ⁻¹' T) * f x⁻¹ ∂η :=
    measure_mul_lintegral_eq η ν hT f hf
  simpa (disch := fun_prop) [inv_def, lintegral_map, measure_preimage_mul_right] using h_int

/-- An s-finite measure on a group that is left and right invariant is invariant under inversion.
No topology on the group is needed. On a commutative group, right invariance follows from left
invariance. -/
@[to_additive /-- An s-finite measure on an additive group that is left and right invariant is
invariant under negation. No topology on the group is needed. On a commutative group, right
invariance follows from left invariance. -/]
theorem isInvInvariant_of_isMulRightInvariant : ν.IsInvInvariant := by
  -- `measure_smul_eq_smul_inv` for `η = ν` compares the masses of `s` and `s⁻¹`; this decides
  -- every `s` whose mass is neither `0` nor `∞`, and null sets are preserved by inversion.
  have key (s : Set G) : ν s * ν s⁻¹ = ν s * ν s := by
    have h := congrArg (fun m : Measure G ↦ m s) (measure_smul_eq_smul_inv ν ν s)
    simp only [smul_apply, smul_eq_mul, inv_apply] at h
    exact h.symm
  refine ⟨Measure.ext fun s _ ↦ ?_⟩
  rw [Measure.inv_apply]
  by_cases h0 : ν s = 0
  · rw [h0, measure_inv_null, h0]
  have h0' : ν s⁻¹ ≠ 0 := mt (measure_inv_null ν).1 h0
  by_cases htop : ν s = ∞
  · by_contra h
    have h' := (ENNReal.mul_right_inj h0' (htop ▸ h)).1 (key s⁻¹)
    rw [inv_inv] at h'
    exact h h'.symm
  · exact (ENNReal.mul_right_inj h0 htop).1 (key s)

/-- Let {lean}`η` be an s-finite left invariant measure and {lean}`ν` an s-finite left and right
invariant measure on a group, and {lean}`K` any set. Then {lean}`η K • ν = ν K • η`. -/
@[to_additive addMeasure_smul_eq_smul /-- Let {lean}`η` be an s-finite left invariant measure and
{lean}`ν` an s-finite left and right invariant measure on an additive group, and {lean}`K` any set.
Then {lean}`η K • ν = ν K • η`. -/]
theorem measure_smul_eq_smul (K : Set G) : η K • ν = ν K • η := by
  -- `ν` is inversion invariant; evaluate `measure_smul_eq_smul_inv` on inverses.
  have h_eq := measure_smul_eq_smul_inv η ν K
  have : ν.IsInvInvariant := isInvInvariant_of_isMulRightInvariant ν
  ext S -
  have h_S := congrArg (fun m : Measure G ↦ m S⁻¹) h_eq
  simpa only [smul_apply, smul_eq_mul, inv_apply, inv_inv, measure_inv] using h_S

end Comparison

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- On a group with a right invariant left Haar measure {lean}`μ`, every s-finite right invariant
measure is $`d \cdot \mu` for some $`d \in [0, \infty]`. -/
theorem exists_eq_smul_of_isMulRightInvariant [SecondCountableTopology G] [μ.IsMulRightInvariant]
    {ν : Measure G} [SFinite ν] [ν.IsMulRightInvariant] : ∃ d : ℝ≥0∞, ν = d • μ := by
  -- Compare `ν.inv` with `μ` on a set `V` of finite positive measure.
  obtain ⟨V, -, -, hV_pos, hV_fin⟩ :
      ∃ V : Set G, MeasurableSet V ∧ V ⊆ univ ∧ 0 < μ V ∧ μ V < ∞ :=
    μ.exists_subset_measure_lt_top .univ (NeZero.pos _)
  have h_eq := measure_smul_eq_smul_inv ν.inv μ V
  rw [Measure.inv_inv] at h_eq
  refine ⟨(μ V)⁻¹ * ν.inv V, ?_⟩
  rw [← smul_smul, h_eq, smul_smul, ENNReal.inv_mul_cancel hV_pos.ne' hV_fin.ne, one_smul]

end MeasureTheory.Measure
