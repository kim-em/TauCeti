/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.BesselFunction
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Projection
public import TauCeti.RepresentationTheory.Automorphic.Bessel.Average
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.RCLike.Basic
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import scripts.DocRoles

set_option doc.verso true

/-!
# Bessel averages of kernels are Bessel functions

Let $`G` be the unitary group of the split form of $`\operatorname{diag}(1_{\kappa}, -N)` over
$`\mathbb{C}`, let $`S` be its Bessel subgroup and $`p : S \to U(\kappa)` the projection
({name}`TauCeti.besselSProj`). A unitary representation $`\pi` of $`U(\kappa)` on $`E` extends to
the representation $`s \mapsto \psi(\sigma(s)) \cdot \pi(p(s))` of $`S`
({forward}`TauCeti.besselSRepresentation`), which is $`\psi \circ \sigma` on the unipotent Bessel
group $`U` and $`\pi` on the image of $`U(\kappa)`. If $`N \ne 0`, then $`S = U \iota(U(\kappa))`,
and these two properties determine the representation.

For a kernel $`c : G \to \mathbb{C}`, a vector $`v \in E`, a base point $`x \in G` and a
right-invariant measure $`\nu` on $`S`, the Bessel average ({name}`TauCeti.besselAverage`)

$`W(y) = \int c(x^{-1} s y) \cdot \pi(s)^{-1} v \, d\nu(s)`

is a Bessel function of type $`\pi` as soon as the integrals $`\int \|c(x^{-1} s y)\| \, d\nu(s)`
are bounded uniformly in $`y` ({forward}`TauCeti.isBesselFunction_besselAverage`). Convergence of
these integrals is not proved here.

## References

* Adapted from the source's definition of the Bessel integrand (New.DiscreteSeries.besselIntegrand)
  and the source's definition of the Bessel average (New.DiscreteSeries.besselAverage) in
  [grh/src/New/Spanning/Bessel/Average.lean][Average] and the source's
  [theorem that the Bessel average is a Bessel function][LargeFunction-589] in
  [grh/src/New/Spanning/Bessel/LargeFunction.lean][LargeFunction] of [lsernau/grh-lean][short-proof]
  (revision [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic, PBC). There the kernel
  is a discrete series coefficient with a large gap, whose decay gives the uniform bound, $`N = 1`,
  and the integral is over the group of pairs $`(s, p(s))`.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh

[Average]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/Average.lean
[LargeFunction]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/LargeFunction.lean
[LargeFunction-589]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/LargeFunction.lean#L589
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix MeasureTheory

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The unitary representation $`s \mapsto \psi(\sigma(s)) \cdot \pi(p(s))` of the Bessel subgroup
$`S`, for a unitary representation {lean}`π` of $`U(\kappa)`, where $`p : S \to U(\kappa)` is the
projection. -/
noncomputable def besselSRepresentation
    (π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)) :
    besselS ϱ (middleGram (κ := κ) N) →* (E ≃ₗᵢ[ℂ] E) where
  toFun s := (⟨besselAddChar (besselSimpleRootSum s.val),
    RCLike.mem_unitary_iff_norm_eq_one.2 (norm_besselAddChar _)⟩ : unitary ℂ) •
      π (besselSProj ϱ κ N s)
  map_one' := by ext; simp
  map_mul' s t := by
    ext v
    simp only [Subgroup.coe_mul, besselSimpleRootSum_mul s.property t.property,
      AddChar.map_add_eq_mul, map_mul, LinearIsometryEquiv.smul_apply, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, map_smul, mul_smul]
    exact smul_comm _ _ _

/-- The representation of the Bessel subgroup sends {lean}`s` to $`\psi(\sigma(s)) \cdot \pi(p(s))`.
-/
theorem besselSRepresentation_apply
    (π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)) (s : besselS ϱ (middleGram (κ := κ) N)) (v : E) :
    besselSRepresentation π s v = besselAddChar (besselSimpleRootSum s.val) •
      π (besselSProj ϱ κ N s) v :=
  (rfl)

/-- On the unipotent Bessel group, the representation of the Bessel subgroup is the character
$`\psi \circ \sigma`. -/
theorem besselSRepresentation_of_mem_besselU
    (π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)) {s : besselS ϱ (middleGram (κ := κ) N)}
    (hs : s.val ∈ besselU ϱ (middleGram N)) (v : E) :
    besselSRepresentation π s v = besselAddChar (besselSimpleRootSum s.val) • v := by
  rw [besselSRepresentation_apply, besselSProj_eq_one_of_mem_besselU hs, map_one,
    LinearIsometryEquiv.coe_one, id]

/-- On $`\iota(U(\kappa))`, the representation of the Bessel subgroup is {lean}`π`. -/
@[simp]
theorem besselSRepresentation_splitInclusion
    (π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)) (h : unitaryGroup κ ℂ) (v : E) :
    besselSRepresentation π ⟨splitInclusion ϱ N h, splitInclusion_mem_besselS N h⟩ v =
      π h v := by
  rw [besselSRepresentation_apply, besselSProj_splitInclusion,
    besselSimpleRootSum_eq_zero_of_mem_besselH (splitInclusion_mem_floorFixingSubgroup N h),
    AddChar.map_zero_eq_one, one_smul]

/-- The representation of the Bessel subgroup is strongly continuous when {lean}`π` is. -/
theorem continuous_besselSRepresentation
    {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)} {v : E} (hπ : Continuous fun h ↦ π h v) :
    Continuous fun s : besselS ϱ (middleGram (κ := κ) N) ↦ besselSRepresentation π s v := by
  simp only [besselSRepresentation_apply]
  exact (continuous_besselAddChar.comp
    ((Matrix.continuous_besselSimpleRootSum _).comp continuous_subtypeVal)).smul
    (hπ.comp continuous_besselSProj)

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]

/-- *The Bessel average of a kernel is a Bessel function.* If $`\int \|c(x^{-1} s y)\| \, d\nu(s)`
is bounded uniformly in $`y`, for a right-invariant measure {lean}`ν` on the Bessel subgroup, then
the average $`y \mapsto \int c(x^{-1} s y) \cdot \pi(s)^{-1} v \, d\nu(s)` is a Bessel function of
type {lean}`π`. Integrability is not assumed: an integral that does not converge is $`0` by
convention. The hypothesis {lean}`hv` follows from {name}`continuous_besselSRepresentation` when
{lean}`π` is strongly continuous at {lean}`v`, the σ-algebra on the group is Borel and {lean}`E` is
separable. -/
theorem isBesselFunction_besselAverage
    [MeasurableMul₂ (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
    {ν : Measure (besselS ϱ (middleGram (κ := κ) N))} [SFinite ν] [ν.IsMulRightInvariant]
    {c : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → ℂ} (hc : Measurable c) {v : E}
    (hv : AEStronglyMeasurable (fun s ↦ besselSRepresentation π s⁻¹ v) ν)
    {x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))} {C : ℝ}
    (hC : ∀ y, ∫ s, ‖c (x⁻¹ * s.val * y)‖ ∂ν ≤ C) :
    IsBesselFunction ϱ N π (besselAverage ν (besselS ϱ (middleGram (κ := κ) N)).subtype
      (besselSRepresentation π) c v x) where
  stronglyMeasurable := stronglyMeasurable_besselAverage x measurable_subtypeVal hc hv
  exists_norm_le := ⟨C * ‖v‖, fun y ↦ (norm_besselAverage_le _ _ _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg v))⟩
  apply_mul_of_mem_besselU n hn y := by
    have hnS := besselU_le_partialUnitriangularSubgroup (ϱ + 1) hn
    exact (besselAverage_mul ν _ _ c v x y ⟨n, hnS⟩).trans
      (besselSRepresentation_of_mem_besselU π hn _)
  apply_splitInclusion_mul h y :=
    (besselAverage_mul ν _ _ c v x y ⟨_, splitInclusion_mem_besselS N h⟩).trans
      (besselSRepresentation_splitInclusion π h _)

end TauCeti
