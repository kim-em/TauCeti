/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Topology.Algebra.Group.ChartExponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Analysis.Normed.Module.FiniteDimension.LocallyCompact
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Algebra.Module.CompactQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel and the image of the exponential of a compact group with one chart

Let $`G` be a compact commutative topological group and $`V` a real normed space, with a chart
$`\varphi : G \to V`, $`\psi : V \to G` at $`0` as in {name}`TauCeti.tendsto_nsmul_chartExp`:
$`\varphi 0 = 0`, $`\psi \circ \varphi` is the identity near $`0`, $`\varphi` is continuous near
$`0`, $`\psi` is continuous at $`0`, and addition read in the chart satisfies
$`\|\varphi (\psi p + \psi q) - p - q\| \le C \|p\| \|q\|` near $`0`. This file shows that $`V` is
finite-dimensional and that the exponential $`e = \operatorname{chartExp}(\psi)`, an additive monoid
homomorphism from $`V` to $`G`, is an open map onto the identity component of $`G`, which has finite
index, with kernel a full lattice $`\Lambda` in $`V`: a discrete subgroup that spans $`V` over
$`\mathbb{R}`. So the identity component of $`G` is the image of $`V` under a continuous open
homomorphism with kernel $`\Lambda`; when $`G` is connected this describes all of $`G`, and the fact
that an open additive homomorphism to a connected group is surjective applied to
{forward (full := TauCeti.isOpenMap_chartExp)}`isOpenMap_chartExp` gives the surjectivity of $`e`.
No Lie group structure on $`G` is assumed.

The space $`V` is finite-dimensional by
{name (full := TauCeti.finiteDimensional_of_eventually_leftInverse)}`finiteDimensional_of_eventually_leftInverse`.
The map $`\varphi \circ e` has strict derivative the identity at $`0`
({name (full := TauCeti.hasStrictFDerivAt_φ_chartExp)}`hasStrictFDerivAt_φ_chartExp`), so by the
inverse function theorem it maps the neighbourhood filter of $`0` onto itself; as
$`\psi \circ \varphi \circ e = e` near $`0` and $`\psi \circ \varphi` is the identity near $`0` in
$`G`, so does $`e`, which is therefore an open map.

## Main results

For a chart $`(\varphi, \psi)` of a compact commutative topological group $`G` as above:

* {forward (full := TauCeti.finiteDimensional_of_chart)}`finiteDimensional_of_chart`: $`V` is
  finite-dimensional.
* {forward (full := TauCeti.isOpenMap_chartExp)}`isOpenMap_chartExp`:
  $`\operatorname{chartExp}(\psi)` is an open map.
* {forward (full := TauCeti.range_chartExp)}`range_chartExp`: the image of
  $`\operatorname{chartExp}(\psi)` is the identity component of $`G`;
  {forward (full := TauCeti.finiteIndex_range_chartExp)}`finiteIndex_range_chartExp`: it has finite
  index in $`G`.
* {forward (full := TauCeti.discreteTopology_ker_chartExp)}`discreteTopology_ker_chartExp`,
  {forward (full := TauCeti.compactSpace_quotient_ker_chartExp)}`compactSpace_quotient_ker_chartExp`,
  {forward (full := TauCeti.span_ker_chartExp_eq_top)}`span_ker_chartExp_eq_top`: the kernel of
  $`\operatorname{chartExp}(\psi)` is discrete, the quotient of $`V` by it is compact, and it spans
  $`V` over $`\mathbb{R}`.
* {forward (full := TauCeti.chartExpLattice)}`chartExpLattice` of $`\psi`: the kernel of
  $`\operatorname{chartExp}(\psi)` as a $`\mathbb{Z}`-submodule of $`V`;
  {forward (full := TauCeti.isZLattice_chartExpLattice)}`isZLattice_chartExpLattice`: it is a full
  lattice in $`V`.

## References

* The kernel being a full lattice and the image having finite index are among the conclusions of the
  source's lemma New.exists_lie_exponential in the folder grh of https://github.com/lsernau/grh-lean
  at commit 72fead102f663d5c7a407964a13dc0cf9d977207. The statements here assume the bound on
  $`\varphi(\psi(p) + \psi(q)) - p - q` in place of analyticity of addition in the chart, and no
  dimension hypothesis on $`V`.
* {name (scope := "TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic")}`TauCeti.isOpenMap_lieExpAddMonoidHom`,
  {name (scope := "TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic")}`TauCeti.range_lieExp`,
  {name (scope := "TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic")}`TauCeti.span_ker_lieExpAddMonoidHom_eq_top`
  and
  {name (scope := "TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic")}`TauCeti.isZLattice_lieExpLattice`
  are the same facts for the exponential of a commutative Lie group; they assume a Lie group
  structure on $`G`, which the results here do not require.
-/

public section

open Filter Topology Asymptotics

variable {G V : Type*} [AddCommGroup G] [TopologicalSpace G] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

namespace TauCeti

/-- The kernel of the exponential {lean}`chartExp ψ`, as a $`\mathbb{Z}`-submodule of {lean}`V`. -/
noncomputable abbrev chartExpLattice (ψ : V → G) : Submodule ℤ V :=
  (chartExp ψ).ker.toIntSubmodule

/-- Membership in the kernel {lean}`chartExpLattice ψ` of the exponential. -/
theorem mem_chartExpLattice {ψ : V → G} {v : V} : v ∈ chartExpLattice ψ ↔ chartExp ψ v = 0 :=
  AddMonoidHom.mem_ker

section Chart

/- The hypotheses on the chart, as in `TauCeti.tendsto_nsmul_chartExp`: `G` is compact, `φ 0 = 0`,
`ψ ∘ φ = id` near `0`, `φ` is continuous near `0`, `ψ` is continuous at `0`, and addition in the
chart satisfies `‖φ (ψ p + ψ q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`. -/
variable [IsTopologicalAddGroup G] [CompactSpace G] {φ : G → V} {ψ : V → G}
  (hφ0 : φ 0 = 0) (hψφ : ∀ᶠ x in 𝓝 (0 : G), ψ (φ x) = x)
  (hφ : ∀ᶠ x in 𝓝 (0 : G), ContinuousAt φ x) (hψ : ContinuousAt ψ 0)
  (hm : ∃ C : ℝ, ∀ᶠ x : V × V in 𝓝 0, ‖φ (ψ x.1 + ψ x.2) - x.1 - x.2‖ ≤ C * ‖x.1‖ * ‖x.2‖)
include hφ0 hψφ hφ hψ hm

/-- *A real normed space carrying a chart of a compact commutative topological group is
finite-dimensional*, for a chart $`(\varphi, \psi)` as in {name}`tendsto_nsmul_chartExp`. -/
theorem finiteDimensional_of_chart : FiniteDimensional ℝ V := by
  have hψ0 : ψ 0 = 0 := by simpa only [hφ0] using hψφ.self_of_nhds
  exact finiteDimensional_of_eventually_leftInverse hψ (by rwa [hψ0])
    (ChartExponential.eventually_φ_ψ hψ0 hm)

/-- *The exponential of a compact commutative group with one chart is an open map*, for a chart
as in {name}`tendsto_nsmul_chartExp`. -/
theorem isOpenMap_chartExp : IsOpenMap (chartExp ψ) := by
  have := finiteDimensional_of_chart hφ0 hψφ hφ hψ hm
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hs : HasStrictFDerivAt (fun v ↦ φ (chartExp ψ v))
      ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) 0 := by
    rw [ContinuousLinearEquiv.coe_refl]
    exact hasStrictFDerivAt_φ_chartExp hφ0 hψφ hφ hψ hm
  have hφt : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt, hφ0] using hφ.self_of_nhds
  -- by the inverse function theorem, `φ ∘ e` maps the neighbourhood filter of `0` onto itself
  have hmap : map (fun v ↦ φ (chartExp ψ v)) (𝓝 0) = 𝓝 0 := by
    rw [hs.map_nhds_eq_of_equiv, map_zero, hφ0]
  rw [IsTopologicalAddGroup.isOpenMap_iff_nhds_zero]
  calc 𝓝 (0 : G) ≤ map ψ (𝓝 0) := le_map_of_right_inverse hψφ hφt
    _ = map (ψ ∘ fun v ↦ φ (chartExp ψ v)) (𝓝 0) := by rw [← map_map, hmap]
    _ = map (chartExp ψ) (𝓝 0) := map_congr (eventually_ψ_φ_chartExp hφ0 hψφ hφ hψ hm)

/-- *The image of the exponential of a compact commutative group with one chart is the identity
component* of {lean}`G`, the connected component of $`0`, for a chart as in
{name}`tendsto_nsmul_chartExp`. -/
theorem range_chartExp : (chartExp ψ).range = AddSubgroup.connectedComponentOfZero G :=
  -- a continuous homomorphism with open range from the connected group `V`
  AddMonoidHom.range_eq_connectedComponentOfZero (continuous_chartExp hφ0 hψφ hφ hψ hm)
    (isOpenMap_chartExp hφ0 hψφ hφ hψ hm).isOpen_range
    (by rw [AddSubgroup.connectedComponentOfZero_eq_top, top_sup_eq])

/-- *The image of the exponential of a compact commutative group with one chart has finite
index*, for a chart as in {name}`tendsto_nsmul_chartExp`. -/
theorem finiteIndex_range_chartExp : (chartExp ψ).range.FiniteIndex := by
  -- the image is an open subgroup of a compact group
  have := AddSubgroup.quotient_finite_of_isOpen (chartExp ψ).range
    (isOpenMap_chartExp hφ0 hψφ hφ hψ hm).isOpen_range
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- *The kernel of the exponential of a compact commutative group with one chart is discrete*,
for a chart as in {name}`tendsto_nsmul_chartExp`. -/
theorem discreteTopology_ker_chartExp : DiscreteTopology (chartExp ψ).ker := by
  obtain ⟨C, -, hC⟩ := isBigO_iff'.1 (isBigO_φ_chartExp_sub hφ0 hψφ hφ hψ hm)
  obtain ⟨U, hU, hUopen, h0⟩ := eventually_nhds_iff.1 hC
  apply discreteTopology_of_isOpen_singleton_zero
  have hsingleton : ({0} : Set (chartExp ψ).ker) =
      Subtype.val ⁻¹' (U ∩ {v : V | C * ‖v‖ < 1}) := by
    ext ⟨v, hv⟩
    rw [AddMonoidHom.mem_ker] at hv
    simp only [Set.mem_singleton_iff, Set.mem_preimage, AddSubgroup.mk_eq_zero,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ by simp [h, h0], fun ⟨h₁, h₂⟩ ↦ ?_⟩
    -- `φ (e v) = φ 0 = 0`, so the bound on `φ (e v) - v` reads `‖v‖ ≤ C ‖v‖²`
    have h : ‖v‖ ≤ C * ‖v‖ ^ 2 := by
      simpa only [hv, hφ0, zero_sub, norm_neg, norm_pow, norm_norm] using hU v h₁
    -- otherwise `‖v‖ > 0` and `C ‖v‖ < 1` give `C ‖v‖² < ‖v‖`
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v, h₂])
  rw [hsingleton]
  exact (hUopen.inter (isOpen_lt (continuous_const.mul continuous_norm)
    continuous_const)).preimage continuous_subtypeVal

/-- *The quotient by the kernel of the exponential of a compact commutative group with one chart
is compact*, for a chart as in {name}`tendsto_nsmul_chartExp`. -/
theorem compactSpace_quotient_ker_chartExp : CompactSpace (V ⧸ (chartExp ψ).ker) :=
  AddMonoidHom.compactSpace_quotient_ker_of_isOpenMap _ (continuous_chartExp hφ0 hψφ hφ hψ hm)
    (isOpenMap_chartExp hφ0 hψφ hφ hψ hm)

/-- *The kernel of the exponential of a compact commutative group with one chart spans the
space* {lean}`V` over $`\mathbb{R}`, for a chart as in {name}`tendsto_nsmul_chartExp`. -/
theorem span_ker_chartExp_eq_top : Submodule.span ℝ ((chartExp ψ).ker : Set V) = ⊤ := by
  have := finiteDimensional_of_chart hφ0 hψφ hφ hψ hm
  have := compactSpace_quotient_ker_chartExp hφ0 hψφ hφ hψ hm
  exact AddSubgroup.span_eq_top_of_compactSpace_quotient _

/-- For a chart as in {name}`tendsto_nsmul_chartExp`, the $`\mathbb{Z}`-submodule
{lean}`chartExpLattice ψ` of {lean}`V` is discrete. -/
theorem discreteTopology_chartExpLattice : DiscreteTopology (chartExpLattice ψ) :=
  discreteTopology_ker_chartExp hφ0 hψφ hφ hψ hm

/-- *The kernel of the exponential of a compact commutative group with one chart is a full
lattice* in {lean}`V`, for a chart as in {name}`tendsto_nsmul_chartExp`. -/
theorem isZLattice_chartExpLattice :
    haveI := discreteTopology_chartExpLattice hφ0 hψφ hφ hψ hm
    IsZLattice ℝ (chartExpLattice ψ) :=
  haveI := discreteTopology_chartExpLattice hφ0 hψφ hφ hψ hm
  ⟨by
    rw [AddSubgroup.coe_toIntSubmodule]
    exact span_ker_chartExp_eq_top hφ0 hψφ hφ hψ hm⟩

end Chart

end TauCeti

end
