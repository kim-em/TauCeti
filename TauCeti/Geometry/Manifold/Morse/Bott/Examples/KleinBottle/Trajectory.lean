/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.ShearedTorus
public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.KleinBottle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The trajectories of $`\cos \theta` on the Klein bottle

On the Klein bottle $`K = (\mathbb{R} \times S^1) / ((t + 1, z) \sim (t, \operatorname{conj}(z)))`
({name}`TauCeti.KleinBottle`), write $`[t, \theta]` for the point $`[t, e^{i\theta}]`
({name}`TauCeti.KleinBottle.mkAngle`, defined with the Klein bottle in
{module}`TauCeti.Geometry.Manifold.Instances.KleinBottle`). The height function
$`[t, \theta] \mapsto \cos \theta` ({name}`TauCeti.KleinBottle.height`) is Morse–Bott, with the
maximum circle $`C_1 = \{\theta = 0\}`, whose negative normal line is the Möbius line, and the
minimum circle $`C_0 = \{\theta = \pi\}`. This file describes its trajectories for a product metric
$`h(\theta)\, d\theta^2 + dt^2` with $`h` even, $`2\pi`-periodic and positive, and shows that the
trajectories from $`C_1` to $`C_0` form a circle $`\mathbb{R} / 2\mathbb{Z}`, the connected double
cover of $`C_1 = \mathbb{R} / \mathbb{Z}`.

The work takes place on the cover $`\mathbb{R} \times \mathbb{R}` with coordinates $`(\theta, t)`,
where the negative gradient of $`\cos \theta` for the metric is the field
$`(\sin \theta / h(\theta))\, \partial_\theta` of {forward_lean}`TauCeti.shearedTorusField h 0`, the
sheared torus of {module}`TauCeti.Analysis.Calculus.Morse.ShearedTorus` without shear. The covering
map is $`(\theta, t) \mapsto [t, \theta]`.

* *The seam.* The identification $`[t + 1, \theta] = [t, -\theta]`
  ({name}`TauCeti.KleinBottle.mkAngle_add_one`) is a symmetry of the metric exactly because $`h` is
  even. More generally, for an even coefficient $`h` and an odd shear $`a`, the seam
  $`(\theta, t) \mapsto (-\theta, t + c)` carries integral curves of the sheared field to integral
  curves ({name}`TauCeti.hasDerivAt_neg_fst_prodMk_snd_add_shearedTorusField`). So the integral
  curves of the cover are permuted by the deck transformations of the Klein bottle, and the
  trajectories through the upper half $`0 < \theta < \pi` and the lower half $`-\pi < \theta < 0` of
  the cover are exchanged by the seam: the upper trajectory through $`(\theta, t)` and the lower
  trajectory through $`(-\theta, t - 1)` have the same image in $`K`
  ({name}`TauCeti.KleinBottle.mkAngle_sub_one_neg`).
* *Trajectories keep $`t` constant.* Without shear the coordinate $`t` is constant along every
  trajectory ({name}`TauCeti.snd_eq_of_hasDerivAt_shearedTorusField`), so a trajectory through
  $`[t, \theta]` with $`0 < \theta < \pi` runs from $`[t, 0] \in C_1` to $`[t, \pi] \in C_0`
  ({forward}`TauCeti.KleinBottle.tendsto_atBot_mkAngle_of_mem_Ioo_zero_pi`,
  {forward}`TauCeti.KleinBottle.tendsto_atTop_mkAngle_of_mem_Ioo_zero_pi`), and one through the
  lower half runs from $`[t, 0]` to $`[t, -\pi] = [t, \pi]`.
* *The level slice.* The level $`\{\operatorname{height} = 0\}`, which every trajectory from $`C_1`
  to $`C_0` crosses, is the circle $`\mathbb{R} / 2\mathbb{Z}`, embedded by
  $`[s] \mapsto [s, \pi / 2]` ({forward}`TauCeti.KleinBottle.levelSlice`,
  {forward}`TauCeti.KleinBottle.isClosedEmbedding_levelSlice`,
  {forward}`TauCeti.KleinBottle.range_levelSlice`): the point $`[s + 1, \pi / 2]` is
  $`[s, -\pi / 2]`, on the other side of $`C_1`, and only $`[s + 2, \pi / 2]` returns to
  $`[s, \pi / 2]`. More precisely, every point of $`K` off the two critical circles has a unique
  representative $`[t, \theta]` with $`0 < \theta < \pi` up to $`t \mapsto t + 2`, that is, a unique
  angle $`\theta` and a unique class $`[t] \in \mathbb{R} / 2\mathbb{Z}`
  ({name}`TauCeti.KleinBottle.mkAngle_eq_mkAngle_iff_of_mem_Ioo`).
* *The trajectory space.* Let $`\gamma s` be integral curves through $`(\pi / 2, s)`. Every point of
  $`K` off the critical circles lies on the image of $`\gamma s` for exactly one $`s` modulo $`2`
  ({forward}`TauCeti.KleinBottle.existsUnique_mkAngle_eq_of_height_mem_Ioo`). The trajectory of
  $`\gamma s` starts at $`[s, 0]` on $`C_1` and ends at $`[s, \pi]` on $`C_0`, so both endpoint maps
  are the double cover $`\mathbb{R} / 2\mathbb{Z} \to \mathbb{R} / \mathbb{Z}`, $`[s] \mapsto [s]`,
  after identifying both critical circles with $`\mathbb{R} / \mathbb{Z}` through
  {name}`TauCeti.KleinBottle.criticalCircle`.

*Signs.* Over a short arc of $`C_1` around $`[s, 0]`, the two sheets of this double cover are the
images of $`\gamma s` and of $`\gamma (s + 1)`; by the seam, the second is the lower trajectory
through $`(-\pi / 2, s)` of the cover. Read in the chart of the cover near $`(0, s)`, with the frame
$`\partial_\theta` of the negative normal line of $`C_1`, the first leaves $`C_1` in the direction
$`+\partial_\theta` and the second in the direction $`-\partial_\theta`, since $`\theta` keeps its
sign along each trajectory ({name}`TauCeti.fst_mem_Ioo_of_hasDerivAt_shearedTorusField`). Their
endpoint contributions to the trajectory correspondence $`C_*(C_1; o(\nu^-)) \to C_*(C_0)` therefore
have opposite signs and cancel, which is why the finite Bott model
{name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Examples.CircleMappingTorus.Basic")}`TauCeti.BottChainData.circleMappingTorus`
has no correspondence from $`C_1` to $`C_0`. The comparison with geometric chains or currents, which
turns these observations into the vanishing of the correspondence on chains, is not formalized here.
The descent of the metric and of the field to the Klein bottle itself is
{module -checked}`TauCeti.Geometry.Manifold.Morse.Bott.Examples.KleinBottle.Gradient`.

## Main definitions

* {forward}`TauCeti.KleinBottle.levelSlice`: the level $`\{\operatorname{height} = 0\}` parametrized
  by $`\mathbb{R} / 2\mathbb{Z}`.

## Main results

* {forward}`TauCeti.KleinBottle.isClosedEmbedding_levelSlice`,
  {forward}`TauCeti.KleinBottle.range_levelSlice`: the level slice is a circle
  $`\mathbb{R} / 2\mathbb{Z}`.
* {forward}`TauCeti.KleinBottle.tendsto_atBot_mkAngle_of_mem_Ioo_zero_pi` and its siblings: the
  endpoints of the trajectories.
* {forward}`TauCeti.KleinBottle.existsUnique_mkAngle_eq_of_height_mem_Ioo`: the trajectories from
  $`C_1` to $`C_0` are parametrized by $`\mathbb{R} / 2\mathbb{Z}`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2 (Morse–Bott homology and its orientation local systems).
* A. Banyaga and D. Hurtubise, _Lectures on Morse homology_, Kluwer Texts in the Mathematical
  Sciences 29, Springer, 2004, Chapter 6 (trajectory spaces between critical submanifolds).
-/

public section

noncomputable section

open Real Set Filter Topology Function Metric

namespace TauCeti

namespace KleinBottle

attribute [local instance] finrank_real_complex_fact'

/-! ### The level slice -/

/-- *The level slice* $`\{\operatorname{height} = 0\}` of the Klein bottle, parametrized by
$`\mathbb{R} / 2\mathbb{Z}`: $`[s] \mapsto [s, e^{i\pi/2}]`. It is well defined since going twice
around the base is the identity. -/
def levelSlice : AddCircle (2 : ℝ) → KleinBottle :=
  (periodic_mkAngle (π / 2)).lift

@[simp]
theorem levelSlice_coe (s : ℝ) : levelSlice s = mkAngle s (π / 2) :=
  (periodic_mkAngle (π / 2)).lift_coe s

private theorem pi_div_two_mem_Ioo : π / 2 ∈ Ioo 0 π :=
  ⟨by positivity, by linarith [pi_pos]⟩

/-- Going once around the base moves the level slice to the other side of the maximum circle:
$`[s + 1, \pi / 2] = [s, -\pi / 2]`. -/
theorem levelSlice_coe_add_one (s : ℝ) : levelSlice ((s + 1 : ℝ)) = mkAngle s (-(π / 2)) := by
  rw [levelSlice_coe, mkAngle_add_one]

theorem levelSlice_injective : Injective levelSlice := by
  intro x y hxy
  induction x using QuotientAddGroup.induction_on with | H s => ?_
  induction y using QuotientAddGroup.induction_on with | H s' => ?_
  rw [levelSlice_coe, levelSlice_coe,
    mkAngle_eq_mkAngle_iff_of_mem_Ioo pi_div_two_mem_Ioo pi_div_two_mem_Ioo] at hxy
  exact hxy.2

theorem continuous_levelSlice : Continuous levelSlice :=
  (continuous_mkAngle.comp (continuous_const.prodMk continuous_id)).quotient_liftOn' _

/-- The level slice is a circle $`\mathbb{R} / 2\mathbb{Z}` embedded in the Klein bottle. -/
theorem isClosedEmbedding_levelSlice : Topology.IsClosedEmbedding levelSlice :=
  haveI : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  continuous_levelSlice.isClosedEmbedding levelSlice_injective

/-- *The level slice is the level $`\{\operatorname{height} = 0\}`.* -/
theorem range_levelSlice : range levelSlice = height ⁻¹' {0} := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    induction y using QuotientAddGroup.induction_on with | H s => ?_
    simp
  · obtain ⟨t, θ, hθ, rfl⟩ := exists_mkAngle_eq x
    have hcos : cos θ = cos (π / 2) := by
      simpa [cos_pi_div_two] using hx
    have : θ = π / 2 := injOn_cos hθ (Ioo_subset_Icc_self pi_div_two_mem_Ioo) hcos
    exact ⟨t, by rw [levelSlice_coe, this]⟩

/-! ### Trajectories of the product metric -/

section Trajectory

variable {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hhp : Periodic h (2 * π)) (hpos : ∀ θ, 0 < h θ)
include hh hhp hpos

variable {γ : ℝ → ℝ × ℝ}

/-- *The source of a trajectory through the upper half.* For the product metric
$`h(\theta)\, d\theta^2 + dt^2`, the trajectory of the cover through $`(\theta, t)` with
$`0 < \theta < \pi` starts on the maximum circle at $`[t, 0]`. -/
theorem tendsto_atBot_mkAngle_of_mem_Ioo_zero_pi
    (hγ : ∀ t, HasDerivAt γ (shearedTorusField h 0 (γ t)) t) (h0 : (γ 0).1 ∈ Ioo 0 π) :
    Tendsto (fun t ↦ mkAngle (γ t).2 (γ t).1) atBot
      (𝓝 (criticalCircle 1 (.inl rfl) (γ 0).2)) := by
  have hlim := tendsto_atBot_of_hasDerivAt_shearedTorusField_of_mem_Ioo_zero_pi hh hhp hpos
    (a := 0) continuous_const hγ h0
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, sub_zero] at hlim
  rw [← mkAngle_zero]
  exact (continuous_mkAngle.tendsto (0, (γ 0).2)).comp hlim

/-- *The target of a trajectory through the upper half.* It ends on the minimum circle at
$`[t, \pi]`. -/
theorem tendsto_atTop_mkAngle_of_mem_Ioo_zero_pi
    (hγ : ∀ t, HasDerivAt γ (shearedTorusField h 0 (γ t)) t) (h0 : (γ 0).1 ∈ Ioo 0 π) :
    Tendsto (fun t ↦ mkAngle (γ t).2 (γ t).1) atTop
      (𝓝 (criticalCircle (-1) (.inr rfl) (γ 0).2)) := by
  have hlim := tendsto_atTop_of_hasDerivAt_shearedTorusField_of_mem_Ioo_zero_pi hh hhp hpos
    (a := 0) continuous_const hγ h0
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, sub_zero, add_zero] at hlim
  rw [← mkAngle_pi]
  exact (continuous_mkAngle.tendsto (π, (γ 0).2)).comp hlim

/-- *The source of a trajectory through the lower half.* The trajectory of the cover through
$`(\theta, t)` with $`-\pi < \theta < 0` also starts at $`[t, 0]`. -/
theorem tendsto_atBot_mkAngle_of_mem_Ioo_neg_pi_zero
    (hγ : ∀ t, HasDerivAt γ (shearedTorusField h 0 (γ t)) t) (h0 : (γ 0).1 ∈ Ioo (-π) 0) :
    Tendsto (fun t ↦ mkAngle (γ t).2 (γ t).1) atBot
      (𝓝 (criticalCircle 1 (.inl rfl) (γ 0).2)) := by
  have hlim := tendsto_atBot_of_hasDerivAt_shearedTorusField_of_mem_Ioo_neg_pi_zero hh hhp hpos
    (a := 0) continuous_const hγ h0
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, sub_zero] at hlim
  rw [← mkAngle_zero]
  exact (continuous_mkAngle.tendsto (0, (γ 0).2)).comp hlim

/-- *The target of a trajectory through the lower half.* It ends at $`[t, -\pi] = [t, \pi]`. -/
theorem tendsto_atTop_mkAngle_of_mem_Ioo_neg_pi_zero
    (hγ : ∀ t, HasDerivAt γ (shearedTorusField h 0 (γ t)) t) (h0 : (γ 0).1 ∈ Ioo (-π) 0) :
    Tendsto (fun t ↦ mkAngle (γ t).2 (γ t).1) atTop
      (𝓝 (criticalCircle (-1) (.inr rfl) (γ 0).2)) := by
  have hlim := tendsto_atTop_of_hasDerivAt_shearedTorusField_of_mem_Ioo_neg_pi_zero hh hhp hpos
    (a := 0) continuous_const hγ h0
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, sub_zero] at hlim
  rw [← mkAngle_neg_pi]
  exact (continuous_mkAngle.tendsto (-π, (γ 0).2)).comp hlim

/-- *The trajectories from $`C_1` to $`C_0` form the circle $`\mathbb{R} / 2\mathbb{Z}`.* Let
$`\gamma s` be an integral curve of the cover through $`(\pi / 2, s)`, so that its image in the
Klein bottle passes through {forward_lean}`levelSlice s` and runs from $`[s, 0] \in C_1` to
$`[s, \pi] \in C_0`. Every point {lean}`x` of the Klein bottle off the two critical circles lies on
the image of $`\gamma s` for exactly one $`s` modulo $`2`. Both endpoint maps $`[s] \mapsto [s]` are
therefore the connected double cover $`\mathbb{R} / 2\mathbb{Z} \to \mathbb{R} / \mathbb{Z}`. -/
theorem existsUnique_mkAngle_eq_of_height_mem_Ioo (γ : ℝ → ℝ → ℝ × ℝ)
    (hγ : ∀ s t, HasDerivAt (γ s) (shearedTorusField h 0 (γ s t)) t)
    (hγ0 : ∀ s, γ s 0 = (π / 2, s)) {x : KleinBottle} (hx : height x ∈ Ioo (-1) 1) :
    ∃! p : AddCircle (2 : ℝ), ∃ s : ℝ, (s : AddCircle (2 : ℝ)) = p ∧
      ∃ τ, mkAngle (γ s τ).2 (γ s τ).1 = x := by
  have hmem (s : ℝ) : (γ s 0).1 ∈ Ioo 0 π := by rw [hγ0]; exact pi_div_two_mem_Ioo
  have hsnd (s τ : ℝ) : (γ s τ).2 = s := by
    rw [snd_eq_of_hasDerivAt_shearedTorusField (hγ s) fun _ _ ↦ rfl, hγ0]
  have hfst (s τ : ℝ) : (γ s τ).1 ∈ Ioo 0 π :=
    fst_mem_Ioo_of_hasDerivAt_shearedTorusField hh hhp hpos (hγ s) sin_zero sin_pi (hmem s) τ
  obtain ⟨t, θ, hθ, rfl⟩ := exists_mkAngle_eq x
  have hθ' : θ ∈ Ioo 0 π := by
    rw [height_mkAngle] at hx
    refine ⟨hθ.1.lt_of_ne ?_, hθ.2.lt_of_ne ?_⟩
    · rintro rfl
      simp at hx
    · rintro rfl
      simp at hx
  refine ⟨t, ⟨t, rfl, ?_⟩, ?_⟩
  · obtain ⟨τ, hτ⟩ :=
      exists_fst_eq_of_hasDerivAt_shearedTorusField_of_mem_Ioo_zero_pi hh hhp hpos (hγ t)
        (hmem t) hθ'
    exact ⟨τ, by rw [hτ, hsnd]⟩
  · rintro p ⟨s, rfl, τ, hτ⟩
    rw [hsnd, mkAngle_eq_mkAngle_iff_of_mem_Ioo (hfst s τ) hθ'] at hτ
    exact hτ.2

end Trajectory

end KleinBottle

end TauCeti
