/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniqueness for the exterior Dirichlet problem

On an unbounded closed set the weak maximum principle for the Laplacian fails without a condition at
infinity: $`\log \|x\|` is harmonic outside the unit disc of the plane and vanishes on the unit
circle. {name}`TauCeti.le_of_laplacian_nonneg_of_eventually_le_add_mul` proves it for an arbitrary
closed set $`K`, compact or not, when the function grows more slowly at infinity than a
superharmonic barrier $`h`, and {name}`TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_isLittleO`
deduces uniqueness for the Dirichlet problem on $`K`; with $`h = 1` it is enough that the difference
of two solutions tends to $`0` at infinity
({name}`TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_tendsto`). This file takes
$`h = \log \|x - a\|`, in the plane and for a point $`a` outside $`K`: there it is enough that the
difference is $`o(\log \|x - a\|)` at infinity, for example that it is bounded.

For the complement of an open set $`\Omega` these are the uniqueness theorems for the exterior
Dirichlet problem. No regularity of $`\operatorname{frontier}(\Omega)` is needed. Neither is
boundedness of $`\Omega`: the conditions at infinity concern only the points of $`\Omega^c`, and are
void if $`\Omega^c` is bounded.

## Main results

* {forward}`TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_isLittleO_log`: uniqueness in the
  plane when the difference is $`o(\log \|x - a\|)`, where $`a` is outside the set.
* {forward}`TauCeti.eqOn_compl_of_harmonicOnNhd_of_eqOn_frontier_of_tendsto`,
  {forward}`TauCeti.eqOn_compl_of_harmonicOnNhd_of_eqOn_frontier_of_isBounded`: *uniqueness for the
  exterior Dirichlet problem*, for functions with a common limit at infinity in every positive
  dimension, and for bounded functions in the plane.

## References

* R. Kress, _Linear Integral Equations_, 3rd ed., Applied Mathematical Sciences *82*, Springer,
  2014, Theorem 6.12, pp. 85-86. Kress argues in the plane with the mean value property; here both
  cases follow from the maximum principle with a barrier.
-/

public section

namespace TauCeti

open Asymptotics Filter InnerProductSpace Module Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K Ω : Set E}

/-- *Uniqueness for the Dirichlet problem on a closed set of the plane, with sublogarithmic growth
at infinity.* Let {lean}`E` have dimension two. Two functions harmonic on the interior of a closed
set {lean}`K`, continuous on {lean}`K` and equal on {lean}`frontier K`, whose difference is
$`o(\log \|x - a\|)` at infinity in {lean}`K` for some point {lean}`a` outside {lean}`K`, are equal
on {lean}`K`. The function $`\log \|x - a\|` itself, on the complement of the open unit disc about
{lean}`a`, shows that the rate cannot be improved. -/
theorem eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_isLittleO_log (hE : finrank ℝ E = 2)
    {f g : E → F} {a : E} (ha : a ∉ K) (hK : IsClosed K) (hfc : ContinuousOn f K)
    (hgc : ContinuousOn g K) (hf : HarmonicOnNhd f (interior K))
    (hg : HarmonicOnNhd g (interior K)) (hbdry : EqOn f g (frontier K))
    (hfg : (f - g) =o[cocompact E ⊓ 𝓟 K] fun x ↦ Real.log ‖x - a‖) : EqOn f g K := by
  have : Nontrivial E := nontrivial_of_finrank_eq_succ hE
  have hlog : HarmonicOnNhd (fun x ↦ Real.log ‖x - a‖) (interior K) :=
    (harmonicOnNhd_log_norm_sub_of_finrank_eq_two hE a).mono
      (subset_compl_singleton_iff.2 fun h ↦ ha (interior_subset h))
  refine eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_isLittleO hK hfc hgc hf hg hbdry ?_
    (fun x hx ↦ (hlog x hx).1) (fun x hx ↦ (hlog x hx).2.self_of_nhds.le) ?_ hfg
  · exact fun x hx ↦ (harmonicAt_log_norm_sub_of_finrank_eq_two hE
      (ne_of_mem_of_not_mem hx ha)).1.continuousAt.continuousWithinAt
  · filter_upwards [((tendsto_dist_right_cocompact_atTop a).eventually_ge_atTop 1).filter_mono
      inf_le_left] with x hx
    exact Real.log_nonneg (by rwa [← dist_eq_norm])

/-- *Uniqueness for the exterior Dirichlet problem.* Let {lean}`Ω` be an open set in a Euclidean
space of positive dimension. Two functions harmonic outside {lean}`closure Ω`, continuous on
$`\Omega^c`, equal on {lean}`frontier Ω` and with the same limit at infinity in $`\Omega^c` are
equal on $`\Omega^c`. In particular, such a function which vanishes on {lean}`frontier Ω` and at
infinity is zero. -/
theorem eqOn_compl_of_harmonicOnNhd_of_eqOn_frontier_of_tendsto [Nontrivial E] {f g : E → F}
    {c : F} (hΩ : IsOpen Ω) (hfc : ContinuousOn f Ωᶜ) (hgc : ContinuousOn g Ωᶜ)
    (hf : HarmonicOnNhd f (closure Ω)ᶜ) (hg : HarmonicOnNhd g (closure Ω)ᶜ)
    (hbdry : EqOn f g (frontier Ω)) (hfl : Tendsto f (cocompact E ⊓ 𝓟 Ωᶜ) (𝓝 c))
    (hgl : Tendsto g (cocompact E ⊓ 𝓟 Ωᶜ) (𝓝 c)) : EqOn f g Ωᶜ := by
  rw [← interior_compl] at hf hg
  rw [← frontier_compl] at hbdry
  exact eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_tendsto hΩ.isClosed_compl hfc hgc hf hg hbdry
    (by simpa [Pi.sub_def] using hfl.sub hgl)

/-- *Uniqueness for the exterior Dirichlet problem in the plane.* Let {lean}`Ω` be a nonempty open
set in a Euclidean plane. Two bounded functions on $`\Omega^c` which are harmonic outside
{lean}`closure Ω`, continuous on $`\Omega^c` and equal on {lean}`frontier Ω` are equal on
$`\Omega^c`. In particular, such a function which vanishes on {lean}`frontier Ω` is zero. -/
theorem eqOn_compl_of_harmonicOnNhd_of_eqOn_frontier_of_isBounded (hE : finrank ℝ E = 2)
    {f g : E → F} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hfc : ContinuousOn f Ωᶜ)
    (hgc : ContinuousOn g Ωᶜ) (hf : HarmonicOnNhd f (closure Ω)ᶜ)
    (hg : HarmonicOnNhd g (closure Ω)ᶜ) (hbdry : EqOn f g (frontier Ω))
    (hfb : Bornology.IsBounded (f '' Ωᶜ)) (hgb : Bornology.IsBounded (g '' Ωᶜ)) :
    EqOn f g Ωᶜ := by
  obtain ⟨a, ha⟩ := hne
  rw [← interior_compl] at hf hg
  rw [← frontier_compl] at hbdry
  refine eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_isLittleO_log hE (notMem_compl_iff.2 ha)
    hΩ.isClosed_compl hfc hgc hf hg hbdry ?_
  have hO {u : E → F} (hu : Bornology.IsBounded (u '' Ωᶜ)) :
      u =O[cocompact E ⊓ 𝓟 Ωᶜ] fun _ ↦ (1 : ℝ) := by
    obtain ⟨C, hC⟩ := hu.exists_norm_le
    refine .of_bound C ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with x hx
    simpa using hC _ (mem_image_of_mem u hx)
  refine ((hO hfb).sub (hO hgb)).trans_isLittleO ((isLittleO_const_left.2 (.inr ?_)).mono
    inf_le_left)
  simpa only [dist_eq_norm, Function.comp_def] using tendsto_norm_atTop_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_dist_right_cocompact_atTop a))

end TauCeti
