/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.PartialDiffeomorph
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.Flow.Straightening
import TauCeti.Topology.Algebra.Module.AddSMul
import scripts.DocRoles

set_option doc.verso true

/-!
# Straightening charts along a closed orbit

Let $`v` be a smooth vector field on a manifold $`M` modelled on a finite-dimensional space $`E`,
not vanishing at $`p`, as at every point of a closed orbit of least period $`T_0 > 0`
({name (scope := "TauCeti.Geometry.Manifold.Flow.RestPoint")}`TauCeti.apply_ne_zero_of_forall_flowOf_ne`).
Then a partial diffeomorphism $`\varphi` centred at $`p` carries $`v` to a constant field $`u`
({name}`TauCeti.exists_partialDiffeomorph_mfderiv_eq_const`). In such a chart the trajectories are
the lines $`z + t \cdot u` while they stay in the chart
({forward}`PartialDiffeomorph.flowOf_symm_eq_symm_add_smul`), and the trajectory of $`p` runs along
the axis $`\mathbb{R} \cdot u`: up to a short time $`\sigma < T_0` it is the image under
$`\varphi^{-1}` of the axis segment $`[0, \sigma] \cdot u`, which lies in a prescribed ball around
$`0` ({forward}`TauCeti.exists_partialDiffeomorph_axis`).

These charts are where the flow-box perturbations of the Kupka–Smale argument are built: a field on
$`E` perturbing $`u` near the axis segment is transplanted through $`\varphi` to $`M`, and its flow
is read off through $`\varphi` as long as the trajectories stay in the target of $`\varphi`
({forward}`TauCeti.flowOf_eq_symm_smul_of_axis`).

## Main results

* {forward}`TauCeti.flowOf_eq_symm_smul_of_axis`: a trajectory running along the axis in a chart,
  and the derivative of its time map, read on the manifold.
* {forward}`PartialDiffeomorph.flowOf_symm_eq_symm_add_smul`: in a straightening chart the
  trajectories are straight lines.
* {forward}`TauCeti.exists_partialDiffeomorph_axis`: a centred straightening chart along the
  trajectory of a non-rest point.

## References

* M. M. Peixoto, _On an approximation theorem of Kupka and Smale_, J. Differential Equations 3
  (1967), 214–227, §2 (flow boxes along closed orbits).
* J. Palis, W. de Melo, _Geometric Theory of Dynamical Systems_, Springer 1982, Chapter 3, §§3–4.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T₀ : ℝ} {u : E}

variable [FiniteDimensional ℝ E] {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- *A trajectory along the axis, read through a centred partial diffeomorphism.* Let {lean}`φ` be a
partial diffeomorphism with {lean}`φ p = 0`, carrying a $`C^1` field {lean}`w` on {lean}`M` to a
$`C^1` field {lean}`F` on {lean}`E` whose trajectory through $`0` runs along the axis segment
$`[0, \sigma] \cdot u` inside the target of {lean}`φ`. Then up to time {lean}`σ` the trajectory of
{lean}`w` through {lean}`p` is the image of that segment under $`\varphi^{-1}`, and if the
time-{lean}`σ` map of {lean}`F` has derivative {lean}`L` at $`0`, then that of {lean}`w` has
derivative $`d\varphi^{-1} \circ L \circ d\varphi_p` at {lean}`p`. -/
theorem flowOf_eq_symm_smul_of_axis [IsManifold I 1 M] [BoundarylessManifold I M]
    {n : ℕ∞ω} (hn : n ≠ 0) (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E n) {p : M}
    (hpφ : p ∈ φ.source) (hφp : φ p = 0) {w : (x : M) → TangentSpace I x} {F : E → E}
    (hw : CMDiff 1 (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)))
    (hF : CMDiff 1 (fun z : E ↦ (⟨z, F z⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hrel : ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (w y) = F (φ y)) {σ : ℝ} (hσ : 0 ≤ σ)
    (htarget : ∀ t ∈ Icc 0 σ, t • u ∈ φ.target)
    (haxis : ∀ t ∈ Icc 0 σ, (t, (0 : E)) ∈ flowDomain (I := 𝓘(ℝ, E)) F ∧
      flowOf (I := 𝓘(ℝ, E)) F t 0 = t • u)
    {L : E →L[ℝ] E} (hL : HasFDerivAt (flowOf (I := 𝓘(ℝ, E)) F σ) L 0) :
    (∀ t ∈ Icc 0 σ, (t, p) ∈ flowDomain w ∧ flowOf w t p = φ.symm (t • u)) ∧
      ∀ ξ : TangentSpace I p, @Eq E (mfderiv I I (flowOf w σ) p ξ)
        (mfderiv 𝓘(ℝ, E) I φ.symm (σ • u) (L (mfderiv I 𝓘(ℝ, E) φ p ξ))) := by
  have htgt {t : ℝ} (ht : t ∈ Icc 0 σ) :
      ∀ s ∈ uIcc 0 t, flowOf (I := 𝓘(ℝ, E)) F s (φ p) ∈ φ.target := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    have hsσ : s ∈ Icc 0 σ := ⟨hs.1, hs.2.trans ht.2⟩
    rw [hφp, (haxis s hsσ).2]
    exact htarget s hsσ
  refine ⟨fun t ht ↦ ?_, fun ξ ↦ ?_⟩
  · have h := φ.flowOf_eq_symm_flowOf hn hw hF hrel hpφ (hφp ▸ (haxis t ht).1) (htgt ht)
    rwa [hφp, (haxis t ht).2] at h
  · have hσσ : σ ∈ Icc 0 σ := ⟨hσ, le_rfl⟩
    rw [(φ.hasMFDerivAt_flowOf hn hw hF hrel hpφ (hφp ▸ (haxis σ hσσ).1) (htgt hσσ)
      (hφp ▸ hL.hasMFDerivAt)).mfderiv, hφp, (haxis σ hσσ).2]
    -- The rewrites only changed the base points of tangent spaces, which are all definitionally
    -- `E`, so the two sides agree by `rfl`.
    rfl

/-- *Trajectories in a straightening chart.* Let a partial diffeomorphism {lean}`φ` onto an open
subset of the model space carry a $`C^1` vector field {lean}`v` to the constant field {lean}`u`. If
the segment from {lean}`z` to $`z + t \cdot u`, with $`t \ge 0`, lies in the target of {lean}`φ`,
then the trajectory of $`\varphi^{-1} z` is defined up to time {lean}`t` and its time-{lean}`t`
point is $`\varphi^{-1} (z + t \cdot u)`. -/
theorem _root_.PartialDiffeomorph.flowOf_symm_eq_symm_add_smul [IsManifold I 1 M]
    [BoundarylessManifold I M] {n : ℕ∞ω} (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E n) (hn : n ≠ 0)
    {v : (x : M) → TangentSpace I x} (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hφv : ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) {t : ℝ} (ht : 0 ≤ t)
    {z : E} (hz : ∀ s ∈ Icc 0 t, z + s • u ∈ φ.target) :
    (t, φ.symm z) ∈ flowDomain v ∧ flowOf v t (φ.symm z) = φ.symm (z + t • u) := by
  have hz0 : z ∈ φ.target := by simpa using hz 0 ⟨le_rfl, ht⟩
  have h := φ.flowOf_eq_symm_flowOf hn hv (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const)
    hφv (φ.map_target hz0) ((isCompleteVectorField_const u).mem_flowDomain t _) fun s hs ↦ by
      rw [φ.right_inv hz0, flowOf_const]
      rw [uIcc_of_le ht] at hs
      exact hz s hs
  rwa [φ.right_inv hz0, flowOf_const] at h

variable [I.Boundaryless] [IsManifold I ∞ M]

/-- *A centred straightening chart along a trajectory.* Let {lean}`v` be a smooth field with
{lean}`v p ≠ 0`, let $`T_0 > 0`, and let {lean}`N` be a neighbourhood of {lean}`p`. There are a
smooth partial diffeomorphism $`\varphi` with $`\varphi p = 0` carrying {lean}`v` to a constant
field $`u`, a functional $`\mathcal{l}` with $`\mathcal{l} u = 1`, a ball {forward_lean}`ball 0 r`
in the target of $`\varphi` which $`\varphi^{-1}` maps into the interior of {lean}`N`, and a time
$`0 < \sigma < T_0` such that the axis segment $`[0, \sigma] \cdot u` lies in the ball and
$`\varphi^{-1}` carries it onto the trajectory of {lean}`p` up to time $`\sigma`, the time-$`\sigma`
map of {lean}`v` having derivative $`d\varphi^{-1} \circ d\varphi_p` at {lean}`p`. For a trajectory
that does not return to {lean}`p` in $`(0, T_0)`, as on a closed orbit of least period {lean}`T₀`,
{name (scope := "TauCeti.Geometry.Manifold.Flow.RestPoint")}`TauCeti.apply_ne_zero_of_forall_flowOf_ne`
gives {lean}`v p ≠ 0`. -/
theorem exists_partialDiffeomorph_axis {v : (x : M) → TangentSpace I x} {p : M}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (hvp : v p ≠ 0)
    (hT₀ : 0 < T₀) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (u : E) (ℓ : StrongDual ℝ E) (r σ : ℝ),
      p ∈ φ.source ∧ φ p = 0 ∧ ℓ u = 1 ∧ (∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) ∧
      ball (0 : E) r ⊆ φ.target ∩ φ.symm ⁻¹' interior N ∧ 0 < σ ∧ σ < T₀ ∧
      (∀ τ ∈ Icc 0 σ, τ • u ∈ ball (0 : E) r) ∧
      (∀ t ∈ Icc 0 σ, (t, p) ∈ flowDomain v ∧ flowOf v t p = φ.symm (t • u)) ∧
      ∀ ξ : TangentSpace I p, @Eq E (mfderiv I I (flowOf v σ) p ξ)
        (mfderiv 𝓘(ℝ, E) I φ.symm (σ • u) (mfderiv I 𝓘(ℝ, E) φ p ξ)) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  -- A partial diffeomorphism `φ` centred at `p` carries `v` to a constant field `u`.
  obtain ⟨φ, u, hpφ, hφp, hu, hφv⟩ := exists_partialDiffeomorph_mfderiv_eq_const (m := ⊤)
    (n := ∞) le_top (by simp) hv.contMDiffOn univ_mem hvp
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu
  -- A ball around `0 = φ p` in the target of `φ`, which `φ⁻¹` maps into the interior of `N`.
  have hO : φ.target ∩ φ.symm ⁻¹' interior N ∈ 𝓝 (0 : E) := by
    refine (φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage φ.symm.open_source
      isOpen_interior).mem_nhds ⟨hφp ▸ φ.map_source hpφ, ?_⟩
    rw [mem_preimage, ← hφp, PartialDiffeomorph.symm_toPartialEquiv, φ.left_inv hpφ]
    exact mem_interior_iff_mem_nhds.2 hN
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨σ, hball, hσ, hσT⟩ :=
    ((eventually_nhdsGT_forall_Icc_smul_mem (ball_mem_nhds 0 hr) u).and (Ioo_mem_nhdsGT hT₀)).exists
  -- In `φ`, the flow of `v` is translation along `u`.
  obtain ⟨hv_axis, hv_deriv⟩ := flowOf_eq_symm_smul_of_axis (by simp) φ hpφ hφp hv1
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const) hφv hσ.le
    (fun t ht ↦ (hrO (hball t ht)).1) (fun t _ ↦ ⟨(isCompleteVectorField_const u).mem_flowDomain
      t 0, by rw [flowOf_const, zero_add]⟩) (L := ContinuousLinearMap.id ℝ E)
    (by rw [funext (flowOf_const u σ)]; exact (hasFDerivAt_id (0 : E)).add_const (σ • u))
  exact ⟨φ, u, ℓ, r, σ, hpφ, hφp, hℓ, hφv, hrO, hσ, hσT, hball, hv_axis, hv_deriv⟩

end TauCeti
