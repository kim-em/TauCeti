/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Pseudodifferential.Manifold.Parametrix
import TauCeti.Geometry.Manifold.Sobolev.ChartReading
import scripts.DocRoles

set_option doc.verso true

/-!
# Rellich compactness and finite-dimensional kernels on a compact manifold

Let $`M` be a manifold modelled on $`\mathbb{R}^n`. A complex-valued smooth function $`u` on $`M` is
read in a chart $`e` of the maximal atlas through a cutoff $`\psi` as the Schwartz function
$`\psi \cdot (u \circ e^{-1})` ({name}`OpenPartialHomeomorph.cutoffPushforwardSchwartz`). For
finitely many charts $`e'_i` and cutoffs $`\psi_i` whose readings $`\Psi_i = \psi_i \circ e'_i` on
$`M` add up to $`1`, which exist on a compact manifold
({name}`IsCompact.exists_sum_cutoffPullback_eq_one`), the sum
$`\sum_i \|\psi_i \cdot (u \circ e'^{-1}_i)\|_{H^s}` is a norm defining $`H^s(M)` up to equivalence,
as in Taylor. It is a norm on the smooth functions: a function all of whose readings vanish is zero,
since $`u = \sum_i \Psi_i u`
({name}`OpenPartialHomeomorph.eq_zero_of_forall_cutoffPushforwardSchwartz_eq_zero`).

*Rellich's theorem for pseudodifferential operators.* If $`P` is a classical pseudodifferential
operator of order $`m` ({name}`TauCeti.classicalPseudodifferentialOperators`) and $`r < s - m`, the
readings $`(\varphi_j \cdot ((P u) \circ e_j^{-1}))_j` in $`H^r`, for finitely many cutoffs
$`\varphi_j` in charts $`e_j`, of the functions $`P u` with
$`\sum_i \|\psi_i \cdot (u \circ e'^{-1}_i)\|_{H^s}` bounded form a relatively compact set
({forward}`TauCeti.isCompact_closure_image_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz`).
Indeed $`P` maps them to a bounded set of readings in $`H^{s - m}`
({name}`TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_apply_le_sum`),
all supported in the fixed compact set $`\operatorname{supp}(\varphi_j)`, and such sets are
relatively compact in $`H^r` by Rellich's theorem for chart readings
({name}`TauCeti.isCompact_closure_image_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_of_norm_le`).
For $`m < 0` and $`r = s` this says that operators of negative order are compact from $`H^s(M)` to
$`H^s(M)`, on smooth functions.

*Eigenspaces and kernels are finite-dimensional.* If $`M` is compact and $`R` has negative order,
then for $`\mu \ne 0` the eigenspace $`\{u \mid R u = \mu u\}` is finite-dimensional
({forward}`TauCeti.finiteDimensional_eigenspace_of_mem_classicalPseudodifferentialOperators`), as
for a compact operator. With the readings in $`H^0` as coordinates, the ball of radius $`2` of the
eigenspace lies in the image under $`\mu^{-1} R` of a bounded set, which is relatively compact by
Rellich's theorem, and a vector space with an injective linear map into a normed space sending a
ball into a totally bounded set is finite-dimensional
({name}`FiniteDimensional.of_injective_of_totallyBounded`, from Riesz's theorem).

If $`P` is elliptic ({name}`TauCeti.IsClassicalElliptic`), the functions $`u` with $`P u = 0` form a
finite-dimensional space ({forward}`TauCeti.IsClassicalElliptic.finiteDimensional_ker`): for a
parametrix $`Q` of $`P`
({name}`TauCeti.IsClassicalElliptic.exists_comp_sub_id_mem_classicalPseudodifferentialOperators`),
the operator $`1 - Q P` has order $`-1` and fixes the kernel of $`P`. A properly supported formal
adjoint of $`P` is elliptic as well
({name}`TauCeti.isClassicalElliptic_iff_of_forall_integral_inner_eq`), so its kernel is also
finite-dimensional
({forward}`TauCeti.IsClassicalElliptic.finiteDimensional_ker_of_forall_integral_inner_eq`). The
finiteness of the kernel is one half of the Fredholm property of an elliptic operator on a compact
manifold; the other half concerns the range of its extension to the Sobolev spaces of $`M`.

## Main results

* {forward}`TauCeti.isCompact_closure_image_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz`:
  Rellich's theorem for a classical pseudodifferential operator of order $`m` on a compact manifold,
  from $`H^s` to $`H^r` for $`r < s - m`.
* {forward}`TauCeti.finiteDimensional_eigenspace_of_mem_classicalPseudodifferentialOperators`: the
  eigenspaces of an operator of negative order at nonzero eigenvalues are finite-dimensional.
* {forward}`TauCeti.IsClassicalElliptic.finiteDimensional_ker`: the kernel of an elliptic classical
  pseudodifferential operator on the smooth functions of a compact manifold is finite-dimensional.
* {forward}`TauCeti.IsClassicalElliptic.finiteDimensional_ker_of_forall_integral_inner_eq`: so is
  the kernel of a properly supported formal adjoint.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds and Rellich's theorem).
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §4.
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  Theorem 19.2.1 (elliptic operators on compact manifolds are Fredholm).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Manifold Distributions SchwartzMap Topology BesselPotentialSpace

namespace TauCeti

open OpenPartialHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- *Rellich's theorem for pseudodifferential operators on a compact manifold.* Let {lean}`P` be a
classical pseudodifferential operator of order {lean}`m`, $`\varphi_j` finitely many cutoffs in
charts $`e_j`, and $`\psi_i` finitely many cutoffs in charts $`e'_i` whose readings
$`\psi_i \circ e'_i` on {lean}`M` add up to $`1`. For $`r < s - m`, the readings
$`(\varphi_j \cdot ((P u) \circ e_j^{-1}))_j` in $`H^r` of the functions $`P u` with
$`\sum_i \|\psi_i \cdot (u \circ e'^{-1}_i)\|_{H^s} \le B` form a set with compact closure. For
$`m < 0`, $`r = s` and $`\varphi = \psi`, this is the compactness of {lean}`P`, on smooth functions,
in the chart-reading $`H^s` norm. -/
theorem isCompact_closure_image_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz
    (hP : P ∈ classicalPseudodifferentialOperators m) {κ : Type*}
    {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)) {ι : Type*} [Fintype ι]
    {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1) {r s : ℝ} (hrs : r < s - m)
    (B : ℝ) :
    IsCompact (closure ((fun u j ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2
        ((e j).cutoffPushforwardSchwartz (he j) (φ j) (P u))) ''
      {u | ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
        ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ ≤ B})) := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he' ψ hψ
  -- The readings of `P u` in `H^{s - m}` are bounded by those of `u` in `H^s`.
  refine isCompact_closure_image_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_of_norm_le he φ
    (fun _ u ↦ P u) (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (fun j ↦ ?_) hrs B
  obtain ⟨_, -, hK⟩ :=
    IsProperlySupported.exists_isCompact_forall_norm_toBesselPotentialSpaceCLM_le_sum
      (isProperlySupported_of_compactSpace P) (he j) (φ j)
  exact hK he' ψ (fun x _ ↦ hψ x) m hP 2 ENNReal.one_lt_two ENNReal.ofNat_ne_top s

/-- *Eigenspaces of operators of negative order are finite-dimensional.* If {lean}`P` is a classical
pseudodifferential operator of negative order {lean}`m` on the smooth functions of a compact
manifold, then for every nonzero {lean}`μ` the smooth functions $`u` with $`P u = \mu u` form a
finite-dimensional complex vector space, as for compact operators. -/
theorem finiteDimensional_eigenspace_of_mem_classicalPseudodifferentialOperators [CompactSpace M]
    (hP : P ∈ classicalPseudodifferentialOperators m) (hm : m < 0) {μ : ℂ} (hμ : μ ≠ 0) :
    FiniteDimensional ℂ (Module.End.eigenspace P μ) := by
  -- Cutoffs `ψᵢ` in charts whose readings on `M` add up to `1`.
  obtain ⟨N, c, ψ, hψ⟩ :=
    IsCompact.exists_sum_cutoffPullback_eq_one (E := CoordinateSpace n) (isCompact_univ (X := M))
  have he (i : Fin N) : chartAt (CoordinateSpace n) (c i) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (c i)
  -- `u = R u` on the eigenspace, for the operator `R = μ⁻¹ P` of order `m`.
  set R := μ⁻¹ • P
  have hRu (u : Module.End.eigenspace P μ) : R u = u := by
    rw [LinearMap.smul_apply, Module.End.mem_eigenspace_iff.1 u.property, inv_smul_smul₀ hμ]
  -- The readings in `H⁰`, as coordinates on the eigenspace.
  let L : Module.End.eigenspace P μ →ₗ[ℂ] Fin N → H^{(0 : ℝ)}(CoordinateSpace n, ℂ) :=
    (LinearMap.pi fun i ↦ (SchwartzMap.toBesselPotentialSpaceCLM 0 2 :
        𝓢(CoordinateSpace n, ℂ) →L[ℂ] H^{(0 : ℝ)}(CoordinateSpace n, ℂ)).toLinearMap ∘ₗ
      (chartAt (CoordinateSpace n) (c i)).cutoffPushforwardSchwartz (he i) (ψ i)) ∘ₗ
      (Module.End.eigenspace P μ).subtype
  have hLapply (u : Module.End.eigenspace P μ) (i : Fin N) : L u i =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2
        ((chartAt (CoordinateSpace n) (c i)).cutoffPushforwardSchwartz (he i) (ψ i) u) := rfl
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun u hu ↦ Subtype.ext ?_
    refine eq_zero_of_forall_cutoffPushforwardSchwartz_eq_zero he ψ (fun x ↦ hψ x (mem_univ x))
      fun i ↦ (SchwartzMap.toBesselPotentialSpaceCLM_injective 0 2) ?_
    rw [← hLapply, hu, Pi.zero_apply, map_zero]
  -- The readings of `R u` for `u` in a bounded set have compact closure, by Rellich's theorem.
  set T := (fun u j ↦ SchwartzMap.toBesselPotentialSpaceCLM 0 2
      ((chartAt (CoordinateSpace n) (c j)).cutoffPushforwardSchwartz (he j) (ψ j) (R u))) ''
    {u | ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
      ((chartAt (CoordinateSpace n) (c i)).cutoffPushforwardSchwartz (he i) (ψ i) u)‖ ≤ 2 * N}
  have hT : IsCompact (closure T) :=
    isCompact_closure_image_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz
      (Submodule.smul_mem _ μ⁻¹ hP) he ψ he ψ (fun x ↦ hψ x (mem_univ x)) (by linarith) _
  -- So `L` sends the `u` with `‖L u‖ < 2` into `T`, a totally bounded set.
  refine .of_injective_of_totallyBounded hL hT.totallyBounded two_pos fun u hu ↦
    subset_closure ⟨u, ?_, funext fun j ↦ by simp only [hRu u, hLapply]⟩
  calc ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
        ((chartAt (CoordinateSpace n) (c i)).cutoffPushforwardSchwartz (he i) (ψ i) u)‖
      = ∑ i, ‖L u i‖ := by simp only [hLapply]
    _ ≤ ∑ _i : Fin N, (2 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ (norm_le_pi_norm (L u) i).trans hu.le
    _ = 2 * N := by simp [mul_comm]

/-- *The kernel of an elliptic operator on a compact manifold is finite-dimensional.* If {lean}`P`
is an elliptic classical pseudodifferential operator of order {lean}`m` on the smooth functions of a
compact manifold, the smooth functions $`u` with $`P u = 0` form a finite-dimensional complex vector
space.
-/
theorem IsClassicalElliptic.finiteDimensional_ker [CompactSpace M]
    (hPe : IsClassicalElliptic m P) :
    FiniteDimensional ℂ (LinearMap.ker P) := by
  -- For a parametrix `Q`, the kernel lies in the eigenspace of `1 - Q P`, of order `-1`, at `1`.
  obtain ⟨Q, -, -, hQP⟩ := hPe.exists_comp_sub_id_mem_classicalPseudodifferentialOperators 1
  have hR : LinearMap.id - Q ∘ₗ P ∈ classicalPseudodifferentialOperators (-1) := by
    simpa using neg_mem hQP
  have := finiteDimensional_eigenspace_of_mem_classicalPseudodifferentialOperators hR
    neg_one_lt_zero one_ne_zero
  have hle : LinearMap.ker P ≤ Module.End.eigenspace (LinearMap.id - Q ∘ₗ P) 1 := fun u hu ↦
    Module.End.mem_eigenspace_iff.2 (by simp [LinearMap.mem_ker.1 hu])
  exact Submodule.finiteDimensional_of_le hle

/-- *The kernel of the formal adjoint of an elliptic operator is finite-dimensional.* If {lean}`P`
is an elliptic classical pseudodifferential operator of order {lean}`m` on a compact manifold with a
measure {lean}`μ` of smooth positive density, and {lean}`Q` is a properly supported formal adjoint
of {lean}`P` for {lean}`μ`, then the smooth functions $`v` with $`Q v = 0` form a finite-dimensional
complex vector space. -/
theorem IsClassicalElliptic.finiteDimensional_ker_of_forall_integral_inner_eq [CompactSpace M]
    [MeasurableSpace M] {μ : MeasureTheory.Measure M}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ classicalPseudodifferentialOperators m) (hPe : IsClassicalElliptic m P)
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hQ : IsProperlySupported Q)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      HasCompactSupport v → ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (Q v x) ∂μ) :
    FiniteDimensional ℂ (LinearMap.ker Q) :=
  ((isClassicalElliptic_iff_of_forall_integral_inner_eq hμ hP hQ hPQ).2 hPe).finiteDimensional_ker

end TauCeti
