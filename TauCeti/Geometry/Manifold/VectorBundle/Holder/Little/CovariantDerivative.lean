/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Characterization
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Holder.Little.OpenSet
import scripts.DocRoles

set_option doc.verso true

/-!
# Little Hölder sections are detected by a covariant derivative

Let $`V \to M` be a smooth real vector bundle with finite-dimensional model fibre over a compact
manifold without boundary, with a finite bundle atlas $`A` whose chart images are convex, and let
$`\nabla` be a $`C^{k+1}` covariant derivative on $`V`. For $`\alpha < 1`, an element $`u` of the
Hölder space $`C^{k+1,\alpha}(V)` lies in the little Hölder space $`h^{k+1,\alpha}(V)`, the closure
of the smooth sections, exactly when its covariant derivative $`\nabla u` lies in the little Hölder
space $`h^{k,\alpha}(T\cdot M \otimes V)` of $`V`-valued one-forms
({forward}`IsCovariantDerivativeOn.holderL_mem_littleHolder_iff`). So the vanishing of the
small-scale $`\alpha`-Hölder modulus of the top derivative may be measured through $`\nabla` instead
of the charts. This is the little Hölder counterpart of the equivalence of the finite-chart and
connection norms
({name}`IsCovariantDerivativeOn.exists_norm_le_mul_norm_inclusionSuccL_add_norm_holderL`). Since the
condition on $`u` does not involve $`\nabla`, it is the same for every $`C^{k+1}` covariant
derivative.

## The argument

Both little Hölder spaces are characterized in the charts
({name}`TauCeti.HolderSection.mem_littleHolder_iff_forall_mem_littleHolder_component`). In chart
$`i` the covariant derivative of a section with reading $`u_i` reads $`d u_i + Z_i u_i`, for the
connection form $`Z_i` ({name}`IsCovariantDerivativeOn.coord_toSection_holderL`). The derivative
$`d u_i` lies in $`h^{k,\alpha}` exactly when $`u_i` lies in $`h^{k+1,\alpha}`
({name}`TauCeti.CkHolderSpaceOn.fderivL_mem_littleHolder_iff`). The term $`Z_i u_i` always lies in
$`h^{k,\alpha}` ({name}`TauCeti.CkHolderSpaceOn.mem_littleHolder_of_apply_eq_clm_apply`): $`Z_i` is
$`C^{k+1}` on a neighbourhood of the compact closure of the chart image and $`u_i` has bounded
derivatives through order $`k + 1`, so the $`k`-th derivative of $`Z_i u_i` is Lipschitz on the
convex chart image.

## Main results

* {forward}`IsCovariantDerivativeOn.holderL_mem_littleHolder_iff`: for $`\alpha < 1` and
  $`u \in C^{k+1,\alpha}(V)`, $`\nabla u \in h^{k,\alpha}(T\cdot M \otimes V)` if and only if
  $`u \in h^{k+1,\alpha}(V)`.

## References

* M. E. Taylor, _Partial Differential Equations III_, Chapter 13, for Hölder spaces on compact
  manifolds defined through finitely many charts.
* A. Lunardi, _Analytic Semigroups and Optimal Regularity in Parabolic Problems_, Birkhäuser
  (1995), Chapter 0, for little Hölder spaces as closures of smooth functions.
-/

public section

noncomputable section

open Bundle Set TauCeti TauCeti.FiniteBundleAtlas
open scoped Manifold ContDiff NNReal

namespace IsCovariantDerivativeOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {cov : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x} {k : ℕ}
  (hcov : IsCovariantDerivativeOn F cov) (hs : ContMDiffCovariantDerivativeOn F (k + 1) cov univ)
  (A : FiniteBundleAtlas E M F V) (hconv : ∀ i, Convex ℝ (A.image i : Set E))
  {α : ℝ≥0}

include hcov hs in
/-- In chart {lean}`i`, the chart component of the covariant derivative of
$`u \in C^{k+1,\alpha}(V)` lies in $`h^{k,\alpha}` exactly when the chart component of $`u` lies in
$`h^{k+1,\alpha}`. -/
private theorem component_holderL_mem_littleHolder_iff (hα : α < 1)
    (w : HolderSection A (k + 1) α) (i : Fin A.n) :
    (hcov.holderL hs A hconv hα.le w :
        ∀ i : Fin A.tangentHom.n, CkHolderSpaceOn k α (A.tangentHom.image i) (E →L[ℝ] F)) i ∈
        CkHolderSpaceOn.littleHolder k α (A.tangentHom.image i) (E →L[ℝ] F) ↔
      (w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i ∈
        CkHolderSpaceOn.littleHolder (k + 1) α (A.image i) F := by
  set u := (hcov.holderL hs A hconv hα.le w :
    ∀ i : Fin A.tangentHom.n, CkHolderSpaceOn k α (A.tangentHom.image i) (E →L[ℝ] F)) i
  set wᵢ := (w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i
  have hle := (A.image_tangentHom i).le
  have hge := (A.image_tangentHom i).ge
  -- On the chart image, `u` reads `d wᵢ + Zᵢ wᵢ`.
  have hu (y : A.image i) : CkHolderSpaceOn.restrictL hge u y =
      CkHolderSpaceOn.fderivL k α (A.image i) F wᵢ y + A.chartZeroOrder cov i y (wᵢ y) := by
    rw [CkHolderSpaceOn.restrictL_apply,
      ← HolderSection.coord_toSection (hcov.holderL hs A hconv hα.le w) i ⟨y, hge y.property⟩,
      coord_toSection_holderL hcov hs A hconv hα.le w y.property,
      ← CkHolderSpaceOn.fderivL_apply_eq_fderiv wᵢ (HolderSection.coord_toSection w i),
      HolderSection.coord_toSection w i y]
  -- The term `Zᵢ wᵢ` is little Hölder, as `Zᵢ` is `C^{k+1}` near the compact closure of the image.
  have : ENat.LEInfty ((k : ℕ∞ω) + 1) := ⟨mod_cast le_top⟩
  have hZ := (hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder (A := A) (i := i) hs
  obtain ⟨B, -, hB⟩ := ContDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen (n := k + 1)
    (by exact_mod_cast hZ) ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet)
    (A.isCompact_closure_image i) (A.closure_image_subset_target_inter_preimage_baseSet i)
  have hP : CkHolderSpaceOn.restrictL hge u - CkHolderSpaceOn.fderivL k α (A.image i) F wᵢ ∈
      CkHolderSpaceOn.littleHolder k α (A.image i) (E →L[ℝ] F) :=
    CkHolderSpaceOn.mem_littleHolder_of_apply_eq_clm_apply (hconv i) hα
      (hZ.mono (subset_closure.trans (A.closure_image_subset_target_inter_preimage_baseSet i)))
      (fun j hj x hx ↦ hB j hj x (subset_closure hx)) wᵢ fun y ↦ by
        rw [CkHolderSpaceOn.coe_sub, Pi.sub_apply, hu, add_sub_cancel_left]
  have hkey : CkHolderSpaceOn.restrictL hge u ∈
      CkHolderSpaceOn.littleHolder k α (A.image i) (E →L[ℝ] F) ↔
        wᵢ ∈ CkHolderSpaceOn.littleHolder (k + 1) α (A.image i) F := by
    rw [← CkHolderSpaceOn.fderivL_mem_littleHolder_iff, ← Submodule.sub_mem_iff_left _ hP,
      sub_sub_cancel]
  -- The chart images of `A.tangentHom` and `A` agree, so restriction moves between them.
  refine ⟨fun h ↦ hkey.1 (CkHolderSpaceOn.restrictL_mem_littleHolder hge h), fun h ↦ ?_⟩
  have hres : CkHolderSpaceOn.restrictL hle (CkHolderSpaceOn.restrictL hge u) = u :=
    CkHolderSpaceOn.ext fun y ↦ by
      rw [CkHolderSpaceOn.restrictL_apply, CkHolderSpaceOn.restrictL_apply]
  rw [← hres]
  exact CkHolderSpaceOn.restrictL_mem_littleHolder hle (hkey.2 h)

include hcov hs in
/-- *Little Hölder sections are detected by a covariant derivative.* For a $`C^{k+1}` covariant
derivative $`\nabla` on a vector bundle with a finite bundle atlas whose chart images are convex,
and $`\alpha < 1`, the covariant derivative $`\nabla u \in C^{k,\alpha}(T\cdot M \otimes V)` of an
element $`u` of $`C^{k+1,\alpha}(V)` lies in the little Hölder space
$`h^{k,\alpha}(T\cdot M \otimes V)` if and only if $`u` lies in $`h^{k+1,\alpha}(V)`. -/
theorem holderL_mem_littleHolder_iff (hα : α < 1) {w : HolderSection A (k + 1) α} :
    hcov.holderL hs A hconv hα.le w ∈ HolderSection.littleHolder A.tangentHom k α ↔
      w ∈ HolderSection.littleHolder A (k + 1) α := by
  rw [HolderSection.mem_littleHolder_iff_forall_mem_littleHolder_component hα,
    HolderSection.mem_littleHolder_iff_forall_mem_littleHolder_component hα]
  -- The charts of the atlas of one-forms are those of `A`, so `Fin A.tangentHom.n` is `Fin A.n`.
  exact forall_congr' (component_holderL_mem_littleHolder_iff hcov hs A hconv hα w)

end IsCovariantDerivativeOn
