/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox
import scripts.DocRoles

set_option doc.verso true

/-!
# Commutativity of the fixed-point index

Let $`E_1` and $`E_2` be finite-dimensional real normed spaces, $`U \subseteq E_1` and
$`V \subseteq E_2` open sets, and $`\varphi : E_1 \to E_2`, $`\psi : E_2 \to E_1` maps continuous on
$`U` and on $`V`. The composite $`\psi \circ \varphi` restricts to a map from the open set
$`U \cap \varphi^{-1}(V)` to $`E_1` and $`\varphi \circ \psi` to a map from the open set
$`V \cap \psi^{-1}(U)` to $`E_2`, and this file proves that they have the same fixed-point index
({forward}`ContinuousMap.fixedPointIndex_comp_comm`):

$`i(\psi \circ \varphi) = i(\varphi \circ \psi)`.

Neither composite is assumed to map its domain into itself, and the two spaces may have different
dimensions. The maps $`\varphi` and $`\psi` are inverse bijections between the two fixed sets, so
one is compact exactly when the other is; when they are not compact both indices vanish.

This is the commutativity property of the classical fixed-point index. Applied with
$`\varphi = h \circ f` and $`\psi = h^{-1}` for a homeomorphism $`h` of open sets and a continuous
map $`f` whose fixed points all lie in the domain of $`h`, it gives
$`i(h \circ f \circ h^{-1}) = i(f)`
({forward}`ContinuousMap.fixedPointIndex_eq_of_openPartialHomeomorph`): the fixed-point index is
invariant under topological changes of coordinates, whether or not they preserve orientation, and
not only under smooth ones. The same holds for the local fixed-point index at a fixed point $`x` of
$`f` and a homeomorphism $`h` defined near $`x`, conjugating $`f` to $`g` near $`x`: the local index
of $`g` at $`h(x)` is that of $`f` at $`x`
({forward}`ContinuousMap.localFixedPointIndex_eq_of_openPartialHomeomorph`). At an isolated fixed
point, both local indices are the indices of the restrictions of $`f` and $`g` to small
neighbourhoods matched by $`h` whose only fixed points are $`x` and $`h(x)`; at a fixed point which
is not isolated both vanish. This shows that the local fixed-point index of a self-map of a
manifold, computed in charts, does not depend on the chart, even when the charts are merely
topological, such as the piecewise linear charts of a triangulation
({name (scope := "TauCeti.Geometry.Manifold.FixedPointIndex.Basic")}`TauCeti.chartLocalFixedPointIndex_eq_localFixedPointIndex`).

For differentiable maps, the proof perturbs $`\psi` to $`\psi + v` for a small vector $`v`. Let
$`C \subseteq V \cap \psi^{-1}(U)` be a compact neighbourhood of the fixed points of
$`\varphi \circ \psi`. For $`v` small, the homotopies $`\psi \circ \varphi + t v` and
$`\varphi \circ (\psi + t v)`, $`t \in [0, 1]`, have no fixed points over the boundary of $`C`, so
their fixed sets are compact and the indices do not change
({name}`ContinuousMap.fixedPointIndex_eq_of_homotopy`). By Sard's theorem
({name}`TauCeti.dense_setOf_forall_surjective_fderiv`) $`v` can be chosen to be a regular value of
$`z \mapsto z - \psi(\varphi(z))`; then every fixed point of $`\psi \circ \varphi + v` is
nondegenerate. The fixed points of the two perturbed composites correspond under $`\varphi` and
$`\psi + v`, and at corresponding points the derivatives are $`B A` and $`A B` for $`A = d\varphi`
and $`B = d\psi`, which have $`\det(1 - B(A)) = \det(1 - A(B))`
({name}`ContinuousLinearMap.det_one_sub_comp_comm`). Sard's theorem enters through
{name}`TauCeti.exists_norm_lt_forall_det_one_sub_ne_zero`. So both indices are the same sum of signs
({name}`ContinuousMap.fixedPointIndex_eq_sum_sign_det`).

For continuous maps, the same homotopies with $`t v` replaced by $`t (\psi' - \psi)` show that
$`\psi` may be replaced by a smooth map $`\psi'` uniformly close to it on $`C`, obtained by
extending $`\psi` from $`C` (Tietze's theorem, {name}`ContinuousMap.exists_restrict_eq`) and
smoothing the extension ({name}`Continuous.exists_contDiff_approx`), without changing either index.
Exchanging the roles of the two maps, $`\varphi` is replaced by a smooth map as well, and the
differentiable case applies.

## Main results

* {forward}`ContinuousMap.fixedPointIndex_comp_comm`: the fixed-point indices of
  $`\psi \circ \varphi` and $`\varphi \circ \psi` on their natural domains agree.
* {forward}`ContinuousMap.fixedPointIndex_eq_of_openPartialHomeomorph`: the fixed-point index is
  invariant under conjugation by a homeomorphism of open sets.
* {forward}`ContinuousMap.localFixedPointIndex_eq_of_openPartialHomeomorph`: the local fixed-point
  index is invariant under conjugation, near the fixed point, by a homeomorphism of open sets.
* {forward}`ContinuousMap.localFixedPointIndex_eq_of_hasStrictFDerivAt`: in particular, under
  conjugation by a map with invertible strict derivative at the fixed point.

## References

* A. Dold, _Lectures on Algebraic Topology_, Springer, 1972, Chapter VII, §5 (the commutativity
  property of the fixed-point index).
* A. Dold, _Fixed point index and fixed point theorem for Euclidean neighborhood retracts_,
  Topology 4 (1965), 1–8.
* R. F. Brown, _The Lefschetz Fixed Point Theorem_, Scott, Foresman and Co., 1971, Chapter IV
  (the commutativity property, and the index of continuous maps through approximation).
-/

public section

noncomputable section

open Function Metric Module Set Topology TopologicalSpace

namespace ContinuousMap

variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {φ : E₁ → E₂} {ψ : E₂ → E₁} {U U' : Opens E₁} {V V' : Opens E₂}

/-! ### The fixed points of the two composites -/

omit [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- A fixed point {lean}`w` of $`\varphi \circ \psi` in $`V \cap \psi^{-1}(U)` gives the point
{lean}`ψ w` of $`U \cap \varphi^{-1}(V)`. With the roles of {lean}`φ` and {lean}`ψ` exchanged, a
fixed point $`z` of $`\psi \circ \varphi` in $`U \cap \varphi^{-1}(V)` gives the point $`\varphi z`
of $`V \cap \psi^{-1}(U)`. -/
private theorem apply_mem_of_apply_apply_eq (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) {w : E₂} (hw : w ∈ V') (hfix : φ (ψ w) = w) :
    ψ w ∈ U' :=
  hU'.superset ⟨(hV'.subset hw).2, by rw [mem_preimage, hfix]; exact (hV'.subset hw).1⟩

omit [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- The fixed points of $`\varphi \circ \psi` on $`V \cap \psi^{-1}(U)` are the images under
{lean}`φ` of the fixed points of $`\psi \circ \varphi` on $`U \cap \varphi^{-1}(V)`. -/
private theorem image_val_setOf_apply_eq (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) {k : C(U', E₁)}
    (hk : ∀ z : U', k z = ψ (φ z)) {l : C(V', E₂)} (hl : ∀ w : V', l w = φ (ψ w)) :
    Subtype.val '' {w | l w = w} = φ '' (Subtype.val '' {z | k z = z}) := by
  ext w
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ofPred_eq, hl] at hw
    refine ⟨ψ w, ⟨⟨ψ w, apply_mem_of_apply_apply_eq hU' hV' w.property hw⟩, ?_, rfl⟩, hw⟩
    rw [mem_ofPred_eq, hk, hw]
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [mem_ofPred_eq, hk] at hz
    refine ⟨⟨φ z, apply_mem_of_apply_apply_eq hV' hU' z.property hz⟩, ?_, rfl⟩
    rw [mem_ofPred_eq, hl, hz]

omit [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- If $`\psi \circ \varphi` has a compact fixed set on $`U \cap \varphi^{-1}(V)`, so does
$`\varphi \circ \psi` on $`V \cap \psi^{-1}(U)`. -/
private theorem isCompact_setOf_apply_eq (hφ : ContinuousOn φ U)
    (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) {k : C(U', E₁)}
    (hk : ∀ z : U', k z = ψ (φ z)) {l : C(V', E₂)} (hl : ∀ w : V', l w = φ (ψ w))
    (h : IsCompact {z | k z = z}) : IsCompact {w | l w = w} := by
  rw [Subtype.isCompact_iff, image_val_setOf_apply_eq hU' hV' hk hl]
  refine (Subtype.isCompact_iff.1 h).image_of_continuousOn (hφ.mono ?_)
  rintro _ ⟨z, -, rfl⟩
  exact (hU'.subset z.property).1

/-! ### Nondegenerate fixed points -/

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- The derivative of $`\psi \circ \varphi` at a point $`z \in U` with {lean}`φ z ∈ V` is
$`d\psi(\varphi(z)) \circ d\varphi(z)`. -/
private theorem hasFDerivAt_comp_of_mem (hφ : DifferentiableOn ℝ φ U)
    (hψ : DifferentiableOn ℝ ψ V) {z : E₁} (hz : z ∈ U) (hφz : φ z ∈ V) :
    HasFDerivAt (fun x ↦ ψ (φ x)) ((fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z)) z :=
  (hψ.differentiableAt (V.isOpen.mem_nhds hφz)).hasFDerivAt.comp z
    (hφ.differentiableAt (U.isOpen.mem_nhds hz)).hasFDerivAt

omit [FiniteDimensional ℝ E₂] in
/-- If $`\psi \circ \varphi` has a compact set of nondegenerate fixed points on
$`U' = U \cap \varphi^{-1}(V)`, this set is finite and the fixed-point index is the sum over it of
the signs of $`\det(1 - d\psi\, d\varphi)`. -/
private theorem exists_finite_fixedPointIndex_eq_sum (hφ : DifferentiableOn ℝ φ U)
    (hψ : DifferentiableOn ℝ ψ V) (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V) (k : C(U', E₁))
    (hk : ∀ z : U', k z = ψ (φ z)) (hK : IsCompact {z | k z = z})
    (hdet : ∀ z : U', k z = z → (1 - (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z)).det ≠ 0) :
    ∃ hfin : {z | k z = z}.Finite, k.fixedPointIndex = ∑ z ∈ hfin.toFinset,
      (SignType.sign (1 - (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z)).det : ℤ) := by
  have hd (z : U') (_ : k z = z) :
      HasFDerivAt (fun x ↦ ψ (φ x)) ((fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z)) z :=
    hasFDerivAt_comp_of_mem hφ hψ (hU'.subset z.property).1 (hU'.subset z.property).2
  have hfin := k.finite_setOf_apply_eq hK (fun z ↦ (hk z).symm)
    (f' := fun x ↦ (fderiv ℝ ψ (φ x)).comp (fderiv ℝ φ x)) hd hdet
  exact ⟨hfin, k.fixedPointIndex_eq_sum_sign_det hfin (fun z ↦ (hk z).symm)
    (f' := fun x ↦ (fderiv ℝ ψ (φ x)).comp (fderiv ℝ φ x)) hd hdet⟩

/-- Commutativity of the fixed-point index when $`\psi \circ \varphi` has a compact set of
nondegenerate fixed points: both indices are then the same finite sum of signs. -/
private theorem fixedPointIndex_comp_comm_of_det_ne_zero (hφ : DifferentiableOn ℝ φ U)
    (hψ : DifferentiableOn ℝ ψ V) (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) (k : C(U', E₁))
    (hk : ∀ z : U', k z = ψ (φ z)) (l : C(V', E₂)) (hl : ∀ w : V', l w = φ (ψ w))
    (hK : IsCompact {z | k z = z})
    (hdet : ∀ z : U', k z = z → (1 - (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z)).det ≠ 0) :
    k.fixedPointIndex = l.fixedPointIndex := by
  -- A fixed point `w` of `l` comes from the fixed point `ψ w` of `k`, where `φ (ψ w) = w`.
  have hψU' (w : V') (hw : l w = w) : ψ w ∈ U' :=
    apply_mem_of_apply_apply_eq hU' hV' w.property (by rw [← hl, hw])
  have hdet' (w : V') (hw : l w = w) :
      (1 - (fderiv ℝ φ (ψ w)).comp (fderiv ℝ ψ w)).det ≠ 0 := by
    have h := hdet ⟨ψ w, hψU' w hw⟩ (by rw [hk, ← hl, hw])
    rw [show φ (ψ w) = w by rw [← hl, hw]] at h
    rwa [ContinuousLinearMap.det_one_sub_comp_comm] at h
  obtain ⟨hfin, hkS⟩ := exists_finite_fixedPointIndex_eq_sum hφ hψ hU' k hk hK hdet
  obtain ⟨hfin', hlS⟩ := exists_finite_fixedPointIndex_eq_sum hψ hφ hV' l hl
    (isCompact_setOf_apply_eq hφ.continuousOn hU' hV' hk hl hK) hdet'
  rw [hkS, hlS]
  -- The fixed points of `k` and `l` correspond under `φ` and `ψ`.
  have hφV' (z : U') (hz : k z = z) : φ z ∈ V' :=
    apply_mem_of_apply_apply_eq hV' hU' z.property (by rw [← hk, hz])
  refine Finset.sum_bij' (fun z hz ↦ ⟨φ z, hφV' z (hfin.mem_toFinset.1 hz)⟩)
    (fun w hw ↦ ⟨ψ w, hψU' w (hfin'.mem_toFinset.1 hw)⟩) (fun z hz ↦ ?_) (fun w hw ↦ ?_)
    (fun z hz ↦ ?_) (fun w hw ↦ ?_) (fun z hz ↦ ?_)
  · rw [hfin'.mem_toFinset, mem_ofPred_eq]
    exact (hl _).trans (congrArg φ ((hk z).symm.trans (hfin.mem_toFinset.1 hz)))
  · rw [hfin.mem_toFinset, mem_ofPred_eq]
    exact (hk _).trans (congrArg ψ ((hl w).symm.trans (hfin'.mem_toFinset.1 hw)))
  · exact Subtype.ext ((hk z).symm.trans (hfin.mem_toFinset.1 hz))
  · exact Subtype.ext ((hl w).symm.trans (hfin'.mem_toFinset.1 hw))
  · have hz' : ψ (φ z) = z := by rw [← hk, hfin.mem_toFinset.1 hz]
    dsimp only
    rw [hz', ContinuousLinearMap.det_one_sub_comp_comm]

/-! ### Perturbation -/

omit [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- Choice of the size of the perturbation. Let {name}`C` be a compact set with $`C \subseteq V` and
$`\psi(C) \subseteq U`, such that the fixed points of $`\varphi \circ \psi` in {name}`C` lie in its
interior. For vectors $`u` smaller than some $`\eta > 0`, the translates $`\psi w + u`, $`w \in C`,
stay in {lean}`U`, and the fixed points in {name}`C` of $`\varphi \circ (\psi + u)` still lie in the
interior of {name}`C`. -/
private theorem exists_pos_forall_norm_lt (hφ : ContinuousOn φ U) (hψ : ContinuousOn ψ V)
    {C : Set E₂} (hC : IsCompact C) (hCV : ∀ w ∈ C, w ∈ V ∧ ψ w ∈ U)
    (hfix : ∀ w ∈ C, φ (ψ w) = w → w ∈ interior C) :
    ∃ η > 0, ∀ w ∈ C, ∀ u : E₁, ‖u‖ < η →
      ψ w + u ∈ U ∧ (φ (ψ w + u) = w → w ∈ interior C) := by
  have hT : IsCompact (ψ '' C) := hC.image_of_continuousOn (hψ.mono fun w hw ↦ (hCV w hw).1)
  obtain ⟨ε, hε, hεU⟩ := hT.exists_cthickening_subset_open U.isOpen
    (image_subset_iff.2 fun w hw ↦ (hCV w hw).2)
  -- The displacement `w ↦ ‖w - φ (ψ w)‖` is bounded below by some `δ > 0` on `C \ interior C`,
  -- which contains no fixed point of `φ ∘ ψ`.
  have hcont : ContinuousOn (fun w ↦ ‖w - φ (ψ w)‖) (C \ interior C) :=
    (continuousOn_id.sub (hφ.comp (hψ.mono fun w (hw : w ∈ C \ interior C) ↦ (hCV w hw.1).1)
      fun w (hw : w ∈ C \ interior C) ↦ (hCV w hw.1).2)).norm
  obtain ⟨δ, hδ, hδC⟩ := (hC.diff isOpen_interior).exists_forall_le' hcont
    (a := 0) fun w hw ↦ norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hw.2 (hfix w hw.1 h.symm))
  obtain ⟨η, hη, hηφ⟩ := Metric.uniformContinuousOn_iff.1
    (hT.cthickening.uniformContinuousOn_of_continuous (hφ.mono hεU)) δ hδ
  refine ⟨min η ε, lt_min hη hε, fun w hw u hu ↦ ?_⟩
  have hdist : dist (ψ w + u) (ψ w) = ‖u‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  have hmem : ψ w + u ∈ cthickening ε (ψ '' C) :=
    mem_cthickening_of_dist_le _ (ψ w) ε _ (mem_image_of_mem ψ hw)
      (hdist ▸ hu.le.trans (min_le_right _ _))
  refine ⟨hεU hmem, fun hfw ↦ by_contra fun hint ↦ ?_⟩
  have h := hηφ _ hmem _ (self_subset_cthickening _ (mem_image_of_mem ψ hw))
    (hdist ▸ hu.trans_le (min_le_left _ _))
  rw [hfw, dist_eq_norm] at h
  exact (hδC w ⟨hw, hint⟩).not_gt h

omit [FiniteDimensional ℝ E₁] in
/-- Multiples $`t v` with $`t \in [0, 1]` of a vector {lean}`v` of norm less than {lean}`η` have
norm less than {lean}`η`. -/
private theorem norm_smul_lt {η : ℝ} {v : E₁} (hv : ‖v‖ < η) (t : unitInterval) :
    ‖(t : ℝ) • v‖ < η := by
  rw [norm_smul, Real.norm_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg v) t.property.2).trans_lt hv

omit [FiniteDimensional ℝ E₁] in
/-- If {lean}`g` and {lean}`ρ` are continuous on {lean}`s`, then $`(t, x) \mapsto g x + t \rho x` is
continuous on $`[0, 1] \times s`. -/
private theorem continuousOn_add_smul {X : Type*} [TopologicalSpace X] {g ρ : X → E₁}
    {s : Set X} (hg : ContinuousOn g s) (hρ : ContinuousOn ρ s) :
    ContinuousOn (fun p : unitInterval × X ↦ g p.2 + (p.1 : ℝ) • ρ p.2) (univ ×ˢ s) :=
  (hg.comp continuousOn_snd mapsTo_snd_prod).add
    ((continuous_subtypeVal.comp continuous_fst).continuousOn.smul
      (hρ.comp continuousOn_snd mapsTo_snd_prod))

omit [FiniteDimensional ℝ E₁] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- For a compact set {name}`C` as in {name}`exists_pos_forall_norm_lt` and a continuous {lean}`ρ`
smaller on {name}`C` than the {lean}`η` chosen there, the homotopy
$`(t, w) \mapsto \varphi(\psi(w) + t \rho(w))` is continuous on $`[0, 1] \times C`. -/
private theorem continuousOn_comp_add_smul (hφ : ContinuousOn φ U) (hψ : ContinuousOn ψ V)
    {C : Set E₂} (hCV : ∀ w ∈ C, w ∈ V ∧ ψ w ∈ U) {η : ℝ}
    (hηC : ∀ w ∈ C, ∀ u : E₁, ‖u‖ < η → ψ w + u ∈ U ∧ (φ (ψ w + u) = w → w ∈ interior C))
    {ρ : E₂ → E₁} (hρ : ContinuousOn ρ C) (hρη : ∀ w ∈ C, ‖ρ w‖ < η) :
    ContinuousOn (fun p : unitInterval × E₂ ↦ φ (ψ p.2 + (p.1 : ℝ) • ρ p.2)) (univ ×ˢ C) :=
  hφ.comp (continuousOn_add_smul (hψ.mono fun w hw ↦ (hCV w hw).1) hρ)
    fun p hp ↦ (hηC p.2 hp.2 _ (norm_smul_lt (hρη p.2 hp.2) p.1)).1

omit [FiniteDimensional ℝ E₁] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- The fixed points of the homotopy $`\varphi \circ (\psi + t \rho)`, $`t \in [0, 1]`, over a
compact set {name}`C` as in {name}`exists_pos_forall_norm_lt`, for a continuous {lean}`ρ` smaller on
{name}`C` than the {lean}`η` chosen there: they form a compact set, and they lie over the interior
of {name}`C`. -/
private theorem isCompact_setOf_comp_add_smul_eq {C : Set E₂} (hφ : ContinuousOn φ U)
    (hψ : ContinuousOn ψ V) (hC : IsCompact C) (hCV : ∀ w ∈ C, w ∈ V ∧ ψ w ∈ U) {η : ℝ}
    (hηC : ∀ w ∈ C, ∀ u : E₁, ‖u‖ < η → ψ w + u ∈ U ∧ (φ (ψ w + u) = w → w ∈ interior C))
    {ρ : E₂ → E₁} (hρ : ContinuousOn ρ C) (hρη : ∀ w ∈ C, ‖ρ w‖ < η) :
    IsCompact {p : unitInterval × E₂ | p.2 ∈ C ∧ φ (ψ p.2 + (p.1 : ℝ) • ρ p.2) = p.2} ∧
      ∀ p : unitInterval × E₂, p.2 ∈ C → φ (ψ p.2 + (p.1 : ℝ) • ρ p.2) = p.2 →
        p.2 ∈ interior C := by
  refine ⟨?_, fun p hp h ↦ (hηC p.2 hp _ (norm_smul_lt (hρη p.2 hp) p.1)).2 h⟩
  have hclosed := ((continuousOn_comp_add_smul hφ hψ hCV hηC hρ hρη).sub
    continuousOn_snd).preimage_isClosed_of_isClosed (isClosed_univ.prod hC.isClosed)
    (isClosed_singleton (x := (0 : E₂)))
  have heq : {p : unitInterval × E₂ | p.2 ∈ C ∧ φ (ψ p.2 + (p.1 : ℝ) • ρ p.2) = p.2} =
      univ ×ˢ C ∩ (fun p : unitInterval × E₂ ↦ φ (ψ p.2 + (p.1 : ℝ) • ρ p.2) - p.2) ⁻¹' {0} := by
    ext p
    simp [sub_eq_zero]
  rw [heq]
  exact (isCompact_univ.prod hC).of_isClosed_subset hclosed inter_subset_left

omit [FiniteDimensional ℝ E₁] in
/-- The homotopy $`\varphi \circ (\psi + t \rho)`, $`t \in [0, 1]`, on the interior {lean}`W₂` of a
compact set {name}`C` as in {name}`exists_pos_forall_norm_lt`, for a continuous {lean}`ρ` smaller on
{name}`C` than the {lean}`η` chosen there: $`\varphi \circ \psi` and $`\varphi \circ (\psi + \rho)`
have the same fixed-point index on {lean}`W₂`, and the fixed set of $`\varphi \circ (\psi + \rho)`
is compact. -/
private theorem exists_fixedPointIndex_eq_comp_add (hφ : ContinuousOn φ U)
    (hψ : ContinuousOn ψ V) {C : Set E₂} (hC : IsCompact C) (hCV : ∀ w ∈ C, w ∈ V ∧ ψ w ∈ U)
    {η : ℝ}
    (hηC : ∀ w ∈ C, ∀ u : E₁, ‖u‖ < η → ψ w + u ∈ U ∧ (φ (ψ w + u) = w → w ∈ interior C))
    {ρ : E₂ → E₁} (hρ : ContinuousOn ρ C) (hρη : ∀ w ∈ C, ‖ρ w‖ < η) {W₂ : Opens E₂}
    (hW₂ : (W₂ : Set E₂) = interior C) (l : C(W₂, E₂)) (hl : ∀ w : W₂, l w = φ (ψ w)) :
    ∃ lv : C(W₂, E₂), (∀ w : W₂, lv w = φ (ψ w + ρ w)) ∧
      l.fixedPointIndex = lv.fixedPointIndex ∧ IsCompact {w | lv w = w} := by
  obtain ⟨hF, hFC⟩ := isCompact_setOf_comp_add_smul_eq hφ hψ hC hCV hηC hρ hρη
  have hWC (w : W₂) : (w : E₂) ∈ C := interior_subset (hW₂ ▸ w.property)
  have hcont : Continuous fun p : unitInterval × W₂ ↦ φ (ψ p.2 + (p.1 : ℝ) • ρ p.2) :=
    (continuousOn_comp_add_smul hφ hψ hCV hηC hρ hρη).comp_continuous
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      fun p ↦ ⟨trivial, hWC p.2⟩
  let lv : C(W₂, E₂) :=
    ⟨fun w ↦ φ (ψ w + ρ w), (hcont.comp (Continuous.prodMk_right 1)).congr fun w ↦ by simp⟩
  have hlv (w : W₂) : lv w = φ (ψ w + ρ w) := rfl
  let H : l.Homotopy lv :=
    { toFun := fun p ↦ φ (ψ p.2 + (p.1 : ℝ) • ρ p.2)
      continuous_toFun := hcont
      map_zero_left := fun w ↦ by simp [hl]
      map_one_left := fun w ↦ by simp [hlv] }
  have hHp (p : unitInterval × W₂) : H p = φ (ψ p.2 + (p.1 : ℝ) • ρ p.2) := rfl
  -- The fixed set of `H`, read in `[0, 1] × E₂`, is the compact set of
  -- `isCompact_setOf_comp_add_smul_eq`.
  have hH : IsCompact {p : unitInterval × W₂ | H p = p.2} :=
    H.isCompact_setOf_apply_eq_of_isCompact hF (fun p hp ↦ hW₂ ▸ hFC p hp.1 hp.2)
      fun t w ↦ by rw [hHp, mem_ofPred_eq, and_iff_right (hWC w)]
  exact ⟨lv, hlv, fixedPointIndex_eq_of_homotopy H hH, H.isCompact_setOf_apply_one_eq hH⟩

omit [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- The homotopy $`\psi \circ \varphi + t \rho \circ \varphi`, $`t \in [0, 1]`, on
$`W_1 = U \cap \varphi^{-1}(W_2)`, where {lean}`W₂` is the interior of a compact set {name}`C` as in
{name}`exists_pos_forall_norm_lt`, for a continuous {lean}`ρ` smaller on {name}`C` than the
{lean}`η` chosen there: $`\psi \circ \varphi` and $`(\psi + \rho) \circ \varphi` have the same
fixed-point index on {lean}`W₁`, and the fixed set of $`(\psi + \rho) \circ \varphi` is compact. Its
fixed points are the images under $`\psi + t \rho` of those of $`\varphi \circ (\psi + t \rho)`. -/
private theorem exists_fixedPointIndex_eq_add_comp (hφ : ContinuousOn φ U)
    (hψ : ContinuousOn ψ V) {C : Set E₂} (hC : IsCompact C) (hCV : ∀ w ∈ C, w ∈ V ∧ ψ w ∈ U)
    {η : ℝ}
    (hηC : ∀ w ∈ C, ∀ u : E₁, ‖u‖ < η → ψ w + u ∈ U ∧ (φ (ψ w + u) = w → w ∈ interior C))
    {ρ : E₂ → E₁} (hρ : ContinuousOn ρ C) (hρη : ∀ w ∈ C, ‖ρ w‖ < η) {W₂ : Opens E₂}
    (hW₂ : (W₂ : Set E₂) = interior C) {W₁ : Opens E₁}
    (hW₁ : (W₁ : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' W₂) (k : C(W₁, E₁))
    (hk : ∀ z : W₁, k z = ψ (φ z)) :
    ∃ kv : C(W₁, E₁), (∀ z : W₁, kv z = ψ (φ z) + ρ (φ z)) ∧
      k.fixedPointIndex = kv.fixedPointIndex ∧ IsCompact {z | kv z = z} := by
  obtain ⟨hF, hFC⟩ := isCompact_setOf_comp_add_smul_eq hφ hψ hC hCV hηC hρ hρη
  have hW₁m (z : E₁) (hz : z ∈ (W₁ : Set E₁)) : z ∈ U ∧ φ z ∈ C :=
    ⟨(hW₁.subset hz).1, interior_subset (hW₂ ▸ (hW₁.subset hz).2)⟩
  have hφW₁ : ContinuousOn φ W₁ := hφ.mono fun z hz ↦ (hW₁m z hz).1
  have hcont : Continuous fun p : unitInterval × W₁ ↦ ψ (φ p.2) + (p.1 : ℝ) • ρ (φ p.2) :=
    (continuousOn_add_smul (hψ.comp hφW₁ fun z hz ↦ (hCV _ (hW₁m z hz).2).1)
      (hρ.comp hφW₁ fun z hz ↦ (hW₁m z hz).2)).comp_continuous
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      fun p ↦ ⟨trivial, p.2.property⟩
  let kv : C(W₁, E₁) := ⟨fun z ↦ ψ (φ z) + ρ (φ z),
    (hcont.comp (Continuous.prodMk_right 1)).congr fun z ↦ by simp⟩
  have hkv (z : W₁) : kv z = ψ (φ z) + ρ (φ z) := rfl
  let H : k.Homotopy kv :=
    { toFun := fun p ↦ ψ (φ p.2) + (p.1 : ℝ) • ρ (φ p.2)
      continuous_toFun := hcont
      map_zero_left := fun z ↦ by simp [hk]
      map_one_left := fun z ↦ by simp [hkv] }
  have hHp (p : unitInterval × W₁) : H p = ψ (φ p.2) + (p.1 : ℝ) • ρ (φ p.2) := rfl
  -- The fixed set of `H`, read in `[0, 1] × E₁`, is the image of that of `φ ∘ (ψ + t ρ)` under
  -- `(t, w) ↦ (t, ψ w + t ρ w)`.
  have hG : IsCompact ((fun p : unitInterval × E₂ ↦ (p.1, ψ p.2 + (p.1 : ℝ) • ρ p.2)) ''
      {p : unitInterval × E₂ | p.2 ∈ C ∧ φ (ψ p.2 + (p.1 : ℝ) • ρ p.2) = p.2}) :=
    hF.image_of_continuousOn (continuous_fst.continuousOn.prodMk
      ((continuousOn_add_smul (hψ.mono fun w hw ↦ (hCV w hw).1) hρ).mono
        fun _ hp ↦ ⟨trivial, hp.1⟩))
  have hH : IsCompact {p : unitInterval × W₁ | H p = p.2} := by
    refine H.isCompact_setOf_apply_eq_of_isCompact hG ?_ fun t z ↦ ⟨fun hp ↦ ?_, ?_⟩
    · rintro _ ⟨⟨t, w⟩, ⟨hwC, hp⟩, rfl⟩
      have hw : φ (ψ w + (t : ℝ) • ρ w) ∈ (W₂ : Set E₂) := by
        rw [hp, hW₂]
        exact hFC (t, w) hwC hp
      rw [hW₁]
      exact ⟨(hηC w hwC _ (norm_smul_lt (hρη w hwC) t)).1, hw⟩
    · rw [hHp] at hp
      refine ⟨(t, φ z), ⟨(hW₁m z z.property).2, by rw [hp]⟩, Prod.ext rfl hp⟩
    · rintro ⟨⟨t', w⟩, ⟨-, hp⟩, he⟩
      obtain ⟨rfl, hz⟩ := Prod.mk.inj he
      rw [hHp, ← hz, hp]
  exact ⟨kv, hkv, fixedPointIndex_eq_of_homotopy H hH, H.isCompact_setOf_apply_one_eq hH⟩

/-- *Perturbing {lean}`ψ`.* Let $`C \subseteq V \cap \psi^{-1}(U)` be a compact set containing the
fixed points of $`\varphi \circ \psi` in its interior {lean}`W₂`, and {lean}`η` a size of
perturbations as in {name}`exists_pos_forall_norm_lt`. For a continuous {lean}`ρ` smaller than
{lean}`η` on {name}`C`, the composites $`(\psi + \rho) \circ \varphi`, on
$`W_1 = U \cap \varphi^{-1}(W_2)`, and $`\varphi \circ (\psi + \rho)`, on {lean}`W₂`, have compact
fixed sets and the fixed-point indices of $`\psi \circ \varphi` and of $`\varphi \circ \psi`. -/
private theorem exists_fixedPointIndex_eq_fixedPointIndex_add (hφ : ContinuousOn φ U)
    (hψ : ContinuousOn ψ V) (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) (k : C(U', E₁))
    (hk : ∀ z : U', k z = ψ (φ z)) (l : C(V', E₂)) (hl : ∀ w : V', l w = φ (ψ w))
    {C : Set E₂} (hC : IsCompact C) (hCV' : C ⊆ V')
    (hKC : Subtype.val '' {w | l w = w} ⊆ interior C) {η : ℝ}
    (hηC : ∀ w ∈ C, ∀ u : E₁, ‖u‖ < η → ψ w + u ∈ U ∧ (φ (ψ w + u) = w → w ∈ interior C))
    {ρ : E₂ → E₁} (hρ : ContinuousOn ρ C) (hρη : ∀ w ∈ C, ‖ρ w‖ < η) {W₂ : Opens E₂}
    (hW₂ : (W₂ : Set E₂) = interior C) {W₁ : Opens E₁}
    (hW₁ : (W₁ : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' W₂) :
    ∃ (kv : C(W₁, E₁)) (lv : C(W₂, E₂)), (∀ z : W₁, kv z = ψ (φ z) + ρ (φ z)) ∧
      (∀ w : W₂, lv w = φ (ψ w + ρ w)) ∧ k.fixedPointIndex = kv.fixedPointIndex ∧
      l.fixedPointIndex = lv.fixedPointIndex ∧ IsCompact {z | kv z = z} ∧
      IsCompact {w | lv w = w} := by
  have hCV (w : E₂) (hw : w ∈ C) : w ∈ V ∧ ψ w ∈ U := hV'.subset (hCV' hw)
  -- The open sets `W₂ ⊆ V'` and `W₁ ⊆ U'` contain the fixed points.
  have hW₂C (w : W₂) : (w : E₂) ∈ C := interior_subset (hW₂ ▸ w.property)
  have hW₁m (z : W₁) : (z : E₁) ∈ U ∧ φ z ∈ W₂ := hW₁.subset z.property
  have hW₂V' : W₂ ≤ V' := fun w hw ↦ hCV' (hW₂C ⟨w, hw⟩)
  have hW₁U' : W₁ ≤ U' := fun z hz ↦
    hU'.superset ⟨(hW₁m ⟨z, hz⟩).1, (hCV _ (hW₂C ⟨_, (hW₁m ⟨z, hz⟩).2⟩)).1⟩
  have hkW (z : U') (hz : k z = z) : (z : E₁) ∈ W₁ := by
    rw [← SetLike.mem_coe, hW₁, hW₂]
    refine ⟨(hU'.subset z.property).1, hKC ?_⟩
    rw [image_val_setOf_apply_eq hU' hV' hk hl]
    exact mem_image_of_mem φ ⟨z, hz, rfl⟩
  have hlW (w : V') (hw : l w = w) : (w : E₂) ∈ W₂ := by
    rw [← SetLike.mem_coe, hW₂]
    exact hKC ⟨w, hw, rfl⟩
  obtain ⟨kv, hkv, hkeq, hKv⟩ := exists_fixedPointIndex_eq_add_comp hφ hψ hC hCV hηC hρ hρη hW₂
    hW₁ (k.comp (inclusion hW₁U')) (fun z ↦ hk _)
  obtain ⟨lv, hlv, hleq, hLv⟩ := exists_fixedPointIndex_eq_comp_add hφ hψ hC hCV hηC hρ hρη hW₂
    (l.comp (inclusion hW₂V')) (fun w ↦ hl _)
  rw [← k.fixedPointIndex_comp_inclusion hW₁U' hkW, ← l.fixedPointIndex_comp_inclusion hW₂V' hlW]
  exact ⟨kv, lv, hkv, hlv, hkeq, hleq, hKv, hLv⟩

/-- A compact neighbourhood $`C \subseteq V \cap \psi^{-1}(U)` of the compact fixed set of
$`\varphi \circ \psi`, a size $`\eta` of perturbations of {lean}`ψ` as in
{name}`exists_pos_forall_norm_lt` for it, and the open sets $`W_2 = \operatorname{interior}(C)` and
$`W_1 = U \cap \varphi^{-1}(W_2)` on which the perturbed composites are considered. -/
private theorem exists_isCompact_pos_forall_norm_lt (hφ : ContinuousOn φ U)
    (hψ : ContinuousOn ψ V) (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) (l : C(V', E₂))
    (hl : ∀ w : V', l w = φ (ψ w)) (hK : IsCompact {w | l w = w}) :
    ∃ C : Set E₂, IsCompact C ∧ C ⊆ V' ∧ Subtype.val '' {w | l w = w} ⊆ interior C ∧
      (∃ η > 0, ∀ w ∈ C, ∀ u : E₁, ‖u‖ < η →
        ψ w + u ∈ U ∧ (φ (ψ w + u) = w → w ∈ interior C)) ∧
      ∃ (W₂ : Opens E₂) (W₁ : Opens E₁), (W₂ : Set E₂) = interior C ∧
        (W₁ : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' W₂ := by
  obtain ⟨C, hC, hKC, hCV'⟩ := exists_compact_between (Subtype.isCompact_iff.1 hK) V'.isOpen
    (image_subset_iff.2 fun w _ ↦ w.property)
  let W₂ : Opens E₂ := ⟨interior C, isOpen_interior⟩
  exact ⟨C, hC, hCV', hKC, exists_pos_forall_norm_lt hφ hψ hC (fun w hw ↦ hV'.subset (hCV' hw))
    (fun w hw h ↦ hKC ⟨⟨w, hCV' hw⟩, (hl _).trans h, rfl⟩), W₂,
    ⟨_, hφ.isOpen_inter_preimage U.isOpen W₂.isOpen⟩, Opens.coe_mk, Opens.coe_mk⟩

/-- Commutativity of the fixed-point index for differentiable maps, given a compact neighbourhood
$`C \subseteq V \cap \psi^{-1}(U)` of the fixed points of $`\varphi \circ \psi` and a size $`\eta`
of perturbations of {lean}`ψ` as in {name}`exists_pos_forall_norm_lt`: a translate $`\psi + v` by a
small regular value $`v` has nondegenerate fixed points. -/
private theorem fixedPointIndex_comp_comm_of_differentiableOn (hφ : DifferentiableOn ℝ φ U)
    (hψ : DifferentiableOn ℝ ψ V) (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) (k : C(U', E₁))
    (hk : ∀ z : U', k z = ψ (φ z)) (l : C(V', E₂)) (hl : ∀ w : V', l w = φ (ψ w))
    (hK : IsCompact {w | l w = w}) : k.fixedPointIndex = l.fixedPointIndex := by
  obtain ⟨C, hC, hCV', hKC, ⟨η, hη, hηC⟩, W₂, W₁, hW₂, hW₁⟩ :=
    exists_isCompact_pos_forall_norm_lt hφ.continuousOn hψ.continuousOn hV' l hl hK
  have hCV (w : E₂) (hw : w ∈ C) : w ∈ V ∧ ψ w ∈ U := hV'.subset (hCV' hw)
  have hW₂C (w : W₂) : (w : E₂) ∈ C := interior_subset (hW₂ ▸ w.property)
  have hW₁m (z : W₁) : (z : E₁) ∈ U ∧ φ z ∈ W₂ := hW₁.subset z.property
  -- A regular value `v` of `z ↦ z - ψ (φ z)` on `W₁`, of norm less than `η`.
  obtain ⟨v, hv, hreg⟩ := TauCeti.exists_norm_lt_forall_det_one_sub_ne_zero (s := W₁)
    (g' := fun z ↦ (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z)) (fun z hz ↦
      hasFDerivAt_comp_of_mem hφ hψ (hW₁m ⟨z, hz⟩).1 (hCV _ (hW₂C ⟨_, (hW₁m ⟨z, hz⟩).2⟩)).1) hη
  obtain ⟨kv, lv, hkv, hlv, hkeq, hleq, hKv, -⟩ :=
    exists_fixedPointIndex_eq_fixedPointIndex_add hφ.continuousOn hψ.continuousOn hU' hV' k hk l
      hl hC hCV' hKC hηC (ρ := fun _ ↦ v) continuousOn_const (fun _ _ ↦ hv) hW₂ hW₁
  rw [hkeq, hleq]
  -- The perturbed composites have nondegenerate fixed points.
  refine fixedPointIndex_comp_comm_of_det_ne_zero (ψ := fun w ↦ ψ w + v) hφ
    ((hψ.mono fun w hw ↦ (hCV _ (hW₂C ⟨w, hw⟩)).1).add_const v) hW₁ ?_ kv hkv lv hlv hKv
    fun z hz ↦ ?_
  · ext w
    exact ⟨fun hw ↦ ⟨hw, (hηC _ (hW₂C ⟨w, hw⟩) v hv).1⟩, And.left⟩
  · rw [fderiv_add_const]
    exact hreg z z.property (sub_eq_iff_eq_add'.2 ((hkv z).symm.trans hz).symm)

/-! ### Continuous maps -/

/-- *Smoothing {lean}`ψ`.* If $`\varphi \circ \psi` has a compact fixed set on
$`V' = V \cap \psi^{-1}(U)`, there are an everywhere differentiable $`\psi'`, an open set $`W_2`
with $`\psi'(W_2) \subseteq U`, and $`W_1 = U \cap \varphi^{-1}(W_2)`, such that
$`\psi' \circ \varphi` on $`W_1` and $`\varphi \circ \psi'` on $`W_2` have the fixed-point indices
of $`\psi \circ \varphi` and of $`\varphi \circ \psi`, and $`\varphi \circ \psi'` has a compact
fixed set on $`W_2`. -/
private theorem exists_differentiable_fixedPointIndex_eq (hφ : ContinuousOn φ U)
    (hψ : ContinuousOn ψ V) (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) (k : C(U', E₁))
    (hk : ∀ z : U', k z = ψ (φ z)) (l : C(V', E₂)) (hl : ∀ w : V', l w = φ (ψ w))
    (hK : IsCompact {w | l w = w}) :
    ∃ (ψ' : E₂ → E₁) (W₂ : Opens E₂) (W₁ : Opens E₁), Differentiable ℝ ψ' ∧
      (W₂ : Set E₂) ⊆ ψ' ⁻¹' U ∧ (W₁ : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' W₂ ∧
      ∃ (k' : C(W₁, E₁)) (l' : C(W₂, E₂)), (∀ z : W₁, k' z = ψ' (φ z)) ∧
        (∀ w : W₂, l' w = φ (ψ' w)) ∧ k.fixedPointIndex = k'.fixedPointIndex ∧
        l.fixedPointIndex = l'.fixedPointIndex ∧ IsCompact {w | l' w = w} := by
  obtain ⟨C, hC, hCV', hKC, ⟨η, hη, hηC⟩, W₂, W₁, hW₂, hW₁⟩ :=
    exists_isCompact_pos_forall_norm_lt hφ hψ hV' l hl hK
  have hψC : ContinuousOn ψ C := hψ.mono fun w hw ↦ (hV'.subset (hCV' hw)).1
  -- A smooth `ψ'` within `η` of `ψ` on `C`: extend `ψ` from `C` by Tietze and smooth it.
  have : TietzeExtension E₁ := TietzeExtension.of_tvs ℝ
  obtain ⟨Ψ, hΨ⟩ := ContinuousMap.exists_restrict_eq hC.isClosed ⟨C.domRestrict ψ, hψC.domRestrict⟩
  obtain ⟨ψ', hψ', hψ'Ψ, -⟩ := Ψ.continuous.exists_contDiff_approx 1 continuous_const
    fun _ ↦ hη
  have hΨC (w : E₂) (hw : w ∈ C) : Ψ w = ψ w := by
    simpa using DFunLike.congr_fun hΨ ⟨w, hw⟩
  -- The perturbation is `ρ = ψ' - ψ`.
  have hψρ (w : E₂) : ψ w + (ψ' w - ψ w) = ψ' w := add_sub_cancel _ _
  have hρη (w : E₂) (hw : w ∈ C) : ‖ψ' w - ψ w‖ < η := by
    rw [← hΨC w hw, ← dist_eq_norm]
    exact hψ'Ψ w
  obtain ⟨kv, lv, hkv, hlv, hkeq, hleq, -, hLv⟩ :=
    exists_fixedPointIndex_eq_fixedPointIndex_add hφ hψ hU' hV' k hk l hl hC hCV' hKC hηC
      (ρ := fun w ↦ ψ' w - ψ w) (hψ'.continuous.continuousOn.sub hψC) hρη hW₂ hW₁
  refine ⟨ψ', W₂, W₁, hψ'.differentiable one_ne_zero, fun w hw ↦ ?_, hW₁, kv, lv,
    fun z ↦ (hkv z).trans (hψρ _), fun w ↦ (hlv w).trans (by rw [hψρ]), hkeq, hleq, hLv⟩
  have hwC : w ∈ C := interior_subset (hW₂ ▸ hw)
  rw [mem_preimage, ← hψρ]
  exact (hηC w hwC _ (hρη w hwC)).1

/-- *Commutativity of the fixed-point index.* Let $`\varphi : E_1 \to E_2` and $`\psi : E_2 \to E_1`
be continuous on open sets $`U \subseteq E_1` and $`V \subseteq E_2`. The composite
$`\psi \circ \varphi` restricts to a map $`k : U' \to E_1` on $`U' = U \cap \varphi^{-1}(V)` and
$`\varphi \circ \psi` to a map $`l : V' \to E_2` on $`V' = V \cap \psi^{-1}(U)` (neither need map
its domain into itself), and they have the same fixed-point index:
$`i(\psi \circ \varphi) = i(\varphi \circ \psi)`. -/
theorem fixedPointIndex_comp_comm (hφ : ContinuousOn φ U) (hψ : ContinuousOn ψ V)
    (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) (k : C(U', E₁))
    (hk : ∀ z : U', k z = ψ (φ z)) (l : C(V', E₂)) (hl : ∀ w : V', l w = φ (ψ w)) :
    k.fixedPointIndex = l.fixedPointIndex := by
  by_cases hK : IsCompact {w | l w = w}
  swap
  · have hK' : ¬IsCompact {z | k z = z} := fun h ↦
      hK (isCompact_setOf_apply_eq hφ hU' hV' hk hl h)
    rw [k.fixedPointIndex_of_not_isCompact hK', l.fixedPointIndex_of_not_isCompact hK]
  -- Replace `ψ` by a differentiable `ψ'` on smaller open sets `W₂ ⊆ V` and `W₁ ⊆ U`.
  obtain ⟨ψ', W₂, W₁, hψ', hW₂U, hW₁, k', l', hk', hl', hkk', hll', hK'⟩ :=
    exists_differentiable_fixedPointIndex_eq hφ hψ hU' hV' k hk l hl hK
  have hW₂ : (W₂ : Set E₂) = (W₂ : Set E₂) ∩ ψ' ⁻¹' U := (inter_eq_left.2 hW₂U).symm
  -- Exchanging the roles of the two maps, replace `φ` by a differentiable `φ'` as well.
  obtain ⟨φ', W₁', W₂', hφ', hW₁'W₂, hW₂', l'', k'', hl'', hk'', hll'', hkk'', hK''⟩ :=
    exists_differentiable_fixedPointIndex_eq hψ'.continuous.continuousOn hφ hW₂ hW₁ l' hl' k' hk'
      (isCompact_setOf_apply_eq hψ'.continuous.continuousOn hW₂ hW₁ hl' hk' hK')
  have hW₁' : (W₁' : Set E₁) = (W₁' : Set E₁) ∩ φ' ⁻¹' W₂ := (inter_eq_left.2 hW₁'W₂).symm
  -- Both maps are now differentiable.
  rw [hkk', hll', hkk'', hll'']
  exact fixedPointIndex_comp_comm_of_differentiableOn hφ'.differentiableOn hψ'.differentiableOn
    hW₁' hW₂' k'' hk'' l'' hl''
    (isCompact_setOf_apply_eq hφ'.continuous.continuousOn hW₁' hW₂' hk'' hl'' hK'')

/-- *The fixed-point index is invariant under topological changes of coordinates.* Let {lean}`e` be
a homeomorphism from an open set {lean}`e.source` of {lean}`E₁` onto an open set {lean}`e.target` of
{lean}`E₂`, and $`f : U \to E_1` a continuous map of an open set $`U \subseteq E_1`, the restriction
of $`F : E_1 \to E_1`, all of whose fixed points lie in {lean}`e.source`. The conjugate
$`e \circ F \circ e^{-1}` is defined on the open set $`V =` {lean}`e.target`
$`\cap e^{-1}(U \cap F^{-1}(S))` with $`S` = {lean}`e.source`, and its restriction {lean}`g` to
{lean}`V` has the fixed-point index of {lean}`f`. Neither {lean}`e` nor {lean}`f` needs to be
differentiable, and {lean}`e` need not preserve orientation. -/
theorem fixedPointIndex_eq_of_openPartialHomeomorph {f : C(U, E₁)} {F : E₁ → E₁}
    (hf : ∀ z : U, f z = F z) {e : OpenPartialHomeomorph E₁ E₂}
    (hfix : ∀ z : U, f z = z → (z : E₁) ∈ e.source)
    (hV : (V : Set E₂) = e.target ∩ e.symm ⁻¹' ((U : Set E₁) ∩ F ⁻¹' e.source)) {g : C(V, E₂)}
    (hg : ∀ w : V, g w = e (F (e.symm w))) : g.fixedPointIndex = f.fixedPointIndex := by
  have hF : ContinuousOn F U := continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr hf)
  -- `f` restricted to `U₁ = U ∩ F⁻¹(e.source)` is `e⁻¹ ∘ (e ∘ F)`, and `g` is `(e ∘ F) ∘ e⁻¹`.
  obtain ⟨U₁, hU₁⟩ : ∃ W : Opens E₁, (W : Set E₁) = (U : Set E₁) ∩ F ⁻¹' e.source :=
    ⟨⟨_, hF.isOpen_inter_preimage U.isOpen e.open_source⟩, rfl⟩
  have hU₁U : U₁ ≤ U := fun z hz ↦ (hU₁.subset hz).1
  have hU₁' : (U₁ : Set E₁) = (U₁ : Set E₁) ∩ (fun z ↦ e (F z)) ⁻¹' e.target :=
    (inter_eq_left.2 fun z hz ↦ e.map_source (hU₁.subset hz).2).symm
  rw [← f.fixedPointIndex_comp_inclusion hU₁U fun z hz ↦ hU₁.superset
    ⟨z.property, by rw [mem_preimage, ← hf, hz]; exact hfix z hz⟩]
  refine (fixedPointIndex_comp_comm (φ := fun z ↦ e (F z)) (V := ⟨e.target, e.open_target⟩)
    (e.continuousOn.comp (hF.mono fun z hz ↦ (hU₁.subset hz).1) fun z hz ↦ (hU₁.subset hz).2)
    e.continuousOn_symm hU₁' (hV.trans (by simp [hU₁])) _ (fun z ↦ ?_) g hg).symm
  -- The inclusion `U₁ → U` does not move points of `E₁`.
  rw [comp_apply, hf]
  exact (e.left_inv (hU₁.subset z.property).2).symm


/-! ### The local index under topological changes of coordinates -/

omit [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- *The fixed points of a conjugate.* If {lean}`F` maps a set {lean}`W ⊆ e.source` into
{lean}`e.source` and its only fixed point in {lean}`W` is {lean}`x`, then the only fixed point of
the conjugate $`e \circ F \circ e^{-1}` on an open set $`V' \subseteq e(W)` is {lean}`e x`. -/
private theorem setOf_apply_eq_eq_singleton_of_openPartialHomeomorph
    {e : OpenPartialHomeomorph E₁ E₂} {W : Set E₁} {F : E₁ → E₁} {x : E₁}
    (hW : ∀ y ∈ W, y ∈ e.source ∧ F y ∈ e.source ∧ (F y = y → y = x)) (hxW : x ∈ W)
    (hFx : F x = x) (hV' : (V' : Set E₂) ⊆ e.target ∩ e.symm ⁻¹' W) {g : C(V', E₂)}
    (hg : ∀ w : V', g w = e (F (e.symm w))) (hxV' : e x ∈ V') :
    {w : V' | g w = w} = {⟨e x, hxV'⟩} := by
  ext w
  have hwt := hV' w.property
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨hys, hfys, hiso⟩ := hW _ hwt.2
    have hFy : F (e.symm w) = e.symm w :=
      e.injOn hfys hys (by rw [← hg, e.right_inv hwt.1]; exact hw)
    exact Subtype.ext (by rw [← e.right_inv hwt.1, hiso hFy])
  · rintro rfl
    rw [mem_ofPred_eq, hg, e.left_inv (hW x hxW).1, hFx]

/-- *The local index under a topological change of coordinates, at an isolated fixed point.* Suppose
that, near the fixed point {lean}`x` of {lean}`f`, the points $`y` lie in {lean}`U` and in
{lean}`e.source`, $`e(y)` lies in {lean}`V`, $`f(y)` lies in {lean}`e.source`, {lean}`e` conjugates
{lean}`f` to {lean}`g`, and {lean}`x` is the only fixed point of {lean}`f`. Then {lean}`g` has the
local index of {lean}`f` at {lean}`e x`. -/
private theorem localFixedPointIndex_eq_of_openPartialHomeomorph_of_eventually {f : C(U, E₁)}
    {g : C(V, E₂)} {x : U} (hx : f x = x) {e : OpenPartialHomeomorph E₁ E₂} (hxV : e x ∈ V)
    (h : ∀ᶠ y in 𝓝 (x : E₁), ∃ hyU : y ∈ U, y ∈ e.source ∧ f ⟨y, hyU⟩ ∈ e.source ∧
      ∃ hyV : e y ∈ V, g ⟨e y, hyV⟩ = e (f ⟨y, hyU⟩) ∧ (f ⟨y, hyU⟩ = y → y = x)) :
    g.localFixedPointIndex ⟨e x, hxV⟩ = f.localFixedPointIndex x := by
  obtain ⟨t, ht, hto, hxt⟩ := _root_.eventually_nhds_iff.1 h
  -- `W` is an open neighbourhood of `x` on which all the conditions hold, and `F` extends `f`.
  set W : Opens E₁ := ⟨t, hto⟩
  have hWU : W ≤ U := fun y hy ↦ (ht y hy).1
  set fW : C(W, E₁) := f.comp (inclusion hWU)
  have hfW (z : W) : fW z = f ⟨z, hWU z.property⟩ := rfl
  classical
  let F : E₁ → E₁ := fun y ↦ if hy : y ∈ U then f ⟨y, hy⟩ else y
  have hF (z : W) : fW z = F z := by simp [F, hfW, hWU z.property]
  have hWF (y : E₁) (hy : y ∈ t) : y ∈ e.source ∧ F y ∈ e.source ∧ (F y = y → y = x) := by
    obtain ⟨hyU, hys, hfys, -, -, hiso⟩ := ht y hy
    simpa only [F, hyU, ↓reduceDIte] using ⟨hys, hfys, hiso⟩
  -- On `W`, the only fixed point of `f` is `x`.
  have hfixW : {z : W | fW z = z} = {⟨x, hxt⟩} := by
    ext z
    refine ⟨fun hz ↦ ?_, ?_⟩
    · obtain ⟨_, _, _, _, _, hiso⟩ := ht z z.property
      exact Subtype.ext (hiso hz)
    rintro rfl
    exact hx
  -- The conjugate of `f` lives on `V₂ = e(W)`, which lies in `V`.
  set V₂ : Opens E₂ := ⟨e.target ∩ e.symm ⁻¹' t, e.isOpen_inter_preimage_symm hto⟩
  have hsymm (w : V₂) : e.symm w ∈ W := w.property.2
  have hV₂V : V₂ ≤ V := fun w hw ↦ by
    obtain ⟨_, _, _, hyV, _⟩ := ht _ hw.2
    simpa [e.right_inv hw.1] using hyV
  set g₂ : C(V₂, E₂) := g.comp (inclusion hV₂V)
  have hg₂ (w : V₂) : g₂ w = e (F (e.symm w)) := by
    obtain ⟨hyU, -, -, hyV, hyconj, -⟩ := ht _ (hsymm w)
    rw [← hF ⟨_, hsymm w⟩, hfW, ← hyconj]
    exact congrArg g (Subtype.ext (e.right_inv w.property.1).symm)
  have hxV₂ : e x ∈ V₂ := ⟨e.map_source (hWF x hxt).1, by simpa [e.left_inv (hWF x hxt).1]⟩
  have hFx : F x = x := by simpa only [F, x.property, ↓reduceDIte] using hx
  -- The indices of `f` on `W` and of its conjugate on `V₂` agree.
  have hW := fixedPointIndex_eq_of_openPartialHomeomorph (f := fW) hF
    (fun z _ ↦ (hWF z z.property).1) (V := V₂) (g := g₂) ?_ hg₂
  · have hfixV₂ :=
      setOf_apply_eq_eq_singleton_of_openPartialHomeomorph hWF hxt hFx subset_rfl hg₂ hxV₂
    rwa [fW.fixedPointIndex_eq_localFixedPointIndex hfixW,
      g₂.fixedPointIndex_eq_localFixedPointIndex hfixV₂, localFixedPointIndex_comp_inclusion,
      localFixedPointIndex_comp_inclusion] at hW
  · ext w
    simp only [Opens.coe_mk, mem_inter_iff, mem_preimage, SetLike.mem_coe, V₂]
    exact ⟨fun hw ↦ ⟨hw.1, hw.2, (hWF _ hw.2).2.1⟩, fun hw ↦ ⟨hw.1, hw.2.1⟩⟩

/-- *The local fixed-point index is invariant under topological changes of coordinates.* Let
$`f : U \to E_1` and $`g : V \to E_2` be continuous maps of open sets and {lean}`x` a fixed point of
{lean}`f`. If a homeomorphism {lean}`e` from an open set {lean}`e.source` containing {lean}`x` of
{lean}`E₁` onto an open set of {lean}`E₂` conjugates {lean}`f` to {lean}`g` near {lean}`x`, that is
$`g(e(z)) = e(f(z))` for $`z` near {lean}`x`, then the local fixed-point index of {lean}`g` at
{lean}`e x` is that of {lean}`f` at {lean}`x`. Neither {lean}`e` nor {lean}`f` needs to be
differentiable, and {lean}`e` need not preserve orientation. -/
theorem localFixedPointIndex_eq_of_openPartialHomeomorph {f : C(U, E₁)} {g : C(V, E₂)} {x : U}
    (hx : f x = x) {e : OpenPartialHomeomorph E₁ E₂} (hxe : (x : E₁) ∈ e.source) (hxV : e x ∈ V)
    (hconj : ∀ᶠ z : U in 𝓝 x, ∀ hz : e z ∈ V, g ⟨e z, hz⟩ = e (f z)) :
    g.localFixedPointIndex ⟨e x, hxV⟩ = f.localFixedPointIndex x := by
  -- The conditions of the isolated case, except the isolation, hold near `x`.
  have hfx : ∀ᶠ z : U in 𝓝 x, f z ∈ e.source :=
    f.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by rwa [hx]))
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hconj hfx
  have hbase : ∀ᶠ y in 𝓝 (x : E₁), ∀ hyU : y ∈ U, y ∈ e.source ∧ f ⟨y, hyU⟩ ∈ e.source ∧
      ∃ hyV : e y ∈ V, g ⟨e y, hyV⟩ = e (f ⟨y, hyU⟩) := by
    filter_upwards [e.open_source.mem_nhds hxe, (e.continuousAt hxe).preimage_mem_nhds
      (V.isOpen.mem_nhds hxV), hconj, hfx] with y hys hyV hyc hyf hyU
    exact ⟨hys, hyf ⟨y, hyU⟩ rfl, hyV, hyc ⟨y, hyU⟩ rfl hyV⟩
  have hU : ∀ᶠ y in 𝓝 (x : E₁), y ∈ U := U.isOpen.mem_nhds x.property
  -- If `x` is an isolated fixed point of `f`, the isolated case applies.
  have key (hiso : ∀ᶠ y in 𝓝 (x : E₁), ∀ hyU : y ∈ U, f ⟨y, hyU⟩ = y → y = x) :
      g.localFixedPointIndex ⟨e x, hxV⟩ = f.localFixedPointIndex x := by
    refine localFixedPointIndex_eq_of_openPartialHomeomorph_of_eventually hx hxV ?_
    filter_upwards [hU, hbase, hiso] with y hyU hy hyiso
    obtain ⟨hys, hfys, hyV, hyc⟩ := hy hyU
    exact ⟨hyU, hys, hfys, hyV, hyc, hyiso hyU⟩
  by_cases hf : ∀ᶠ z in 𝓝[≠] x, f z ≠ z
  · -- `x` is an isolated fixed point of `f`.
    refine key ?_
    rw [eventually_nhdsWithin_iff, nhds_subtype_eq_comap, Filter.eventually_comap] at hf
    filter_upwards [hf] with y hy hyU hfy
    by_contra hne
    exact hy ⟨y, hyU⟩ rfl (fun h ↦ hne (congrArg Subtype.val h)) hfy
  by_cases hg : ∀ᶠ w in 𝓝[≠] (⟨e x, hxV⟩ : V), g w ≠ w
  · -- `e x` is an isolated fixed point of `g`, so `x` is one of `f`.
    refine key ?_
    rw [eventually_nhdsWithin_iff, nhds_subtype_eq_comap, Filter.eventually_comap] at hg
    filter_upwards [(e.continuousAt hxe).eventually hg, hbase] with y hy hyb hyU hfy
    obtain ⟨hys, -, hyV, hyc⟩ := hyb hyU
    have hfix : g ⟨e y, hyV⟩ = e y := by rw [hyc, hfy]
    by_contra hne
    refine hy ⟨e y, hyV⟩ rfl (fun h ↦ hne (e.injOn hys hxe ?_)) hfix
    exact congrArg Subtype.val h
  -- Otherwise neither fixed point is isolated, and both indices vanish.
  rw [Filter.not_eventually] at hf hg
  rw [g.localFixedPointIndex_of_frequently_eq (hg.mono fun _ h ↦ not_not.1 h),
    f.localFixedPointIndex_of_frequently_eq (hf.mono fun _ h ↦ not_not.1 h)]


/-- *The local fixed-point index is invariant under smooth changes of coordinates.* If a map
$`h : E_1 \to E_2` with invertible strict derivative at a fixed point {lean}`x` of {lean}`f`
conjugates {lean}`f` to {lean}`g` near {lean}`x`, that is $`g(h(z)) = h(f(z))` for $`z` near
{lean}`x`, then the local fixed-point index of {lean}`g` at {lean}`h x` is that of {lean}`f` at
{lean}`x`. This holds whether or not {lean}`h` preserves orientation. -/
theorem localFixedPointIndex_eq_of_hasStrictFDerivAt {f : C(U, E₁)} {g : C(V, E₂)} {x : U}
    (hx : f x = x) {h : E₁ → E₂} {A : E₁ ≃L[ℝ] E₂} (hh : HasStrictFDerivAt h (A : E₁ →L[ℝ] E₂) x)
    (hxV : h x ∈ V) (hconj : ∀ᶠ z : U in 𝓝 x, ∀ hz : h z ∈ V, g ⟨h z, hz⟩ = h (f z)) :
    g.localFixedPointIndex ⟨h x, hxV⟩ = f.localFixedPointIndex x := by
  -- By the inverse function theorem, `h` is a homeomorphism near `x`.
  obtain ⟨e, hxe, rfl⟩ : ∃ e : OpenPartialHomeomorph E₁ E₂, (x : E₁) ∈ e.source ∧ ⇑e = h :=
    ⟨_, hh.mem_toOpenPartialHomeomorph_source, hh.toOpenPartialHomeomorph_coe⟩
  exact localFixedPointIndex_eq_of_openPartialHomeomorph hx hxe hxV hconj

end ContinuousMap
