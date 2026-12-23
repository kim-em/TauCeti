/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Body
import scripts.DocRoles

set_option doc.verso true

/-!
# Functionals on sets that are continuous on convex bodies

A convex body in a real seminormed space $`E` is a nonempty compact convex set, and the convex
bodies form the pseudometric space {name}`ConvexBody` $`E` under the Hausdorff distance. In integral
geometry a functional is defined on all sets, $`\varphi : \operatorname{Set}(E) \to \mathbb{R}`, so
that it can be evaluated at an intersection of convex bodies, which may be empty; the functional is
_continuous_ when its restriction to the convex bodies is continuous for the Hausdorff metric. This
is the continuity hypothesis of Hadwiger's characterization of the intrinsic volumes and of
Groemer's extension of a valuation to finite unions of convex bodies.

This file defines the predicate {forward_lean}`TauCeti.IsHausdorffContinuous φ` and gives its
basic API. The predicate constrains $`\varphi` on nonempty compact convex sets only: its values on
the empty set and on sets that are not convex bodies are free.

## Main definitions

* {forward_lean}`TauCeti.IsHausdorffContinuous φ`: the functional
  $`\varphi : \operatorname{Set}(E) \to \mathbb{R}` is continuous on {name}`ConvexBody` $`E`.

## Main results

* {forward}`TauCeti.IsHausdorffContinuous.congr`: the predicate depends only on the values of the
  functional at nonempty compact convex sets.
* {forward}`TauCeti.isHausdorffContinuous_iff_hausdorffDist`: the $`\varepsilon`–$`\delta` form, in
  terms of nonempty compact convex sets and their Hausdorff distance.
* {forward}`TauCeti.IsHausdorffContinuous.tendsto`: if $`\varphi` is continuous on convex bodies,
  $`K(i)` is a nonempty compact convex set eventually along a filter $`l` and converges in the
  Hausdorff distance to a nonempty compact convex set $`K_0`, then $`\varphi(K(i))` converges to
  $`\varphi K_0`.
* {forward}`TauCeti.isHausdorffContinuous_const`, {forward}`TauCeti.IsHausdorffContinuous.add`,
  {forward}`TauCeti.IsHausdorffContinuous.neg`, {forward}`TauCeti.IsHausdorffContinuous.sub`,
  {forward}`TauCeti.IsHausdorffContinuous.const_mul`,
  {forward}`TauCeti.isHausdorffContinuous_finsetSum`: the continuous functionals are closed under
  linear combinations.
* {forward}`TauCeti.IsHausdorffContinuous.comp_add_right`: for $`\varphi` continuous on convex
  bodies and a compact convex set $`B`, $`K \mapsto \varphi (K + B)` is continuous on convex bodies.
* {forward}`TauCeti.IsHausdorffContinuous.comp_image`: for $`\varphi` continuous on convex bodies
  and a continuous linear map $`f`, $`K \mapsto \varphi (f '' K)` is continuous on convex bodies.

## References

* R. Schneider and W. Weil, _Stochastic and Integral Geometry_, Springer, 2008: the property
  list of p. 601 (continuity of the intrinsic volumes for the Hausdorff metric), and
  Theorem 14.4.2, p. 620, and Theorem 14.4.6, p. 628 (Groemer's extension theorem and Hadwiger's
  characterization theorem, for continuous valuations).
* The lean-MSSS project ([https://github.com/bjbraams/lean-MSSS][leanMSSS], file
  MSSS/StochasticGeometry/IntegralGeometry.lean) defines the predicate
  {forward (full := TauCeti.IsHausdorffContinuous)}`IsHausdorffContinuous` on Euclidean spaces by
  the $`\varepsilon`–$`\delta` condition of
  {forward}`TauCeti.isHausdorffContinuous_iff_hausdorffDist`.

[leanMSSS]: https://github.com/bjbraams/lean-MSSS
-/

public section

open Filter Metric
open scoped Pointwise Topology

namespace TauCeti

section Seminormed

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F]
  [NormedSpace ℝ F] {φ ψ : Set E → ℝ}

/-- A functional {lean}`φ` on the sets of a real seminormed space {lean}`E` is _continuous on convex
bodies_ if its restriction to the nonempty compact convex sets is continuous for the Hausdorff
distance, that is, if $`K \mapsto \varphi K` is continuous on {lean}`ConvexBody E`. Nothing is asked
of {lean}`φ` on the empty set or on sets that are not convex bodies. -/
def IsHausdorffContinuous (φ : Set E → ℝ) : Prop :=
  Continuous fun K : ConvexBody E ↦ φ K

/-- A functional is continuous on convex bodies if and only if its restriction to
{lean}`ConvexBody E` is continuous. -/
theorem isHausdorffContinuous_def :
    IsHausdorffContinuous φ ↔ Continuous fun K : ConvexBody E ↦ φ K :=
  Iff.rfl

alias ⟨IsHausdorffContinuous.continuous, _⟩ := isHausdorffContinuous_def

/-- Continuity on convex bodies depends only on the values at nonempty compact convex sets: a
functional that agrees there with one that is continuous on convex bodies is continuous on convex
bodies. -/
theorem IsHausdorffContinuous.congr (hφ : IsHausdorffContinuous φ)
    (h : ∀ K : Set E, IsCompact K → Convex ℝ K → K.Nonempty → φ K = ψ K) :
    IsHausdorffContinuous ψ :=
  isHausdorffContinuous_def.2 <|
    hφ.continuous.congr fun K ↦ h K K.isCompact K.convex K.nonempty

/-- The $`\varepsilon`–$`\delta` form of continuity on convex bodies: {lean}`φ` is continuous on
convex bodies if and only if, for every nonempty compact convex set $`K` and every
$`\varepsilon > 0`, there is $`\delta > 0` such that $`\varphi L` is within $`\varepsilon` of
$`\varphi K` for every nonempty compact convex set $`L` at Hausdorff distance less than $`\delta`
from $`K`. -/
theorem isHausdorffContinuous_iff_hausdorffDist :
    IsHausdorffContinuous φ ↔ ∀ K : Set E, IsCompact K → Convex ℝ K → K.Nonempty → ∀ ε > 0,
      ∃ δ > 0, ∀ L : Set E, IsCompact L → Convex ℝ L → L.Nonempty →
        hausdorffDist L K < δ → dist (φ L) (φ K) < ε := by
  simp only [isHausdorffContinuous_def, Metric.continuous_iff, ← ConvexBody.hausdorffDist_coe]
  constructor
  · intro h K hK hKc hKn ε hε
    obtain ⟨δ, hδ, H⟩ := h ⟨K, hKc, hK, hKn⟩ ε hε
    simp only [ConvexBody.coe_mk] at H
    refine ⟨δ, hδ, fun L hL hLc hLn hd ↦ ?_⟩
    simpa only [ConvexBody.coe_mk] using
      H ⟨L, hLc, hL, hLn⟩ (by simpa only [ConvexBody.coe_mk] using hd)
  · intro h K ε hε
    obtain ⟨δ, hδ, H⟩ := h K K.isCompact K.convex K.nonempty ε hε
    exact ⟨δ, hδ, fun L hd ↦ H L L.isCompact L.convex L.nonempty hd⟩

/-- Let {lean}`φ` be continuous on convex bodies, {lean}`K₀` a nonempty compact convex set, and
$`K(i)` a family of sets that is, eventually along the filter {lean}`l`, a nonempty compact convex
set (it need not be one for every $`i`). If $`K(i)` converges to {lean}`K₀` in the Hausdorff
distance, then $`\varphi(K(i))` converges to {lean}`φ K₀`. -/
theorem IsHausdorffContinuous.tendsto (hφ : IsHausdorffContinuous φ) {ι : Type*} {l : Filter ι}
    {K : ι → Set E} {K₀ : Set E} (hK₀ : IsCompact K₀) (hK₀c : Convex ℝ K₀) (hK₀n : K₀.Nonempty)
    (hK : ∀ᶠ i in l, IsCompact (K i) ∧ Convex ℝ (K i) ∧ (K i).Nonempty)
    (h : Tendsto (fun i ↦ hausdorffDist (K i) K₀) l (𝓝 0)) :
    Tendsto (fun i ↦ φ (K i)) l (𝓝 (φ K₀)) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, H⟩ := isHausdorffContinuous_iff_hausdorffDist.1 hφ K₀ hK₀ hK₀c hK₀n ε hε
  filter_upwards [hK, h.eventually_lt_const hδ] with i hi hd
  exact H (K i) hi.1 hi.2.1 hi.2.2 hd

/-! ### Linear combinations -/

/-- A constant functional is continuous on convex bodies. -/
@[simp]
theorem isHausdorffContinuous_const (c : ℝ) : IsHausdorffContinuous fun _ : Set E ↦ c :=
  isHausdorffContinuous_def.2 continuous_const

/-- The sum of two functionals that are continuous on convex bodies is continuous on convex
bodies. -/
theorem IsHausdorffContinuous.add (hφ : IsHausdorffContinuous φ) (hψ : IsHausdorffContinuous ψ) :
    IsHausdorffContinuous fun K ↦ φ K + ψ K :=
  isHausdorffContinuous_def.2 (hφ.continuous.add hψ.continuous)

/-- The negative of a functional that is continuous on convex bodies is continuous on convex
bodies. -/
theorem IsHausdorffContinuous.neg (hφ : IsHausdorffContinuous φ) :
    IsHausdorffContinuous fun K ↦ -φ K :=
  isHausdorffContinuous_def.2 hφ.continuous.neg

/-- The difference of two functionals that are continuous on convex bodies is continuous on convex
bodies. -/
theorem IsHausdorffContinuous.sub (hφ : IsHausdorffContinuous φ) (hψ : IsHausdorffContinuous ψ) :
    IsHausdorffContinuous fun K ↦ φ K - ψ K :=
  isHausdorffContinuous_def.2 (hφ.continuous.sub hψ.continuous)

/-- A constant multiple of a functional that is continuous on convex bodies is continuous on
convex bodies. -/
theorem IsHausdorffContinuous.const_mul (hφ : IsHausdorffContinuous φ) (c : ℝ) :
    IsHausdorffContinuous fun K ↦ c * φ K :=
  isHausdorffContinuous_def.2 (hφ.continuous.const_mul c)

/-- A finite sum of functionals that are continuous on convex bodies is continuous on convex
bodies. -/
theorem isHausdorffContinuous_finsetSum {ι : Type*} (s : Finset ι) {φ : ι → Set E → ℝ}
    (hφ : ∀ i ∈ s, IsHausdorffContinuous (φ i)) :
    IsHausdorffContinuous fun K ↦ ∑ i ∈ s, φ i K :=
  isHausdorffContinuous_def.2 (continuous_finsetSum s fun i hi ↦ (hφ i hi).continuous)

/-! ### Minkowski sums and linear images -/

/-- If {lean}`φ` is continuous on convex bodies and {lean}`B` is a compact convex set, then
$`K \mapsto \varphi (K + B)` is continuous on convex bodies. For empty {lean}`B` it is the constant
$`\varphi \emptyset`. -/
theorem IsHausdorffContinuous.comp_add_right (hφ : IsHausdorffContinuous φ) {B : Set E}
    (hB : IsCompact B) (hBc : Convex ℝ B) : IsHausdorffContinuous fun K ↦ φ (K + B) := by
  rcases B.eq_empty_or_nonempty with rfl | hBn
  · simpa only [Set.add_empty] using isHausdorffContinuous_const (φ ∅)
  · rw [isHausdorffContinuous_def]
    simpa only [Function.comp_def, ConvexBody.coe_add, ConvexBody.coe_mk] using
      hφ.continuous.comp (ConvexBody.lipschitzWith_add_right ⟨B, hBc, hB, hBn⟩).continuous

/-- If {lean}`φ` is continuous on the convex bodies of {lean}`F` and {lean}`f : E →L[ℝ] F` is a
continuous linear map, then $`K \mapsto \varphi (f '' K)` is continuous on the convex bodies of
{lean}`E`. -/
theorem IsHausdorffContinuous.comp_image {φ : Set F → ℝ} (hφ : IsHausdorffContinuous φ)
    (f : E →L[ℝ] F) : IsHausdorffContinuous fun K : Set E ↦ φ (f '' K) := by
  rw [isHausdorffContinuous_def]
  simpa only [Function.comp_def, ConvexBody.coe_map] using
    hφ.continuous.comp (ConvexBody.lipschitzWith_map f).continuous

end Seminormed

end TauCeti
