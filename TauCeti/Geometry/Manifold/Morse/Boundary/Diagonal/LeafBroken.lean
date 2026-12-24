/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.YSliceOrientation
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.TargetBroken
import TauCeti.Analysis.Normed.Module.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# Orientations of the Y-slices near a Y-flow line broken at a leaf

Let $`f_0`, $`f_1` and $`f_2` be Morse functions on a compact boundaryless manifold $`M`, with
pseudo-gradients $`X_0`, $`X_1` and $`X_2` adapted to them and linear in Morse charts. At a point
$`w` of the Y-slice $`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)` the comparison map
$`C_{p,qr}(w) : V_p \to V_q \times V_r` ({name}`TauCeti.IsAdaptedPseudoGradient.morseYComparison`)
reads the unstable frame of $`W^u_{X_0}(p)` through the normal coordinates of $`W^s_{X_1}(q)` and of
$`W^s_{X_2}(r)`; its kernel is the tangent space of the Y-slice, which
{name}`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation` orients from the orientation $`o_0`
of $`V_p` and the ordered product orientation $`o_1 \times o_2` of $`V_q \times V_r`, subspace
first.

When $`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r) + 1` the Y-slice is
one-dimensional, and some of its arcs break at a leaf. At the first leaf they accumulate on
configurations $`(y_0, z_0)` of a point $`y_0` of a rigid Y-slice
$`W^u_{X_0}(p) \cap W^s_{X_1}(b) \cap W^s_{X_2}(r)`, for a critical point $`b` of $`f_1` with
$`\operatorname{ind}(b) = \operatorname{ind}(q) + 1`, and a trajectory of $`X_1` from $`b` to $`q`
through $`z_0`; at the second leaf symmetrically, with a critical point $`c` of $`f_2` with
$`\operatorname{ind}(c) = \operatorname{ind}(r) + 1` and a trajectory of $`X_2` from $`c` to $`r`.
These are the Y-flow lines of {name}`TauCeti.morseFirstLeafBrokenDiagonalSet` and
{name}`TauCeti.morseSecondLeafBrokenDiagonalSet`, and each carries the product
$`\varepsilon(y_0) \varepsilon(z_0)` of the sign of its Y-flow line
({name}`TauCeti.IsAdaptedPseudoGradient.morseYSign`) and of the sign of its trajectory
({name}`TauCeti.IsAdaptedPseudoGradient.trajectorySign`):
{name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Broken")}`TauCeti.IsAdaptedPseudoGradient.morseFirstLeafBrokenDiagonalSign`
and
{name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Broken")}`TauCeti.IsAdaptedPseudoGradient.morseSecondLeafBrokenDiagonalSign`.
This file compares the orientation of the arcs near such a configuration with that sign, as
{module}`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.TargetBroken` does for the intersections of a
pair.

* *The comparison maps converge.* Let $`w_n` be points of the Y-slice tending to $`y_0`, with times
  $`T_n \to \infty` such that $`\Psi_{T_n} w_n \to z_0` for the flow $`\Psi` of the pseudo-gradient
  of the broken leaf. At the first leaf, the first component of $`C_{p,qr}(w_n)` tends to
  $`\operatorname{snd} \circ C_{bq}(z_0) \circ C_{pb}(y_0)` by the dual λ-lemma,
  {name}`TauCeti.IsAdaptedPseudoGradient.tendsto_pairComparison_of_targetBroken`, while the second
  component tends to $`C_{pr}(y_0)` by continuity
  ({forward}`TauCeti.IsAdaptedPseudoGradient.tendsto_morseYComparison_of_firstLeafBroken`); at the
  second leaf the roles of the components are exchanged
  ({forward}`TauCeti.IsAdaptedPseudoGradient.tendsto_morseYComparison_of_secondLeafBroken`).
* *The orientation of the limiting kernel.* Under the Morse–Smale conditions the comparison map $`A`
  of the rigid Y-flow line and the comparison map $`B` of the trajectory are isomorphisms. At the
  first leaf, $`A : V_p \to V_b \times V_r` and $`B : V_b \to \mathbb{R} \times V_q` combine, after
  reassociating $`(\mathbb{R} \times V_q) \times V_r` as $`\mathbb{R} \times (V_q \times V_r)`, to
  an isomorphism $`\hat{A} : V_p \to \mathbb{R} \times (V_q \times V_r)` carrying $`o_0` to
  $`\varepsilon(y_0) \varepsilon(z_0)` times $`[\mathbb{R}] \times (o_1 \times o_2)`
  ({name}`Orientation.map_prodAssoc_prod`), and the limit is the second component of
  {forward_lean}`Â`. So a vector $`v` spanning its kernel is positive exactly when
  $`\varepsilon(y_0) \varepsilon(z_0) df_1 (F_b (C_{pb}(y_0) v)) > 0`, where $`F_b` is the unstable
  frame of $`W^u_{X_1}(b)` at $`z_0`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_firstLeafBroken)}`basis_orientation_eq_shortExactLeft_ker_iff_of_firstLeafBroken`).
  At the second leaf, the direction $`\mathbb{R}` of the trajectory has to move past $`V_q` to the
  front, which costs the Koszul sign $`(-1)^{\operatorname{ind}(q)}`
  ({name}`Orientation.map_prodAssoc_symm_trans_prodComm_prod`): a vector $`v` of the kernel is
  positive exactly when
  $`(-1)^{\operatorname{ind}(q)} \varepsilon(y_0) \varepsilon(z_0) df_2 (F_c (C_{pc}(y_0) v)) > 0`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_secondLeafBroken)}`basis_orientation_eq_shortExactLeft_ker_iff_of_secondLeafBroken`).
  In both cases the linear algebra is
  {name}`Orientation.basis_orientation_eq_shortExactLeft_ker_comp_snd_iff`.
* *The orientation of the arcs.* The orientations of the kernels of convergent surjections, read on
  vectors converging to a basis of the limiting kernel, are eventually that of the limit
  ({name}`Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto`). So at the points
  $`w_n`, a vector of $`V_p` close to $`v` spanning the tangent line of the Y-slice, read through
  the unstable frame, is positive for its orientation exactly when the sign criterion above holds
  ({forward}`TauCeti.IsAdaptedPseudoGradient.eventually_morseYSliceOrientation_eq_iff_of_firstLeafBroken`,
  {forward}`TauCeti.IsAdaptedPseudoGradient.eventually_morseYSliceOrientation_eq_iff_of_secondLeafBroken`).

The Koszul sign is the one of the tensor differential
$`\partial_1 \otimes 1 + \varepsilon_1 \otimes \partial_2`, with
$`\varepsilon_1(q) = (-1)^{\operatorname{ind}(q)} q`, in the chain-map identity of the integral
Morse diagonal
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Broken")}`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_comp_signedMorseBoundary_eq_iff`).
The ends broken at the root are treated in
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.RootBroken`.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.tendsto_morseYComparison_of_firstLeafBroken)}`tendsto_morseYComparison_of_firstLeafBroken`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.tendsto_morseYComparison_of_secondLeafBroken)}`tendsto_morseYComparison_of_secondLeafBroken`:
  the limits of the comparison maps near a Y-flow line broken at a leaf.
* In the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.surjective_snd_comp_trajectoryComparison_comp_pairComparison_prod_pairComparison)}`surjective_snd_comp_trajectoryComparison_comp_pairComparison_prod_pairComparison`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.surjective_pairComparison_prod_snd_comp_trajectoryComparison_comp_pairComparison)}`surjective_pairComparison_prod_snd_comp_trajectoryComparison_comp_pairComparison`:
  these limits are onto.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_firstLeafBroken)}`basis_orientation_eq_shortExactLeft_ker_iff_of_firstLeafBroken`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_secondLeafBroken)}`basis_orientation_eq_shortExactLeft_ker_iff_of_secondLeafBroken`:
  the orientations of their kernels are given by the signs of the broken Y-flow lines, with the
  Koszul sign at the second leaf.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_morseYSliceOrientation_eq_iff_of_firstLeafBroken)}`eventually_morseYSliceOrientation_eq_iff_of_firstLeafBroken`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_morseYSliceOrientation_eq_iff_of_secondLeafBroken)}`eventually_morseYSliceOrientation_eq_iff_of_secondLeafBroken`:
  so are the orientations of the one-dimensional Y-slice near the broken Y-flow lines.

## References

* S. Mescher, _Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology_,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 and Appendix A (Y-flow lines, the
  boundary of their one-dimensional moduli spaces and its orientation).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and of their
  broken ends).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {p q r : M}
  {φp : MorseChart E f₀ p} {φq : MorseChart E f₁ q} {φr : MorseChart E f₂ r}

/-! ### Breaking at the first leaf -/

section FirstLeaf

variable {b : M} {φb : MorseChart E f₁ b}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφb : ∀ y ∈ φb.toChart.source,
    φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₁ y)) =
      fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφb hφq hφr

/-- *Comparison maps of a Y-slice near a Y-flow line broken at the first leaf.* Let {lean}`y₀` be a
point of the Y-slice $`W^u_{X_0}(p) \cap W^s_{X_1}(b) \cap W^s_{X_2}(r)` and {lean}`z₀` a point of
$`W^u_{X_1}(b) \cap W^s_{X_1}(q)`, on a trajectory of {lean}`X₁` from {lean}`b` to {lean}`q`. Let
$`w_n` be points of the Y-slice $`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)` tending to
{lean}`y₀`, and $`T_n \to \infty` with $`\Psi_{T_n} w_n \to z_0` for the flow $`\Psi` of {lean}`X₁`.
Then the comparison maps $`C_{p,qr}(w_n)` tend to the pair of
$`\operatorname{snd} \circ C_{bq}(z_0) \circ C_{pb}(y_0)` and $`C_{pr}(y_0)`. -/
theorem tendsto_morseYComparison_of_firstLeafBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {y₀ z₀ : M} (hy₀ : y₀ ∈ hX₀.morseYSlice hX₁ hX₂ p b r)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q)
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 y₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseYSlice hX₁ hX₂ p q r) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₁.flow (T n) (w n)) l (𝓝 z₀)) :
    Tendsto (fun n ↦ hX₀.morseYComparison hX₁ hX₂ φp φq φr (w n)) l
      (𝓝 (((ContinuousLinearMap.snd ℝ ℝ _).comp ((hX₁.trajectoryComparison φb φq z₀).comp
        (hX₀.pairComparison hX₁ φp φb y₀))).prod (hX₀.pairComparison hX₂ φp φr y₀))) := by
  -- The first component converges near a configuration broken at the target of the pair
  -- `(X₀, X₁)`, the second by continuity on `W^u_{X₀}(p) ∩ W^s_{X₂}(r)`.
  obtain ⟨hyp, hyb, hyr⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hy₀
  have hwl' := hwl.mono fun _ hn ↦ (hX₀.mem_morseYSlice hX₁ hX₂).1 hn
  have h₁ := tendsto_pairComparison_of_targetBroken hφp hφb hφq hf₀ hf₁ ⟨hyp, hyb⟩ hz₀ hw
    (hwl'.mono fun _ hn ↦ ⟨hn.1, hn.2.1⟩) hT hz
  have h₂ := (continuousWithinAt_pairComparison hφp hφr hf₀ ⟨hyp, hyr⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hw, hwl'.mono fun _ hn ↦ ⟨hn.1, hn.2.2⟩⟩)
  exact tendsto_morseYComparison_of_tendsto_pairComparison h₁ h₂

section Orientation

variable {y₀ z₀ : M}

namespace IsMorseSmaleTriple

/-- *The limit at a Y-flow line broken at the first leaf is onto.* For a Morse–Smale {lean}`X₁`,
forming a Morse–Smale triple with {lean}`X₀` and {lean}`X₂`, with $`b \ne q`, at points {lean}`y₀`
of the Y-slice $`W^u_{X_0}(p) \cap W^s_{X_1}(b) \cap W^s_{X_2}(r)` and {lean}`z₀` of a trajectory of
{lean}`X₁` from {lean}`b` to {lean}`q`, the pair of
$`\operatorname{snd} \circ C_{bq}(z_0) \circ C_{pb}(y_0)` and $`C_{pr}(y_0)` is onto. -/
theorem surjective_snd_comp_trajectoryComparison_comp_pairComparison_prod_pairComparison
    (h₁ : hX₁.IsMorseSmale) (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hbq : b ≠ q) (hy₀ : y₀ ∈ hX₀.morseYSlice hX₁ hX₂ p b r)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q) :
    Surjective (((ContinuousLinearMap.snd ℝ ℝ _).comp ((hX₁.trajectoryComparison φb φq z₀).comp
      (hX₀.pairComparison hX₁ φp φb y₀))).prod (hX₀.pairComparison hX₂ φp φr y₀)) := by
  -- The comparison map of the Y-flow line is onto, and so is that of the trajectory.
  have hA := h.surjective_morseYComparison hφp hφb hφr hf₀ hy₀
  have hB := surjective_trajectoryComparison hφb hφq h₁ hf₁ hbq hz₀
  rintro ⟨w₁, w₂⟩
  obtain ⟨u, hu⟩ := hB (0, w₁)
  obtain ⟨v, hv⟩ := hA (u, w₂)
  rw [morseYComparison_apply, Prod.mk.injEq] at hv
  refine ⟨v, Prod.ext ?_ ?_⟩
  · simp [pairComparison_apply, hv.1, hu]
  · simp [pairComparison_apply, hv.2]

end IsMorseSmaleTriple

/-- *The orientation at a Y-flow line broken at the first leaf.* Let {lean}`X₁` be Morse–Smale,
forming a Morse–Smale triple with {lean}`X₀` and {lean}`X₂`, and {lean}`p` a critical point of
{lean}`f₀`, {lean}`b`, {lean}`q` of {lean}`f₁` and {lean}`r` of {lean}`f₂` with
$`\operatorname{ind}(p) = \operatorname{ind}(b) + \operatorname{ind}(r)` and
$`\operatorname{ind}(b) = \operatorname{ind}(q) + 1`, with orientations {lean}`o₀`, {lean}`ob`,
{lean}`o₁`, {lean}`o₂` of their unstable manifolds. Let {lean}`y₀` be a point of the Y-slice
$`W^u_{X_0}(p) \cap W^s_{X_1}(b) \cap W^s_{X_2}(r)` and {lean}`z₀` a point of a trajectory of
{lean}`X₁` from {lean}`b` to {lean}`q`. Orient the kernel of the limit $`G` of the comparison maps
({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_morseYComparison_of_firstLeafBroken`) from
{lean}`o₀` and $`o_1 \times o_2`, subspace first, as
{name}`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation` orients the Y-slices. Then a vector
$`v` spanning this kernel is positive exactly when
$`\varepsilon(y_0) \varepsilon(z_0) df_1 (F_b (C_{pb}(y_0) v)) > 0`, where $`\varepsilon(y_0)` is
the sign of the Y-flow line, $`\varepsilon(z_0)` the sign of the trajectory, and $`F_b` the unstable
frame of $`W^u_{X_1}(b)` at {lean}`z₀`. -/
theorem basis_orientation_eq_shortExactLeft_ker_iff_of_firstLeafBroken (h₁ : hX₁.IsMorseSmale)
    (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpbr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)
    (hbq : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1)
    (hy₀ : y₀ ∈ hX₀.morseYSlice hX₁ hX₂ p b r)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (e : Basis (Fin 1) ℝ (LinearMap.ker (((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₁.trajectoryComparison φb φq z₀).comp (hX₀.pairComparison hX₁ φp φb y₀))).prod
        (hX₀.pairComparison hX₂ φp φr y₀)).toLinearMap)) :
    e.orientation = Orientation.shortExactLeft (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _)
        (h.surjective_snd_comp_trajectoryComparison_comp_pairComparison_prod_pairComparison
            hφp hφb hφq hφr h₁ hf₀ hf₁ (by rintro rfl; omega) hy₀ hz₀)
        (finrank_ker_of_surjective_prod
          (h.surjective_snd_comp_trajectoryComparison_comp_pairComparison_prod_pairComparison
              hφp hφb hφq hφr h₁ hf₀ hf₁ (by rintro rfl; omega) hy₀ hz₀) (by omega))
        (φq.finrank_negativeWeight_fun_prod φr) (Orientation.reindex ℝ _ (finCongr (by omega)) o₀)
        (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun) ↔
      0 < (hX₀.morseYSign hX₁ hX₂ φp φb φr o₀ ob o₂ hpbr y₀ *
          hX₁.trajectorySign φb φq ob o₁ hbq z₀ : ℝ) *
        mvfderiv 𝓘(ℝ, E) f₁ z₀
          (hX₁.unstableFrame φb z₀ (hX₀.pairComparison hX₁ φp φb y₀ (e 0))) := by
  have hA := h.bijective_morseYComparison hφp hφb hφr hf₀ hpbr hy₀
  have hB := bijective_trajectoryComparison hφb hφq h₁ hf₁ hbq hz₀
  obtain ⟨u₁, hu₁, h₁'⟩ :=
    exists_morseYSign_eq_and_map_eq (o₀ := o₀) (o₁ := ob) (o₂ := o₂) (hpqr := hpbr) hA
  obtain ⟨u₂, hu₂, h₂'⟩ := exists_trajectorySign_eq_and_map_eq (op := ob) (oq := o₁) (hpq := hbq) hB
  -- The comparison map of the Y-flow line, followed by that of the trajectory on `Vb` and the
  -- reassociation `(ℝ × Vq) × Vr ≃ ℝ × (Vq × Vr)`, carries `o₀`, with the index recast to
  -- `1 + (ind q + ind r)`, to the product of the two signs times `[ℝ] × (o₁ × o₂)`.
  set Â := (LinearEquiv.ofBijective _ hA).trans
    (((LinearEquiv.ofBijective _ hB).prodCongr (LinearEquiv.refl ℝ _)).trans
      (LinearEquiv.prodAssoc ℝ ℝ _ _))
  have hÂ : Orientation.map _ Â (Orientation.reindex ℝ _ (finCongr (by omega)) o₀) =
      Units.map (Int.castRingHom ℝ).toMonoidHom (u₁ * u₂) •
        (Basis.singleton (Fin 1) ℝ).orientation.prod
          (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun) (finrank_self ℝ)
          (φq.finrank_negativeWeight_fun_prod φr) := by
    simp only [Â, Orientation.map_trans, Orientation.map_reindex, h₁', Orientation.map_units_smul,
      Orientation.reindex_units_smul, Orientation.map_prod, h₂', Orientation.map_refl,
      Equiv.refl_apply, MorseChart.trajectoryTargetOrientation_def,
      Orientation.prod_units_smul_left, Orientation.prod_reindex_finCongr_left,
      Orientation.map_prodAssoc_prod, Orientation.reindex_finCongr_reindex_finCongr, finCongr_refl,
      Orientation.reindex_refl, smul_smul, map_mul]
  rw [Orientation.basis_orientation_eq_shortExactLeft_ker_comp_snd_iff Â (LinearEquiv.refl ℝ _)
    (fun _ ↦ by simp [Â, LinearEquiv.ofBijective_apply, pairComparison_apply]) _ _ _ _ _ _ hÂ
    (by simp [Orientation.map_refl] : _ = (1 : ℝˣ) • _), hu₁, hu₂]
  simp [Â, LinearEquiv.ofBijective_apply]

/-- *The orientation of the Y-slice near a Y-flow line broken at the first leaf.* Let {lean}`X₁` be
Morse–Smale, forming a Morse–Smale triple with {lean}`X₀` and {lean}`X₂`, and {lean}`p` a critical
point of {lean}`f₀`, {lean}`b`, {lean}`q` of {lean}`f₁` and {lean}`r` of {lean}`f₂` with
$`\operatorname{ind}(p) = \operatorname{ind}(b) + \operatorname{ind}(r)` and
$`\operatorname{ind}(b) = \operatorname{ind}(q) + 1`, so that the Y-slice
$`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)` is one-dimensional, oriented by
{name}`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation`. Let {lean}`y₀` be a point of the
Y-slice $`W^u_{X_0}(p) \cap W^s_{X_1}(b) \cap W^s_{X_2}(r)`, {lean}`z₀` a point of a trajectory of
{lean}`X₁` from {lean}`b` to {lean}`q`, and $`w_n` points of the one-dimensional Y-slice tending to
{lean}`y₀` with $`\Psi_{T_n} w_n \to z_0` for times $`T_n \to \infty` and the flow $`\Psi` of
{lean}`X₁`. Let $`v_n \in V_p` tend to a vector $`v_0` spanning the kernel of the limit of the
comparison maps. Then eventually, whenever $`v_n` spans the tangent line of the Y-slice at $`w_n`,
read through the unstable frame, it is positive for the orientation of the Y-slice exactly when
$`\varepsilon(y_0) \varepsilon(z_0) df_1 (F_b (C_{pb}(y_0) v_0)) > 0`, where $`\varepsilon(y_0)` is
the sign of the Y-flow line, $`\varepsilon(z_0)` that of the trajectory and $`F_b` the unstable
frame of $`W^u_{X_1}(b)` at {lean}`z₀`. -/
theorem eventually_morseYSliceOrientation_eq_iff_of_firstLeafBroken (h₁ : hX₁.IsMorseSmale)
    (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpbr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)
    (hbq : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1)
    (hy₀ : y₀ ∈ hX₀.morseYSlice hX₁ hX₂ p b r)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (e₀ : Basis (Fin 1) ℝ (LinearMap.ker (((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₁.trajectoryComparison φb φq z₀).comp (hX₀.pairComparison hX₁ φp φb y₀))).prod
        (hX₀.pairComparison hX₂ φp φr y₀)).toLinearMap))
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 y₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseYSlice hX₁ hX₂ p q r) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₁.flow (T n) (w n)) l (𝓝 z₀))
    {v : ι → Fin 1 → {i // φp.weight i < 0} → ℝ}
    (hv : Tendsto v l (𝓝 fun i ↦ (e₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr (w n)))
      (e : Basis (Fin 1) ℝ
        (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr (w n)).toLinearMap)),
      (∀ i, (e i : {i // φp.weight i < 0} → ℝ) = v n i) →
      (hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ (by omega) (w n) hC = e.orientation ↔
        0 < (hX₀.morseYSign hX₁ hX₂ φp φb φr o₀ ob o₂ hpbr y₀ *
            hX₁.trajectorySign φb φq ob o₁ hbq z₀ : ℝ) *
          mvfderiv 𝓘(ℝ, E) f₁ z₀
            (hX₁.unstableFrame φb z₀ (hX₀.pairComparison hX₁ φp φb y₀ (e₀ 0)))) := by
  -- The kernel orientations along the convergent comparison maps are read off the limit, which
  -- `basis_orientation_eq_shortExactLeft_ker_iff_of_firstLeafBroken` computes.
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (tendsto_morseYComparison_of_firstLeafBroken hφp hφb hφq hφr hf₀ hf₁ hy₀ hz₀ hw hwl hT hz)
    (h.surjective_snd_comp_trajectoryComparison_comp_pairComparison_prod_pairComparison
        hφp hφb hφq hφr h₁ hf₀ hf₁ (by rintro rfl; omega) hy₀ hz₀) e₀ hv
      (φq.finrank_negativeWeight_fun_prod φr)
    (Orientation.reindex ℝ _ (finCongr (by omega)) o₀)
    (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun)]
    with n hn hC e he
  rw [eq_comm, morseYSliceOrientation_def]
  exact (hn hC (finrank_ker_of_surjective_prod hC (by omega)) e he).trans
    (basis_orientation_eq_shortExactLeft_ker_iff_of_firstLeafBroken hφp hφb hφq hφr h₁ h hf₀ hf₁
      hpbr hbq hy₀ hz₀ o₀ ob o₁ o₂ e₀)

end Orientation

end FirstLeaf

/-! ### Breaking at the second leaf -/

section SecondLeaf

variable {c : M} {φc : MorseChart E f₂ c}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφc : ∀ y ∈ φc.toChart.source,
    φc.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φc.toChart y (X₂ y)) =
      fun i ↦ -(φc.weight i * φc.coord (φc.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφq hφc hφr

/-- *Comparison maps of a Y-slice near a Y-flow line broken at the second leaf.* Let {lean}`y₀` be a
point of the Y-slice $`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(c)` and {lean}`z₀` a point of
$`W^u_{X_2}(c) \cap W^s_{X_2}(r)`, on a trajectory of {lean}`X₂` from {lean}`c` to {lean}`r`. Let
$`w_n` be points of the Y-slice $`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)` tending to
{lean}`y₀`, and $`T_n \to \infty` with $`\Psi_{T_n} w_n \to z_0` for the flow $`\Psi` of {lean}`X₂`.
Then the comparison maps $`C_{p,qr}(w_n)` tend to the pair of $`C_{pq}(y_0)` and
$`\operatorname{snd} \circ C_{cr}(z_0) \circ C_{pc}(y_0)`. -/
theorem tendsto_morseYComparison_of_secondLeafBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) {y₀ z₀ : M} (hy₀ : y₀ ∈ hX₀.morseYSlice hX₁ hX₂ p q c)
    (hz₀ : z₀ ∈ hX₂.flow.unstableSet c ∩ hX₂.flow.stableSet r)
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 y₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseYSlice hX₁ hX₂ p q r) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₂.flow (T n) (w n)) l (𝓝 z₀)) :
    Tendsto (fun n ↦ hX₀.morseYComparison hX₁ hX₂ φp φq φr (w n)) l
      (𝓝 ((hX₀.pairComparison hX₁ φp φq y₀).prod ((ContinuousLinearMap.snd ℝ ℝ _).comp
        ((hX₂.trajectoryComparison φc φr z₀).comp (hX₀.pairComparison hX₂ φp φc y₀))))) := by
  -- The first component converges by continuity on `W^u_{X₀}(p) ∩ W^s_{X₁}(q)`, the second near a
  -- configuration broken at the target of the pair `(X₀, X₂)`.
  obtain ⟨hyp, hyq, hyc⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hy₀
  have hwl' := hwl.mono fun _ hn ↦ (hX₀.mem_morseYSlice hX₁ hX₂).1 hn
  have h₁ := (continuousWithinAt_pairComparison hφp hφq hf₀ ⟨hyp, hyq⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hw, hwl'.mono fun _ hn ↦ ⟨hn.1, hn.2.1⟩⟩)
  have h₂ := tendsto_pairComparison_of_targetBroken hφp hφc hφr hf₀ hf₂ ⟨hyp, hyc⟩ hz₀ hw
    (hwl'.mono fun _ hn ↦ ⟨hn.1, hn.2.2⟩) hT hz
  exact tendsto_morseYComparison_of_tendsto_pairComparison h₁ h₂

section Orientation

variable {y₀ z₀ : M}

namespace IsMorseSmaleTriple

/-- *The limit at a Y-flow line broken at the second leaf is onto.* For a Morse–Smale {lean}`X₂`,
forming a Morse–Smale triple with {lean}`X₀` and {lean}`X₁`, with $`c \ne r`, at points {lean}`y₀`
of the Y-slice $`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(c)` and {lean}`z₀` of a trajectory of
{lean}`X₂` from {lean}`c` to {lean}`r`, the pair of $`C_{pq}(y_0)` and
$`\operatorname{snd} \circ C_{cr}(z_0) \circ C_{pc}(y_0)` is onto. -/
theorem surjective_pairComparison_prod_snd_comp_trajectoryComparison_comp_pairComparison
    (h₂ : hX₂.IsMorseSmale) (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hcr : c ≠ r) (hy₀ : y₀ ∈ hX₀.morseYSlice hX₁ hX₂ p q c)
    (hz₀ : z₀ ∈ hX₂.flow.unstableSet c ∩ hX₂.flow.stableSet r) :
    Surjective ((hX₀.pairComparison hX₁ φp φq y₀).prod ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₂.trajectoryComparison φc φr z₀).comp (hX₀.pairComparison hX₂ φp φc y₀)))) := by
  -- The comparison map of the Y-flow line is onto, and so is that of the trajectory.
  have hA := h.surjective_morseYComparison hφp hφq hφc hf₀ hy₀
  have hB := surjective_trajectoryComparison hφc hφr h₂ hf₂ hcr hz₀
  rintro ⟨w₁, w₂⟩
  obtain ⟨u, hu⟩ := hB (0, w₂)
  obtain ⟨v, hv⟩ := hA (w₁, u)
  rw [morseYComparison_apply, Prod.mk.injEq] at hv
  refine ⟨v, Prod.ext ?_ ?_⟩
  · simp [pairComparison_apply, hv.1]
  · simp [pairComparison_apply, hv.2, hu]

end IsMorseSmaleTriple

/-- *The orientation at a Y-flow line broken at the second leaf.* Let {lean}`X₂` be Morse–Smale,
forming a Morse–Smale triple with {lean}`X₀` and {lean}`X₁`, and {lean}`p` a critical point of
{lean}`f₀`, {lean}`q` of {lean}`f₁` and {lean}`c`, {lean}`r` of {lean}`f₂` with
$`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(c)` and
$`\operatorname{ind}(c) = \operatorname{ind}(r) + 1`, with orientations {lean}`o₀`, {lean}`o₁`,
{lean}`oc`, {lean}`o₂` of their unstable manifolds. Let {lean}`y₀` be a point of the Y-slice
$`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(c)` and {lean}`z₀` a point of a trajectory of
{lean}`X₂` from {lean}`c` to {lean}`r`. Orient the kernel of the limit $`G` of the comparison maps
({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_morseYComparison_of_secondLeafBroken`) from
{lean}`o₀` and $`o_1 \times o_2`, subspace first, as
{name}`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation` orients the Y-slices. Then a vector
$`v` spanning this kernel is positive exactly when
$`(-1)^{\operatorname{ind}(q)} \varepsilon(y_0) \varepsilon(z_0) df_2 (F_c (C_{pc}(y_0) v)) > 0`,
where $`\varepsilon(y_0)` is the sign of the Y-flow line, $`\varepsilon(z_0)` the sign of the
trajectory, and $`F_c` the unstable frame of $`W^u_{X_2}(c)` at {lean}`z₀`. The Koszul sign
$`(-1)^{\operatorname{ind}(q)}` comes from moving the direction of the trajectory past $`V_q`. -/
theorem basis_orientation_eq_shortExactLeft_ker_iff_of_secondLeafBroken (h₂ : hX₂.IsMorseSmale)
    (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hpqc : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ c)
    (hcr : manifoldMorseIndex 𝓘(ℝ, E) f₂ c = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1)
    (hy₀ : y₀ ∈ hX₀.morseYSlice hX₁ hX₂ p q c)
    (hz₀ : z₀ ∈ hX₂.flow.unstableSet c ∩ hX₂.flow.stableSet r)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (oc : Orientation ℝ ({i // φc.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ c)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (e : Basis (Fin 1) ℝ (LinearMap.ker ((hX₀.pairComparison hX₁ φp φq y₀).prod
      ((ContinuousLinearMap.snd ℝ ℝ _).comp ((hX₂.trajectoryComparison φc φr z₀).comp
        (hX₀.pairComparison hX₂ φp φc y₀)))).toLinearMap)) :
    e.orientation = Orientation.shortExactLeft (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _)
        (h.surjective_pairComparison_prod_snd_comp_trajectoryComparison_comp_pairComparison
            hφp hφq hφc hφr h₂ hf₀ hf₂ (by rintro rfl; omega) hy₀ hz₀)
        (finrank_ker_of_surjective_prod
          (h.surjective_pairComparison_prod_snd_comp_trajectoryComparison_comp_pairComparison
              hφp hφq hφc hφr h₂ hf₀ hf₂ (by rintro rfl; omega) hy₀ hz₀) (by omega))
        (φq.finrank_negativeWeight_fun_prod φr) (Orientation.reindex ℝ _ (finCongr (by omega)) o₀)
        (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun) ↔
      0 < ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
          hX₀.morseYSign hX₁ hX₂ φp φq φc o₀ o₁ oc hpqc y₀ *
          hX₂.trajectorySign φc φr oc o₂ hcr z₀ : ℝ) *
        mvfderiv 𝓘(ℝ, E) f₂ z₀
          (hX₂.unstableFrame φc z₀ (hX₀.pairComparison hX₂ φp φc y₀ (e 0))) := by
  have hA := h.bijective_morseYComparison hφp hφq hφc hf₀ hpqc hy₀
  have hB := bijective_trajectoryComparison hφc hφr h₂ hf₂ hcr hz₀
  obtain ⟨u₁, hu₁, h₁'⟩ :=
    exists_morseYSign_eq_and_map_eq (o₀ := o₀) (o₁ := o₁) (o₂ := oc) (hpqr := hpqc) hA
  obtain ⟨u₂, hu₂, h₂'⟩ := exists_trajectorySign_eq_and_map_eq (op := oc) (oq := o₂) (hpq := hcr) hB
  -- The exchange `Vq × (ℝ × Vr) ≃ ℝ × (Vq × Vr)` moves the direction of the trajectory past `Vq`,
  -- which multiplies the product orientations by `(-1) ^ ind q`.
  set K := ((LinearEquiv.prodAssoc ℝ ({i // φq.weight i < 0} → ℝ) ℝ
    ({i // φr.weight i < 0} → ℝ)).symm.trans ((LinearEquiv.prodComm ℝ _ ℝ).prodCongr
      (LinearEquiv.refl ℝ ({i // φr.weight i < 0} → ℝ)))).trans
    (LinearEquiv.prodAssoc ℝ ℝ ({i // φq.weight i < 0} → ℝ) ({i // φr.weight i < 0} → ℝ)) with hK
  have hKo := Orientation.map_prodAssoc_symm_trans_prodComm_prod o₁
    (Basis.singleton (Fin 1) ℝ).orientation o₂ φq.finrank_negativeWeight_fun (finrank_self ℝ)
    φr.finrank_negativeWeight_fun
  rw [← hK] at hKo
  -- The comparison map of the Y-flow line, followed by that of the trajectory on `Vc` and the
  -- exchange, carries `o₀`, with the index recast to `1 + (ind q + ind r)`, to the Koszul sign and
  -- the two signs times `[ℝ] × (o₁ × o₂)`.
  set Â := (LinearEquiv.ofBijective _ hA).trans
    (((LinearEquiv.refl ℝ _).prodCongr (LinearEquiv.ofBijective _ hB)).trans K)
  have hÂ : Orientation.map _ Â (Orientation.reindex ℝ _ (finCongr (by omega)) o₀) =
      ((-1 : ℝˣ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q * 1) *
        Units.map (Int.castRingHom ℝ).toMonoidHom (u₁ * u₂)) •
        (Basis.singleton (Fin 1) ℝ).orientation.prod
          (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun) (finrank_self ℝ)
          (φq.finrank_negativeWeight_fun_prod φr) := by
    simp only [Â, Orientation.map_trans, Orientation.map_reindex, h₁', Orientation.map_units_smul,
      Orientation.reindex_units_smul, Orientation.map_prod, h₂', Orientation.map_refl,
      Equiv.refl_apply, MorseChart.trajectoryTargetOrientation_def,
      Orientation.prod_units_smul_right, Orientation.prod_reindex_finCongr_right, hKo,
      Orientation.reindex_finCongr_reindex_finCongr, finCongr_refl, Orientation.reindex_refl,
      smul_smul, map_mul]
    congr 1
    ac_rfl
  rw [Orientation.basis_orientation_eq_shortExactLeft_ker_comp_snd_iff Â (LinearEquiv.refl ℝ _)
    (fun _ ↦ by simp [Â, K, LinearEquiv.ofBijective_apply, pairComparison_apply]) _ _ _ _ _ _ hÂ
    (by simp [Orientation.map_refl] : _ = (1 : ℝˣ) • _), hu₁, hu₂]
  simp [Â, K, LinearEquiv.ofBijective_apply, mul_assoc]

/-- *The orientation of the Y-slice near a Y-flow line broken at the second leaf.* Let {lean}`X₂` be
Morse–Smale, forming a Morse–Smale triple with {lean}`X₀` and {lean}`X₁`, and {lean}`p` a critical
point of {lean}`f₀`, {lean}`q` of {lean}`f₁` and {lean}`c`, {lean}`r` of {lean}`f₂` with
$`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(c)` and
$`\operatorname{ind}(c) = \operatorname{ind}(r) + 1`, so that the Y-slice
$`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)` is one-dimensional, oriented by
{name}`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation`. Let {lean}`y₀` be a point of the
Y-slice $`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(c)`, {lean}`z₀` a point of a trajectory of
{lean}`X₂` from {lean}`c` to {lean}`r`, and $`w_n` points of the one-dimensional Y-slice tending to
{lean}`y₀` with $`\Psi_{T_n} w_n \to z_0` for times $`T_n \to \infty` and the flow $`\Psi` of
{lean}`X₂`. Let $`v_n \in V_p` tend to a vector $`v_0` spanning the kernel of the limit of the
comparison maps. Then eventually, whenever $`v_n` spans the tangent line of the Y-slice at $`w_n`,
read through the unstable frame, it is positive for the orientation of the Y-slice exactly when
$`(-1)^{\operatorname{ind}(q)} \varepsilon(y_0) \varepsilon(z_0) df_2 (F_c (C_{pc}(y_0) v_0)) > 0`,
where $`\varepsilon(y_0)` is the sign of the Y-flow line, $`\varepsilon(z_0)` that of the trajectory
and $`F_c` the unstable frame of $`W^u_{X_2}(c)` at {lean}`z₀`. -/
theorem eventually_morseYSliceOrientation_eq_iff_of_secondLeafBroken (h₂ : hX₂.IsMorseSmale)
    (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hpqc : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ c)
    (hcr : manifoldMorseIndex 𝓘(ℝ, E) f₂ c = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1)
    (hy₀ : y₀ ∈ hX₀.morseYSlice hX₁ hX₂ p q c)
    (hz₀ : z₀ ∈ hX₂.flow.unstableSet c ∩ hX₂.flow.stableSet r)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (oc : Orientation ℝ ({i // φc.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ c)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (e₀ : Basis (Fin 1) ℝ (LinearMap.ker ((hX₀.pairComparison hX₁ φp φq y₀).prod
      ((ContinuousLinearMap.snd ℝ ℝ _).comp ((hX₂.trajectoryComparison φc φr z₀).comp
        (hX₀.pairComparison hX₂ φp φc y₀)))).toLinearMap))
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 y₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseYSlice hX₁ hX₂ p q r) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₂.flow (T n) (w n)) l (𝓝 z₀))
    {v : ι → Fin 1 → {i // φp.weight i < 0} → ℝ}
    (hv : Tendsto v l (𝓝 fun i ↦ (e₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr (w n)))
      (e : Basis (Fin 1) ℝ
        (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr (w n)).toLinearMap)),
      (∀ i, (e i : {i // φp.weight i < 0} → ℝ) = v n i) →
      (hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ (by omega) (w n) hC = e.orientation ↔
        0 < ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
            hX₀.morseYSign hX₁ hX₂ φp φq φc o₀ o₁ oc hpqc y₀ *
            hX₂.trajectorySign φc φr oc o₂ hcr z₀ : ℝ) *
          mvfderiv 𝓘(ℝ, E) f₂ z₀
            (hX₂.unstableFrame φc z₀ (hX₀.pairComparison hX₂ φp φc y₀ (e₀ 0)))) := by
  -- The kernel orientations along the convergent comparison maps are read off the limit, which
  -- `basis_orientation_eq_shortExactLeft_ker_iff_of_secondLeafBroken` computes.
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (tendsto_morseYComparison_of_secondLeafBroken hφp hφq hφc hφr hf₀ hf₂ hy₀ hz₀ hw hwl hT hz)
    (h.surjective_pairComparison_prod_snd_comp_trajectoryComparison_comp_pairComparison
        hφp hφq hφc hφr h₂ hf₀ hf₂ (by rintro rfl; omega) hy₀ hz₀) e₀ hv
      (φq.finrank_negativeWeight_fun_prod φr)
    (Orientation.reindex ℝ _ (finCongr (by omega)) o₀)
    (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun)]
    with n hn hC e he
  rw [eq_comm, morseYSliceOrientation_def]
  exact (hn hC (finrank_ker_of_surjective_prod hC (by omega)) e he).trans
    (basis_orientation_eq_shortExactLeft_ker_iff_of_secondLeafBroken hφp hφq hφc hφr h₂ h hf₀ hf₂
      hpqc hcr hy₀ hz₀ o₀ o₁ oc o₂ e₀)

end Orientation

end SecondLeaf

end IsAdaptedPseudoGradient

end TauCeti
