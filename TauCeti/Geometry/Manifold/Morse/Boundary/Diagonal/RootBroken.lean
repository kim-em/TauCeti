/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.YSliceOrientation
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.SourceBroken
import TauCeti.Analysis.Normed.Module.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# Orientations of the Y-slices near a Y-flow line broken at the root

Let $`f_0`, $`f_1` and $`f_2` be Morse functions on a compact boundaryless manifold $`M`, with
pseudo-gradients $`X_0`, $`X_1` and $`X_2` adapted to them and linear in Morse charts $`\varphi_p`,
$`\varphi_a` of $`f_0` at critical points $`p`, $`a`, $`\varphi_q` of $`f_1` at $`q` and
$`\varphi_r` of $`f_2` at $`r`. At a point $`w` of the Y-slice
$`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)` the comparison map
$`C_{p,qr}(w) : V_p \to V_q \times V_r` ({name}`TauCeti.IsAdaptedPseudoGradient.morseYComparison`)
reads the unstable frame of $`W^u_{X_0}(p)` through the normal coordinates of $`W^s_{X_1}(q)` and of
$`W^s_{X_2}(r)`. Its kernel is the tangent space of the Y-slice, which
{name}`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation` orients.

When $`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r) + 1` the Y-slice is
one-dimensional, and some of its arcs break at the root: they accumulate on configurations
$`(y_0, z_0)` of a trajectory of $`X_0` from $`p` to a critical point $`a` with
$`\operatorname{ind}(a) = \operatorname{ind}(q) + \operatorname{ind}(r)` through $`y_0`, and a point
$`z_0` of the rigid Y-slice $`W^u_{X_0}(a) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)`, the Y-flow lines
broken at the root of {name}`TauCeti.morseRootBrokenDiagonalSet`. Such a configuration carries the
product $`\varepsilon(y_0) \varepsilon(z_0)` of the sign of the trajectory
({name}`TauCeti.IsAdaptedPseudoGradient.trajectorySign`) and of the sign of the Y-flow line
({name}`TauCeti.IsAdaptedPseudoGradient.morseYSign`), which is the sign
{name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Broken")}`TauCeti.IsAdaptedPseudoGradient.morseRootBrokenDiagonalSign`
counted by $`\Delta \circ \partial` in the chain-map identity of the integral Morse diagonal. This
file compares the orientation of the arcs near such a configuration with that sign, as
{module}`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.SourceBroken` does for the intersections of a
pair.

* *The comparison maps converge.* Let $`w_n` be points of the Y-slice tending to $`z_0`, with times
  $`T_n \to \infty` such that $`\Phi_{-T_n} w_n \to y_0` for the flow $`\Phi` of $`X_0`. Then

  $`C_{p,qr}(w_n) \to C_{a,qr}(z_0) \circ \operatorname{snd} \circ C_{pa}(y_0)`

  ({forward}`TauCeti.IsAdaptedPseudoGradient.tendsto_morseYComparison_of_rootBroken`), where
  $`C_{pa}(y_0)` is the comparison map of the trajectory
  ({name}`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison`). The two components of $`C_{p,qr}`
  are the comparison maps of the pairs $`(X_0, X_1)` and $`(X_0, X_2)`, and each converges by the
  λ-lemma on frames, {name}`TauCeti.IsAdaptedPseudoGradient.tendsto_pairComparison_of_sourceBroken`.
* *The orientation of the limiting kernel.* Under the Morse–Smale conditions, both
  $`A = C_{pa}(y_0) : V_p \to \mathbb{R} \times V_a` and
  $`B = C_{a,qr}(z_0) : V_a \to V_q \times V_r` are isomorphisms
  ({name}`TauCeti.IsAdaptedPseudoGradient.bijective_trajectoryComparison`,
  {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.bijective_morseYComparison`), so the
  limit $`B \circ \operatorname{snd} \circ A` is onto with kernel the line
  $`A^{-1} (\mathbb{R} \times 0)`, spanned by the vector $`g` with $`A(g) = (1, 0)`, which the
  unstable frame $`F_p` of $`W^u_{X_0}(p)` at $`y_0` sends to a positive multiple of $`-X_0 y_0`.
  Orient it as the Y-slices are oriented, from the orientation $`o_0` of $`V_p` and the ordered
  product orientation $`o_1 \times o_2` of $`V_q \times V_r`, subspace first. Then a vector $`v` of
  the kernel is positive exactly when $`\varepsilon(y_0) \varepsilon(z_0) \, df_0(F_p v) > 0`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_rootBroken`).
  The linear algebra is {name}`Orientation.basis_orientation_eq_shortExactLeft_ker_comp_snd_iff`,
  with the oriented space $`V_q \times V_r` in place of the unstable space of a single critical
  point.
* *The orientation of the arcs.* The orientations of the kernels of convergent surjections, read on
  vectors converging to a basis of the limiting kernel, are eventually that of the limit
  ({name}`Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto`). So at the points
  $`w_n`, a vector of $`V_p` close to $`v` spanning the tangent line of the Y-slice, read through
  the unstable frame, is positive for its orientation exactly when
  $`\varepsilon(y_0) \varepsilon(z_0) \, df_0(F_p v) > 0`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.eventually_morseYSliceOrientation_eq_iff_of_rootBroken`).

These are the ends broken at the root of the compactified one-dimensional Y-slices, oriented against
their signs. The vanishing of the signed count of all the oriented ends is the geometric half of the
chain-map identity of the integral Morse diagonal
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Broken")}`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_comp_signedMorseBoundary_eq_iff`),
and so of the Leibniz rule of the integral Morse cup product. The ends broken at the two leaves are
treated in {module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.LeafBroken`.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.tendsto_morseYComparison_of_rootBroken)}`tendsto_morseYComparison_of_rootBroken`:
  the comparison maps near a Y-flow line broken at the root tend to
  $`C_{a,qr}(z_0) \circ \operatorname{snd} \circ C_{pa}(y_0)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.surjective_morseYComparison_comp_snd_trajectoryComparison)}`IsMorseSmaleTriple.surjective_morseYComparison_comp_snd_trajectoryComparison`:
  for $`p \ne a` this limit is onto; when
  $`\operatorname{ind}(a) = \operatorname{ind}(q) + \operatorname{ind}(r)` its kernel is a line
  ({name}`TauCeti.IsAdaptedPseudoGradient.finrank_ker_of_surjective_prod`).
* {forward (full := TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_rootBroken)}`basis_orientation_eq_shortExactLeft_ker_iff_of_rootBroken`:
  the orientation of that kernel is given by the product of the signs of the trajectory and of the
  Y-flow line.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_morseYSliceOrientation_eq_iff_of_rootBroken)}`eventually_morseYSliceOrientation_eq_iff_of_rootBroken`:
  so is the orientation of the one-dimensional Y-slice near the broken Y-flow line.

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
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {p a q r : M}
  {φp : MorseChart E f₀ p} {φa : MorseChart E f₀ a} {φq : MorseChart E f₁ q}
  {φr : MorseChart E f₂ r}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφa : ∀ y ∈ φa.toChart.source,
    φa.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φa.toChart y (X₀ y)) =
      fun i ↦ -(φa.weight i * φa.coord (φa.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφa hφq hφr

/-! ### The limit of the comparison maps -/

/-- *Comparison maps of a Y-slice near a Y-flow line broken at the root.* Let {lean}`y₀` be a point
of $`W^u_{X_0}(p) \cap W^s_{X_0}(a)`, on a trajectory of {lean}`X₀` from {lean}`p` to {lean}`a`, and
{lean}`z₀` a point of the Y-slice $`W^u_{X_0}(a) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)`. Let $`w_n` be
points of the Y-slice $`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)` tending to {lean}`z₀`, and
$`T_n \to \infty` with $`\Phi_{-T_n} w_n \to y_0` for the flow $`\Phi` of {lean}`X₀`. Then the
comparison maps $`C_{p,qr}(w_n)` tend to

$`C_{a,qr}(z_0) \circ \operatorname{snd} \circ C_{pa}(y_0)`,

the comparison map of {lean}`z₀` after the normal coordinates of $`W^s_{X_0}(a)` along the unstable
frame of $`W^u_{X_0}(p)` at {lean}`y₀`. -/
theorem tendsto_morseYComparison_of_rootBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.morseYSlice hX₁ hX₂ a q r)
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseYSlice hX₁ hX₂ p q r) (hT : Tendsto T l atTop)
    (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n)) l (𝓝 y₀)) :
    Tendsto (fun n ↦ hX₀.morseYComparison hX₁ hX₂ φp φq φr (w n)) l
      (𝓝 ((hX₀.morseYComparison hX₁ hX₂ φa φq φr z₀).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀)))) := by
  -- The two components are the comparison maps of the pairs `(X₀, X₁)` and `(X₀, X₂)`, which
  -- converge near a configuration broken at the source.
  obtain ⟨hza, hzq, hzr⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hz₀
  have hwl' := hwl.mono fun _ hn ↦ (hX₀.mem_morseYSlice hX₁ hX₂).1 hn
  have h₁ := tendsto_pairComparison_of_sourceBroken hφp hφa hφq hf₀ hy₀ ⟨hza, hzq⟩ hw
    (hwl'.mono fun _ hn ↦ ⟨hn.1, hn.2.1⟩) hT hy
  have h₂ := tendsto_pairComparison_of_sourceBroken hφp hφa hφr hf₀ hy₀ ⟨hza, hzr⟩ hw
    (hwl'.mono fun _ hn ↦ ⟨hn.1, hn.2.2⟩) hT hy
  -- The limit `C_{a,qr}(z₀) ∘ snd ∘ C_{pa}(y₀)` is the pair of the two composites.
  -- Evaluated at `v`, both are the normal coordinates of `F_a (snd (C_{pa}(y₀) v))` at `z₀`.
  convert tendsto_morseYComparison_of_tendsto_pairComparison h₁ h₂ using 2
  ext v : 1
  simp [pairComparison_apply]

/-! ### The orientation of the limiting kernel -/

section Orientation

variable {y₀ z₀ : M}

/-- *The limit at a Y-flow line broken at the root is onto.* For a Morse–Smale {lean}`X₀` forming a
Morse–Smale triple with {lean}`X₁` and {lean}`X₂`, and $`p \ne a`, at points {lean}`y₀` of a
trajectory of {lean}`X₀` from {lean}`p` to {lean}`a` and {lean}`z₀` of the Y-slice
$`W^u_{X_0}(a) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)`, the map
$`C_{a,qr}(z_0) \circ \operatorname{snd} \circ C_{pa}(y_0)` is onto. -/
theorem IsMorseSmaleTriple.surjective_morseYComparison_comp_snd_trajectoryComparison
    (h₀ : hX₀.IsMorseSmale) (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : p ≠ a) (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.morseYSlice hX₁ hX₂ a q r) :
    Surjective ((hX₀.morseYComparison hX₁ hX₂ φa φq φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))) :=
  (h.surjective_morseYComparison hφa hφq hφr hf₀ hz₀).comp
    (Prod.snd_surjective.comp (surjective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀))

/-- *The orientation at a Y-flow line broken at the root.* Let {lean}`X₀` be Morse–Smale, forming a
Morse–Smale triple with {lean}`X₁` and {lean}`X₂`, and {lean}`p`, {lean}`a` critical points of
{lean}`f₀`, {lean}`q` of {lean}`f₁` and {lean}`r` of {lean}`f₂` with
$`\operatorname{ind}(p) = \operatorname{ind}(a) + 1` and
$`\operatorname{ind}(a) = \operatorname{ind}(q) + \operatorname{ind}(r)`, with orientations
{lean}`o₀`, {lean}`oa`, {lean}`o₁`, {lean}`o₂` of their unstable manifolds. Let {lean}`y₀` be a
point of a trajectory of {lean}`X₀` from {lean}`p` to {lean}`a` and {lean}`z₀` a point of the
Y-slice $`W^u_{X_0}(a) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)`. Orient the kernel of the limit
$`G = C_{a,qr}(z_0) \circ \operatorname{snd} \circ C_{pa}(y_0)` of the comparison maps
({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_morseYComparison_of_rootBroken`) from {lean}`o₀` and
$`o_1 \times o_2`, subspace first, as {name}`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation`
orients the Y-slices. Then a vector $`v` spanning this kernel is positive exactly when
$`\varepsilon(y_0) \varepsilon(z_0) \, df_0(F_p v) > 0`, where $`\varepsilon(y_0)` is the sign of
the trajectory, $`\varepsilon(z_0)` the sign of the Y-flow line, and $`F_p` the unstable frame of
$`W^u_{X_0}(p)` at {lean}`y₀`. -/
theorem basis_orientation_eq_shortExactLeft_ker_iff_of_rootBroken (h₀ : hX₀.IsMorseSmale)
    (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ a =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.morseYSlice hX₁ hX₂ a q r)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (b : Basis (Fin 1) ℝ (LinearMap.ker ((hX₀.morseYComparison hX₁ hX₂ φa φq φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))).toLinearMap)) :
    b.orientation = Orientation.shortExactLeft (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _)
        (h.surjective_morseYComparison_comp_snd_trajectoryComparison hφp hφa hφq hφr h₀ hf₀
          (by rintro rfl; omega) hy₀ hz₀)
        (finrank_ker_of_surjective_prod
          (h.surjective_morseYComparison_comp_snd_trajectoryComparison hφp hφa hφq hφr h₀ hf₀
            (by rintro rfl; omega) hy₀ hz₀) (by omega))
        (φq.finrank_negativeWeight_fun_prod φr) (Orientation.reindex ℝ _ (finCongr (by omega)) o₀)
        (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun) ↔
      0 < (hX₀.trajectorySign φp φa o₀ oa hpa y₀ *
          hX₀.morseYSign hX₁ hX₂ φa φq φr oa o₁ o₂ hpqr z₀ : ℝ) *
        mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ (b 0)) := by
  have hA := bijective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀
  have hB := h.bijective_morseYComparison hφa hφq hφr hf₀ hpqr hz₀
  obtain ⟨u₁, hu₁, h₁⟩ := exists_trajectorySign_eq_and_map_eq (op := o₀) (oq := oa) (hpq := hpa) hA
  obtain ⟨u₂, hu₂, h₂⟩ :=
    exists_morseYSign_eq_and_map_eq (o₀ := oa) (o₁ := o₁) (o₂ := o₂) (hpqr := hpqr) hB
  -- Read the two signs as the units by which the comparison maps of the trajectory and of the
  -- Y-flow line carry the orientations, with the indices recast to `ind q + ind r`.
  have h₁' : Orientation.map _ (LinearEquiv.ofBijective _ hA)
      (Orientation.reindex ℝ _ (finCongr (by omega)) o₀) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u₁ •
        (Basis.singleton (Fin 1) ℝ).orientation.prod
          (Orientation.reindex ℝ _ (finCongr hpqr) oa) (finrank_self ℝ)
          (φa.finrank_negativeWeight_fun.trans hpqr) := by
    rw [Orientation.map_reindex, h₁]
    simp [MorseChart.trajectoryTargetOrientation_def, Orientation.prod_reindex_finCongr_right]
  have h₂' : Orientation.map _ (LinearEquiv.ofBijective _ hB)
      (Orientation.reindex ℝ _ (finCongr hpqr) oa) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u₂ •
        o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun := by
    rw [Orientation.map_reindex, h₂]
    simp
  rw [Orientation.basis_orientation_eq_shortExactLeft_ker_comp_snd_iff _ _
    (fun _ ↦ by simp [LinearEquiv.ofBijective_apply]) _ _ _ _ _ _ h₁' h₂', hu₁, hu₂]
  simp

/-- *The orientation of the Y-slice near a Y-flow line broken at the root.* Let {lean}`X₀` be
Morse–Smale, forming a Morse–Smale triple with {lean}`X₁` and {lean}`X₂`, and {lean}`p`, {lean}`a`
critical points of {lean}`f₀`, {lean}`q` of {lean}`f₁` and {lean}`r` of {lean}`f₂` with
$`\operatorname{ind}(p) = \operatorname{ind}(a) + 1` and
$`\operatorname{ind}(a) = \operatorname{ind}(q) + \operatorname{ind}(r)`, so that the Y-slice
$`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)` is one-dimensional, oriented by
{name}`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation`. Let {lean}`y₀` be a point of a
trajectory of {lean}`X₀` from {lean}`p` to {lean}`a`, {lean}`z₀` a point of the Y-slice
$`W^u_{X_0}(a) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)`, and $`w_n` points of the one-dimensional
Y-slice tending to {lean}`z₀` with $`\Phi_{-T_n} w_n \to y_0` for times $`T_n \to \infty`. Let
$`v_n \in V_p` tend to a vector $`v_0` spanning the kernel of the limit
$`C_{a,qr}(z_0) \circ \operatorname{snd} \circ C_{pa}(y_0)`. Then eventually, whenever $`v_n` spans
the tangent line of the Y-slice at $`w_n`, read through the unstable frame, it is positive for the
orientation of the Y-slice exactly when $`\varepsilon(y_0) \varepsilon(z_0) \, df_0(F_p v_0) > 0`,
where $`\varepsilon(y_0)` is the sign of the trajectory, $`\varepsilon(z_0)` that of the Y-flow line
and $`F_p` the unstable frame of $`W^u_{X_0}(p)` at {lean}`y₀`. -/
theorem eventually_morseYSliceOrientation_eq_iff_of_rootBroken (h₀ : hX₀.IsMorseSmale)
    (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ a =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.morseYSlice hX₁ hX₂ a q r)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (b₀ : Basis (Fin 1) ℝ (LinearMap.ker ((hX₀.morseYComparison hX₁ hX₂ φa φq φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))).toLinearMap))
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseYSlice hX₁ hX₂ p q r) (hT : Tendsto T l atTop)
    (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n)) l (𝓝 y₀))
    {v : ι → Fin 1 → {i // φp.weight i < 0} → ℝ}
    (hv : Tendsto v l (𝓝 fun i ↦ (b₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr (w n)))
      (b : Basis (Fin 1) ℝ
        (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr (w n)).toLinearMap)),
      (∀ i, (b i : {i // φp.weight i < 0} → ℝ) = v n i) →
      (hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ (by omega) (w n) hC = b.orientation ↔
        0 < (hX₀.trajectorySign φp φa o₀ oa hpa y₀ *
            hX₀.morseYSign hX₁ hX₂ φa φq φr oa o₁ o₂ hpqr z₀ : ℝ) *
          mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ (b₀ 0))) := by
  -- The kernel orientations along the convergent comparison maps are read off the limit, which
  -- `basis_orientation_eq_shortExactLeft_ker_iff_of_rootBroken` computes.
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (tendsto_morseYComparison_of_rootBroken hφp hφa hφq hφr hf₀ hy₀ hz₀ hw hwl hT hy)
    (h.surjective_morseYComparison_comp_snd_trajectoryComparison hφp hφa hφq hφr h₀ hf₀
      (by rintro rfl; omega) hy₀ hz₀) b₀ hv (φq.finrank_negativeWeight_fun_prod φr)
    (Orientation.reindex ℝ _ (finCongr (by omega)) o₀)
    (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun)]
    with n hn hC b hb
  rw [eq_comm, morseYSliceOrientation_def]
  exact (hn hC (finrank_ker_of_surjective_prod hC (by omega)) b hb).trans
    (basis_orientation_eq_shortExactLeft_ker_iff_of_rootBroken hφp hφa hφq hφr h₀ h hf₀ hpa hpqr
      hy₀ hz₀ o₀ oa o₁ o₂ b₀)

end Orientation

end IsAdaptedPseudoGradient

end TauCeti
