/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Orientation
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Frame
public import TauCeti.LinearAlgebra.Orientation.Breaking
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Crossing
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparison maps of a Morse–Smale pair near a configuration broken at the source

Let $`X_0` and $`X_1` be pseudo-gradients adapted to Morse functions $`f_0` and $`f_1` on a compact
manifold, linear in Morse charts $`\varphi_p`, $`\varphi_a` of $`f_0` at critical points $`p`, $`a`
and $`\varphi_r` of $`f_1` at a critical point $`r`. At a point $`w` of
$`W^u_{X_0}(p) \cap W^s_{X_1}(r)` the comparison map $`C_{pr}(w) : V_p \to V_r`
({name}`TauCeti.IsAdaptedPseudoGradient.pairComparison`) reads the unstable frame of $`W^u_{X_0}(p)`
through the normal coordinates of $`W^s_{X_1}(r)`. Its kernel is the tangent space of the
intersection, which {name}`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation` orients.

When $`\operatorname{ind}(p) = \operatorname{ind}(r) + 1` the intersection is one-dimensional, and
its arcs break at the source: they accumulate on configurations $`(y_0, z_0)` of a trajectory of
$`X_0` from $`p` to a critical point $`a` of index $`\operatorname{ind}(r)` through $`y_0`, and a
point $`z_0` of $`W^u_{X_0}(a) \cap W^s_{X_1}(r)`
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Commutation")}`TauCeti.IsAdaptedPseudoGradient.morseSourceBrokenPairSet`).
Comparing the orientation of the arcs with the sign of such a configuration
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Commutation")}`TauCeti.IsAdaptedPseudoGradient.sourceBrokenPairSign`)
is what the integral continuation chain map identity
$`\partial_1 \circ \Phi = \Phi \circ \partial_0` needs
({module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Commutation` reduces it to such
signed counts). This file computes the orientation of the arcs near such a configuration, through
the limit of their comparison maps.

* *The comparison maps converge.* Let $`w_n \in W^u_{X_0}(p) \cap W^s_{X_1}(r)` tend to $`z_0`, with
  times $`T_n \to \infty` such that $`\Phi_{-T_n} w_n \to y_0` for the flow $`\Phi` of $`X_0`. Then

  $`C_{pr}(w_n) \to B \circ A_2`,

  where $`A = (A_1, A_2) = C_{pa}(y_0) : V_p \to \mathbb{R} \times V_a` is the comparison map of the
  trajectory ({name}`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison`) and
  $`B = C_{ar}(z_0) : V_a \to V_r` that of the point $`z_0`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.tendsto_pairComparison_of_sourceBroken`). This is the
  λ-lemma on frames
  ({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_mvfderiv_comp_unstableFrame_flow`) near $`z_0`,
  where the normal coordinates of $`W^s_{X_1}(r)` are read through one chart
  $`\varphi_r \circ \Psi_c`, for the flow $`\Psi` of $`X_1`. Unlike the comparison maps of a single
  pseudo-gradient, those of a pair are not invariant under the flow of $`X_0`, so they are read at
  the points $`w_n` near $`z_0`.
* *The orientation of the limiting kernel.* When
  $`\operatorname{ind}(p) = \operatorname{ind}(a) + 1` and
  $`\operatorname{ind}(a) = \operatorname{ind}(r)`, under the Morse–Smale conditions $`A` and $`B`
  are isomorphisms ({name}`TauCeti.IsAdaptedPseudoGradient.bijective_trajectoryComparison`,
  {name}`TauCeti.IsAdaptedPseudoGradient.bijective_pairComparison`), so $`B \circ A_2` is onto with
  kernel the line $`A^{-1} (\mathbb{R} \times 0)`, spanned by the vector $`g` with $`A(g) = (1, 0)`:
  the frame vector at $`y_0` along which $`f_0` increases and the normal coordinates of
  $`W^s_{X_0}(a)` vanish, a positive multiple of $`-X_0 y_0`. Orient this kernel from
  $`\operatorname{op}` and {name}`or` as the intersections are oriented, subspace first. Then a
  vector $`v` of the kernel is positive exactly when
  $`\varepsilon(y_0) \varepsilon(z_0) \, df_0(F_p(v)) > 0`, where $`\varepsilon(y_0)` is the sign of
  the trajectory and $`\varepsilon(z_0)` that of the point
  ({forward}`TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_sourceBroken`):
  the limiting kernel is oriented by $`\varepsilon(y_0) \varepsilon(z_0) g`. The linear algebra is
  {name}`Orientation.basis_orientation_eq_shortExactLeft_ker_comp_snd_iff`.
* *The orientation of the arcs.* The orientations of the kernels of convergent surjections, read on
  vectors converging to a basis of the limiting kernel, are eventually that of the limit
  ({name}`Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto`). So at the points
  $`w_n`, a vector of $`V_p` close to $`v` spanning the tangent line of the intersection, read
  through the unstable frame, is positive for its orientation exactly when
  $`\varepsilon(y_0) \varepsilon(z_0) \, df_0(F_p(v)) > 0`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.eventually_pairIntersectionOrientation_eq_iff_of_sourceBroken`).

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.tendsto_pairComparison_of_sourceBroken)}`tendsto_pairComparison_of_sourceBroken`:
  the comparison maps near a configuration broken at the source tend to
  $`C_{ar}(z_0) \circ \operatorname{snd} \circ C_{pa}(y_0)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.surjective_pairComparison_comp_snd_trajectoryComparison)}`surjective_pairComparison_comp_snd_trajectoryComparison`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.finrank_ker_pairComparison_comp_snd_trajectoryComparison)}`finrank_ker_pairComparison_comp_snd_trajectoryComparison`:
  for $`\operatorname{ind}(p) = \operatorname{ind}(a) + 1 = \operatorname{ind}(r) + 1` this limit is
  onto with a one-dimensional kernel.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_sourceBroken)}`basis_orientation_eq_shortExactLeft_ker_iff_of_sourceBroken`:
  the orientation of that kernel is given by the product of the signs of the trajectory and of the
  point.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_pairIntersectionOrientation_eq_iff_of_sourceBroken)}`eventually_pairIntersectionOrientation_eq_iff_of_sourceBroken`:
  so is the orientation of the one-dimensional intersection near the configuration.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and of their
  broken ends) and §4.1 (continuation maps).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapters 4 and 6 (orientations, and invariance of Morse homology by continuation).
* J. Palis and W. de Melo, _Geometric Theory of Dynamical Systems_, Springer, 1982, Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p a r : M}
  {φp : MorseChart E f₀ p} {φa : MorseChart E f₀ a} {φr : MorseChart E f₁ r}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφa : ∀ y ∈ φa.toChart.source,
    φa.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φa.toChart y (X₀ y)) =
      fun i ↦ -(φa.weight i * φa.coord (φa.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφa hφr

/-! ### The limit of the comparison maps -/

/-- *Comparison maps of a pair near a configuration broken at the source.* Let {lean}`y₀` be a point
of $`W^u_{X_0}(p) \cap W^s_{X_0}(a)`, on a trajectory of {lean}`X₀` from {lean}`p` to {lean}`a`, and
{lean}`z₀` a point of $`W^u_{X_0}(a) \cap W^s_{X_1}(r)`. Let
$`w_n \in W^u_{X_0}(p) \cap W^s_{X_1}(r)` tend to {lean}`z₀`, and $`T_n \to \infty` with
$`\Phi_{-T_n} w_n \to y_0` for the flow $`\Phi` of {lean}`X₀`. Then the comparison maps
$`C_{pr}(w_n)` tend to

$`C_{ar}(z_0) \circ \operatorname{snd} \circ C_{pa}(y_0)`,

the comparison map of {lean}`z₀` after the normal coordinates of $`W^s_{X_0}(a)` along the unstable
frame of $`W^u_{X_0}(p)` at {lean}`y₀`. -/
theorem tendsto_pairComparison_of_sourceBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet r)
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) (hT : Tendsto T l atTop)
    (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n)) l (𝓝 y₀)) :
    Tendsto (fun n ↦ hX₀.pairComparison hX₁ φp φr (w n)) l
      (𝓝 ((hX₀.pairComparison hX₁ φa φr z₀).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀)))) := by
  -- Times of linear forward flow of `y₀` and of linear backward flow of `z₀` in the chart `φa`.
  obtain ⟨s, hs⟩ := hX₀.exists_eventually_mem_linearForwardTimes hφa hy₀.2
  obtain ⟨t, ht⟩ := hX₀.exists_eventually_mem_linearBackwardTimes hφa hf₀ hz₀.1
  replace hs := hs.self_of_nhds hy₀.2
  replace ht := ht.self_of_nhds hz₀.1
  -- Write `wₙ = Φ_{Tₙ} yₙ`. Near `z₀` on `W^s_{X₁}(r)` the normal coordinates are read at one
  -- time `c` of linear forward flow of `X₁`, through the function `φr ∘ Ψ_c`, and the λ-lemma on
  -- frames applies to it.
  have hyw (n : ι) : hX₀.flow (T n) (hX₀.flow (-T n) (w n)) = w n := by
    simp only [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  have hz : Tendsto (fun n ↦ hX₀.flow (T n) (hX₀.flow (-T n) (w n))) l (𝓝 z₀) := by
    simpa only [hyw] using hw
  obtain ⟨c, hc⟩ := hX₁.exists_eventually_mem_linearForwardTimes hφr hz₀.2
  have hc₀ : c ∈ hX₁.linearForwardTimes φr z₀ := hc.self_of_nhds hz₀.2
  have hlam := hX₀.tendsto_mvfderiv_comp_unstableFrame_flow hφp hφa hf₀ hy₀.1 hs ht
    (contMDiffAt_one_toChart_comp_flow_of_mem_linearForwardTimes hc₀) hy
    (hwl.mono fun n hn ↦ (Flow.apply_mem_unstableSet_iff _ _).1 ((hyw n).symm ▸ hn.1)) hT
    (eventually_forall_linearFlow_mem_target_of_broken hφa hf₀ hy₀.2 hs hz₀.1 ht hy hz) hz
  replace hlam : Tendsto (fun n ↦ (mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX₁.flow c) (w n)).comp
      (hX₀.unstableFrame φp (w n))) l _ := hlam.congr fun n ↦ by rw [hyw n]
  have hlim : (hX₀.pairComparison hX₁ φa φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀)) =
      (Real.exp (-c) • LinearMap.toContinuousLinearMap φr.negativeCoord).comp
        ((mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX₁.flow c) z₀).comp ((hX₀.unstableFrame φa z₀).comp
          ((hX₀.stableNormal φa y₀).comp (hX₀.unstableFrame φp y₀)))) := by
    ext v : 1
    simp only [ContinuousLinearMap.comp_apply, pairComparison_apply, ContinuousLinearMap.coe_snd',
      trajectoryComparison_apply, stableNormal_eq_comp_mvfderiv hφr hc₀]
  rw [hlim]
  refine ((isBoundedBilinearMap_comp.continuous.tendsto _).comp
    (tendsto_const_nhds.prodMk_nhds hlam)).congr' ?_
  filter_upwards [hwl, hw.eventually hc] with n hn hcn
  ext v : 1
  simp only [comp_apply, ContinuousLinearMap.comp_apply, pairComparison_apply,
    stableNormal_eq_comp_mvfderiv hφr (hcn hn.2)]

/-! ### The orientation of the limiting kernel -/

section Orientation

variable {y₀ z₀ : M}

/-- *The limit at a configuration broken at the source is onto.* For a Morse–Smale {lean}`X₀`
forming a Morse–Smale pair with {lean}`X₁`, and
$`\operatorname{ind}(p) = \operatorname{ind}(a) + 1`, at points {lean}`y₀` of a trajectory of
{lean}`X₀` from {lean}`p` to {lean}`a` and {lean}`z₀` of $`W^u_{X_0}(a) \cap W^s_{X_1}(r)`, the map
$`C_{ar}(z_0) \circ \operatorname{snd} \circ C_{pa}(y_0)` is onto. -/
theorem surjective_pairComparison_comp_snd_trajectoryComparison (h₀ : hX₀.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet r) :
    Surjective ((hX₀.pairComparison hX₁ φa φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))) :=
  (surjective_pairComparison hφa hφr h hf₀ hz₀).comp
    (Prod.snd_surjective.comp (bijective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀).2)

omit hφp hφa hφr in
/-- *The kernel of the limit is a line.* Where
$`C_{ar}(z_0) \circ \operatorname{snd} \circ C_{pa}(y_0)` is onto, as at a configuration broken at
the source
({name}`TauCeti.IsAdaptedPseudoGradient.surjective_pairComparison_comp_snd_trajectoryComparison`),
its kernel is one-dimensional when $`\operatorname{ind}(p) = \operatorname{ind}(a) + 1` and
$`\operatorname{ind}(a) = \operatorname{ind}(r)`. -/
theorem finrank_ker_pairComparison_comp_snd_trajectoryComparison
    (hG : Surjective ((hX₀.pairComparison hX₁ φa φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))))
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ r) :
    finrank ℝ (LinearMap.ker ((hX₀.pairComparison hX₁ φa φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))).toLinearMap) =
      1 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker ((hX₀.pairComparison hX₁ φa φr z₀).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))).toLinearMap
  rw [LinearMap.range_eq_top.2 hG, finrank_top, φr.finrank_negativeWeight_fun,
    φp.finrank_negativeWeight_fun] at hrk
  omega

/-- *The orientation at a configuration broken at the source.* Let {lean}`X₀` be Morse–Smale,
forming a Morse–Smale pair with {lean}`X₁`, and {lean}`p`, {lean}`a`, {lean}`r` critical points with
$`\operatorname{ind}(p) = \operatorname{ind}(a) + 1` and
$`\operatorname{ind}(a) = \operatorname{ind}(r)`, with orientations {lean}`op`, {lean}`oa`,
{name}`or` of their unstable manifolds. Let {lean}`y₀` be a point of a trajectory of {lean}`X₀` from
{lean}`p` to {lean}`a` and {lean}`z₀` a point of $`W^u_{X_0}(a) \cap W^s_{X_1}(r)`. Orient the
kernel of the limit $`G = C_{ar}(z_0) \circ \operatorname{snd} \circ C_{pa}(y_0)` of the comparison
maps ({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_pairComparison_of_sourceBroken`) from
{lean}`op` and {name}`or`, subspace first, as
{name}`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation` orients the intersections. Then
a vector $`v` spanning this kernel is positive exactly when
$`\varepsilon(y_0) \varepsilon(z_0) \, df_0(F_p(v)) > 0`, where $`\varepsilon(y_0)` is the sign of
the trajectory, $`\varepsilon(z_0)` the sign of the point, and $`F_p` the unstable frame of
$`W^u_{X_0}(p)` at {lean}`y₀`. -/
theorem basis_orientation_eq_shortExactLeft_ker_iff_of_sourceBroken (h₀ : hX₀.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (b : Basis (Fin 1) ℝ (LinearMap.ker ((hX₀.pairComparison hX₁ φa φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))).toLinearMap)) :
    b.orientation = Orientation.shortExactLeft (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _)
        (surjective_pairComparison_comp_snd_trajectoryComparison hφp hφa hφr h₀ h hf₀ hpa hy₀ hz₀)
        (finrank_ker_pairComparison_comp_snd_trajectoryComparison
          (surjective_pairComparison_comp_snd_trajectoryComparison hφp hφa hφr h₀ h hf₀ hpa hy₀
            hz₀) hpa har)
        φr.finrank_negativeWeight_fun
        (Orientation.reindex ℝ _ (finCongr (by omega)) op) or ↔
      0 < (hX₀.trajectorySign φp φa op oa hpa y₀ * hX₀.pairSign hX₁ φa φr oa or har z₀ : ℝ) *
        mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ (b 0)) := by
  have hA := bijective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀
  have hB := bijective_pairComparison hφa hφr h hf₀ har hz₀
  obtain ⟨u₁, hu₁, h₁⟩ := exists_trajectorySign_eq_and_map_eq (op := op) (oq := oa) (hpq := hpa) hA
  obtain ⟨u₂, hu₂, h₂⟩ := exists_pairSign_eq_and_map_eq (op := oa) (oq := or) (hpq := har) hB
  -- Read the two signs as the units by which the comparison maps of the trajectory and of the
  -- point carry the orientations, with the indices recast to that of `r`.
  have h₁' : Orientation.map _ (LinearEquiv.ofBijective _ hA)
      (Orientation.reindex ℝ _ (finCongr (by omega)) op) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u₁ •
        (Basis.singleton (Fin 1) ℝ).orientation.prod
          (Orientation.reindex ℝ _ (finCongr har) oa) (finrank_self ℝ)
          (φa.finrank_negativeWeight_fun.trans har) := by
    rw [Orientation.map_reindex, h₁]
    simp [MorseChart.trajectoryTargetOrientation_def, Orientation.prod_reindex_finCongr_right]
  have h₂' : Orientation.map _ (LinearEquiv.ofBijective _ hB)
      (Orientation.reindex ℝ _ (finCongr har) oa) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u₂ • or := by
    rw [Orientation.map_reindex, h₂]
    simp
  rw [Orientation.basis_orientation_eq_shortExactLeft_ker_comp_snd_iff _ _
    (fun _ ↦ by simp [LinearEquiv.ofBijective_apply]) _ _ _ _ _ _ h₁' h₂', hu₁, hu₂]
  simp

/-- *The orientation of the intersection near a configuration broken at the source.* Let {lean}`X₀`
be Morse–Smale, forming a Morse–Smale pair with {lean}`X₁`, and {lean}`p`, {lean}`a`, {lean}`r`
critical points with $`\operatorname{ind}(p) = \operatorname{ind}(a) + 1` and
$`\operatorname{ind}(a) = \operatorname{ind}(r)`, so that $`W^u_{X_0}(p) \cap W^s_{X_1}(r)` is
one-dimensional, oriented by {name}`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`.
Let {lean}`y₀` be a point of a trajectory of {lean}`X₀` from {lean}`p` to {lean}`a`, {lean}`z₀` a
point of $`W^u_{X_0}(a) \cap W^s_{X_1}(r)`, and $`w_n \in W^u_{X_0}(p) \cap W^s_{X_1}(r)` points
tending to {lean}`z₀` with $`\Phi_{-T_n} w_n \to y_0` for times $`T_n \to \infty`. Let
$`v_n \in V_p` tend to a vector $`v_0` spanning the kernel of the limit
$`C_{ar}(z_0) \circ \operatorname{snd} \circ C_{pa}(y_0)`. Then eventually, whenever $`v_n` spans
the tangent line of the intersection at $`w_n`, read through the unstable frame, it is positive for
the orientation of the intersection exactly when
$`\varepsilon(y_0) \varepsilon(z_0) \, df_0(F_p(v_0)) > 0`, where $`\varepsilon(y_0)` is the sign of
the trajectory, $`\varepsilon(z_0)` that of the point and $`F_p` the unstable frame of
$`W^u_{X_0}(p)` at {lean}`y₀`. -/
theorem eventually_pairIntersectionOrientation_eq_iff_of_sourceBroken (h₀ : hX₀.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (b₀ : Basis (Fin 1) ℝ (LinearMap.ker ((hX₀.pairComparison hX₁ φa φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))).toLinearMap))
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) (hT : Tendsto T l atTop)
    (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n)) l (𝓝 y₀))
    {v : ι → Fin 1 → {i // φp.weight i < 0} → ℝ}
    (hv : Tendsto v l (𝓝 fun i ↦ (b₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr (w n)))
      (b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr (w n)).toLinearMap)),
      (∀ i, (b i : {i // φp.weight i < 0} → ℝ) = v n i) →
      (hX₀.pairIntersectionOrientation hX₁ φp φr op or (by omega) (w n) hC = b.orientation ↔
        0 < (hX₀.trajectorySign φp φa op oa hpa y₀ * hX₀.pairSign hX₁ φa φr oa or har z₀ : ℝ) *
          mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ (b₀ 0))) := by
  -- The kernel orientations along the convergent comparison maps are read off the limit, which
  -- `basis_orientation_eq_shortExactLeft_ker_iff_of_sourceBroken` computes.
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (tendsto_pairComparison_of_sourceBroken hφp hφa hφr hf₀ hy₀ hz₀ hw hwl hT hy)
    (surjective_pairComparison_comp_snd_trajectoryComparison hφp hφa hφr h₀ h hf₀ hpa hy₀ hz₀) b₀
    hv φr.finrank_negativeWeight_fun (Orientation.reindex ℝ _ (finCongr (by omega)) op) or]
    with n hn hC b hb
  rw [eq_comm, pairIntersectionOrientation_def]
  exact (hn hC (finrank_ker_pairComparison hC (by omega)) b hb).trans
    (basis_orientation_eq_shortExactLeft_ker_iff_of_sourceBroken hφp hφa hφr h₀ h hf₀ hpa har hy₀
      hz₀ op oa or b₀)

end Orientation

end IsAdaptedPseudoGradient

end TauCeti
