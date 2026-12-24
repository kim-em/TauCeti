/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.Orientation
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Frame
public import TauCeti.LinearAlgebra.Orientation.Breaking
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Chart
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Crossing
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparison maps of a family of pairs near a configuration broken at the source

Let $`X_0` and $`X_1` be pseudo-gradients adapted to Morse functions $`f_0` and $`f_1` on a compact
manifold, linear in Morse charts $`\varphi_p`, $`\varphi_a` of $`f_0` at critical points $`p`, $`a`
and $`\varphi_r` of $`f_1` at a critical point $`r`, and let $`\Phi : \mathbb{R} \to M \to M` be a
family of maps with $`(\lambda, y) \mapsto \Phi(\lambda, y)` of class $`C^1`. At a point
$`z = (\lambda, y)` with $`y \in W^u_{X_0}(p)` and $`\Phi(\lambda, y) \in W^s_{X_1}(r)`, the
comparison map $`C_{pr}(z) : \mathbb{R} \times V_p \to V_r`
({name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairComparison`) reads a parameter velocity and
the unstable frame of $`W^u_{X_0}(p)` through the derivative of the family and the normal
coordinates of $`W^s_{X_1}(r)`. Its kernel is the tangent space of the parametrized intersection,
which {name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation` orients.

When $`\operatorname{ind}(p) = \operatorname{ind}(r)` the parametrized intersection is
one-dimensional, and its arcs break at the source: they accumulate on configurations $`(y_0, z_0)`
of a trajectory of $`X_0` from $`p` to a critical point $`a` with
$`\operatorname{ind}(p) = \operatorname{ind}(a) + 1`, through $`y_0`, and a point $`z_0` of the
rigid parametrized intersection from $`a` to $`r`. For the transition maps of a family of
continuations these are the configurations counted by $`K \circ \partial_0` in the digon identity,
with the signs {name}`TauCeti.IsAdaptedPseudoGradient.trajectorySign` of the trajectory and
{name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSign` of the point. This file computes the
orientation of the arcs near such a configuration, through the limit of their comparison maps.

* *The comparison maps converge.* Let $`w_n` be points of the parametrized intersection from $`p` to
  $`r` tending to $`z_0`, with times $`T_n \to \infty` such that
  $`\Psi_{-T_n}(\operatorname{pr}_2(w_n)) \to y_0` for the flow $`\Psi` of $`X_0`. Then

  $`C_{pr}(w_n) \to B \circ (id \times A_2)`,

  where $`A = (A_1, A_2) = C_{pa}(y_0) : V_p \to \mathbb{R} \times V_a` is the comparison map of the
  trajectory ({name}`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison`) and
  $`B = C_{ar}(z_0) : \mathbb{R} \times V_a \to V_r` that of the point $`z_0`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.tendsto_parametrizedPairComparison_of_sourceBroken`).
  This is the λ-lemma on frames
  ({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_mvfderiv_comp_unstableFrame_flow`) near
  $`\operatorname{pr}_2(z_0)`: the unstable frames of $`W^u_{X_0}(p)` at $`\operatorname{pr}_2(w_n)`
  converge to $`F_a(\operatorname{pr}_2(z_0)) \circ A_2`, and the derivatives of a family of
  functions along converging frames converge
  ({name}`TauCeti.tendsto_mvfderiv_comp_prodMap_of_tendsto`). The normal coordinates of
  $`W^s_{X_1}(r)` are read through one chart $`\varphi_r \circ \Psi^1_c`, for the flow $`\Psi^1` of
  $`X_1` ({name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairComparison_eq_comp_mvfderiv`).
* *The orientation of the limiting kernel.* When
  $`\operatorname{ind}(p) = \operatorname{ind}(a) + 1` and
  $`\operatorname{ind}(r) = \operatorname{ind}(a) + 1`, under the Morse–Smale conditions $`A` and
  $`B` are isomorphisms ({name}`TauCeti.IsAdaptedPseudoGradient.bijective_trajectoryComparison`,
  {name}`TauCeti.IsAdaptedPseudoGradient.bijective_parametrizedPairComparison`), so
  $`B \circ (id \times A_2)` is onto with kernel the line $`0 \times A^{-1} (\mathbb{R} \times 0)`,
  spanned by $`(0, g)` with $`A(g) = (1, 0)`: the frame vector at $`y_0` along which $`f_0`
  increases and the normal coordinates of $`W^s_{X_0}(a)` vanish, at fixed parameter. Orient this
  kernel from $`[\mathbb{R}][op]` and {name}`or` as the parametrized intersections are oriented,
  subspace first. Then a vector $`(\mu, v)` of the kernel is positive exactly when
  $`-\varepsilon(y_0) \varepsilon(z_0) \, df_0(F_p(v)) > 0`, where $`\varepsilon(y_0)` is the sign
  of the trajectory and $`\varepsilon(z_0)` that of the point
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken)}`basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken`,
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`). The linear algebra is
  {name}`Orientation.basis_orientation_eq_shortExactLeft_ker_comp_prodMap_snd_iff`; the sign $`-1`,
  absent for a single pair, is that of exchanging the parameter line with the direction of $`f_0` at
  $`p`.
* *The orientation of the arcs.* The orientations of the kernels of convergent surjections, read on
  vectors converging to a basis of the limiting kernel, are eventually that of the limit
  ({name}`Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto`). So at the points
  $`w_n`, a vector of $`\mathbb{R} \times V_p` close to $`(\mu, v)` spanning the tangent line of the
  parametrized intersection is positive for its orientation exactly when
  $`-\varepsilon(y_0) \varepsilon(z_0) \, df_0(F_p(v)) > 0`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_parametrizedPairIntersectionOrientation_eq_iff_of_sourceBroken)}`eventually_parametrizedPairIntersectionOrientation_eq_iff_of_sourceBroken`,
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`).

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.tendsto_parametrizedPairComparison_of_sourceBroken)}`tendsto_parametrizedPairComparison_of_sourceBroken`:
  the comparison maps near a configuration broken at the source tend to
  $`C_{ar}(z_0) \circ (\operatorname{id} \times \operatorname{snd} \circ C_{pa}(y_0))`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.surjective_parametrizedPairComparison_comp_prodMap_snd_trajectoryComparison)}`surjective_parametrizedPairComparison_comp_prodMap_snd_trajectoryComparison`:
  for $`\operatorname{ind}(p) = \operatorname{ind}(a) + 1 = \operatorname{ind}(r)` this limit is
  onto, so its kernel is a line.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken)}`basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken`:
  the orientation of that kernel is given by minus the product of the signs of the trajectory and of
  the point.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_parametrizedPairIntersectionOrientation_eq_iff_of_sourceBroken)}`eventually_parametrizedPairIntersectionOrientation_eq_iff_of_sourceBroken`:
  so is the orientation of the one-dimensional parametrized intersection near the configuration.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and of their
  broken ends) and §4.2 (homotopic continuations give chain homotopic continuation maps).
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
  {φp : MorseChart E f₀ p} {φa : MorseChart E f₀ a} {φr : MorseChart E f₁ r} {Φ : ℝ → M → M}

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

/-- *Comparison maps of a family of pairs near a configuration broken at the source.* Let {lean}`y₀`
be a point of $`W^u_{X_0}(p) \cap W^s_{X_0}(a)`, on a trajectory of {lean}`X₀` from {lean}`p` to
{lean}`a`, and {lean}`z₀` a pair with $`\operatorname{pr}_2(z_0) \in W^u_{X_0}(a)` and
$`\Phi z_0 \in W^s_{X_1}(r)`. Let $`w_n` be pairs with $`\operatorname{pr}_2(w_n) \in W^u_{X_0}(p)`
and $`\Phi w_n \in W^s_{X_1}(r)` tending to {lean}`z₀`, and $`T_n \to \infty` with
$`\Psi_{-T_n}(\operatorname{pr}_2(w_n)) \to y_0` for the flow $`\Psi` of {lean}`X₀`. Then the
comparison maps $`C_{pr}(w_n)` tend to

$`C_{ar}(z_0) \circ (\operatorname{id} \times \operatorname{snd} \circ C_{pa}(y_0))`,

the comparison map of {lean}`z₀` after the normal coordinates of $`W^s_{X_0}(a)` along the unstable
frame of $`W^u_{X_0}(p)` at {lean}`y₀`, the parameter velocity being kept. -/
theorem tendsto_parametrizedPairComparison_of_sourceBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ)) {y₀ : M} {z₀ : ℝ × M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l,
      w n ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r)
    (hT : Tendsto T l atTop) (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n).2) l (𝓝 y₀)) :
    Tendsto (fun n ↦ hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)) l
      (𝓝 ((hX₀.parametrizedPairComparison hX₁ φa φr Φ z₀).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap
          ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))))) := by
  -- Times of linear forward flow of `y₀` and of linear backward flow of `z₀.2` in the chart `φa`.
  obtain ⟨s, hs⟩ := hX₀.exists_eventually_mem_linearForwardTimes hφa hy₀.2
  obtain ⟨t, ht⟩ := hX₀.exists_eventually_mem_linearBackwardTimes hφa hf₀ hz₀.1.2
  replace hs := hs.self_of_nhds hy₀.2
  replace ht := ht.self_of_nhds hz₀.1.2
  -- Write `wₙ.2 = Ψ_{Tₙ} yₙ`, and apply the λ-lemma on frames near `a` to the extended chart of
  -- `M` at `z₀.2`: the unstable frames of `p` at `wₙ.2` converge to
  -- `F_a(z₀.2) ∘ N_a(y₀) ∘ F_p(y₀)`.
  have hyw (n : ι) : hX₀.flow (T n) (hX₀.flow (-T n) (w n).2) = (w n).2 := by
    simp only [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  have hz : Tendsto (fun n ↦ hX₀.flow (T n) (hX₀.flow (-T n) (w n).2)) l (𝓝 z₀.2) := by
    simpa only [hyw] using hw.snd_nhds
  have hlam := hX₀.tendsto_mvfderiv_comp_unstableFrame_flow hφp hφa hf₀ hy₀.1 hs ht
    (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := 1) (x := z₀.2)) hy
    (hwl.mono fun n hn ↦ (Flow.apply_mem_unstableSet_iff _ _).1 ((hyw n).symm ▸ hn.1.2)) hT
    (eventually_forall_linearFlow_mem_target_of_broken hφa hf₀ hy₀.2 hs hz₀.1.2 ht hy hz) hz
  replace hlam : Tendsto (fun n ↦ (mvfderiv 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z₀.2) (w n).2).comp
      (hX₀.unstableFrame φp (w n).2)) l _ := hlam.congr fun n ↦ by rw [hyw n]
  -- Near `Φ z₀` on `W^s_{X₁}(r)` the comparison maps are read through `G = (φr ∘ Ψ¹_c) ∘ Φ`, at
  -- one time `c` of linear forward flow of `X₁`, and `G` is `C¹` at `z₀`.
  obtain ⟨c, hc⟩ := hX₁.exists_eventually_mem_linearForwardTimes hφr hz₀.2
  have hc₀ : c ∈ hX₁.linearForwardTimes φr (Φ z₀.1 z₀.2) := hc.self_of_nhds hz₀.2
  have hG : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1
      ((φr.toChart ∘ hX₁.flow c) ∘ uncurry Φ) z₀ :=
    (hX₁.contMDiffAt_one_toChart_comp_flow_of_mem_linearForwardTimes hc₀).comp z₀ (hΦ z₀)
  have hlim : (hX₀.parametrizedPairComparison hX₁ φa φr Φ z₀).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))) =
      (Real.exp (-c) • LinearMap.toContinuousLinearMap φr.negativeCoord).comp
        ((mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) ((φr.toChart ∘ hX₁.flow c) ∘ uncurry Φ) z₀).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap ((hX₀.unstableFrame φa z₀.2).comp
            ((hX₀.stableNormal φa y₀).comp (hX₀.unstableFrame φp y₀))))) := by
    have hK : (ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀) =
        (hX₀.stableNormal φa y₀).comp (hX₀.unstableFrame φp y₀) := by
      ext v : 1
      simp
    rw [parametrizedPairComparison_eq_comp_mvfderiv hφr (hΦ z₀) hc₀, hK]
    -- Both sides apply the same maps, by the componentwise definition of
    -- `ContinuousLinearMap.prodMap`.
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  rw [hlim]
  refine ((isBoundedBilinearMap_comp.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
    (tendsto_mvfderiv_comp_prodMap_of_tendsto hG hw hlam))).congr' ?_
  filter_upwards [hwl, hw.eventually (hΦ.continuous.continuousAt.eventually hc)] with n hn hcn
  exact (parametrizedPairComparison_eq_comp_mvfderiv hφr (hΦ (w n)) (hcn hn.2)).symm

/-! ### The orientation of the limiting kernel -/

section Orientation

variable {y₀ : M} {z₀ : ℝ × M}

/-- *The limit at a configuration broken at the source of a family is onto.* For a Morse–Smale
{lean}`X₀` and a Morse–Smale family, and $`\operatorname{ind}(p) = \operatorname{ind}(a) + 1`, at
points {lean}`y₀` of a trajectory of {lean}`X₀` from {lean}`p` to {lean}`a` and {lean}`z₀` of the
parametrized intersection from {lean}`a` to {lean}`r`, the map
$`C_{ar}(z_0) \circ (\operatorname{id} \times \operatorname{snd} \circ C_{pa}(y_0))` is onto. -/
theorem surjective_parametrizedPairComparison_comp_prodMap_snd_trajectoryComparison
    (h₀ : hX₀.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ a r) :
    Surjective ((hX₀.parametrizedPairComparison hX₁ φa φr Φ z₀).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀)))) :=
  (surjective_parametrizedPairComparison hφa hφr h hf₀ hz₀).comp
    (Prod.map_surjective.2 ⟨surjective_id,
      Prod.snd_surjective.comp (bijective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀).2⟩)

/-- *The orientation at a configuration broken at the source of a family.* Let {lean}`X₀` be
Morse–Smale, the family Morse–Smale, and {lean}`p`, {lean}`a`, {lean}`r` critical points with
$`\operatorname{ind}(p) = \operatorname{ind}(a) + 1` and
$`\operatorname{ind}(r) = \operatorname{ind}(a) + 1`, with orientations {lean}`op`, {lean}`oa`,
{name}`or` of their unstable manifolds. Let {lean}`y₀` be a point of a trajectory of {lean}`X₀` from
{lean}`p` to {lean}`a` and {lean}`z₀` a point of the rigid parametrized intersection from {lean}`a`
to {lean}`r`. Orient the kernel of the limit
$`G = C_{ar}(z_0) \circ (\operatorname{id} \times \operatorname{snd} \circ C_{pa}(y_0))` of the
comparison maps
({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_parametrizedPairComparison_of_sourceBroken`) from
$`[\mathbb{R}][op]` and {name}`or`, subspace first, as
{name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation` orients the
parametrized intersections. Then a vector $`(\mu, v)` spanning this kernel is positive exactly when
$`-\varepsilon(y_0) \varepsilon(z_0) \, df_0(F_p(v)) > 0`, where $`\varepsilon(y_0)` is the sign of
the trajectory, $`\varepsilon(z_0)` the sign of the point, and $`F_p` the unstable frame of
$`W^u_{X_0}(p)` at {lean}`y₀`. -/
theorem basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken
    (h₀ : hX₀.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ a r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (b : Basis (Fin 1) ℝ (LinearMap.ker ((hX₀.parametrizedPairComparison hX₁ φa φr Φ z₀).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap
        ((ContinuousLinearMap.snd ℝ ℝ _).comp
          (hX₀.trajectoryComparison φp φa y₀)))).toLinearMap)) :
    b.orientation = Orientation.shortExactLeft (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _)
        (surjective_parametrizedPairComparison_comp_prodMap_snd_trajectoryComparison hφp hφa hφr
          h₀ h hf₀ hpa hy₀ hz₀)
        (finrank_ker_prod_of_surjective
          (surjective_parametrizedPairComparison_comp_prodMap_snd_trajectoryComparison hφp hφa hφr
            h₀ h hf₀ hpa hy₀ hz₀) (by omega))
        φr.finrank_negativeWeight_fun
        (Orientation.reindex ℝ _ (finCongr (by omega))
          ((Basis.singleton (Fin 1) ℝ).orientation.prod op (finrank_self ℝ)
            φp.finrank_negativeWeight_fun)) or ↔
      0 < -(hX₀.trajectorySign φp φa op oa hpa y₀ *
          hX₀.parametrizedPairSign hX₁ φa φr Φ oa or har z₀ : ℝ) *
        mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ (b 0 : ℝ × _).2) := by
  have hA := bijective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀
  have hB := bijective_parametrizedPairComparison hφa hφr h hf₀ har hz₀
  obtain ⟨u₁, hu₁, h₁⟩ := exists_trajectorySign_eq_and_map_eq (op := op) (oq := oa) (hpq := hpa) hA
  obtain ⟨u₂, hu₂, h₂⟩ := exists_parametrizedPairSign_eq_and_map_eq (op := oa) (oq := or)
    (hpq := har) hB
  rw [MorseChart.trajectoryTargetOrientation_def] at h₁
  rw [Orientation.basis_orientation_eq_shortExactLeft_ker_comp_prodMap_snd_iff
    (LinearEquiv.ofBijective _ hA) (LinearEquiv.ofBijective _ hB)
    (fun _ ↦ by simp [LinearEquiv.ofBijective_apply]) _ _ φa.finrank_negativeWeight_fun
    (by omega) (by omega) _ op oa or h₁ h₂, hu₁, hu₂]
  simp [LinearEquiv.ofBijective_apply]

/-- *The orientation of the parametrized intersection near a configuration broken at the source.*
Let {lean}`X₀` be Morse–Smale, the family Morse–Smale, and {lean}`p`, {lean}`a`, {lean}`r` critical
points with $`\operatorname{ind}(p) = \operatorname{ind}(a) + 1` and
$`\operatorname{ind}(r) = \operatorname{ind}(a) + 1`, so that the parametrized intersection from
{lean}`p` to {lean}`r` is one-dimensional, oriented by
{name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`. Let {lean}`y₀` be a
point of a trajectory of {lean}`X₀` from {lean}`p` to {lean}`a`, {lean}`z₀` a point of the rigid
parametrized intersection from {lean}`a` to {lean}`r`, and $`w_n` pairs with
$`\operatorname{pr}_2(w_n) \in W^u_{X_0}(p)` and $`\Phi w_n \in W^s_{X_1}(r)` tending to {lean}`z₀`,
with $`\Psi_{-T_n}(\operatorname{pr}_2(w_n)) \to y_0` for times $`T_n \to \infty` and the flow
$`\Psi` of {lean}`X₀`. Let $`v_n \in \mathbb{R} \times V_p` tend to a vector $`(\mu_0, v_0)`
spanning the kernel of the limit
$`C_{ar}(z_0) \circ (\operatorname{id} \times \operatorname{snd} \circ C_{pa}(y_0))`. Then
eventually, whenever $`v_n` spans the tangent line of the parametrized intersection at $`w_n`, it is
positive for its orientation exactly when
$`-\varepsilon(y_0) \varepsilon(z_0) \, df_0(F_p(v_0)) > 0`, where $`\varepsilon(y_0)` is the sign
of the trajectory, $`\varepsilon(z_0)` that of the point and $`F_p` the unstable frame of
$`W^u_{X_0}(p)` at {lean}`y₀`. -/
theorem eventually_parametrizedPairIntersectionOrientation_eq_iff_of_sourceBroken
    (h₀ : hX₀.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ a r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (b₀ : Basis (Fin 1) ℝ (LinearMap.ker ((hX₀.parametrizedPairComparison hX₁ φa φr Φ z₀).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap
        ((ContinuousLinearMap.snd ℝ ℝ _).comp
          (hX₀.trajectoryComparison φp φa y₀)))).toLinearMap))
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l,
      w n ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r)
    (hT : Tendsto T l atTop) (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n).2) l (𝓝 y₀))
    {v : ι → Fin 1 → ℝ × ({i // φp.weight i < 0} → ℝ)}
    (hv : Tendsto v l (𝓝 fun i ↦ (b₀ i : ℝ × ({i // φp.weight i < 0} → ℝ)))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)))
      (b : Basis (Fin 1) ℝ
        (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)).toLinearMap)),
      (∀ i, (b i : ℝ × ({i // φp.weight i < 0} → ℝ)) = v n i) →
      (hX₀.parametrizedPairIntersectionOrientation hX₁ φp φr Φ op or (by omega) (w n) hC =
          b.orientation ↔
        0 < -(hX₀.trajectorySign φp φa op oa hpa y₀ *
            hX₀.parametrizedPairSign hX₁ φa φr Φ oa or har z₀ : ℝ) *
          mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ (b₀ 0 : ℝ × _).2)) := by
  -- The kernel orientations along the convergent comparison maps are read off the limit, which
  -- `basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken` computes.
  have hz₀' : z₀ ∈ univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r := by
    obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz₀
    exact ⟨⟨mem_univ _, hzu⟩, hzs⟩
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (tendsto_parametrizedPairComparison_of_sourceBroken hφp hφa hφr hf₀ hΦ hy₀ hz₀' hw hwl hT hy)
    (surjective_parametrizedPairComparison_comp_prodMap_snd_trajectoryComparison hφp hφa hφr h₀ h
      hf₀ hpa hy₀ hz₀) b₀ hv φr.finrank_negativeWeight_fun
    (Orientation.reindex ℝ _ (finCongr (by omega))
      ((Basis.singleton (Fin 1) ℝ).orientation.prod op (finrank_self ℝ)
        φp.finrank_negativeWeight_fun)) or] with n hn hC b hb
  rw [eq_comm, parametrizedPairIntersectionOrientation_def]
  exact (hn hC (finrank_ker_parametrizedPairComparison hC (by omega)) b hb).trans
    (basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken hφp hφa hφr h₀ h hf₀
      hpa har hy₀ hz₀ op oa or b₀)

end Orientation

end IsAdaptedPseudoGradient

end TauCeti
