/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.SourceBroken
public import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.TargetBroken
import TauCeti.Analysis.Normed.Operator.Sign
import scripts.DocRoles

set_option doc.verso true

/-!
# The direction of the orientation at the broken ends of a family of pairs

Let $`X_0` and $`X_1` be pseudo-gradients adapted to Morse functions $`f_0` and $`f_1` on a compact
manifold, $`\Phi : \mathbb{R} \to M \to M` a Morse–Smale family of maps with
$`(\lambda, y) \mapsto \Phi(\lambda, y)` of class $`C^1`, and $`p`, $`r` critical points of $`f_0`
and $`f_1` with $`\operatorname{ind}(p) = \operatorname{ind}(r)`. The parametrized intersection of
pairs $`(\lambda, y)` with $`y \in W^u_{X_0}(p)` and $`\Phi(\lambda, y) \in W^s_{X_1}(r)` is
one-dimensional, oriented at each of its points by
{name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`, and its arcs end,
besides the edges $`\lambda = 0` and $`\lambda = 1`, at configurations broken at the source or at
the target. For the transition maps of a family of continuations, the digon identity
$`\partial_1 \circ K + K \circ \partial_0 = G`, with $`G` read off the edges, compares the signs of
these configurations with the direction in which the orientation of the arcs points at them: towards
the configuration or away from it. This file proves the sign criteria from which that direction is
read: near each configuration, the orientation is the one along which a function read through the
flow increases, up to a sign computed from the configuration.

*At the source.* Near a configuration broken at the source, through a point $`y_0` of a trajectory
of $`X_0` from $`p` to $`a` and a point $`z_0` of the rigid parametrized intersection from $`a` to
$`r`, the points $`w` of the parametrized intersection have $`\Psi_{-T}(w_2)` near $`y_0`, for the
flow $`\Psi` of $`X_0` and a time $`T` which tends to $`+\infty` as $`w` tends to the configuration.
So $`-T` is the crossing time of the level of $`f_0(\Psi_{-T}(w_2))` along the $`X_0`-orbit of
$`w_2`. At such a point $`w`, the derivative of $`f_0 \circ \Psi_{-T}` along a positively oriented
tangent vector $`(\mu, v)` of the parametrized intersection, read through the unstable frame $`F_p`
of $`W^u_{X_0}(p)`, has the sign of $`-\varepsilon(y_0) \varepsilon(z_0)`, where $`\varepsilon(y_0)`
is the sign of the trajectory and $`\varepsilon(z_0)` that of the point
({forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_neg_of_sourceBroken)}`eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_neg_of_sourceBroken`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`). The extra sign $`-1`, which a single pair
does not have, is that of exchanging the parameter line with the direction of $`f_0` at $`p`
({name (full := TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken)}`basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken`,
in the same namespace).

The proof compares the derivative with its limit. Read back along the flow, the derivative of
$`f_0 \circ \Psi_{-T}` along the unstable frame at $`w_2` is $`e^{-T}` times the derivative of
$`f_0` along the unstable frame at $`\Psi_{-T}(w_2)`, which tends to $`{df_0}_{y_0} \circ F_p(y_0)`
({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_exp_smul_mvfderiv_comp_flow_neg_comp_unstableFrame`).
On a vector $`(\mu, g)` spanning the kernel of the limit
$`C_{ar}(z_0) \circ (\operatorname{id} \times \operatorname{snd} \circ C_{pa}(y_0))` of the
comparison maps, this limit does not vanish, since $`C_{ar}(z_0)` and $`C_{pa}(y_0)` are
isomorphisms and the first component of $`C_{pa}(y_0) g` is $`df_0(F_p(g))`
({forward}`TauCeti.IsAdaptedPseudoGradient.mvfderiv_unstableFrame_ne_zero_of_parametrizedSourceBroken`).
So the derivatives eventually have its sign
({name}`TauCeti.eventually_pos_mul_apply_iff_of_tendsto_smul`).

*At the target.* Near a configuration broken at the target, through a point $`z_0` of the rigid
parametrized intersection from $`p` to $`b` and a point $`x_0` of a trajectory of $`X_1` from $`b`
to $`r`, the points $`w` of the parametrized intersection reach points near $`x_0` along the
$`X_1`-orbits of $`\Phi w` at times $`T`, which tend to $`+\infty` as $`w` tends to the
configuration. So $`T` is the crossing time of the level of $`f_1(\Psi_T(\Phi(w)))`, for the flow
$`\Psi` of $`X_1`. The derivative of $`(\lambda, y) \mapsto f_1(\Psi_T(\Phi(\lambda, y)))` along a
positively oriented tangent vector $`(\mu, F_p v)` has the sign of
$`\varepsilon(z_0) \varepsilon(x_0)`, where $`\varepsilon(z_0)` is the sign of the point and
$`\varepsilon(x_0)` that of the trajectory
({forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_of_targetBroken)}`eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_of_targetBroken`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`). Here the λ-lemma on frames near $`b`
({name (full := TauCeti.IsAdaptedPseudoGradient.tendsto_exp_smul_mvfderiv_comp_flow_comp_prodMap_unstableFrame_of_targetBroken)}`tendsto_exp_smul_mvfderiv_comp_flow_comp_prodMap_unstableFrame_of_targetBroken`,
in the same namespace) gives the limit $`{df_1}_{x_0} \circ F_b(x_0) \circ C_{pb}(z_0)` of $`e^{-T}`
times these derivatives, nonzero on the kernel of the limit of the comparison maps
({forward (full := TauCeti.IsAdaptedPseudoGradient.mvfderiv_unstableFrame_parametrizedPairComparison_ne_zero_of_targetBroken)}`mvfderiv_unstableFrame_parametrizedPairComparison_ne_zero_of_targetBroken`).

These are the parametrized counterparts of
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Direction`, for the one-dimensional
intersections of a single pair; their passage to orders along the arcs, through crossing times, is
in {module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.CrossingOrder`.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_neg_of_sourceBroken)}`eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_neg_of_sourceBroken`:
  near a configuration broken at the source, the orientation of the parametrized intersection is the
  one along which $`f_0 \circ \Psi_{-T}` increases exactly when
  $`\varepsilon(y_0) \varepsilon(z_0) = -1`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_of_targetBroken)}`eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_of_targetBroken`:
  near a configuration broken at the target, it is the one along which
  $`f_1 \circ \Psi_T \circ \Phi` increases exactly when $`\varepsilon(z_0) \varepsilon(x_0) = 1`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and of their
  broken ends) and §4.2 (homotopic continuations give chain homotopic continuation maps).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapters 4 and 6 (orientations, and invariance of Morse homology by continuation).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {Φ : ℝ → M → M}

namespace IsAdaptedPseudoGradient

/-! ### At a configuration broken at the source -/

section Source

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

/-- *The derivative of {lean}`f₀` on the limiting kernel at the source of a family does not vanish.*
For $`\operatorname{ind}(p) = \operatorname{ind}(a) + 1` and
$`\operatorname{ind}(r) = \operatorname{ind}(a) + 1`, at points {lean}`y₀` of a trajectory of
{lean}`X₀` from {lean}`p` to {lean}`a` and {lean}`z₀` of the rigid parametrized intersection from
{lean}`a` to {lean}`r`, the derivative of {lean}`f₀` at {lean}`y₀` does not vanish on the unstable
frame of the second component of a nonzero vector $`(\mu, g)` of the kernel of the limit
$`C_{ar}(z_0) \circ (\operatorname{id} \times \operatorname{snd} \circ C_{pa}(y_0))` of the
comparison maps: the vector $`(\mu, \operatorname{snd}(C_{pa}(y_0) g))` vanishes, as $`C_{ar}(z_0)`
is injective, so $`C_{pa}(y_0) g` is $`(df_0(F_p(g)), 0)`, and $`C_{pa}(y_0)` is injective. -/
theorem mvfderiv_unstableFrame_ne_zero_of_parametrizedSourceBroken (h₀ : hX₀.IsMorseSmale)
    (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    {y₀ : M} {z₀ : ℝ × M} (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ a r)
    {g : ℝ × ({i // φp.weight i < 0} → ℝ)} (hg : g ≠ 0)
    (hker : (hX₀.parametrizedPairComparison hX₁ φa φr Φ z₀).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))) g = 0) :
    mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ g.2) ≠ 0 := by
  intro h0
  have hA := (bijective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀).1
  have hB := (bijective_parametrizedPairComparison hφa hφr h hf₀ har hz₀).1
  have h2 : (g.1, (hX₀.trajectoryComparison φp φa y₀ g.2).2) = 0 :=
    hB (hker.trans (map_zero _).symm)
  have h1 : g.1 = 0 := by simpa using congrArg Prod.fst h2
  have h3 : (hX₀.trajectoryComparison φp φa y₀ g.2).2 = 0 := by simpa using congrArg Prod.snd h2
  refine hg (Prod.ext h1 (hA ?_))
  rw [Prod.snd_zero, map_zero]
  exact Prod.ext (by rw [trajectoryComparison_apply]; exact h0) h3

/-- *The orientation of the parametrized intersection near a configuration broken at the source,
read through the flow.* Let {lean}`X₀` be Morse–Smale, the family Morse–Smale, and {lean}`p`,
{lean}`a`, {lean}`r` critical points with $`\operatorname{ind}(p) = \operatorname{ind}(a) + 1` and
$`\operatorname{ind}(r) = \operatorname{ind}(a) + 1`. Let {lean}`y₀` be a point of a trajectory of
{lean}`X₀` from {lean}`p` to {lean}`a`, {lean}`z₀` a point of the rigid parametrized intersection
from {lean}`a` to {lean}`r`, and $`w_n` pairs with $`(w_n)_2 \in W^u_{X_0}(p)` and
$`\Phi w_n \in W^s_{X_1}(r)` tending to {lean}`z₀`, with $`\Psi_{-T_n}((w_n)_2) \to y_0` for times
$`T_n \to \infty` and the flow $`\Psi` of {lean}`X₀`. Let $`v_n \in \mathbb{R} \times V_p` tend to a
vector spanning the kernel of the limit
$`C_{ar}(z_0) \circ (\operatorname{id} \times \operatorname{snd} \circ C_{pa}(y_0))`. Then
eventually, whenever $`v_n` spans the tangent line of the parametrized intersection at $`w_n`, it is
positive for its orientation exactly when
$`-\varepsilon(y_0) \varepsilon(z_0) \, d(f_0 \circ \Psi_{-T_n})_{(w_n)_2}(F_p((v_n)_2)) > 0`, where
$`\varepsilon(y_0)` is the sign of the trajectory, $`\varepsilon(z_0)` that of the point, and $`F_p`
the unstable frame of $`W^u_{X_0}(p)` at $`(w_n)_2`. -/
theorem eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_neg_of_sourceBroken
    (h₀ : hX₀.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    {y₀ : M} {z₀ : ℝ × M} (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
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
          mvfderiv 𝓘(ℝ, E) (f₀ ∘ hX₀.flow (-T n)) (w n).2
            (hX₀.unstableFrame φp (w n).2 (v n 0).2)) := by
  -- The vector spanning the limiting kernel has nonzero derivative of `f₀` at `y₀`.
  have hL₀ := mvfderiv_unstableFrame_ne_zero_of_parametrizedSourceBroken hφp hφa hφr h₀ h hf₀ hpa
    har hy₀ hz₀ (fun h0 ↦ b₀.ne_zero 0 (Subtype.ext h0)) (LinearMap.mem_ker.1 (b₀ 0).property)
  -- Rescaled by `e^{Tₙ}`, the derivatives of `f₀ ∘ Ψ_{-Tₙ}` converge to it, so they eventually
  -- have its sign.
  filter_upwards [eventually_parametrizedPairIntersectionOrientation_eq_iff_of_sourceBroken hφp hφa
    hφr h₀ h hf₀ hΦ hpa har hy₀ hz₀ op oa or b₀ hw hwl hT hy hv,
    eventually_pos_mul_apply_iff_of_tendsto_smul (.of_forall fun _ ↦ Real.exp_pos _)
      (hX₀.tendsto_exp_smul_mvfderiv_comp_flow_neg_comp_unstableFrame hφp hf₀
        (hf₀.contMDiff.contMDiffAt.of_le (by simp)) hy₀.1 (hwl.mono fun _ hn ↦ hn.1.2) hy)
      ((continuous_snd.tendsto _).comp (tendsto_pi_nhds.1 hv 0)) hL₀ _] with n hn hsn hC b hb
  exact (hn hC b hb).trans hsn.symm

end Source

/-! ### At a configuration broken at the target -/

section Target

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p b r : M}
  {φp : MorseChart E f₀ p} {φb : MorseChart E f₁ b} {φr : MorseChart E f₁ r}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφb : ∀ y ∈ φb.toChart.source,
    φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₁ y)) =
      fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφb hφr

/-- *The derivative of {lean}`f₁` on the limiting kernel at the target of a family does not vanish.*
For $`\operatorname{ind}(b) = \operatorname{ind}(p) + 1` and
$`\operatorname{ind}(b) = \operatorname{ind}(r) + 1`, at points {lean}`z₀` of the rigid parametrized
intersection from {lean}`p` to {lean}`b` and {lean}`x₀` of a trajectory of {lean}`X₁` from {lean}`b`
to {lean}`r`, the derivative of {lean}`f₁` at {lean}`x₀` does not vanish on the unstable frame of
$`W^u_{X_1}(b)` applied to $`C_{pb}(z_0) e`, for a nonzero vector {lean}`e` of the kernel of the
limit $`\operatorname{snd} \circ C_{br}(x_0) \circ C_{pb}(z_0)` of the comparison maps:
$`C_{br}(x_0) (C_{pb}(z_0) e)` is $`(df_1 (F_b (C_{pb}(z_0) e)), 0)`, and both comparison maps are
injective. -/
theorem mvfderiv_unstableFrame_parametrizedPairComparison_ne_zero_of_targetBroken
    (h₁ : hX₁.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    {z₀ : ℝ × M} {x₀ : M} (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ p b)
    (hx₀ : x₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    {e : ℝ × ({i // φp.weight i < 0} → ℝ)} (he : e ≠ 0)
    (hker : (hX₁.trajectoryComparison φb φr x₀
      (hX₀.parametrizedPairComparison hX₁ φp φb Φ z₀ e)).2 = 0) :
    mvfderiv 𝓘(ℝ, E) f₁ x₀
      (hX₁.unstableFrame φb x₀ (hX₀.parametrizedPairComparison hX₁ φp φb Φ z₀ e)) ≠ 0 := by
  intro h0
  have hA := (bijective_parametrizedPairComparison hφp hφb h hf₀ hpb hz₀).1
  have hB := (bijective_trajectoryComparison hφb hφr h₁ hf₁ hbr hx₀).1
  refine he (hA (hB ?_))
  rw [map_zero, map_zero]
  exact Prod.ext (by rw [trajectoryComparison_apply]; exact h0) hker

/-- *The orientation of the parametrized intersection near a configuration broken at the target,
read through the flow.* Let {lean}`X₁` be Morse–Smale, the family Morse–Smale, and {lean}`p`,
{lean}`b`, {lean}`r` critical points with $`\operatorname{ind}(b) = \operatorname{ind}(p) + 1` and
$`\operatorname{ind}(b) = \operatorname{ind}(r) + 1`. Let {lean}`z₀` be a point of the rigid
parametrized intersection from {lean}`p` to {lean}`b`, {lean}`x₀` a point of a trajectory of
{lean}`X₁` from {lean}`b` to {lean}`r`, and $`w_n` pairs with $`(w_n)_2 \in W^u_{X_0}(p)` and
$`\Phi w_n \in W^s_{X_1}(r)` tending to {lean}`z₀`, with $`\Psi_{T_n} (\Phi w_n) \to x_0` for times
$`T_n \to \infty` and the flow $`\Psi` of {lean}`X₁`. Let $`v_n \in \mathbb{R} \times V_p` tend to a
vector spanning the kernel of the limit $`\operatorname{snd} \circ C_{br}(x_0) \circ C_{pb}(z_0)`.
Then eventually, whenever $`v_n` spans the tangent line of the parametrized intersection at $`w_n`,
it is positive for its orientation exactly when
$`\varepsilon(z_0) \varepsilon(x_0) \, dG_{w_n}((v_n)_1, F_p((v_n)_2)) > 0` for
$`G(\lambda, y) = f_1(\Psi_{T_n}(\Phi(\lambda, y)))`, where $`\varepsilon(z_0)` is the sign of the
point, $`\varepsilon(x_0)` that of the trajectory, and $`F_p` the unstable frame of $`W^u_{X_0}(p)`
at $`(w_n)_2`. -/
theorem eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_of_targetBroken
    (h₁ : hX₁.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    {z₀ : ℝ × M} {x₀ : M} (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ p b)
    (hx₀ : x₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (e₀ : Basis (Fin 1) ℝ (LinearMap.ker ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₁.trajectoryComparison φb φr x₀).comp
        (hX₀.parametrizedPairComparison hX₁ φp φb Φ z₀))).toLinearMap))
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l,
      w n ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r)
    (hT : Tendsto T l atTop) (hx : Tendsto (fun n ↦ hX₁.flow (T n) (Φ (w n).1 (w n).2)) l (𝓝 x₀))
    {v : ι → Fin 1 → ℝ × ({i // φp.weight i < 0} → ℝ)}
    (hv : Tendsto v l (𝓝 fun i ↦ (e₀ i : ℝ × ({i // φp.weight i < 0} → ℝ)))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)))
      (e : Basis (Fin 1) ℝ
        (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)).toLinearMap)),
      (∀ i, (e i : ℝ × ({i // φp.weight i < 0} → ℝ)) = v n i) →
      (hX₀.parametrizedPairIntersectionOrientation hX₁ φp φr Φ op or (by omega) (w n) hC =
          e.orientation ↔
        0 < (hX₀.parametrizedPairSign hX₁ φp φb Φ op ob hpb z₀ *
            hX₁.trajectorySign φb φr ob or hbr x₀ : ℝ) *
          (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (f₁ ∘ hX₁.flow (T n) ∘ uncurry Φ) (w n)).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (w n).2)) (v n 0)) := by
  have hz₀' : z₀ ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b := by
    obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz₀
    exact ⟨⟨mem_univ _, hzu⟩, hzs⟩
  -- The vector spanning the limiting kernel has nonzero derivative of `f₁` at `x₀`.
  have hL₀ := mvfderiv_unstableFrame_parametrizedPairComparison_ne_zero_of_targetBroken hφp hφb hφr
    h₁ h hf₀ hf₁ hpb hbr hz₀ hx₀ (fun h0 ↦ e₀.ne_zero 0 (Subtype.ext h0))
    (LinearMap.mem_ker.1 (e₀ 0).property)
  -- Rescaled by `e^{-Tₙ}`, the derivatives of `f₁ ∘ Ψ_{Tₙ} ∘ Φ` converge to it, by the λ-lemma on
  -- frames near `b`, so they eventually have its sign.
  filter_upwards [eventually_parametrizedPairIntersectionOrientation_eq_iff_of_targetBroken hφp hφb
    hφr h₁ h hf₀ hf₁ hΦ hpb hbr hz₀ hx₀ op ob or e₀ hw hwl hT hx hv,
    eventually_pos_mul_apply_iff_of_tendsto_smul (.of_forall fun _ ↦ Real.exp_pos _)
      (tendsto_exp_smul_mvfderiv_comp_flow_comp_prodMap_unstableFrame_of_targetBroken hφp hφb hf₀
        hf₁ hΦ hz₀' hx₀.1 (hf₁.contMDiff.contMDiffAt.of_le (by simp)) hw
        (hwl.mono fun _ hn ↦ hn.1.2) hT hx)
      (tendsto_pi_nhds.1 hv 0) (by simpa only [ContinuousLinearMap.comp_apply] using hL₀) _]
    with n hn hsn hC e he
  simp only [ContinuousLinearMap.comp_apply] at hsn
  exact (hn hC e he).trans hsn.symm

end Target

end IsAdaptedPseudoGradient

end TauCeti
