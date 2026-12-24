/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.LeafBroken
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.RootBroken
import TauCeti.Analysis.Normed.Operator.Sign
import scripts.DocRoles

set_option doc.verso true

/-!
# The direction of the orientation at the broken ends of a one-dimensional Y-slice

Let $`f_0`, $`f_1` and $`f_2` be Morse functions on a compact boundaryless manifold $`M`, with
pseudo-gradients $`X_0`, $`X_1` and $`X_2` adapted to them, linear in Morse charts and forming a
Morse–Smale triple, and $`p`, $`q`, $`r` critical points of $`f_0`, $`f_1`, $`f_2` with
$`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r) + 1`. The Y-slice
$`S = W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)` is one-dimensional, oriented at each of its
points by {name}`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation`, and its arcs end at Y-flow
lines broken at the root, at the first leaf or at the second leaf. The chain-map identity of the
integral Morse diagonal, and with it the Leibniz rule of the integral Morse cup product, compares
the signs of these broken Y-flow lines with the direction in which the orientation of the arcs
points at them: towards the broken Y-flow line or away from it. The sign criteria of
{module}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.RootBroken` and
{module}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.LeafBroken` evaluate a derivative at the
broken Y-flow line itself. This file reads them at the points of $`S` near it instead: near each
broken Y-flow line, the orientation is the one along which a function read through the flow
increases, up to the sign of the broken Y-flow line. It is the Y-slice analogue of
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Direction`, which does the same for
the intersections of a Morse–Smale pair.

*At the root.* Near a Y-flow line broken at the root, through a point $`y_0` of a trajectory of
$`X_0` from $`p` to $`a` and a point $`z_0` of the rigid Y-slice
$`W^u_{X_0}(a) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)`, the points $`w` of $`S` tending to $`z_0` lie
on $`X_0`-orbits passing near $`y_0`: $`\Phi_{-T} w` tends to $`y_0` for times $`T`, $`\Phi` being
the flow of $`X_0`, and these times tend to $`+\infty`
({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_atTop_of_tendsto_flow_of_mem_stableSet`, since
$`\Phi_{-T} w` tends to $`y_0 \in W^s_{X_0}(a)` and $`w` to $`z_0 \in W^u_{X_0}(a)`). At such a
point $`w`, the derivative of $`f_0 \circ \Phi_{-T}` along a positively oriented tangent vector of
$`S` has the sign of $`\varepsilon(y_0) \varepsilon(z_0)`, where $`\varepsilon(y_0)` is the sign of
the trajectory and $`\varepsilon(z_0)` that of the rigid Y-flow line
({forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_neg_of_rootBroken)}`eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_neg_of_rootBroken`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`). Since $`f_0` decreases along the orbits
of $`X_0`, a point $`x` crosses the level of $`f_0 (\Phi_{-T} w)` later than $`w` exactly when
$`f_0 (\Phi_{-T} x)` lies above that level ({name}`Flow.lt_levelCrossingTime_iff`), so the
orientation points towards later crossing times, away from the broken Y-flow line, exactly when
$`\varepsilon(y_0) \varepsilon(z_0) = 1`.

*At the leaves.* Near a Y-flow line broken at the first leaf, through a point $`y_0` of the rigid
Y-slice $`W^u_{X_0}(p) \cap W^s_{X_1}(b) \cap W^s_{X_2}(r)` and a point $`z_0` of a trajectory of
$`X_1` from $`b` to $`q`, the points $`w` of $`S` tending to $`y_0` reach points tending to $`z_0`
along their $`X_1`-orbits, at times $`T` which tend to $`+\infty` by the same lemma for $`X_1`. The
derivative of $`f_1 \circ \Psi_T`, for the flow $`\Psi` of $`X_1`, along a positively oriented
tangent vector of $`S` has the sign of $`\varepsilon(y_0) \varepsilon(z_0)`, where now
$`\varepsilon(y_0)` is the sign of the rigid Y-flow line and $`\varepsilon(z_0)` that of the
trajectory
({forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_of_firstLeafBroken)}`eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_of_firstLeafBroken`,
in the same namespace). So the orientation points towards later crossing times, towards the broken
Y-flow line, exactly when $`\varepsilon(y_0) \varepsilon(z_0) = 1`. At the second leaf the same
holds for the flow of $`X_2` and a trajectory of $`X_2` from $`c` to $`r`, with the Koszul sign
$`(-1)^{\operatorname{ind}(q)}` in front
({forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_of_secondLeafBroken)}`eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_of_secondLeafBroken`,
in the same namespace).

The proofs compare the derivatives with their limits, as in the pair case. Read back along the flow,
the derivative of $`f_0 \circ \Phi_{-T}` along the unstable frame at $`w` is $`e^{-T}` times the
derivative of $`f_0` along the unstable frame at $`\Phi_{-T} w`, which tends to
$`{df_0}_{y_0} \circ F_p(y_0)`
({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_exp_smul_mvfderiv_comp_flow_neg_comp_unstableFrame`).
At the first leaf, by the λ-lemma on frames
({name (full := TauCeti.IsAdaptedPseudoGradient.tendsto_exp_smul_mvfderiv_comp_flow_comp_unstableFrame_of_targetBroken)}`tendsto_exp_smul_mvfderiv_comp_flow_comp_unstableFrame_of_targetBroken`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`), the derivatives of $`f_1 \circ \Psi_T`
along the unstable frame, rescaled by $`e^{-T}`, tend to
$`{df_1}_{z_0} \circ F_b(z_0) \circ C_{pb}(y_0)`; at the second leaf symmetrically. On a vector
spanning the kernel of the limit of the comparison maps these limits do not vanish (in the same
namespace,
{forward (full := TauCeti.IsAdaptedPseudoGradient.mvfderiv_unstableFrame_ne_zero_of_rootBroken)}`mvfderiv_unstableFrame_ne_zero_of_rootBroken`,
{forward (full := TauCeti.IsAdaptedPseudoGradient.mvfderiv_unstableFrame_pairComparison_ne_zero_of_firstLeafBroken)}`mvfderiv_unstableFrame_pairComparison_ne_zero_of_firstLeafBroken`
and
{forward (full := TauCeti.IsAdaptedPseudoGradient.mvfderiv_unstableFrame_pairComparison_ne_zero_of_secondLeafBroken)}`mvfderiv_unstableFrame_pairComparison_ne_zero_of_secondLeafBroken`),
because the comparison maps of the trajectory and of the rigid Y-flow line are isomorphisms. So the
derivatives eventually have the sign of the limit
({name}`TauCeti.eventually_pos_mul_apply_iff_of_tendsto_smul`), which is the one of the sign
criteria at the broken Y-flow lines.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_neg_of_rootBroken)}`eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_neg_of_rootBroken`:
  near a Y-flow line broken at the root, the orientation of the Y-slice is the one along which
  $`f_0 \circ \Phi_{-T}` increases exactly when $`\varepsilon(y_0) \varepsilon(z_0) = 1`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_of_firstLeafBroken)}`eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_of_firstLeafBroken`:
  near a Y-flow line broken at the first leaf, it is the one along which $`f_1 \circ \Psi_T`
  increases exactly when $`\varepsilon(y_0) \varepsilon(z_0) = 1`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_of_secondLeafBroken)}`eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_of_secondLeafBroken`:
  near a Y-flow line broken at the second leaf, it is the one along which $`f_2 \circ \Psi_T`
  increases exactly when $`(-1)^{\operatorname{ind}(q)} \varepsilon(y_0) \varepsilon(z_0) = 1`.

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
  {φp : MorseChart E f₀ p} {φq : MorseChart E f₁ q} {φr : MorseChart E f₂ r} {y₀ z₀ : M}

/-! ### At a Y-flow line broken at the root -/

section Root

variable {a : M} {φa : MorseChart E f₀ a}
  (hφp : ∀ y ∈ φp.toChart.source,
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

/-- *The derivative of {lean}`f₀` on the limiting kernel at the root does not vanish.* For
$`\operatorname{ind}(p) = \operatorname{ind}(a) + 1` and
$`\operatorname{ind}(a) = \operatorname{ind}(q) + \operatorname{ind}(r)`, at points {lean}`y₀` of a
trajectory of {lean}`X₀` from {lean}`p` to {lean}`a` and {lean}`z₀` of the rigid Y-slice
$`W^u_{X_0}(a) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)`, the derivative of {lean}`f₀` at {lean}`y₀` does
not vanish on the unstable frame of a nonzero vector {lean}`g` of the kernel of the limit
$`C_{a,qr}(z_0) \circ \operatorname{snd} \circ C_{pa}(y_0)` of the comparison maps: $`C_{pa}(y_0) g`
is $`(df_0(F_p(g)), 0)`, and $`C_{pa}(y_0)` is injective. -/
theorem mvfderiv_unstableFrame_ne_zero_of_rootBroken (h₀ : hX₀.IsMorseSmale)
    (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ a =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.morseYSlice hX₁ hX₂ a q r)
    {g : {i // φp.weight i < 0} → ℝ} (hg : g ≠ 0)
    (hker : hX₀.morseYComparison hX₁ hX₂ φa φq φr z₀
      (hX₀.trajectoryComparison φp φa y₀ g).2 = 0) :
    mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ g) ≠ 0 := by
  intro h0
  have hA := (bijective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀).1
  have hB := (h.bijective_morseYComparison hφa hφq hφr hf₀ hpqr hz₀).1
  have h2 : (hX₀.trajectoryComparison φp φa y₀ g).2 = 0 := hB (by rw [hker, map_zero])
  refine hg (hA ?_)
  rw [map_zero]
  exact Prod.ext (by rw [trajectoryComparison_apply]; exact h0) h2

/-- *The orientation of a Y-slice near a Y-flow line broken at the root, read through the flow.* Let
{lean}`X₀` be Morse–Smale, forming a Morse–Smale triple with {lean}`X₁` and {lean}`X₂`, and
{lean}`p`, {lean}`a` critical points of {lean}`f₀`, {lean}`q` of {lean}`f₁` and {lean}`r` of
{lean}`f₂` with $`\operatorname{ind}(p) = \operatorname{ind}(a) + 1` and
$`\operatorname{ind}(a) = \operatorname{ind}(q) + \operatorname{ind}(r)`. Let {lean}`y₀` be a point
of a trajectory of {lean}`X₀` from {lean}`p` to {lean}`a`, {lean}`z₀` a point of the rigid Y-slice
$`W^u_{X_0}(a) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)`, and $`w_n` points of the one-dimensional
Y-slice $`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)` tending to {lean}`z₀` with
$`\Phi_{-T_n} w_n \to y_0` for times $`T_n \to \infty` and the flow $`\Phi` of {lean}`X₀`. Let
$`v_n \in V_p` tend to a vector spanning the kernel of the limit
$`C_{a,qr}(z_0) \circ \operatorname{snd} \circ C_{pa}(y_0)`. Then eventually, whenever $`v_n` spans
the tangent line of the Y-slice at $`w_n`, read through the unstable frame, it is positive for the
orientation of the Y-slice exactly when
$`\varepsilon(y_0) \varepsilon(z_0) d(f_0 \circ \Phi_{-T_n})_{w_n} (F_p v_n) > 0`, where
$`\varepsilon(y_0)` is the sign of the trajectory, $`\varepsilon(z_0)` that of the rigid Y-flow
line, and $`F_p` the unstable frame of $`W^u_{X_0}(p)` at $`w_n`. -/
theorem eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_neg_of_rootBroken
    (h₀ : hX₀.IsMorseSmale) (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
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
          mvfderiv 𝓘(ℝ, E) (f₀ ∘ hX₀.flow (-T n)) (w n) (hX₀.unstableFrame φp (w n) (v n 0))) := by
  -- The vector spanning the limiting kernel has nonzero derivative of `f₀` at `y₀`.
  have hker : hX₀.morseYComparison hX₁ hX₂ φa φq φr z₀
      (hX₀.trajectoryComparison φp φa y₀ (b₀ 0 : {i // φp.weight i < 0} → ℝ)).2 = 0 :=
    LinearMap.mem_ker.1 (b₀ 0).property
  have hL₀ := mvfderiv_unstableFrame_ne_zero_of_rootBroken hφp hφa hφq hφr h₀ h hf₀ hpa hpqr hy₀
    hz₀ (fun h0 ↦ b₀.ne_zero 0 (Subtype.ext h0)) hker
  -- Rescaled by `e^{Tₙ}`, the derivatives of `f₀ ∘ Φ_{-Tₙ}` converge to it, so they eventually
  -- have its sign.
  filter_upwards [eventually_morseYSliceOrientation_eq_iff_of_rootBroken hφp hφa hφq hφr h₀ h hf₀
    hpa hpqr hy₀ hz₀ o₀ oa o₁ o₂ b₀ hw hwl hT hy hv,
    eventually_pos_mul_apply_iff_of_tendsto_smul (.of_forall fun _ ↦ Real.exp_pos _)
      (hX₀.tendsto_exp_smul_mvfderiv_comp_flow_neg_comp_unstableFrame hφp hf₀
        (hf₀.contMDiff.contMDiffAt.of_le (by simp)) hy₀.1
        (hwl.mono fun _ hn ↦ ((hX₀.mem_morseYSlice hX₁ hX₂).1 hn).1) hy)
      (tendsto_pi_nhds.1 hv 0) hL₀ _] with n hn hsn hC b hb
  exact (hn hC b hb).trans hsn.symm

end Root

/-! ### At a Y-flow line broken at the first leaf -/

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

/-- *The derivative of {lean}`f₁` on the limiting kernel at the first leaf does not vanish.* For
$`\operatorname{ind}(p) = \operatorname{ind}(b) + \operatorname{ind}(r)` and
$`\operatorname{ind}(b) = \operatorname{ind}(q) + 1`, at points {lean}`y₀` of the rigid Y-slice
$`W^u_{X_0}(p) \cap W^s_{X_1}(b) \cap W^s_{X_2}(r)` and {lean}`z₀` of a trajectory of {lean}`X₁`
from {lean}`b` to {lean}`q`, the derivative of {lean}`f₁` at {lean}`z₀` does not vanish on the
unstable frame of $`W^u_{X_1}(b)` applied to $`C_{pb}(y_0) e`, for a nonzero vector {lean}`e` of the
kernel of the limit of the comparison maps, the pair of
$`\operatorname{snd} \circ C_{bq}(z_0) \circ C_{pb}(y_0)` and $`C_{pr}(y_0)`: otherwise
$`C_{bq}(z_0) (C_{pb}(y_0) e)` vanishes, and both the comparison map of the trajectory and that of
the rigid Y-flow line are injective. -/
theorem mvfderiv_unstableFrame_pairComparison_ne_zero_of_firstLeafBroken (h₁ : hX₁.IsMorseSmale)
    (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpbr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)
    (hbq : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1)
    (hy₀ : y₀ ∈ hX₀.morseYSlice hX₁ hX₂ p b r)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q)
    {e : {i // φp.weight i < 0} → ℝ} (he : e ≠ 0)
    (hker : (((ContinuousLinearMap.snd ℝ ℝ _).comp ((hX₁.trajectoryComparison φb φq z₀).comp
      (hX₀.pairComparison hX₁ φp φb y₀))).prod (hX₀.pairComparison hX₂ φp φr y₀)) e = 0) :
    mvfderiv 𝓘(ℝ, E) f₁ z₀ (hX₁.unstableFrame φb z₀ (hX₀.pairComparison hX₁ φp φb y₀ e)) ≠ 0 := by
  intro h0
  have hA := (h.bijective_morseYComparison hφp hφb hφr hf₀ hpbr hy₀).1
  have hB := (bijective_trajectoryComparison hφb hφq h₁ hf₁ hbq hz₀).1
  rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hker
  -- The comparison map of the trajectory kills `C_{pb}(y₀) e`, which therefore vanishes.
  have hb : hX₀.pairComparison hX₁ φp φb y₀ e = 0 := by
    refine hB ?_
    rw [map_zero]
    exact Prod.ext (by rw [trajectoryComparison_apply]; exact h0) hker.1
  refine he (hA ?_)
  rw [map_zero, morseYComparison_eq_prod, ContinuousLinearMap.prod_apply, hb, hker.2,
    Prod.mk_zero_zero]

/-- *The orientation of a Y-slice near a Y-flow line broken at the first leaf, read through the
flow.* Let {lean}`X₁` be Morse–Smale, forming a Morse–Smale triple with {lean}`X₀` and {lean}`X₂`,
and {lean}`p` a critical point of {lean}`f₀`, {lean}`b`, {lean}`q` of {lean}`f₁` and {lean}`r` of
{lean}`f₂` with $`\operatorname{ind}(p) = \operatorname{ind}(b) + \operatorname{ind}(r)` and
$`\operatorname{ind}(b) = \operatorname{ind}(q) + 1`. Let {lean}`y₀` be a point of the rigid Y-slice
$`W^u_{X_0}(p) \cap W^s_{X_1}(b) \cap W^s_{X_2}(r)`, {lean}`z₀` a point of a trajectory of
{lean}`X₁` from {lean}`b` to {lean}`q`, and $`w_n` points of the one-dimensional Y-slice
$`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)` tending to {lean}`y₀` with
$`\Psi_{T_n} w_n \to z_0` for times $`T_n \to \infty` and the flow $`\Psi` of {lean}`X₁`. Let
$`v_n \in V_p` tend to a vector spanning the kernel of the limit of the comparison maps, the pair of
$`\operatorname{snd} \circ C_{bq}(z_0) \circ C_{pb}(y_0)` and $`C_{pr}(y_0)`. Then eventually,
whenever $`v_n` spans the tangent line of the Y-slice at $`w_n`, read through the unstable frame, it
is positive for the orientation of the Y-slice exactly when
$`\varepsilon(y_0) \varepsilon(z_0) d(f_1 \circ \Psi_{T_n})_{w_n} (F_p v_n) > 0`, where
$`\varepsilon(y_0)` is the sign of the rigid Y-flow line, $`\varepsilon(z_0)` that of the
trajectory, and $`F_p` the unstable frame of $`W^u_{X_0}(p)` at $`w_n`. -/
theorem eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_of_firstLeafBroken
    (h₁ : hX₁.IsMorseSmale) (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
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
          mvfderiv 𝓘(ℝ, E) (f₁ ∘ hX₁.flow (T n)) (w n) (hX₀.unstableFrame φp (w n) (v n 0))) := by
  -- The vector spanning the limiting kernel has nonzero derivative of `f₁` at `z₀`.
  have hker := LinearMap.mem_ker.1 (e₀ 0).property
  have hL₀ := mvfderiv_unstableFrame_pairComparison_ne_zero_of_firstLeafBroken hφp hφb hφq hφr h₁
    h hf₀ hf₁ hpbr hbq hy₀ hz₀ (fun h0 ↦ e₀.ne_zero 0 (Subtype.ext h0)) hker
  -- Rescaled by `e^{-Tₙ}`, the derivatives of `f₁ ∘ Ψ_{Tₙ}` converge to it, by the λ-lemma on
  -- frames near `b`, so they eventually have its sign.
  obtain ⟨hyp, hyb, -⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hy₀
  filter_upwards [eventually_morseYSliceOrientation_eq_iff_of_firstLeafBroken hφp hφb hφq hφr h₁
    h hf₀ hf₁ hpbr hbq hy₀ hz₀ o₀ ob o₁ o₂ e₀ hw hwl hT hz hv,
    eventually_pos_mul_apply_iff_of_tendsto_smul (.of_forall fun _ ↦ Real.exp_pos _)
      (tendsto_exp_smul_mvfderiv_comp_flow_comp_unstableFrame_of_targetBroken hφp hφb hf₀ hf₁
        ⟨hyp, hyb⟩ hz₀.1 (hf₁.contMDiff.contMDiffAt.of_le (by simp)) hw
        (hwl.mono fun _ hn ↦ ((hX₀.mem_morseYSlice hX₁ hX₂).1 hn).1) hT hz)
      (tendsto_pi_nhds.1 hv 0) (by simpa only [ContinuousLinearMap.comp_apply] using hL₀) _]
    with n hn hsn hC e he
  simp only [ContinuousLinearMap.comp_apply] at hsn
  exact (hn hC e he).trans hsn.symm

end FirstLeaf

/-! ### At a Y-flow line broken at the second leaf -/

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

/-- *The derivative of {lean}`f₂` on the limiting kernel at the second leaf does not vanish.* For
$`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(c)` and
$`\operatorname{ind}(c) = \operatorname{ind}(r) + 1`, at points {lean}`y₀` of the rigid Y-slice
$`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(c)` and {lean}`z₀` of a trajectory of {lean}`X₂`
from {lean}`c` to {lean}`r`, the derivative of {lean}`f₂` at {lean}`z₀` does not vanish on the
unstable frame of $`W^u_{X_2}(c)` applied to $`C_{pc}(y_0) e`, for a nonzero vector {lean}`e` of the
kernel of the limit of the comparison maps, the pair of $`C_{pq}(y_0)` and
$`\operatorname{snd} \circ C_{cr}(z_0) \circ C_{pc}(y_0)`: otherwise $`C_{cr}(z_0) (C_{pc}(y_0) e)`
vanishes, and both the comparison map of the trajectory and that of the rigid Y-flow line are
injective. -/
theorem mvfderiv_unstableFrame_pairComparison_ne_zero_of_secondLeafBroken
    (h₂ : hX₂.IsMorseSmale) (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hpqc : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ c)
    (hcr : manifoldMorseIndex 𝓘(ℝ, E) f₂ c = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1)
    (hy₀ : y₀ ∈ hX₀.morseYSlice hX₁ hX₂ p q c)
    (hz₀ : z₀ ∈ hX₂.flow.unstableSet c ∩ hX₂.flow.stableSet r)
    {e : {i // φp.weight i < 0} → ℝ} (he : e ≠ 0)
    (hker : ((hX₀.pairComparison hX₁ φp φq y₀).prod ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₂.trajectoryComparison φc φr z₀).comp (hX₀.pairComparison hX₂ φp φc y₀)))) e = 0) :
    mvfderiv 𝓘(ℝ, E) f₂ z₀ (hX₂.unstableFrame φc z₀ (hX₀.pairComparison hX₂ φp φc y₀ e)) ≠ 0 := by
  intro h0
  have hA := (h.bijective_morseYComparison hφp hφq hφc hf₀ hpqc hy₀).1
  have hB := (bijective_trajectoryComparison hφc hφr h₂ hf₂ hcr hz₀).1
  rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hker
  -- The comparison map of the trajectory kills `C_{pc}(y₀) e`, which therefore vanishes.
  have hc : hX₀.pairComparison hX₂ φp φc y₀ e = 0 := by
    refine hB ?_
    rw [map_zero]
    exact Prod.ext (by rw [trajectoryComparison_apply]; exact h0) hker.2
  refine he (hA ?_)
  rw [map_zero, morseYComparison_eq_prod, ContinuousLinearMap.prod_apply, hc, hker.1,
    Prod.mk_zero_zero]

/-- *The orientation of a Y-slice near a Y-flow line broken at the second leaf, read through the
flow.* Let {lean}`X₂` be Morse–Smale, forming a Morse–Smale triple with {lean}`X₀` and {lean}`X₁`,
and {lean}`p` a critical point of {lean}`f₀`, {lean}`q` of {lean}`f₁` and {lean}`c`, {lean}`r` of
{lean}`f₂` with $`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(c)` and
$`\operatorname{ind}(c) = \operatorname{ind}(r) + 1`. Let {lean}`y₀` be a point of the rigid Y-slice
$`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(c)`, {lean}`z₀` a point of a trajectory of
{lean}`X₂` from {lean}`c` to {lean}`r`, and $`w_n` points of the one-dimensional Y-slice
$`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)` tending to {lean}`y₀` with
$`\Psi_{T_n} w_n \to z_0` for times $`T_n \to \infty` and the flow $`\Psi` of {lean}`X₂`. Let
$`v_n \in V_p` tend to a vector spanning the kernel of the limit of the comparison maps, the pair of
$`C_{pq}(y_0)` and $`\operatorname{snd} \circ C_{cr}(z_0) \circ C_{pc}(y_0)`. Then eventually,
whenever $`v_n` spans the tangent line of the Y-slice at $`w_n`, read through the unstable frame, it
is positive for the orientation of the Y-slice exactly when
$`(-1)^{\operatorname{ind}(q)} \varepsilon(y_0) \varepsilon(z_0) d(f_2 \circ \Psi_{T_n})_{w_n} (F_p v_n) > 0`,
where $`\varepsilon(y_0)` is the sign of the rigid Y-flow line, $`\varepsilon(z_0)` that of the
trajectory, and $`F_p` the unstable frame of $`W^u_{X_0}(p)` at $`w_n`. -/
theorem eventually_morseYSliceOrientation_eq_iff_mvfderiv_comp_flow_of_secondLeafBroken
    (h₂ : hX₂.IsMorseSmale) (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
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
          mvfderiv 𝓘(ℝ, E) (f₂ ∘ hX₂.flow (T n)) (w n) (hX₀.unstableFrame φp (w n) (v n 0))) := by
  -- The vector spanning the limiting kernel has nonzero derivative of `f₂` at `z₀`.
  have hker := LinearMap.mem_ker.1 (e₀ 0).property
  have hL₀ := mvfderiv_unstableFrame_pairComparison_ne_zero_of_secondLeafBroken hφp hφq hφc hφr
    h₂ h hf₀ hf₂ hpqc hcr hy₀ hz₀ (fun h0 ↦ e₀.ne_zero 0 (Subtype.ext h0)) hker
  -- Rescaled by `e^{-Tₙ}`, the derivatives of `f₂ ∘ Ψ_{Tₙ}` converge to it, by the λ-lemma on
  -- frames near `c`, so they eventually have its sign.
  obtain ⟨hyp, -, hyc⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hy₀
  filter_upwards [eventually_morseYSliceOrientation_eq_iff_of_secondLeafBroken hφp hφq hφc hφr h₂
    h hf₀ hf₂ hpqc hcr hy₀ hz₀ o₀ o₁ oc o₂ e₀ hw hwl hT hz hv,
    eventually_pos_mul_apply_iff_of_tendsto_smul (.of_forall fun _ ↦ Real.exp_pos _)
      (tendsto_exp_smul_mvfderiv_comp_flow_comp_unstableFrame_of_targetBroken hφp hφc hf₀ hf₂
        ⟨hyp, hyc⟩ hz₀.1 (hf₂.contMDiff.contMDiffAt.of_le (by simp)) hw
        (hwl.mono fun _ hn ↦ ((hX₀.mem_morseYSlice hX₁ hX₂).1 hn).1) hT hz)
      (tendsto_pi_nhds.1 hv 0) (by simpa only [ContinuousLinearMap.comp_apply] using hL₀) _]
    with n hn hsn hC e he
  simp only [ContinuousLinearMap.comp_apply] at hsn
  exact (hn hC e he).trans hsn.symm

end SecondLeaf

end IsAdaptedPseudoGradient

end TauCeti
