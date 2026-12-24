/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Geometry.Manifold.ContMDiff.LineMap
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.JointConvergence
import TauCeti.Topology.Compactness.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Cylinders between nearby loops and the continuity of the action

Let $`M` be a Hausdorff boundaryless manifold modelled on a finite-dimensional space, and let loops
$`\gamma i` converge in $`C^1` to a loop $`x`, all $`C^2` and $`1`-periodic: for every
$`t_0 \in [0, 1]`, the point $`\gamma i t` with its velocity tends to $`x t_0` with its velocity in
the tangent bundle as $`i` tends along a filter and $`t` tends to $`t_0` within $`[0, 1]`. This is
how the loops $`u(s, \cdot)` of a Floer cylinder converge to its asymptotic orbits as
$`s \to \pm\infty`.

Then $`\gamma i` is eventually joined to $`x` by a cylinder $`w(i)` ({name}`TauCeti.IsLoopCylinder`,
{forward}`TauCeti.exists_isLoopCylinder_of_tendsto`), and along a countably generated filter the
integral of any continuous two-form over $`w(i)` tends to $`0`
({forward}`TauCeti.exists_isLoopCylinder_tendsto_rectangleIntegral`). The limit loop need not be
constant; for a constant limit and uniform convergence with bounded speeds, the cap of a loop in a
chart gives the same conclusion
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Convergence")}`TauCeti.IsWeaklyExact.tendsto_capArea_nhds_zero`).

The cylinders are straight segments in a Euclidean space, retracted back to $`M`. The image of $`x`
is compact, so it has an open neighbourhood $`W` with a smooth map $`\Phi : M \to \mathbb{R}^n` and
a map $`R : \mathbb{R}^n \to M`, smooth on an open neighbourhood $`V` of $`\Phi(W)`, such that
$`R \circ \Phi` is the identity on $`W` ({name}`IsCompact.exists_euclidean_retraction`). Eventually
$`\gamma i` lies in $`W` and $`\Phi \circ \gamma i` is uniformly close to $`\Phi \circ x`, so the
segments between them lie in $`V`, and

$`w(i)(s, t) = R(\operatorname{lineMap}(\Phi(\gamma(i, t)), \Phi(x(t)), p(s)))`, with
{forward_lean}`p = Real.smoothTransition`,

is a $`C^2` cylinder from $`\gamma i` to $`x`. Its derivative in $`s` is $`p'(s)` times the
difference $`\Phi(x(t)) - \Phi(\gamma(i, t))`, which tends to $`0`, while its derivative in $`t`
stays bounded, so the integrand of the area tends to $`0` jointly in $`i` and $`(s, t)`.

For a continuous weakly exact form the cap area of a loop changes along a cylinder by the area of
the cylinder ({name}`TauCeti.IsWeaklyExact.capArea_eq_rectangleIntegral_add`). So the cap areas and
the actions of the loops $`\gamma i` converge to those of $`x` as soon as $`x` has a cap
({forward}`TauCeti.IsWeaklyExact.tendsto_capArea_of_isCap`,
{forward}`TauCeti.IsWeaklyExact.tendsto_contractibleLoopAction_of_isCap`). The limit of loops with
caps has a cap ({forward}`TauCeti.exists_isCap_of_tendsto`), so the action of the limit is the limit
of the actions also when only the loops $`\gamma i` are known to be contractible.

## Main results

* {forward}`TauCeti.exists_isLoopCylinder_of_tendsto`: loops converging in $`C^1` to a loop are
  eventually joined to it by cylinders.
* {forward}`TauCeti.exists_isLoopCylinder_tendsto_rectangleIntegral`: along a countably generated
  filter, the areas of these cylinders tend to $`0`.
* {forward}`TauCeti.tendsto_rectangleIntegral_comp_lineMap`: the same for the retracted straight
  cylinders of any map $`\Phi` into a normed space and any retraction $`R`, which lets a caller who
  needs the explicit cylinders, for instance to deform other cylinders into them, control their
  areas.
* {forward}`TauCeti.exists_isCap_of_tendsto`: a $`C^1` limit of loops with caps has a cap.
* {forward}`TauCeti.IsWeaklyExact.tendsto_capArea_of_isCap`: for a continuous weakly exact form, the
  cap areas of loops converging in $`C^1` to a loop with a cap converge to its cap area.
* {forward}`TauCeti.IsWeaklyExact.tendsto_contractibleLoopAction_of_isCap`: the same for the
  contractible action $`A_H(\gamma) = \int u^* \omega - \int_0^1 H(t, \gamma(t))\, dt` of a
  continuous Hamiltonian.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), §1.4 (the action of the asymptotic orbits of a Floer cylinder).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2.
-/

public section

noncomputable section

open Filter Function Set Metric Bundle Real
open scoped Manifold Topology Interval ContDiff

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Straight cylinders through a Euclidean space -/

section Segment

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The straight cylinder in {lean}`E'` from $`\Phi \circ \gamma` to $`\Phi \circ x`: at time
$`(s, t)` it is the point $`\Phi(\gamma(t)) + p(s) (\Phi(x(t)) - \Phi(\gamma(t)))` of the segment
from $`\Phi(\gamma(t))` to $`\Phi(x(t))`, where the profile
{forward_lean}`p = Real.smoothTransition` is $`0` for $`s \le 0` and $`1` for $`s \ge 1`. -/
private def segmentPoint (Φ : M → E') (γ x : ℝ → M) (z : ℝ × ℝ) : E' :=
  AffineMap.lineMap (Φ (γ z.2)) (Φ (x z.2)) (smoothTransition z.1)

omit [TopologicalSpace M] [T2Space M] in
private theorem segmentPoint_apply (Φ : M → E') (γ x : ℝ → M) (z : ℝ × ℝ) :
    segmentPoint Φ γ x z = AffineMap.lineMap (Φ (γ z.2)) (Φ (x z.2)) (smoothTransition z.1) :=
  rfl

omit [TopologicalSpace M] [T2Space M] in
private theorem comp_segmentPoint (R : E' → M) (Φ : M → E') (γ x : ℝ → M) :
    R ∘ segmentPoint Φ γ x =
      fun z ↦ R (AffineMap.lineMap (Φ (γ z.2)) (Φ (x z.2)) (smoothTransition z.1)) :=
  rfl

omit [TopologicalSpace M] [T2Space M] in
private theorem segmentPoint_eq_add (Φ : M → E') (γ x : ℝ → M) :
    segmentPoint Φ γ x = fun z ↦ Φ (γ z.2) + smoothTransition z.1 • (Φ (x z.2) - Φ (γ z.2)) :=
  funext fun z ↦ by rw [segmentPoint, AffineMap.lineMap_apply_module', add_comm]

/-- The derivative in $`s` of the straight cylinder {lean}`segmentPoint Φ γ x` at $`z = (s, t)`: the
derivative of the profile at $`s` times $`\Phi(x(t)) - \Phi(\gamma(t))`. -/
private def segmentDerivS (Φ : M → E') (γ x : ℝ → M) (z : ℝ × ℝ) : E' :=
  deriv smoothTransition z.1 • (Φ (x z.2) - Φ (γ z.2))

variable (I) in
/-- The derivative in $`t` of the straight cylinder {lean}`segmentPoint Φ γ x` at $`z = (s, t)`: the
interpolation with weight $`p(s)` of the velocities of $`\Phi \circ \gamma` and $`\Phi \circ x` at
$`t`. -/
private def segmentDerivT (Φ : M → E') (γ x : ℝ → M) (z : ℝ × ℝ) : E' :=
  mvfderiv I Φ (γ z.2) (Manifold.curveVelocity I γ z.2) + smoothTransition z.1 •
    (mvfderiv I Φ (x z.2) (Manifold.curveVelocity I x z.2) -
      mvfderiv I Φ (γ z.2) (Manifold.curveVelocity I γ z.2))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- *Retracted straight cylinders are smooth.* Let $`\Phi : M \to E'` be a $`C^n` map into a normed
space, $`R : E' \to M` a map which is $`C^n` on a set {lean}`V`, and {lean}`γ`, {lean}`x` two $`C^n`
curves in {lean}`M`. If the straight cylinder from $`\Phi \circ \gamma` to $`\Phi \circ x` lies in
{lean}`V`, then its image under {lean}`R` is $`C^n`. -/
private theorem contMDiff_comp_segmentPoint {n : ℕ∞} {Φ : M → E'} {R : E' → M} {V : Set E'}
    (hΦ : ContMDiff I 𝓘(ℝ, E') n Φ) (hR : ContMDiffOn 𝓘(ℝ, E') I n R V) {γ x : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) I n γ) (hx : ContMDiff 𝓘(ℝ) I n x)
    (hV : ∀ z, segmentPoint Φ γ x z ∈ V) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (R ∘ segmentPoint Φ γ x) := by
  rw [comp_segmentPoint]
  refine hR.comp_contMDiff (((hΦ.comp hγ).comp contDiff_snd.contMDiff).lineMap
    ((hΦ.comp hx).comp contDiff_snd.contMDiff)
      (smoothTransition.contDiff.comp contDiff_fst).contMDiff) fun z ↦ ?_
  rw [← segmentPoint_apply]
  exact hV z

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The straight cylinder, retracted to {lean}`M` by a $`C^2` map {lean}`R` on a set {lean}`V`
containing it, is a cylinder from {lean}`γ` to {lean}`x` as soon as $`R \circ \Phi` is the identity
on a set containing both loops. -/
private theorem isLoopCylinder_segmentPoint {Φ : M → E'} {R : E' → M} {W : Set M} {V : Set E'}
    (hΦ : ContMDiff I 𝓘(ℝ, E') 2 Φ) (hR : ContMDiffOn 𝓘(ℝ, E') I 2 R V)
    (hRΦ : ∀ y ∈ W, R (Φ y) = y) {γ x : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 2 γ) (hγp : Periodic γ 1)
    (hx : ContMDiff 𝓘(ℝ) I 2 x) (hxp : Periodic x 1) (hγW : ∀ t, γ t ∈ W) (hxW : ∀ t, x t ∈ W)
    (hV : ∀ z, segmentPoint Φ γ x z ∈ V) :
    IsLoopCylinder I (R ∘ segmentPoint Φ γ x) γ x where
  contMDiff := contMDiff_comp_segmentPoint hΦ hR hγ hx hV
  apply_add_one z := by simp only [comp_apply, segmentPoint, hγp z.2, hxp z.2]
  apply_zero t := by simp [segmentPoint, smoothTransition.zero, hRΦ _ (hγW t)]
  apply_one t := by simp [segmentPoint, smoothTransition.one, hRΦ _ (hxW t)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The integrand of the area of the retracted straight cylinder, through its two partial
derivatives: in $`s` the derivative of the profile times $`\Phi(x(t)) - \Phi(\gamma(t))`, in $`t`
the interpolation of the velocities of $`\Phi \circ \gamma` and $`\Phi \circ x`. -/
private theorem mpullback_comp_segmentPoint_apply {φ : RoughForm I M F 2} {Φ : M → E'}
    {R : E' → M} (hΦ : ContMDiff I 𝓘(ℝ, E') 1 Φ) {γ x : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (hx : ContMDiff 𝓘(ℝ) I 1 x) (z : ℝ × ℝ)
    (hR : MDifferentiableAt 𝓘(ℝ, E') I R (segmentPoint Φ γ x z)) :
    mpullback 𝓘(ℝ, ℝ × ℝ) I (R ∘ segmentPoint Φ γ x) φ z ![(1, 0), (0, 1)] =
      φ (R (segmentPoint Φ γ x z))
        ![mfderiv 𝓘(ℝ, E') I R (segmentPoint Φ γ x z) (segmentDerivS Φ γ x z : E'),
          mfderiv 𝓘(ℝ, E') I R (segmentPoint Φ γ x z) (segmentDerivT I Φ γ x z : E')] := by
  have hd (y : ℝ → M) (hy : ContMDiff 𝓘(ℝ) I 1 y) : HasDerivAt (fun t ↦ Φ (y t))
      (mvfderiv I Φ (y z.2) (Manifold.curveVelocity I y z.2)) z.2 :=
    Manifold.hasDerivAt_comp_curve (hΦ.mdifferentiableAt one_ne_zero)
      (Manifold.hasMFDerivAt_curveVelocity (hy.mdifferentiableAt one_ne_zero))
  have hp : HasDerivAt smoothTransition (deriv smoothTransition z.1) z.1 :=
    (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero z.1 |>.hasDerivAt
  have key (A B : E') (hA : HasDerivAt (fun t ↦ Φ (γ t)) A z.2)
      (hB : HasDerivAt (fun t ↦ Φ (x t)) B z.2) : DifferentiableAt ℝ (segmentPoint Φ γ x) z ∧
      fderiv ℝ (segmentPoint Φ γ x) z (1, 0) = segmentDerivS Φ γ x z ∧
      fderiv ℝ (segmentPoint Φ γ x) z (0, 1) = A + smoothTransition z.1 • (B - A) := by
    rw [segmentPoint_eq_add]
    have hc : HasFDerivAt
        (fun z ↦ Φ (γ z.2) + smoothTransition z.1 • (Φ (x z.2) - Φ (γ z.2))) _ z :=
      (hA.hasFDerivAt.comp z hasFDerivAt_snd).add ((hp.hasFDerivAt.comp z hasFDerivAt_fst).smul
        ((hB.hasFDerivAt.comp z hasFDerivAt_snd).sub (hA.hasFDerivAt.comp z hasFDerivAt_snd)))
    refine ⟨hc.differentiableAt, ?_⟩
    rw [hc.fderiv]
    constructor <;> simp [segmentDerivS]
  obtain ⟨hcd, h₁, h₂⟩ := key _ _ (hd γ hγ) (hd x hx)
  have hmf (v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I (R ∘ segmentPoint Φ γ x) z v =
      mfderiv 𝓘(ℝ, E') I R (segmentPoint Φ γ x z) (fderiv ℝ (segmentPoint Φ γ x) z v) := by
    rw [(hR.hasMFDerivAt.comp z hcd.hasFDerivAt.hasMFDerivAt).mfderiv]
    exact ContinuousLinearMap.comp_apply _ _ _
  refine (mpullback_apply_pair _ φ z (1, 0) (0, 1)).trans ?_
  rw [hmf, hmf, h₁, h₂, comp_apply, segmentDerivT]

end Segment

section Joint

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {ι : Type*} {l : Filter ι}
  {Φ : M → E'} {γ : ι → ℝ → M} {x : ℝ → M} {s₀ t₀ : ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Along loops converging in $`C^1`, the straight cylinder tends to {lean}`Φ (x t₀)`, its
derivative in $`s` to $`0` and its derivative in $`t` to the velocity of $`\Phi \circ x` at
{lean}`t₀`. -/
private theorem tendsto_segmentPoint [IsManifold I 1 M] (hΦ : ContMDiff I 𝓘(ℝ, E') 1 Φ)
    (hx : ContMDiff 𝓘(ℝ) I 1 x)
    (hlim : Tendsto (fun p : ι × ℝ ↦
      (⟨γ p.1 p.2, Manifold.curveVelocity I (γ p.1) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t₀) (𝓝 ⟨x t₀, Manifold.curveVelocity I x t₀⟩)) :
    let L := l ×ˢ (𝓝[Icc (0 : ℝ) 1] s₀ ×ˢ 𝓝[Icc (0 : ℝ) 1] t₀)
    let V : ℝ → E' := fun t ↦ mvfderiv I Φ (x t) (Manifold.curveVelocity I x t)
    Tendsto (fun q : ι × (ℝ × ℝ) ↦ segmentPoint Φ (γ q.1) x q.2) L (𝓝 (Φ (x t₀))) ∧
      Tendsto (fun q : ι × (ℝ × ℝ) ↦ segmentDerivS Φ (γ q.1) x q.2) L (𝓝 0) ∧
      Tendsto (fun q : ι × (ℝ × ℝ) ↦ segmentDerivT I Φ (γ q.1) x q.2) L (𝓝 (V t₀)) := by
  intro L V
  -- The fibre part of the tangent map of `Φ` is continuous on the tangent bundle.
  have hΨ : Continuous fun v : TangentBundle I M ↦ mvfderiv I Φ v.proj v.snd :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E')).continuous.comp
      (hΦ.continuous_tangentMap le_rfl))
  have hV : Continuous V := (hΨ.comp hx.continuous_curveVelocityLift).congr fun t ↦ by
    rw [comp_apply, Manifold.curveVelocityLift_apply]
  have hs : Tendsto (fun q : ι × (ℝ × ℝ) ↦ q.2.1) L (𝓝 s₀) :=
    (tendsto_fst.comp tendsto_snd).mono_right nhdsWithin_le_nhds
  have ht' : Tendsto (fun q : ι × (ℝ × ℝ) ↦ q.2.2) L (𝓝[Icc 0 1] t₀) :=
    tendsto_snd.comp tendsto_snd
  have ht := ht'.mono_right nhdsWithin_le_nhds
  have hTB := hlim.comp (tendsto_fst.prodMk ht')
  have ha : Tendsto (fun q : ι × (ℝ × ℝ) ↦ Φ (γ q.1 q.2.2)) L (𝓝 (Φ (x t₀))) :=
    (hΦ.continuous.tendsto _).comp
      (((FiberBundle.continuous_proj E (TangentSpace I)).tendsto _).comp hTB)
  have hA : Tendsto (fun q : ι × (ℝ × ℝ) ↦
      mvfderiv I Φ (γ q.1 q.2.2) (Manifold.curveVelocity I (γ q.1) q.2.2)) L (𝓝 (V t₀)) :=
    (hΨ.tendsto _).comp hTB
  have hb : Tendsto (fun q : ι × (ℝ × ℝ) ↦ Φ (x q.2.2)) L (𝓝 (Φ (x t₀))) :=
    ((hΦ.continuous.comp hx.continuous).tendsto t₀).comp ht
  have hB : Tendsto (fun q : ι × (ℝ × ℝ) ↦ V q.2.2) L (𝓝 (V t₀)) := (hV.tendsto t₀).comp ht
  have hp := (smoothTransition.continuous.tendsto s₀).comp hs
  have hdp := (((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).tendsto s₀).comp hs
  refine ⟨?_, ?_, ?_⟩
  · simpa [segmentPoint_eq_add] using ha.add (hp.smul (hb.sub ha))
  · simpa [segmentDerivS] using hdp.smul (hb.sub ha)
  · have h := hA.add (hp.smul (hB.sub hA))
    rw [sub_self, smul_zero, add_zero] at h
    exact h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Along loops converging in $`C^1`, the integrand of the area of the retracted straight cylinder
tends to $`0` jointly. -/
private theorem tendsto_apply_segmentPoint [IsManifold I 1 M] {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) {R : E' → M} {V : Set E'} (hΦ : ContMDiff I 𝓘(ℝ, E') 1 Φ)
    (hR : ContMDiffOn 𝓘(ℝ, E') I 1 R V) (hVo : IsOpen V) (hx : ContMDiff 𝓘(ℝ) I 1 x)
    (hΦV : Φ (x t₀) ∈ V)
    (hlim : Tendsto (fun p : ι × ℝ ↦
      (⟨γ p.1 p.2, Manifold.curveVelocity I (γ p.1) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t₀) (𝓝 ⟨x t₀, Manifold.curveVelocity I x t₀⟩)) :
    Tendsto (fun q : ι × (ℝ × ℝ) ↦ φ (R (segmentPoint Φ (γ q.1) x q.2))
        ![mfderiv 𝓘(ℝ, E') I R (segmentPoint Φ (γ q.1) x q.2) (segmentDerivS Φ (γ q.1) x q.2 : E'),
          mfderiv 𝓘(ℝ, E') I R (segmentPoint Φ (γ q.1) x q.2)
            (segmentDerivT I Φ (γ q.1) x q.2 : E')])
      (l ×ˢ (𝓝[Icc (0 : ℝ) 1] s₀ ×ˢ 𝓝[Icc (0 : ℝ) 1] t₀)) (𝓝 0) := by
  obtain ⟨hc, hv₁, hv₂⟩ := tendsto_segmentPoint (s₀ := s₀) hΦ hx hlim
  have hRx := hR.contMDiffAt (hVo.mem_nhds hΦV)
  -- The tangent map of `R` is continuous at the limit points.
  have hT (v : E') (f : ι × (ℝ × ℝ) → E')
      (hf : Tendsto f (l ×ˢ (𝓝[Icc (0 : ℝ) 1] s₀ ×ˢ 𝓝[Icc (0 : ℝ) 1] t₀)) (𝓝 v)) :
      Tendsto (fun q ↦ (⟨R (segmentPoint Φ (γ q.1) x q.2), mfderiv 𝓘(ℝ, E') I R
          (segmentPoint Φ (γ q.1) x q.2) (f q)⟩ : TangentBundle I M))
        (l ×ˢ (𝓝[Icc (0 : ℝ) 1] s₀ ×ˢ 𝓝[Icc (0 : ℝ) 1] t₀))
        (𝓝 ⟨R (Φ (x t₀)), mfderiv 𝓘(ℝ, E') I R (Φ (x t₀)) v⟩) :=
    (hRx.continuousAt_tangentMap (x₀ := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E')).symm
      (Φ (x t₀), v)) le_rfl).tendsto.comp
      (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E')).symm.continuous.tendsto _).comp
        (hc.prodMk_nhds hf))
  -- The limit of the integrand has the zero vector as its first argument.
  rw [← (φ (R (Φ (x t₀)))).map_coord_zero (m := ![mfderiv 𝓘(ℝ, E') I R (Φ (x t₀)) 0,
    mfderiv 𝓘(ℝ, E') I R (Φ (x t₀)) (mvfderiv I Φ (x t₀) (Manifold.curveVelocity I x t₀))]) 0
    (by simp)]
  refine hφ.tendsto_apply (hRx.continuousAt.tendsto.comp hc) fun j ↦ ?_
  fin_cases j
  · exact hT _ _ hv₁
  · exact hT _ _ hv₂

end Joint

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Along loops converging in $`C^1` to {lean}`x`, eventually the loops are $`C^2` and periodic, lie
in an open set {lean}`W` containing {lean}`x`, and their images under a continuous {lean}`Φ` are
{lean}`δ`-close to that of {lean}`x`.
-/
private theorem eventually_forall_mem_and_dist_lt {E' : Type*} [NormedAddCommGroup E']
    {ι : Type*} {l : Filter ι} {γ : ι → ℝ → M} {x : ℝ → M} (hxc : Continuous x)
    (hxp : Periodic x 1) (hγ : ∀ᶠ i in l, ContMDiff 𝓘(ℝ) I 2 (γ i) ∧ Periodic (γ i) 1)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ι × ℝ ↦
      (⟨γ p.1 p.2, Manifold.curveVelocity I (γ p.1) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩))
    {W : Set M} (hWo : IsOpen W) (hxW : ∀ t, x t ∈ W) {Φ : M → E'} (hΦ : Continuous Φ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, (ContMDiff 𝓘(ℝ) I 2 (γ i) ∧ Periodic (γ i) 1) ∧ (∀ t, γ i t ∈ W) ∧
      ∀ t, dist (Φ (γ i t)) (Φ (x t)) < δ := by
  have hbase (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun p : ι × ℝ ↦ γ p.1 p.2) (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 (x t)) :=
    ((FiberBundle.continuous_proj E (TangentSpace I)).tendsto _).comp (hlim t ht)
  have hW := isCompact_Icc.eventually_forall_mem_of_tendsto_prod_nhdsWithin hWo hbase
    fun t _ ↦ hxW t
  have hclose := isCompact_Icc.eventually_forall_mem_of_tendsto_prod_nhdsWithin
    (f := fun i t ↦ (Φ (γ i t), Φ (x t))) (g := fun t ↦ (Φ (x t), Φ (x t)))
    (t := {q : E' × E' | dist q.1 q.2 < δ}) (isOpen_lt continuous_dist continuous_const)
    (fun t ht ↦ ((hΦ.tendsto _).comp (hbase t ht)).prodMk_nhds
      (((hΦ.comp hxc).tendsto t).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)))
    fun t _ ↦ by simpa using hδ
  filter_upwards [hγ, hW, hclose] with i hi hiW hiδ
  refine ⟨hi, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [← hi.2.apply_fract t]
    exact hiW _ (unitInterval.fract_mem t)
  · rw [← hi.2.apply_fract t, ← hxp.apply_fract t]
    exact hiδ _ (unitInterval.fract_mem t)

/-! ### Cylinders between nearby loops -/

/-- Along loops converging in $`C^1` to {lean}`x`, there are a smooth map $`\Phi` into a Euclidean
space and a map $`R` back, smooth on an open set $`V` containing $`\Phi \circ x`, such that
eventually the loops $`\gamma i` are $`C^2`, the straight cylinders from $`\Phi \circ \gamma i` to
$`\Phi \circ x` lie in $`V`, and, retracted by $`R`, they are cylinders from $`\gamma i` to
{lean}`x`. -/
private theorem exists_eventually_isLoopCylinder_comp_segmentPoint {ι : Type*} {l : Filter ι}
    {γ : ι → ℝ → M} {x : ℝ → M} (hx : ContMDiff 𝓘(ℝ) I 2 x) (hxp : Periodic x 1)
    (hγ : ∀ᶠ i in l, ContMDiff 𝓘(ℝ) I 2 (γ i) ∧ Periodic (γ i) 1)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ι × ℝ ↦
      (⟨γ p.1 p.2, Manifold.curveVelocity I (γ p.1) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩)) :
    ∃ (n : ℕ) (Φ : M → EuclideanSpace ℝ (Fin n)) (R : EuclideanSpace ℝ (Fin n) → M)
      (V : Set (EuclideanSpace ℝ (Fin n))), ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Φ ∧
      IsOpen V ∧ ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ R V ∧ (∀ t, Φ (x t) ∈ V) ∧
      ∀ᶠ i in l, (ContMDiff 𝓘(ℝ) I 2 (γ i) ∧ ∀ z, segmentPoint Φ (γ i) x z ∈ V) ∧
        IsLoopCylinder I (R ∘ segmentPoint Φ (γ i) x) (γ i) x := by
  -- A Euclidean retraction near the image `K` of `x`.
  have hKc : IsCompact (x '' Icc 0 1) := isCompact_Icc.image hx.continuous
  have hxK (t : ℝ) : x t ∈ x '' Icc 0 1 := ⟨_, unitInterval.fract_mem t, hxp.apply_fract t⟩
  obtain ⟨W, hWo, hKW, n, Φ, hΦ, V, hVo, hΦV, R, hR, -, hRΦ⟩ :=
    hKc.exists_euclidean_retraction (I := I) ⟨_, hxK 0⟩
  obtain ⟨δ, hδ, hδV⟩ := (hKc.image hΦ.continuous).exists_thickening_subset_open hVo
    ((image_mono hKW).trans hΦV)
  -- Eventually the loops lie in `W`, where `R ∘ Φ` is the identity, and their images under `Φ`
  -- are `δ`-close to that of `x`, so the straight cylinders between them lie in `V`.
  have hgood := eventually_forall_mem_and_dist_lt hx.continuous hxp hγ hlim hWo
    (fun t ↦ hKW (hxK t)) hΦ.continuous hδ
  refine ⟨n, Φ, R, V, hΦ, hVo, hR, fun t ↦ hΦV ⟨_, hKW (hxK t), rfl⟩,
    hgood.mono fun i hi ↦ ?_⟩
  have hsegV (z : ℝ × ℝ) : segmentPoint Φ (γ i) x z ∈ V := by
    refine hδV (ball_subset_thickening (mem_image_of_mem Φ (hxK z.2)) δ ?_)
    refine ((dist_lineMap_right _ _ _).trans_le (mul_le_of_le_one_left dist_nonneg ?_)).trans_lt
      (hi.2.2 z.2)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (smoothTransition.le_one _))]
    linarith [smoothTransition.nonneg z.1]
  exact ⟨⟨hi.1.1, hsegV⟩, isLoopCylinder_segmentPoint (hΦ.of_le (by simp)) (hR.of_le (by simp))
    hRΦ hi.1.1 hi.1.2 hx hxp hi.2.1 (fun t ↦ hKW (hxK t)) hsegV⟩

/-- *Loops converging in $`C^1` are eventually joined to their limit by cylinders.* Let {lean}`M` be
a Hausdorff boundaryless manifold modelled on a finite-dimensional space, and let the $`C^2`,
$`1`-periodic loops $`\gamma i` converge in $`C^1` to the $`C^2`, $`1`-periodic loop {lean}`x`: for
every $`t_0 \in [0, 1]`, the point $`\gamma i t` with its velocity tends to $`x t_0` with its
velocity in the tangent bundle as $`i` tends along {lean}`l` and $`t` tends to $`t_0` within
$`[0, 1]`. Then there are maps $`w(i)` which are eventually cylinders from $`\gamma i` to {lean}`x`.
-/
theorem exists_isLoopCylinder_of_tendsto {ι : Type*} {l : Filter ι} {γ : ι → ℝ → M}
    {x : ℝ → M} (hx : ContMDiff 𝓘(ℝ) I 2 x) (hxp : Periodic x 1)
    (hγ : ∀ᶠ i in l, ContMDiff 𝓘(ℝ) I 2 (γ i) ∧ Periodic (γ i) 1)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ι × ℝ ↦
      (⟨γ p.1 p.2, Manifold.curveVelocity I (γ p.1) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩)) :
    ∃ w : ι → ℝ × ℝ → M, ∀ᶠ i in l, IsLoopCylinder I (w i) (γ i) x := by
  obtain ⟨n, Φ, R, V, -, -, -, -, h⟩ :=
    exists_eventually_isLoopCylinder_comp_segmentPoint hx hxp hγ hlim
  exact ⟨fun i ↦ R ∘ segmentPoint Φ (γ i) x, h.mono fun _ hi ↦ hi.2⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- *Straight cylinders between loops converging in $`C^1` have vanishing area.* Let {lean}`M` be a
manifold, {lean}`φ` a continuous two-form on {lean}`M`, $`\Phi : M \to E'` a $`C^1` map into a
normed space and $`R : E' \to M` a map which is $`C^1` on an open set {lean}`V` containing
$`\Phi \circ x`, and let the $`C^1` loops $`\gamma i` converge in $`C^1` to the $`C^1` loop
{lean}`x`: for every $`t_0 \in [0, 1]`, the point $`\gamma i t` with its velocity tends to $`x t_0`
with its velocity in the tangent bundle as $`i` tends along a countably generated filter {lean}`l`
and $`t` tends to $`t_0` within $`[0, 1]`. If eventually the straight cylinders
$`(s, t) \mapsto \Phi(\gamma(i, t)) + p(s) (\Phi(x(t)) - \Phi(\gamma(i, t)))` from
$`\Phi \circ \gamma i` to $`\Phi \circ x`, with the profile
{forward_lean}`p = Real.smoothTransition`, lie in {lean}`V`, then the integrals of {lean}`φ` over
their images under {lean}`R` on the unit square tend to $`0`. -/
theorem tendsto_rectangleIntegral_comp_lineMap [IsManifold I 1 M] {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {Φ : M → E'} {R : E' → M}
    {V : Set E'} (hΦ : ContMDiff I 𝓘(ℝ, E') 1 Φ) (hR : ContMDiffOn 𝓘(ℝ, E') I 1 R V)
    (hVo : IsOpen V) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {γ : ι → ℝ → M}
    {x : ℝ → M} (hx : ContMDiff 𝓘(ℝ) I 1 x) (hΦV : ∀ t, Φ (x t) ∈ V)
    (hγ : ∀ᶠ i in l, ContMDiff 𝓘(ℝ) I 1 (γ i) ∧
      ∀ z : ℝ × ℝ, AffineMap.lineMap (Φ (γ i z.2)) (Φ (x z.2)) (smoothTransition z.1) ∈ V)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ι × ℝ ↦
      (⟨γ p.1 p.2, Manifold.curveVelocity I (γ p.1) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩)) :
    Tendsto (fun i ↦ rectangleIntegral φ
      (fun z ↦ R (AffineMap.lineMap (Φ (γ i z.2)) (Φ (x z.2)) (smoothTransition z.1)))
      (0, 0) (1, 1)) l (𝓝 0) := by
  -- The cylinders are the retracted straight cylinders `R ∘ segmentPoint Φ (γ i) x`.
  have hseg : ∀ᶠ i in l, ContMDiff 𝓘(ℝ) I 1 (γ i) ∧ ∀ z, segmentPoint Φ (γ i) x z ∈ V :=
    hγ.mono fun i hi ↦ ⟨hi.1, fun z ↦ by
      rw [segmentPoint_apply]
      exact hi.2 z⟩
  -- The integrands of the areas tend to `0` jointly on the square.
  have hI : [[(0 : ℝ), 1]] = Icc 0 1 := uIcc_of_le zero_le_one
  have h := tendsto_intervalIntegral_intervalIntegral_of_tendsto_prod (l := l) (a := 0) (b := 1)
    (c := 0) (d := 1) (g := fun _ ↦ (0 : F))
    (G := fun i z ↦ mpullback 𝓘(ℝ, ℝ × ℝ) I (R ∘ segmentPoint Φ (γ i) x) φ z ![(1, 0), (0, 1)])
    (hseg.mono fun i hi ↦ hφ.continuous_mpullback_apply
      (contMDiff_comp_segmentPoint (n := 1) hΦ hR hi.1 hx hi.2) ![(1, 0), (0, 1)])
    fun z hz ↦ by
      rw [hI] at hz ⊢
      obtain ⟨s₀, t₀⟩ := z
      rw [nhdsWithin_prod_eq]
      refine (tendsto_apply_segmentPoint hφ hΦ hR hVo hx (hΦV t₀) (hlim t₀ hz.2)).congr' ?_
      filter_upwards [prod_mem_prod hseg univ_mem] with q hq
      exact (mpullback_comp_segmentPoint_apply hΦ hq.1.1 hx q.2
        ((hR.contMDiffAt (hVo.mem_nhds (hq.1.2 q.2))).mdifferentiableAt (by simp))).symm
  simp only [intervalIntegral.integral_zero] at h
  exact h.congr fun i ↦ by rw [rectangleIntegral_def, comp_segmentPoint]

/-- *Loops converging in $`C^1` are joined to their limit by cylinders of vanishing area.* Let
{lean}`M` be a Hausdorff boundaryless manifold modelled on a finite-dimensional space, {lean}`φ` a
continuous two-form, and let the $`C^2`, $`1`-periodic loops $`\gamma i` converge in $`C^1` to the
$`C^2`, $`1`-periodic loop {lean}`x`: for every $`t_0 \in [0, 1]`, the point $`\gamma i t` with its
velocity tends to $`x t_0` with its velocity in the tangent bundle as $`i` tends along a countably
generated filter {lean}`l` and $`t` tends to $`t_0` within $`[0, 1]`. Then there are maps $`w(i)`
which are eventually cylinders from $`\gamma i` to {lean}`x`, and whose integrals of {lean}`φ` tend
to $`0`. -/
theorem exists_isLoopCylinder_tendsto_rectangleIntegral {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {γ : ι → ℝ → M} {x : ℝ → M} (hx : ContMDiff 𝓘(ℝ) I 2 x) (hxp : Periodic x 1)
    (hγ : ∀ᶠ i in l, ContMDiff 𝓘(ℝ) I 2 (γ i) ∧ Periodic (γ i) 1)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ι × ℝ ↦
      (⟨γ p.1 p.2, Manifold.curveVelocity I (γ p.1) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩)) :
    ∃ w : ι → ℝ × ℝ → M, (∀ᶠ i in l, IsLoopCylinder I (w i) (γ i) x) ∧
      Tendsto (fun i ↦ rectangleIntegral φ (w i) (0, 0) (1, 1)) l (𝓝 0) := by
  obtain ⟨n, Φ, R, V, hΦ, hVo, hR, hΦV, hgood⟩ :=
    exists_eventually_isLoopCylinder_comp_segmentPoint hx hxp hγ hlim
  exact ⟨fun i ↦ R ∘ segmentPoint Φ (γ i) x, hgood.mono fun _ hi ↦ hi.2,
    tendsto_rectangleIntegral_comp_lineMap hφ (hΦ.of_le (by simp)) (hR.of_le (by simp)) hVo
      (hx.of_le one_le_two) hΦV (hgood.mono fun _ hi ↦ ⟨hi.1.1.of_le one_le_two, hi.1.2⟩) hlim⟩

/-- *A $`C^1` limit of contractible loops is contractible.* Under the hypotheses of
{name}`TauCeti.exists_isLoopCylinder_of_tendsto`, along a nontrivial filter, if the loops
$`\gamma i` eventually have caps, then so does their limit {lean}`x`. -/
theorem exists_isCap_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {γ : ι → ℝ → M} {x : ℝ → M} (hx : ContMDiff 𝓘(ℝ) I 2 x) (hxp : Periodic x 1)
    (hγ : ∀ᶠ i in l, ContMDiff 𝓘(ℝ) I 2 (γ i) ∧ Periodic (γ i) 1)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ι × ℝ ↦
      (⟨γ p.1 p.2, Manifold.curveVelocity I (γ p.1) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩))
    (hcap : ∀ᶠ i in l, ∃ u, IsCap I u (γ i)) : ∃ u, IsCap I u x := by
  obtain ⟨w, hw⟩ := exists_isLoopCylinder_of_tendsto hx hxp hγ hlim
  obtain ⟨i, hwi, u, hu⟩ := (hw.and hcap).exists
  obtain ⟨y, hu⟩ := isCap_iff.1 hu
  exact ⟨_, (hwi.symm.trans hu).isCap⟩

section WeaklyExact

variable {φ : RoughForm I M F 2}

/-- *Cap areas of loops converging in $`C^1`.* Let {lean}`φ` be a continuous weakly exact two-form
on a Hausdorff boundaryless manifold modelled on a finite-dimensional space. If the $`C^2`,
$`1`-periodic loops $`\gamma i` converge in $`C^1` to a loop {lean}`x` with a cap, then their cap
areas tend to the cap area of {lean}`x`. -/
theorem IsWeaklyExact.tendsto_capArea_of_isCap (hφ : IsSmoothForm I 0 φ) (hw : IsWeaklyExact φ)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {γ : ι → ℝ → M} {x : ℝ → M}
    {v : ℝ × ℝ → M} (hv : IsCap I v x)
    (hγ : ∀ᶠ i in l, ContMDiff 𝓘(ℝ) I 2 (γ i) ∧ Periodic (γ i) 1)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ι × ℝ ↦
      (⟨γ p.1 p.2, Manifold.curveVelocity I (γ p.1) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩)) :
    Tendsto (fun i ↦ capArea φ (γ i)) l (𝓝 (capArea φ x)) := by
  obtain ⟨y, hv'⟩ := isCap_iff.1 hv
  obtain ⟨w, hwc, hwt⟩ := exists_isLoopCylinder_tendsto_rectangleIntegral hφ hv'.contMDiff_left
    hv'.periodic_left hγ hlim
  have h := hwt.add_const (capArea φ x)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hwc] with i hi
  exact (hw.capArea_eq_rectangleIntegral_add hφ hi hv'.isCap).symm

/-- *Actions of loops converging in $`C^1`.* Let {lean}`φ` be a continuous weakly exact two-form on
a Hausdorff boundaryless manifold modelled on a finite-dimensional space, and {lean}`Ham` a
continuous time-dependent Hamiltonian. If the $`C^2`, $`1`-periodic loops $`\gamma i` converge in
$`C^1` to a loop {lean}`x` with a cap, then their actions
$`A_{\operatorname{Ham}}(\gamma(i)) = \operatorname{capArea}(\varphi, \gamma(i)) - \int_0^1 \operatorname{Ham}(t, \gamma(i, t))\, dt`
tend to the action of {lean}`x`. -/
theorem IsWeaklyExact.tendsto_contractibleLoopAction_of_isCap {φ : RoughForm I M ℝ 2}
    (hφ : IsSmoothForm I 0 φ) (hw : IsWeaklyExact φ) {Ham : ℝ → M → ℝ}
    (hHam : Continuous (uncurry Ham)) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {γ : ι → ℝ → M} {x : ℝ → M} {v : ℝ × ℝ → M} (hv : IsCap I v x)
    (hγ : ∀ᶠ i in l, ContMDiff 𝓘(ℝ) I 2 (γ i) ∧ Periodic (γ i) 1)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ι × ℝ ↦
      (⟨γ p.1 p.2, Manifold.curveVelocity I (γ p.1) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩)) :
    Tendsto (fun i ↦ contractibleLoopAction φ Ham (γ i)) l
      (𝓝 (contractibleLoopAction φ Ham x)) := by
  simp only [contractibleLoopAction_def]
  refine (hw.tendsto_capArea_of_isCap hφ hv hγ hlim).sub ?_
  -- The Hamiltonian terms converge with the points.
  rw [← uIcc_of_le zero_le_one] at hlim
  exact tendsto_intervalIntegral_comp_of_tendsto_prod hHam
    (hγ.mono fun _ hi ↦ hi.1.continuous.continuousOn) fun t ht ↦
      ((FiberBundle.continuous_proj E (TangentSpace I)).tendsto _).comp (hlim t ht)

end WeaklyExact

end TauCeti
