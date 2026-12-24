/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Map
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Operator
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Symplectic.JHolomorphic.Naturality
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import scripts.DocRoles

set_option doc.verso true

/-!
# The normal Cauchy–Riemann operator under reparametrization of the curve

Let $`f : M \to X` be a pseudoholomorphic embedding of a manifold with almost complex structure $`j`
into $`(X, J)`, let $`\varphi : M' \to M` be pseudoholomorphic for an almost complex structure $`j'`
on $`M'`, and suppose that $`g = f \circ \varphi` is again an embedding, for instance when
$`\varphi` is a biholomorphism, or the restriction of a holomorphic covering map to a sheet. Since
$`dg = df \circ d\varphi`, every tangent vector of $`g` is a tangent vector of $`f`, so the identity
of $`X` descends to the normal maps
$`N_y : T_{g(y)} X / \operatorname{range}(dg_y) \to T_{f(\varphi(y))} X / \operatorname{range}(df_{\varphi(y)})`
({name}`TauCeti.SmoothEmbedding.normalMap`, for the square $`id \circ g = f \circ \varphi`). This
file shows that they intertwine the normal Cauchy–Riemann operators of $`g` and of $`f`
({name}`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`): if a normal section $`\nu'` of $`g`
and a normal section $`\nu` of $`f` correspond, $`N_y(\nu'(y)) = \nu(\varphi(y))` near $`x`, then

$`N_x(D_N^g \nu'(x, w)) = D_N^f \nu(\varphi(x), d\varphi_x w)`.

So the normal operator of a reparametrized curve is the normal operator of the curve, pulled back
along the reparametrization.

* $`N_x` intertwines the normal complex structures $`J_N [w] = [J w]` of $`g` and of $`f`
  ({name}`TauCeti.SmoothEmbedding.normalMap_normalComplexStructureAt`).
* $`N_y` is injective, the two source manifolds having the same model space
  ({name}`TauCeti.SmoothEmbedding.normalMap_injective_of_comp`).
* The chart linearizations correspond
  ({forward}`TauCeti.SmoothEmbedding.normalMap_normalClass_normalChartLinearization_of_comp_right`).
  In the charts at $`x`, $`\varphi x` and $`g(x) = f(\varphi(x))`, the coordinate expression of $`g`
  is $`u \circ \psi`, where $`u` and $`\psi` are those of $`f` and $`\varphi`. The chart lift $`\xi`
  of $`\nu` composed with $`\psi` lifts $`\nu'` near the chart centre, so the normal class of the
  linearization of $`g` may be computed in its direction
  ({name}`TauCeti.SmoothEmbedding.normalClass_cauchyRiemannLinearization_eq_of_lift`). Since
  $`d\psi` intertwines the source structures at the chart centre, the linearization of
  $`u \circ \psi` on $`\xi \circ \psi` is the linearization of $`u` on $`\xi` composed with $`d\psi`
  ({name}`TauCeti.cauchyRiemannLinearization_comp_right`; its normal form for parametrized curves in
  coordinates is
  {name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Naturality")}`TauCeti.normalCauchyRiemannLinearization_comp_right`).
* Together these give the statement on the complex normal bundles
  ({forward}`TauCeti.SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_right`).

No integrability of $`j`, $`j'` or $`J` is assumed.

## Main results

* {forward}`TauCeti.SmoothEmbedding.normalMap_normalClass_normalChartLinearization_of_comp_right`:
  naturality of the chart linearizations under reparametrization.
* {forward}`TauCeti.SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_right`:
  naturality of the normal Cauchy–Riemann operator under reparametrization.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 3.1 (the linearized operator, its normal part and reparametrizations).
* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818–893 (the normal operator of an embedded curve).
* The proof follows the structure of the target-side naturality argument of
  https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/16059 (lift the section through
  charts, apply naturality of the coordinate linearization, then compare complex structures).
-/

public section

noncomputable section

open Bundle Set Module Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothEmbedding

variable {E V P H H₀ H' M M' X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace H₀] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I₀ : ModelWithCorners ℝ E H₀} {I' : ModelWithCorners ℝ V H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H₀ M'] [IsManifold I₀ ∞ M']
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {n n' : ℕ∞ω} {f : SmoothEmbedding I I' n M X} {g : SmoothEmbedding I₀ I' n' M' X} {φ : M' → M}
  {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure I₀ M'}
  {J : SmoothAlmostComplexStructure I' X}

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  [I.Boundaryless] [I₀.Boundaryless] [I'.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]

omit [IsManifold I ∞ M] [IsManifold I₀ ∞ M'] [I.Boundaryless] [I₀.Boundaryless] [I'.Boundaryless]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)] in
/-- Near the chart centre, the chart lift of a normal section {lean}`ν` of {lean}`f` at {lean}`φ x`,
composed with the coordinate expression of {lean}`φ`, is a vector field along the coordinate
expression of {lean}`g` that lifts any normal section {lean}`ν'` of {lean}`g` corresponding to
{lean}`ν` under the normal maps. -/
private theorem eventually_normalClass_trivializationAt_symm_normalChartLift_comp (hn : n ≠ 0)
    (hn' : n' ≠ 0) (h : f ∘ φ = g) {x : M'} (hφc : ContinuousAt φ x)
    (ν : Π x, f.isImmersion.NormalSpace x hn) {ν' : Π x, g.isImmersion.NormalSpace x hn'}
    (hrel : ∀ᶠ y in 𝓝 x,
      g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm) (ν' y) = ν (φ y)) :
    ∀ᶠ z in 𝓝 (extChartAt I₀ x x),
      g.isImmersion.normalClass ((extChartAt I₀ x).symm z) hn'
        ((trivializationAt V (TangentSpace I') (g x)).symm (g ((extChartAt I₀ x).symm z))
          (f.normalChartLift hn ν (φ x) (writtenInExtChartAt I₀ I x φ z))) =
        ν' ((extChartAt I₀ x).symm z) := by
  have hsrc : φ ⁻¹' (extChartAt I (φ x)).source ∈ 𝓝 x :=
    hφc.preimage_mem_nhds (extChartAt_source_mem_nhds (φ x))
  have hsrc' : (f ∘ φ) ⁻¹' (chartAt H' (f (φ x))).source ∈ 𝓝 x :=
    (f.contMDiff.continuous.continuousAt.comp hφc).preimage_mem_nhds
      (chart_source_mem_nhds H' (f (φ x)))
  filter_upwards [extChartAt_preimage_mem_nhds hsrc, extChartAt_preimage_mem_nhds hsrc',
    extChartAt_preimage_mem_nhds hrel] with z hzs hzf hzr
  set y := (extChartAt I₀ x).symm z
  -- The coordinate expression of `φ` at `z` is the chart image of `φ y`.
  have hψz : writtenInExtChartAt I₀ I x φ z = extChartAt I (φ x) (φ y) := rfl
  have hy : (extChartAt I (φ x)).symm (extChartAt I (φ x) (φ y)) = φ y :=
    (extChartAt I (φ x)).left_inv hzs
  have hfy : f ((extChartAt I (φ x)).symm (writtenInExtChartAt I₀ I x φ z)) ∈
      (chartAt H' (f (φ x))).source := by
    rw [hψz, hy]
    exact hzf
  have hlift := f.normalClass_trivializationAt_symm_normalChartLift ν hfy
  rw [hψz, hy] at hlift
  apply g.normalMap_injective_of_comp f hn' hn h
  rw [hzr, ← hlift, normalMap_normalClass, mfderiv_id]
  -- The two sides differ only by reading `g x` and `g y` as `f (φ x)` and `f (φ y)`.
  rw [← h, Function.comp_apply, Function.comp_apply]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] [I'.Boundaryless]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)] in
/-- At the chart centre, the Cauchy–Riemann linearization of the coordinate expression of
$`g = f \circ \varphi`, in the direction of the chart lift of a normal section {lean}`ν` of
{lean}`f` at {lean}`φ x` composed with the coordinate expression of {lean}`φ`, is the chart
linearization of {lean}`f` at {lean}`φ x` composed with $`d\varphi_x`. -/
private theorem cauchyRiemannLinearization_normalChartLift_comp (hn : n ≠ 0) (h : f ∘ φ = g)
    (h2 : 2 ≤ n) {x : M'} (hφ : IsPseudoholomorphicAt j' j φ x)
    {ν : Π x, f.isImmersion.NormalSpace x hn}
    (hξ : DifferentiableAt ℝ (f.normalChartLift hn ν (φ x)) (extChartAt I (φ x) (φ x)))
    (w : E) :
    cauchyRiemannLinearization (j'.inChart x (extChartAt I₀ x x)) (J.inChart (g x))
        (writtenInExtChartAt I₀ I' x g)
        (f.normalChartLift hn ν (φ x) ∘ writtenInExtChartAt I₀ I x φ) (extChartAt I₀ x x) w =
      f.normalChartLinearization hn j J ν (φ x) (mfderiv I₀ I φ x w) := by
  have hψc : writtenInExtChartAt I₀ I x φ (extChartAt I₀ x x) = extChartAt I (φ x) (φ x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  -- Near the chart centre the coordinate expression of `g` is that of `f` composed with that of
  -- `φ`.
  have hcomp : writtenInExtChartAt I₀ I' x g =ᶠ[𝓝 (extChartAt I₀ x x)]
      writtenInExtChartAt I I' (φ x) f ∘ writtenInExtChartAt I₀ I x φ := by
    rw [← h]
    exact hφ.continuousAt.writtenInExtChartAt_comp (I := I₀) (I' := I) (I'' := I') (g := f)
  have hJ : J.inChart (g x) = J.inChart (f (φ x)) := by rw [← h, Function.comp_apply]
  have hg : cauchyRiemannLinearization (j'.inChart x (extChartAt I₀ x x)) (J.inChart (g x))
        (writtenInExtChartAt I₀ I' x g)
        (f.normalChartLift hn ν (φ x) ∘ writtenInExtChartAt I₀ I x φ) (extChartAt I₀ x x) =
      cauchyRiemannLinearization (j'.inChart x (extChartAt I₀ x x)) (J.inChart (f (φ x)))
        (writtenInExtChartAt I I' (φ x) f ∘ writtenInExtChartAt I₀ I x φ)
        (f.normalChartLift hn ν (φ x) ∘ writtenInExtChartAt I₀ I x φ) (extChartAt I₀ x x) := by
    ext v
    simp only [cauchyRiemannLinearization_apply, hcomp.fderiv_eq, hcomp.eq_of_nhds, hJ]
  have hu : DifferentiableAt ℝ (writtenInExtChartAt I I' (φ x) f)
      (writtenInExtChartAt I₀ I x φ (extChartAt I₀ x x)) := by
    rw [hψc]
    exact (((f.contMDiff (φ x)).of_le h2).contDiffAt_writtenInExtChartAt).differentiableAt
      (by simp)
  -- `dψ` intertwines the source structures read in the charts at `x` and at `φ x`.
  have hj : (fderiv ℝ (writtenInExtChartAt I₀ I x φ) (extChartAt I₀ x x)).comp
        (j'.inChart x (extChartAt I₀ x x)) =
      (j.inChart (φ x) (writtenInExtChartAt I₀ I x φ (extChartAt I₀ x x))).comp
        (fderiv ℝ (writtenInExtChartAt I₀ I x φ) (extChartAt I₀ x x)) :=
    ContinuousLinearMap.ext fun v ↦ fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero
      hφ.cauchyRiemannOperator_writtenInExtChartAt_eq_zero v
  rw [hg, cauchyRiemannLinearization_comp_right _ _ _ _ _ _ _ hu (hψc ▸ hξ)
      hφ.mdifferentiableAt.differentiableAt_writtenInExtChartAt hj,
    ContinuousLinearMap.comp_apply, hψc, hφ.mdifferentiableAt.fderiv_writtenInExtChartAt,
    normalChartLinearization_def]
  -- The two sides differ only in the model spaces read as tangent spaces.
  rfl

/-- *Naturality of the chart linearizations under reparametrization.* Let {lean}`f` be a $`C^2`
embedding pseudoholomorphic near {lean}`φ x`, {lean}`φ` pseudoholomorphic near {lean}`x`, and
$`g = f \circ \varphi` a $`C^2` embedding. If normal sections {lean}`ν` of {lean}`f` and {lean}`ν'`
of {lean}`g`, differentiable at {lean}`φ x` and at {lean}`x`, correspond near {lean}`x` under the
normal maps $`N` from {lean}`g` to {lean}`f`, then $`N` sends the normal class of the chart
linearization of {lean}`g` at {lean}`x` in the direction {lean}`w` to the normal class of the chart
linearization of {lean}`f` at {lean}`φ x` in the direction $`d\varphi_x w`. -/
theorem normalMap_normalClass_normalChartLinearization_of_comp_right (hn : n ≠ 0)
    (hn' : n' ≠ 0) (h : f ∘ φ = g) (h2 : 2 ≤ n) (h2' : 2 ≤ n')
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) {x : M'}
    (hf : ∀ᶠ y in 𝓝 (φ x), IsPseudoholomorphicAt j J f y)
    (hφ : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j' j φ y)
    {ν : Π x, f.isImmersion.NormalSpace x hn} {ν' : Π x, g.isImmersion.NormalSpace x hn'}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, P)) (fun y ↦ TotalSpace.mk' P y (ν y)) (φ x))
    (hν' : letI := g.normalSpaceFiberBundle hn' hdim
      MDifferentiableAt I₀ (I₀.prod 𝓘(ℝ, P)) (fun y ↦ TotalSpace.mk' P y (ν' y)) x)
    (hrel : ∀ᶠ y in 𝓝 x,
      g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm) (ν' y) = ν (φ y))
    (w : TangentSpace I₀ x) :
    g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm)
        (g.isImmersion.normalClass x hn' (g.normalChartLinearization hn' j' J ν' x w)) =
      f.isImmersion.normalClass (φ x) hn
        (f.normalChartLinearization hn j J ν (φ x) (mfderiv I₀ I φ x w)) := by
  have hξ := differentiableAt_normalChartLift h2 hdim hν
  have hψ : DifferentiableAt ℝ (writtenInExtChartAt I₀ I x φ) (extChartAt I₀ x x) :=
    hφ.self_of_nhds.mdifferentiableAt.differentiableAt_writtenInExtChartAt
  have hψc : writtenInExtChartAt I₀ I x φ (extChartAt I₀ x x) = extChartAt I (φ x) (φ x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  -- The chart lift of `ν` composed with the coordinate expression of `φ` is differentiable at the
  -- chart centre.
  have hξ' : DifferentiableAt ℝ (f.normalChartLift hn ν (φ x) ∘ writtenInExtChartAt I₀ I x φ)
      (extChartAt I₀ x x) := (hψc ▸ hξ).comp _ hψ
  have hg : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j' J g y := by
    filter_upwards [hφ, hφ.self_of_nhds.continuousAt.eventually hf] with y hy hfy
    rw [← h]
    exact hfy.comp hy
  rw [← normalClass_cauchyRiemannLinearization_eq_of_lift h2' hdim hg hν' hξ'
      (eventually_normalClass_trivializationAt_symm_normalChartLift_comp hn hn' h
        hφ.self_of_nhds.continuousAt ν hrel) w,
    cauchyRiemannLinearization_normalChartLift_comp hn h h2 hφ.self_of_nhds hξ w]
  refine (normalMap_normalClass g f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm) _).trans ?_
  rw [mfderiv_id]
  -- `tangentSpaceCast` identifies `T_{g x} X` with `T_{f (φ x)} X` as the identity.
  rfl

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]

/-- *Naturality of the normal Cauchy–Riemann operator under reparametrization.* Let {lean}`f` be a
$`C^2` embedding with {lean}`J`-invariant tangent spaces, pseudoholomorphic near {lean}`φ x`, let
{lean}`φ` be pseudoholomorphic near {lean}`x`, and let $`g = f \circ \varphi` be a $`C^2` embedding
with {lean}`J`-invariant tangent spaces. Let {lean}`ν` and {lean}`ν'` be sections of the complex
normal bundles of {lean}`f` and of {lean}`g`, differentiable at {lean}`φ x` and at {lean}`x`, which
correspond near {lean}`x` under the normal maps $`N` from {lean}`g` to {lean}`f`. Then $`N` sends
the normal Cauchy–Riemann operator of {lean}`g` at {lean}`x` on {lean}`ν'`, in the direction
{lean}`w`, to the normal Cauchy–Riemann operator of {lean}`f` at {lean}`φ x` on {lean}`ν`, in the
direction $`d\varphi_x w`. The complex normal fibres are read as the real normal spaces through
{name (full := TauCeti.Bundle.ContinuousComplexStructure.fiberEquiv)}`fiberEquiv`. -/
theorem normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_right (hn : n ≠ 0)
    (hn' : n' ≠ 0) (h : f ∘ φ = g) (h2 : 2 ≤ n) (h2' : 2 ≤ n')
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) {x : M'}
    (hf : ∀ᶠ y in 𝓝 (φ x), IsPseudoholomorphicAt j J f y)
    (hφ : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j' j φ y)
    (hJf : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    (hJg : ∀ x, MapsTo (J (g x)) (g.isImmersion.tangentRange x hn')
      (g.isImmersion.tangentRange x hn'))
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (f.normalComplexStructure hn J hdim hJf).Fiber x}
    {ν' : letI := g.normalSpaceFiberBundle hn' hdim
      letI := g.normalSpaceVectorBundle hn' hdim
      Π x, (g.normalComplexStructure hn' J hdim hJg).Fiber x}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν y)) (φ x))
    (hν' : letI := g.normalSpaceFiberBundle hn' hdim
      letI := g.normalSpaceVectorBundle hn' hdim
      MDifferentiableAt I₀ (I₀.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν' y)) x)
    (hrel : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := g.normalSpaceFiberBundle hn' hdim
      letI := g.normalSpaceVectorBundle hn' hdim
      ∀ᶠ y in 𝓝 x, g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm)
          ((g.normalComplexStructure hn' J hdim hJg).fiberEquiv y (ν' y)) =
        (f.normalComplexStructure hn J hdim hJf).fiberEquiv (φ y) (ν (φ y)))
    (w : TangentSpace I₀ x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim
    letI := g.normalSpaceVectorBundle hn' hdim
    g.normalMap f (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm)
        ((g.normalComplexStructure hn' J hdim hJg).fiberEquiv x
          (g.normalCauchyRiemannOperator P hn' j' J hdim hJg ν' x w)) =
      (f.normalComplexStructure hn J hdim hJf).fiberEquiv (φ x)
        (f.normalCauchyRiemannOperator P hn j J hdim hJf ν (φ x) (mfderiv I₀ I φ x w)) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim
  let := g.normalSpaceVectorBundle hn' hdim
  -- `ν` and `ν'`, read in the real normal bundles, are differentiable at `φ x` and at `x`.
  have hJNf := ((f.contMDiff_normalComplexStructure (m := 1) hn J
    (by rw [one_add_one_eq_two]; exact h2) hdim hJf) (φ x)).mdifferentiableAt one_ne_zero
  have hJNg := ((g.contMDiff_normalComplexStructure (m := 1) hn' J
    (by rw [one_add_one_eq_two]; exact h2') hdim hJg) x).mdifferentiableAt one_ne_zero
  have hνr := (f.normalComplexStructure hn J hdim hJf).mdifferentiableAt_section_fiberEquiv G
    hJNf hν
  have hνr' := (g.normalComplexStructure hn' J hdim hJg).mdifferentiableAt_section_fiberEquiv G
    hJNg hν'
  rw [fiberEquiv_normalCauchyRiemannOperator_apply, fiberEquiv_normalCauchyRiemannOperator_apply,
    map_smul, normalMap_normalComplexStructureAt (u := φ) (v := _root_.id) hn' hn (.of_eq h.symm)
      (isPseudoholomorphicAt_id J _) (hJg x) (hJf (φ x)),
    normalMap_normalClass_normalChartLinearization_of_comp_right hn hn' h h2 h2' hdim hf hφ hνr
      hνr' hrel w]

end TauCeti.SmoothEmbedding
