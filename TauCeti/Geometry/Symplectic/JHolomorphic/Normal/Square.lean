/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Map
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Operator
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Symplectic.JHolomorphic.Naturality
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import scripts.DocRoles

set_option doc.verso true

/-!
# The normal Cauchy–Riemann operator under a commuting square of pseudoholomorphic maps

Let $`f : M \to X` and $`g : M' \to X'` be pseudoholomorphic embeddings, and let
$`\varphi : M' \to M` and $`v : X' \to X` be pseudoholomorphic maps with
$`v \circ g = f \circ \varphi`. The differential of $`v` descends to the normal maps
$`N_y : T_{g(y)} X' / \operatorname{range}(dg_y) \to T_{f(\varphi(y))} X / \operatorname{range}(df_{\varphi(y)})`
({name}`TauCeti.SmoothEmbedding.normalMap`). This file shows that, when $`dv` is invertible along
$`g` and $`d\varphi` is onto, they intertwine the normal Cauchy–Riemann operators of $`g` and $`f`
({name}`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`):

$`N(D_N^g \nu') = (D_N^f \nu) \circ d\varphi`

at $`x`, for normal sections $`\nu` of $`f` and $`\nu'` of $`g` differentiable at $`\varphi x` and
at $`x` and related by $`N \nu' = \nu \circ \varphi` near $`x`
({forward}`TauCeti.SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_eq_comp`).

The case of interest is a covering square. Neither $`v \circ g` nor $`f \circ \varphi` needs to be
injective, so the statement applies when $`\varphi` and $`v` are coverings, such as the universal
covering $`\mathbb{C} \to \mathbb{C} / \Lambda` of a torus and the covering
$`(\mathbb{R} \times \mathbb{R}) \times M \to (\mathbb{R} / \mathbb{Z}) \times Y` of a symplectic
suspension, with $`Y` the mapping torus of a surface map: the normal operator of an embedded curve
$`f` may be computed on a lift $`g` of its parametrization to covers of its domain and of the
ambient manifold. When $`\varphi` or $`v` is the identity, $`v \circ g` or $`f \circ \varphi` is
itself an embedding, and these cases are treated, the first one without invertibility of $`dv`, in
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Normal.AmbientMap")}`TauCeti.SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_normalMap`
and
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Normal.SourceMap")}`TauCeti.SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator`.

* The chart linearizations of $`g` and $`f` correspond under $`N` and $`d\varphi`
  ({forward}`TauCeti.SmoothEmbedding.normalMap_normalClass_normalChartLinearization_of_comp_eq_comp`).
  Read in the charts at $`x`, $`\varphi x`, $`g(x)` and $`f(\varphi(x)) = v(g(x))`, the coordinate
  expressions $`G`, $`\psi`, $`\Psi` and $`F` of $`g`, $`\varphi`, $`v` and $`f` satisfy
  $`\Psi \circ G = F \circ \psi` near the chart centre. The chart lift $`\xi` of $`\nu` at
  $`\varphi x`, read through $`\psi` and pulled back by the inverse of $`d\Psi` along $`G`, is a
  lift of $`\nu'` along $`G`, since $`N` is injective near $`x`; so the normal class of the
  linearization of $`g` may be computed in its direction
  ({name}`TauCeti.SmoothEmbedding.normalClass_cauchyRiemannLinearization_eq_of_lift`). Pushed
  forward by $`d\Psi`, that direction becomes $`\xi \circ \psi`. At a solution of the Cauchy–Riemann
  equation the linearization is natural under the target map $`\Psi`
  ({name}`TauCeti.cauchyRiemannLinearization_writtenInExtChartAt_comp_of_cauchyRiemannOperator_eq_zero`)
  and under the source map $`\psi` ({name}`TauCeti.cauchyRiemannLinearization_comp_right`).
* $`N` intertwines the normal complex structures
  ({name}`TauCeti.SmoothEmbedding.normalMap_normalComplexStructureAt`), which gives the statement
  for the normal Cauchy–Riemann operators on the complex normal bundles. In particular $`D_N^g \nu'`
  vanishes at $`x` exactly when $`D_N^f \nu` vanishes at $`\varphi x`
  ({forward}`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_eq_zero_iff_of_comp_eq_comp`).

No integrability of the almost complex structures is assumed.

## Main results

* {forward}`TauCeti.SmoothEmbedding.normalMap_normalClass_normalChartLinearization_of_comp_eq_comp`:
  naturality of the chart linearizations under a commuting square.
* {forward}`TauCeti.SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_eq_comp`:
  naturality of the normal Cauchy–Riemann operator under a commuting square.
* {forward}`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_eq_zero_iff_of_comp_eq_comp`: the
  two operators vanish together.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 3.1 (the linearized operator and its independence of coordinates at a holomorphic map).
* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818–893 (the normal operator of an embedded curve).
-/

public section

noncomputable section

open Bundle Set Module Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothEmbedding

variable {E E' V V' H H₁ H' H'' M M' X X' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [TopologicalSpace H] [TopologicalSpace H₁] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I₁ : ModelWithCorners ℝ E' H₁}
  {I' : ModelWithCorners ℝ V H'} {I'' : ModelWithCorners ℝ V' H''}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H₁ M'] [IsManifold I₁ ∞ M']
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [TopologicalSpace X'] [ChartedSpace H'' X'] [IsManifold I'' ∞ X']
  {n n' : ℕ∞ω} {f : SmoothEmbedding I I' n M X} {g : SmoothEmbedding I₁ I'' n' M' X'}
  {φ : M' → M} {v : X' → X}
  {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure I₁ M'}
  {J : SmoothAlmostComplexStructure I' X} {K : SmoothAlmostComplexStructure I'' X'}

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ V']
  [I.Boundaryless] [I₁.Boundaryless] [I'.Boundaryless] [I''.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' 1 V' (fun y : X' ↦ TangentSpace I'' y)]

/-- The lift along the coordinate expression $`G` of {lean}`g` at {lean}`x` of a normal section
$`\nu'` of {lean}`g` corresponding to the normal section {lean}`ν` of {lean}`f`: the chart lift of
{lean}`ν` at {lean}`φ x`, read through the coordinate expression $`\psi` of {lean}`φ` and pulled
back by the derivative of the coordinate expression $`\Psi` of {lean}`v` along $`G`. -/
private def squareLift (f : SmoothEmbedding I I' n M X) (g : SmoothEmbedding I₁ I'' n' M' X')
    (φ : M' → M) (v : X' → X) (hn : n ≠ 0) (ν : Π y, f.isImmersion.NormalSpace y hn) (x : M')
    (z : E') : V' :=
  (fderiv ℝ (writtenInExtChartAt I'' I' (g x) v) (writtenInExtChartAt I₁ I'' x g z)).inverse
    (f.normalChartLift hn ν (φ x) (writtenInExtChartAt I₁ I x φ z))

omit [IsManifold I ∞ M] [IsManifold I₁ ∞ M'] [IsManifold I' ∞ X] [IsManifold I'' ∞ X']
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
  [I.Boundaryless] [I₁.Boundaryless] [I'.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' 1 V' (fun y : X' ↦ TangentSpace I'' y)] in
/-- At the coordinate expression $`G` of {lean}`g` at the chart centre, the coordinate expression
$`\Psi` of {lean}`v` is $`C^2`, and its derivative is invertible when $`dv` is invertible at
{lean}`g x`. -/
private theorem contDiffAt_writtenInExtChartAt_and_isInvertible_fderiv (hv : ContMDiff I'' I' 2 v)
    {x : M'} (hvx : (mfderiv I'' I' v (g x)).IsInvertible) :
    ContDiffAt ℝ 2 (writtenInExtChartAt I'' I' (g x) v)
        (writtenInExtChartAt I₁ I'' x g (extChartAt I₁ x x)) ∧
      (fderiv ℝ (writtenInExtChartAt I'' I' (g x) v)
        (writtenInExtChartAt I₁ I'' x g (extChartAt I₁ x x))).IsInvertible := by
  rw [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x),
    ((hv (g x)).mdifferentiableAt two_ne_zero).fderiv_writtenInExtChartAt]
  exact ⟨(hv (g x)).contDiffAt_writtenInExtChartAt, hvx⟩

omit [IsManifold I ∞ M] [IsManifold I₁ ∞ M'] [IsManifold I'' ∞ X'] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [I.Boundaryless] [I'.Boundaryless]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' 1 V' (fun y : X' ↦ TangentSpace I'' y)] in
/-- Near the chart centre, the coordinate expression $`\Psi` of {lean}`v` is differentiable along
the coordinate expression of {lean}`g`, and its derivative carries {name}`squareLift` to the chart
lift of {lean}`ν` at {lean}`φ x` read through the coordinate expression of {lean}`φ`: $`d\Psi` is
invertible there, as it is at the chart centre. -/
private theorem eventually_fderiv_apply_squareLift (hn : n ≠ 0) (hv : ContMDiff I'' I' 2 v)
    {x : M'} (hvx : (mfderiv I'' I' v (g x)).IsInvertible)
    (ν : Π y, f.isImmersion.NormalSpace y hn) :
    ∀ᶠ z in 𝓝 (extChartAt I₁ x x),
      DifferentiableAt ℝ (writtenInExtChartAt I'' I' (g x) v) (writtenInExtChartAt I₁ I'' x g z) ∧
        fderiv ℝ (writtenInExtChartAt I'' I' (g x) v) (writtenInExtChartAt I₁ I'' x g z)
            (squareLift f g φ v hn ν x z) =
          f.normalChartLift hn ν (φ x) (writtenInExtChartAt I₁ I x φ z) := by
  obtain ⟨hΨ, hinv⟩ := contDiffAt_writtenInExtChartAt_and_isInvertible_fderiv hv hvx
  have hdΨ := (hΨ.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hG : ContinuousAt (writtenInExtChartAt I₁ I'' x g) (extChartAt I₁ x x) :=
    ((g.contMDiff x).contDiffAt_writtenInExtChartAt).continuousAt
  filter_upwards [(hdΨ.comp hG).eventually hinv.eventually_nhds,
    hG.eventually ((hΨ.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp))]
    with z hz hzd
  exact ⟨hzd, hz.self_apply_inverse _⟩

omit [IsManifold I₁ ∞ M'] [IsManifold I'' ∞ X'] [FiniteDimensional ℝ P'] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' 1 V' (fun y : X' ↦ TangentSpace I'' y)] in
/-- The lift {name}`squareLift` is differentiable at the chart centre, when {lean}`ν` is
differentiable at {lean}`φ x`. -/
private theorem differentiableAt_squareLift (hn : n ≠ 0) (hn' : n' ≠ 0) (h2 : 2 ≤ n)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hv : ContMDiff I'' I' 2 v) {x : M'}
    (hφ : MDifferentiableAt I₁ I φ x) (hvx : (mfderiv I'' I' v (g x)).IsInvertible)
    {ν : Π y, f.isImmersion.NormalSpace y hn}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, P)) (fun y ↦ TotalSpace.mk' P y (ν y)) (φ x)) :
    DifferentiableAt ℝ (squareLift f g φ v hn ν x) (extChartAt I₁ x x) := by
  obtain ⟨hΨ, hinv⟩ := contDiffAt_writtenInExtChartAt_and_isInvertible_fderiv hv hvx
  -- The inverse of the derivative of `Ψ` along `G` is differentiable at the chart centre.
  have hdΨ := (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hG : DifferentiableAt ℝ (writtenInExtChartAt I₁ I'' x g) (extChartAt I₁ x x) :=
    ((g.contMDiff x).mdifferentiableAt hn').differentiableAt_writtenInExtChartAt
  have hinvd := (hinv.contDiffAt_map_inverse (n := 1)).differentiableAt (by norm_num)
  -- The chart lift of `ν`, read through `ψ`, is differentiable at the chart centre.
  have hξ : DifferentiableAt ℝ (f.normalChartLift hn ν (φ x))
      (writtenInExtChartAt I₁ I x φ (extChartAt I₁ x x)) := by
    rw [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)]
    exact differentiableAt_normalChartLift h2 hdim hν
  exact (hinvd.comp (extChartAt I₁ x x) (hdΨ.comp (extChartAt I₁ x x) hG)).clm_apply
    (hξ.comp (extChartAt I₁ x x) hφ.differentiableAt_writtenInExtChartAt)

omit [IsManifold I ∞ M] [IsManifold I₁ ∞ M'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [I.Boundaryless] [I'.Boundaryless]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' 1 V' (fun y : X' ↦ TangentSpace I'' y)] in
/-- Near the chart centre, $`dv` carries the tangent vector at $`g(y)`, where $`y` the image of $`z`
under {lean}`(extChartAt I₁ x).symm` is the point of {lean}`M'` with chart coordinate $`z`, with
coordinates {name}`squareLift` at $`z` in the trivialization at {lean}`g x` to the orthogonal
representative of $`\nu(\varphi(y))`. -/
private theorem eventually_mfderiv_trivializationAt_symm_squareLift (hn : n ≠ 0)
    (h : v ∘ g = f ∘ φ) (hv : ContMDiff I'' I' 2 v) {x : M'} (hφ : ContinuousAt φ x)
    (hvx : (mfderiv I'' I' v (g x)).IsInvertible) (ν : Π y, f.isImmersion.NormalSpace y hn) :
    ∀ᶠ z in 𝓝 (extChartAt I₁ x x),
      (mfderiv I'' I' v (g ((extChartAt I₁ x).symm z))
          ((trivializationAt V' (TangentSpace I'') (g x)).symm (g ((extChartAt I₁ x).symm z))
            (squareLift f g φ v hn ν x z)) : V) =
        f.normalRepresentative (φ ((extChartAt I₁ x).symm z)) hn
          (ν (φ ((extChartAt I₁ x).symm z))) := by
  have hgx : v (g x) = f (φ x) := congrFun h x
  have hsrcφ : φ ⁻¹' (extChartAt I (φ x)).source ∈ 𝓝 x :=
    hφ.preimage_mem_nhds (extChartAt_source_mem_nhds (φ x))
  have hsrcg : (g : M' → X') ⁻¹' (chartAt H'' (g x)).source ∈ 𝓝 x :=
    g.contMDiff.continuous.continuousAt.preimage_mem_nhds (chart_source_mem_nhds H'' (g x))
  have hsrcv : (v ∘ g) ⁻¹' (chartAt H' (v (g x))).source ∈ 𝓝 x :=
    (hv.continuous.comp g.contMDiff.continuous).continuousAt.preimage_mem_nhds
      (chart_source_mem_nhds H' (v (g x)))
  filter_upwards [extChartAt_preimage_mem_nhds hsrcφ, extChartAt_preimage_mem_nhds hsrcg,
    extChartAt_preimage_mem_nhds hsrcv, eventually_fderiv_apply_squareLift (φ := φ) hn hv hvx ν]
    with z hzφ hzg hzv ⟨hzd, hzΨ⟩
  set y := (extChartAt I₁ x).symm z
  have hgy : v (g y) = f (φ y) := congrFun h y
  have hgb : g y ∈ (trivializationAt V' (TangentSpace I'') (g x)).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hzg
  set w : TangentSpace I'' (g y) :=
    (trivializationAt V' (TangentSpace I'') (g x)).symm (g y) (squareLift f g φ v hn ν x z)
  -- The coordinate expression of `φ` at `z` is the chart image of `φ y`.
  have hψz : (extChartAt I (φ x)).symm (writtenInExtChartAt I₁ I x φ z) = φ y :=
    (extChartAt I (φ x)).left_inv hzφ
  -- In the trivializations at `g x` and at `v (g x) = f (φ x)`, `dv` carries `w` to the chart lift
  -- of `ν` read through `ψ`.
  have hvy : MDifferentiableAt I'' I' v (g y) := (hv (g y)).mdifferentiableAt two_ne_zero
  have hcoord := hvy.fderiv_writtenInExtChartAt_trivializationAt_snd (x₀ := g x)
    (by rw [extChartAt_source]; exact hzg) hzv hzd w
  rw [(trivializationAt V' (TangentSpace I'') (g x)).apply_mk_symm hgb] at hcoord
  -- `(g y, squareLift z).2` is `squareLift z`, and the chart image of `g y` at `g x` is the
  -- coordinate expression of `g` at `z`, both by definition.
  change fderiv ℝ (writtenInExtChartAt I'' I' (g x) v) (writtenInExtChartAt I₁ I'' x g z)
      (squareLift f g φ v hn ν x z) = _ at hcoord
  rw [hzΨ, normalChartLift_apply, hψz] at hcoord
  -- Both sides of `hcoord` are coordinates of vectors at `f (φ y)` in the trivialization at
  -- `f (φ x)`; so the representative of `ν (φ y)` is `dv w`.
  have hfb : f (φ y) ∈ (trivializationAt V (TangentSpace I') (f (φ x))).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← hgx, ← hgy]
    exact hzv
  have h1 := (trivializationAt V (TangentSpace I') (f (φ x))).symm_apply_apply_mk hfb
    (f.normalRepresentative (φ y) hn (ν (φ y)))
  rw [hcoord] at h1
  rw [← h1]
  -- The left side is the trivialization at `v (g x)` read at `v (g y)`.
  have h2 := (trivializationAt V (TangentSpace I') (v (g x))).symm_apply_apply_mk
    (b := v (g y)) (by rw [TangentBundle.trivializationAt_baseSet]; exact hzv)
    (mfderiv I'' I' v (g y) w)
  rw [hgx] at h2 ⊢
  -- The two sides differ in the base point `f (φ y) = v (g y)` of the inverse trivialization;
  -- every tangent space of `X` is the model space `V`.
  exact h2.symm.trans (congrArg (fun b ↦ ((trivializationAt V (TangentSpace I') (f (φ x))).symm b
    ((trivializationAt V (TangentSpace I') (f (φ x)))
      ⟨v (g y), mfderiv I'' I' v (g y) w⟩).2 : V)) hgy)

omit [IsManifold I ∞ M] [IsManifold I₁ ∞ M'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [I.Boundaryless] [I'.Boundaryless]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' 1 V' (fun y : X' ↦ TangentSpace I'' y)] in
/-- Near the chart centre, {name}`squareLift` lifts {lean}`ν'` along the coordinate expression of
{lean}`g`: at each chart point $`z` near the centre, the tangent vector at $`g(y)`, where $`y` the
image of $`z` under {lean}`(extChartAt I₁ x).symm` is the point of {lean}`M'` with chart coordinate
$`z`, with coordinates {name}`squareLift` at $`z` in the trivialization at {lean}`g x` has normal
class $`\nu' y`. -/
private theorem eventually_normalClass_trivializationAt_symm_squareLift (hn : n ≠ 0)
    (hn' : n' ≠ 0) (h : v ∘ g = f ∘ φ) (hv : ContMDiff I'' I' 2 v) {x : M'}
    (hφ : ContinuousAt φ x) (hvinv : ∀ᶠ y in 𝓝 x, (mfderiv I'' I' v (g y)).IsInvertible)
    (hsurj : ∀ᶠ y in 𝓝 x, Function.Surjective (mfderiv I₁ I φ y))
    (ν : Π y, f.isImmersion.NormalSpace y hn) {ν' : Π y, g.isImmersion.NormalSpace y hn'}
    (hνν' : ∀ᶠ y in 𝓝 x, g.normalMap f hn' hn (.of_eq h) (ν' y) = ν (φ y)) :
    ∀ᶠ z in 𝓝 (extChartAt I₁ x x),
      g.isImmersion.normalClass ((extChartAt I₁ x).symm z) hn'
        ((trivializationAt V' (TangentSpace I'') (g x)).symm (g ((extChartAt I₁ x).symm z))
          (squareLift f g φ v hn ν x z)) =
        ν' ((extChartAt I₁ x).symm z) := by
  filter_upwards [eventually_mfderiv_trivializationAt_symm_squareLift hn h hv hφ
      hvinv.self_of_nhds ν, extChartAt_preimage_mem_nhds hνν', extChartAt_preimage_mem_nhds hvinv,
    extChartAt_preimage_mem_nhds hsurj] with z hzrep hzν hzinv hzs
  set y := (extChartAt I₁ x).symm z
  -- The normal map at `y` is injective, and it sends both sides to `ν (φ y)`.
  apply (g.normalSpaceEquiv f hn' hn hzinv hzs (.of_eq h)).injective
  rw [← ContinuousLinearEquiv.coe_coe (g.normalSpaceEquiv f hn' hn hzinv hzs _),
    normalSpaceEquiv_toContinuousLinearMap, normalMap_normalClass, hzν,
    ← f.normalClass_normalRepresentative (φ y) hn (ν (φ y)), ← hzrep]
  -- The two classes are the same once `v (g y)` is read as `f (φ y)`.
  rfl

omit [FiniteDimensional ℝ E'] [RiemannianBundle (fun y : X' ↦ TangentSpace I'' y)]
  [IsContMDiffRiemannianBundle I'' 1 V' (fun y : X' ↦ TangentSpace I'' y)] in
/-- Pushed forward by the derivative of the coordinate expression $`\Psi` of {lean}`v`, the
linearization of the coordinate expression $`G` of {lean}`g` at the chart centre, in the direction
{name}`squareLift`, is the linearization of $`F \circ \psi` in the direction $`\xi \circ \psi`,
where $`F` and $`\psi` are the coordinate expressions of {lean}`f` and {lean}`φ` and $`\xi` is the
chart lift of {lean}`ν` at {lean}`φ x`: near the chart centre $`\Psi \circ G = F \circ \psi`, and
$`d\Psi` carries {name}`squareLift` to $`\xi \circ \psi`. -/
private theorem fderiv_comp_cauchyRiemannLinearization_squareLift (hn : n ≠ 0) (hn' : n' ≠ 0)
    (h : v ∘ g = f ∘ φ) (h2 : 2 ≤ n) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hv : ContMDiff I'' I' 2 v) {x : M'} (hg : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j' K g y)
    (hvK : ∀ᶠ y in 𝓝 (g x), IsPseudoholomorphicAt K J v y) (hφ : MDifferentiableAt I₁ I φ x)
    (hvx : (mfderiv I'' I' v (g x)).IsInvertible) {ν : Π y, f.isImmersion.NormalSpace y hn}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, P)) (fun y ↦ TotalSpace.mk' P y (ν y)) (φ x)) :
    (fderiv ℝ (writtenInExtChartAt I'' I' (g x) v)
        (writtenInExtChartAt I₁ I'' x g (extChartAt I₁ x x))).comp
      (cauchyRiemannLinearization (j'.inChart x (extChartAt I₁ x x)) (K.inChart (g x))
        (writtenInExtChartAt I₁ I'' x g) (squareLift f g φ v hn ν x) (extChartAt I₁ x x)) =
      cauchyRiemannLinearization (j'.inChart x (extChartAt I₁ x x)) (J.inChart (f (φ x)))
        (writtenInExtChartAt I I' (φ x) f ∘ writtenInExtChartAt I₁ I x φ)
        (f.normalChartLift hn ν (φ x) ∘ writtenInExtChartAt I₁ I x φ) (extChartAt I₁ x x) := by
  -- At a solution of the Cauchy–Riemann equation, `dΨ` carries the linearization of `G` to that
  -- of `Ψ ∘ G`.
  rw [← cauchyRiemannLinearization_writtenInExtChartAt_comp_of_cauchyRiemannOperator_eq_zero
    (hv (g x)) hvK (j'.inChart x (extChartAt I₁ x x))
    (writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x))
    ((g.contMDiff x).mdifferentiableAt hn').differentiableAt_writtenInExtChartAt
    (differentiableAt_squareLift hn hn' h2 hdim hv hφ hvx hν)
    (eventually_cauchyRiemannOperator_writtenInExtChartAt_eq_zero hg).self_of_nhds,
    show v (g x) = f (φ x) from congrFun h x]
  set c' := extChartAt I₁ x x
  set G := writtenInExtChartAt I₁ I'' x g
  set Ψ := writtenInExtChartAt I'' I' (g x) v
  -- Near the chart centre `Ψ ∘ G = F ∘ ψ`, and the pushed-forward direction is `ξ ∘ ψ`.
  have hsq : Ψ ∘ G =ᶠ[𝓝 c'] writtenInExtChartAt I I' (φ x) f ∘ writtenInExtChartAt I₁ I x φ := by
    have h₁ := g.contMDiff.continuous.continuousAt.writtenInExtChartAt_comp (I := I₁) (I' := I'')
      (I'' := I') (g := v) (x := x)
    have h₂ := hφ.continuousAt.writtenInExtChartAt_comp (I := I₁) (I' := I) (I'' := I') (g := f)
    rw [h] at h₁
    exact h₁.symm.trans h₂
  have hdir : (fun z ↦ fderiv ℝ Ψ (G z) (squareLift f g φ v hn ν x z)) =ᶠ[𝓝 c']
      f.normalChartLift hn ν (φ x) ∘ writtenInExtChartAt I₁ I x φ :=
    (eventually_fderiv_apply_squareLift hn hv hvx ν).mono fun _ h ↦ h.2
  ext w
  simp only [cauchyRiemannLinearization_apply, hsq.fderiv_eq, hdir.fderiv_eq, hsq.eq_of_nhds,
    hdir.eq_of_nhds]

/-- *Naturality of the chart linearizations under a commuting square.* Let {lean}`f` and {lean}`g`
be $`C^2` embeddings, {lean}`g` pseudoholomorphic near {lean}`x`, let {lean}`v` be a $`C^2` map
pseudoholomorphic near {lean}`g x`, with $`dv` invertible along {lean}`g` near {lean}`x`, and let
{lean}`φ` be pseudoholomorphic at {lean}`x`, with $`d\varphi` onto near {lean}`x`, such that
$`v \circ g = f \circ \varphi`. For normal sections {lean}`ν` of {lean}`f` and {lean}`ν'` of
{lean}`g`, differentiable at {lean}`φ x` and at {lean}`x` and related by the normal maps $`N` of the
square, $`N \nu' = \nu \circ \varphi` near {lean}`x`, the image under $`N` of the normal class of
the chart linearization of {lean}`g` at {lean}`x` in the direction of {lean}`ν'` is the normal class
of the chart linearization of {lean}`f` at {lean}`φ x` in the direction of {lean}`ν`, composed with
$`d\varphi`. -/
theorem normalMap_normalClass_normalChartLinearization_of_comp_eq_comp (hn : n ≠ 0)
    (hn' : n' ≠ 0) (h : v ∘ g = f ∘ φ) (h2 : 2 ≤ n) (h2' : 2 ≤ n')
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hdim' : finrank ℝ P' = finrank ℝ V' - finrank ℝ E') (hv : ContMDiff I'' I' 2 v) {x : M'}
    (hg : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j' K g y)
    (hvK : ∀ᶠ y in 𝓝 (g x), IsPseudoholomorphicAt K J v y)
    (hφ : IsPseudoholomorphicAt j' j φ x)
    (hvinv : ∀ᶠ y in 𝓝 x, (mfderiv I'' I' v (g y)).IsInvertible)
    (hsurj : ∀ᶠ y in 𝓝 x, Function.Surjective (mfderiv I₁ I φ y))
    {ν : Π y, f.isImmersion.NormalSpace y hn} {ν' : Π y, g.isImmersion.NormalSpace y hn'}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, P)) (fun y ↦ TotalSpace.mk' P y (ν y)) (φ x))
    (hν' : letI := g.normalSpaceFiberBundle hn' hdim'
      MDifferentiableAt I₁ (I₁.prod 𝓘(ℝ, P')) (fun y ↦ TotalSpace.mk' P' y (ν' y)) x)
    (hνν' : ∀ᶠ y in 𝓝 x, g.normalMap f hn' hn (.of_eq h) (ν' y) = ν (φ y))
    (w : TangentSpace I₁ x) :
    g.normalMap f hn' hn (.of_eq h)
        (g.isImmersion.normalClass x hn' (g.normalChartLinearization hn' j' K ν' x w)) =
      f.isImmersion.normalClass (φ x) hn
        (f.normalChartLinearization hn j J ν (φ x) (mfderiv I₁ I φ x w)) := by
  set c' := extChartAt I₁ x x
  set ψ := writtenInExtChartAt I₁ I x φ
  have hψc : ψ c' = extChartAt I (φ x) (φ x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hφd : MDifferentiableAt I₁ I φ x := hφ.mdifferentiableAt
  -- The normal class of the linearization of `g` may be computed in the direction `squareLift`.
  have ha := congrArg (g.normalMap f hn' hn (.of_eq h))
    (normalClass_cauchyRiemannLinearization_eq_of_lift h2' hdim' hg hν'
      (differentiableAt_squareLift hn hn' h2 hdim hv hφd hvinv.self_of_nhds hν)
      (eventually_normalClass_trivializationAt_symm_squareLift hn hn' h hv hφd.continuousAt hvinv
        hsurj ν hνν') w)
  refine ha.symm.trans ((normalMap_normalClass g f hn' hn (.of_eq h) _).trans ?_)
  congr 1
  -- The source map `ψ` intertwines the structures of `j'` at `x` and of `j` at `φ x`.
  have hψd : fderiv ℝ ψ c' = mfderiv I₁ I φ x := hφd.fderiv_writtenInExtChartAt
  have hj : (fderiv ℝ ψ c').comp (j'.inChart x c') =
      (j.inChart (φ x) (ψ c')).comp (fderiv ℝ ψ c') := by
    rw [hψc, hψd, j'.inChart_extChartAt_self, j.inChart_extChartAt_self]
    exact ContinuousLinearMap.ext fun w ↦ hφ.mfderiv_apply_commute w
  have hF : DifferentiableAt ℝ (writtenInExtChartAt I I' (φ x) f) (ψ c') := by
    rw [hψc]
    exact ((f.contMDiff (φ x)).mdifferentiableAt hn).differentiableAt_writtenInExtChartAt
  have hξ : DifferentiableAt ℝ (f.normalChartLift hn ν (φ x)) (ψ c') := by
    rw [hψc]
    exact differentiableAt_normalChartLift h2 hdim hν
  -- Pushed forward by `dv`, the linearization of `g` in the direction `squareLift` is that of
  -- `F ∘ ψ` in the direction `ξ ∘ ψ`, which is the chart linearization of `f` composed with `dψ`.
  have hsq := fderiv_comp_cauchyRiemannLinearization_squareLift hn hn' h h2 hdim hv hg hvK hφd
    hvinv.self_of_nhds hν
  rw [cauchyRiemannLinearization_comp_right (j'.inChart x c') (j.inChart (φ x) (ψ c'))
      (J.inChart (f (φ x))) _ _ ψ c' hF hξ hφd.differentiableAt_writtenInExtChartAt hj, hψc, hψd,
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x),
    ((hv (g x)).mdifferentiableAt two_ne_zero).fderiv_writtenInExtChartAt] at hsq
  rw [normalChartLinearization_def]
  -- `tangentSpaceCast` is the identity of the model space `V`.
  exact congrArg (fun L ↦ L w) hsq

variable {G G' : Type*}
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ P = 2 * finrank ℂ G)] [Fact (finrank ℝ P' = 2 * finrank ℂ G')]

/-- *Naturality of the normal Cauchy–Riemann operator under a commuting square.* Let {lean}`f` and
{lean}`g` be $`C^2` embeddings with {lean}`J`- and {lean}`K`-invariant tangent spaces, {lean}`g`
pseudoholomorphic near {lean}`x`, let {lean}`v` be a $`C^2` map pseudoholomorphic near {lean}`g x`,
with $`dv` invertible along {lean}`g` near {lean}`x`, and let {lean}`φ` be pseudoholomorphic at
{lean}`x`, with $`d\varphi` onto near {lean}`x`, such that $`v \circ g = f \circ \varphi`. Let
{lean}`ν` and {lean}`ν'` be sections of the complex normal bundles of {lean}`f` and {lean}`g`,
differentiable at {lean}`φ x` and at {lean}`x`, and related by the normal maps $`N` of the square:
$`N \nu' = \nu \circ \varphi` near {lean}`x`. Then $`N` carries the normal Cauchy–Riemann operator
of {lean}`g` at {lean}`x` on {lean}`ν'` to the normal Cauchy–Riemann operator of {lean}`f` at
{lean}`φ x` on {lean}`ν`, composed with $`d\varphi`. The complex normal fibres are read as the real
normal spaces through
{name (full := TauCeti.Bundle.ContinuousComplexStructure.fiberEquiv)}`fiberEquiv`. -/
theorem normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_eq_comp (hn : n ≠ 0)
    (hn' : n' ≠ 0) (h : v ∘ g = f ∘ φ) (h2 : 2 ≤ n) (h2' : 2 ≤ n')
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hdim' : finrank ℝ P' = finrank ℝ V' - finrank ℝ E') (hv : ContMDiff I'' I' 2 v) {x : M'}
    (hg : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j' K g y)
    (hvK : ∀ᶠ y in 𝓝 (g x), IsPseudoholomorphicAt K J v y)
    (hφ : IsPseudoholomorphicAt j' j φ x)
    (hvinv : ∀ᶠ y in 𝓝 x, (mfderiv I'' I' v (g y)).IsInvertible)
    (hsurj : ∀ᶠ y in 𝓝 x, Function.Surjective (mfderiv I₁ I φ y))
    (hJ : ∀ y, MapsTo (J (f y)) (f.isImmersion.tangentRange y hn)
      (f.isImmersion.tangentRange y hn))
    (hK : ∀ y, MapsTo (K (g y)) (g.isImmersion.tangentRange y hn')
      (g.isImmersion.tangentRange y hn'))
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π y, (f.normalComplexStructure hn J hdim hJ).Fiber y}
    {ν' : letI := g.normalSpaceFiberBundle hn' hdim'
      letI := g.normalSpaceVectorBundle hn' hdim'
      Π y, (g.normalComplexStructure hn' K hdim' hK).Fiber y}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν y)) (φ x))
    (hν' : letI := g.normalSpaceFiberBundle hn' hdim'
      letI := g.normalSpaceVectorBundle hn' hdim'
      MDifferentiableAt I₁ (I₁.prod 𝓘(ℝ, G')) (fun y ↦ TotalSpace.mk' G' y (ν' y)) x)
    (hνν' : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := g.normalSpaceFiberBundle hn' hdim'
      letI := g.normalSpaceVectorBundle hn' hdim'
      ∀ᶠ y in 𝓝 x,
        g.normalMap f hn' hn (.of_eq h)
            ((g.normalComplexStructure hn' K hdim' hK).fiberEquiv y (ν' y)) =
          (f.normalComplexStructure hn J hdim hJ).fiberEquiv (φ y) (ν (φ y)))
    (w : TangentSpace I₁ x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    letI := g.normalSpaceVectorBundle hn' hdim'
    g.normalMap f hn' hn (.of_eq h)
        ((g.normalComplexStructure hn' K hdim' hK).fiberEquiv x
          (g.normalCauchyRiemannOperator P' hn' j' K hdim' hK ν' x w)) =
      (f.normalComplexStructure hn J hdim hJ).fiberEquiv (φ x)
        (f.normalCauchyRiemannOperator P hn j J hdim hJ ν (φ x) (mfderiv I₁ I φ x w)) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  let := g.normalSpaceVectorBundle hn' hdim'
  -- `ν` and `ν'`, read in the real normal bundles, are differentiable at `φ x` and at `x`.
  have hJN := ((f.contMDiff_normalComplexStructure (m := 1) hn J
    (by rw [one_add_one_eq_two]; exact h2) hdim hJ) (φ x)).mdifferentiableAt one_ne_zero
  have hJN' := ((g.contMDiff_normalComplexStructure (m := 1) hn' K
    (by rw [one_add_one_eq_two]; exact h2') hdim' hK) x).mdifferentiableAt one_ne_zero
  have hνR := (f.normalComplexStructure hn J hdim hJ).mdifferentiableAt_section_fiberEquiv G
    hJN hν
  have hνR' := (g.normalComplexStructure hn' K hdim' hK).mdifferentiableAt_section_fiberEquiv G'
    hJN' hν'
  rw [fiberEquiv_normalCauchyRiemannOperator_apply, fiberEquiv_normalCauchyRiemannOperator_apply,
    map_smul, normalMap_normalComplexStructureAt hn' hn (.of_eq h) hvK.self_of_nhds (hK x)
      (hJ (φ x)),
    normalMap_normalClass_normalChartLinearization_of_comp_eq_comp hn hn' h h2 h2' hdim hdim' hv
      hg hvK hφ hvinv hsurj hνR hνR' hνν' w]

/-- *The two normal operators vanish together.* In the setting of
{name}`TauCeti.SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_eq_comp`,
the normal Cauchy–Riemann operator of {lean}`g` vanishes on {lean}`ν'` at {lean}`x` exactly when the
normal Cauchy–Riemann operator of {lean}`f` vanishes on {lean}`ν` at {lean}`φ x`. -/
theorem normalCauchyRiemannOperator_eq_zero_iff_of_comp_eq_comp (hn : n ≠ 0)
    (hn' : n' ≠ 0) (h : v ∘ g = f ∘ φ) (h2 : 2 ≤ n) (h2' : 2 ≤ n')
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hdim' : finrank ℝ P' = finrank ℝ V' - finrank ℝ E') (hv : ContMDiff I'' I' 2 v) {x : M'}
    (hg : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j' K g y)
    (hvK : ∀ᶠ y in 𝓝 (g x), IsPseudoholomorphicAt K J v y)
    (hφ : IsPseudoholomorphicAt j' j φ x)
    (hvinv : ∀ᶠ y in 𝓝 x, (mfderiv I'' I' v (g y)).IsInvertible)
    (hsurj : ∀ᶠ y in 𝓝 x, Function.Surjective (mfderiv I₁ I φ y))
    (hJ : ∀ y, MapsTo (J (f y)) (f.isImmersion.tangentRange y hn)
      (f.isImmersion.tangentRange y hn))
    (hK : ∀ y, MapsTo (K (g y)) (g.isImmersion.tangentRange y hn')
      (g.isImmersion.tangentRange y hn'))
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π y, (f.normalComplexStructure hn J hdim hJ).Fiber y}
    {ν' : letI := g.normalSpaceFiberBundle hn' hdim'
      letI := g.normalSpaceVectorBundle hn' hdim'
      Π y, (g.normalComplexStructure hn' K hdim' hK).Fiber y}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν y)) (φ x))
    (hν' : letI := g.normalSpaceFiberBundle hn' hdim'
      letI := g.normalSpaceVectorBundle hn' hdim'
      MDifferentiableAt I₁ (I₁.prod 𝓘(ℝ, G')) (fun y ↦ TotalSpace.mk' G' y (ν' y)) x)
    (hνν' : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := g.normalSpaceFiberBundle hn' hdim'
      letI := g.normalSpaceVectorBundle hn' hdim'
      ∀ᶠ y in 𝓝 x,
        g.normalMap f hn' hn (.of_eq h)
            ((g.normalComplexStructure hn' K hdim' hK).fiberEquiv y (ν' y)) =
          (f.normalComplexStructure hn J hdim hJ).fiberEquiv (φ y) (ν (φ y))) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    letI := g.normalSpaceVectorBundle hn' hdim'
    g.normalCauchyRiemannOperator P' hn' j' K hdim' hK ν' x = 0 ↔
      f.normalCauchyRiemannOperator P hn j J hdim hJ ν (φ x) = 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  let := g.normalSpaceVectorBundle hn' hdim'
  have hnat := normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_eq_comp hn hn' h h2 h2'
    hdim hdim' hv hg hvK hφ hvinv hsurj hJ hK hν hν' hνν'
  -- The normal map at `x` is injective.
  have hN := (g.normalSpaceEquiv f hn' hn hvinv.self_of_nhds hsurj.self_of_nhds
    (.of_eq h)).injective
  rw [← ContinuousLinearEquiv.coe_coe, normalSpaceEquiv_toContinuousLinearMap] at hN
  constructor
  · intro h0
    ext u
    obtain ⟨w, rfl⟩ := hsurj.self_of_nhds u
    have hw := hnat w
    simp only [h0, zero_apply, map_zero] at hw
    rw [zero_apply]
    exact ((f.normalComplexStructure hn J hdim hJ).fiberEquiv (φ x)).injective
      (hw.symm.trans (map_zero _).symm)
  · intro h0
    ext w
    have hw := hnat w
    simp only [h0, zero_apply, map_zero] at hw
    rw [zero_apply]
    exact ((g.normalComplexStructure hn' K hdim' hK).fiberEquiv x).injective
      (hN (hw.trans (map_zero _).symm) |>.trans (map_zero _).symm)

end TauCeti.SmoothEmbedding
