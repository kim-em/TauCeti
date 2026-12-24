/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Symplectic.Darboux.EuclideanBasis
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Darboux.Basic
import TauCeti.Geometry.Symplectic.PolarCompatible
import TauCeti.Geometry.Symplectic.WittExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# Darboux's theorem on symplectic manifolds

Let $`\operatorname{form}` be a symplectic two-form ({name}`TauCeti.SmoothTwoForm.IsSymplectic`:
closed and fiberwise nondegenerate) on a smooth manifold $`M` with finite-dimensional real model
space $`E`. *Darboux's theorem* states that around any interior point $`x_0` of $`M`—in particular,
around every point when $`M` is boundaryless—there is a smooth partial diffeomorphism
$`\operatorname{chart}` from $`M` to $`E` with
$`x_0 \in \operatorname{source}(\operatorname{chart})` and $`\operatorname{chart}(x_0) = 0` in which
$`\operatorname{form}` becomes constant: for every
$`x \in \operatorname{source}(\operatorname{chart})` and $`v, w \in T_x M`,

$`\operatorname{eval}_2(\operatorname{form}, x, v, w) = \operatorname{form}_0(\operatorname{mvfderiv}(I, \operatorname{chart}, x, v), \operatorname{mvfderiv}(I, \operatorname{chart}, x, w))`.

Equivalently ({name}`TauCeti.SmoothTwoForm.mpullback_constSmooth_eq_mpullback_subtype_val_iff`), on
the open submanifold $`\operatorname{source}(\operatorname{chart})`, pulling the constant smooth
symplectic form $`\operatorname{constSmooth}(\operatorname{form}_0)` back along
$`\operatorname{chart}` recovers the restriction of $`\operatorname{form}`.

Because any two symplectic forms on $`E` are continuous-linearly symplectomorphic
({name}`TauCeti.SymplecticForm.exists_isSymplectomorphism`), the model symplectic form
$`\operatorname{form}_0` on $`E` may be prescribed arbitrarily, and the chart may take values in any
finite-dimensional real normed space $`W` of the dimension of $`E`, pulling back any prescribed
$`\operatorname{form}_0`, a {name}`TauCeti.SymplecticForm` on $`W`
({forward (full := TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_of_symplecticForm)}`IsSymplectic.exists_darbouxChart_of_symplecticForm`,
{forward (full := TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_of_symplecticForm_of_finrank_eq)}`IsSymplectic.exists_darbouxChart_of_symplecticForm_of_finrank_eq`).
Composing instead with a Darboux-basis isomorphism to
{forward_lean}`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` produces standard Euclidean
Darboux coordinates pulling {name}`TauCeti.stdSymplecticForm` back to $`\operatorname{form}`
({forward (full := TauCeti.SmoothTwoForm.IsSymplectic.exists_standardDarbouxChart)}`IsSymplectic.exists_standardDarbouxChart`),
and using a basis adapted to a nonzero vector straightens any prescribed nonzero tangent vector at
$`x_0` to
{forward_lean}`((0, EuclideanSpace.single 0 1) : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))`
or
{forward_lean}`((EuclideanSpace.single 0 1, 0) : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))`.

The whole differential of the chart at $`x_0` may be prescribed. If $`L : T_{x_0} M \simeq W` is a
continuous linear isomorphism carrying a symplectic form $`\operatorname{form}_0` on $`W` to
$`\operatorname{form}` at $`x_0`, there is a centred Darboux chart into $`W` pulling
$`\operatorname{form}_0` back to $`\operatorname{form}` with differential $`L` at $`x_0`
({forward}`TauCeti.SmoothTwoForm.exists_darbouxChart_mvfderiv_eq_of_isInteriorPoint`). Comparing
such charts at two points gives *Darboux's theorem with prescribed value and differential at a
point*. Let $`\theta` and $`\sigma` be closed two-forms on $`M` and $`N`, with $`\theta`
nondegenerate at $`x`. Every continuous linear isomorphism $`A : T_x M \simeq T_y N` carrying
$`\sigma` to $`\theta` is the differential at $`x` of a smooth partial diffeomorphism $`\Phi` with
$`\Phi x = y` which pulls $`\sigma` back to $`\theta` on its source
({forward}`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_mfderiv_eq_of_isInteriorPoint`): for a
Darboux chart $`\kappa_N` at $`y` and the Darboux chart $`\kappa_M` at $`x` with differential
$`d\kappa_N \circ A`, the map $`\Phi = \kappa_N^{-1} \circ \kappa_M` will do. Conversely the
differential of any such $`\Phi` carries $`\sigma` to $`\theta`, so this condition characterizes the
differentials of local symplectomorphisms
({forward}`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_mfderiv_eq_iff_of_isInteriorPoint`). This
is the case of a point of the neighbourhood theorem with a prescribed ambient derivative along a
compact submanifold
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.PrescribedDerivative")}`TauCeti.SmoothTwoForm.exists_diffeomorph_opens_mfderiv_eq`),
here at interior points of manifolds that need not be Hausdorff, second countable or boundaryless.

When $`W` is a real inner product space, prescribing the model form as the symplectic form
$`\langle J_0 \cdot, \cdot \rangle` of the polar normalization $`J_0` of a symplectic form on $`W`
({name}`TauCeti.AlmostComplexStructure.symplecticForm`,
{name}`TauCeti.SymplecticForm.polarComplexStructure`) gives Darboux charts into $`W` whose constant
form $`\operatorname{form}_0` has the inner product of $`W` as compatible metric,
$`\operatorname{form}_0(v, J_0 w) = \langle v, w \rangle`
({forward (full := TauCeti.SmoothTwoForm.IsSymplectic.exists_compatibleDarbouxChart)}`IsSymplectic.exists_compatibleDarbouxChart`).
These charts supply the constant data $`(\operatorname{form}_0, J_0)`, with the compatibility
$`\operatorname{form}_0(v, J_0 w) = \langle v, w \rangle`, that the estimates for pseudoholomorphic
curves in a symplectic vector space take as hypotheses, such as the isoperimetric and neck estimates
of {module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck`.

The proof reads $`\operatorname{form}` in the preferred extended chart at $`x_0` on the interior of
its target, applies the centred flat Moser–Darboux theorem
{name}`TauCeti.exists_diffeomorph_centered_forall_mem_eq_compContinuousLinearMap_fderiv`, composes
its diffeomorphism with the extended chart restricted to an open set
({name}`TauCeti.exists_partialDiffeomorph_comp_extChartAt`), and transports the constant model form
along continuous linear symplectomorphisms.

Only closedness of $`\operatorname{form}` and its nondegeneracy at $`x_0` enter the proof, so the
same chart exists for a closed two-form that is nondegenerate at $`x_0` alone
({forward}`TauCeti.SmoothTwoForm.exists_darbouxChart_of_nondegenerate_of_isInteriorPoint`); it is
then nondegenerate on the whole source of the chart. Such forms arise as restrictions of a closed
two-form to a slice, for example the restriction of $`d\alpha` to a hypersurface transverse to the
Reeb field of a contact form $`\alpha`. Conversely, a two-form pulled back from a constant
symplectic form by a chart into any normed space is nondegenerate on the source of the chart, since
the differential of the chart is bijective there
({forward}`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_of_darbouxChart`). So for a closed
two-form, a Darboux chart centred at an interior point $`x_0` exists exactly when the form is
nondegenerate at $`x_0`
({forward}`TauCeti.SmoothTwoForm.exists_darbouxChart_iff_nondegenerate_of_isInteriorPoint`).

## Main declarations

* {forward}`TauCeti.SmoothTwoForm.exists_darbouxChart_of_nondegenerate_of_isInteriorPoint`: Darboux
  charts into the model space for a closed two-form nondegenerate at $`x_0`.
* {forward}`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_of_darbouxChart`: a two-form admitting a
  Darboux chart is nondegenerate on its source.
* {forward}`TauCeti.SmoothTwoForm.exists_darbouxChart_iff_nondegenerate_of_isInteriorPoint`: a
  closed two-form has a Darboux chart at an interior point exactly when it is nondegenerate there.
* {forward (full := TauCeti.SmoothTwoForm.exists_standardDarbouxChart_of_nondegenerate_of_finrank_eq_of_isInteriorPoint)}`SmoothTwoForm.exists_standardDarbouxChart_of_nondegenerate_of_finrank_eq_of_isInteriorPoint`:
  standard Euclidean Darboux charts for a closed two-form nondegenerate at $`x_0`.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_of_isInteriorPoint` and
  {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart`: Darboux charts into the model
  space $`E`.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_of_symplecticForm_of_isInteriorPoint`
  and {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_of_symplecticForm`: Darboux
  charts pulling back any prescribed $`\operatorname{form}_0`, a {name}`TauCeti.SymplecticForm` on
  $`E`.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_of_symplecticForm_of_finrank_eq`
  and its counterpart
  {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_of_symplecticForm_of_finrank_eq_of_isInteriorPoint`:
  Darboux charts into any finite-dimensional real normed space $`W` of the dimension of $`E`,
  pulling back any prescribed $`\operatorname{form}_0`, a {name}`TauCeti.SymplecticForm` on $`W`.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_compatibleDarbouxChart_of_isInteriorPoint` and
  {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_compatibleDarbouxChart`: Darboux charts into a
  real inner product space $`W` whose constant form has the inner product as compatible metric.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_standardDarbouxChart`,
  {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_standardDarbouxChart_of_finrank_eq`,
  {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_standardDarbouxChart_of_isInteriorPoint`, and
  {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_standardDarbouxChart_of_finrank_eq_of_isInteriorPoint`:
  standard Euclidean Darboux charts onto
  {forward_lean}`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` with
  {name (full := TauCeti.stdSymplecticForm)}`stdSymplecticForm`.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_standardDarbouxChart_snd_single`,
  {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_standardDarbouxChart_snd_single_of_isInteriorPoint`,
  {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_standardDarbouxChart_fst_single`, and
  {forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_standardDarbouxChart_fst_single_of_isInteriorPoint`:
  standard Euclidean Darboux charts straightening a prescribed nonzero tangent vector at $`x_0`.
* {forward}`TauCeti.SmoothTwoForm.exists_darbouxChart_mvfderiv_eq` and
  {forward}`TauCeti.SmoothTwoForm.exists_darbouxChart_mvfderiv_eq_of_isInteriorPoint`:
  Darboux charts with a prescribed differential at $`x_0`.
* {forward}`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_mfderiv_eq`,
  {forward}`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_mfderiv_eq_iff`,
  {forward}`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_mfderiv_eq_of_isInteriorPoint`, and
  {forward}`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_mfderiv_eq_iff_of_isInteriorPoint`:
  local symplectomorphisms with prescribed value and differential at a point, and the
  characterization of their differentials.
* {forward}`TauCeti.SmoothTwoForm.eval₂_mfderiv_eq_of_darbouxChart`: a diffeomorphism of $`M` which
  reads, in a Darboux chart, as a form-preserving diffeomorphism of the model space, and is the
  identity near every point outside the chart, preserves the symplectic form.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.2 (Moser's argument and Darboux's theorem).
* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer, 2013, Theorem 22.13.
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

section Helpers

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Transporting a Darboux chart along a continuous-linear symplectomorphism preserves its source,
maps $`0` to $`0`, composes {name}`mvfderiv` with the linear equivalence, and pulls back the target
symplectic form. -/
private theorem trans_toDiffeomorph_darboux {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {form : SmoothTwoForm I M} {ω₁ : SymplecticForm F₁} {ω₂ : SymplecticForm F₂}
    {chart : PartialDiffeomorph I 𝓘(ℝ, F₁) M F₁ ∞} {x₀ : M}
    (hx₀ : x₀ ∈ chart.source) (h0 : chart x₀ = 0)
    (hchart : ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
      form.eval₂ x v w = ω₁ (mvfderiv I chart x v) (mvfderiv I chart x w))
    (L : F₁ ≃L[ℝ] F₂) (hL : SymplecticForm.IsSymplectomorphism ω₁ ω₂ L.toLinearEquiv) :
    let chart' := chart.trans L.toDiffeomorph.toPartialDiffeomorph
    x₀ ∈ chart'.source ∧ chart' x₀ = 0 ∧
      (∀ x ∈ chart'.source,
        mvfderiv I chart' x = L.toContinuousLinearMap.comp (mvfderiv I chart x)) ∧
      ∀ x ∈ chart'.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w = ω₂ (mvfderiv I chart' x v) (mvfderiv I chart' x w) := by
  let chart' := chart.trans L.toDiffeomorph.toPartialDiffeomorph
  have hsrc : chart'.source = chart.source := by simp [chart']
  have hcoe (y : M) : chart' y = L (chart y) := by simp [chart']
  have hderiv (x : M) (hx : x ∈ chart'.source) :
      mvfderiv I chart' x = L.toContinuousLinearMap.comp (mvfderiv I chart x) := by
    have hx' : x ∈ chart.source := hsrc ▸ hx
    have hmd : MDifferentiableAt I 𝓘(ℝ, F₁) chart x :=
      (chart.contMDiffOn_toFun.contMDiffAt (chart.open_source.mem_nhds hx')).mdifferentiableAt
        (by simp)
    ext v
    have heq : ⇑chart' = ⇑L ∘ ⇑chart := funext hcoe
    rw [heq]
    exact (L.toContinuousLinearMap).mvfderiv_comp_apply hmd v
  refine ⟨hsrc.symm ▸ hx₀, by rw [hcoe, h0, map_zero], hderiv, fun x hx v w ↦ ?_⟩
  rw [hderiv x hx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ← ContinuousLinearEquiv.coe_toLinearEquiv,
    hL.apply, hchart x (hsrc ▸ hx) v w]

/-- If {lean}`form` is fiberwise nondegenerate and equals {lean}`ω₁` pulled back by
{lean}`mvfderiv I chart₁` at {lean}`x₀`, then {lean}`mvfderiv I chart₁ x₀` carries nonzero tangent
vectors to nonzero vectors. -/
private theorem mvfderiv_ne_zero_of_eval₂_eq {form : SmoothTwoForm I M}
    (hnd : form.IsNondegenerate) {chart₁ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞}
    {ω₁ : SymplecticForm E} {x₀ : M} {v₀ : TangentSpace I x₀} (hv₀ : v₀ ≠ 0)
    (hchart₁ : ∀ w : TangentSpace I x₀,
      form.eval₂ x₀ v₀ w = ω₁ (mvfderiv I chart₁ x₀ v₀) (mvfderiv I chart₁ x₀ w)) :
    mvfderiv I chart₁ x₀ v₀ ≠ 0 := fun hu ↦
  hv₀ (isNondegenerate_iff_separatingLeft.1 hnd x₀ v₀ fun w ↦ by
    rw [hchart₁ w, hu]
    exact LinearMap.map_zero₂ ω₁.toBilinForm _)

end Helpers

section Transport

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- *Transporting a form-preserving diffeomorphism through a Darboux chart.* Let {lean}`κ` be a
Darboux chart pulling the constant form {lean}`ω₀` on {lean}`E` back to {lean}`σ`, and {lean}`ψ` a
diffeomorphism of {lean}`E` preserving {lean}`ω₀` and mapping the target of {lean}`κ` into itself. A
diffeomorphism {lean}`Φ` of {lean}`M` which is $`\kappa^{-1} \circ \psi \circ \kappa` on the source
of {lean}`κ`, and the identity near every point outside the source, preserves {lean}`σ`. -/
theorem eval₂_mfderiv_eq_of_darbouxChart {σ : SmoothTwoForm I M}
    {κ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞} {ω₀ : SymplecticForm E}
    (hκσ : ∀ x ∈ κ.source, ∀ v w : TangentSpace I x,
      σ.eval₂ x v w = ω₀ (mvfderiv I κ x v) (mvfderiv I κ x w))
    {ψ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E}
    (hψσ : ∀ y u v, ω₀ (fderiv ℝ ψ y u) (fderiv ℝ ψ y v) = ω₀ u v)
    (hψt : ∀ y ∈ κ.target, ψ y ∈ κ.target) {Φ : M ≃ₘ⟮I, I⟯ M}
    (hΦs : ∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x)))
    (hΦid : ∀ x ∉ κ.source, ⇑Φ =ᶠ[𝓝 x] id) (x : M) (v w : TangentSpace I x) :
    σ.eval₂ (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = σ.eval₂ x v w := by
  by_cases hx : x ∈ κ.source
  · have hκx : κ x ∈ κ.target := κ.toPartialEquiv.map_source hx
    have hΦx : Φ x ∈ κ.source := by
      rw [hΦs x hx]
      exact κ.toPartialEquiv.map_target (hψt _ hκx)
    -- Read in the chart, `Φ` is `ψ`: `κ ∘ Φ = ψ ∘ κ` near `x`.
    have hcomp : κ ∘ Φ =ᶠ[𝓝 x] ψ ∘ κ := eventually_of_mem (κ.open_source.mem_nhds hx)
      fun z hz ↦ by
        rw [Function.comp_apply, hΦs z hz]
        exact κ.toPartialEquiv.right_inv (hψt _ (κ.toPartialEquiv.map_source hz))
    have h₁ : HasMFDerivAt I 𝓘(ℝ, E) (κ ∘ Φ) x
        ((mfderiv I 𝓘(ℝ, E) κ (Φ x)).comp (mfderiv I I Φ x)) :=
      (κ.mdifferentiableAt (by simp) hΦx).hasMFDerivAt.comp x
        ((Φ.contMDiff.mdifferentiable (by simp)) x).hasMFDerivAt
    have h₂ : HasMFDerivAt I 𝓘(ℝ, E) (ψ ∘ κ) x
        ((fderiv ℝ ψ (κ x)).comp (mfderiv I 𝓘(ℝ, E) κ x)) :=
      (hasMFDerivAt_iff_hasFDerivAt.2 (((contMDiff_iff_contDiff.1 ψ.contMDiff).differentiable
        (by simp)) (κ x)).hasFDerivAt).comp x (κ.mdifferentiableAt (by simp) hx).hasMFDerivAt
    have h₃ (u : TangentSpace I x) :
        mvfderiv I κ (Φ x) (mfderiv I I Φ x u) = fderiv ℝ ψ (κ x) (mvfderiv I κ x u) :=
      congrArg (· u) ((h₁.congr_of_eventuallyEq hcomp.symm).mfderiv.symm.trans h₂.mfderiv)
    rw [hκσ _ hΦx, hκσ _ hx, h₃, h₃, hψσ]
  · have hD : mfderiv I I Φ x = ContinuousLinearMap.id ℝ (TangentSpace I x) :=
      ((hasMFDerivAt_id x).congr_of_eventuallyEq (hΦid x hx)).mfderiv
    simp only [hD]
    rw [(hΦid x hx).eq_of_nhds, id_eq, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

end Transport

section Converse

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- *A Darboux chart forces nondegeneracy.* If a $`C^n` partial diffeomorphism {lean}`chart` into a
normed space {lean}`F`, with $`n \ne 0`, pulls a symplectic form {lean}`form₀` on {lean}`F` back to
{lean}`form` on its source, then {lean}`form` is nondegenerate at every point of the source. So a
two-form that degenerates at {lean}`x` admits no Darboux chart around {lean}`x`, whether into the
model space or into any other normed space such as the standard Euclidean model. -/
theorem nondegenerate_bilinFormAt_of_darbouxChart {form : SmoothTwoForm I M} {n : WithTop ℕ∞}
    (hn : n ≠ 0) {chart : PartialDiffeomorph I 𝓘(ℝ, F) M F n} {form₀ : SymplecticForm F}
    (hchart : ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
      form.eval₂ x v w = form₀ (mvfderiv I chart x v) (mvfderiv I chart x w))
    {x : M} (hx : x ∈ chart.source) : (form.bilinFormAt x).Nondegenerate := by
  -- On the source the differential of the chart is bijective, so it carries the null space of
  -- `form` at `x` into the null space of the nondegenerate form `form₀`.
  have hD := chart.bijective_mvfderiv hn hx
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (SmoothForm.isAlt_bilinFormAt form x).isRefl).2 fun v hv ↦ hD.1 ?_
  rw [map_zero]
  refine form₀.nondegenerate.1 _ fun u ↦ ?_
  obtain ⟨w, rfl⟩ := hD.2 u
  have h := hchart x hx v w
  rw [← SmoothForm.bilinFormAt_apply, hv w] at h
  exact h.symm

end Converse

section Darboux

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- *Darboux's theorem at an interior point, for a closed two-form nondegenerate there.* Let
{lean}`form` be a closed smooth two-form on {lean}`M` which is nondegenerate at an interior point
{lean}`x₀`. Then there are a smooth partial diffeomorphism $`\operatorname{chart}` into the model
space {lean}`E` with $`x_0 \in \operatorname{source}(\operatorname{chart})` and
$`\operatorname{chart}(x_0) = 0` and a constant symplectic form $`\operatorname{form}_0` on
{lean}`E` whose pullback by {name}`mvfderiv` with {lean}`I` and $`\operatorname{chart}` equals
{lean}`form` on $`\operatorname{source}(\operatorname{chart})`. In particular {lean}`form` is
nondegenerate on $`\operatorname{source}(\operatorname{chart})`. -/
theorem exists_darbouxChart_of_nondegenerate_of_isInteriorPoint
    {form : SmoothTwoForm I M} (hcl : form.IsClosed) {x₀ : M}
    (hnd₀ : (form.bilinFormAt x₀).Nondegenerate) (hx₀ : I.IsInteriorPoint x₀) :
    ∃ (chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (form₀ : SymplecticForm E),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w = form₀ (mvfderiv I chart x v) (mvfderiv I chart x w) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let η : E → E [⋀^Fin 2]→L[ℝ] ℝ := RoughForm.inChartAt form.val x₀
  let W : Set E := interior (extChartAt I x₀).target
  let y₀ : E := extChartAt I x₀ x₀
  have hy₀W : y₀ ∈ W := (ModelWithCorners.isInteriorPoint_iff (I := I)).mp hx₀
  have hηy₀ : η y₀ = form.val x₀ := RoughForm.inChartAt_extChartAt_self form.val x₀
  -- `TangentSpace I x₀` carries the model vector-space structure of `E`.
  let form₀ : SymplecticForm E :=
    { toBilinForm := form.bilinFormAt x₀
      isAlt := SmoothForm.isAlt_bilinFormAt form x₀
      nondegenerate := hnd₀ }
  have hform₀_apply (u w : E) : form₀ u w = η y₀ ![u, w] := by
    let u' : TangentSpace I x₀ := u
    let w' : TangentSpace I x₀ := w
    exact (SmoothForm.bilinFormAt_apply form x₀ u' w').trans
      ((SmoothBundleForm.eval₂_apply form x₀ u' w').trans
        (congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![u, w]) hηy₀.symm))
  have hnd : ∀ v : E, (∀ w : E, η y₀ ![v, w] = 0) → v = 0 :=
    form.inChartAt_extChartAt_self_nondegenerate hnd₀
  -- Apply the flat Moser–Darboux theorem to `η` on `W` around `y₀`.
  obtain ⟨Φ_flat, V₀, hΦy₀, hV₀_open, hy₀V₀, hV₀_sub, hη_inv⟩ :=
    exists_diffeomorph_centered_forall_mem_eq_compContinuousLinearMap_fderiv (r := (⊤ : ℕ∞))
      le_top isOpen_interior hy₀W (form.isSmoothForm.contDiffOn_inChartAt_interior_target x₀)
      (fun z hz ↦ hcl.extDeriv_inChartAt_eq_zero x₀ hz) hnd
  obtain ⟨chart, hchart_src, hchart_coe, hmvf⟩ :=
    exists_partialDiffeomorph_comp_extChartAt I ∞ x₀ hV₀_open hV₀_sub
      (by exact_mod_cast le_top) Φ_flat
  have hx₀_src : x₀ ∈ chart.source := by
    rw [hchart_src]
    exact ⟨mem_extChartAt_source x₀, hy₀V₀⟩
  have hchart_x₀ : chart x₀ = 0 := by
    rw [hchart_coe]
    exact hΦy₀
  refine ⟨chart, form₀, hx₀_src, hchart_x₀, fun x hx v w ↦ ?_⟩
  have hxS : x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' V₀ :=
    hchart_src ▸ hx
  have hvec : (fun i ↦ mvfderiv I (extChartAt I x₀) x (![v, w] i)) =
      ![mvfderiv I (extChartAt I x₀) x v, mvfderiv I (extChartAt I x₀) x w] := by
    ext i
    fin_cases i <;> rfl
  rw [SmoothBundleForm.eval₂_apply, RoughForm.apply_eq_inChartAt_mvfderiv form.val hxS.1, hvec,
    hmvf x hx v, hmvf x hx w]
  rw [hform₀_apply, hη_inv (extChartAt I x₀ x) hxS.2]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- *Darboux charts exist exactly at nondegenerate points.* A closed two-form has a Darboux chart
centred at an interior point {lean}`x₀`, pulling a constant symplectic form on the model space
{lean}`E` back to it, if and only if it is nondegenerate at {lean}`x₀`. -/
theorem exists_darbouxChart_iff_nondegenerate_of_isInteriorPoint
    {form : SmoothTwoForm I M} (hcl : form.IsClosed) {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) :
    (∃ (chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (form₀ : SymplecticForm E),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w = form₀ (mvfderiv I chart x v) (mvfderiv I chart x w)) ↔
      (form.bilinFormAt x₀).Nondegenerate :=
  ⟨fun ⟨_, _, hx₀s, _, hchart⟩ ↦ nondegenerate_bilinFormAt_of_darbouxChart (by simp) hchart hx₀s,
    fun hnd ↦ exists_darbouxChart_of_nondegenerate_of_isInteriorPoint hcl hnd hx₀⟩

/-- *Darboux charts with a prescribed differential, at an interior point.* Let {lean}`form` be a
closed two-form on {lean}`M`, let {lean}`x₀` be an interior point, and let $`L : T_{x_0} M \simeq W`
be a continuous linear isomorphism onto a real normed space {lean}`W` carrying a symplectic form
{lean}`form₀` of {lean}`W` to {lean}`form` at {lean}`x₀`:
{lean}`∀ v w, form₀ (L v) (L w) = form.eval₂ x₀ v w`. Then there is a smooth partial diffeomorphism
$`\operatorname{chart}` into {lean}`W` with $`x_0 \in \operatorname{source}(\operatorname{chart})`,
$`\operatorname{chart}(x_0) = 0` and differential {lean}`L` at {lean}`x₀`, pulling {lean}`form₀`
back to {lean}`form` on $`\operatorname{source}(\operatorname{chart})`. Nondegeneracy of
{lean}`form` at {lean}`x₀` is not assumed: {lean}`L` carries it over from {lean}`form₀`. -/
theorem exists_darbouxChart_mvfderiv_eq_of_isInteriorPoint {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {form : SmoothTwoForm I M} (hcl : form.IsClosed) {x₀ : M}
    (hx₀ : I.IsInteriorPoint x₀) (form₀ : SymplecticForm W) (L : TangentSpace I x₀ ≃L[ℝ] W)
    (hL : ∀ v w, form₀ (L v) (L w) = form.eval₂ x₀ v w) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞,
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧ mvfderiv I chart x₀ = L ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w = form₀ (mvfderiv I chart x v) (mvfderiv I chart x w) := by
  -- `form` is nondegenerate at `x₀`, since `L` carries the nondegenerate form `form₀` to it.
  have hnd : (form.bilinFormAt x₀).Nondegenerate :=
    (nondegenerate_bilinFormAt_iff_of_eval₂_eq L.toLinearEquiv hL).2 form₀.nondegenerate
  obtain ⟨chart₁, ω₁, hx₀₁, h0₁, hchart₁⟩ :=
    exists_darbouxChart_of_nondegenerate_of_isInteriorPoint hcl hnd hx₀
  -- The differential `D` of `chart₁` at `x₀` is an isomorphism onto `E`, and `e = L ∘ D⁻¹` carries
  -- `ω₁` to `form₀`.
  obtain ⟨D, hD⟩ := chart₁.isInvertible_mvfderiv (by simp) hx₀₁
  have hDv (v : TangentSpace I x₀) : mvfderiv I chart₁ x₀ v = D v := (DFunLike.congr_fun hD v).symm
  let e : E ≃L[ℝ] W := D.symm.trans L
  have he' (v : TangentSpace I x₀) : e (D v) = L v := congrArg L (D.symm_apply_apply v)
  have he : SymplecticForm.IsSymplectomorphism ω₁ form₀ e.toLinearEquiv :=
    SymplecticForm.isSymplectomorphism_iff.2 fun u u' ↦ by
      obtain ⟨v, rfl⟩ := D.surjective u
      obtain ⟨v', rfl⟩ := D.surjective u'
      rw [ContinuousLinearEquiv.coe_toLinearEquiv, he', he', ← hDv, ← hDv]
      exact (hL v v').trans (hchart₁ x₀ hx₀₁ v v')
  obtain ⟨hx₀', h0', hderiv, hpull⟩ := trans_toDiffeomorph_darboux hx₀₁ h0₁ hchart₁ e he
  refine ⟨_, hx₀', h0', ContinuousLinearMap.ext fun v ↦ ?_, hpull⟩
  rw [hderiv x₀ hx₀', ContinuousLinearMap.comp_apply, hDv, ContinuousLinearEquiv.coe_coe, he',
    ContinuousLinearEquiv.coe_coe]

/-- *Darboux's theorem at an interior point.* Around any interior point {lean}`x₀` of a smooth
manifold carrying a symplectic two-form {lean}`form`, there are a smooth partial diffeomorphism
$`\operatorname{chart}` into the model space {lean}`E` with
$`x_0 \in \operatorname{source}(\operatorname{chart})` and $`\operatorname{chart}(x_0) = 0` and a
constant symplectic form $`\operatorname{form}_0` on {lean}`E` whose pullback by {name}`mvfderiv`
with {lean}`I` and $`\operatorname{chart}` equals {lean}`form` on
$`\operatorname{source}(\operatorname{chart})`. -/
theorem IsSymplectic.exists_darbouxChart_of_isInteriorPoint
    {form : SmoothTwoForm I M} (hform : form.IsSymplectic) {x₀ : M}
    (hx₀ : I.IsInteriorPoint x₀) :
    ∃ (chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (form₀ : SymplecticForm E),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w = form₀ (mvfderiv I chart x v) (mvfderiv I chart x w) :=
  exists_darbouxChart_of_nondegenerate_of_isInteriorPoint hform.isClosed
    (hform.isNondegenerate.nondegenerate_bilinFormAt x₀) hx₀

/-- *Darboux's theorem for a prescribed model symplectic form on a space of the same dimension, at
an interior point.* Let {lean}`W` be a finite-dimensional real normed space of the dimension of the
model space {lean}`E`. Around any interior point {lean}`x₀` of {lean}`(M, form)` and for any chosen
symplectic form {lean}`form₀` on {lean}`W`, there is a centered smooth partial diffeomorphism into
{lean}`W` pulling {lean}`form₀` back to {lean}`form`. -/
theorem IsSymplectic.exists_darbouxChart_of_symplecticForm_of_finrank_eq_of_isInteriorPoint
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hW : Module.finrank ℝ W = Module.finrank ℝ E) {form : SmoothTwoForm I M}
    (hform : form.IsSymplectic) (form₀ : SymplecticForm W) {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞,
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w = form₀ (mvfderiv I chart x v) (mvfderiv I chart x w) := by
  obtain ⟨chart₁, ω₁, hx₀₁, h0₁, hchart₁⟩ := hform.exists_darbouxChart_of_isInteriorPoint hx₀
  obtain ⟨e, he⟩ := ω₁.exists_isSymplectomorphism form₀ hW.symm
  obtain ⟨hx₀', h0', -, hpull⟩ :=
    trans_toDiffeomorph_darboux hx₀₁ h0₁ hchart₁ e.toContinuousLinearEquiv he
  exact ⟨_, hx₀', h0', hpull⟩

/-- *Darboux's theorem for a prescribed model symplectic form at an interior point.* Around any
interior point {lean}`x₀` of {lean}`(M, form)` and for any chosen symplectic form {lean}`form₀` on
{lean}`E`, there is a centered smooth partial diffeomorphism pulling {lean}`form₀` back to
{lean}`form`. -/
theorem IsSymplectic.exists_darbouxChart_of_symplecticForm_of_isInteriorPoint
    {form : SmoothTwoForm I M} (hform : form.IsSymplectic) (form₀ : SymplecticForm E)
    {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞,
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w = form₀ (mvfderiv I chart x v) (mvfderiv I chart x w) :=
  hform.exists_darbouxChart_of_symplecticForm_of_finrank_eq_of_isInteriorPoint rfl form₀ hx₀

/-- *Darboux charts compatible with an inner product, at an interior point.* Let {lean}`W` be a
finite-dimensional real inner product space of the dimension of the model space {lean}`E`. Around
any interior point {lean}`x₀` of {lean}`(M, form)` there are a smooth partial diffeomorphism
$`\operatorname{chart}` into {lean}`W` with $`x_0 \in \operatorname{source}(\operatorname{chart})`
and $`\operatorname{chart}(x_0) = 0`, a constant symplectic form $`\operatorname{form}_0` on
{lean}`W` whose pullback by {name}`mvfderiv` with {lean}`I` and $`\operatorname{chart}` equals
{lean}`form` on $`\operatorname{source}(\operatorname{chart})`, and a constant almost complex
structure $`J_0` on {lean}`W` whose compatible metric is the inner product of {lean}`W`:
$`\operatorname{form}_0(v, J_0 w) = \langle v, w \rangle`. -/
theorem IsSymplectic.exists_compatibleDarbouxChart_of_isInteriorPoint {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hW : Module.finrank ℝ W = Module.finrank ℝ E) {form : SmoothTwoForm I M}
    (hform : form.IsSymplectic) {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) :
    ∃ (chart : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞) (form₀ : SymplecticForm W)
      (J₀ : AlmostComplexStructure W), (∀ v w, form₀ v (J₀ w) = inner ℝ v w) ∧
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w = form₀ (mvfderiv I chart x v) (mvfderiv I chart x w) := by
  -- An orthogonal complex structure on `W`: the polar normalization of a model symplectic form.
  obtain ⟨-, ω₁, -, -, -⟩ := hform.exists_darbouxChart_of_isInteriorPoint hx₀
  let f : E ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq E W hW.symm
  set ω₂ := ω₁.transport f
  set J₀ := ω₂.polarComplexStructure
  have hJ₀ := ω₂.inner_polarComplexStructure_apply_apply
  obtain ⟨chart, hx₀', h0, hchart⟩ :=
    hform.exists_darbouxChart_of_symplecticForm_of_finrank_eq_of_isInteriorPoint hW
      (J₀.symplecticForm hJ₀) hx₀
  -- The metric `ω(·, J₀ ·)` of `ω = ⟪J₀ ·, ·⟫` is the inner product.
  refine ⟨chart, J₀.symplecticForm hJ₀, J₀, fun v w ↦ ?_, hx₀', h0, hchart⟩
  rw [← SymplecticForm.associatedBilinForm_apply]
  exact J₀.symplecticForm_associatedBilinForm_apply hJ₀ v w

/-- *Standard Euclidean Darboux coordinates at an interior point.* Around any interior point
{lean}`x₀` of {lean}`(M, form)`, there are $`n : \mathbb{N}` and a smooth partial diffeomorphism
onto an open neighborhood of $`0` in
{forward_lean}`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` pulling
{name}`stdSymplecticForm` back to {lean}`form`. -/
theorem IsSymplectic.exists_standardDarbouxChart_of_isInteriorPoint
    {form : SmoothTwoForm I M} (hform : form.IsSymplectic) {x₀ : M}
    (hx₀ : I.IsInteriorPoint x₀) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w =
          stdSymplecticForm (mvfderiv I chart x v) (mvfderiv I chart x w) := by
  obtain ⟨chart₁, ω₁, hx₀₁, h0₁, hchart₁⟩ := hform.exists_darbouxChart_of_isInteriorPoint hx₀
  obtain ⟨n, L, hL⟩ := ω₁.exists_continuousLinearEquiv_stdSymplecticForm
  obtain ⟨hx₀', h0', -, hpull⟩ := trans_toDiffeomorph_darboux hx₀₁ h0₁ hchart₁ L hL
  exact ⟨n, _, hx₀', h0', hpull⟩

/-- *Standard Euclidean Darboux coordinates at fixed dimension $`2 \cdot n`, for a closed two-form
nondegenerate at an interior point.* -/
theorem exists_standardDarbouxChart_of_nondegenerate_of_finrank_eq_of_isInteriorPoint
    {form : SmoothTwoForm I M} (hcl : form.IsClosed) {n : ℕ}
    (hn : Module.finrank ℝ E = 2 * n) {x₀ : M} (hnd₀ : (form.bilinFormAt x₀).Nondegenerate)
    (hx₀ : I.IsInteriorPoint x₀) :
    ∃ chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞,
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w =
          stdSymplecticForm (mvfderiv I chart x v) (mvfderiv I chart x w) := by
  obtain ⟨chart₁, ω₁, hx₀₁, h0₁, hchart₁⟩ :=
    exists_darbouxChart_of_nondegenerate_of_isInteriorPoint hcl hnd₀ hx₀
  obtain ⟨L, hL⟩ := ω₁.exists_continuousLinearEquiv_stdSymplecticForm_of_finrank_eq hn
  obtain ⟨hx₀', h0', -, hpull⟩ := trans_toDiffeomorph_darboux hx₀₁ h0₁ hchart₁ L hL
  exact ⟨_, hx₀', h0', hpull⟩

/-- *Standard Euclidean Darboux coordinates at fixed dimension $`2 \cdot n` (interior point).* -/
theorem IsSymplectic.exists_standardDarbouxChart_of_finrank_eq_of_isInteriorPoint
    {form : SmoothTwoForm I M} (hform : form.IsSymplectic) {n : ℕ}
    (hn : Module.finrank ℝ E = 2 * n) {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) :
    ∃ chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞,
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w =
          stdSymplecticForm (mvfderiv I chart x v) (mvfderiv I chart x w) :=
  exists_standardDarbouxChart_of_nondegenerate_of_finrank_eq_of_isInteriorPoint hform.isClosed hn
    (hform.isNondegenerate.nondegenerate_bilinFormAt x₀) hx₀

/-- *Standard Euclidean Darboux coordinates straightening a nonzero tangent vector to
$`(0, \operatorname{single}(0, 1))` at an interior point.* -/
theorem IsSymplectic.exists_standardDarbouxChart_snd_single_of_isInteriorPoint
    {form : SmoothTwoForm I M} (hform : form.IsSymplectic) {x₀ : M}
    (hx₀ : I.IsInteriorPoint x₀) {v₀ : TangentSpace I x₀} (hv₀ : v₀ ≠ 0) :
    ∃ (m : ℕ) (chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) M
      (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) ∞),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      mvfderiv I chart x₀ v₀ = (0, EuclideanSpace.single 0 1) ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w =
          stdSymplecticForm (mvfderiv I chart x v) (mvfderiv I chart x w) := by
  obtain ⟨chart₁, ω₁, hx₀₁, h0₁, hchart₁⟩ := hform.exists_darbouxChart_of_isInteriorPoint hx₀
  obtain ⟨m, L, hL, hLv₀⟩ :=
    ω₁.exists_continuousLinearEquiv_stdSymplecticForm_apply_eq_snd_single
      (mvfderiv_ne_zero_of_eval₂_eq hform.isNondegenerate hv₀ (hchart₁ x₀ hx₀₁ v₀))
  obtain ⟨hx₀', h0', hderiv, hpull⟩ := trans_toDiffeomorph_darboux hx₀₁ h0₁ hchart₁ L hL
  refine ⟨m, _, hx₀', h0', ?_, hpull⟩
  rw [hderiv x₀ hx₀', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hLv₀]

/-- *Standard Euclidean Darboux coordinates straightening a nonzero tangent vector to
$`(\operatorname{single}(0, 1), 0)` at an interior point.* -/
theorem IsSymplectic.exists_standardDarbouxChart_fst_single_of_isInteriorPoint
    {form : SmoothTwoForm I M} (hform : form.IsSymplectic) {x₀ : M}
    (hx₀ : I.IsInteriorPoint x₀) {v₀ : TangentSpace I x₀} (hv₀ : v₀ ≠ 0) :
    ∃ (m : ℕ) (chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) M
      (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) ∞),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      mvfderiv I chart x₀ v₀ = (EuclideanSpace.single 0 1, 0) ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w =
          stdSymplecticForm (mvfderiv I chart x v) (mvfderiv I chart x w) := by
  obtain ⟨chart₁, ω₁, hx₀₁, h0₁, hchart₁⟩ := hform.exists_darbouxChart_of_isInteriorPoint hx₀
  obtain ⟨m, L, hL, hLv₀⟩ :=
    ω₁.exists_continuousLinearEquiv_stdSymplecticForm_apply_eq_fst_single
      (mvfderiv_ne_zero_of_eval₂_eq hform.isNondegenerate hv₀ (hchart₁ x₀ hx₀₁ v₀))
  obtain ⟨hx₀', h0', hderiv, hpull⟩ := trans_toDiffeomorph_darboux hx₀₁ h0₁ hchart₁ L hL
  refine ⟨m, _, hx₀', h0', ?_, hpull⟩
  rw [hderiv x₀ hx₀', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hLv₀]

section Boundaryless

variable [BoundarylessManifold I M]

/-- *Darboux's theorem.* Around every point {lean}`x₀` of a finite-dimensional boundaryless
symplectic manifold {lean}`(M, form)`, there are a smooth partial diffeomorphism
$`\operatorname{chart}` into {lean}`E` with $`x_0 \in \operatorname{source}(\operatorname{chart})`
and $`\operatorname{chart}(x_0) = 0` and a constant symplectic form $`\operatorname{form}_0` on
{lean}`E` whose pullback by {name}`mvfderiv` with {lean}`I` and $`\operatorname{chart}` equals
{lean}`form` on $`\operatorname{source}(\operatorname{chart})`. -/
theorem IsSymplectic.exists_darbouxChart
    {form : SmoothTwoForm I M} (hform : form.IsSymplectic) (x₀ : M) :
    ∃ (chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (form₀ : SymplecticForm E),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w = form₀ (mvfderiv I chart x v) (mvfderiv I chart x w) :=
  hform.exists_darbouxChart_of_isInteriorPoint BoundarylessManifold.isInteriorPoint

/-- *Darboux charts with a prescribed differential.* On a boundaryless manifold, let {lean}`form` be
a closed two-form and $`L : T_{x_0} M \simeq W` a continuous linear isomorphism carrying a
symplectic form {lean}`form₀` of {lean}`W` to {lean}`form` at {lean}`x₀`. Then there is a centered
smooth partial diffeomorphism into {lean}`W` with differential {lean}`L` at {lean}`x₀`, pulling
{lean}`form₀` back to {lean}`form` on its source. -/
theorem exists_darbouxChart_mvfderiv_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {form : SmoothTwoForm I M} (hcl : form.IsClosed) (x₀ : M) (form₀ : SymplecticForm W)
    (L : TangentSpace I x₀ ≃L[ℝ] W) (hL : ∀ v w, form₀ (L v) (L w) = form.eval₂ x₀ v w) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞,
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧ mvfderiv I chart x₀ = L ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w = form₀ (mvfderiv I chart x v) (mvfderiv I chart x w) :=
  exists_darbouxChart_mvfderiv_eq_of_isInteriorPoint hcl BoundarylessManifold.isInteriorPoint
    form₀ L hL

/-- *Darboux's theorem for a prescribed model symplectic form on a space of the same dimension.* Let
{lean}`W` be a finite-dimensional real normed space of the dimension of the model space {lean}`E`.
Around every point {lean}`x₀` of a boundaryless symplectic manifold {lean}`(M, form)` and for any
symplectic form {lean}`form₀` on {lean}`W`, there is a centered smooth partial diffeomorphism into
{lean}`W` pulling {lean}`form₀` back to {lean}`form`. -/
theorem IsSymplectic.exists_darbouxChart_of_symplecticForm_of_finrank_eq {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hW : Module.finrank ℝ W = Module.finrank ℝ E) {form : SmoothTwoForm I M}
    (hform : form.IsSymplectic) (form₀ : SymplecticForm W) (x₀ : M) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞,
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w = form₀ (mvfderiv I chart x v) (mvfderiv I chart x w) :=
  hform.exists_darbouxChart_of_symplecticForm_of_finrank_eq_of_isInteriorPoint hW form₀
    BoundarylessManifold.isInteriorPoint

/-- *Darboux's theorem for a prescribed model symplectic form.* Around every point {lean}`x₀` of a
finite-dimensional boundaryless symplectic manifold {lean}`(M, form)` and for any symplectic form
{lean}`form₀` on {lean}`E`, there is a centered smooth partial diffeomorphism pulling {lean}`form₀`
back to {lean}`form`. -/
theorem IsSymplectic.exists_darbouxChart_of_symplecticForm
    {form : SmoothTwoForm I M} (hform : form.IsSymplectic) (form₀ : SymplecticForm E) (x₀ : M) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞,
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w = form₀ (mvfderiv I chart x v) (mvfderiv I chart x w) :=
  hform.exists_darbouxChart_of_symplecticForm_of_isInteriorPoint form₀
    BoundarylessManifold.isInteriorPoint

/-- *Darboux charts compatible with an inner product.* Let {lean}`W` be a finite-dimensional real
inner product space of the dimension of the model space {lean}`E`. Around every point {lean}`x₀` of
a boundaryless symplectic manifold {lean}`(M, form)` there are a centred smooth partial
diffeomorphism $`\operatorname{chart}` into {lean}`W`, a constant symplectic form
$`\operatorname{form}_0` on {lean}`W` whose pullback by {name}`mvfderiv` with {lean}`I` and
$`\operatorname{chart}` is {lean}`form` on $`\operatorname{source}(\operatorname{chart})`, and a
constant almost complex structure $`J_0` with
$`\operatorname{form}_0(v, J_0 w) = \langle v, w \rangle`. This is the hypothesis on the constant
data under which the estimates for pseudoholomorphic curves in a symplectic vector space hold, such
as the neck estimate
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck")}`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_annulus`.
-/
theorem IsSymplectic.exists_compatibleDarbouxChart {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (hW : Module.finrank ℝ W = Module.finrank ℝ E)
    {form : SmoothTwoForm I M} (hform : form.IsSymplectic) (x₀ : M) :
    ∃ (chart : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞) (form₀ : SymplecticForm W)
      (J₀ : AlmostComplexStructure W), (∀ v w, form₀ v (J₀ w) = inner ℝ v w) ∧
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w = form₀ (mvfderiv I chart x v) (mvfderiv I chart x w) :=
  hform.exists_compatibleDarbouxChart_of_isInteriorPoint hW BoundarylessManifold.isInteriorPoint

/-- *Standard Euclidean Darboux coordinates.* Around every point {lean}`x₀` of a finite-dimensional
boundaryless symplectic manifold {lean}`(M, form)`, there are $`n : \mathbb{N}` and a smooth partial
diffeomorphism onto an open neighborhood of $`0` in
{forward_lean}`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` pulling
{name}`stdSymplecticForm` back to {lean}`form`. -/
theorem IsSymplectic.exists_standardDarbouxChart
    {form : SmoothTwoForm I M} (hform : form.IsSymplectic) (x₀ : M) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w =
          stdSymplecticForm (mvfderiv I chart x v) (mvfderiv I chart x w) :=
  hform.exists_standardDarbouxChart_of_isInteriorPoint BoundarylessManifold.isInteriorPoint

/-- *Standard Euclidean Darboux coordinates at fixed dimension $`2 \cdot n`.* -/
theorem IsSymplectic.exists_standardDarbouxChart_of_finrank_eq
    {form : SmoothTwoForm I M} (hform : form.IsSymplectic) {n : ℕ}
    (hn : Module.finrank ℝ E = 2 * n) (x₀ : M) :
    ∃ chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞,
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w =
          stdSymplecticForm (mvfderiv I chart x v) (mvfderiv I chart x w) :=
  hform.exists_standardDarbouxChart_of_finrank_eq_of_isInteriorPoint hn
    BoundarylessManifold.isInteriorPoint

/-- *Standard Euclidean Darboux coordinates straightening a nonzero tangent vector to
$`(0, \operatorname{single}(0, 1))`.* -/
theorem IsSymplectic.exists_standardDarbouxChart_snd_single
    {form : SmoothTwoForm I M} (hform : form.IsSymplectic) (x₀ : M)
    {v₀ : TangentSpace I x₀} (hv₀ : v₀ ≠ 0) :
    ∃ (m : ℕ) (chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) M
      (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) ∞),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      mvfderiv I chart x₀ v₀ = (0, EuclideanSpace.single 0 1) ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w =
          stdSymplecticForm (mvfderiv I chart x v) (mvfderiv I chart x w) :=
  hform.exists_standardDarbouxChart_snd_single_of_isInteriorPoint
    BoundarylessManifold.isInteriorPoint hv₀

/-- *Standard Euclidean Darboux coordinates straightening a nonzero tangent vector to
$`(\operatorname{single}(0, 1), 0)`.* -/
theorem IsSymplectic.exists_standardDarbouxChart_fst_single
    {form : SmoothTwoForm I M} (hform : form.IsSymplectic) (x₀ : M)
    {v₀ : TangentSpace I x₀} (hv₀ : v₀ ≠ 0) :
    ∃ (m : ℕ) (chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) M
      (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) ∞),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      mvfderiv I chart x₀ v₀ = (EuclideanSpace.single 0 1, 0) ∧
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w =
          stdSymplecticForm (mvfderiv I chart x v) (mvfderiv I chart x w) :=
  hform.exists_standardDarbouxChart_fst_single_of_isInteriorPoint
    BoundarylessManifold.isInteriorPoint hv₀

end Boundaryless

end Darboux

section PrescribedDifferential

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {K : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold K ∞ N]

/-- *Local symplectomorphisms with a prescribed differential at a point, at interior points.* Let
{lean}`θ` and {lean}`σ` be closed two-forms on {lean}`M` and {lean}`N`, with {lean}`θ` nondegenerate
at an interior point {lean}`x` of {lean}`M`, and let {lean}`y` be an interior point of {lean}`N`.
Every continuous linear isomorphism $`A : T_x M \simeq T_y N` carrying {lean}`σ` to {lean}`θ`,
$`\sigma(A v, A w) = \theta(v, w)`, is the differential at {lean}`x` of a smooth partial
diffeomorphism $`\Phi` from {lean}`M` to {lean}`N` with $`\Phi x = y` which pulls {lean}`σ` back to
{lean}`θ` on its source. This is Darboux's theorem with prescribed value and differential at the
point. -/
theorem exists_partialDiffeomorph_mfderiv_eq_of_isInteriorPoint {θ : SmoothTwoForm I M}
    (hθ : θ.IsClosed) {σ : SmoothTwoForm K N} (hσ : σ.IsClosed) {x : M} {y : N}
    (hx : I.IsInteriorPoint x) (hy : K.IsInteriorPoint y) (hnd : (θ.bilinFormAt x).Nondegenerate)
    (A : TangentSpace I x ≃L[ℝ] TangentSpace K y)
    (hA : ∀ v w, σ.eval₂ y (A v) (A w) = θ.eval₂ x v w) :
    ∃ Φ : PartialDiffeomorph I K M N ∞, x ∈ Φ.source ∧ Φ x = y ∧ (∀ v, mfderiv I K Φ x v = A v) ∧
      θ.IsSymplecticMapOn σ Φ Φ.source := by
  -- The model `F` is finite-dimensional, being isomorphic to `E` through `A`.
  have : FiniteDimensional ℝ F := A.toLinearEquiv.finiteDimensional
  -- `σ` is nondegenerate at `y`, since `A` carries it to the nondegenerate `θ`.
  have hndσ : (σ.bilinFormAt y).Nondegenerate :=
    (nondegenerate_bilinFormAt_iff_of_eval₂_eq A.toLinearEquiv fun v w ↦
      (SmoothForm.bilinFormAt_apply σ y _ _).trans (hA v w)).1 hnd
  -- A Darboux chart `κN` at `y`, with constant form `ω₀` and differential `D` at `y`.
  obtain ⟨κN, ω₀, hyN, h0N, hκN⟩ :=
    exists_darbouxChart_of_nondegenerate_of_isInteriorPoint hσ hndσ hy
  obtain ⟨D, hD⟩ := κN.isInvertible_mvfderiv (by simp) hyN
  have hDv (u : TangentSpace K y) : mvfderiv K κN y u = D u := (DFunLike.congr_fun hD u).symm
  -- A Darboux chart `κM` at `x` into `F` with differential `D ∘ A`, pulling back the same `ω₀`.
  obtain ⟨κM, hxM, h0M, hdM, hκM⟩ := exists_darbouxChart_mvfderiv_eq_of_isInteriorPoint hθ hx ω₀
    (A.trans D) fun v w ↦ by
      rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply, ← hDv, ← hDv]
      exact (hκN y hyN (A v) (A w)).symm.trans (hA v w)
  have h0 : κM x = κN y := h0M.trans h0N.symm
  let Φ := κM.trans κN.symm
  have hxΦ : x ∈ Φ.source := by
    rw [PartialDiffeomorph.trans_source]
    exact ⟨hxM, by rw [Set.mem_preimage, h0]; exact κN.map_source hyN⟩
  -- On the source of `Φ = κN⁻¹ ∘ κM`, the chain rule gives `dκN ∘ dΦ = dκN ∘ dκN⁻¹ ∘ dκM = dκM`.
  have hκ (z : M) (hz : z ∈ Φ.source) (u : TangentSpace I z) :
      mvfderiv K κN (Φ z) (mfderiv I K Φ z u) = mvfderiv I κM z u := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      NormedSpace.fromTangentSpace_apply, PartialDiffeomorph.mfderiv_trans _ _ (by simp) hz]
    exact κN.mfderiv_apply_mfderiv_symm_apply (by simp) hz.2 _
  have hΦx : Φ x = y := by
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply, h0]
    exact κN.left_inv hyN
  refine ⟨Φ, hxΦ, hΦx, fun v ↦ ?_, isSymplecticMapOn_iff.2 fun z hz v w ↦ ?_⟩
  · -- `dΦ_x v` and `A v` have the same image `D (A v)` under the injective differential of `κN`
    -- at `Φ x = y`.
    have key : ∀ (p : N) (_ : p = y) (a : TangentSpace K p),
        mvfderiv K κN p a = mvfderiv K κN y (A v) → a = A v := by
      rintro p rfl a h
      exact (κN.bijective_mvfderiv (by simp) hyN).1 h
    refine key _ hΦx _ ?_
    rw [hκ x hxΦ, hdM, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply, hDv]
  · have hmem : Φ z ∈ κN.source := (Φ.map_source hz).1
    rw [hκN (Φ z) hmem, hκ z hz, hκ z hz]
    exact (hκM z hz.1 v w).symm

/-- *Local symplectomorphisms with a prescribed differential at a point, characterized, at interior
points.* Let {lean}`θ` and {lean}`σ` be closed two-forms on {lean}`M` and {lean}`N`, with {lean}`θ`
nondegenerate at an interior point {lean}`x` of {lean}`M`, and let {lean}`y` be an interior point of
{lean}`N`. A continuous linear isomorphism $`A : T_x M \simeq T_y N` is the differential at
{lean}`x` of a smooth partial diffeomorphism $`\Phi` from {lean}`M` to {lean}`N` with $`\Phi x = y`
pulling {lean}`σ` back to {lean}`θ` on its source exactly when it carries {lean}`σ` to {lean}`θ`. -/
theorem exists_partialDiffeomorph_mfderiv_eq_iff_of_isInteriorPoint {θ : SmoothTwoForm I M}
    (hθ : θ.IsClosed) {σ : SmoothTwoForm K N} (hσ : σ.IsClosed) {x : M} {y : N}
    (hx : I.IsInteriorPoint x) (hy : K.IsInteriorPoint y) (hnd : (θ.bilinFormAt x).Nondegenerate)
    (A : TangentSpace I x ≃L[ℝ] TangentSpace K y) :
    (∃ Φ : PartialDiffeomorph I K M N ∞, x ∈ Φ.source ∧ Φ x = y ∧
      (∀ v, mfderiv I K Φ x v = A v) ∧ θ.IsSymplecticMapOn σ Φ Φ.source) ↔
      ∀ v w, σ.eval₂ y (A v) (A w) = θ.eval₂ x v w := by
  refine ⟨fun ⟨Φ, hxΦ, hΦx, hd, hΦ⟩ v w ↦ ?_,
    exists_partialDiffeomorph_mfderiv_eq_of_isInteriorPoint hθ hσ hx hy hnd A⟩
  subst hΦx
  rw [← hd v, ← hd w]
  exact hΦ.apply hxΦ v w

section Boundaryless

variable [BoundarylessManifold I M] [BoundarylessManifold K N]

/-- *Local symplectomorphisms with a prescribed differential at a point.* Let {lean}`θ` and
{lean}`σ` be closed two-forms on boundaryless manifolds {lean}`M` and {lean}`N`, with {lean}`θ`
nondegenerate at {lean}`x`. Every continuous linear isomorphism $`A : T_x M \simeq T_y N` carrying
{lean}`σ` to {lean}`θ` is the differential at {lean}`x` of a smooth partial diffeomorphism $`\Phi`
from {lean}`M` to {lean}`N` with $`\Phi x = y` which pulls {lean}`σ` back to {lean}`θ` on its
source. -/
theorem exists_partialDiffeomorph_mfderiv_eq {θ : SmoothTwoForm I M} (hθ : θ.IsClosed)
    {σ : SmoothTwoForm K N} (hσ : σ.IsClosed) {x : M} {y : N}
    (hnd : (θ.bilinFormAt x).Nondegenerate) (A : TangentSpace I x ≃L[ℝ] TangentSpace K y)
    (hA : ∀ v w, σ.eval₂ y (A v) (A w) = θ.eval₂ x v w) :
    ∃ Φ : PartialDiffeomorph I K M N ∞, x ∈ Φ.source ∧ Φ x = y ∧ (∀ v, mfderiv I K Φ x v = A v) ∧
      θ.IsSymplecticMapOn σ Φ Φ.source :=
  exists_partialDiffeomorph_mfderiv_eq_of_isInteriorPoint hθ hσ
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint hnd A hA

/-- *Local symplectomorphisms with a prescribed differential at a point, characterized.* On
boundaryless manifolds, with {lean}`θ` nondegenerate at {lean}`x`, a continuous linear isomorphism
$`A : T_x M \simeq T_y N` is the differential at {lean}`x` of a smooth partial diffeomorphism
$`\Phi` with $`\Phi x = y` pulling {lean}`σ` back to {lean}`θ` on its source exactly when it carries
{lean}`σ` to {lean}`θ`. -/
theorem exists_partialDiffeomorph_mfderiv_eq_iff {θ : SmoothTwoForm I M} (hθ : θ.IsClosed)
    {σ : SmoothTwoForm K N} (hσ : σ.IsClosed) {x : M} {y : N}
    (hnd : (θ.bilinFormAt x).Nondegenerate) (A : TangentSpace I x ≃L[ℝ] TangentSpace K y) :
    (∃ Φ : PartialDiffeomorph I K M N ∞, x ∈ Φ.source ∧ Φ x = y ∧
      (∀ v, mfderiv I K Φ x v = A v) ∧ θ.IsSymplecticMapOn σ Φ Φ.source) ↔
      ∀ v w, σ.eval₂ y (A v) (A w) = θ.eval₂ x v w :=
  exists_partialDiffeomorph_mfderiv_eq_iff_of_isInteriorPoint hθ hσ
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint hnd A

end Boundaryless

end PrescribedDifferential

end SmoothTwoForm

end TauCeti

end
