/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.MaximumPrinciple
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The maximum principle for $`J`-holomorphic curves in an almost complex manifold

Let $`M` be a manifold without boundary carrying a smooth almost complex structure $`J`, a one-form
$`\alpha` and a function $`\rho : M \to \mathbb{R}` with

$`d\rho \circ J = -\alpha`.

On the cylindrical end of a Liouville completion, $`\rho` is the radial coordinate and $`\alpha` the
Liouville primitive, and this is the condition that $`J` is of contact type. A map
$`u : \mathbb{C} \to M`, with $`s + i t` the coordinate on $`\mathbb{C}`, is $`J`-holomorphic when
it solves the Cauchy--Riemann equation $`\partial_t u = J_z(u) \, \partial_s u`, written here with
the manifold derivative of $`u`. The almost complex structure $`J_z` may depend on the point $`z` of
the domain, with no regularity in $`z`, as for continuation strips and parametrized families of
Floer strips. For such a curve

$`\Delta(\rho \circ u) = d\alpha(\partial_s u, \partial_t u) = d\alpha(\partial_s u, J \, \partial_s u)`

({forward}`TauCeti.Pseudoholomorphic.laplacian_comp_eq_of_mvfderiv_comp_eq_neg`), so $`\rho \circ u`
is subharmonic where $`d\alpha` tames $`J`
({forward}`TauCeti.Pseudoholomorphic.laplacian_comp_nonneg_of_mvfderiv_comp_eq_neg`). The proof
reads $`u`, $`\rho`, $`\alpha` and $`J` in the extended chart at $`u(z)` and applies the computation
in local coordinates, {name}`TauCeti.JHolomorphic.laplacian_comp_eq_of_fderiv_comp_eq_neg`; the
exterior derivative of $`\alpha` at $`u(z)` is computed in that same chart.

The weak maximum principle then confines $`J`-holomorphic curves to $`\{\rho \le R\}` when the
conditions above hold on $`\{\rho > R\}`: a curve on a compact domain whose boundary is mapped into
$`\{\rho \le R\}` ({forward}`TauCeti.Pseudoholomorphic.comp_le_of_comp_le_frontier`), and a strip
$`\mathbb{R} \times [0, 1]` whose two boundary lines and two ends $`|\mathfrak{R} z| \ge T` are
mapped into $`\{\rho \le R\}`
({forward}`TauCeti.Pseudoholomorphic.comp_le_of_comp_le_strip_boundary_of_comp_le_ends`).

The boundary lines of a strip need not stay in $`\{\rho \le R\}`. On the cylindrical end, a
Lagrangian which is cylindrical at infinity is tangent to the Liouville field, so the Liouville
primitive $`\alpha` vanishes on it. If a boundary line of the strip is mapped into such a
Lagrangian, then $`\partial_s u` is tangent to it, and the Cauchy--Riemann equation gives the
Neumann condition $`\partial_t(\rho \circ u) = d\rho(J \, \partial_s u) = -\alpha(\partial_s u) = 0`
along that line, which excludes a maximum of $`\rho \circ u` above $`R` on the boundary. So a strip
whose ends lie in $`\{\rho \le R\}` lies in $`\{\rho \le R\}` when its boundary lines move, outside
$`\{\rho \le R\}`, only in directions on which $`\alpha` vanishes
({forward}`TauCeti.Pseudoholomorphic.comp_le_of_neumann_of_comp_le_strip_ends`), in particular when
each boundary line is mapped into a set on whose tangent cones {name}`TauCeti.mtangentConeAt` the
form $`\alpha` vanishes outside $`\{\rho \le R\}`
({forward}`TauCeti.Pseudoholomorphic.comp_le_of_mapsTo_of_comp_le_strip_ends`). Along the boundary
lines $`u` is only asked to have a derivative within the closed strip, as a solution smooth up to
the boundary does.

These are the manifold forms of the statements in local coordinates in
{module}`TauCeti.Geometry.Symplectic.JHolomorphic.MaximumPrinciple`. The curve need only be $`C^2`
and solve the Cauchy--Riemann equation at the points which it maps into $`\{\rho > R\}`, so the
statements apply to Floer strips whose Hamiltonian vector fields vanish on $`\{\rho > R\}`.

The results live in the organisational namespace TauCeti.Pseudoholomorphic, the manifold
counterpart of TauCeti.JHolomorphic (see
{module -checked}`TauCeti.Geometry.Symplectic.Manifold.JHolomorphic` for the naming).

## Main results

* {forward}`TauCeti.Pseudoholomorphic.laplacian_comp_eq_of_mvfderiv_comp_eq_neg`:
  $`\Delta(\rho \circ u) = d\alpha(\partial_s u, \partial_t u)` for a $`J`-holomorphic curve when
  $`d\rho \circ J = -\alpha`.
* {forward}`TauCeti.Pseudoholomorphic.laplacian_comp_nonneg_of_mvfderiv_comp_eq_neg`: if moreover
  $`d\alpha` tames $`J`, then $`\rho \circ u` is subharmonic.
* {forward}`TauCeti.Pseudoholomorphic.comp_le_of_comp_le_frontier`: a $`J`-holomorphic curve on a
  compact domain with boundary in $`\{\rho \le R\}` lies in $`\{\rho \le R\}`.
* {forward}`TauCeti.Pseudoholomorphic.comp_le_of_comp_le_strip_boundary_of_comp_le_ends`: the same
  for a strip whose boundary lines and ends lie in $`\{\rho \le R\}`.
* {forward}`TauCeti.Pseudoholomorphic.comp_le_of_neumann_of_comp_le_strip_ends`: the same for a
  strip whose ends lie in $`\{\rho \le R\}` and whose boundary lines satisfy
  $`\alpha(\partial_s u) = 0` outside $`\{\rho \le R\}`.
* {forward}`TauCeti.Pseudoholomorphic.comp_le_of_mapsTo_of_comp_le_strip_ends`: the same for a strip
  whose ends lie in $`\{\rho \le R\}` and whose boundary lines are mapped into sets on whose tangent
  cones $`\alpha` vanishes outside $`\{\rho \le R\}`, such as exact Lagrangians cylindrical at
  infinity.

## References

* M. Abouzaid and P. Seidel, _An open string analogue of Viterbo functoriality_, Geom. Topol.
  *14* (2010), 627--718; arXiv:0712.3177v2, Lemma 7.2 (the maximum principle for the radial
  coordinate on the cylindrical end).
-/

public section

namespace TauCeti.Pseudoholomorphic

open InnerProductSpace Laplacian Filter Topology Complex Set Bundle
open scoped _root_.Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {J : ℂ → SmoothAlmostComplexStructure I M} {α : RoughForm I M ℝ 1}
  {ρ : M → ℝ} {u : ℂ → M} {z : ℂ}

/-- *The Laplacian of {lean}`ρ` along a {lean}`J`-holomorphic curve in a manifold.* Let
$`u : \mathbb{C} \to M` be $`C^2` at {lean}`z` and solve the Cauchy--Riemann equation
$`\partial_t u = J_w(u) \, \partial_s u` near {lean}`z`, for a family of almost complex structures
$`J_w` depending on the point $`w` of the domain. Let {lean}`α` be a one-form differentiable at
{lean}`u z` and {lean}`ρ` a function $`C^2` at {lean}`u z` with $`d\rho \circ J_w = -\alpha` at
$`u(w)` for $`w` near {lean}`z`. Then

$`\Delta(\rho \circ u)(z) = d\alpha(\partial_s u, \partial_t u)`.

No regularity of $`J_w` in $`w` is needed. -/
theorem laplacian_comp_eq_of_mvfderiv_comp_eq_neg
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hCR : ∀ᶠ w in 𝓝 z,
      mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ) = J w (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)))
    (hρ : ContMDiffAt I 𝓘(ℝ) 2 ρ (u z))
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) (u z))
    (hρJ : ∀ᶠ w in 𝓝 z, ∀ v, mvfderiv I ρ (u w) (J w (u w) v) = -α (u w) ![v]) :
    Δ (ρ ∘ u) z = mextDeriv α (u z)
      ![mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ)] := by
  -- Read `u`, `ρ`, `J` and `α` in the extended chart `φ` at `u z`, check the hypotheses of the
  -- computation in local coordinates `JHolomorphic.laplacian_comp_eq_of_fderiv_comp_eq_neg`, and
  -- identify its right-hand side with `mextDeriv α`, which is computed in that same chart.
  -- `L` turns a one-form `E [⋀^Fin 1]→L[ℝ] ℝ` into a linear form `E →L[ℝ] ℝ`.
  let L : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap
  have hL (a : E [⋀^Fin 1]→L[ℝ] ℝ) (v : E) : L a v = a (fun _ ↦ v) := by
    simp [L, ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply]
  have hrange : range I = univ := I.range_eq_univ
  have hsrc : ∀ᶠ w in 𝓝 z, u w ∈ (extChartAt I (u z)).source :=
    hu.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (u z))
  -- Regularity of the coordinate expressions.
  have huc : ContDiffAt ℝ 2 (extChartAt I (u z) ∘ u) z :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt (x := u z)).comp z hu)
  have hρc : ContDiffAt ℝ 2 (ρ ∘ (extChartAt I (u z)).symm) (extChartAt I (u z) (u z)) := by
    have h := contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := 2) (u z)
    rw [hrange, contMDiffWithinAt_univ] at h
    exact contMDiffAt_iff_contDiffAt.1 (hρ.comp_of_eq h (extChartAt_to_inv (u z)))
  have hω : DifferentiableAt ℝ (α.inChartAt (u z)) ((extChartAt I (u z) ∘ u) z) :=
    α.differentiableAt_inChartAt hα
  -- The three identities of the computation in local coordinates, for the structures `J_w` read
  -- in the chart at `u z`.
  have hJsq : ∀ᶠ w in 𝓝 z, ∀ v, (J w).inChart (u z) ((extChartAt I (u z) ∘ u) w)
      ((J w).inChart (u z) ((extChartAt I (u z) ∘ u) w) v) = -v := by
    filter_upwards [hsrc] with w hw v
    exact (J w).inChart_inChart (u z) ((extChartAt I (u z)).map_source hw) v
  have hCRc : ∀ᶠ w in 𝓝 z, fderiv ℝ (extChartAt I (u z) ∘ u) w Complex.I =
      (J w).inChart (u z) ((extChartAt I (u z) ∘ u) w)
        (fderiv ℝ (extChartAt I (u z) ∘ u) w 1) := by
    filter_upwards [hCR, hsrc, ContMDiffAt.eventually_mdifferentiableAt hu two_ne_zero]
      with w hw hws hwd
    exact (J w).fderiv_extChartAt_comp_apply_eq_inChart (u z) hwd.continuousAt hws hw
  have hρJc : ∀ᶠ w in 𝓝 z,
      (fderiv ℝ (ρ ∘ (extChartAt I (u z)).symm) ((extChartAt I (u z) ∘ u) w)).comp
        ((J w).inChart (u z) ((extChartAt I (u z) ∘ u) w)) =
        -L (α.inChartAt (u z) ((extChartAt I (u z) ∘ u) w)) := by
    filter_upwards [hsrc, huc.continuousAt.eventually ((hρc.eventually (by simp)).mono
      fun e he ↦ he.differentiableAt (by norm_num)), hρJ] with w hws hed hJ
    have he := (extChartAt I (u z)).map_source hws
    ext v
    rw [ContinuousLinearMap.comp_apply, neg_apply, hL, Function.comp_apply,
      (J w).fderiv_comp_extChartAt_symm_inChart_apply (u z) he hed,
      (extChartAt I (u z)).left_inv hws, hJ, RoughForm.inChartAt_apply,
      (extChartAt I (u z)).left_inv hws]
    congr 2
    funext i
    fin_cases i
    rfl
  -- The computation in the chart, transported back.
  have hloc := JHolomorphic.laplacian_comp_eq_of_fderiv_comp_eq_neg
    (J := fun w ↦ (J w).inChart (u z)) huc hCRc hρc (L.differentiableAt.comp _ hω) hJsq hρJc
  have heq : ρ ∘ u =ᶠ[𝓝 z] (ρ ∘ (extChartAt I (u z)).symm) ∘ (extChartAt I (u z) ∘ u) := by
    filter_upwards [hsrc] with w hw
    simp only [Function.comp_apply, (extChartAt I (u z)).left_inv hw]
  have hDα (a b : E) :
      fderiv ℝ (L ∘ α.inChartAt (u z)) ((extChartAt I (u z) ∘ u) z) a b =
        fderiv ℝ (α.inChartAt (u z)) (extChartAt I (u z) (u z)) a (fun _ ↦ b) := by
    rw [(L.hasFDerivAt.comp _ hω.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hL]
    -- The base points `(φ ∘ u) z` and `φ (u z)` agree by `Function.comp_apply`.
    rfl
  -- The chart at `u z` has the identity as derivative there.
  have hD₀ (v : ℂ) : fderiv ℝ (extChartAt I (u z) ∘ u) z v = mfderiv 𝓘(ℝ, ℂ) I u z v := by
    rw [hu.continuousAt.fderiv_extChartAt_comp_apply
      (mem_extChartAt_source (u z)), mfderiv_extChartAt_self]
    -- The identity of the tangent space at `u z` applied to `mfderiv u z v`.
    rfl
  have hR (a b : E) : mextDeriv α (u z) ![a, b] =
      fderiv ℝ (α.inChartAt (u z)) (extChartAt I (u z) (u z)) a (fun _ ↦ b) -
        fderiv ℝ (α.inChartAt (u z)) (extChartAt I (u z) (u z)) b (fun _ ↦ a) := by
    rw [mextDeriv_eq_extDeriv_inChartAt]
    exact extDeriv_apply_pair _ _ _
  rw [(laplacian_congr_nhds heq).self_of_nhds, hloc, hDα, hDα, hD₀, hD₀]
  exact (hR _ _).symm

/-- *The radial coordinate is subharmonic along a {lean}`J`-holomorphic curve in a manifold.* Under
the hypotheses of {name}`TauCeti.Pseudoholomorphic.laplacian_comp_eq_of_mvfderiv_comp_eq_neg`, if
the exterior derivative $`d\alpha` tames $`J_z` at {lean}`u z`, that is $`d\alpha(v, J_z v) \ge 0`
for every $`v`, then $`\Delta(\rho \circ u)(z) \ge 0`. -/
theorem laplacian_comp_nonneg_of_mvfderiv_comp_eq_neg (hu : ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hCR : ∀ᶠ w in 𝓝 z,
      mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ) = J w (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)))
    (hρ : ContMDiffAt I 𝓘(ℝ) 2 ρ (u z))
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) (u z))
    (hρJ : ∀ᶠ w in 𝓝 z, ∀ v, mvfderiv I ρ (u w) (J w (u w) v) = -α (u w) ![v])
    (htame : ∀ v, 0 ≤ mextDeriv α (u z) ![v, J z (u z) v]) :
    0 ≤ Δ (ρ ∘ u) z := by
  rw [laplacian_comp_eq_of_mvfderiv_comp_eq_neg hu hCR hρ hα hρJ, hCR.self_of_nhds]
  exact htame _

/-- $`\rho \circ u` is $`C^2` and subharmonic at a point of an open set {lean}`U` at which it
exceeds {lean}`R`, provided {lean}`u` is $`C^2` and {lean}`J`-holomorphic at the points of {lean}`U`
which it maps into $`\{\rho > R\}`, and the hypotheses of the maximum principle hold on
$`\{\rho > R\}` for every $`J_w`. -/
private theorem contDiffAt_and_laplacian_nonneg {R : ℝ} {U : Set ℂ} (hU : IsOpen U) (hz : z ∈ U)
    (hu : ∀ z ∈ U, R < ρ (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hCR : ∀ z ∈ U, R < ρ (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) = J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (hρ : ∀ x, R < ρ x → ContMDiffAt I 𝓘(ℝ) 2 ρ x)
    (hα : ∀ x, R < ρ x → MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hρJ : ∀ w x, R < ρ x → ∀ v, mvfderiv I ρ x (J w x v) = -α x ![v])
    (htame : ∀ w x, R < ρ x → ∀ v, 0 ≤ mextDeriv α x ![v, J w x v]) (hRz : R < ρ (u z)) :
    ContDiffAt ℝ 2 (ρ ∘ u) z ∧ 0 ≤ Δ (ρ ∘ u) z := by
  have hf : ContDiffAt ℝ 2 (ρ ∘ u) z :=
    contMDiffAt_iff_contDiffAt.1 ((hρ _ hRz).comp z (hu z hz hRz))
  -- Near `z` the curve stays in `U` and in `{ρ > R}`, where it solves the equation.
  have hnear : ∀ᶠ y in 𝓝 z, y ∈ U ∧ R < ρ (u y) :=
    Filter.Eventually.and (hU.mem_nhds hz) (hf.continuousAt.eventually (lt_mem_nhds hRz))
  exact ⟨hf, laplacian_comp_nonneg_of_mvfderiv_comp_eq_neg (hu z hz hRz)
    (hnear.mono fun y hy ↦ hCR y hy.1 hy.2) (hρ _ hRz) (hα _ hRz)
    (hnear.mono fun y hy ↦ hρJ y (u y) hy.2) (htame z (u z) hRz)⟩

/-- *The maximum principle for {lean}`J`-holomorphic curves in a manifold.* Let $`J_w` be a family
of almost complex structures depending on the point $`w` of the domain. Suppose that on the region
$`\{\rho > R\}` the function {lean}`ρ` is $`C^2`, and for every $`w`, $`d\rho \circ J_w = -\alpha`
for a one-form {lean}`α` differentiable there, and $`d\alpha` tames $`J_w`. Let
$`K \subseteq \mathbb{C}` be compact, with $`\rho \circ u` continuous on {lean}`K`, and let
{lean}`u` be $`C^2` and solve $`\partial_t u = J_w(u) \, \partial_s u` at the points $`w` of the
interior of {lean}`K` which it maps into $`\{\rho > R\}`. If {lean}`u` maps the frontier of
{lean}`K` into $`\{\rho \le R\}`, then it maps all of {lean}`K` into $`\{\rho \le R\}`. -/
theorem comp_le_of_comp_le_frontier {R : ℝ} {K : Set ℂ} (hK : IsCompact K)
    (hf : ContinuousOn (ρ ∘ u) K)
    (hu : ∀ z ∈ interior K, R < ρ (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hCR : ∀ z ∈ interior K, R < ρ (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) = J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (hρ : ∀ x, R < ρ x → ContMDiffAt I 𝓘(ℝ) 2 ρ x)
    (hα : ∀ x, R < ρ x → MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hρJ : ∀ w x, R < ρ x → ∀ v, mvfderiv I ρ x (J w x v) = -α x ![v])
    (htame : ∀ w x, R < ρ x → ∀ v, 0 ≤ mextDeriv α x ![v, J w x v])
    (hbdry : ∀ z ∈ frontier K, ρ (u z) ≤ R) (hz : z ∈ K) : ρ (u z) ≤ R :=
  le_of_laplacian_nonneg_of_lt_le_frontier hK hf
    (fun _ hw hRw ↦ (contDiffAt_and_laplacian_nonneg isOpen_interior hw hu hCR hρ hα hρJ htame
      hRw).1)
    (fun _ hw hRw ↦ (contDiffAt_and_laplacian_nonneg isOpen_interior hw hu hCR hρ hα hρJ htame
      hRw).2)
    (fun w hw ↦ hbdry w hw) hz

/-- *No escape for strips in a manifold with Neumann boundary conditions.* Let $`J_w` be a family of
almost complex structures depending on the point $`w` of the strip. Suppose that on the region
$`\{\rho > R\}` the function {lean}`ρ` is $`C^2`, and for every $`w`, $`d\rho \circ J_w = -\alpha`
for a one-form {lean}`α` differentiable there, and $`d\alpha` tames $`J_w`. Let $`\rho \circ u` be
continuous on the closed strip $`\mathbb{R} \times [0, 1]`, let {lean}`u` be $`C^2` and solve
$`\partial_t u = J_w(u) \, \partial_s u` at the points $`w` of the open strip
$`\mathbb{R} \times (0, 1)` which it maps into $`\{\rho > R\}`, and suppose that {lean}`u` maps the
two ends $`|\mathfrak{R} z| \ge T` of the strip into $`\{\rho \le R\}`. Suppose that at every point
{lean}`z` of a boundary line $`\mathfrak{I} z = 0` or $`\mathfrak{I} z = 1` which {lean}`u` maps
into $`\{\rho > R\}`, the map {lean}`u` has a derivative {lean}`Du z` within the closed strip
satisfying the Cauchy--Riemann equation {lean}`Du z Complex.I = J z (u z) (Du z 1)`, and {lean}`α`
vanishes on its boundary direction {lean}`Du z 1`. Then {lean}`u` maps the whole strip into
$`\{\rho \le R\}`. -/
theorem comp_le_of_neumann_of_comp_le_strip_ends {R T : ℝ}
    {Du : (z : ℂ) → ℂ →L[ℝ] TangentSpace I (u z)}
    (hf : ContinuousOn (ρ ∘ u) (univ ×ℂ Icc 0 1))
    (hu : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < ρ (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hCR : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < ρ (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) = J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (hρ : ∀ x, R < ρ x → ContMDiffAt I 𝓘(ℝ) 2 ρ x)
    (hα : ∀ x, R < ρ x → MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hρJ : ∀ w x, R < ρ x → ∀ v, mvfderiv I ρ x (J w x v) = -α x ![v])
    (htame : ∀ w x, R < ρ x → ∀ v, 0 ≤ mextDeriv α x ![v, J w x v])
    (hDu : ∀ z : ℂ, (z.im = 0 ∨ z.im = 1) → R < ρ (u z) →
      HasMFDerivWithinAt 𝓘(ℝ, ℂ) I u (univ ×ℂ Icc 0 1) z (Du z))
    (hCRbdry : ∀ z : ℂ, (z.im = 0 ∨ z.im = 1) → R < ρ (u z) →
      Du z (Complex.I : ℂ) = J z (u z) (Du z 1))
    (hαbdry : ∀ z : ℂ, (z.im = 0 ∨ z.im = 1) → R < ρ (u z) → α (u z) ![Du z 1] = 0)
    (hends : ∀ z : ℂ, T ≤ |z.re| → 0 ≤ z.im → z.im ≤ 1 → ρ (u z) ≤ R)
    (hz₀ : 0 ≤ z.im) (hz₁ : z.im ≤ 1) : ρ (u z) ≤ R := by
  have hU : IsOpen {w : ℂ | 0 < w.im ∧ w.im < 1} :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  have hint (w : ℂ) (h₀ : 0 < w.im) (h₁ : w.im < 1) (hRw : R < ρ (u w)) :=
    contDiffAt_and_laplacian_nonneg hU (z := w) ⟨h₀, h₁⟩ (fun y hy ↦ hu y hy.1 hy.2)
      (fun y hy ↦ hCR y hy.1 hy.2) hρ hα hρJ htame hRw
  -- Along a boundary line outside `{ρ ≤ R}`, `∂ₜ(ρ ∘ u) = dρ(J ∂ₛu) = -α(∂ₛu) = 0`.
  refine le_of_laplacian_nonneg_of_neumann_of_le_ends
    (f' := fun w ↦ (mvfderiv I ρ (u w)).comp (Du w)) hf
    (fun w h₀ h₁ hRw ↦ (hint w h₀ h₁ hRw).1) (fun w h₀ h₁ hRw ↦ (hint w h₀ h₁ hRw).2)
    (fun w hw hRw ↦ ?_) (fun w hw hRw ↦ ?_) hends hz₀ hz₁
  · exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      ((((hρ _ hRw).mdifferentiableAt two_ne_zero).hasMFDerivAt).comp_hasMFDerivWithinAt w
        (hDu w hw hRw))
  · rw [ContinuousLinearMap.comp_apply, hCRbdry w hw hRw, hρJ w _ hRw, hαbdry w hw hRw, neg_zero]

/-- *No escape for strips in a manifold.* Let $`J_w` be a family of almost complex structures
depending on the point $`w` of the strip. Suppose that on the region $`\{\rho > R\}` the function
{lean}`ρ` is $`C^2`, and for every $`w`, $`d\rho \circ J_w = -\alpha` for a one-form {lean}`α`
differentiable there, and $`d\alpha` tames $`J_w`. Let $`\rho \circ u` be continuous on the closed
strip $`\mathbb{R} \times [0, 1]`, and let {lean}`u` be $`C^2` and solve
$`\partial_t u = J_w(u) \, \partial_s u` at the points $`w` of the open strip
$`\mathbb{R} \times (0, 1)` which it maps into $`\{\rho > R\}`. If {lean}`u` maps both boundary
lines $`\mathfrak{I} z = 0` and $`\mathfrak{I} z = 1` into $`\{\rho \le R\}`, and also the two ends
$`|\mathfrak{R} z| \ge T` of the strip for some {lean}`T`, then {lean}`u` maps the whole strip into
$`\{\rho \le R\}`. -/
theorem comp_le_of_comp_le_strip_boundary_of_comp_le_ends {R T : ℝ}
    (hf : ContinuousOn (ρ ∘ u) (univ ×ℂ Icc 0 1))
    (hu : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < ρ (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hCR : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < ρ (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) = J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (hρ : ∀ x, R < ρ x → ContMDiffAt I 𝓘(ℝ) 2 ρ x)
    (hα : ∀ x, R < ρ x → MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hρJ : ∀ w x, R < ρ x → ∀ v, mvfderiv I ρ x (J w x v) = -α x ![v])
    (htame : ∀ w x, R < ρ x → ∀ v, 0 ≤ mextDeriv α x ![v, J w x v])
    (h₀ : ∀ z : ℂ, z.im = 0 → ρ (u z) ≤ R) (h₁ : ∀ z : ℂ, z.im = 1 → ρ (u z) ≤ R)
    (hends : ∀ z : ℂ, T ≤ |z.re| → 0 ≤ z.im → z.im ≤ 1 → ρ (u z) ≤ R)
    (hz₀ : 0 ≤ z.im) (hz₁ : z.im ≤ 1) : ρ (u z) ≤ R := by
  -- The boundary lines stay in `{ρ ≤ R}`, so the Neumann hypotheses hold vacuously.
  have hbdry (w : ℂ) (hw : w.im = 0 ∨ w.im = 1) (hRw : R < ρ (u w)) : False :=
    hw.elim (fun h ↦ (h₀ w h).not_gt hRw) fun h ↦ (h₁ w h).not_gt hRw
  exact comp_le_of_neumann_of_comp_le_strip_ends (Du := 0) hf hu hCR hρ hα hρJ htame
    (fun w hw hRw ↦ (hbdry w hw hRw).elim) (fun w hw hRw ↦ (hbdry w hw hRw).elim)
    (fun w hw hRw ↦ (hbdry w hw hRw).elim) hends hz₀ hz₁

/-- *No escape for strips in a manifold with boundary on exact cylindrical Lagrangians.* Let $`J_w`
be a family of almost complex structures depending on the point $`w` of the strip. Suppose that on
the region $`\{\rho > R\}` the function {lean}`ρ` is $`C^2`, and for every $`w`,
$`d\rho \circ J_w = -\alpha` for a one-form {lean}`α` differentiable there, and $`d\alpha` tames
$`J_w`. Let $`\rho \circ u` be continuous on the closed strip $`\mathbb{R} \times [0, 1]`, let
{lean}`u` be $`C^2` and solve $`\partial_t u = J_w(u) \, \partial_s u` at the points $`w` of the
open strip $`\mathbb{R} \times (0, 1)` which it maps into $`\{\rho > R\}`, and suppose that
{lean}`u` maps the two ends $`|\mathfrak{R} z| \ge T` of the strip into $`\{\rho \le R\}`. Let
{lean}`u` map the boundary line $`\mathfrak{I} z = 0` into {lean}`L₀` and the line
$`\mathfrak{I} z = 1` into {lean}`L₁`, where at every point $`x` of $`L_i` with $`R < \rho x` the
form $`\alpha x` vanishes on the tangent cone $`\operatorname{mtangentConeAt}(I, L_i, x)`, as the
Liouville primitive does on an exact Lagrangian which is cylindrical at infinity. Suppose that at
every point {lean}`z` of a boundary line which {lean}`u` maps into $`\{\rho > R\}`, the map
{lean}`u` has a derivative {lean}`Du z` within the closed strip satisfying the Cauchy--Riemann
equation {lean}`Du z Complex.I = J z (u z) (Du z 1)`. Then {lean}`u` maps the whole strip into
$`\{\rho \le R\}`. -/
theorem comp_le_of_mapsTo_of_comp_le_strip_ends {R T : ℝ} {L₀ L₁ : Set M}
    {Du : (z : ℂ) → ℂ →L[ℝ] TangentSpace I (u z)}
    (hf : ContinuousOn (ρ ∘ u) (univ ×ℂ Icc 0 1))
    (hu : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < ρ (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hCR : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < ρ (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) = J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (hρ : ∀ x, R < ρ x → ContMDiffAt I 𝓘(ℝ) 2 ρ x)
    (hα : ∀ x, R < ρ x → MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hρJ : ∀ w x, R < ρ x → ∀ v, mvfderiv I ρ x (J w x v) = -α x ![v])
    (htame : ∀ w x, R < ρ x → ∀ v, 0 ≤ mextDeriv α x ![v, J w x v])
    (hDu : ∀ z : ℂ, (z.im = 0 ∨ z.im = 1) → R < ρ (u z) →
      HasMFDerivWithinAt 𝓘(ℝ, ℂ) I u (univ ×ℂ Icc 0 1) z (Du z))
    (hCRbdry : ∀ z : ℂ, (z.im = 0 ∨ z.im = 1) → R < ρ (u z) →
      Du z (Complex.I : ℂ) = J z (u z) (Du z 1))
    (hL₀ : MapsTo u {z : ℂ | z.im = 0} L₀) (hL₁ : MapsTo u {z : ℂ | z.im = 1} L₁)
    (hαL₀ : ∀ x ∈ L₀, R < ρ x → ∀ v ∈ mtangentConeAt I L₀ x, α x ![v] = 0)
    (hαL₁ : ∀ x ∈ L₁, R < ρ x → ∀ v ∈ mtangentConeAt I L₁ x, α x ![v] = 0)
    (hends : ∀ z : ℂ, T ≤ |z.re| → 0 ≤ z.im → z.im ≤ 1 → ρ (u z) ≤ R)
    (hz₀ : 0 ≤ z.im) (hz₁ : z.im ≤ 1) : ρ (u z) ≤ R := by
  -- Along the line `ℑ w = c`, the boundary direction `Du w 1` is tangent to the image of the
  -- line, hence to the Lagrangian containing it.
  have htangent (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (L : Set M) (hL : MapsTo u {w : ℂ | w.im = c} L)
      (w : ℂ) (hw : w.im = c) (hD : HasMFDerivWithinAt 𝓘(ℝ, ℂ) I u (univ ×ℂ Icc 0 1) w (Du w)) :
      Du w 1 ∈ mtangentConeAt I L (u w) := by
    have hline : {y : ℂ | y.im = c} ⊆ univ ×ℂ Icc 0 1 := fun y (hy : y.im = c) ↦
      ⟨mem_univ _, by rw [mem_preimage, hy]; exact hc⟩
    have hone : (1 : ℂ) ∈ mtangentConeAt 𝓘(ℝ, ℂ) {y : ℂ | y.im = c} w := by
      simpa using mem_tangentConeAt_setOf_im_eq hw one_im
    exact mtangentConeAt_mono (I := I) hL.image_subset _
      ((hD.mono hline).mapsTo_mtangentConeAt hone)
  refine comp_le_of_neumann_of_comp_le_strip_ends hf hu hCR hρ hα hρJ htame hDu hCRbdry
    (fun w hw hRw ↦ ?_) hends hz₀ hz₁
  rcases hw with hw | hw
  · exact hαL₀ _ (hL₀ hw) hRw _
      (htangent 0 ⟨le_rfl, zero_le_one⟩ L₀ hL₀ w hw (hDu w (.inl hw) hRw))
  · exact hαL₁ _ (hL₁ hw) hRw _
      (htangent 1 ⟨zero_le_one, le_rfl⟩ L₁ hL₁ w hw (hDu w (.inr hw) hRw))

end TauCeti.Pseudoholomorphic
