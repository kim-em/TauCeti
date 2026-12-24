/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Level
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.Algebra.Module.AddSMul
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# The bubble tree at a bubbling point

Let $`u_n` be Floer solutions on a disc $`B_{\rho}(z_0)` in a closed manifold $`M` whose energy
concentrates a mass $`m > 0` at $`z_0`. Gromov compactness attaches to $`z_0` a finite tree of
pseudoholomorphic spheres, for the structure $`J_0 = J(z_0, \cdot)` frozen at $`z_0`, found by
rescaling the solutions there, level by level. This file builds that tree, along a single
subsequence of the solutions.

The solutions may belong to a family of Floer data over a parameter window: $`u_n` solves the Floer
equation for the data $`K_{s,p}`, $`K_{t,p}`, $`J_p` at a parameter $`p_n`, with $`p_n \to p_0`, as
for the members of the parameter families of the pair-of-pants product. The spheres of the tree are
then holomorphic for the structure $`J_0 = J_{p_0}(z_0, \cdot)` frozen at the limit parameter, and
the energies recorded by the tree are those of the data of each $`u_n`: levels and trees
({forward}`TauCeti.SmoothTwoForm.IsBubbleLevel`, {forward}`TauCeti.SmoothTwoForm.IsBubbleTree`) take
the data $`K_{s,n}`, $`K_{t,n}` of the $`n`-th map as a sequence. Fixed data are a constant
sequence.

*A level* ({forward}`TauCeti.SmoothTwoForm.IsBubbleLevel`). Let
$`w \mapsto u_n(s_n + \varepsilon_n w)` be rescalings of the solutions concentrating a mass at a
point $`w_0` of the rescaled plane. A level at $`w_0` consists of scales $`\varepsilon'_n \to 0^+`
and centres $`s'_n \to w_0` of the rescaled plane, a finite set $`Z` of bubbling points, a map $`v`
of the plane with a limit $`q` at infinity, and masses $`m'` on $`Z`, such that, for the composed
rescalings $`u'_n(w) = u_n(s_n + \varepsilon_n s'_n + \varepsilon_n \varepsilon'_n w)`,

* eventually, the energy of $`u_n` over the disc of radius $`\varepsilon_n \varepsilon'_n` about
  $`s_n + \varepsilon_n s'_n`, which $`u'_n` reads as the unit disc, is a fixed amount $`a` (the
  normalisation of the soft rescaling);
* $`v` is a finite-area $`J_0`-holomorphic sphere: it is $`C^1` and $`J_0`-holomorphic on the plane,
  its area density is integrable, and its expression $`y \mapsto v(y^{-1})` in the chart at
  infinity, filled with $`q` at $`0`, is smooth and $`J_0`-holomorphic near $`0`;
* off $`Z` the maps $`u'_n` converge to $`v` locally uniformly through $`e`, and with their
  derivatives in every chart;
* at $`z \in Z`, for small $`r > 0`, the energies of $`u_n` over the discs of radius
  $`\varepsilon_n \varepsilon'_n r` about
  $`s_n + \varepsilon_n s'_n + \varepsilon_n \varepsilon'_n z` converge to $`m'(z)` plus the area of
  $`v` over $`B_r(z)`.

The last condition is the concentration of the mass $`m'(z)` at the point $`z` of the plane rescaled
by $`w \mapsto s_n + \varepsilon_n s'_n + \varepsilon_n \varepsilon'_n w`, in the form from which
the next level at $`z` is built.

*One level*
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleLevel`). There is
a threshold $`\delta > 0`, depending on the data near $`p_0` and $`z_0` and not on the level or the
parameters, such that whenever the rescalings concentrate a mass $`m` at $`w_0` and $`0 < a < m`
with $`m - a < \delta`, a subsequence carries a level at $`w_0` normalised by $`a` whose masses
satisfy $`\delta \le m' z \le a`. It combines the two constructions of
{module}`TauCeti.Geometry.Symplectic.Floer.Rescaling.Level` on the same soft rescaling (all in the
namespace {name}`TauCeti.SmoothTwoForm`): the level on the window $`B_3(0)`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_rescale_of_tendsto_setIntegral_ball_add_smul)}`IsNondegenerate.exists_pos_forall_exists_rescale_of_tendsto_setIntegral_ball_add_smul`),
which carries the masses, and the convergence on the whole plane to a sphere
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_tendsto_cocompact_rescale_subseq_parametric)}`IsNondegenerate.exists_pos_forall_exists_tendsto_cocompact_rescale_subseq_parametric`),
which applies because the annuli about the composed centres carry less than $`\delta`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.eventually_setIntegral_ball_sdiff_ball_lt)}`IsNondegenerate.eventually_setIntegral_ball_sdiff_ball_lt`).
The map of the level is the limit on the window inside $`B_3(0)` and the sphere outside it. The
bubbling points of the sphere lie in the closed unit disc, so on the annulus
$`B_3(0) \setminus \operatorname{closedBall}(0, 1)` both maps are limits of the same rescalings away
from the finitely many bubbling points of the window, where they therefore agree, and by continuity
they agree on the whole annulus.

*The tree* ({forward}`TauCeti.SmoothTwoForm.IsBubbleTree`,
{forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleTree`). A bubble
tree with mass gap $`\eta` at $`w_0` is a level at $`w_0`, normalised by an energy $`a > 0` with
$`m \le a + \eta`, whose masses satisfy $`\eta \le m' z \le m - \eta`, together with a bubble tree
at every bubbling point $`z` of the level, for the composed centres and scales and the mass
$`m'(z)`. Being an inductive proposition whose levels have finitely many bubbling points, a bubble
tree is finite, and the mass drops by at least $`\eta` from a level to the next, so its depth is at
most $`m / \eta`. Its leaves are the levels without bubbling points, along which the composed
rescalings converge on the whole plane. There is $`\eta > 0` such that every concentration of a mass
$`m > 0` carries a bubble tree with mass gap $`\eta` along a subsequence: at each level the part of
the mass kept in the unit disc is $`a = m - \min (\delta / 2) (m / 2)`, so the masses of the next
level lie between $`\delta` and $`m - \delta / 2`, the construction is repeated at each bubbling
point by induction on $`\lceil m / \eta\rceil`, and the subsequences of the finitely many children
are merged with {name}`TauCeti.extraction_forall_mem_finset`. At a bubbling point of the solutions
themselves this is
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleTree_of_tendsto_setIntegral_ball)}`IsNondegenerate.exists_pos_forall_exists_isBubbleTree_of_tendsto_setIntegral_ball`,
in the namespace {name}`TauCeti.SmoothTwoForm`. When the energy concentrates masses at the points of
a finite set, as at the bubbling points of Gromov–Floer compactness over a parameter window, one
subsequence carries a bubble tree at each of them, for the structure frozen there at the limit
parameter (in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree_parametric)}`exists_strictMono_forall_mem_exists_isBubbleTree_parametric`):
each tree is built on a closed disc about its point that meets the set only there, and the
subsequences of the finitely many points are merged. For fixed data this is
{forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree`.

The tree records the spheres, the energies of the unit discs of the composed rescalings and the
masses at their bubbling points. It does not record which levels are constant (ghost) spheres, that
no energy is lost on the necks between consecutive levels, or that the bubbles are attached at their
bubbling points. Under the soft rescaling hypotheses on the neck between two consecutive levels, a
child level is attached to its parent at its bubbling point
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree.Attachment")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel`,
in {module -checked}`TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree.Attachment`).

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.IsBubbleLevel`: a level of the bubble tree at a point of a
  rescaled plane.
* {forward}`TauCeti.SmoothTwoForm.IsBubbleTree`: a finite tree of such levels with a mass gap.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleLevel`: a
  concentration of mass carries a level along a subsequence.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleTree`: a
  concentration of mass carries a bubble tree along a subsequence.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleTree_of_tendsto_setIntegral_ball)}`IsNondegenerate.exists_pos_forall_exists_isBubbleTree_of_tendsto_setIntegral_ball`,
  in the namespace {name}`TauCeti.SmoothTwoForm`: the same at a bubbling point of the solutions
  themselves.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree_parametric)}`IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree_parametric`,
  in the namespace {name}`TauCeti.SmoothTwoForm`: one subsequence of solutions of a family carries a
  bubble tree at every point of a finite set of bubbling points.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree`:
  the same for fixed data.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree_of_contMDiff)}`IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree_of_contMDiff`,
  in the namespace {name}`TauCeti.SmoothTwoForm`: the same for Floer data on the whole plane, whose
  uniform tameness and bounds over compact sets of the domain are automatic on the compact manifold
  $`M`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Section 4.7 (the soft rescaling) and the proof of
  Theorem 5.3.1 (the induction on the levels of the bubble tree).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup F]

/-! ### Levels -/

/-- *A level of the bubble tree.* Let $`w \mapsto u_n(s_n + \varepsilon_n w)` be rescalings of maps
$`u_n`, and let {lean}`w₀` be a point of the rescaled plane. A level at {lean}`w₀` with scales
$`\varepsilon'_n`, centres $`s'_n`, bubbling points {lean}`Z`, map {lean}`v`, point at infinity
{lean}`q`, masses {lean}`m'` and normalisation {lean}`a` consists of:

* scales $`\varepsilon'_n \to 0^+` and centres $`s'_n \to w_0` of the rescaled plane, normalised by
  {lean}`a`: eventually, the energy of $`u_n` over the disc of radius
  $`\varepsilon_n \varepsilon'_n` about $`s_n + \varepsilon_n s'_n` is {lean}`a`;
* a finite-area {lean}`J₀`-holomorphic sphere {lean}`v`: {lean}`v` is $`C^1` and
  {lean}`J₀`-holomorphic on the plane, with integrable area density, it has the limit {lean}`q` at
  infinity, and its expression $`y \mapsto v(y^{-1})` in the chart at infinity, in complex
  coordinates, filled with {lean}`q` at $`0`, is smooth and {lean}`J₀`-holomorphic on the disc
  $`\|y\| < 1 / 2`;
* off {lean}`Z`, the composed rescalings
  $`u'_n(w) = u_n(s_n + \varepsilon_n s'_n + \varepsilon_n \varepsilon'_n w)` converge to {lean}`v`
  locally uniformly through {lean}`e`, and with their derivatives in every chart;
* at every $`z \in Z` the mass $`m'(z)` concentrates: for small $`r > 0`, the energies of $`u_n`
  over the discs of radius $`\varepsilon_n \varepsilon'_n r` about
  $`s_n + \varepsilon_n s'_n + \varepsilon_n \varepsilon'_n z` converge to $`m'(z)` plus the area of
  {lean}`v` over $`B_r(z)`.

The energy of $`u_n` is the one of its own Floer data $`K_{s,n}`, $`K_{t,n}`, which may depend on
$`n`, as for the members of a family at a sequence of parameters; the area of {lean}`v` is its
energy for the zero perturbation. -/
structure IsBubbleLevel (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (u : ℕ → ℝ × ℝ → M) (s : ℕ → ℝ × ℝ)
    (ε : ℕ → ℝ) (w₀ : ℝ × ℝ) (ε' : ℕ → ℝ) (s' : ℕ → ℝ × ℝ) (Z : Finset (ℝ × ℝ))
    (v : ℝ × ℝ → M) (q : M) (m' : ℝ × ℝ → ℝ) (a : ℝ) : Prop where
  /-- The scales of the level tend to $`0^+`. -/
  tendsto_scale : Tendsto ε' atTop (𝓝[>] 0)
  /-- The centres of the level tend to {lean}`w₀`. -/
  tendsto_center : Tendsto s' atTop (𝓝 w₀)
  /-- Eventually, the energy of $`u_n` over the composed unit disc, of radius
  $`\varepsilon_n \varepsilon'_n` about $`s_n + \varepsilon_n s'_n`, is {lean}`a`. -/
  eventually_setIntegral_ball_eq : ∀ᶠ n in atTop,
    ∫ y in ball (s n + ε n • s' n) (ε n * ε' n), ω.floerEnergyDensity (Ks n) (Kt n) (u n) y = a
  /-- The map of the level is $`C^1`. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v
  /-- The map of the level is {lean}`J₀`-holomorphic. -/
  isComplexLinearMap (y : ℝ × ℝ) : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    (J₀.almostComplexStructureAt (v y))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap
  /-- The map of the level has integrable area density. -/
  integrable : Integrable (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v)
  /-- The map of the level tends to {lean}`q` at infinity. -/
  tendsto_cocompact : Tendsto v (cocompact (ℝ × ℝ)) (𝓝 q)
  /-- In the chart at infinity, the map of the level is smooth near $`0`. -/
  contMDiffOn_inv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
    (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q)
    (Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹)
  /-- In the chart at infinity, the map of the level is {lean}`J₀`-holomorphic near $`0`. -/
  isComplexLinearMap_inv : ∀ y ∈ Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹,
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt
      (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q) y).toLinearMap
  /-- Off the bubbling points, the composed rescalings converge to the map of the level. -/
  tendstoLocallyUniformlyOn : TendstoLocallyUniformlyOn
    (fun n ↦ e ∘ fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)) (e ∘ v) atTop (↑Z)ᶜ
  /-- Off the bubbling points, the derivatives of the composed rescalings in every chart converge
  to those of the map of the level. -/
  tendstoLocallyUniformlyOn_fderiv (α : M) : TendstoLocallyUniformlyOn
    (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
    (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)
  /-- Every bubbling point carries its mass. -/
  tendsto_setIntegral_ball : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto
    (fun n ↦ ∫ y in ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r),
      ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop
    (𝓝 (m' z + ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))

variable {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
  {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}

section Sequence

variable {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}

/-- A level along a sequence is a level along every subsequence. -/
theorem IsBubbleLevel.comp_strictMono
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsBubbleLevel ω (Ks ∘ ψ) (Kt ∘ ψ) J₀ e (u ∘ ψ) (s ∘ ψ) (ε ∘ ψ) w₀ (ε' ∘ ψ) (s' ∘ ψ) Z v q m'
      a where
  tendsto_scale := h.tendsto_scale.comp hψ.tendsto_atTop
  tendsto_center := h.tendsto_center.comp hψ.tendsto_atTop
  eventually_setIntegral_ball_eq := hψ.tendsto_atTop.eventually h.eventually_setIntegral_ball_eq
  contMDiff := h.contMDiff
  isComplexLinearMap := h.isComplexLinearMap
  integrable := h.integrable
  tendsto_cocompact := h.tendsto_cocompact
  contMDiffOn_inv := h.contMDiffOn_inv
  isComplexLinearMap_inv := h.isComplexLinearMap_inv
  tendstoLocallyUniformlyOn := h.tendstoLocallyUniformlyOn.comp_tendsto hψ.tendsto_atTop
  tendstoLocallyUniformlyOn_fderiv α :=
    (h.tendstoLocallyUniformlyOn_fderiv α).comp_tendsto hψ.tendsto_atTop
  tendsto_setIntegral_ball z hz :=
    (h.tendsto_setIntegral_ball z hz).mono fun _ hr ↦ hr.comp hψ.tendsto_atTop

/-- The composed scales $`\varepsilon_n \varepsilon'_n` of a level tend to $`0^+`, for eventually
positive scales $`\varepsilon_n \to \varepsilon_0`. -/
theorem IsBubbleLevel.tendsto_mul_scale
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) {ε₀ : ℝ}
    (hε : ∀ᶠ n in atTop, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 ε₀)) :
    Tendsto (fun n ↦ ε n * ε' n) atTop (𝓝[>] 0) :=
  tendsto_mul_nhdsGT_zero hε hε₀ h.tendsto_scale

/-- If $`s_n + \varepsilon_n w_0 \to z_0` for scales $`\varepsilon_n \to \varepsilon_0`, the
composed centres $`s_n + \varepsilon_n s'_n + \varepsilon_n \varepsilon'_n z` of a level at
{lean}`w₀` tend to {lean}`z₀` for every point {lean}`z` of the plane. -/
theorem IsBubbleLevel.tendsto_add_smul
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) {ε₀ : ℝ} {z₀ : ℝ × ℝ}
    (hε₀ : Tendsto ε atTop (𝓝 ε₀)) (hsw : Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀))
    (z : ℝ × ℝ) : Tendsto (fun n ↦ s n + ε n • s' n + (ε n * ε' n) • z) atTop (𝓝 z₀) := by
  have hk : Tendsto (fun n ↦ ε n * ε' n) atTop (𝓝 0) := by
    simpa using hε₀.mul (tendsto_nhds_of_tendsto_nhdsWithin h.tendsto_scale)
  have h₁ := (tendsto_add_smul_of_tendsto_add_smul hε₀ hsw h.tendsto_center).add
    (hk.smul_const z)
  rwa [zero_smul, add_zero] at h₁

/-- Every bubbling point {lean}`z` of a level carries its mass {lean}`m' z` in the form
$`m'(z) + \int_{B_r(z) \setminus \{z\}} f`, for the area density $`f` of the map of the level: the
form of a concentration of mass from which a level at {lean}`z` is built. -/
theorem IsBubbleLevel.tendsto_setIntegral_ball_sdiff
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) {z : ℝ × ℝ} (hz : z ∈ Z) :
    ∀ᶠ r in 𝓝[>] 0, Tendsto
      (fun n ↦ ∫ y in ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r),
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop
      (𝓝 (m' z + ∫ y in ball z r \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  filter_upwards [h.tendsto_setIntegral_ball z hz] with r hr
  rwa [setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton z))]

/-! ### Trees -/

/-- *A bubble tree with mass gap {lean}`η`.* Let $`w \mapsto u_n(s_n + \varepsilon_n w)` be
rescalings of maps $`u_n`, $`w_0` a point of the rescaled plane and $`m` a mass. A bubble tree at
$`w_0` of mass $`m` with mass gap {lean}`η` is a level at $`w_0`
({name}`TauCeti.SmoothTwoForm.IsBubbleLevel`), whose unit disc carries an energy $`a > 0` with
$`m \le a + \eta`, and whose masses satisfy $`\eta \le m' z \le m - \eta` at its bubbling points
$`z`, together with a bubble tree at each of them of mass $`m'(z)`, for the rescalings
$`w \mapsto u_n(s_n + \varepsilon_n s'_n + \varepsilon_n \varepsilon'_n w)` composed with those of
the level.

As an inductive proposition whose levels have finitely many bubbling points, a bubble tree is
finite; since the masses are at least {lean}`η` and drop by at least {lean}`η` from a level to the
next, its depth is at most $`m / \eta`. -/
inductive IsBubbleTree (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (η : ℝ) (u : ℕ → ℝ × ℝ → M) :
    (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → ℝ → Prop
  /-- A bubble tree is a level whose unit disc keeps all but at most {lean}`η` of the mass and whose
  masses drop by at least {lean}`η`, with a bubble tree at each of its bubbling points. -/
  | intro {s : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ} (ε' : ℕ → ℝ) (s' : ℕ → ℝ × ℝ)
      (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (q : M) (m' : ℝ × ℝ → ℝ) (a : ℝ)
      (level : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
      (unit : 0 < a ∧ m ≤ a + η)
      (mass : ∀ z ∈ Z, η ≤ m' z ∧ m' z + η ≤ m)
      (child : ∀ z ∈ Z, IsBubbleTree ω Ks Kt J₀ e η u (fun n ↦ s n + ε n • s' n)
        (fun n ↦ ε n * ε' n) z (m' z)) :
      IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m

/-- A bubble tree along a sequence is a bubble tree along every subsequence. -/
theorem IsBubbleTree.comp_strictMono {η m : ℝ}
    (h : IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsBubbleTree ω (Ks ∘ ψ) (Kt ∘ ψ) J₀ e η (u ∘ ψ) (s ∘ ψ) (ε ∘ ψ) w₀ m := by
  induction h with
  | intro ε' s' Z v q m' a hlevel hunit hmass _ ih =>
    exact .intro (ε' ∘ ψ) (s' ∘ ψ) Z v q m' a (hlevel.comp_strictMono hψ) hunit hmass ih

end Sequence

/-! ### Gluing a level from a disc and a sphere -/

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- Let {lean}`e` be continuous and injective, {lean}`w` continuous on $`B_3(0)` and {lean}`v`
continuous off {lean}`closedBall 0 1`. If, through {lean}`e`, maps $`g_n` converge pointwise to
{lean}`w` on $`B_3(0)` off a finite set {lean}`Z` and to {lean}`v` off {lean}`closedBall 0 1`, then
{lean}`w` and {lean}`v` agree on the annulus $`B_3(0) \setminus \operatorname{closedBall}(0, 1)`. -/
private theorem eq_of_tendsto_of_tendsto {g : ℕ → ℝ × ℝ → M}
    {w v : ℝ × ℝ → M} (hecont : Continuous e) (he_inj : Injective e)
    (hw : ContinuousOn w (ball 0 3)) (hv : ContinuousOn v (closedBall 0 1)ᶜ)
    (hgw : ∀ y ∈ ball (0 : ℝ × ℝ) 3 \ ↑Z, Tendsto (fun n ↦ e (g n y)) atTop (𝓝 (e (w y))))
    (hgv : ∀ y ∉ closedBall (0 : ℝ × ℝ) 1, Tendsto (fun n ↦ e (g n y)) atTop (𝓝 (e (v y))))
    {y : ℝ × ℝ} (hy : y ∈ ball (0 : ℝ × ℝ) 3) (hy₁ : y ∉ closedBall (0 : ℝ × ℝ) 1) : w y = v y :=
  -- The two continuous maps agree on the annulus minus the finite set `Z`, which is dense in it.
  he_inj (EqOn.of_subset_closure (f := e ∘ w) (g := e ∘ v)
    (s := ball (0 : ℝ × ℝ) 3 ∩ (closedBall 0 1)ᶜ ∩ (↑Z)ᶜ)
    (fun y hy ↦ tendsto_nhds_unique (hgw y ⟨hy.1.1, hy.2⟩) (hgv y hy.1.2))
    (hecont.comp_continuousOn (hw.mono inter_subset_left))
    (hecont.comp_continuousOn (hv.mono inter_subset_right)) inter_subset_left
    ((Set.Countable.dense_compl ℝ Z.countable_toSet).open_subset_closure_inter
      (isOpen_ball.inter isClosed_closedBall.isOpen_compl)) ⟨hy, hy₁⟩)

/-- *Gluing a disc and a sphere.* A {lean}`J₀`-holomorphic map {lean}`w` on $`B_3(0)` with
integrable area density and a finite-area {lean}`J₀`-holomorphic sphere {lean}`v` off
{lean}`closedBall 0 1` which agree on the annulus
$`B_3(0) \setminus \operatorname{closedBall}(0, 1)` glue to a finite-area {lean}`J₀`-holomorphic
sphere $`V` on the plane, equal to {lean}`w` near every point of $`B_3(0)` and to {lean}`v` near
every point off {lean}`closedBall 0 1`. -/
private theorem exists_eventuallyEq_and_isSphere {w v : ℝ × ℝ → M} {q : M}
    (hwv : ∀ y ∈ ball (0 : ℝ × ℝ) 3, y ∉ closedBall (0 : ℝ × ℝ) 1 → w y = v y)
    (hwC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w (ball 0 3))
    (hwhol : ∀ y ∈ ball (0 : ℝ × ℝ) 3, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (w y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y).toLinearMap)
    (hwint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w) (ball 0 3))
    (hvC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (closedBall 0 1)ᶜ)
    (hvhol : ∀ y ∉ closedBall (0 : ℝ × ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (v y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap)
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (closedBall 0 1)ᶜ)
    (hq : Tendsto v (cocompact (ℝ × ℝ)) (𝓝 q))
    (hqC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
      (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q)
      (Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹))
    (hqhol : ∀ y ∈ Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt
        (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q) y).toLinearMap) :
    ∃ V : ℝ × ℝ → M, (∀ y ∈ ball (0 : ℝ × ℝ) 3, V =ᶠ[𝓝 y] w) ∧
      (∀ y ∉ closedBall (0 : ℝ × ℝ) 1, V =ᶠ[𝓝 y] v) ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 V ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (V y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) V y).toLinearMap) ∧
      Integrable (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) V) ∧
      Tendsto V (cocompact (ℝ × ℝ)) (𝓝 q) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
        (update (fun y ↦ V (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q)
        (Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹) ∧
      ∀ y ∈ Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt
          (update (fun y ↦ V (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (update (fun y ↦ V (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q) y).toLinearMap := by
  classical
  obtain ⟨V, hVw, hVv⟩ : ∃ V : ℝ × ℝ → M, (∀ y ∈ ball (0 : ℝ × ℝ) 3, V y = w y) ∧
      ∀ y ∉ closedBall (0 : ℝ × ℝ) 1, V y = v y := by
    refine ⟨fun y ↦ if y ∈ ball (0 : ℝ × ℝ) 3 then w y else v y,
      fun y hy ↦ by simp only [hy, ↓reduceIte], fun y hy ↦ ?_⟩
    by_cases h : y ∈ ball (0 : ℝ × ℝ) 3
    · simp only [h, ↓reduceIte, hwv y h hy]
    · simp only [h, ↓reduceIte]
  have hVw' (y : ℝ × ℝ) (hy : y ∈ ball (0 : ℝ × ℝ) 3) : V =ᶠ[𝓝 y] w :=
    eventually_of_mem (isOpen_ball.mem_nhds hy) hVw
  have hVv' (y : ℝ × ℝ) (hy : y ∉ closedBall (0 : ℝ × ℝ) 1) : V =ᶠ[𝓝 y] v :=
    eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hy) hVv
  -- `B_3(0)` and the complement of `closedBall 0 1` cover the plane.
  have hcover (y : ℝ × ℝ) : y ∈ ball (0 : ℝ × ℝ) 3 ∨ y ∉ closedBall (0 : ℝ × ℝ) 1 :=
    (em (y ∈ closedBall (0 : ℝ × ℝ) 1)).imp (fun h ↦ closedBall_subset_ball (by norm_num) h) id
  -- In the chart at infinity `V` is `v`.
  have hinv (y : ℝ × ℝ) (hy : y ∈ Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹) :
      update (fun y ↦ V (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q y =
        update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q y := by
    rcases eq_or_ne y 0 with rfl | hy₀
    · rw [update_self, update_self]
    · rw [update_of_ne hy₀, update_of_ne hy₀]
      exact hVv _ (Complex.realChart_inv_notMem_closedBall hy₀ (by simpa using hy))
  have hDo : IsOpen (Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹) :=
    isOpen_ball.preimage Complex.equivRealProdCLM.symm.continuous
  refine ⟨V, hVw', hVv', fun y ↦ (hcover y).elim
      (fun hy ↦ (hwC.contMDiffAt (isOpen_ball.mem_nhds hy)).congr_of_eventuallyEq (hVw' y hy))
      fun hy ↦ (hvC.contMDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds
        hy)).congr_of_eventuallyEq (hVv' y hy),
    fun y ↦ (hcover y).elim
      (fun hy ↦ ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hVw' y hy) (hwhol y hy))
      fun hy ↦ ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hVv' y hy) (hvhol y hy),
    ?_, hq.congr' (eventually_of_mem (isCompact_closedBall (0 : ℝ × ℝ) 1).compl_mem_cocompact
      fun y hy ↦ (hVv y hy).symm), hqC.congr hinv, fun y hy ↦
      ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _
        (eventually_of_mem (hDo.mem_nhds hy) hinv) (hqhol y hy)⟩
  -- The area density is integrable on `B_3(0)` and off `closedBall 0 1`.
  rw [← integrableOn_univ]
  refine ((hwint.congr_fun (fun y hy ↦ (ω.floerEnergyDensity_congr_of_eventuallyEq _ _
    (hVw' y hy)).symm) measurableSet_ball).union (hvint.congr_fun (fun y hy ↦
      (ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hVv' y hy)).symm)
        measurableSet_closedBall.compl)).mono_set fun y _ ↦ hcover y

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- *Gluing convergence on a disc and off a disc.* If maps $`G_n` converge in $`C^1` to {lean}`w` on
$`B_3(0) \setminus Z` and to {lean}`v` off {lean}`closedBall 0 1` (through {lean}`e`, and with their
derivatives in every chart), they converge in the same sense, off {lean}`Z`, to a continuous map
{lean}`V` equal to {lean}`w` near every point of $`B_3(0)` and to {lean}`v` near every point off
{lean}`closedBall 0 1`. -/
private theorem tendstoLocallyUniformlyOn_compl_of_eventuallyEq {G : ℕ → ℝ × ℝ → M}
    {w v V : ℝ × ℝ → M} (hVw : ∀ y ∈ ball (0 : ℝ × ℝ) 3, V =ᶠ[𝓝 y] w)
    (hVv : ∀ y ∉ closedBall (0 : ℝ × ℝ) 1, V =ᶠ[𝓝 y] v) (hV : Continuous V)
    (hw : TendstoLocallyUniformlyOn (fun n ↦ e ∘ G n) (e ∘ w) atTop (ball 0 3 \ ↑Z))
    (hwd : ∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ G n))
      (fderiv ℝ (extChartAt I α ∘ w)) atTop ((ball 0 3 \ ↑Z) ∩ w ⁻¹' (extChartAt I α).source))
    (hv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ G n) (e ∘ v) atTop (closedBall 0 1)ᶜ)
    (hvd : ∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ G n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop ((closedBall 0 1)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) :
    TendstoLocallyUniformlyOn (fun n ↦ e ∘ G n) (e ∘ V) atTop (↑Z)ᶜ ∧
      ∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ G n))
        (fderiv ℝ (extChartAt I α ∘ V)) atTop ((↑Z)ᶜ ∩ V ⁻¹' (extChartAt I α).source) := by
  have hcover (y : ℝ × ℝ) : y ∈ ball (0 : ℝ × ℝ) 3 ∨ y ∉ closedBall (0 : ℝ × ℝ) 1 :=
    (em (y ∈ closedBall (0 : ℝ × ℝ) 1)).imp (fun h ↦ closedBall_subset_ball (by norm_num) h) id
  have hZo : IsOpen (ball (0 : ℝ × ℝ) 3 \ ↑Z) := isOpen_ball.sdiff Z.finite_toSet.isClosed
  refine ⟨(hw.congr_right fun y hy ↦ by simp only [comp_apply, (hVw y hy.1).eq_of_nhds]).union hZo
    isClosed_closedBall.isOpen_compl (hv.congr_right fun y hy ↦ by
      simp only [comp_apply, (hVv y hy).eq_of_nhds]) |>.mono fun y hy ↦
        (hcover y).imp (fun h ↦ ⟨h, hy⟩) id, fun α ↦ ?_⟩
  have hso : IsOpen (V ⁻¹' (extChartAt I α).source) :=
    (isOpen_extChartAt_source α).preimage hV
  -- On each piece, the chart derivatives of `V` are those of `w` and of `v`.
  refine (TendstoLocallyUniformlyOn.union (hZo.inter hso)
    (isClosed_closedBall.isOpen_compl.inter hso) ?_ ?_).mono fun y hy ↦
      (hcover y).imp (fun h ↦ ⟨⟨h, hy.1⟩, hy.2⟩) fun h ↦ ⟨h, hy.2⟩
  · refine ((hwd α).mono fun y (hy : y ∈ (ball 0 3 \ (Z : Set (ℝ × ℝ))) ∩
        V ⁻¹' (extChartAt I α).source) ↦ ⟨hy.1, ?_⟩).congr_right fun y hy ↦
      ((hVw y hy.1.1).fun_comp (extChartAt I α)).fderiv_eq.symm
    rw [mem_preimage, ← (hVw y hy.1.1).eq_of_nhds]
    exact hy.2
  · refine ((hvd α).mono fun y (hy : y ∈ (closedBall 0 1)ᶜ ∩ V ⁻¹' (extChartAt I α).source) ↦
      ⟨hy.1, ?_⟩).congr_right fun y hy ↦ ((hVv y hy.1).fun_comp (extChartAt I α)).fderiv_eq.symm
    rw [mem_preimage, ← (hVv y hy.1).eq_of_nhds]
    exact hy.2

/-! ### Constructing the levels and the tree -/

section Construction

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]

namespace IsNondegenerate

section Parametric

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {Ks Kt : P → ℝ × ℝ → M → ℝ} {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- *One level of the bubble tree is a sphere carrying the masses of its bubbling points.* Let
{lean}`ω` be a nondegenerate two-form on a compact boundaryless manifold {lean}`M`, and let the
family of Floer data $`J_p`, $`K_{s,p}`, $`K_{t,p}` satisfy the hypotheses of
{name}`IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_discrete` near
{lean}`p₀` and {lean}`closedBall z₀ ρ`, with the structure $`J_{p_0}(z_0, \cdot)` frozen at the
limit parameter and at {lean}`z₀` equal to a smooth almost complex structure {lean}`J₀`. There is a
threshold $`\delta > 0` with the following property.

Let $`u_n` be smooth solutions on $`B_{\rho}(z_0)` of the Floer equation for the data at parameters
$`p_n \to p_0`, with integrable energy densities of integral at most $`A`. Let
$`w \mapsto u_n(s_n + \varepsilon_n w)` be rescalings of them, with eventually positive scales
$`\varepsilon_n \to \varepsilon_0` and $`s_n + \varepsilon_n w_0 \to z_0`, whose energy concentrates
a mass $`m` at the point $`w_0` of the rescaled plane: for small $`r > 0` the energies of $`u_n`
over the discs $`B_{\varepsilon_n r}(s_n + \varepsilon_n w_0)` converge to
$`m + \int_{B_r(w_0) \setminus \{w_0\}} f`, for a function $`f` integrable on
$`B_{\rho_1}(w_0) \setminus \{w_0\}`, $`\rho_1 > 0`. Let $`0 < a < m` with $`m - a < \delta`. Then
along a subsequence $`\varphi` the rescalings carry a level at $`w_0`
({name}`TauCeti.SmoothTwoForm.IsBubbleLevel`) normalised by $`a`, for the energies of the data at
the parameters $`p_{\varphi n}`: eventually the composed unit discs carry the energy $`a`, and the
composed rescalings converge off a finite set $`Z` to a finite-area {lean}`J₀`-holomorphic sphere
$`v`, the points of $`Z` carrying masses $`m'` with $`\delta \le m' z \le a`. -/
theorem exists_pos_forall_exists_isBubbleLevel
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ : ℝ}
    (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    (hJ₀ : ∀ x, J p₀ z₀ x = J₀.almostComplexStructureAt x) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄
      ⦃A m a ε₀ ρ₁ : ℝ⦄ ⦃f : ℝ × ℝ → ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) →
      Tendsto p atTop (𝓝 p₀) →
      (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε atTop (𝓝 ε₀) →
      Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀) →
      0 < ρ₁ → IntegrableOn f (ball w₀ ρ₁ \ {w₀}) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
        (𝓝 (m + ∫ y in ball w₀ r \ {w₀}, f y))) →
      0 < a → a < m → m - a < δ →
      ∃ (φ : ℕ → ℕ) (ε' : ℕ → ℝ) (s' : ℕ → ℝ × ℝ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (q : M)
        (m' : ℝ × ℝ → ℝ), StrictMono φ ∧
        IsBubbleLevel ω (fun n ↦ Ks (p (φ n))) (fun n ↦ Kt (p (φ n))) J₀ e (u ∘ φ) (s ∘ φ)
          (ε ∘ φ) w₀ ε' s' Z v q m' a ∧
        ∀ z ∈ Z, δ ≤ m' z ∧ m' z ≤ a := by
  obtain ⟨δw, hδw, hwin⟩ :=
    hω.exists_pos_forall_exists_rescale_of_tendsto_setIntegral_ball_add_smul he he_inj hW hC hρ
      three_pos hCW hJ hXs hXt hJt hc hJc hBs hBt J₀ hJ₀
  obtain ⟨δs, hδs, hsph⟩ :=
    hω.exists_pos_forall_exists_tendsto_cocompact_rescale_subseq_parametric he he_inj hW hC hρ hCW
      hJ hXs hXt hJt hc hJc hBs hBt J₀ hJ₀
  refine ⟨min δw δs, lt_min hδw hδs, fun p u s ε w₀ A m a ε₀ ρ₁ f hu hfl hint hA hp hε hε₀ hsw hρ₁
    hf hm ha ham hmδ ↦ ?_⟩
  -- Eventually the parameters lie in `C`, where the data are tame.
  have hJtn : ∀ᶠ n in atTop, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      (hω.symplecticFormAt x).Tames (J (p n) z x) := (hp.eventually hC).mono fun n hn ↦ hJt _ hn
  -- The level on the window `B_3(0)`, which carries the masses.
  obtain ⟨ε', s', φ₁, Z, w, m', hε', hs', hunit, hφ₁, hZ, hm', hwC, hwhol, hwint, hwconv, hwd,
    hwmass, -⟩ := hwin hu hfl hint hA hp hε hε₀ hsw hρ₁ hf hm ha ham
  -- Along a further subsequence the same rescalings converge on the whole plane to a sphere,
  -- since the annuli about the composed centres carry less than `δ`.
  have hφ₁t := hφ₁.tendsto_atTop
  obtain ⟨φ₂, Zs, v, q, hφ₂, hZs, -, hvC, hvconv, -, hvd, hvhol, hvint, -, hq, hqC, hqhol⟩ :=
    hsph (p := p ∘ φ₁) (u := u ∘ φ₁) (ε := fun n ↦ ε (φ₁ n) * ε' (φ₁ n))
      (s := fun n ↦ s (φ₁ n) + ε (φ₁ n) • s' (φ₁ n)) (fun _ ↦ hu _) (fun _ ↦ hfl _)
      (fun _ ↦ hint _) (fun _ ↦ hA _) (hp.comp hφ₁t)
      ((tendsto_mul_nhdsGT_zero hε hε₀ hε').comp hφ₁t)
      ((tendsto_add_smul_of_tendsto_add_smul hε₀ hsw hs').comp hφ₁t) fun R ↦ hφ₁t.eventually
        (hω.eventually_setIntegral_ball_sdiff_ball_lt (J := fun n ↦ J (p n))
          (Ks := fun n ↦ Ks (p n)) (Kt := fun n ↦ Kt (p n)) hρ hJtn (.of_forall hfl)
          (.of_forall hint) hε hε₀ hsw hρ₁ hf hm hε' hs' hunit (hmδ.trans_le (min_le_right _ _)) R)
  have hφ₂t := hφ₂.tendsto_atTop
  have hwconv' := hwconv.comp_tendsto hφ₂t
  have hZsc : (closedBall (0 : ℝ × ℝ) 1)ᶜ ⊆ (↑Zs)ᶜ := compl_subset_compl.2 hZs
  -- The map of the level is the limit on the window inside `B_3(0)` and the sphere outside: on the
  -- annulus between, both are limits of the same rescalings.
  have hwC1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w (ball 0 3) := hwC.of_le (by norm_cast)
  obtain ⟨V, hVw, hVv, hVC, hVhol, hVint, hVq, hVqC, hVqhol⟩ :=
    exists_eventuallyEq_and_isSphere (fun y hy hy₁ ↦ eq_of_tendsto_of_tendsto
      (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt) he_inj hwC1.continuousOn
      (hvC.continuousOn.mono hZsc) (fun y hy ↦ hwconv'.tendsto_at hy)
      (fun y hy ↦ hvconv.tendsto_at (hZsc hy)) hy hy₁) hwC1
      (fun y hy ↦ hJ₀ (w y) ▸ hwhol y hy) hwint (hvC.mono hZsc) (fun y hy ↦ hvhol y (hZsc hy))
      (hvint.mono_set hZsc) hq hqC hqhol
  obtain ⟨hVconv, hVd⟩ := tendstoLocallyUniformlyOn_compl_of_eventuallyEq
    (G := fun n w ↦ u (φ₁ (φ₂ n)) (s (φ₁ (φ₂ n)) + ε (φ₁ (φ₂ n)) • s' (φ₁ (φ₂ n)) +
      (ε (φ₁ (φ₂ n)) * ε' (φ₁ (φ₂ n))) • w)) hVw hVv hVC.continuous hwconv'
    (fun α ↦ (hwd α).comp_tendsto hφ₂t) (hvconv.mono hZsc)
    fun α ↦ (hvd α).mono fun y hy ↦ ⟨hZsc hy.1, hy.2⟩
  refine ⟨φ₁ ∘ φ₂, ε' ∘ φ₁ ∘ φ₂, s' ∘ φ₁ ∘ φ₂, Z, V, q, m', hφ₁.comp hφ₂,
    ⟨hε'.comp (hφ₁t.comp hφ₂t), hs'.comp (hφ₁t.comp hφ₂t), (hφ₁t.comp hφ₂t).eventually hunit,
      hVC, hVhol, hVint, hVq, hVqC, hVqhol, hVconv, hVd, fun z hz ↦ ?_⟩,
    fun z hz ↦ ⟨(min_le_left _ _).trans (hm' z hz).1, (hm' z hz).2⟩⟩
  -- For small `r` the disc `B_r(z)` lies in `B_3(0)`, where the map of the level is the limit on
  -- the window.
  obtain ⟨r₀, hr₀, hr₀3⟩ := Metric.isOpen_iff.1 isOpen_ball z (hZ hz)
  filter_upwards [hwmass z hz, Ioo_mem_nhdsGT hr₀] with r hr hrr
  rw [setIntegral_congr_fun measurableSet_ball fun y hy ↦
    ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hVw y (hr₀3 (ball_subset_ball hrr.2.le hy)))]
  exact hr.comp hφ₂t

/-- *The bubble tree at a concentration of mass, for a family of data.* Let {lean}`ω` be a
nondegenerate two-form on a compact boundaryless manifold {lean}`M`, and let the family of Floer
data $`J_p`, $`K_{s,p}`, $`K_{t,p}` satisfy the hypotheses of
{name}`IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_discrete` near
{lean}`p₀` and {lean}`closedBall z₀ ρ`, with the structure $`J_{p_0}(z_0, \cdot)` frozen at the
limit parameter and at {lean}`z₀` equal to a smooth almost complex structure {lean}`J₀`. There is a
mass gap $`\eta > 0` with the following property.

Let $`u_n` be smooth solutions on $`B_{\rho}(z_0)` of the Floer equation for the data at parameters
$`p_n \to p_0`, with integrable energy densities of integral at most $`A`. Let
$`w \mapsto u_n(s_n + \varepsilon_n w)` be rescalings of them, with eventually positive scales
$`\varepsilon_n \to \varepsilon_0` and $`s_n + \varepsilon_n w_0 \to z_0`, whose energy concentrates
a mass $`m > 0` at the point $`w_0` of the rescaled plane: for small $`r > 0` the energies of $`u_n`
over the discs $`B_{\varepsilon_n r}(s_n + \varepsilon_n w_0)` converge to
$`m + \int_{B_r(w_0) \setminus \{w_0\}} f`, for a function $`f` integrable on
$`B_{\rho_1}(w_0) \setminus \{w_0\}`, $`\rho_1 > 0`. Then along a subsequence $`\varphi` the
rescalings carry a bubble tree at $`w_0` of mass $`m` with mass gap $`\eta`
({name}`TauCeti.SmoothTwoForm.IsBubbleTree`), for the energies of the data at the parameters
$`p_{\varphi n}`: a finite tree of finite-area {lean}`J₀`-holomorphic spheres, to which the
successively composed rescalings converge off the bubbling points of each level, the composed unit
disc of each level eventually carrying all but at most $`\eta` of its mass, and the masses of the
bubbling points being at least $`\eta` and dropping by at least $`\eta` from a level to the next. -/
theorem exists_pos_forall_exists_isBubbleTree
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ : ℝ}
    (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    (hJ₀ : ∀ x, J p₀ z₀ x = J₀.almostComplexStructureAt x) :
    ∃ η > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄
      ⦃A m ε₀ ρ₁ : ℝ⦄ ⦃f : ℝ × ℝ → ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) →
      Tendsto p atTop (𝓝 p₀) →
      (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε atTop (𝓝 ε₀) →
      Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀) →
      0 < ρ₁ → IntegrableOn f (ball w₀ ρ₁ \ {w₀}) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
        (𝓝 (m + ∫ y in ball w₀ r \ {w₀}, f y))) →
      0 < m → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        IsBubbleTree ω (fun n ↦ Ks (p (φ n))) (fun n ↦ Kt (p (φ n))) J₀ e η (u ∘ φ) (s ∘ φ)
          (ε ∘ φ) w₀ m := by
  obtain ⟨δ, hδ, hlevel⟩ := exists_pos_forall_exists_isBubbleLevel hω he he_inj hW hC hρ hCW hJ
    hXs hXt hJt hc hJc hBs hBt hJ₀
  refine ⟨δ / 2, half_pos hδ, fun p u s ε w₀ A m ε₀ ρ₁ f hu hfl hint hA hp hε hε₀ hsw hρ₁ hf hm
    hm₀ ↦ ?_⟩
  -- Induction on a bound `N (δ / 2)` of the mass, which drops by `δ / 2` from a level to the next.
  obtain ⟨N, hmN⟩ : ∃ N : ℕ, m ≤ N * (δ / 2) :=
    ⟨⌈m / (δ / 2)⌉₊, (div_le_iff₀ (half_pos hδ)).1 (Nat.le_ceil _)⟩
  induction N generalizing p u s ε w₀ m ε₀ ρ₁ f with
  | zero => exact (hm₀.not_ge (by simpa using hmN)).elim
  | succ N ih =>
    -- The level at `w₀` keeps the part `m - min (δ / 2) (m / 2)` of the mass in the unit disc.
    obtain ⟨φ, ε', s', Z, v, q, m', hφ, hL, hZm⟩ := hlevel hu hfl hint hA hp hε hε₀ hsw hρ₁ hf hm
      (a := m - min (δ / 2) (m / 2)) (by linarith [min_le_right (δ / 2) (m / 2)])
      (by linarith [lt_min (half_pos hδ) (half_pos hm₀)])
      (by linarith [min_le_left (δ / 2) (m / 2)])
    -- Its masses lie between `δ` and `m - δ / 2`.
    have hmass (z : ℝ × ℝ) (hz : z ∈ Z) : δ / 2 ≤ m' z ∧ m' z + δ / 2 ≤ m := by
      obtain ⟨h₁, h₂⟩ := hZm z hz
      refine ⟨by linarith, ?_⟩
      rcases le_total (δ / 2) (m / 2) with h | h
      · rw [min_eq_left h] at h₂
        linarith
      · rw [min_eq_right h] at h₂
        linarith
    -- The concentration at each bubbling point is of the form assumed, for the composed centres
    -- and scales, so the induction hypothesis applies there along every further subsequence.
    rw [Nat.cast_succ, add_mul, one_mul] at hmN
    have hchild (z : ℝ × ℝ) (hz : z ∈ Z) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
        ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ IsBubbleTree ω (fun n ↦ Ks (p (φ ((ψ ∘ ψ') n))))
          (fun n ↦ Kt (p (φ ((ψ ∘ ψ') n)))) J₀ e (δ / 2) (u ∘ φ ∘ (ψ ∘ ψ'))
          ((fun n ↦ s (φ n) + ε (φ n) • s' n) ∘ (ψ ∘ ψ'))
          ((fun n ↦ ε (φ n) * ε' n) ∘ (ψ ∘ ψ')) z (m' z) := by
      have hL' := hL.comp_strictMono hψ
      have hφψ := (hφ.comp hψ).tendsto_atTop
      have hE := hL'.tendsto_mul_scale (hφψ.eventually hε) (hε₀.comp hφψ)
      exact ih (p := p ∘ φ ∘ ψ) (u := u ∘ φ ∘ ψ)
        (s := fun n ↦ s (φ (ψ n)) + ε (φ (ψ n)) • s' (ψ n))
        (ε := fun n ↦ ε (φ (ψ n)) * ε' (ψ n)) (w₀ := z) (m := m' z) (ε₀ := 0)
        (ρ₁ := 1) (f := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (fun _ ↦ hu _)
        (fun _ ↦ hfl _) (fun _ ↦ hint _) (fun _ ↦ hA _) (hp.comp hφψ)
        (hE.eventually self_mem_nhdsWithin) (tendsto_nhds_of_tendsto_nhdsWithin hE)
        (hL'.tendsto_add_smul (hε₀.comp hφψ) (hsw.comp hφψ) z) one_pos
        hL.integrable.integrableOn (hL'.tendsto_setIntegral_ball_sdiff hz)
        (by linarith [hmass z hz]) (by linarith [hmass z hz])
    -- One subsequence carries the trees at all the finitely many bubbling points.
    obtain ⟨χ, hχ, hT⟩ := extraction_forall_mem_finset (s := Z)
      (P := fun z ψ ↦ IsBubbleTree ω (fun n ↦ Ks (p (φ (ψ n)))) (fun n ↦ Kt (p (φ (ψ n)))) J₀ e
        (δ / 2) (u ∘ φ ∘ ψ) ((fun n ↦ s (φ n) + ε (φ n) • s' n) ∘ ψ)
        ((fun n ↦ ε (φ n) * ε' n) ∘ ψ) z (m' z))
      hchild fun z _ ψ ψ' hψ' h ↦ h.comp_strictMono hψ'
    exact ⟨φ ∘ χ, hφ.comp hχ, .intro (ε' ∘ χ) (s' ∘ χ) Z v q m' _ (hL.comp_strictMono hχ)
      ⟨by linarith [min_le_right (δ / 2) (m / 2)], by linarith [min_le_left (δ / 2) (m / 2)]⟩
      hmass hT⟩

/-- *The bubble tree at a bubbling point of solutions of a family.* Let {lean}`ω` be a nondegenerate
two-form on a compact boundaryless manifold {lean}`M`, and let the family of Floer data $`J_p`,
$`K_{s,p}`, $`K_{t,p}` satisfy the hypotheses of
{name}`IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_discrete` near
{lean}`p₀` and {lean}`closedBall z₀ ρ`, with the structure $`J_{p_0}(z_0, \cdot)` frozen at the
limit parameter and at {lean}`z₀` equal to a smooth almost complex structure {lean}`J₀`. There is a
mass gap $`\eta > 0` with the following property.

Let $`u_n` be smooth solutions on $`B_{\rho}(z_0)` of the Floer equation for the data at parameters
$`p_n \to p_0`, with integrable energy densities of integral at most $`A`, whose energy concentrates
a mass $`m > 0` at {lean}`z₀`: for small $`r > 0`, the energies of $`u_n` over $`B_r(z_0)` converge
to $`m + \int_{B_r(z_0) \setminus \{z_0\}} f`, for a function $`f` integrable on
$`B_{\rho}(z_0) \setminus \{z_0\}`, as at each bubbling point of Gromov–Floer compactness. Then
along a subsequence $`\varphi` the solutions carry a bubble tree at {lean}`z₀` of mass $`m` with
mass gap $`\eta` ({name}`TauCeti.SmoothTwoForm.IsBubbleTree`), for the trivial rescaling
$`w \mapsto u_n(0 + 1 \cdot w)` and the energies of the data at the parameters $`p_{\varphi n}`. -/
theorem exists_pos_forall_exists_isBubbleTree_of_tendsto_setIntegral_ball
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ : ℝ}
    (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    (hJ₀ : ∀ x, J p₀ z₀ x = J₀.almostComplexStructureAt x) :
    ∃ η > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A m : ℝ⦄ ⦃f : ℝ × ℝ → ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) →
      Tendsto p atTop (𝓝 p₀) →
      IntegrableOn f (ball z₀ ρ \ {z₀}) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z₀ r,
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
        (𝓝 (m + ∫ y in ball z₀ r \ {z₀}, f y))) →
      0 < m → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        IsBubbleTree ω (fun n ↦ Ks (p (φ n))) (fun n ↦ Kt (p (φ n))) J₀ e η (u ∘ φ) (fun _ ↦ 0)
          (fun _ ↦ 1) z₀ m := by
  obtain ⟨η, hη, htree⟩ := exists_pos_forall_exists_isBubbleTree hω he he_inj hW hC hρ hCW hJ hXs
    hXt hJt hc hJc hBs hBt hJ₀
  refine ⟨η, hη, fun p u A m f hu hfl hint hA hp hf hm hm₀ ↦ ?_⟩
  -- The rescaling `w ↦ 0 + 1 • w` of the solutions themselves, concentrating at `z₀`.
  exact htree (s := fun _ ↦ 0) (ε := fun _ ↦ 1) (w₀ := z₀) hu hfl hint hA hp
    (.of_forall fun _ ↦ one_pos) tendsto_const_nhds (by simp) hρ hf
    (by simpa only [zero_add, one_smul, one_mul] using hm) hm₀

/-- *Bubble trees at all the bubbling points at once, for a family of data.* Let {lean}`ω` be a
nondegenerate two-form on a compact boundaryless manifold {lean}`M`, and let the family of Floer
data $`J_p`, $`K_{s,p}`, $`K_{t,p}`, over a finite-dimensional normed space {lean}`P` of parameters,
be jointly $`C^2` in the charts of {lean}`M` on an open set {lean}`W` containing $`C \times U`, for
an open set {lean}`U` of the plane and a neighbourhood {lean}`C` of {lean}`p₀`. Let the structures
be tamed by {lean}`ω` on $`C \times U`, and uniformly tame with respect to {lean}`e`, with bounded
Hamiltonian vector fields, over $`C \times D` for every compact subset $`D` of {lean}`U`. Let $`u_n`
be smooth solutions on {lean}`U` of the Floer equation for the data at parameters $`p_n \to p_0`,
with integrable energy densities, and let a finite set $`Z \subseteq U`, at each point $`z` of which
the structure $`J_{p_0}(z, \cdot)` frozen at the limit parameter is a smooth almost complex
structure, carry masses $`m(z) > 0`: for small $`r > 0`, the energies of $`u_n` over $`B_r(z)`
converge to $`m(z) + \int_{B_r(z) \setminus \{z\}} f` for a function {lean}`f` integrable on
{lean}`U \ Z`, as at the bubbling points of Gromov–Floer compactness over a parameter window, where
{lean}`f` is the energy density of the limit. Then along one subsequence $`\varphi` every $`z \in Z`
carries a bubble tree of mass $`m(z)`, for the structure $`J_0 = J_{p_0}(z, \cdot)` frozen at $`z`
and the energies of the data at the parameters $`p_{\varphi n}`, with a mass gap $`\eta > 0`
depending on $`z`. -/
theorem exists_strictMono_forall_mem_exists_isBubbleTree_parametric (hω : ω.IsNondegenerate)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))}
    {C : Set P} {p₀ : P} {U : Set (ℝ × ℝ)} (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hU : IsOpen U)
    (hCU : C ×ˢ U ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D, IsCompact D → D ⊆ U → ∃ c > 0, ∀ p ∈ C, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hB : ∀ D, IsCompact D → D ⊆ U → ∃ B, ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {p : ℕ → P} (hp : Tendsto p atTop (𝓝 p₀)) {u : ℕ → ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)}
    {m f : ℝ × ℝ → ℝ} (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) y (u n y))
      (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) U)
    (hZU : ↑Z ⊆ U)
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p₀ z x v = J₀ x v)
    (hf : IntegrableOn f (U \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r,
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J p₀ z x v = J₀ x v) ∧ ∃ η > 0,
        IsBubbleTree ω (fun n ↦ Ks (p (φ n))) (fun n ↦ Kt (p (φ n))) J₀ e η (u ∘ φ) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m z) := by
  refine extraction_forall_mem_finset (fun z hz ψ hψ ↦ ?_) fun z _ ψ ψ' hψ' ↦ ?_
  · -- An open disc about `z` inside `U`, meeting `Z` only at `z`.
    obtain ⟨ρ', hρ', hρ'U⟩ := Metric.isOpen_iff.1
      (hU.sdiff ((Z.finite_toSet.subset sdiff_subset).isClosed (s := ↑Z \ {z})))
      z ⟨hZU hz, fun h ↦ h.2 rfl⟩
    -- A smaller closed disc, of a radius `ρ` at which the energies converge, on which the data
    -- are uniformly tame and bounded.
    obtain ⟨ρ, hmρ, hρ, hρρ'⟩ := ((hm z hz).and (Ioo_mem_nhdsGT hρ')).exists
    have hDU' : closedBall z ρ ⊆ U \ (↑Z \ {z}) := (closedBall_subset_ball hρρ').trans hρ'U
    have hDU : closedBall z ρ ⊆ U := hDU'.trans sdiff_subset
    have hBU : ball z ρ ⊆ U := ball_subset_closedBall.trans hDU
    have hBZ : ball z ρ \ {z} ⊆ U \ ↑Z := fun y hy ↦
      ⟨hBU hy.1, fun hyZ ↦ (hDU' (ball_subset_closedBall hy.1)).2 ⟨hyZ, hy.2⟩⟩
    obtain ⟨J₀, hJ₀z⟩ := hJ₀ z hz
    obtain ⟨c, hc, hJcD⟩ := hJc _ (isCompact_closedBall z _) hDU
    obtain ⟨B, hBD⟩ := hB _ (isCompact_closedBall z _) hDU
    obtain ⟨η, hη, htree⟩ := exists_pos_forall_exists_isBubbleTree_of_tendsto_setIntegral_ball hω
      he he_inj hW hC hρ ((prod_mono subset_rfl hDU).trans hCU) hJ hXs hXt
      (fun q hq y hy ↦ hJt q hq y (hDU hy)) hc hJcD (fun q hq y hy x ↦ (hBD q hq y hy x).1)
      (fun q hq y hy x ↦ (hBD q hq y hy x).2) fun x ↦ AlmostComplexStructure.ext fun v ↦ by
        rw [hJ₀z, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    -- The energies over the disc converge, so they are bounded.
    obtain ⟨A, hA⟩ := (hmρ.comp hψ.tendsto_atTop).bddAbove_range
    obtain ⟨ψ', hψ', hT⟩ := htree (p := p ∘ ψ) (u := u ∘ ψ) (A := A) (m := m z) (f := f)
      (fun n ↦ (hu (ψ n)).mono hBU) (fun n y hy ↦ hfl (ψ n) y (hBU hy))
      (fun n ↦ (hint (ψ n)).mono_set hBU) (fun n ↦ hA ⟨n, rfl⟩) (hp.comp hψ.tendsto_atTop)
      (hf.mono_set hBZ) ((hm z hz).mono fun r hr ↦ hr.comp hψ.tendsto_atTop) (hm₀ z hz)
    exact ⟨ψ', hψ', J₀, hJ₀z, η, hη, hT⟩
  · -- Bubble trees pass to subsequences.
    rintro ⟨J₀, hJ₀z, η, hη, hT⟩
    exact ⟨J₀, hJ₀z, η, hη, hT.comp_strictMono hψ'⟩

end Parametric

variable {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {U : Set (ℝ × ℝ)}

/-- *Bubble trees at all the bubbling points at once.* Let {lean}`ω` be a nondegenerate two-form on
a compact boundaryless manifold {lean}`M`, and let the Floer data {lean}`J`, $`K_s`, $`K_t` on an
open set {lean}`U` of the plane be $`C^2` in the charts of {lean}`M`, tamed by {lean}`ω`, uniformly
tame with respect to {lean}`e` and with bounded Hamiltonian vector fields over every compact subset
of {lean}`U`. Let $`u_n` be smooth Floer solutions on {lean}`U` with integrable energy densities,
and let a finite set $`Z \subseteq U`, at each point $`z` of which the frozen structure
$`J(z, \cdot)` is a smooth almost complex structure, carry masses $`m(z) > 0`: for small $`r > 0`,
the energies of $`u_n` over $`B_r(z)` converge to $`m(z) + \int_{B_r(z) \setminus \{z\}} f` for a
function {lean}`f` integrable on {lean}`U \ Z`, as at the bubbling points of Gromov–Floer
compactness, where {lean}`f` is the energy density of the limit. Then along one subsequence
$`\varphi` every $`z \in Z` carries a bubble tree of mass $`m(z)`, for the structure
$`J_0 = J(z, \cdot)` frozen at $`z`, with a mass gap $`\eta > 0` depending on $`z`.

This is the case of a one-point parameter space of
{name}`IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree_parametric`. -/
theorem exists_strictMono_forall_mem_exists_isBubbleTree (hω : ω.IsNondegenerate)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) (hU : IsOpen U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJc : ∀ D, IsCompact D → D ⊆ U → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ D, IsCompact D → D ⊆ U → ∃ B, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {u : ℕ → ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)} {m f : ℝ × ℝ → ℝ}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) U) (hZU : ↑Z ⊆ U)
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hf : IntegrableOn f (U \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r,
      ω.floerEnergyDensity Ks Kt (u n) y) atTop (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J z x v = J₀ x v) ∧ ∃ η > 0,
        IsBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z
          (m z) := by
  -- The constant family over the one-point parameter space `Unit`, on `W = univ × U`.
  have hπ (α : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ U) ×ˢ (extChartAt I α).target) (U ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  exact exists_strictMono_forall_mem_exists_isBubbleTree_parametric (J := fun (_ : Unit) ↦ J)
    (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (p₀ := ()) (p := fun _ ↦ ()) hω he he_inj
    (isOpen_univ.prod hU) univ_mem hU subset_rfl
    (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hπ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α) (hπ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α) (hπ α))
    (fun _ _ ↦ hJt) (fun D hD hDU ↦ (hJc D hD hDU).imp fun _ h ↦ ⟨h.1, fun _ _ ↦ h.2⟩)
    (fun D hD hDU ↦ (hB D hD hDU).imp fun _ h _ _ ↦ h) tendsto_const_nhds hu hfl hint hZU hJ₀
    hf hm hm₀

/-- *Bubble trees at all the bubbling points at once, for Floer data on the whole plane.* Let
{lean}`ω` be a nondegenerate two-form on a compact boundaryless manifold {lean}`M`, let
$`K = K_s ds + K_t dt` be a perturbation datum on the plane $`\mathbb{R} \times \mathbb{R}` with
$`C^3` components, let $`J(z, x)` be structures on the tangent spaces of {lean}`M`, tamed by
{lean}`ω` and $`C^2` read in the chart at every point of {lean}`M`, and let $`e : M \to F` be an
injective $`C^1` map into a normed space. Then the conclusion of
{name}`exists_strictMono_forall_mem_exists_isBubbleTree` holds for Floer solutions on any open set
{lean}`U` of the plane: on the compact manifold {lean}`M` the structures are uniformly tame with
respect to {lean}`e`, and the pushforwards by {lean}`e` of the Hamiltonian vector fields are
bounded, over every compact subset of the plane. -/
theorem exists_strictMono_forall_mem_exists_isBubbleTree_of_contMDiff (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hU : IsOpen U) {u : ℕ → ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)}
    {m f : ℝ × ℝ → ℝ} (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) U) (hZU : ↑Z ⊆ U)
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hf : IntegrableOn f (U \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r,
      ω.floerEnergyDensity Ks Kt (u n) y) atTop (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J z x v = J₀ x v) ∧ ∃ η > 0,
        IsBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z
          (m z) := by
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry K))
      (α : M) :
      ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α K) (U ×ˢ (extChartAt I α).target) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (fun _ _ _ ↦ hK.contMDiffAt) α).mono
      (prod_mono (subset_univ _) subset_rfl)
  -- Over every compact set `D` of the domain, on the compact manifold `M`, the structures are
  -- uniformly tame and the pushforwards of the Hamiltonian vector fields are bounded.
  have hcB {D : Set (ℝ × ℝ)} (hD : IsCompact D) :=
    hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le hD
      (fun α ↦ (hJ α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl)) (fun z _ ↦ hJt z)
      (fun _ _ _ ↦ hKs.contMDiffAt.of_le (by norm_num))
      (fun _ _ _ ↦ hKt.contMDiffAt.of_le (by norm_num)) he
  refine hω.exists_strictMono_forall_mem_exists_isBubbleTree
    (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hU
    (fun α ↦ (hJ α).mono (prod_mono (subset_univ _) subset_rfl)) (hX hKs) (hX hKt)
    (fun z _ ↦ hJt z) (fun D hD _ ↦ (hcB hD).imp fun _ ⟨hc, _, hJc, _⟩ ↦ ⟨hc, hJc⟩)
    (fun D hD _ ↦ have ⟨_, _, B, _, hB⟩ := hcB hD; ⟨B, hB⟩) hu hfl hint hZU hJ₀ hf hm hm₀

end IsNondegenerate

end Construction

end TauCeti.SmoothTwoForm
