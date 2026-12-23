/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Converse
-- Non-public: the corner and logarithm asymptotics, the corner power coordinate, the comparison
-- with the model of an end of opening `2 * π`, Schwarz reflection and the accompanying
-- conjugation-symmetric limit transfer, the branch facts for a power with a real base point, and
-- partial fractions are used only in proofs.
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.Complex.Conformal.PreSchwarzian
import TauCeti.Analysis.Complex.Conformal.Reflection.Corner
import TauCeti.Analysis.Complex.Conformal.Reflection.HalfStripExterior
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.Contour.PolarPart.PartialFraction
import scripts.DocRoles

set_option doc.verso true

/-!
# The prevertex residues of the pre-Schwarzian derivative

A conformal map of the upper half-plane onto a polygon is holomorphic across each open boundary
interval between two consecutive prevertices, and its pre-Schwarzian derivative
$`\operatorname{logDeriv}(\operatorname{deriv}(f)) = f'' / f'` continues across those intervals to a
conjugation-symmetric function $`\varphi` holomorphic off the prevertices. This file computes the
residue of $`\varphi` at a prevertex and turns the resulting partial-fraction expansion into the
Schwarz--Christoffel formula.

At a prevertex the map has a *corner power form*: $`f = w + h^{\beta}` near the prevertex inside the
upper half-plane, for a holomorphic $`h` with a simple zero there, where $`\beta` is the interior
angle divided by $`\pi`. The pre-Schwarzian derivative of such an $`f` has residue asymptotic
$`(z - x) \cdot f''(z) / f'(z) \to \beta - 1` from above, and conjugation symmetry propagates that
asymptotic to the punctured neighbourhood, so $`\beta - 1` is the residue of $`\varphi` at the
prevertex. A prevertex may instead be carried to a vertex at infinity. If that vertex has opening
$`\beta \cdot \pi` with $`0 < \beta < 2`, then $`f` is a negative power $`h^{-\beta}` up to an
affine map and the residue is $`-\beta - 1`; if it lies between two parallel sides, then $`f` is a
logarithm of a holomorphic function with a simple zero, up to an affine map, and the residue is
$`-1`. If the two parallel sides point the same way, so that the vertex at infinity has opening
$`2 \cdot \pi`, comparison with an explicit model of that end gives the residue $`-3`. Once each
prevertex contributes its residue and $`\varphi` decays at infinity, partial fractions identify
$`\varphi` with $`\sum_i e(i) / (z - a(i))` and the integration theorem identifies $`f` itself with
an affine image of the Schwarz--Christoffel primitive.

## Main results

* {forward}`TauCeti.tendsto_sub_mul_nhdsNE_of_tendsto_nhdsWithin_im_pos` -- for a
  conjugation-symmetric $`\varphi`, a residue asymptotic from the upper half-plane holds on the
  punctured neighbourhood.
* {forward}`TauCeti.tendsto_sub_mul_nhdsNE_of_eqOn_add_cpow` -- the continuation of the
  pre-Schwarzian derivative of a map with a corner power form has residue asymptotic $`\beta - 1` at
  the corner.
* {forward}`TauCeti.tendsto_sub_mul_nhdsNE_of_sector` -- the same residue, derived from the
  geometric sector and boundary-ray conditions at a polygonal corner.
* {forward}`TauCeti.tendsto_sub_mul_nhdsNE_of_eqOn_div` -- the residue $`-\beta - 1` at a prevertex
  carried to a vertex at infinity of opening $`\beta \cdot \pi`.
* {forward}`TauCeti.tendsto_sub_mul_nhdsNE_of_eqOn_exp` -- the residue $`-1` at a prevertex carried
  to an end between two parallel sides.
* {forward}`TauCeti.tendsto_sub_mul_nhdsNE_of_halfStripExterior` -- the residue $`-3` at a prevertex
  carried to an end of opening $`2 \cdot \pi`.
* {forward}`TauCeti.eqOn_const_mul_schwarzChristoffelPrimitive_add_of_tendsto` -- a map of the upper
  half-plane whose pre-Schwarzian derivative continues with at most simple poles of residues
  $`e(i)` at the prevertices $`a(i)` and decays at infinity is an affine image of the
  Schwarz--Christoffel primitive for those data.

## References

* L. Ahlfors, _Complex Analysis_, Ch. 6, Section 2.
* T. Driscoll and L. Trefethen, _Schwarz--Christoffel Mapping_, Ch. 2.
-/

public section

open Bornology Complex Filter Set Topology UpperHalfPlane

namespace TauCeti

/-! ### The residue at a single prevertex -/

/-- *A residue asymptotic from above extends to a punctured disc.* Let {lean}`φ` be holomorphic on a
punctured disc about a real point {lean}`x` and symmetric under conjugation. If
$`(z - x) \cdot \varphi(z)` tends to {lean}`L` as $`z` tends to {lean}`x` through the upper
half-plane, then it tends to {lean}`L` from any direction. -/
theorem tendsto_sub_mul_nhdsNE_of_tendsto_nhdsWithin_im_pos {φ : ℂ → ℂ} {x r : ℝ} {L : ℂ}
    (hr : 0 < r) (hφ : DifferentiableOn ℂ φ (Metric.ball (x : ℂ) r \ {(x : ℂ)}))
    (hφconj : ∀ z ∈ Metric.ball (x : ℂ) r \ {(x : ℂ)},
      φ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (φ z))
    (hlim : Tendsto (fun z => (z - (x : ℂ)) * φ z) (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 L)) :
    Tendsto (fun z => (z - (x : ℂ)) * φ z) (𝓝[≠] (x : ℂ)) (𝓝 L) := by
  have hmul : DifferentiableOn ℂ (fun z => (z - (x : ℂ)) * φ z)
      (Metric.ball (x : ℂ) r \ {(x : ℂ)}) :=
    (by fun_prop : Differentiable ℂ fun z : ℂ => z - (x : ℂ)).differentiableOn.mul hφ
  have hconj : ∀ z ∈ Metric.ball (x : ℂ) r \ {(x : ℂ)},
      ((starRingEnd ℂ) z - (x : ℂ)) * φ ((starRingEnd ℂ) z) =
        (starRingEnd ℂ) ((z - (x : ℂ)) * φ z) := fun z hz =>
    calc ((starRingEnd ℂ) z - (x : ℂ)) * φ ((starRingEnd ℂ) z)
        = ((starRingEnd ℂ) z - (starRingEnd ℂ) ((x : ℝ) : ℂ)) * (starRingEnd ℂ) (φ z) := by
          rw [Complex.conj_ofReal x, hφconj z hz]
      _ = (starRingEnd ℂ) ((z - (x : ℂ)) * φ z) := by rw [← map_sub, ← map_mul]
  exact tendsto_nhdsNE_of_tendsto_nhdsWithin_im_pos hr hmul hconj hlim

/-- *The pre-Schwarzian derivative has residue asymptotic $`\beta - 1` at a corner.* Let {lean}`φ`
be holomorphic on a punctured disc about a real point {lean}`x`, symmetric under conjugation, and
agree with the pre-Schwarzian derivative of {lean}`f` above the axis near {lean}`x`. If {lean}`f`
has the corner power form $`w + h^{\beta}` there, with {lean}`h` holomorphic and having a simple
zero at {lean}`x`, then $`(z - x) \cdot \varphi(z)` tends to $`\beta - 1` as $`z` tends to {lean}`x`
from any direction. -/
theorem tendsto_sub_mul_nhdsNE_of_eqOn_add_cpow {φ f h : ℂ → ℂ} {x r : ℝ} {U : Set ℂ} {w β : ℂ}
    (hr : 0 < r) (hφ : DifferentiableOn ℂ φ (Metric.ball (x : ℂ) r \ {(x : ℂ)}))
    (hφconj : ∀ z ∈ Metric.ball (x : ℂ) r \ {(x : ℂ)},
      φ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (φ z))
    (hφf : EqOn φ (logDeriv (deriv f)) (upperHalfPlaneSet ∩ U))
    (hU : IsOpen U) (hxU : (x : ℂ) ∈ U) (hh : DifferentiableOn ℂ h U) (hhx : h (x : ℂ) = 0)
    (hdh : deriv h (x : ℂ) ≠ 0) (hslit : ∀ z ∈ upperHalfPlaneSet ∩ U, h z ∈ slitPlane)
    (hβ : β ≠ 0) (hf : EqOn f (fun z => w + h z ^ β) (upperHalfPlaneSet ∩ U)) :
    Tendsto (fun z => (z - (x : ℂ)) * φ z) (𝓝[≠] ((x : ℝ) : ℂ)) (𝓝 (β - 1)) := by
  -- `U` is a neighbourhood of `x`, so that filter is the whole upper half-plane filter.
  have hfilter : 𝓝[upperHalfPlaneSet ∩ U] ((x : ℝ) : ℂ) = 𝓝[upperHalfPlaneSet] ((x : ℝ) : ℂ) := by
    rw [inter_comm]
    exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU))
  -- The corner asymptotic, taken along the part of the upper half-plane inside `U`.
  have hcorner := tendsto_sub_mul_logDeriv_deriv_of_eqOn_add_cpow hU hxU hh hhx hdh
    (isOpen_upperHalfPlaneSet.inter hU) inter_subset_right hslit hβ hf
  have hcornerφ : Tendsto (fun z => (z - (x : ℂ)) * φ z)
      (𝓝[upperHalfPlaneSet ∩ U] ((x : ℝ) : ℂ)) (𝓝 (β - 1)) := hcorner.congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hφf hz])
  rw [hfilter] at hcornerφ
  exact tendsto_sub_mul_nhdsNE_of_tendsto_nhdsWithin_im_pos hr hφ hφconj hcornerφ

/-- *The pre-Schwarzian residue at a polygonal corner is its normalized angle minus one.* After
translating the vertex {lean}`f x` and rotating and scaling by {lean}`b`, suppose a holomorphic map
is continuous and injective on the closed upper part of a conjugation-symmetric open neighborhood
{lean}`Ω` of {lean}`x`. Suppose it takes the open upper part into the sector
$`|\arg w| < \beta \cdot \pi / 2`, with boundary values on its two rays. If its pre-Schwarzian has a
conjugation-symmetric holomorphic continuation {lean}`φ` to a punctured disc about {lean}`x`, then
$`(z - x) \cdot \varphi(z) \to \beta - 1` from every direction. Both convex and reentrant corners
are allowed. No power representation or boundary differentiability is assumed. -/
theorem tendsto_sub_mul_nhdsNE_of_sector {φ f : ℂ → ℂ} {x r β : ℝ} {Ω : Set ℂ} {b : ℂ}
    (hr : 0 < r) (hφ : DifferentiableOn ℂ φ (Metric.ball (x : ℂ) r \ {(x : ℂ)}))
    (hφconj : ∀ z ∈ Metric.ball (x : ℂ) r \ {(x : ℂ)},
      φ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (φ z))
    (hφf : EqOn φ (logDeriv (deriv f)) (upperHalfPlaneSet ∩ Ω))
    (hβ : β ∈ Ioo (0 : ℝ) 2) (hΩopen : IsOpen Ω)
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hx : (x : ℂ) ∈ Ω)
    (hcont : ContinuousOn f (Ω ∩ {z : ℂ | 0 ≤ z.im}))
    (hholo : DifferentiableOn ℂ f (Ω ∩ {z : ℂ | 0 < z.im}))
    (hinj : InjOn f (Ω ∩ {z : ℂ | 0 ≤ z.im}))
    (hsector : ∀ z ∈ Ω, 0 < z.im → |((f z - f x) / b).arg| < β * Real.pi / 2)
    (hrays : ∀ z ∈ Ω, z.im = 0 → f z ≠ f x →
      |((f z - f x) / b).arg| = β * Real.pi / 2) :
    Tendsto (fun z => (z - (x : ℂ)) * φ z) (𝓝[≠] (x : ℂ)) (𝓝 ((β : ℂ) - 1)) := by
  -- `b = 0` is impossible: it would force `f` to be constant on the real points near `x`.
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩopen _ hx
    have hz : ((x + ε / 2 : ℝ) : ℂ) ∈ Ω := hball (by
      rw [Metric.mem_ball, Complex.dist_eq]
      simp [abs_of_pos hε]
      linarith)
    have hfz : f ((x + ε / 2 : ℝ) : ℂ) = f x := by
      by_contra hne
      have h0 := hrays _ hz (by simp) hne
      simp at h0
      have := hβ.1
      have := Real.pi_pos
      nlinarith
    have h := congrArg Complex.re (hinj ⟨hz, by simp⟩ ⟨hx, by simp⟩ hfz)
    simp at h
    linarith
  let g : ℂ → ℂ := fun z => (f z - f x) / b
  have hginj : InjOn g (Ω ∩ {z : ℂ | 0 ≤ z.im}) := by
    intro z hz w hw hzw
    exact hinj hz hw (by simpa [g, div_left_inj₀ hb] using hzw)
  obtain ⟨h, hh, -, hhx, hdh, hpow, hright, -, -⟩ :=
    exists_differentiableOn_injOn_cpow_eq_of_sector (f := g) hβ hΩopen hΩ hx
      (by simp [g]) ((hcont.sub continuousOn_const).div_const b)
      ((hholo.sub_const (f x)).div_const b) hginj hsector
      (fun z hz hzim hgz => hrays z hz hzim (fun heq => hgz (by simp [g, heq])))
  have hφg : EqOn φ (logDeriv (deriv g)) (upperHalfPlaneSet ∩ Ω) := fun z hz =>
    (hφf hz).trans (logDeriv_deriv_sub_div_const f (f x) hb z).symm
  apply tendsto_sub_mul_nhdsNE_of_eqOn_add_cpow (f := g) (h := h) (w := 0)
    hr hφ hφconj hφg hΩopen hx hh hhx hdh
  · intro z hz
    exact mem_slitPlane_iff.mpr (Or.inl (hright z hz.2 hz.1))
  · exact ofReal_ne_zero.mpr hβ.1.ne'
  · intro z hz
    have hz0 : 0 < z.im := hz.1
    simpa only [zero_add] using (hpow ⟨hz.2, hz0.le⟩).symm

/-- *The pre-Schwarzian residue at a sector end at infinity is $`-\beta - 1`.* Let {lean}`φ` be
holomorphic on a punctured disc about a real point {lean}`x`, symmetric under conjugation, and agree
with the pre-Schwarzian derivative of {lean}`f` above the axis near {lean}`x`. Invert the target
about {lean}`c` and rotate and scale it, by $`w \mapsto b / (w - c)`. Suppose the result extends to
a function {lean}`g` with {lean}`g x = 0` which is continuous and injective on the closed upper part
of a conjugation-symmetric open neighbourhood {lean}`Ω` of {lean}`x`, takes the open upper part into
the sector $`|\arg w| < \beta \cdot \pi / 2`, where $`0 < \beta < 2`, and has its other boundary
values on the two bounding rays. Then $`(z - x) \cdot \varphi(z) \to -\beta - 1` as $`z` tends to
{lean}`x` from any direction.

In terms of {lean}`f`, the hypotheses say that {lean}`f` tends to infinity at {lean}`x` and near
{lean}`x` fills a sector of opening $`\beta \cdot \pi` at infinity, between two unbounded sides on
lines through {lean}`c`, with the real points on either side of {lean}`x` carried to those sides. So
the prevertex {lean}`x` represents a vertex at infinity of opening $`\beta \cdot \pi`, and its
turning exponent is $`-\beta - 1`. This is the finite-prevertex counterpart of
{name}`TauCeti.tendsto_mul_logDeriv_deriv_upperHalfPlaneSet_of_eqOn_div_neg_inv`. -/
theorem tendsto_sub_mul_nhdsNE_of_eqOn_div {φ f g : ℂ → ℂ} {x r β : ℝ} {Ω : Set ℂ} {c b : ℂ}
    (hr : 0 < r) (hφ : DifferentiableOn ℂ φ (Metric.ball (x : ℂ) r \ {(x : ℂ)}))
    (hφconj : ∀ z ∈ Metric.ball (x : ℂ) r \ {(x : ℂ)},
      φ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (φ z))
    (hφf : EqOn φ (logDeriv (deriv f)) (upperHalfPlaneSet ∩ Ω))
    (hβ : β ∈ Ioo (0 : ℝ) 2) (hΩopen : IsOpen Ω)
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hx : (x : ℂ) ∈ Ω)
    (hholo : DifferentiableOn ℂ f (Ω ∩ {z : ℂ | 0 < z.im}))
    (hgf : EqOn g (fun z => b / (f z - c)) (Ω ∩ {z : ℂ | 0 < z.im}))
    (hgx : g x = 0) (hcont : ContinuousOn g (Ω ∩ {z : ℂ | 0 ≤ z.im}))
    (hinj : InjOn g (Ω ∩ {z : ℂ | 0 ≤ z.im}))
    (hsector : ∀ z ∈ Ω, 0 < z.im → |(g z).arg| < β * Real.pi / 2)
    (hrays : ∀ z ∈ Ω, z.im = 0 → g z ≠ 0 → |(g z).arg| = β * Real.pi / 2) :
    Tendsto (fun z => (z - (x : ℂ)) * φ z) (𝓝[≠] (x : ℂ)) (𝓝 (-(β : ℂ) - 1)) := by
  -- `b = 0` is impossible: it would make `g` vanish above the axis, against injectivity.
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩopen _ hx
    have hz : (x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ Ω := hball (by
      rw [Metric.mem_ball, Complex.dist_eq]
      simp [abs_of_pos hε]
      linarith)
    have him : 0 < ((x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I).im := by simpa using hε
    have h := congrArg Complex.im (hinj ⟨hz, him.le⟩ ⟨hx, by simp⟩
      ((hgf ⟨hz, him⟩).trans (by simp [hgx])))
    simp at h
    linarith
  -- Above the axis `g` omits its value `0` at `x`, so `f` omits `c` there.
  have hden : ∀ z ∈ Ω ∩ {z : ℂ | 0 < z.im}, f z - c ≠ 0 := fun z hz h0 => by
    have him : 0 < z.im := hz.2
    have hzx := hinj ⟨hz.1, him.le⟩ ⟨hx, by simp⟩ ((hgf hz).trans (by simp [h0, hgx]))
    simp [hzx] at him
  have hgd : DifferentiableOn ℂ g (Ω ∩ {z : ℂ | 0 < z.im}) :=
    ((differentiableOn_const b).div (hholo.sub_const c) hden).congr fun z hz => hgf hz
  -- The power coordinate at the corner `x` of `g`: `g = h ^ β` with `h` having a simple zero.
  obtain ⟨h, hh, -, hhx, hdh, hpow, hright, -, -⟩ :=
    exists_differentiableOn_injOn_cpow_eq_of_sector hβ hΩopen hΩ hx hgx hcont hgd hinj hsector
      hrays
  -- So the normalized map `(f - c) / b = g⁻¹` is the corner power `h ^ (-β)`, ...
  have hpowF : EqOn (fun z => (f z - c) / b) (fun z => 0 + h z ^ (-(β : ℂ)))
      (upperHalfPlaneSet ∩ Ω) := fun z hz => by
    have him : 0 < z.im := hz.1
    have hgz : h z ^ (β : ℂ) = g z := hpow ⟨hz.2, him.le⟩
    simp only [zero_add, cpow_neg]
    rw [hgz, hgf ⟨hz.2, hz.1⟩, inv_div]
  -- ... and its pre-Schwarzian derivative is that of `f`.
  have hφF : EqOn φ (logDeriv (deriv fun z => (f z - c) / b)) (upperHalfPlaneSet ∩ Ω) :=
    fun z hz => (hφf hz).trans (logDeriv_deriv_sub_div_const f c hb z).symm
  exact tendsto_sub_mul_nhdsNE_of_eqOn_add_cpow hr hφ hφconj hφF hΩopen hx hh hhx hdh
    (fun z hz => mem_slitPlane_iff.mpr (Or.inl (hright z hz.2 hz.1)))
    (neg_ne_zero.mpr (ofReal_ne_zero.mpr hβ.1.ne')) hpowF

/-- *The pre-Schwarzian residue at a parallel-sided end is $`-1`.* Let {lean}`φ` be holomorphic on a
punctured disc about a real point {lean}`x`, symmetric under conjugation, and agree with the
pre-Schwarzian derivative of {lean}`f` above the axis near {lean}`x`. Normalize the target by
$`w \mapsto (w - c) / b` and exponentiate. Suppose the result extends to a function {lean}`g` with
{lean}`g x = 0` which is continuous and injective on the closed upper part of a
conjugation-symmetric open neighbourhood {lean}`Ω` of {lean}`x`, upper half-plane valued above the
axis and real on it. Then $`(z - x) \cdot \varphi(z) \to -1` as $`z` tends to {lean}`x` from any
direction.

The typical source of such a {lean}`g` is a map {lean}`f` which tends to infinity at {lean}`x` and
near {lean}`x` fills a half-strip between two parallel rays, with the real points on either side of
{lean}`x` carried to those rays. Then {lean}`c` and {lean}`b` are chosen so that
$`w \mapsto (w - c) / b` carries the half-strip to
$`\{w \mid \operatorname{re}(w) < 0 \land 0 < \operatorname{im}(w) \land \operatorname{im}(w) < \pi\}`,
which the exponential maps onto the upper half of the unit disc. So the prevertex {lean}`x`
represents a vertex at infinity of opening $`0`, and its turning exponent is $`-1`. This is the
opening-$`0` counterpart of {name}`TauCeti.tendsto_sub_mul_nhdsNE_of_sector`, and the
finite-prevertex counterpart of
{name}`TauCeti.tendsto_mul_logDeriv_deriv_upperHalfPlaneSet_of_eqOn_exp_neg_inv`. -/
theorem tendsto_sub_mul_nhdsNE_of_eqOn_exp {φ f g : ℂ → ℂ} {x r : ℝ} {Ω : Set ℂ} {c b : ℂ}
    (hr : 0 < r) (hφ : DifferentiableOn ℂ φ (Metric.ball (x : ℂ) r \ {(x : ℂ)}))
    (hφconj : ∀ z ∈ Metric.ball (x : ℂ) r \ {(x : ℂ)},
      φ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (φ z))
    (hφf : EqOn φ (logDeriv (deriv f)) (upperHalfPlaneSet ∩ Ω))
    (hΩopen : IsOpen Ω) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hx : (x : ℂ) ∈ Ω)
    (hholo : DifferentiableOn ℂ f (Ω ∩ {z : ℂ | 0 < z.im}))
    (hgf : EqOn g (fun z => exp ((f z - c) / b)) (Ω ∩ {z : ℂ | 0 < z.im}))
    (hgx : g x = 0) (hcont : ContinuousOn g (Ω ∩ {z : ℂ | 0 ≤ z.im}))
    (hreal : ∀ z ∈ Ω, z.im = 0 → (g z).im = 0)
    (hupper : MapsTo g (Ω ∩ {z : ℂ | 0 < z.im}) {z : ℂ | 0 < z.im})
    (hinj : InjOn g (Ω ∩ {z : ℂ | 0 ≤ z.im})) :
    Tendsto (fun z => (z - (x : ℂ)) * φ z) (𝓝[≠] (x : ℂ)) (𝓝 (-1)) := by
  -- `b = 0` is impossible: it would make `g` equal to `1` above the axis, against `hupper`.
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩopen _ hx
    have hz : (x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ Ω := hball (by
      rw [Metric.mem_ball, Complex.dist_eq]
      simp [abs_of_pos hε]
      linarith)
    have him : 0 < ((x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I).im := by simpa using hε
    generalize (x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I = z at hz him
    have h : 0 < (g z).im := hupper ⟨hz, him⟩
    have h0 := hgf ⟨hz, him⟩
    simp only [div_zero, Complex.exp_zero] at h0
    simp [h0] at h
  have hF : DifferentiableOn ℂ (fun z => (f z - c) / b) (Ω ∩ {z : ℂ | 0 < z.im}) :=
    (hholo.sub_const c).div_const b
  have hgd : DifferentiableOn ℂ g (Ω ∩ {z : ℂ | 0 < z.im}) := hF.cexp.congr fun z hz => hgf hz
  -- Schwarz reflection continues `g` across the axis with a simple zero at `x`.
  have hG := differentiableOn_schwarzReflection_of_symmetric hΩopen hΩ hcont hgd hreal
  have hGx : schwarzReflection g x = 0 := by
    rw [schwarzReflection_of_im_nonneg (by simp), hgx]
  have hdG := deriv_schwarzReflection_ne_zero hΩopen hΩ hcont hgd hreal hupper hinj hx
  -- So `(f - c) / b` is a logarithm of a function with a simple zero at `x`, ...
  have hs : IsOpen (upperHalfPlaneSet ∩ Ω) := isOpen_upperHalfPlaneSet.inter hΩopen
  have hexp : EqOn (fun z => exp ((f z - c) / b)) (schwarzReflection g)
      (upperHalfPlaneSet ∩ Ω) := fun z hz => by
    rw [schwarzReflection_of_im_nonneg (le_of_lt hz.1), hgf ⟨hz.2, hz.1⟩]
  have hlog := tendsto_sub_mul_logDeriv_deriv_of_eqOn_exp (hG.analyticAt (hΩopen.mem_nhds hx))
    hGx hdG hs (hF.mono fun z hz => ⟨hz.2, hz.1⟩) hexp
  -- ... and its pre-Schwarzian derivative is that of `f`.
  have hlim : Tendsto (fun z => (z - (x : ℂ)) * φ z) (𝓝[upperHalfPlaneSet ∩ Ω] (x : ℂ))
      (𝓝 (-1)) := hlog.congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [logDeriv_deriv_sub_div_const f c hb z, hφf hz])
  rw [inter_comm, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hΩopen.mem_nhds hx))]
    at hlim
  exact tendsto_sub_mul_nhdsNE_of_tendsto_nhdsWithin_im_pos hr hφ hφconj hlim

/-- *The pre-Schwarzian residue at an end of opening $`2 \cdot \pi` is $`-3`.* Let {lean}`φ` be
holomorphic on a punctured disc about a real point {lean}`x`, symmetric under conjugation, and agree
with the pre-Schwarzian derivative of {lean}`f` above the axis near {lean}`x`. Suppose that
{lean}`f` is holomorphic on the upper half of the disc of radius {lean}`δ` about {lean}`x`,
continuous and injective on the closed upper half-disc with {lean}`x` removed, and tends to infinity
at {lean}`x`, and that far from {lean}`c` the image of the open upper half-disc coincides with the
exterior of the closed half-strip
$`\{0 \le \operatorname{re}((w - c) / b),\ 0 \le \operatorname{im}((w - c) / b) \le \pi\}`. Then
$`(z - x) \cdot \varphi(z) \to -3` as $`z` tends to {lean}`x` from any direction.

So the prevertex {lean}`x` represents a vertex at infinity between two parallel rays pointing the
same way, of opening $`2 \cdot \pi`, and its turning exponent is $`-3`. This is the finite-prevertex
counterpart of {name}`TauCeti.tendsto_mul_logDeriv_deriv_upperHalfPlaneSet_of_halfStripExterior`. -/
theorem tendsto_sub_mul_nhdsNE_of_halfStripExterior {φ f : ℂ → ℂ} {x r δ ρ : ℝ} {c b : ℂ}
    (hr : 0 < r) (hφ : DifferentiableOn ℂ φ (Metric.ball (x : ℂ) r \ {(x : ℂ)}))
    (hφconj : ∀ z ∈ Metric.ball (x : ℂ) r \ {(x : ℂ)},
      φ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (φ z))
    (hφf : EqOn φ (logDeriv (deriv f)) (upperHalfPlaneSet ∩ Metric.ball (x : ℂ) δ))
    (hb : b ≠ 0)
    (hf : DifferentiableOn ℂ f (Metric.ball (x : ℂ) δ ∩ upperHalfPlaneSet))
    (hfc : ContinuousOn f ((Metric.closedBall (x : ℂ) δ ∩ {z : ℂ | 0 ≤ z.im}) \ {(x : ℂ)}))
    (hfi : InjOn f ((Metric.closedBall (x : ℂ) δ ∩ {z : ℂ | 0 ≤ z.im}) \ {(x : ℂ)}))
    (hp : Tendsto f (𝓝[{z : ℂ | 0 ≤ z.im} \ {(x : ℂ)}] (x : ℂ)) (cobounded ℂ))
    (hU : ∀ w : ℂ, ρ < ‖w - c‖ → (w ∈ f '' (Metric.ball (x : ℂ) δ ∩ upperHalfPlaneSet) ↔
      ((w - c) / b).re < 0 ∨ ((w - c) / b).im ∉ Icc 0 Real.pi)) :
    Tendsto (fun z => (z - (x : ℂ)) * φ z) (𝓝[≠] (x : ℂ)) (𝓝 (-3)) := by
  -- `δ ≤ 0` is impossible: the image of the empty ball would omit points far from `c`.
  have hδ : 0 < δ := by
    by_contra hδ
    have hball : Metric.ball (x : ℂ) δ = ∅ := Metric.ball_eq_empty.mpr (not_lt.mp hδ)
    have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
    set w : ℂ := c - (((|ρ| + 1) / ‖b‖ : ℝ) : ℂ) * b with hw
    have hwc : w - c = -((((|ρ| + 1) / ‖b‖ : ℝ) : ℂ)) * b := by rw [hw]; ring
    have hdiv : (w - c) / b = -(((|ρ| + 1) / ‖b‖ : ℝ) : ℂ) := by
      rw [hwc, mul_div_assoc, div_self hb, mul_one]
    have hnorm : ‖w - c‖ = |ρ| + 1 := by
      rw [hwc, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), div_mul_cancel₀ _ hnb.ne']
    have hmem := (hU w (by rw [hnorm]; linarith [le_abs_self ρ])).mpr
      (Or.inl (by rw [hdiv]; simpa using by positivity))
    simp [hball] at hmem
  refine tendsto_sub_mul_nhdsNE_of_tendsto_nhdsWithin_im_pos hr hφ hφconj
    ((tendsto_sub_mul_logDeriv_deriv_nhdsWithin_of_halfStripExterior hδ hb hf hfc hfi hp
      hU).congr' ?_)
  filter_upwards [inter_mem_nhdsWithin upperHalfPlaneSet (Metric.ball_mem_nhds (x : ℂ) hδ)]
    with z hz
  rw [hφf hz]

/-! ### Assembling the Schwarz--Christoffel formula -/

/-- *The converse Schwarz--Christoffel theorem from the prevertex residues.* Let {lean}`f` be
holomorphic with nonvanishing derivative on the upper half-plane and suppose its pre-Schwarzian
derivative continues to a function {lean}`φ` holomorphic off the distinct real prevertices $`a(i)`,
with singularities at worst simple poles of residues $`e(i)`, and decaying at infinity. Then
{lean}`f` is the affine image $`A \cdot F + B` of the normalized Schwarz--Christoffel primitive $`F`
for the data {lean}`a` and {lean}`e`, with $`A` and $`B` read off at the normalization point. -/
theorem eqOn_const_mul_schwarzChristoffelPrimitive_add_of_tendsto {ι : Type*} [Fintype ι]
    (a e : ι → ℝ) (ha : Function.Injective a) (z₀ : UpperHalfPlane) {f φ : ℂ → ℂ}
    (hfn : ∀ z ∈ upperHalfPlaneSet, deriv f z ≠ 0)
    (hφ : DifferentiableOn ℂ φ (range fun i => ((a i : ℝ) : ℂ))ᶜ)
    (hφf : EqOn φ (logDeriv (deriv f)) upperHalfPlaneSet)
    (hpole : ∀ i, Tendsto (fun z => (z - (a i : ℂ)) * φ z) (𝓝[≠] ((a i : ℝ) : ℂ))
      (𝓝 ((e i : ℝ) : ℂ)))
    (hinfty : Tendsto φ (cobounded ℂ) (𝓝 0)) :
    EqOn f (fun z => deriv f z₀ / schwarzChristoffelIntegrand a e z₀ *
      schwarzChristoffelPrimitive a e z₀ z + f z₀) upperHalfPlaneSet := by
  classical
  have hcast : ∀ i j : ι, ((a i : ℝ) : ℂ) = ((a j : ℝ) : ℂ) ↔ i = j := fun i j => by
    rw [Complex.ofReal_inj, ha.eq_iff]
  set S : Finset ℂ := Finset.univ.image fun i => ((a i : ℝ) : ℂ) with hS
  have hSc : (↑S : Set ℂ) = range fun i => ((a i : ℝ) : ℂ) := by simp [hS]
  -- The residue function, read off the prevertex the point comes from.
  set c : ℂ → ℂ := fun z => ∑ i, if ((a i : ℝ) : ℂ) = z then ((e i : ℝ) : ℂ) else 0 with hc
  have hcval : ∀ i, c ((a i : ℝ) : ℂ) = ((e i : ℝ) : ℂ) := fun i => by simp [hc, hcast]
  have hpoleS : ∀ s ∈ S, Tendsto (fun z => (z - s) * φ z) (𝓝[≠] s) (𝓝 (c s)) := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    rw [hcval i]
    exact hpole i
  have hsum : EqOn φ (fun z => ∑ s ∈ S, c s / (z - s)) (↑S : Set ℂ)ᶜ :=
    Contour.eqOn_sum_div_sub_of_tendsto (by rwa [hSc]) hpoleS hinfty
  have hpre : EqOn (logDeriv (deriv f))
      (fun z => ∑ i, ((e i : ℝ) : ℂ) / (z - ((a i : ℝ) : ℂ))) upperHalfPlaneSet := by
    intro z hz
    have hzS : z ∈ (↑S : Set ℂ)ᶜ := by
      rw [hSc]
      rintro ⟨i, rfl⟩
      simp at hz
    rw [← hφf hz, hsum hzS]
    simp only [hS]
    rw [Finset.sum_image fun i _ j _ hij => (hcast i j).mp hij]
    exact Finset.sum_congr rfl fun i _ => by rw [hcval i]
  exact eqOn_const_mul_schwarzChristoffelPrimitive_add_of_logDeriv_deriv_eqOn a e z₀ hfn hpre

end TauCeti

end
