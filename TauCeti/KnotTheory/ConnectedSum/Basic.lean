/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Reflection
public import TauCeti.KnotTheory.Mirror
import scripts.DocRoles

set_option doc.verso true

/-!
# The connected sum of knots

The *connected sum* $`K_1 \# K_2` of two oriented knots is obtained by cutting each of them at a
point and joining the two resulting arcs: a $`2`-sphere meeting $`K_1 \# K_2` in two points cuts it
into the two knotted arcs, and closing either arc by an unknotted arc gives back the summand. It is
the group operation of the knot concordance group.

Here a knot is a smooth circle embedding $`K : S^1 \to S^n` into the unit sphere of a real inner
product space $`E` of dimension $`n + 1` ({name}`TauCeti.SmoothCircleEmbedding`), with
$`S^3 \subseteq \mathbb{R}^4` the case $`n = 3`. The construction fixes a great circle, given by a
linear isometry $`\iota` from $`\mathbb{C}` to $`E` (over $`\mathbb{R}`) as
{name}`TauCeti.SmoothCircleEmbedding.greatCircle` ι, and the great sphere
$`\{x \mid \langle x, \iota(i) \rangle = 0\}`, which meets that circle in the two points $`\iota 1`
and $`\iota (-1)`. A knot $`K` is in *connected-sum position*
({forward}`TauCeti.SmoothCircleEmbedding.IsConnectedSumPosition` ι K) when

* near every point $`z` of the closed lower half $`\operatorname{Im} z \le 0` of the standard
  circle, $`K` agrees with the great circle, so that the lower half is an unknotted arc in the
  closed lower hemisphere;
* the open upper half $`\operatorname{Im} z > 0` is carried into the open upper hemisphere
  $`\langle x, \iota(i) \rangle > 0`.

So all the knotting of $`K` happens in the upper hemisphere. The great circle itself is in
connected-sum position
({forward}`TauCeti.SmoothCircleEmbedding.isConnectedSumPosition_greatCircle`).

For $`K_1`, $`K_2` in connected-sum position, {forward}`TauCeti.SmoothCircleEmbedding.connectedSum`
keeps the upper half of $`K_1` and replaces its lower half by the upper half of $`K_2` turned over
into the lower hemisphere by the half-turn $`\rho` of $`E` in the plane $`\iota \mathbb{C}`, the
rotation by $`\pi` in that plane fixing its orthogonal complement:

$`(K_1 \# K_2)(z) = K_1(z)` if $`\operatorname{Im} z \ge 0`, and $`(K_1 \# K_2)(z) = \rho(K_2(-z))`
if $`\operatorname{Im} z < 0`.

Near the two points $`\pm1` of the circle both halves are the great circle
($`\rho (\iota (-z)) = \iota z`), so the result is again a smooth embedding. Since $`\rho` is a
rotation and $`z \mapsto -z` is a rotation of the circle, the lower half of $`K_1 \# K_2` is the
knotted arc of $`K_2` moved by an orientation-preserving isometry, with its orientation kept; so
this is the connected sum of the oriented knots $`K_1` and $`K_2`, not of $`K_1` and the reverse or
the mirror image of $`K_2`. The great sphere $`\langle x, \iota(i) \rangle = 0` splits it into the
two knotted arcs: the sign of $`\langle (K_1 \# K_2)(z), \iota(i) \rangle` is the sign of
$`\operatorname{Im} z` ({forward}`TauCeti.SmoothCircleEmbedding.sign_inner_connectedSum`).

The great circle is a right unit on the nose
({forward}`TauCeti.SmoothCircleEmbedding.connectedSum_greatCircle`), and a left unit up to replacing
the knot by {forward}`TauCeti.SmoothCircleEmbedding.turnOver`, which moves it by the half-turn and
rotates its parametrization by $`-1`
({forward}`TauCeti.SmoothCircleEmbedding.greatCircle_connectedSum`). An isometry fixing the plane
$`\iota \mathbb{C}` pointwise preserves connected-sum position and commutes with the connected sum;
in particular the mirror image of a connected sum of knots in $`S^3 \subseteq \mathbb{R}^4`, in
position for the unknot, is the connected sum of the mirror images
({forward}`TauCeti.SmoothCircleEmbedding.mirror_connectedSum`).

The reverse mirror image {forward}`TauCeti.SmoothCircleEmbedding.reverseMirror` ι K, the candidate
inverse of $`K` in the concordance group, is a turned-over copy of the reverse of $`K` moved by a
reflection ({forward}`TauCeti.SmoothCircleEmbedding.reverseMirror_eq_turnOver`). For knots in the
unit sphere of $`\mathbb{R}^{n+1}` it is therefore smoothly concordant to the mirror image of the
reverse, {name}`TauCeti.SmoothCircleEmbedding.mirror` of
{name}`TauCeti.SmoothCircleEmbedding.reverse` of K, whatever the great circle $`\iota`
({forward}`TauCeti.SmoothCircleEmbedding.concordant_reverseMirror_reverse_mirror`).

Concordances in connected-sum position can themselves be summed, giving a concordance between the
connected sums ({module -checked}`TauCeti.KnotTheory.ConnectedSum.Concordance`), and in a sphere of
dimension at least two every knot is concordant to one in connected-sum position
({module -checked}`TauCeti.KnotTheory.ConnectedSum.Position`). In fact every knot in a sphere of
dimension at least two is smoothly ambient isotopic to one in that position
({module -checked}`TauCeti.KnotTheory.ConnectedSum.Isotopy`). Not formalized here: that the
resulting operation on isotopy or concordance classes does not depend on the choices. The latter is
the remaining step from this construction to the knot concordance group.

## Main definitions

* {forward}`TauCeti.SmoothCircleEmbedding.IsConnectedSumPosition` ι K: the knot $`K` is standard on
  the lower half of the circle and knotted only in the upper hemisphere determined by $`\iota`.
* {name}`TauCeti.SmoothCircleEmbedding.turnOver` ι K: the knot $`K` moved by the half-turn $`\rho`
  and reparametrized by $`z \mapsto -z`, the second summand of a connected sum.
* {forward}`TauCeti.SmoothCircleEmbedding.connectedSum`: the connected sum of two knots in
  connected-sum position.
* {forward}`TauCeti.SmoothCircleEmbedding.reverseMirror`: the reverse mirror image of a knot, in
  connected-sum position whenever the knot is.

## Main results

* {forward}`TauCeti.SmoothCircleEmbedding.smoothIsotopic_turnOver`,
  {forward}`TauCeti.SmoothCircleEmbedding.concordant_turnOver`: turning a knot over preserves its
  smooth isotopy and concordance classes.
* {forward}`TauCeti.SmoothCircleEmbedding.connectedSum_apply_of_im_nonneg`,
  {forward}`TauCeti.SmoothCircleEmbedding.coe_connectedSum_apply_of_im_neg`: the two halves of the
  connected sum.
* {forward}`TauCeti.SmoothCircleEmbedding.sign_inner_connectedSum`: the great sphere
  $`\langle x, \iota(i) \rangle = 0` meets the connected sum exactly at $`\iota (\pm1)` and
  separates the two summands.
* {forward}`TauCeti.SmoothCircleEmbedding.connectedSum_greatCircle`,
  {forward}`TauCeti.SmoothCircleEmbedding.greatCircle_connectedSum`: the great circle is a unit.
* {forward}`TauCeti.SmoothCircleEmbedding.transDiffeomorph_connectedSum`,
  {forward}`TauCeti.SmoothCircleEmbedding.mirror_connectedSum`: compatibility with isometries fixing
  $`\iota \mathbb{C}`, and with mirroring.
* {forward}`TauCeti.SmoothCircleEmbedding.concordant_reverseMirror_reverse_mirror`: the reverse
  mirror image is smoothly concordant to the mirror image of the reverse.

## References

* W. B. R. Lickorish, _An Introduction to Knot Theory_, Springer GTM 175 (1997), Chapter 1 (the sum
  of two knots).
* G. Burde, H. Zieschang, _Knots_, 2nd ed., de Gruyter (2003), Chapter 2 (the product, or
  connected sum, of knots).
* C. Livingston, _A survey of classical knot concordance_, in _Handbook of Knot Theory_ (2005),
  Section 2 (the concordance group).
-/

public section

noncomputable section

open Metric Module Set Filter Topology Manifold
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

namespace SmoothCircleEmbedding

attribute [local instance] finrank_real_complex_fact'

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {ι : ℂ →ₗᵢ[ℝ] E}

/-! ### Connected-sum position -/

variable (ι) in
/-- A knot {lean}`K` in the unit sphere of {lean}`E` is in *connected-sum position* with respect to
the great circle {lean}`ι` when it agrees with the great circle
{name}`TauCeti.SmoothCircleEmbedding.greatCircle` ι near every point $`z` of the closed lower half
$`\operatorname{Im} z \le 0` of the standard circle, and carries the open upper half
$`\operatorname{Im} z > 0` into the open hemisphere $`\langle x, \iota(i) \rangle > 0`. All the
knotting of {lean}`K` then happens in that hemisphere. -/
structure IsConnectedSumPosition (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) : Prop where
  /-- Near the closed lower half of the circle the knot is the great circle. -/
  eventuallyEq_greatCircle {z : Circle} (hz : (z : ℂ).im ≤ 0) : ⇑K =ᶠ[𝓝 z] ⇑(greatCircle (n := n) ι)
  /-- The open upper half of the circle goes into the open hemisphere
  $`\langle x, \iota(i) \rangle > 0`. -/
  inner_pos {z : Circle} (hz : 0 < (z : ℂ).im) : 0 < ⟪(K z : E), ι Complex.I⟫

variable {K K₁ K₂ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}

/-- On the closed lower half of the circle, a knot in connected-sum position is the great
circle. -/
theorem IsConnectedSumPosition.apply_eq (h : IsConnectedSumPosition ι K) {z : Circle}
    (hz : (z : ℂ).im ≤ 0) : K z = greatCircle (n := n) ι z :=
  (h.eventuallyEq_greatCircle hz).eq_of_nhds

/-- A knot in connected-sum position meets the great sphere $`\langle x, \iota(i) \rangle = 0` only
at $`\iota (\pm1)`: the height $`\langle K(z), \iota(i) \rangle` has the sign of
$`\operatorname{Im} z`. -/
theorem IsConnectedSumPosition.sign_inner (h : IsConnectedSumPosition ι K) (z : Circle) :
    SignType.sign ⟪(K z : E), ι Complex.I⟫ = SignType.sign (z : ℂ).im := by
  rcases lt_or_ge 0 (z : ℂ).im with hz | hz
  · rw [sign_pos hz, sign_pos (h.inner_pos hz)]
  · rw [h.apply_eq hz, coe_greatCircle_apply, ι.inner_map_map, Complex.inner]
    simp

variable (ι) in
/-- The great circle is in connected-sum position with respect to itself. -/
theorem isConnectedSumPosition_greatCircle :
    IsConnectedSumPosition ι (greatCircle (n := n) ι) where
  eventuallyEq_greatCircle _ := EventuallyEq.rfl
  inner_pos {z} hz := by simpa [ι.inner_map_map, Complex.inner] using hz

/-- An isometry of {lean}`E` fixing the plane $`\iota \mathbb{C}` pointwise preserves connected-sum
position. -/
theorem IsConnectedSumPosition.transDiffeomorph (h : IsConnectedSumPosition ι K)
    {e : E ≃ₗᵢ[ℝ] E} (he : ∀ w, e (ι w) = ι w) :
    IsConnectedSumPosition ι
      (K.transDiffeomorph (e.unitSphereDiffeomorph (n := n) (k := n) ∞)) where
  eventuallyEq_greatCircle {z} hz := by
    filter_upwards [h.eventuallyEq_greatCircle hz] with w hw
    ext
    simp [hw, he]
  inner_pos {z} hz := by
    rw [SmoothEmbedding.transDiffeomorph_apply, LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply,
      ← he, LinearIsometryEquiv.inner_map_map]
    exact h.inner_pos hz

/-! ### The turned-over second summand -/

/-- The second summand of a connected sum: the knot moved into the lower hemisphere by the half-turn
in the plane $`\iota \mathbb{C}`, and reparametrized by the rotation $`z \mapsto -z` of the circle,
so that its knotted arc lies over the lower half of the circle. -/
def turnOver (ι : ℂ →ₗᵢ[ℝ] E) (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) :=
  rotate (K.transDiffeomorph
    ((LinearMap.range ι.toLinearMap)ᗮ.reflection.unitSphereDiffeomorph (n := n) (k := n) ∞)) (-1)

/-- The turned-over embedding reflects the knot at the antipodal circle parameter. -/
@[simp]
theorem coe_turnOver_apply (ι : ℂ →ₗᵢ[ℝ] E)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (z : Circle) :
    (turnOver ι K z : E) = (LinearMap.range ι.toLinearMap)ᗮ.reflection (K (-z)) := by
  simp [turnOver]

variable (ι) in
/-- *A knot is smoothly isotopic to its turned-over copy*: {lean}`K` and {lean}`turnOver ι K`, the
knot moved by the half-turn in the plane $`\iota \mathbb{C}` and reparametrized by $`z \mapsto -z`,
are joined by a jointly smooth isotopy through parametrized embeddings. -/
theorem smoothIsotopic_turnOver (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    SmoothIsotopic K.toContMDiffMap (turnOver ι K).toContMDiffMap := by
  apply smoothIsotopic_def.mpr
  obtain ⟨R, hR, hR0, hR1⟩ := ι.exists_contDiff_path_reflection_orthogonal_range
  let a : unitInterval → Circle := fun t => Circle.exp (Real.pi * t)
  have ha : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ a :=
    contMDiff_circleExp.comp
      (contMDiff_const.mul (contMDiff_subtypeVal_Icc (x := 0) (y := 1)))
  have ha0 : a 0 = 1 := by simp [a]
  have ha1 : a 1 = -1 := by
    apply Subtype.ext
    simp [a, Circle.coe_exp, Complex.exp_pi_mul_I]
  let F : unitInterval × Circle → sphere (0 : E) 1 := fun p =>
    (R p.1).unitSphereDiffeomorph (n := n) (k := n) ∞ (K (a p.1 * p.2))
  have hs : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡 n) ∞ F := by
    have hK : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, E) ∞
        (fun p : unitInterval × Circle => (K (a p.1 * p.2) : E)) :=
      contMDiff_coe_sphere.comp
        (K.contMDiff.comp ((ha.comp contMDiff_fst).mul contMDiff_snd))
    have ht : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ) ∞
        (fun p : unitInterval × Circle => (p.1 : ℝ)) :=
      (contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp contMDiff_fst
    have hambient := hR.comp_contMDiff (ht.prodMk_space hK)
    have hcoe : (fun p => (F p : E)) =
        (fun p => R (p.1 : ℝ) (K (a p.1 * p.2))) := by
      funext p
      exact LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply _ _
    have hmem (p : unitInterval × Circle) : (F p : E) ∈ sphere (0 : E) 1 := (F p).property
    simp only [Function.comp_def] at hambient
    rw [← hcoe] at hambient
    exact hambient.codRestrict_sphere hmem
  refine ⟨{ toContMDiffMap := ⟨F, hs⟩
            map_zero_left := ?_
            map_one_left := ?_
            isSmoothEmbedding := ?_ }⟩
  · intro z
    apply Subtype.ext
    simp [F, ha0, hR0]
  · intro z
    apply Subtype.ext
    simp [F, ha1, hR1]
  · intro t
    have hslice := (K.rotate (a t)).transDiffeomorph
      ((R t).unitSphereDiffeomorph (n := n) (k := n) ∞) |>.isSmoothEmbedding
    simpa only [SmoothEmbedding.coe_transDiffeomorph, Function.comp_def,
      rotate_apply, F, ContMDiffMap.coeFn_mk] using hslice

variable (ι) in
/-- *Turning a knot over does not change its concordance class.* -/
theorem concordant_turnOver (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    SmoothEmbedding.Concordant K (turnOver ι K) :=
  SmoothEmbedding.Concordant.of_smoothIsotopic (smoothIsotopic_turnOver ι K) (by simp) le_rfl

/-- The half-turn and the antipodal parametrization together fix the great circle. -/
theorem reflection_greatCircle_neg (z : Circle) :
    (LinearMap.range ι.toLinearMap)ᗮ.reflection (greatCircle (n := n) ι (-z)) = ι z := by
  rw [coe_greatCircle_apply, Circle.coe_neg, map_neg, map_neg,
    ι.reflection_orthogonal_range_apply, neg_neg]

/-- Near the closed upper half of the circle, the turned-over knot is the great circle. -/
private theorem IsConnectedSumPosition.eventuallyEq_turnOver (h : IsConnectedSumPosition ι K)
    {z : Circle} (hz : 0 ≤ (z : ℂ).im) : ⇑(turnOver ι K) =ᶠ[𝓝 z] ⇑(greatCircle (n := n) ι) := by
  have hneg : ((-z : Circle) : ℂ).im ≤ 0 := by simpa using hz
  filter_upwards [(continuous_neg.tendsto z).eventually (h.eventuallyEq_greatCircle hneg)]
    with w hw
  ext
  rw [coe_turnOver_apply, hw, reflection_greatCircle_neg, coe_greatCircle_apply]

/-! ### The connected sum -/

/-- The underlying map of the connected sum: {lean}`K₁` on the closed upper half of the circle, and
the turned-over {lean}`K₂` on the open lower half. -/
private def connectedSumFun (ι : ℂ →ₗᵢ[ℝ] E)
    (K₁ K₂ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (z : Circle) : sphere (0 : E) 1 :=
  if 0 ≤ (z : ℂ).im then K₁ z else turnOver ι K₂ z

/-- Near every point the connected sum agrees with one of three smooth embeddings: {lean}`K₁` over
the open upper half, the turned-over {lean}`K₂` over the open lower half, and the great circle near
$`\pm1`. -/
private theorem exists_eventuallyEq_connectedSumFun (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) (z : Circle) :
    ∃ G : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1), connectedSumFun ι K₁ K₂ =ᶠ[𝓝 z] ⇑G := by
  rcases lt_trichotomy (z : ℂ).im 0 with hz | hz | hz
  · refine ⟨turnOver ι K₂, ?_⟩
    filter_upwards [(isOpen_lt (Complex.continuous_im.comp continuous_subtypeVal)
      continuous_const).mem_nhds hz] with w (hw : (w : ℂ).im < 0)
    simp [connectedSumFun, hw.not_ge]
  · refine ⟨greatCircle ι, ?_⟩
    filter_upwards [h₁.eventuallyEq_greatCircle hz.le, h₂.eventuallyEq_turnOver hz.ge]
      with w hw₁ hw₂
    unfold connectedSumFun
    split_ifs <;> assumption
  · refine ⟨K₁, ?_⟩
    filter_upwards [(isOpen_lt continuous_const
      (Complex.continuous_im.comp continuous_subtypeVal)).mem_nhds hz] with w (hw : 0 < (w : ℂ).im)
    simp [connectedSumFun, hw.le]

/-- The height of the connected sum has the sign of $`\operatorname{Im} z`. -/
private theorem sign_inner_connectedSumFun (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) (z : Circle) :
    SignType.sign ⟪(connectedSumFun ι K₁ K₂ z : E), ι Complex.I⟫ = SignType.sign (z : ℂ).im := by
  unfold connectedSumFun
  split_ifs with hz
  · exact h₁.sign_inner z
  · rw [coe_turnOver_apply,
      Submodule.inner_reflection_orthogonal_of_mem (LinearMap.range ι.toLinearMap) _
      (v := ι Complex.I) (LinearMap.mem_range_self _ Complex.I), Left.sign_neg,
      h₂.sign_inner, Circle.coe_neg, Complex.neg_im, Left.sign_neg, neg_neg]

private theorem injective_connectedSumFun (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) : Function.Injective (connectedSumFun ι K₁ K₂) := by
  intro z w hzw
  have hsign : SignType.sign (z : ℂ).im = SignType.sign (w : ℂ).im := by
    rw [← sign_inner_connectedSumFun h₁ h₂, ← sign_inner_connectedSumFun h₁ h₂, hzw]
  rcases lt_trichotomy (z : ℂ).im 0 with hz | hz | hz
  · have hw : (w : ℂ).im < 0 := by rwa [sign_neg hz, eq_comm, sign_eq_neg_one_iff] at hsign
    simp only [connectedSumFun, hz.not_ge, hw.not_ge, ↓reduceIte] at hzw
    exact (turnOver ι K₂).isEmbedding.injective hzw
  · have hw : (w : ℂ).im = 0 := by rwa [hz, sign_zero, eq_comm, sign_eq_zero_iff] at hsign
    simp only [connectedSumFun, hz.ge, hw.ge, ↓reduceIte] at hzw
    rw [h₁.apply_eq hz.le, h₁.apply_eq hw.le] at hzw
    exact (greatCircle ι).isEmbedding.injective hzw
  · have hw : 0 < (w : ℂ).im := by rwa [sign_pos hz, eq_comm, sign_eq_one_iff] at hsign
    simp only [connectedSumFun, hz.le, hw.le, ↓reduceIte] at hzw
    exact K₁.isEmbedding.injective hzw

private theorem isSmoothEmbedding_connectedSumFun (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) :
    IsSmoothEmbedding (𝓡 1) (𝓡 n) ∞ (connectedSumFun ι K₁ K₂) := by
  have hsmooth : ContMDiff (𝓡 1) (𝓡 n) ∞ (connectedSumFun ι K₁ K₂) := fun z ↦ by
    obtain ⟨G, hG⟩ := exists_eventuallyEq_connectedSumFun h₁ h₂ z
    exact G.contMDiff.contMDiffAt.congr_of_eventuallyEq hG
  refine ⟨isImmersion_iff_forall_isImmersionAt.2 fun z ↦ ?_,
    (hsmooth.continuous.isClosedEmbedding (injective_connectedSumFun h₁ h₂)).isEmbedding⟩
  obtain ⟨G, hG⟩ := exists_eventuallyEq_connectedSumFun h₁ h₂ z
  exact (G.isImmersion.isImmersionAt z).congr_of_eventuallyEq hG.symm

/-- The *connected sum* $`K_1 \# K_2` of two knots in connected-sum position with respect to the
great circle {lean}`ι`: it is {lean}`K₁` over the closed upper half of the circle, and over the open
lower half it is $`z \mapsto \rho (K_2 (-z))`, the knotted arc of {lean}`K₂` turned over into the
lower hemisphere by the half-turn $`\rho` of {lean}`E` in the plane $`\iota \mathbb{C}`. -/
def connectedSum (K₁ K₂ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
    (h₁ : IsConnectedSumPosition ι K₁) (h₂ : IsConnectedSumPosition ι K₂) :
    SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) :=
  SmoothEmbedding.ofIsSmoothEmbedding _ (isSmoothEmbedding_connectedSumFun h₁ h₂)

variable (h₁ : IsConnectedSumPosition ι K₁) (h₂ : IsConnectedSumPosition ι K₂)

/-- Over the closed upper half of the circle the connected sum is the first summand. -/
theorem connectedSum_apply_of_im_nonneg {z : Circle} (hz : 0 ≤ (z : ℂ).im) :
    connectedSum K₁ K₂ h₁ h₂ z = K₁ z := by
  simp [connectedSum, connectedSumFun, hz]

/-- Over the open lower half of the circle the connected sum is the second summand, turned over
by the half-turn in the plane $`\iota \mathbb{C}`: $`(K_1 \# K_2)(z) = \rho(K_2(-z))`. -/
theorem coe_connectedSum_apply_of_im_neg {z : Circle} (hz : (z : ℂ).im < 0) :
    (connectedSum K₁ K₂ h₁ h₂ z : E) = (LinearMap.range ι.toLinearMap)ᗮ.reflection (K₂ (-z)) := by
  simp [connectedSum, connectedSumFun, hz.not_ge, coe_turnOver_apply]

/-- *The great sphere splits the connected sum into its two summands*: the height
$`\langle (K_1 \# K_2)(z), \iota(i) \rangle` has the sign of $`\operatorname{Im} z`, so the
connected sum meets the great sphere $`\langle x, \iota(i) \rangle = 0` exactly at $`\iota (\pm1)`,
with the knotted arc of {lean}`K₁` above it and that of {lean}`K₂` below. -/
theorem sign_inner_connectedSum (z : Circle) :
    SignType.sign ⟪(connectedSum K₁ K₂ h₁ h₂ z : E), ι Complex.I⟫ = SignType.sign (z : ℂ).im := by
  rw [connectedSum, SmoothEmbedding.ofIsSmoothEmbedding_apply]
  exact sign_inner_connectedSumFun h₁ h₂ z

/-! ### The great circle is a unit -/

/-- *The great circle is a right unit* for the connected sum. -/
@[simp]
theorem connectedSum_greatCircle (h₀ : IsConnectedSumPosition ι (greatCircle ι)) :
    connectedSum K₁ (greatCircle ι) h₁ h₀ = K₁ := by
  ext z : 1
  rcases le_or_gt 0 (z : ℂ).im with hz | hz
  · rw [connectedSum_apply_of_im_nonneg _ _ hz]
  · ext
    rw [coe_connectedSum_apply_of_im_neg _ _ hz, h₁.apply_eq hz.le,
      reflection_greatCircle_neg, coe_greatCircle_apply]

/-- *The great circle is a left unit* for the connected sum, up to moving the knot by the half-turn
$`\rho` in the plane $`\iota \mathbb{C}` and rotating its parametrization by $`-1`; as $`\rho` is a
rotation, the result is ambient isotopic to the knot. -/
theorem greatCircle_connectedSum (h₀ : IsConnectedSumPosition ι (greatCircle ι)) :
    connectedSum (greatCircle ι) K₂ h₀ h₂ =
      rotate (K₂.transDiffeomorph ((LinearMap.range ι.toLinearMap)ᗮ.reflection.unitSphereDiffeomorph
        (n := n) (k := n) ∞)) (-1) := by
  ext z : 2
  rw [← turnOver, coe_turnOver_apply]
  rcases le_or_gt 0 (z : ℂ).im with hz | hz
  · rw [connectedSum_apply_of_im_nonneg _ _ hz, ← coe_turnOver_apply,
      (h₂.eventuallyEq_turnOver hz).eq_of_nhds]
  · rw [coe_connectedSum_apply_of_im_neg _ _ hz]

/-! ### Isometries fixing the plane of the great circle, and mirroring -/

/-- An isometry of {lean}`E` fixing the plane $`\iota \mathbb{C}` pointwise commutes with the
connected sum. -/
theorem transDiffeomorph_connectedSum {e : E ≃ₗᵢ[ℝ] E} (he : ∀ w, e (ι w) = ι w) :
    (connectedSum K₁ K₂ h₁ h₂).transDiffeomorph (e.unitSphereDiffeomorph (n := n) (k := n) ∞) =
      connectedSum (K₁.transDiffeomorph (e.unitSphereDiffeomorph ∞))
        (K₂.transDiffeomorph (e.unitSphereDiffeomorph ∞)) (h₁.transDiffeomorph he)
        (h₂.transDiffeomorph he) := by
  ext z : 1
  rcases le_or_gt 0 (z : ℂ).im with hz | hz
  · rw [connectedSum_apply_of_im_nonneg _ _ hz, SmoothEmbedding.transDiffeomorph_apply,
      SmoothEmbedding.transDiffeomorph_apply, connectedSum_apply_of_im_nonneg _ _ hz]
  · ext
    rw [coe_connectedSum_apply_of_im_neg _ _ hz, SmoothEmbedding.transDiffeomorph_apply,
      LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply, coe_connectedSum_apply_of_im_neg _ _ hz,
      SmoothEmbedding.transDiffeomorph_apply, LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply,
      Submodule.reflection_orthogonal_apply_of_eqOn _ (by
        rintro _ ⟨w, rfl⟩
        exact he w)]

/-! ### The reverse mirror image -/

variable (ι) in
/-- The *reverse mirror image* $`-K` of a knot {lean}`K`, placed in connected-sum position whenever
{lean}`K` is ({forward}`TauCeti.SmoothCircleEmbedding.IsConnectedSumPosition.reverseMirror`):
$`z \mapsto \rho (\sigma (K (-z)^{-1}))`, where $`\sigma` is the reflection of {lean}`E` in the
great sphere $`\langle x, \iota(i) \rangle = 0` and $`\rho` is the half-turn in the plane
$`\iota \mathbb{C}`. The isometry $`\rho \circ \sigma` negates {lean}`ι 1` and fixes $`\iota i` and
the orthogonal complement of $`\iota \mathbb{C}`, so it is the reflection in the great sphere
$`\langle x, \iota(1) \rangle = 0` and reverses the orientation of {lean}`E`; the reparametrization
$`z \mapsto (-z)^{-1}` reverses the orientation of the circle. This is the knot whose connected sum
with {lean}`K` is smoothly slice
({name (scope := "TauCeti.KnotTheory.Slice.ConnectedSum")}`TauCeti.SmoothCircleEmbedding.isSmoothlySlice_connectedSum_reverseMirror`).
-/
def reverseMirror (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) :=
  (K.reverse.rotate (-1)).transDiffeomorph
    (((ℝ ∙ ι Complex.I)ᗮ.reflection.trans
      (LinearMap.range ι.toLinearMap)ᗮ.reflection).unitSphereDiffeomorph (n := n) (k := n) ∞)

/-- The reverse mirror image sends {lean}`z` to $`\rho (\sigma (K (-z)^{-1}))`, for $`\sigma` the
reflection in the great sphere $`\langle x, \iota(i) \rangle = 0` and $`\rho` the half-turn in the
plane $`\iota \mathbb{C}`. -/
@[simp]
theorem coe_reverseMirror_apply (z : Circle) :
    (reverseMirror ι K z : E) =
      (LinearMap.range ι.toLinearMap)ᗮ.reflection ((ℝ ∙ ι Complex.I)ᗮ.reflection (K (-z)⁻¹)) := by
  simp [reverseMirror]

/-- The reverse mirror image of a knot in connected-sum position is in connected-sum position. -/
theorem IsConnectedSumPosition.reverseMirror (h : IsConnectedSumPosition ι K) :
    IsConnectedSumPosition ι (reverseMirror ι K) where
  eventuallyEq_greatCircle {z} hz := by
    have hneg : (((-z)⁻¹ : Circle) : ℂ).im ≤ 0 := by
      simpa [Circle.coe_inv_eq_conj] using hz
    filter_upwards [((continuous_inv.comp continuous_neg).tendsto z).eventually
      (h.eventuallyEq_greatCircle hneg)] with w hw
    -- `filter_upwards` states `hw` through a composite of functions.
    have hw : K (-w)⁻¹ = greatCircle ι (-w)⁻¹ := hw
    ext
    rw [coe_reverseMirror_apply, hw, coe_greatCircle_apply, ι.reflection_orthogonal_singleton_map_I,
      Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg
        (K := LinearMap.range ι.toLinearMap) (v := ι _) (LinearMap.mem_range_self _ _),
      coe_greatCircle_apply, ← map_neg]
    congr 1
    simp only [Circle.coe_inv, Circle.coe_neg, map_inv₀, map_neg, inv_neg, neg_neg]
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv]
  inner_pos {z} hz := by
    rw [coe_reverseMirror_apply,
      Submodule.inner_reflection_orthogonal_of_mem (LinearMap.range ι.toLinearMap) _
        (v := ι Complex.I) (LinearMap.mem_range_self _ Complex.I), real_inner_comm,
      inner_reflection_orthogonal_singleton, neg_neg, real_inner_comm]
    exact h.inner_pos (by simpa using hz)

variable (ι) in
/-- The reverse mirror image is the turned-over copy of the reversed knot reflected in the great
sphere $`\langle x, \iota(i) \rangle = 0`. -/
theorem reverseMirror_eq_turnOver (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    reverseMirror ι K = turnOver ι (K.reverse.transDiffeomorph
      ((ℝ ∙ ι Complex.I)ᗮ.reflection.unitSphereDiffeomorph (n := n) (k := n) ∞)) :=
  SmoothEmbedding.ext fun z => Subtype.ext <| by simp

end General

/-! ### The reverse mirror image is the mirror image of the reverse -/

section ReverseMirror

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} (ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))

/-- *The reverse mirror image is concordant to the mirror image of the reverse.* For a knot
{lean}`K` in the unit sphere of $`\mathbb{R}^{n+1}` and any great circle {lean}`ι`, the reverse
mirror image {lean}`reverseMirror ι K` is smoothly concordant to {lean}`K.reverse.mirror`: it is a
turned-over copy of {lean}`K.reverse` moved by a reflection, and the mirror image does not depend on
the reflection up to ambient isotopy. -/
theorem concordant_reverseMirror_reverse_mirror
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    SmoothEmbedding.Concordant (reverseMirror ι K) K.reverse.mirror := by
  rw [reverseMirror_eq_turnOver]
  exact (concordant_turnOver ι _).symm.trans
    ((K.reverse.smoothAmbientIsotopic_mirror_of_det_eq_neg_one
      (linearEquiv_det_reflection_orthogonal_singleton
        ((map_ne_zero_iff ι ι.injective).2 Complex.I_ne_zero))).concordant le_rfl)

end ReverseMirror

/-! ### Mirroring knots in $`S^3` -/

section Mirror

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

variable {K K₁ K₂ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The mirror image of a knot in $`S^3` in connected-sum position for the unknot is again in
connected-sum position. -/
theorem IsConnectedSumPosition.mirror (h : IsConnectedSumPosition complexToEuclideanFour K) :
    IsConnectedSumPosition complexToEuclideanFour K.mirror := by
  rw [mirror_def]
  exact h.transDiffeomorph mirror_reflection_complexToEuclideanFour

/-- *The mirror image of a connected sum* of knots in $`S^3` is the connected sum of the mirror
images. -/
@[simp]
theorem mirror_connectedSum (h₁ : IsConnectedSumPosition complexToEuclideanFour K₁)
    (h₂ : IsConnectedSumPosition complexToEuclideanFour K₂) :
    (connectedSum K₁ K₂ h₁ h₂).mirror = connectedSum K₁.mirror K₂.mirror h₁.mirror h₂.mirror := by
  convert transDiffeomorph_connectedSum h₁ h₂ mirror_reflection_complexToEuclideanFour using 2 <;>
    exact mirror_def _

end Mirror

end SmoothCircleEmbedding

end TauCeti
