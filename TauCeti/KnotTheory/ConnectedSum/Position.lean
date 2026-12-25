/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Basic
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.SphereBoost
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Straightening
public import TauCeti.KnotTheory.ConnectedSum.Concordance
import TauCeti.Geometry.Manifold.SmoothEmbedding.SmoothAmbientIsotopy.Sphere
import scripts.DocRoles

set_option doc.verso true

/-!
# Boosting a knot into connected-sum position

The connected sum {name}`TauCeti.SmoothCircleEmbedding.connectedSum` is defined for knots in
connected-sum position for a great circle $`\iota`
({name}`TauCeti.SmoothCircleEmbedding.IsConnectedSumPosition`): standard on the closed lower half of
the circle, and knotted only in the open upper hemisphere $`\langle x, \iota(i) \rangle > 0`. This
file shows that a knot which is standard merely near the bottom point $`-i` of the circle is
concordant to a knot in connected-sum position.

The tool is the conformal boost of the sphere toward $`v = \iota i` ({name}`TauCeti.sphereBoost`).
It preserves the great circle $`\iota`, acting on it by the boost of the circle toward $`i`, and for
a large rapidity $`a` it pushes everything outside a small cap around $`-v` into the upper
hemisphere, while blowing that cap up to cover the lower hemisphere. The *boosted knot*
{forward}`TauCeti.SmoothCircleEmbedding.boost` applied to ι, $`a` and $`K` boosts $`K` in the
ambient sphere and undoes the boost on the parameter circle, so that a stretch of $`K` along the
great circle keeps its standard parametrization:

$`\operatorname{boost}(\iota, a, K)(w) = \operatorname{sphereBoost}(\iota(i), a)(K(\operatorname{sphereBoost}(i, -a)(w)))`.

It is concordant to $`K`, through the joint trace of the ambient and the source boost diffeotopies
({forward}`TauCeti.SmoothCircleEmbedding.boostConcordance`,
{forward}`TauCeti.SmoothCircleEmbedding.concordant_boost`).

The same boost applies to a concordance $`F` ({forward}`TauCeti.SmoothEmbedding.Concordance.boost`
applied to ι, $`a` and $`F`). If $`F` is the standard strip $`(z, t) \mapsto (\iota z, t)` on
$`U \times \mathbb{R}` for a neighbourhood $`U` of $`-i`, then off $`U \times \mathbb{R}` it avoids
the line $`\{-v\} \times \mathbb{R}`. Being a product beyond the times $`0` and $`1`, its sphere
component there ranges over the image of the compact set $`U^c \times [0, 1]`, which has height at
least $`-1 + \varepsilon` for some $`\varepsilon > 0`; boosting by a rapidity $`a` with
$`\operatorname{tanh}(a) > 1 - \varepsilon` puts the boosted concordance in connected-sum position
({forward}`TauCeti.SmoothEmbedding.Concordance.eventually_isConnectedSumPosition_boost`). Applied to
the constant concordance of a knot $`K` which agrees with the great circle near $`-i`, this puts the
boosted knot in connected-sum position
({forward}`TauCeti.SmoothCircleEmbedding.exists_isConnectedSumPosition_boost`).

A knot which merely passes through the bottom point $`\iota (-i)` of the great circle at the
parameter $`-i`, with the same derivative there as the great circle, is first straightened near
$`-i` ({name}`TauCeti.SmoothEmbedding.exists_smoothIsotopy_eventuallyEq_of_mfderiv_eq`), so it too
is concordant to a knot in connected-sum position
({forward}`TauCeti.SmoothCircleEmbedding.exists_concordant_isConnectedSumPosition_of_mfderiv_eq`).

In a sphere of dimension at least two every knot can be brought into that first-order position by an
ambient isotopy, a rotation followed by a boost
({name}`TauCeti.SmoothEmbedding.exists_smoothAmbientIsotopic_mfderiv_eq`). So *every knot is
concordant to a knot in connected-sum position*
({forward}`TauCeti.SmoothCircleEmbedding.exists_concordant_isConnectedSumPosition_of_two_le`), and
every concordance class of knots has a representative to which the connected sum applies. On the
circle, $`n = 1`, a rotation cannot reverse the direction of a tangent vector, and the argument
fails.

Not formalized here: that the resulting operation on concordance classes does not depend on the
chosen representatives.

## Main definitions

* {forward}`TauCeti.SmoothCircleEmbedding.boost` applied to ι, $`a` and $`K`: the knot $`K` boosted
  by rapidity $`a` toward $`\iota i`, with the boost undone on the parameter circle.
* {forward}`TauCeti.SmoothCircleEmbedding.boostConcordance` applied to ι, $`a` and $`K`: the
  concordance from $`K` to its boost, boosting the sphere and the circle simultaneously.
* {forward}`TauCeti.SmoothEmbedding.Concordance.boost` applied to ι, $`a` and $`F`: a concordance
  boosted by rapidity $`a` toward $`\iota i`, with the boost undone on the parameter circle.

## Main results

* {forward}`TauCeti.SmoothCircleEmbedding.concordant_boost`: a boosted knot is concordant to the
  knot.
* {forward}`TauCeti.SmoothCircleEmbedding.sphereBoostDiffeotopy_greatCircle_circleBoostDiffeotopy`,
  {forward}`TauCeti.SmoothCircleEmbedding.boost_greatCircle`: along the great circle the boosts of
  the sphere and of the circle cancel, so boosting preserves the great circle.
* {forward}`TauCeti.SmoothEmbedding.Concordance.eventually_isConnectedSumPosition_boost`: a
  concordance which is the standard strip near the arc $`\{-i\} \times \mathbb{R}` is in
  connected-sum position once boosted far enough.
* {forward}`TauCeti.SmoothCircleEmbedding.exists_isConnectedSumPosition_boost`,
  {forward}`TauCeti.SmoothCircleEmbedding.exists_concordant_isConnectedSumPosition`: a knot standard
  near the bottom point of the circle is concordant to a knot in connected-sum position.
* {forward}`TauCeti.SmoothCircleEmbedding.exists_concordant_isConnectedSumPosition_of_mfderiv_eq`:
  so is a knot tangent to the great circle at the bottom point.
* {forward}`TauCeti.SmoothCircleEmbedding.exists_concordant_isConnectedSumPosition_of_two_le`: in a
  sphere of dimension at least two, every knot is concordant to a knot in connected-sum position.

## References

* C. Livingston, _A survey of classical knot concordance_, in _Handbook of Knot Theory_ (2005),
  Section 2 (the concordance group, whose operation is the connected sum).
* J. G. Ratcliffe, _Foundations of Hyperbolic Manifolds_, Graduate Texts in Mathematics 149,
  3rd ed., Springer (2019), Section 4.5 (Möbius transformations of the sphere).
-/

public section

noncomputable section

open Metric Module Set Filter Topology Real
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

namespace SmoothCircleEmbedding

attribute [local instance] finrank_real_complex_fact'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {ι : ℂ →ₗᵢ[ℝ] E}

/-- The *boosted knot*: {lean}`K` moved by the boost of rapidity {lean}`a` toward $`\iota i` in the
ambient sphere, and reparametrized by the boost of rapidity $`-a` toward $`i` of the circle, which
undoes the ambient boost along the great circle {lean}`ι`. -/
def boost (ι : ℂ →ₗᵢ[ℝ] E) (a : ℝ) (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) :=
  (K.transDiffeomorph (sphereBoostDiffeotopy ι.norm_map_I a).final).compDiffeomorph
    (circleBoostDiffeotopy (-a)).final

/-- The boosted knot boosts {lean}`K` after undoing the boost on the parameter circle. -/
theorem coe_boost_apply (ι : ℂ →ₗᵢ[ℝ] E) (a : ℝ)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (w : Circle) :
    (boost ι a K w : E) =
      sphereBoost (ι Complex.I) a (K ((circleBoostDiffeotopy (m := ∞) (-a)).final w)) := by
  rw [boost, SmoothEmbedding.compDiffeomorph_apply, SmoothEmbedding.transDiffeomorph_apply,
    coe_sphereBoostDiffeotopy_final_apply]

/-- The *boost concordance* from {lean}`K` to the boosted knot
{lean}`TauCeti.SmoothCircleEmbedding.boost ι a K`: the joint trace of the boost diffeotopies of the
sphere and of the circle. At time $`t` it is {lean}`K` boosted toward $`\iota i` by rapidity $`a s`
in the sphere and reparametrized by the boost toward $`i` of rapidity $`-a s` of the circle, where
{forward_lean}`s = Real.smoothTransition (2 * t - 1 / 2)` runs from $`0` to $`1`. -/
def boostConcordance (ι : ℂ →ₗᵢ[ℝ] E) (a : ℝ)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    SmoothEmbedding.Concordance K (boost ι a K) :=
  SmoothEmbedding.Concordance.ofDiffeotopies le_rfl _ _ K

/-- The boost concordance at $`(w, t)`: the boosts of the sphere and of the circle at the time
{forward_lean}`collaredSmoothTransitionUnit t`, applied around {lean}`K`. -/
@[simp]
theorem boostConcordance_apply (ι : ℂ →ₗᵢ[ℝ] E) (a : ℝ)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (p : Circle × ℝ) :
    boostConcordance ι a K p =
      (sphereBoostDiffeotopy (n := n) (m := ∞) ι.norm_map_I a
        (collaredSmoothTransitionUnit p.2,
          K (circleBoostDiffeotopy (m := ∞) (-a)
            (collaredSmoothTransitionUnit p.2, p.1))), p.2) :=
  SmoothEmbedding.Concordance.ofDiffeotopies_apply le_rfl _ _ K p

/-- *A boosted knot is concordant to the knot*, through the boost concordance. -/
theorem concordant_boost (ι : ℂ →ₗᵢ[ℝ] E) (a : ℝ)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    SmoothEmbedding.Concordant K (boost ι a K) :=
  SmoothEmbedding.Concordant.of_concordance (boostConcordance ι a K)

/-- Along the great circle {lean}`ι`, the boost diffeotopy of the sphere toward $`\iota i` of
rapidity {lean}`a` undoes, at every time {lean}`s`, the boost diffeotopy of the circle toward $`i`
of rapidity $`-a`. -/
@[simp]
theorem sphereBoostDiffeotopy_greatCircle_circleBoostDiffeotopy (ι : ℂ →ₗᵢ[ℝ] E) (a : ℝ)
    (s : unitInterval) (w : Circle) :
    sphereBoostDiffeotopy (n := n) (m := ∞) ι.norm_map_I a
        (s, greatCircle (n := n) ι (circleBoostDiffeotopy (m := ∞) (-a) (s, w))) =
      greatCircle (n := n) ι w := by
  ext
  rw [coe_sphereBoostDiffeotopy_apply, coe_greatCircle_apply, LinearIsometry.sphereBoost_map,
    sphereBoost_circleBoostDiffeotopy_neg, coe_greatCircle_apply]

/-- Where the parameter, boosted back, lands on a stretch of {lean}`K` along the great circle, the
boosted knot is the great circle. -/
private theorem boost_apply_eq_greatCircle (a : ℝ)
    {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} {w : Circle}
    (hw : K ((circleBoostDiffeotopy (m := ∞) (-a)).final w) =
      greatCircle (n := n) ι ((circleBoostDiffeotopy (m := ∞) (-a)).final w)) :
    boost (n := n) ι a K w = greatCircle (n := n) ι w := by
  rw [boost, SmoothEmbedding.compDiffeomorph_apply, SmoothEmbedding.transDiffeomorph_apply, hw,
    Diffeotopy.final_apply, Diffeotopy.final_apply,
    sphereBoostDiffeotopy_greatCircle_circleBoostDiffeotopy]

/-- *Boosting preserves the great circle.* -/
@[simp]
theorem boost_greatCircle (ι : ℂ →ₗᵢ[ℝ] E) (a : ℝ) :
    boost ι a (greatCircle (n := n) ι) = greatCircle ι :=
  SmoothEmbedding.ext fun _ => boost_apply_eq_greatCircle a rfl

end SmoothCircleEmbedding

namespace SmoothEmbedding.Concordance

open SmoothCircleEmbedding

attribute [local instance] finrank_real_complex_fact'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {ι : ℂ →ₗᵢ[ℝ] E}
  {K K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}

/-- The *boosted concordance*: a concordance {lean}`F` from {lean}`K` to {lean}`K'` moved by the
boost of rapidity {lean}`a` toward $`\iota i` in the sphere factor, and reparametrized by the boost
of rapidity $`-a` toward $`i` of the circle. It is a concordance between the boosted knots
{lean}`TauCeti.SmoothCircleEmbedding.boost ι a K` and
{lean}`TauCeti.SmoothCircleEmbedding.boost ι a K'`. -/
def boost (ι : ℂ →ₗᵢ[ℝ] E) (a : ℝ) (F : Concordance K K') :
    Concordance (K.boost ι a) (K'.boost ι a) :=
  (F.transDiffeomorph (sphereBoostDiffeotopy ι.norm_map_I a).final).compDiffeomorph
    (circleBoostDiffeotopy (-a)).final

/-- The boosted concordance boosts {lean}`F` after undoing the boost on the parameter circle. -/
@[simp]
theorem boost_apply (ι : ℂ →ₗᵢ[ℝ] E) (a : ℝ) (F : Concordance K K') (p : Circle × ℝ) :
    F.boost ι a p =
      ((sphereBoostDiffeotopy (n := n) (m := ∞) ι.norm_map_I a).final
          (F ((circleBoostDiffeotopy (m := ∞) (-a)).final p.1, p.2)).1,
        (F ((circleBoostDiffeotopy (m := ∞) (-a)).final p.1, p.2)).2) :=
  (compDiffeomorph_apply _ _ p).trans (transDiffeomorph_apply _ _ _)

/-- *Boosting a concordance into connected-sum position.* A concordance which is the standard strip
$`(z, t) \mapsto (\iota z, t)` for all times $`t` and all parameters $`z` near the bottom point
$`-i` of the circle is in connected-sum position for {lean}`ι` once boosted far enough toward
$`\iota i`. -/
theorem eventually_isConnectedSumPosition_boost {F : Concordance K K'} {z₀ : Circle}
    (hz₀ : (z₀ : ℂ) = -Complex.I)
    (hF : ∀ᶠ z in 𝓝 z₀, ∀ t, F (z, t) = (greatCircle (n := n) ι z, t)) :
    ∀ᶠ a in atTop, (F.boost ι a).IsConnectedSumPosition ι := by
  obtain ⟨U, hU, hUo, hz₀U⟩ := _root_.eventually_nhds_iff.1 hF
  -- Off `U × ℝ`, the sphere component of `F` ranges over the image `C` of the compact set
  -- `Uᶜ × [0, 1]`, since `F` is a product beyond the times `0` and `1`.
  set C := (fun p => ((F p).1 : E)) '' (Uᶜ ×ˢ Icc 0 1)
  have hC : IsCompact C := (hUo.isClosed_compl.isCompact.prod isCompact_Icc).image
    (continuous_subtypeVal.comp (continuous_fst.comp F.toSmoothEmbedding.contMDiff.continuous))
  have hmemC {z : Circle} (hz : z ∉ U) (t : ℝ) : ((F (z, t)).1 : E) ∈ C := by
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨(z, 0), ⟨hz, le_rfl, zero_le_one⟩, by
        simp [F.isCollaredTrack.apply_of_nonpos z ht, F.apply_zero]⟩
    rcases le_or_gt 1 t with ht' | ht'
    · exact ⟨(z, 1), ⟨hz, zero_le_one, le_rfl⟩, by
        simp [F.isCollaredTrack.apply_of_one_le z ht', F.apply_one]⟩
    · exact ⟨(z, t), ⟨hz, ht.le, ht'.le⟩, rfl⟩
  -- `C` avoids `-ι i`: over `z₀` the concordance is the line `{-ι i} × ℝ`, and `F` is injective.
  have hCv : -ι Complex.I ∉ C := by
    rintro ⟨⟨z, t⟩, ⟨hz, -⟩, hzt⟩
    have heq : F (z₀, (F (z, t)).2) = F (z, t) := by
      rw [hU z₀ hz₀U]
      refine Prod.ext (Subtype.ext ?_) rfl
      rw [coe_greatCircle_apply, hz₀, map_neg]
      exact hzt.symm
    exact hz (congrArg Prod.fst (F.toSmoothEmbedding.isEmbedding.injective heq) ▸ hz₀U)
  have h₁ := hC.eventually_forall_lt_inner_sphereBoost ι.norm_map_I
    (by rintro _ ⟨p, -, rfl⟩; exact norm_eq_of_mem_sphere (F p).1) hCv zero_lt_one
  -- Boosting back a parameter `w` with `m w ∉ U` lands in the open upper half of the circle.
  filter_upwards [h₁, eventually_forall_lt_im_of_circleBoostDiffeotopy_final_notMem (m := ∞)
    (hUo.mem_nhds hz₀U) hz₀ zero_lt_one] with a ha₁ him
  set m := (circleBoostDiffeotopy (m := ∞) (-a)).final
  -- Where the boosted-back parameter lies in `U`, the boosted concordance is the standard strip.
  have hstrip (q : Circle × ℝ) (hq : m q.1 ∈ U) :
      F.boost ι a q = (greatCircle (n := n) ι q.1, q.2) := by
    rw [boost_apply, hU _ hq, Diffeotopy.final_apply, Diffeotopy.final_apply,
      sphereBoostDiffeotopy_greatCircle_circleBoostDiffeotopy]
  refine isConnectedSumPosition_of_mem_imp_eq (g := fun q => m q.1)
    (m.continuous.comp continuous_fst) hUo hstrip
    (fun q hq => not_not.1 fun h => (not_le.2 (him q.1 h)) hq) fun p _ hmp => ?_
  rw [boost_apply, coe_sphereBoostDiffeotopy_final_apply]
  exact ha₁ _ (hmemC hmp p.2)

end SmoothEmbedding.Concordance

namespace SmoothCircleEmbedding

attribute [local instance] finrank_real_complex_fact'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {ι : ℂ →ₗᵢ[ℝ] E}

/-- *Boosting into connected-sum position.* A knot that agrees with the great circle {lean}`ι` near
the bottom point $`-i` of the circle is in connected-sum position for {lean}`ι` once boosted far
enough toward $`\iota i`. -/
theorem exists_isConnectedSumPosition_boost
    {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} {z₀ : Circle}
    (hz₀ : (z₀ : ℂ) = -Complex.I) (hK : ⇑K =ᶠ[𝓝 z₀] ⇑(greatCircle (n := n) ι)) :
    ∃ a : ℝ, IsConnectedSumPosition ι (boost ι a K) :=
  (SmoothEmbedding.Concordance.eventually_isConnectedSumPosition_boost
    (F := SmoothEmbedding.Concordance.refl K) hz₀
    (hK.mono fun z hz t => by rw [SmoothEmbedding.Concordance.refl_apply, hz])).exists.elim
    fun a ha => ⟨a, ha.initial⟩

/-- *A knot standard near a point is concordant to a knot in connected-sum position.* A knot that
agrees with the great circle {lean}`ι` near the bottom point $`-i` of the circle is concordant to a
knot in connected-sum position for {lean}`ι`. -/
theorem exists_concordant_isConnectedSumPosition
    {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} {z₀ : Circle}
    (hz₀ : (z₀ : ℂ) = -Complex.I) (hK : ⇑K =ᶠ[𝓝 z₀] ⇑(greatCircle (n := n) ι)) :
    ∃ K', SmoothEmbedding.Concordant K K' ∧ IsConnectedSumPosition ι K' :=
  (exists_isConnectedSumPosition_boost hz₀ hK).elim fun a ha => ⟨_, concordant_boost ι a K, ha⟩

/-- *A knot tangent to the great circle at the bottom point is concordant to a knot in
connected-sum position.* A knot which agrees with the great circle {lean}`ι` to first order at the
bottom point $`-i` of the circle, having the same value and the same derivative there, is
concordant to a knot in connected-sum position for {lean}`ι`. -/
theorem exists_concordant_isConnectedSumPosition_of_mfderiv_eq
    {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} {z₀ : Circle}
    (hz₀ : (z₀ : ℂ) = -Complex.I) (h₀ : K z₀ = greatCircle (n := n) ι z₀)
    (h₁ : mfderiv (𝓡 1) (𝓡 n) K z₀ = mfderiv (𝓡 1) (𝓡 n) (greatCircle (n := n) ι) z₀) :
    ∃ K', SmoothEmbedding.Concordant K K' ∧ IsConnectedSumPosition ι K' := by
  obtain ⟨K₁, F, hK₁, -⟩ :=
    SmoothEmbedding.exists_smoothIsotopy_eventuallyEq_of_mfderiv_eq K
      (greatCircle (n := n) ι).contMDiff h₀ h₁ univ_mem
  obtain ⟨K', hK', hpos⟩ := exists_concordant_isConnectedSumPosition hz₀ hK₁
  exact ⟨K', (SmoothEmbedding.Concordant.of_smoothIsotopic (smoothIsotopic_def.2 ⟨F⟩) (by simp)
    le_rfl).trans hK', hpos⟩

/-- *Every knot is concordant to a knot in connected-sum position.* In a sphere of dimension at
least two, a knot is first moved by an ambient isotopy to agree with the great circle {lean}`ι` to
first order at the bottom point $`-i`
({name}`TauCeti.SmoothEmbedding.exists_smoothAmbientIsotopic_mfderiv_eq`), and then straightened and
boosted into connected-sum position. -/
theorem exists_concordant_isConnectedSumPosition_of_two_le (hn : 2 ≤ n) (ι : ℂ →ₗᵢ[ℝ] E)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    ∃ K', SmoothEmbedding.Concordant K K' ∧ IsConnectedSumPosition ι K' := by
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Circle, (z₀ : ℂ) = -Complex.I :=
    ⟨Circle.exp (-π / 2), by push_cast [Circle.coe_exp]; exact Complex.exp_neg_pi_div_two_mul_I⟩
  obtain ⟨K₁, hK₁, h₀, h₁⟩ := SmoothEmbedding.exists_smoothAmbientIsotopic_mfderiv_eq hn
    (by simp) K
    ((greatCircle (n := n) ι).isImmersion.mfderiv_injective (by simp) z₀)
  obtain ⟨K', hK', hpos⟩ := exists_concordant_isConnectedSumPosition_of_mfderiv_eq hz₀ h₀ h₁
  exact ⟨K', (hK₁.concordant le_rfl).trans hK', hpos⟩

end SmoothCircleEmbedding

end TauCeti
