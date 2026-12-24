/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Normed.Operator.RangeClosure
public import TauCeti.Analysis.Sobolev.BesselPotential.ComplexMethod.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.PiLp
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex interpolation of retracts of Hilbert sums of Bessel-potential spaces

Let $`E` be a finite-dimensional real inner product space, $`H` a complex Hilbert space, $`J` a
finite index set and $`L(s)`, a $`\mathbb{C}`-linear map from $`D` to $`\bigoplus_J H^s(E, H)`, a
family of linear maps, one for each real order $`s`, that commute with the inclusions
$`H^s \subseteq H^r` taken in every component. The closures
$`X_s = \operatorname{closure}(\operatorname{range}(L(s)))` ({name}`LinearMap.rangeClosure`) form a
scale of Hilbert spaces with inclusions $`X_s \subseteq X_r` for $`r \le s`. This is the shape of
the Sobolev spaces of a compact manifold
({name (scope := "TauCeti.Geometry.Manifold.Sobolev.Completion")}`TauCeti.chartSobolevSpace`) and of
a vector bundle
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion")}`TauCeti.sectionChartSobolevSpace`),
read through finitely many charts and cutoffs.

This file proves that such a scale is stable under Calderón's complex interpolation as soon as it is
a retract of $`\bigoplus_J H^s(E, H)`: if continuous maps
$`R(s) \colon \bigoplus_J H^s(E, H) \to X_s` commute with the inclusions and restrict to the
identity on $`X_s`, then for real orders $`s_0`, $`s_1` and $`0 \le \theta \le 1`,

$`[X_{s_0}, X_{s_1}]_{\theta} = X_{s_{\theta}}`, $`s_{\theta} = (1 - \theta) s_0 + \theta s_1`,

with equivalent norms
({forward}`TauCeti.CompatibleCouple.besselPotentialRangeClosureComplexMethodEquiv`). Here
$`(X_{s_0}, X_{s_1})` is the compatible couple of both spaces included in $`X_{\min s_0 s_1}`
({forward}`TauCeti.CompatibleCouple.besselPotentialRangeClosure`), and the isomorphism is compatible
with these inclusions. In membership form, an element of $`X_{s_0} + X_{s_1}` lies in
$`[X_{s_0}, X_{s_1}]_{\theta}` exactly when it lies in $`X_{s_{\theta}}`
({forward}`TauCeti.CompatibleCouple.exists_complexMethodSpace_toSum_eq_iff_mem_range_rangeClosureMap`).

## The argument

This is the Euclidean identity $`[H^{s_0}(E, H), H^{s_1}(E, H)]_{\theta} = H^{s_{\theta}}(E, H)`
({name}`TauCeti.CompatibleCouple.besselPotentialSpaceComplexMethodEquiv`) transported along the
retractions (Bergh–Löfström, Theorem 6.4.2). The couple
$`(\bigoplus_J H^{s_0}, \bigoplus_J H^{s_1})` is interpolated coordinatewise
({name}`TauCeti.CompatibleCouple.ComplexMethodSpace.ofPiLp`,
{name}`TauCeti.CompatibleCouple.ComplexMethodSpace.piLpProj`), so reading $`X_{s_{\theta}}` in
$`\bigoplus_J H^{s_{\theta}} = [\bigoplus_J H^{s_0}, \bigoplus_J H^{s_1}]_{\theta}` and applying the
retractions gives a continuous map $`X_{s_{\theta}} \to [X_{s_0}, X_{s_1}]_{\theta}`. It is
injective because it lies over the inclusion $`X_{s_{\theta}} \subseteq X_{\min s_0 s_1}`, and
surjective because an element of $`[X_{s_0}, X_{s_1}]_{\theta}` is the retraction of its own reading
({name}`TauCeti.CompatibleCouple.ComplexMethodSpace.leftInverse_map`). The open mapping theorem
turns this continuous bijection into an isomorphism.

## Main declarations

* {forward}`TauCeti.CompatibleCouple.besselPotentialRangeClosure`: the compatible couple
  $`(X_{s_0}, X_{s_1})`.
* {forward}`TauCeti.CompatibleCouple.besselPotentialRangeClosureComplexMethodEquiv`: the isomorphism
  $`[X_{s_0}, X_{s_1}]_{\theta} \simeq X_{s_{\theta}}`, a continuous $`\mathbb{C}`-linear
  equivalence.
* {forward}`TauCeti.CompatibleCouple.exists_complexMethodSpace_toSum_eq_iff_mem_range_rangeClosureMap`:
  membership in $`[X_{s_0}, X_{s_1}]_{\theta}` is membership in $`X_{s_{\theta}}`.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Grundlehren 223, Springer,
  1976, Theorem 6.4.2 (interpolation of retracts) and Theorem 6.4.5 (7).
* H. Triebel, _Theory of Function Spaces II_, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts, and their interpolation).
-/

public section

noncomputable section

open Set
open scoped BesselPotentialSpace ENNReal

namespace TauCeti

namespace CompatibleCouple

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {J D : Type*} [Fintype J] [AddCommGroup D] [Module ℂ D]
  (L : ∀ s : ℝ, D →ₗ[ℂ] PiLp 2 fun _ : J ↦ H^{s}(E, H))
  (hL : ∀ {r s : ℝ} (h : r ≤ s) (u : D),
    PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h) (L s u) = L r u)

/-! ### The couple $`(X_{s_0}, X_{s_1})` -/

section Couple

variable (s₀ s₁ : ℝ)

/-- The compatible couple $`(X_{s_0}, X_{s_1})` of the closures $`X_s` of the ranges of {lean}`L` at
$`s` in $`\bigoplus_J H^s(E, H)`, both included in $`X_{\min s_0 s_1}` by the inclusions
$`H^s \subseteq H^r` in every component. -/
def besselPotentialRangeClosure :
    CompatibleCouple ℂ (L s₀).rangeClosure (L s₁).rangeClosure (L (min s₀ s₁)).rangeClosure where
  embed₀ := (L s₀).rangeClosureMap (L (min s₀ s₁))
    (PiLp.piMap 2 fun _ ↦ BesselPotentialSpace.inclusion (min_le_left s₀ s₁)) (hL _)
  embed₁ := (L s₁).rangeClosureMap (L (min s₀ s₁))
    (PiLp.piMap 2 fun _ ↦ BesselPotentialSpace.inclusion (min_le_right s₀ s₁)) (hL _)
  embed₀_injective := LinearMap.rangeClosureMap_injective _
    (PiLp.piMap_injective 2 fun _ ↦ BesselPotentialSpace.inclusion_injective _)
  embed₁_injective := LinearMap.rangeClosureMap_injective _
    (PiLp.piMap_injective 2 fun _ ↦ BesselPotentialSpace.inclusion_injective _)

variable {s₀ s₁}

@[simp]
theorem besselPotentialRangeClosure_embed₀_apply (x : (L s₀).rangeClosure) :
    (besselPotentialRangeClosure L hL s₀ s₁).embed₀ x =
      (L s₀).rangeClosureMap (L (min s₀ s₁))
        (PiLp.piMap 2 fun _ ↦ BesselPotentialSpace.inclusion (min_le_left s₀ s₁)) (hL _) x :=
  (rfl)

@[simp]
theorem besselPotentialRangeClosure_embed₁_apply (x : (L s₁).rangeClosure) :
    (besselPotentialRangeClosure L hL s₀ s₁).embed₁ x =
      (L s₁).rangeClosureMap (L (min s₀ s₁))
        (PiLp.piMap 2 fun _ ↦ BesselPotentialSpace.inclusion (min_le_right s₀ s₁)) (hL _) x :=
  (rfl)

end Couple

/-! ### The couple as a retract of $`(\bigoplus_J H^{s_0}, \bigoplus_J H^{s_1})` -/

section Retract

variable {s₀ s₁ : ℝ}

variable (E H J s₀ s₁) in
/-- The couple $`(\bigoplus_J H^{s_0}(E, H), \bigoplus_J H^{s_1}(E, H))` of Hilbert sums of
Bessel-potential spaces, embedded coordinatewise in the tempered distributions. -/
private abbrev besselPotentialPiLpCouple :=
  (besselPotentialSpace E H s₀ 2 s₁ 2).piLp J 2 2

/-- The inclusions $`X_{s_j} \subseteq \bigoplus_J H^{s_j}` agree on $`X_{s_0} \cap X_{s_1}`. -/
private theorem fstToSum_subtypeL_eq (x : (besselPotentialRangeClosure L hL s₀ s₁).inter) :
    (besselPotentialPiLpCouple E H J s₀ s₁).fstToSum ((L s₀).rangeClosure.subtypeL
        ((besselPotentialRangeClosure L hL s₀ s₁).interFst x)) =
      (besselPotentialPiLpCouple E H J s₀ s₁).sndToSum ((L s₁).rangeClosure.subtypeL
        ((besselPotentialRangeClosure L hL s₀ s₁).interSnd x)) := by
  refine sumSpace_ext _ (funext fun k ↦ ?_)
  have h := congrArg (fun y : (L (min s₀ s₁)).rangeClosure ↦ (y.val k).toDistr)
    ((besselPotentialRangeClosure L hL s₀ s₁).embed₀_interFst x)
  simpa [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, LinearMap.coe_rangeClosureMap_apply,
    BesselPotentialSpace.toDistr_inclusion] using h

variable (R : ∀ s : ℝ, (PiLp 2 fun _ : J ↦ H^{s}(E, H)) →L[ℂ] (L s).rangeClosure)
  (hR : ∀ {r s : ℝ} (h : r ≤ s) (w : PiLp 2 fun _ : J ↦ H^{s}(E, H)),
    (L s).rangeClosureMap (L r) (PiLp.piMap 2 fun _ ↦ BesselPotentialSpace.inclusion h) (hL h)
        (R s w) =
      R r (PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h) w))

include hR in
/-- The retractions $`\bigoplus_J H^{s_j} \to X_{s_j}` agree on the intersection
$`\bigoplus_J H^{s_0} \cap \bigoplus_J H^{s_1}`. -/
private theorem fstToSum_retraction_eq (y : (besselPotentialPiLpCouple E H J s₀ s₁).inter) :
    (besselPotentialRangeClosure L hL s₀ s₁).fstToSum
        (R s₀ ((besselPotentialPiLpCouple E H J s₀ s₁).interFst y)) =
      (besselPotentialRangeClosure L hL s₀ s₁).sndToSum
        (R s₁ ((besselPotentialPiLpCouple E H J s₀ s₁).interSnd y)) := by
  refine sumSpace_ext _ ?_
  simp only [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum,
    besselPotentialRangeClosure_embed₀_apply, besselPotentialRangeClosure_embed₁_apply, hR]
  congr 1
  ext1 k
  refine BesselPotentialSpace.ext ?_
  simpa [BesselPotentialSpace.toDistr_inclusion] using
    congrFun ((besselPotentialPiLpCouple E H J s₀ s₁).embed₀_interFst y) k

/-- The map $`\bigoplus_J H^{s_0} + \bigoplus_J H^{s_1} \to X_{s_0} + X_{s_1}` induced by the
retractions. -/
private abbrev sumLiftRetraction :
    (besselPotentialPiLpCouple E H J s₀ s₁).SumSpace →L[ℂ]
      (besselPotentialRangeClosure L hL s₀ s₁).SumSpace :=
  (besselPotentialPiLpCouple E H J s₀ s₁).sumLift
    ((besselPotentialRangeClosure L hL s₀ s₁).fstToSum.comp (R s₀))
    ((besselPotentialRangeClosure L hL s₀ s₁).sndToSum.comp (R s₁))
    (fstToSum_retraction_eq L hL R hR)

/-- The map $`\bigoplus_J H^{s_0} + \bigoplus_J H^{s_1} \to X_{s_0} + X_{s_1}` induced by the
retractions, read in $`X_{\min s_0 s_1}`, is the retraction of any tuple of
$`\bigoplus_J H^{\min s_0 s_1}` with the same distributions. -/
private theorem sumSpaceEmbed_sumLiftRetraction
    (w : (besselPotentialPiLpCouple E H J s₀ s₁).SumSpace)
    (Y : PiLp 2 fun _ : J ↦ H^{min s₀ s₁}(E, H))
    (hY : ∀ k, (Y k).toDistr = (besselPotentialPiLpCouple E H J s₀ s₁).sumSpaceEmbed w k) :
    (besselPotentialRangeClosure L hL s₀ s₁).sumSpaceEmbed (sumLiftRetraction L hL R hR w) =
      R (min s₀ s₁) Y := by
  obtain ⟨y₀, y₁, rfl⟩ :=
    (besselPotentialPiLpCouple E H J s₀ s₁).exists_fstToSum_add_sndToSum_eq w
  have hY' : Y = PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion (min_le_left s₀ s₁)) y₀ +
      PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion (min_le_right s₀ s₁)) y₁ := by
    ext1 k
    refine BesselPotentialSpace.ext ?_
    simpa [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum,
      BesselPotentialSpace.toDistr_inclusion] using hY k
  have h₀ : sumLiftRetraction L hL R hR ((besselPotentialPiLpCouple E H J s₀ s₁).fstToSum y₀) =
      (besselPotentialRangeClosure L hL s₀ s₁).fstToSum (R s₀ y₀) :=
    sumLift_fstToSum (W := (besselPotentialRangeClosure L hL s₀ s₁).SumSpace) _ _ _ _ y₀
  have h₁ : sumLiftRetraction L hL R hR ((besselPotentialPiLpCouple E H J s₀ s₁).sndToSum y₁) =
      (besselPotentialRangeClosure L hL s₀ s₁).sndToSum (R s₁ y₁) :=
    sumLift_sndToSum (W := (besselPotentialRangeClosure L hL s₀ s₁).SumSpace) _ _ _ _ y₁
  simp [h₀, h₁, hY', sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, hR]

end Retract

/-! ### Complex interpolation -/

section ComplexMethod

variable {θ : ℝ}

private theorem inv_two_eq (hθ : θ ∈ Icc 0 1) :
    (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * 2⁻¹ := by
  rw [← add_mul, ← ENNReal.ofReal_add (by linarith [hθ.2]) hθ.1, sub_add_cancel,
    ENNReal.ofReal_one, one_mul]

variable (R : ∀ s : ℝ, (PiLp 2 fun _ : J ↦ H^{s}(E, H)) →L[ℂ] (L s).rangeClosure)
  (hR : ∀ {r s : ℝ} (h : r ≤ s) (w : PiLp 2 fun _ : J ↦ H^{s}(E, H)),
    (L s).rangeClosureMap (L r) (PiLp.piMap 2 fun _ ↦ BesselPotentialSpace.inclusion h) (hL h)
        (R s w) =
      R r (PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h) w))
  (hRL : ∀ s (x : (L s).rangeClosure), R s x = x) {s₀ s₁ : ℝ}

/-- The continuous inclusion $`X_{s_{\theta}} \to [X_{s_0}, X_{s_1}]_{\theta}`: an element of
$`X_{s_{\theta}}` is read in
$`\bigoplus_J H^{s_{\theta}} = \bigoplus_J [H^{s_0}, H^{s_1}]_{\theta}`, sent to
$`[\bigoplus_J H^{s_0}, \bigoplus_J H^{s_1}]_{\theta}` and retracted. -/
private def toRangeClosureComplexMethod (hθ : θ ∈ Icc 0 1) :
    (L ((1 - θ) * s₀ + θ * s₁)).rangeClosure →L[ℂ]
      (besselPotentialRangeClosure L hL s₀ s₁).ComplexMethodSpace θ :=
  ComplexMethodSpace.map θ (R s₀) (R s₁) (fstToSum_retraction_eq L hL R hR) ∘L
    ComplexMethodSpace.ofPiLp (ι := J) hθ (inv_two_eq hθ) (fun h ↦ absurd h (by simp)) ∘L
      PiLp.piMap 2 (fun _ ↦ ((besselPotentialSpaceComplexMethodEquiv E H s₀ s₁
        hθ).symm.toContinuousLinearEquiv : H^{(1 - θ) * s₀ + θ * s₁}(E, H) →L[ℂ] _)) ∘L
        (L ((1 - θ) * s₀ + θ * s₁)).rangeClosure.subtypeL

include hR hRL

/-- An element {lean}`u` of $`[X_{s_0}, X_{s_1}]_{\theta}` is, in $`X_{\min s_0 s_1}`, the
retraction of any tuple of $`\bigoplus_J H^{\min s_0 s_1}` with the distributions of its reading. -/
private theorem sumSpaceEmbed_toSum_eq_retraction
    (u : (besselPotentialRangeClosure L hL s₀ s₁).ComplexMethodSpace θ)
    (Y : PiLp 2 fun _ : J ↦ H^{min s₀ s₁}(E, H))
    (hY : ∀ k, (Y k).toDistr =
      (besselPotentialPiLpCouple E H J s₀ s₁).sumSpaceEmbed
        (ComplexMethodSpace.toSum (ComplexMethodSpace.map θ
          (L s₀).rangeClosure.subtypeL (L s₁).rangeClosure.subtypeL
          (fstToSum_subtypeL_eq L hL) u)) k) :
    (besselPotentialRangeClosure L hL s₀ s₁).sumSpaceEmbed (ComplexMethodSpace.toSum u) =
      R (min s₀ s₁) Y := by
  rw [← ComplexMethodSpace.leftInverse_map _ _ (fstToSum_subtypeL_eq L hL) (R s₀) (R s₁)
      (fstToSum_retraction_eq L hL R hR) (hRL s₀) (hRL s₁) u,
    ComplexMethodSpace.toSum_map]
  exact sumSpaceEmbed_sumLiftRetraction L hL R hR _ Y hY

/-- The inclusion $`X_{s_{\theta}} \to [X_{s_0}, X_{s_1}]_{\theta}` lies over the inclusion
$`X_{s_{\theta}} \subseteq X_{\min s_0 s_1}`.
-/
private theorem sumSpaceEmbed_toSum_toRangeClosureComplexMethod (hθ : θ ∈ Icc 0 1)
    (h : min s₀ s₁ ≤ (1 - θ) * s₀ + θ * s₁) (x : (L ((1 - θ) * s₀ + θ * s₁)).rangeClosure) :
    (besselPotentialRangeClosure L hL s₀ s₁).sumSpaceEmbed
        (ComplexMethodSpace.toSum (toRangeClosureComplexMethod L hL R hR hθ x)) =
      (L ((1 - θ) * s₀ + θ * s₁)).rangeClosureMap (L (min s₀ s₁))
        (PiLp.piMap 2 fun _ ↦ BesselPotentialSpace.inclusion h) (hL h) x := by
  rw [toRangeClosureComplexMethod, ContinuousLinearMap.comp_apply, ComplexMethodSpace.toSum_map,
    sumSpaceEmbed_sumLiftRetraction L hL R hR _
      (PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h) x)
      fun k ↦ by simp [BesselPotentialSpace.toDistr_inclusion]]
  simp [← hR, hRL]

private theorem bijective_toRangeClosureComplexMethod (hθ : θ ∈ Icc 0 1) :
    Function.Bijective (toRangeClosureComplexMethod L hL (s₀ := s₀) (s₁ := s₁) R hR hθ) := by
  have h : min s₀ s₁ ≤ (1 - θ) * s₀ + θ * s₁ :=
    Convex.min_le_combo s₀ s₁ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  refine ⟨fun x y hxy ↦ LinearMap.rangeClosureMap_injective (hL h)
    (PiLp.piMap_injective 2 fun _ ↦ BesselPotentialSpace.inclusion_injective h) ?_, fun u ↦ ?_⟩
  · rw [← sumSpaceEmbed_toSum_toRangeClosureComplexMethod L hL R hR hRL hθ h,
      ← sumSpaceEmbed_toSum_toRangeClosureComplexMethod L hL R hR hRL hθ h, hxy]
  -- The reading of `u` lies in `⨁_J [H^{s₀}, H^{s₁}]_θ = ⨁_J H^{s_θ}`.
  set v := ComplexMethodSpace.map θ (L s₀).rangeClosure.subtypeL (L s₁).rangeClosure.subtypeL
    (fstToSum_subtypeL_eq L hL) u
  set X : PiLp 2 fun _ : J ↦ H^{(1 - θ) * s₀ + θ * s₁}(E, H) := WithLp.toLp 2 fun k ↦
    besselPotentialSpaceComplexMethodEquiv E H s₀ s₁ hθ (ComplexMethodSpace.piLpProj 2 2 k v)
  have hX (k : J) : (PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h) X k).toDistr =
      (besselPotentialPiLpCouple E H J s₀ s₁).sumSpaceEmbed (ComplexMethodSpace.toSum v) k := by
    simp [X, BesselPotentialSpace.toDistr_inclusion, sumSpaceEmbed_sumProj]
  refine ⟨R _ X, ComplexMethodSpace.ext <| sumSpace_ext _ ?_⟩
  rw [sumSpaceEmbed_toSum_toRangeClosureComplexMethod L hL R hR hRL hθ h, hR,
    sumSpaceEmbed_toSum_eq_retraction L hL R hR hRL u _ hX]

variable (s₀ s₁) in
/-- *Complex interpolation of retracts of Hilbert sums of Bessel-potential spaces.* Let $`X_s` be
the closure of the range of {lean}`L` at $`s` in $`\bigoplus_J H^s(E, H)`, and
$`R(s) \colon \bigoplus_J H^s(E, H) \to X_s` retractions commuting with the inclusions. For real
orders {lean}`s₀`, {lean}`s₁` and $`0 \le \theta \le 1`, Calderón's complex interpolation space
$`[X_{s_0}, X_{s_1}]_{\theta}` of the couple
{name}`TauCeti.CompatibleCouple.besselPotentialRangeClosure` is $`X_{s_{\theta}}`,
$`s_{\theta} = (1 - \theta) s_0 + \theta s_1`, with equivalent norms. The isomorphism is compatible
with the inclusions into $`X_{\min s_0 s_1}`
({forward}`TauCeti.CompatibleCouple.rangeClosureMap_besselPotentialRangeClosureComplexMethodEquiv`).
-/
def besselPotentialRangeClosureComplexMethodEquiv (hθ : θ ∈ Icc 0 1) :
    (besselPotentialRangeClosure L hL s₀ s₁).ComplexMethodSpace θ ≃L[ℂ]
      (L ((1 - θ) * s₀ + θ * s₁)).rangeClosure :=
  have hb := bijective_toRangeClosureComplexMethod L hL R hR hRL (s₀ := s₀) (s₁ := s₁) hθ
  (ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hb.1)
    (LinearMap.range_eq_top.2 hb.2)).symm

/-- The inverse of {name}`TauCeti.CompatibleCouple.besselPotentialRangeClosureComplexMethodEquiv`
lies over the inclusion $`X_{s_{\theta}} \subseteq X_{\min s_0 s_1}`. -/
@[simp]
theorem sumSpaceEmbed_toSum_besselPotentialRangeClosureComplexMethodEquiv_symm_apply
    (hθ : θ ∈ Icc 0 1) (x : (L ((1 - θ) * s₀ + θ * s₁)).rangeClosure) :
    (besselPotentialRangeClosure L hL s₀ s₁).sumSpaceEmbed (ComplexMethodSpace.toSum
        ((besselPotentialRangeClosureComplexMethodEquiv L hL R hR hRL s₀ s₁ hθ).symm x)) =
      (L ((1 - θ) * s₀ + θ * s₁)).rangeClosureMap (L (min s₀ s₁))
        (PiLp.piMap 2 fun _ ↦ BesselPotentialSpace.inclusion
          (Convex.min_le_combo s₀ s₁ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ))) (hL _) x :=
  sumSpaceEmbed_toSum_toRangeClosureComplexMethod L hL R hR hRL hθ _ x

/-- {name}`TauCeti.CompatibleCouple.besselPotentialRangeClosureComplexMethodEquiv` is compatible
with the inclusions into $`X_{\min s_0 s_1}`: it does not change the element of $`X_{\min s_0 s_1}`
represented. -/
@[simp]
theorem rangeClosureMap_besselPotentialRangeClosureComplexMethodEquiv (hθ : θ ∈ Icc 0 1)
    (h : min s₀ s₁ ≤ (1 - θ) * s₀ + θ * s₁)
    (u : (besselPotentialRangeClosure L hL s₀ s₁).ComplexMethodSpace θ) :
    (L ((1 - θ) * s₀ + θ * s₁)).rangeClosureMap (L (min s₀ s₁))
        (PiLp.piMap 2 fun _ ↦ BesselPotentialSpace.inclusion h) (hL h)
        (besselPotentialRangeClosureComplexMethodEquiv L hL R hR hRL s₀ s₁ hθ u) =
      (besselPotentialRangeClosure L hL s₀ s₁).sumSpaceEmbed (ComplexMethodSpace.toSum u) := by
  conv_rhs =>
    rw [← (besselPotentialRangeClosureComplexMethodEquiv L hL R hR hRL s₀ s₁ hθ).symm_apply_apply u]
  exact (sumSpaceEmbed_toSum_besselPotentialRangeClosureComplexMethodEquiv_symm_apply L hL R hR hRL
    hθ _).symm

/-- *Complex interpolation of retracts of Hilbert sums of Bessel-potential spaces*, membership form:
if $`X_s` is a retract of $`\bigoplus_J H^s(E, H)` compatibly with the inclusions, then for
$`0 \le \theta \le 1` an element {lean}`w` of $`X_{s_0} + X_{s_1}` lies in
$`[X_{s_0}, X_{s_1}]_{\theta}` exactly when, as an element of $`X_{\min s_0 s_1}`, it lies in
$`X_{s_{\theta}}`, where $`s_{\theta} = (1 - \theta) s_0 + \theta s_1`. -/
theorem exists_complexMethodSpace_toSum_eq_iff_mem_range_rangeClosureMap (hθ : θ ∈ Icc 0 1)
    {w : (besselPotentialRangeClosure L hL s₀ s₁).SumSpace} :
    (∃ v : (besselPotentialRangeClosure L hL s₀ s₁).ComplexMethodSpace θ,
        ComplexMethodSpace.toSum v = w) ↔
      (besselPotentialRangeClosure L hL s₀ s₁).sumSpaceEmbed w ∈
        range ((L ((1 - θ) * s₀ + θ * s₁)).rangeClosureMap (L (min s₀ s₁))
          (PiLp.piMap 2 fun _ ↦ BesselPotentialSpace.inclusion
            (Convex.min_le_combo s₀ s₁ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ))) (hL _)) := by
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨(besselPotentialRangeClosureComplexMethodEquiv L hL R hR hRL s₀ s₁
    hθ).symm x, sumSpace_ext _ ?_⟩⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, rangeClosureMap_besselPotentialRangeClosureComplexMethodEquiv L hL R hR hRL hθ _ v⟩
  · rw [sumSpaceEmbed_toSum_besselPotentialRangeClosureComplexMethodEquiv_symm_apply, hx]

end ComplexMethod

end CompatibleCouple

end TauCeti
