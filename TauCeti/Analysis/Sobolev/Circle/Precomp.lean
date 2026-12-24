/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.Lp
public import TauCeti.Analysis.Sobolev.Circle.Rotation
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Topology.Instances.AddCircle.Coe

import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial
import scripts.DocRoles

set_option doc.verso true

/-!
# Precomposition with circle diffeomorphisms on $`H^0`

A boundary circle of a cut Riemann surface carries no preferred coordinate, so the Sobolev spaces of
boundary maps must not depend on the parametrization: a fixed diffeomorphism $`\varphi` of the
circle should induce a bounded isomorphism $`u \mapsto u \circ \varphi` of every $`H^s`. This file
treats the order $`s = 0`, where $`H^0` is $`L^2` of the circle
({name}`TauCeti.CircleSobolev.toLpₗᵢ`).

Precomposition with a measurable map $`\varphi` of the circle is well defined and bounded on $`L^2`
as soon as $`\varphi` pushes Haar measure forward to at most $`C` times Haar measure, and then its
norm is at most $`\sqrt{C}` ({forward}`TauCeti.CircleSobolev.precomp`). For $`s > 1/2` it is honest
composition of the continuous representatives. An orientation-preserving diffeomorphism of the
circle is given by a lift $`F : \mathbb{R} \to \mathbb{R}` with $`F(x + T) = F(x) + T` whose
derivative satisfies $`0 < c \le F' \le M`; it pushes Haar measure forward to at most $`c^{-1}`
times Haar measure, and its inverse to at most $`M` times Haar measure
({name}`AddCircle.map_haarAddCircle_le_of_lift`). Precomposition with it is therefore a continuous
linear automorphism of $`H^0`, with $`\|u \circ \varphi\| \le c^{-1/2} \|u\|` and
$`\|u \circ \varphi^{-1}\| \le M^{1/2} \|u\|` ({forward}`TauCeti.CircleSobolev.precompEquivOfLift`).
Such constants exist for every lift with continuous positive derivative
({name (scope := "TauCeti.Analysis.Calculus.Deriv.AddCircle")}`AddCircle.exists_pos_le_deriv_le_of_lift`).
For the rotations $`x \mapsto x + \theta` precomposition is the rotation
{name}`TauCeti.CircleSobolev.rotate` by $`\theta`.

## Main definitions

* {forward}`TauCeti.CircleSobolev.precomp` applied to $`T` and the hypotheses hφ, hC, hmap:
  precomposition with $`\varphi` on $`H^0`, for $`\varphi` measurable with
  $`\operatorname{map}(\varphi, \operatorname{haarAddCircle}) \le C \cdot \operatorname{haarAddCircle}`
  and $`C < \infty`.
* {forward}`TauCeti.CircleSobolev.precompEquivOfLift`: for $`\varphi` with lift $`F`,
  $`0 < c \le F' \le M`, the continuous linear automorphism $`u \mapsto u \circ \varphi` of $`H^0`.

## Main statements

* {forward}`TauCeti.CircleSobolev.toLpₗᵢ_precomp`: the $`L^2` function of
  {forward}`TauCeti.CircleSobolev.precomp` applied to $`T`, hφ, hC, hmap and $`a` is
  $`\operatorname{toLp}_{\ell i}(T, a) \circ \varphi` almost everywhere.
* {forward}`TauCeti.CircleSobolev.norm_precomp_le`: $`\|a \circ \varphi\| \le \sqrt{C} \|a\|`.
* {forward}`TauCeti.CircleSobolev.toLpₗᵢ_precomp_inclusion`: for $`s > 1/2` and continuous
  $`\varphi`, precomposition is composition of the continuous representatives.
* {forward}`TauCeti.CircleSobolev.precomp_comp`: precomposition is contravariant in $`\varphi`.
* {forward}`TauCeti.CircleSobolev.precompEquivOfLift_symm_eq`: the inverse of precomposition with
  $`\varphi` is precomposition with the inverse of $`\varphi`, presented by any of its lifts.
* {forward}`TauCeti.CircleSobolev.precomp_add_const`: precomposition with a rotation is
  {name}`TauCeti.CircleSobolev.rotate`; equivalently, the $`L^2` function of a rotation is a
  translate ({forward}`TauCeti.CircleSobolev.toLpₗᵢ_rotate`).
* {forward}`TauCeti.CircleSobolev.norm_precompEquivOfLift_le` and
  {forward}`TauCeti.CircleSobolev.norm_precompEquivOfLift_symm_le`: the bounds $`c^{-1/2}` and
  $`M^{1/2}`.

## References

* J. W. Robbin and D. A. Salamon, _A construction of the Deligne–Mumford orbifold_,
  J. Eur. Math. Soc. *8* (2006), 611–699, for the Sobolev spaces of boundary maps on which
  the Hardy decompositions of cut Riemann surfaces are carried out.
* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Proposition 9.6 (change of variables in Sobolev spaces under diffeomorphisms).
-/

public section

noncomputable section

open MeasureTheory AddCircle
open scoped ENNReal

namespace TauCeti

namespace CircleSobolev

variable (T : ℝ) [hT : Fact (0 < T)] {φ ψ : AddCircle T → AddCircle T} {C D : ℝ≥0∞}

/-- *Precomposition on $`H^0`.* For a measurable map {lean}`φ` of the circle pushing normalized Haar
measure forward to at most {lean}`C` times itself, $`C < \infty`, the continuous linear map
$`a \mapsto a \circ \varphi` of $`H^0 = L^2(\operatorname{AddCircle}(T))`. -/
def precomp (hφ : Measurable φ) (hC : C ≠ ∞)
    (hmap : (haarAddCircle : Measure (AddCircle T)).map φ ≤ C • haarAddCircle) :
    CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  (toLpₗᵢ T).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((Lp.compOfMapLeSmul ℂ hφ.aemeasurable hC hmap).comp
      (toLpₗᵢ T).toLinearIsometry.toContinuousLinearMap)

variable {T}

theorem precomp_apply (hφ : Measurable φ) (hC : C ≠ ∞)
    (hmap : (haarAddCircle : Measure (AddCircle T)).map φ ≤ C • haarAddCircle)
    (a : CircleSobolev 0 ℂ) :
    precomp T hφ hC hmap a =
      (toLpₗᵢ T).symm (Lp.compOfMapLeSmul ℂ hφ.aemeasurable hC hmap (toLpₗᵢ T a)) :=
  (rfl)

/-- {name}`precomp` conjugates the precomposition operator of $`L^2` by the identification of $`H^0`
with $`L^2`. -/
theorem toLpₗᵢ_precomp_apply (hφ : Measurable φ) (hC : C ≠ ∞)
    (hmap : (haarAddCircle : Measure (AddCircle T)).map φ ≤ C • haarAddCircle)
    (a : CircleSobolev 0 ℂ) :
    toLpₗᵢ T (precomp T hφ hC hmap a) =
      Lp.compOfMapLeSmul ℂ hφ.aemeasurable hC hmap (toLpₗᵢ T a) := by
  rw [precomp_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The $`L^2` function of {lean}`precomp T hφ hC hmap a` is the $`L^2` function of {lean}`a`
composed with {lean}`φ`. -/
theorem toLpₗᵢ_precomp (hφ : Measurable φ) (hC : C ≠ ∞)
    (hmap : (haarAddCircle : Measure (AddCircle T)).map φ ≤ C • haarAddCircle)
    (a : CircleSobolev 0 ℂ) :
    toLpₗᵢ T (precomp T hφ hC hmap a) =ᵐ[haarAddCircle] toLpₗᵢ T a ∘ φ := by
  rw [toLpₗᵢ_precomp_apply]
  exact Lp.coeFn_compOfMapLeSmul hφ.aemeasurable hC hmap (toLpₗᵢ T a)

/-- The coefficients of {lean}`precomp T hφ hC hmap a` are the Fourier coefficients of the $`L^2`
function of {lean}`a` composed with {lean}`φ`. -/
theorem coeff_precomp (hφ : Measurable φ) (hC : C ≠ ∞)
    (hmap : (haarAddCircle : Measure (AddCircle T)).map φ ≤ C • haarAddCircle)
    (a : CircleSobolev 0 ℂ) (n : ℤ) :
    (precomp T hφ hC hmap a).coeff n = AddCircle.fourierCoeff (toLpₗᵢ T a ∘ φ) n := by
  rw [← fourierCoeff_toLpₗᵢ T, AddCircle.fourierCoeff, AddCircle.fourierCoeff]
  exact integral_congr_ae ((toLpₗᵢ_precomp hφ hC hmap a).mono fun x hx ↦ by simp only [hx])

/-- *The norm of precomposition.* If {lean}`φ` pushes Haar measure forward to at most {lean}`C`
times Haar measure, then $`\|a \circ \varphi\| \le \sqrt{C} \|a\|` in $`H^0`. -/
theorem norm_precomp_le (hφ : Measurable φ) (hC : C ≠ ∞)
    (hmap : (haarAddCircle : Measure (AddCircle T)).map φ ≤ C • haarAddCircle)
    (a : CircleSobolev 0 ℂ) :
    ‖precomp T hφ hC hmap a‖ ≤ √C.toReal * ‖a‖ := by
  have h := Lp.norm_compOfMapLeSmul_le (𝕜 := ℂ) hφ.aemeasurable hC hmap (toLpₗᵢ T a)
  have hexp : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  rw [LinearIsometryEquiv.norm_map, ← toLpₗᵢ_precomp_apply, LinearIsometryEquiv.norm_map,
    ← ENNReal.toReal_rpow, hexp, ← Real.sqrt_eq_rpow] at h
  exact h

/-- *Precomposition of continuous representatives.* For $`s > 1/2`, $`a \in H^s` and a continuous
map {lean}`φ`, the $`L^2` function of {forward}`TauCeti.CircleSobolev.precomp` applied to $`T`, hφ,
hC, hmap and $`a` is the class of the continuous function $`x \mapsto a(\varphi(x))`. -/
theorem toLpₗᵢ_precomp_inclusion {s : ℝ} (hs : 1 / 2 < s) (hφc : Continuous φ) (hC : C ≠ ∞)
    (hmap : (haarAddCircle : Measure (AddCircle T)).map φ ≤ C • haarAddCircle)
    (a : CircleSobolev s ℂ) :
    toLpₗᵢ T (precomp T hφc.measurable hC hmap (inclusion (by linarith) a)) =
      ContinuousMap.toLp 2 haarAddCircle ℂ ((toContinuousMap T hs a).comp ⟨φ, hφc⟩) := by
  refine Lp.ext ((toLpₗᵢ_precomp _ hC hmap _).trans ?_)
  rw [toLpₗᵢ_inclusion_eq_toLp_toContinuousMap T hs]
  have h₁ := (QuasiMeasurePreserving.of_map_le_smul hφc.aemeasurable hmap).ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (μ := haarAddCircle) (𝕜 := ℂ) (toContinuousMap T hs a))
  have h₂ := ContinuousMap.coeFn_toLp (p := 2) (μ := haarAddCircle) (𝕜 := ℂ)
    ((toContinuousMap T hs a).comp ⟨φ, hφc⟩)
  exact h₁.trans h₂.symm

/-- Precomposition is contravariant: precomposing with $`\psi \circ \varphi` is precomposing with
{lean}`ψ`, then with {lean}`φ`. -/
theorem precomp_comp (hφ : Measurable φ) (hC : C ≠ ∞)
    (hmap : (haarAddCircle : Measure (AddCircle T)).map φ ≤ C • haarAddCircle)
    (hψ : Measurable ψ) (hD : D ≠ ∞)
    (hmapψ : (haarAddCircle : Measure (AddCircle T)).map ψ ≤ D • haarAddCircle)
    {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hmapψφ : (haarAddCircle : Measure (AddCircle T)).map (ψ ∘ φ) ≤ B • haarAddCircle) :
    precomp T (hψ.comp hφ) hB hmapψφ = (precomp T hφ hC hmap).comp (precomp T hψ hD hmapψ) := by
  ext1 a
  rw [ContinuousLinearMap.comp_apply, precomp_apply, precomp_apply, precomp_apply,
    LinearIsometryEquiv.apply_symm_apply,
    Lp.compOfMapLeSmul_comp hφ.aemeasurable hC hmap hψ.aemeasurable hD hmapψ hB hmapψφ,
    ContinuousLinearMap.comp_apply]

/-- Precomposition with the identity is the identity. -/
@[simp]
theorem precomp_id (hC : C ≠ ∞)
    (hmap : (haarAddCircle : Measure (AddCircle T)).map id ≤ C • haarAddCircle) :
    precomp T measurable_id hC hmap = ContinuousLinearMap.id ℂ _ := by
  ext1 a
  rw [precomp_apply, Lp.compOfMapLeSmul_id hC hmap, ContinuousLinearMap.id_apply,
    LinearIsometryEquiv.symm_apply_apply, ContinuousLinearMap.id_apply]

/-- *Rotations.* Precomposition with the rotation $`x \mapsto x + \theta` of the circle is the
rotation {name}`CircleSobolev.rotate` by {lean}`θ` of $`H^0`, which multiplies the $`n`-th
coefficient by $`e^{2\pi i n\theta/T}`. -/
theorem precomp_add_const (θ : AddCircle T) (hC : C ≠ ∞)
    (hmap : (haarAddCircle : Measure (AddCircle T)).map (· + θ) ≤ C • haarAddCircle)
    (a : CircleSobolev 0 ℂ) :
    precomp T (measurable_add_const θ) hC hmap a = rotate θ a := by
  ext n
  rw [coeff_precomp, coeff_rotate, ← fourierCoeff_toLpₗᵢ T a]
  exact fourierCoeff_comp_add_right (toLpₗᵢ T a) θ n

/-- The $`L^2` function of the rotation {lean}`rotate θ a` of $`a \in H^0` is the $`L^2` function of
{lean}`a` translated by {lean}`θ`. -/
theorem toLpₗᵢ_rotate (θ : AddCircle T) (a : CircleSobolev 0 ℂ) :
    toLpₗᵢ T (rotate θ a) =ᵐ[haarAddCircle] toLpₗᵢ T a ∘ (· + θ) := by
  have hmap : (haarAddCircle : Measure (AddCircle T)).map (· + θ) ≤ (1 : ℝ≥0∞) • haarAddCircle := by
    rw [one_smul, map_add_right_eq_self]
  rw [← precomp_add_const θ ENNReal.one_ne_top hmap a]
  exact toLpₗᵢ_precomp (measurable_add_const θ) ENNReal.one_ne_top hmap a

section Lift

variable {F F' : ℝ → ℝ} {c M : ℝ} (hF : ∀ x, HasDerivAt F (F' x) x)
  (hper : ∀ x, F (x + T) = F x + T) (hφ : ∀ x : ℝ, φ x = F x) (hc : 0 < c)
  (hcF : ∀ x, c ≤ F' x) (hMF : ∀ x, F' x ≤ M)

/-- The circle homeomorphism induced by a lift with $`0 < c \le F'`. -/
private def liftHomeomorph : AddCircle T ≃ₜ AddCircle T :=
  homeomorphOfLift φ hT.out.ne'
    (strictMono_of_hasDerivAt_pos hF fun x ↦ hc.trans_le (hcF x)).injective
    (continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt) hper hφ

private theorem coe_liftHomeomorph : ⇑(liftHomeomorph hF hper hφ hc hcF) = φ :=
  coe_homeomorphOfLift _ _ _ _ _

/-- *Circle diffeomorphisms act on $`H^0`.* Let {lean}`φ` be the map of the circle with lift
{lean}`F`, so that $`F(x + T) = F(x) + T` and $`\varphi x = F x`, and suppose that {lean}`F` is
differentiable with $`0 < c \le F' \le M`. Then $`a \mapsto a \circ \varphi` is a continuous linear
automorphism of $`H^0 = L^2(\operatorname{AddCircle}(T))`, whose inverse is precomposition with the
inverse map of the circle. -/
def precompEquivOfLift : CircleSobolev 0 ℂ ≃L[ℂ] CircleSobolev 0 ℂ :=
  let e := liftHomeomorph hF hper hφ hc hcF
  have he : ∀ x : ℝ, e x = F x := by simpa only [e, coe_liftHomeomorph] using hφ
  ((toLpₗᵢ T).toContinuousLinearEquiv.trans
    (Lp.compEquivOfMapLeSmul ℂ e.continuous.aemeasurable
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')
      (map_haarAddCircle_le_of_lift hF hper he hc hcF)
      e.symm.continuous.aemeasurable ENNReal.ofReal_ne_top
      (map_haarAddCircle_le_of_lift_of_leftInverse hF hper he hMF e.symm_apply_apply)
      e.symm_apply_apply e.apply_symm_apply)).trans
    (toLpₗᵢ T).symm.toContinuousLinearEquiv

/-- {name}`precompEquivOfLift` is precomposition with {lean}`φ`. -/
theorem precompEquivOfLift_apply (a : CircleSobolev 0 ℂ) :
    precompEquivOfLift hF hper hφ hc hcF hMF a =
      precomp T (continuous_of_lift (continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt)
        hφ).measurable (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')
        (map_haarAddCircle_le_of_lift hF hper hφ hc hcF) a := by
  simp only [precompEquivOfLift, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Lp.compEquivOfMapLeSmul_apply, precomp_apply,
    coe_liftHomeomorph]

/-- The $`L^2` function of {lean}`precompEquivOfLift hF hper hφ hc hcF hMF a` is
{lean}`toLpₗᵢ T a ∘ φ`. -/
theorem toLpₗᵢ_precompEquivOfLift (a : CircleSobolev 0 ℂ) :
    toLpₗᵢ T (precompEquivOfLift hF hper hφ hc hcF hMF a) =ᵐ[haarAddCircle] toLpₗᵢ T a ∘ φ := by
  rw [precompEquivOfLift_apply]
  exact toLpₗᵢ_precomp _ _ _ a

/-- The inverse of {name}`precompEquivOfLift` is precomposition with the inverse map of the circle.
-/
private theorem precompEquivOfLift_symm_apply (a : CircleSobolev 0 ℂ) :
    (precompEquivOfLift hF hper hφ hc hcF hMF).symm a =
      precomp T (liftHomeomorph hF hper hφ hc hcF).symm.continuous.measurable
        ENNReal.ofReal_ne_top
        (map_haarAddCircle_le_of_lift_of_leftInverse hF hper hφ hMF
          (fun x ↦ by simpa only [coe_liftHomeomorph] using
            (liftHomeomorph hF hper hφ hc hcF).symm_apply_apply x)) a := by
  simp only [precompEquivOfLift, ContinuousLinearEquiv.symm_trans_apply,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv, LinearIsometryEquiv.symm_symm,
    Lp.compEquivOfMapLeSmul_symm_apply, precomp_apply]

/-- The inverse of {name}`precompEquivOfLift` is precomposition with the inverse {lean}`ψ` of
{lean}`φ`: the $`L^2` function of {lean}`(precompEquivOfLift hF hper hφ hc hcF hMF).symm a` is
{lean}`toLpₗᵢ T a ∘ ψ`. -/
theorem toLpₗᵢ_precompEquivOfLift_symm {ψ : AddCircle T → AddCircle T}
    (hψφ : Function.LeftInverse ψ φ) (a : CircleSobolev 0 ℂ) :
    toLpₗᵢ T ((precompEquivOfLift hF hper hφ hc hcF hMF).symm a) =ᵐ[haarAddCircle]
      toLpₗᵢ T a ∘ ψ := by
  have hψ : ψ = (liftHomeomorph hF hper hφ hc hcF).symm :=
    hψφ.eq_rightInverse fun x ↦ by
      simpa only [coe_liftHomeomorph] using (liftHomeomorph hF hper hφ hc hcF).apply_symm_apply x
  subst hψ
  rw [precompEquivOfLift_symm_apply]
  exact toLpₗᵢ_precomp _ _ _ a

/-- The inverse of {name}`precompEquivOfLift` is {name}`precompEquivOfLift` for the inverse map
{lean}`ψ` of the circle, presented by any lift {lean}`G` of {lean}`ψ` with derivative between two
positive constants. -/
theorem precompEquivOfLift_symm_eq {ψ : AddCircle T → AddCircle T} {G G' : ℝ → ℝ} {c' M' : ℝ}
    (hG : ∀ x, HasDerivAt G (G' x) x) (hperG : ∀ x, G (x + T) = G x + T)
    (hψ : ∀ x : ℝ, ψ x = G x) (hc' : 0 < c') (hcG : ∀ x, c' ≤ G' x) (hMG : ∀ x, G' x ≤ M')
    (hψφ : Function.LeftInverse ψ φ) :
    (precompEquivOfLift hF hper hφ hc hcF hMF).symm =
      precompEquivOfLift hG hperG hψ hc' hcG hMG :=
  ContinuousLinearEquiv.ext <| funext fun a ↦ (toLpₗᵢ T).injective (Lp.ext
    ((toLpₗᵢ_precompEquivOfLift_symm hF hper hφ hc hcF hMF hψφ a).trans
      (toLpₗᵢ_precompEquivOfLift hG hperG hψ hc' hcG hMG a).symm))

/-- The norm of precomposition with a circle diffeomorphism whose lift has derivative at least
{lean}`c`: $`\|a \circ \varphi\| \le c^{-1/2} \|a\|`. -/
theorem norm_precompEquivOfLift_le (a : CircleSobolev 0 ℂ) :
    ‖precompEquivOfLift hF hper hφ hc hcF hMF a‖ ≤ (√c)⁻¹ * ‖a‖ := by
  rw [precompEquivOfLift_apply]
  refine (norm_precomp_le _ _ _ a).trans_eq ?_
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hc.le, Real.sqrt_inv]

/-- The norm of the inverse of precomposition with a circle diffeomorphism whose lift has
derivative at most {lean}`M`: $`\|a \circ \varphi^{-1}\| \le M^{1/2} \|a\|`. -/
theorem norm_precompEquivOfLift_symm_le (a : CircleSobolev 0 ℂ) :
    ‖(precompEquivOfLift hF hper hφ hc hcF hMF).symm a‖ ≤ √M * ‖a‖ := by
  rw [precompEquivOfLift_symm_apply]
  refine (norm_precomp_le _ _ _ a).trans_eq ?_
  rw [ENNReal.toReal_ofReal (hc.le.trans ((hcF 0).trans (hMF 0)))]

end Lift

end CircleSobolev

end TauCeti
