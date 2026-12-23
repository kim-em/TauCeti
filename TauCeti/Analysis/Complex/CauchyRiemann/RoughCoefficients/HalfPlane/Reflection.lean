/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HalfPlane.Basic
public import TauCeti.Analysis.Complex.LaplaceReflection
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Interior
import TauCeti.Analysis.Complex.Wirtinger.RealBoundary.Reflection
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.Sobolev.Local.Reflection.Odd
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Sobolev.Local.Reflection
import scripts.DocRoles

set_option doc.verso true

/-!
# Order-zero reflection for rough Cauchy–Riemann equations with a totally real boundary condition

Let $`\Omega \subseteq \mathbb{C}` be an open set invariant under complex conjugation, write
$`z = s + i t`, and let $`V` be a real inner product space with an isometric involution $`R` (for
$`V = \mathbb{C}^n`, coordinatewise conjugation). Let $`\xi` be a weak solution up to the real axis
of $`\partial_s \xi + J \partial_t \xi + S \xi = \eta` on $`\Omega \cap \{0 \le t\}`, in the sense
of {name}`TauCeti.IsWeakCRSolutionHalf`, for a boundary subspace $`\Lambda` containing the fixed
vectors of $`R`. This file reflects the solution and the data across $`\mathbb{R}`, each by the
twisted reflection {name}`TauCeti.twistedReflection` (the map above the axis, a linear image of its
values at the conjugate point below it, and $`0` on the null axis):

* $`\xi(\operatorname{conj}(z)) = R\, \xi(z)` and $`\eta(\operatorname{conj}(z)) = R\, \eta(z)`,
  {name}`TauCeti.twistedReflection` by $`R`,
* $`J(\operatorname{conj}(z)) = -R\, J(z)\, R^{-1}` ({forward}`TauCeti.crReflectionCoeff`), with
  derivative $`DJ(\operatorname{conj}(z))\, h = -R\, DJ(z)(\operatorname{conj}(h))\, R^{-1}`
  ({forward}`TauCeti.crReflectionDeriv`),
* $`S(\operatorname{conj}(z)) = R\, S(z)\, R^{-1}` ({forward}`TauCeti.crReflectionZeroth`).

The file then proves that the reflected solution is a weak solution of the reflected equation on all
of $`\Omega` ({forward}`TauCeti.IsWeakCRSolutionHalf.isWeakCRSolution_crReflection`). The
coefficient reflections only need a continuous linear equivalence $`R` of a normed space; the
isometry and the involution enter in the reflection theorem. The sign in the reflection of $`J` is
forced by $`\partial_t (\xi(\operatorname{conj}(z))) = -(\partial_t \xi)(\operatorname{conj}(z))`.
For $`J = i` and $`R = \operatorname{conj}` the reflected coefficient is $`i` again off the axis
({forward}`TauCeti.crReflectionCoeff_conjLIE_const_I_smul_id_ae_eq`), and the reflection of
$`\xi = z` by $`\operatorname{conj}` is $`z` ({name}`TauCeti.twistedReflection_conjCLE_id`): this is
the setting of McDuff–Salamon, where $`J(s) = i` on $`\mathbb{R}` makes the reflected coefficient
continuous across the axis. The weak identity itself needs no condition on $`J` along $`\mathbb{R}`.

A test function $`\varphi` on $`\Omega` is paired with its reflection
$`\varphi^R(z) = R\, \varphi(\operatorname{conj}(z))`; the sum $`\varphi + \varphi^R` takes values
in the fixed space of $`R` on $`\mathbb{R}`, so it is admissible for the boundary condition, and the
lower half-plane part of the doubled pairing is the upper half-plane pairing with $`\varphi^R`, by
the measure-preserving substitution $`z \mapsto \operatorname{conj}(z)`
({name}`Complex.integral_eq_setIntegral_add_comp_conj`). Pointwise, $`R` applied to the reflected
formal adjoint of $`\varphi` at $`\operatorname{conj}(z)` is the formal adjoint
{name}`TauCeti.crFormalAdjoint` of $`\varphi^R` at $`z`. Integrability on the doubled domain comes
from the Hölder condition $`1/p + 1/q \le 1` for coefficients $`J, DJ, S \in L^p_{\mathrm{loc}}` up
to the boundary.

Combined with the interior regularity theorem {name}`TauCeti.IsWeakCRSolution.memWkpLoc_one_of_le`,
this gives $`W^{1,r}` regularity up to the boundary
({forward}`TauCeti.IsWeakCRSolutionHalf.memWkpLoc_one`), once the reflected coefficients are Sobolev
coefficients on $`\Omega`. For the constant structure $`J = i` on $`V = \mathbb{C}` this holds
outright ({forward}`TauCeti.IsWeakCRSolutionHalf.memWkpLoc_one_of_I`). For a continuous $`J` with
weak derivative up to the boundary it holds when $`J(s)` anticommutes with $`R` on $`\mathbb{R}`,
the boundary condition $`J(s) = i` for $`R = \operatorname{conj}`
({forward}`TauCeti.isSobolevCRCoefficients_crReflection`): then $`J` agrees on the axis with its
image $`-R J R^{-1}` under the reflection, so its reflection is weakly differentiable across the
axis ({name}`TauCeti.HasWeakFDerivOn.twistedReflection`).

## Main results

* {forward}`TauCeti.IsWeakCRSolutionHalf.isWeakCRSolution_crReflection`: the reflected solution is a
  weak solution of the reflected equation on the doubled domain.
* {forward}`TauCeti.IsWeakCRSolutionHalf.memWkpLoc_one`: if the reflected coefficients are Sobolev
  coefficients with $`J^2 = -1` and $`p > 2`, and $`\eta \in L^r_{\mathrm{loc}}` up to the boundary
  with $`1 < r \le p`, then $`\xi \in W^{1,r}_{\mathrm{loc}}(\Omega \cap \{0 \le t\})`.
* {forward}`TauCeti.isSobolevCRCoefficients_crReflection`: the reflected coefficients are Sobolev
  coefficients when $`J` is continuous with weak derivative $`DJ` up to the axis and anticommutes
  with $`R` on the axis, and $`DJ`, $`S` are locally $`L^p` up to the axis.
* {forward}`TauCeti.IsWeakCRSolutionHalf.memWkpLoc_one_of_hasWeakFDerivOn`: $`W^{1,r}` regularity up
  to the axis under these hypotheses on the half-plane coefficients.
* {forward}`TauCeti.IsWeakCRSolutionHalf.memWkpLoc_one_of_I`: the case $`V = \mathbb{C}`, $`J = i`,
  $`S = 0`, real boundary values.
* {forward}`TauCeti.MemLpLoc.of_twistedReflection`: local $`L^p` bounds pass back from twisted
  reflections; the forward direction is {name}`TauCeti.MemLpLoc.twistedReflection`.
* {forward}`TauCeti.eLpNorm_twistedReflection_le`: on a conjugation-invariant set, the twisted
  reflection by a map $`L` with $`\|L v\| \le \|v\|` at most doubles the $`L^p` norm up to the axis,
  for $`1 \le p`; the measurability is {name}`MeasureTheory.AEStronglyMeasurable.twistedReflection`.
* {forward}`TauCeti.eLpNorm_crReflectionCoeff_le`, {forward}`TauCeti.eLpNorm_crReflectionDeriv_le`,
  {forward}`TauCeti.eLpNorm_crReflectionZeroth_le`: for an isometry $`R`, the reflected coefficients
  have at most twice the $`L^p` norms of the coefficients up to the axis.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.4, equation (B.4.3) and Lemma B.4.6.
-/

public noncomputable section

open MeasureTheory TopologicalSpace Complex Set Filter
open scoped InnerProductSpace ContDiff Distributions ENNReal ComplexConjugate

namespace TauCeti

/-! ### Reflected coefficients -/

section Coefficients

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {R : W ≃L[ℝ] W}
  {J S : ℂ → W →L[ℝ] W} {DJ : ℂ → ℂ →L[ℝ] W →L[ℝ] W}

/-- The *reflection of the leading coefficient* across the real axis by {lean}`R`: the twisted
reflection ({name}`TauCeti.twistedReflection`) of {lean}`J` by $`M \mapsto -R M R^{-1}`, so
{lean}`J` above the axis and $`-R\, J(\operatorname{conj}(z))\, R^{-1}` below it. Then
$`\partial_s + J' \partial_t`, for this reflected coefficient $`J'`, maps fields reflected by
{lean}`R` to fields reflected by {lean}`R`. -/
def crReflectionCoeff (R : W ≃L[ℝ] W) (J : ℂ → W →L[ℝ] W) : ℂ → W →L[ℝ] W :=
  twistedReflection (-(R.conjContinuousAlgEquiv.toContinuousLinearEquiv :
    (W →L[ℝ] W) →L[ℝ] W →L[ℝ] W)) J

/-- The *reflection of the derivative of the leading coefficient*: the twisted reflection of
{lean}`DJ` by $`D \mapsto (h \mapsto -R\, D(\operatorname{conj}(h))\, R^{-1})`, the derivative of
{name}`TauCeti.crReflectionCoeff` applied to {lean}`R` and $`J` below the axis when {lean}`DJ` is
that of $`J`. -/
def crReflectionDeriv (R : W ≃L[ℝ] W) (DJ : ℂ → ℂ →L[ℝ] W →L[ℝ] W) :
    ℂ → ℂ →L[ℝ] W →L[ℝ] W :=
  twistedReflection (-((ContinuousLinearMap.compL ℝ ℂ (W →L[ℝ] W) (W →L[ℝ] W)
    (R.conjContinuousAlgEquiv.toContinuousLinearEquiv : (W →L[ℝ] W) →L[ℝ] W →L[ℝ] W)).comp
      ((ContinuousLinearMap.compL ℝ ℂ ℂ (W →L[ℝ] W)).flip (conjCLE : ℂ →L[ℝ] ℂ)))) DJ

/-- The *reflection of the zeroth-order coefficient*: the twisted reflection of {lean}`S` by
$`M \mapsto R M R^{-1}`. -/
def crReflectionZeroth (R : W ≃L[ℝ] W) (S : ℂ → W →L[ℝ] W) : ℂ → W →L[ℝ] W :=
  twistedReflection (R.conjContinuousAlgEquiv.toContinuousLinearEquiv :
    (W →L[ℝ] W) →L[ℝ] W →L[ℝ] W) S

/-- {name}`TauCeti.crReflectionCoeff` as a twisted reflection. -/
theorem crReflectionCoeff_def (R : W ≃L[ℝ] W) (J : ℂ → W →L[ℝ] W) :
    crReflectionCoeff R J = twistedReflection (-(R.conjContinuousAlgEquiv.toContinuousLinearEquiv :
      (W →L[ℝ] W) →L[ℝ] W →L[ℝ] W)) J :=
  (rfl)

/-- {name}`TauCeti.crReflectionDeriv` as a twisted reflection. -/
theorem crReflectionDeriv_def (R : W ≃L[ℝ] W) (DJ : ℂ → ℂ →L[ℝ] W →L[ℝ] W) :
    crReflectionDeriv R DJ = twistedReflection (-((ContinuousLinearMap.compL ℝ ℂ (W →L[ℝ] W)
      (W →L[ℝ] W) (R.conjContinuousAlgEquiv.toContinuousLinearEquiv :
        (W →L[ℝ] W) →L[ℝ] W →L[ℝ] W)).comp
        ((ContinuousLinearMap.compL ℝ ℂ ℂ (W →L[ℝ] W)).flip (conjCLE : ℂ →L[ℝ] ℂ)))) DJ :=
  (rfl)

/-- {name}`TauCeti.crReflectionZeroth` as a twisted reflection. -/
theorem crReflectionZeroth_def (R : W ≃L[ℝ] W) (S : ℂ → W →L[ℝ] W) :
    crReflectionZeroth R S = twistedReflection (R.conjContinuousAlgEquiv.toContinuousLinearEquiv :
      (W →L[ℝ] W) →L[ℝ] W →L[ℝ] W) S :=
  (rfl)

variable {z : ℂ}

@[simp]
theorem crReflectionCoeff_of_im_eq_zero (hz : z.im = 0) : crReflectionCoeff R J z = 0 := by
  rw [crReflectionCoeff_def, twistedReflection_of_im_eq_zero hz]

@[simp]
theorem crReflectionDeriv_of_im_eq_zero (hz : z.im = 0) : crReflectionDeriv R DJ z = 0 := by
  rw [crReflectionDeriv_def, twistedReflection_of_im_eq_zero hz]

@[simp]
theorem crReflectionZeroth_of_im_eq_zero (hz : z.im = 0) : crReflectionZeroth R S z = 0 := by
  rw [crReflectionZeroth_def, twistedReflection_of_im_eq_zero hz]

@[simp]
theorem crReflectionCoeff_of_im_pos (hz : 0 < z.im) : crReflectionCoeff R J z = J z :=
  twistedReflection_of_im_pos hz

@[simp]
theorem crReflectionCoeff_apply_of_im_neg (hz : z.im < 0) (v : W) :
    crReflectionCoeff R J z v = -R (J (conj z) (R.symm v)) := by
  simp [crReflectionCoeff, twistedReflection_of_im_neg hz]

@[simp]
theorem crReflectionDeriv_of_im_pos (hz : 0 < z.im) : crReflectionDeriv R DJ z = DJ z :=
  twistedReflection_of_im_pos hz

@[simp]
theorem crReflectionDeriv_apply_of_im_neg (hz : z.im < 0) (h : ℂ) (v : W) :
    crReflectionDeriv R DJ z h v = -R (DJ (conj z) (conj h) (R.symm v)) := by
  simp [crReflectionDeriv, twistedReflection_of_im_neg hz]

@[simp]
theorem crReflectionZeroth_of_im_pos (hz : 0 < z.im) : crReflectionZeroth R S z = S z :=
  twistedReflection_of_im_pos hz

@[simp]
theorem crReflectionZeroth_apply_of_im_neg (hz : z.im < 0) (v : W) :
    crReflectionZeroth R S z v = R (S (conj z) (R.symm v)) := by
  simp [crReflectionZeroth, twistedReflection_of_im_neg hz]

/-- Below the axis the reflected coefficient squares to $`-1` where {lean}`J` does at the conjugate
point: $`(R J R^{-1})^2 = R J^2 R^{-1}`. -/
theorem crReflectionCoeff_mul_self_of_im_neg (hz : z.im < 0)
    (hJ : J (conj z) * J (conj z) = -1) :
    crReflectionCoeff R J z * crReflectionCoeff R J z = -1 := by
  ext v
  have h := congrArg (fun M : W →L[ℝ] W => M (R.symm v)) hJ
  simp only [mul_apply_eq_comp, neg_apply, one_apply_eq_self] at h
  simp [crReflectionCoeff_apply_of_im_neg hz, h]

/-- The reflection of the zero derivative field is zero. -/
@[simp]
theorem crReflectionDeriv_zero : crReflectionDeriv R (0 : ℂ → ℂ →L[ℝ] W →L[ℝ] W) = 0 :=
  twistedReflection_zero_right _

/-- The reflection of the zero zeroth-order coefficient is zero. -/
@[simp]
theorem crReflectionZeroth_zero : crReflectionZeroth R (0 : ℂ → W →L[ℝ] W) = 0 :=
  twistedReflection_zero_right _

/-- The reflection of a sum of zeroth-order coefficients is the sum of their reflections. -/
theorem crReflectionZeroth_add (R : W ≃L[ℝ] W) (S M : ℂ → W →L[ℝ] W) :
    crReflectionZeroth R (S + M) = crReflectionZeroth R S + crReflectionZeroth R M := by
  simp only [crReflectionZeroth_def]
  exact twistedReflection_add _ S M

end Coefficients

/-! ### Local $`L^p` bounds on the doubled domain -/

section Integrability

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {f : ℂ → F}

/-- A map whose twisted reflection is locally $`L^p` on {lean}`U` is locally $`L^p` up to the real
axis on {lean}`U`: the two agree off the null real axis. -/
theorem MemLpLoc.of_twistedReflection {U : Set ℂ} {L : F →L[ℝ] F}
    (hf : MemLpLoc p U (TauCeti.twistedReflection L f)) :
    MemLpLoc p (U ∩ {z | 0 ≤ z.im}) f :=
  (hf.mono_set inter_subset_left).congr_ae
    (ae_restrict_of_ae_restrict_of_subset inter_subset_right (twistedReflection_ae_eq_restrict L f))

/-- *The $`L^p` bound for twisted reflections.* On a conjugation-invariant set {lean}`U`, the
twisted reflection by a map {lean}`L` with $`\|L v\| \le \|v\|` at most doubles the $`L^p` norm up
to the real axis, for $`1 \le p`. -/
theorem eLpNorm_twistedReflection_le {U : Set ℂ} (hU : MapsTo (starRingEnd ℂ) U U)
    {L : F →L[ℝ] F} (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (hp : 1 ≤ p) (f : ℂ → F) :
    eLpNorm (TauCeti.twistedReflection L f) p (volume.restrict U) ≤
      2 * eLpNorm f p (volume.restrict (U ∩ {z | 0 ≤ z.im})) := by
  -- The order-one reflection weight is `1` and its node is `-1`, so the bound is `1 + 1`.
  have hb : higherReflectionBound 1 p = 2 := by
    norm_num [higherReflectionBound_eq, higherReflectionCoeff_one, higherReflectionNode_eq]
  by_cases hf : AEStronglyMeasurable f (volume.restrict (U ∩ {z | 0 ≤ z.im}))
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hf]
  have h := eLpNorm_planarReflection_le hp
    (imDilation_higherReflectionNode_fin_one_mem fun z hz _ => hU hz)
    (higherReflectionCoeff 1) f
  rw [planarReflectionBound_higherReflectionCoeff, hb] at h
  -- Off the null axis the twisted reflection is pointwise dominated by the order-one reflection.
  refine (eLpNorm_mono_ae (hf.twistedReflection (fun z hz => hU hz) L) ?_).trans h
  filter_upwards [ae_restrict_of_ae Complex.ae_im_ne_zero] with z hz
  rcases lt_or_gt_of_ne hz with hz | hz
  · simpa [hz, imDilation_higherReflectionNode_fin_one, higherReflectionCoeff_one] using
      hL (f (conj z))
  · simp [hz, hz.le]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {R : W ≃L[ℝ] W}
  {J S : ℂ → W →L[ℝ] W} {DJ : ℂ → ℂ →L[ℝ] W →L[ℝ] W} {U : Set ℂ}

/-- Local $`L^p` bounds pass between {lean}`J` up to the axis and its reflection on the doubled
domain. -/
theorem memLpLoc_crReflectionCoeff_iff (hU : MapsTo (starRingEnd ℂ) U U) :
    MemLpLoc p U (crReflectionCoeff R J) ↔ MemLpLoc p (U ∩ {z | 0 ≤ z.im}) J := by
  rw [crReflectionCoeff_def]
  exact ⟨MemLpLoc.of_twistedReflection, fun h => h.twistedReflection hU _⟩

/-- Local $`L^p` bounds pass between {lean}`DJ` up to the axis and its reflection on the doubled
domain. -/
theorem memLpLoc_crReflectionDeriv_iff (hU : MapsTo (starRingEnd ℂ) U U) :
    MemLpLoc p U (crReflectionDeriv R DJ) ↔ MemLpLoc p (U ∩ {z | 0 ≤ z.im}) DJ := by
  rw [crReflectionDeriv_def]
  exact ⟨MemLpLoc.of_twistedReflection, fun h => h.twistedReflection hU _⟩

/-- Local $`L^p` bounds pass between {lean}`S` up to the axis and its reflection on the doubled
domain. -/
theorem memLpLoc_crReflectionZeroth_iff (hU : MapsTo (starRingEnd ℂ) U U) :
    MemLpLoc p U (crReflectionZeroth R S) ↔ MemLpLoc p (U ∩ {z | 0 ≤ z.im}) S := by
  rw [crReflectionZeroth_def]
  exact ⟨MemLpLoc.of_twistedReflection, fun h => h.twistedReflection hU _⟩

end Integrability

/-! ### Sobolev coefficients on the doubled domain -/

section SobolevCoefficients

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Ω : Opens ℂ} {p : ℝ≥0∞}
  {R : V ≃L[ℝ] V} {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V}

/-- *The reflected coefficients are Sobolev coefficients.* Let {lean}`Ω` be invariant under
conjugation and $`1 \le p`. Let {lean}`J` be continuous on $`\Omega \cap \{0 \le t\}` with weak
derivative {lean}`DJ` on the open upper part, and suppose $`J(s)` anticommutes with {lean}`R` for
$`s \in \Omega \cap \mathbb{R}` (for $`R = \operatorname{conj}` on $`\mathbb{C}^n`, this holds for
$`J(s) = i`). If {lean}`DJ` and {lean}`S` are locally $`L^p` up to the real axis, then the reflected
coefficients are Sobolev coefficients on all of {lean}`Ω`.

The boundary condition says that {lean}`J` agrees on the axis with its image $`-R J R^{-1}` under
the reflection, which is what makes the reflected {lean}`J` weakly differentiable across the axis
({name}`TauCeti.HasWeakFDerivOn.twistedReflection`). -/
theorem isSobolevCRCoefficients_crReflection (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hp : 1 ≤ p)
    (hJW : HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) J DJ)
    (hJc : ContinuousOn J ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJR : ∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (J x v) = -J x (R v))
    (hDJ : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) DJ)
    (hS : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) S) :
    IsSobolevCRCoefficients p Ω (crReflectionCoeff R J) (crReflectionDeriv R DJ)
      (crReflectionZeroth R S) := by
  have h := hJW.twistedReflection (fun z hz _ => hΩ hz)
    (-(R.conjContinuousAlgEquiv.toContinuousLinearEquiv : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V)) hJc
    (fun x hx => by ext v; simp [hJR x hx]) (hDJ.mono_exponent hp)
  refine ⟨?_, (memLpLoc_crReflectionCoeff_iff hΩ).2 hJc.memLpLoc,
    (memLpLoc_crReflectionDeriv_iff hΩ).2 hDJ, (memLpLoc_crReflectionZeroth_iff hΩ).2 hS⟩
  rw [crReflectionCoeff_def, crReflectionDeriv_def]
  rwa [map_neg, ContinuousLinearMap.neg_comp] at h

end SobolevCoefficients

/-! ### Norm bounds for the reflected coefficients -/

section NormBounds

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {R : W ≃ₗᵢ[ℝ] W}
  {U : Set ℂ} {p : ℝ≥0∞}

/-- *The $`L^p` bound for the reflected zeroth-order coefficient.* On a conjugation-invariant set
{lean}`U`, for $`1 \le p` and an isometry {lean}`R`, the reflection of {lean}`S` has at most twice
the $`L^p` norm of {lean}`S` up to the real axis. -/
theorem eLpNorm_crReflectionZeroth_le (hU : MapsTo (starRingEnd ℂ) U U) (hp : 1 ≤ p)
    (S : ℂ → W →L[ℝ] W) :
    eLpNorm (crReflectionZeroth R.toContinuousLinearEquiv S) p (volume.restrict U) ≤
      2 * eLpNorm S p (volume.restrict (U ∩ {z | 0 ≤ z.im})) := by
  rw [crReflectionZeroth_def]
  exact eLpNorm_twistedReflection_le hU (fun M => by simp) hp S

/-- *The $`L^p` bound for the reflected leading coefficient.* On a conjugation-invariant set
{lean}`U`, for $`1 \le p` and an isometry {lean}`R`, the reflection of {lean}`J` has at most twice
the $`L^p` norm of {lean}`J` up to the real axis. -/
theorem eLpNorm_crReflectionCoeff_le (hU : MapsTo (starRingEnd ℂ) U U) (hp : 1 ≤ p)
    (J : ℂ → W →L[ℝ] W) :
    eLpNorm (crReflectionCoeff R.toContinuousLinearEquiv J) p (volume.restrict U) ≤
      2 * eLpNorm J p (volume.restrict (U ∩ {z | 0 ≤ z.im})) := by
  rw [crReflectionCoeff_def]
  exact eLpNorm_twistedReflection_le hU (fun M => by simp) hp J

/-- *The $`L^p` bound for the reflected derivative.* On a conjugation-invariant set {lean}`U`, for
$`1 \le p` and an isometry {lean}`R`, the reflection of {lean}`DJ` has at most twice the $`L^p` norm
of {lean}`DJ` up to the real axis. -/
theorem eLpNorm_crReflectionDeriv_le (hU : MapsTo (starRingEnd ℂ) U U) (hp : 1 ≤ p)
    (DJ : ℂ → ℂ →L[ℝ] W →L[ℝ] W) :
    eLpNorm (crReflectionDeriv R.toContinuousLinearEquiv DJ) p (volume.restrict U) ≤
      2 * eLpNorm DJ p (volume.restrict (U ∩ {z | 0 ≤ z.im})) := by
  rw [crReflectionDeriv_def]
  refine eLpNorm_twistedReflection_le hU (fun D => ?_) hp DJ
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun h => ?_
  simpa using D.le_opNorm (conj h)

end NormBounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Ω : Opens ℂ} {Λ : Submodule ℝ V} {p q r : ℝ≥0∞} {R : V ≃ₗᵢ[ℝ] V}
  {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ η : ℂ → V}

variable [CompleteSpace V]

/-- *The reflected coefficient squares to $`-1`.* If $`J^2 = -1` almost everywhere on
$`\Omega \cap \{0 \le t\}` for a conjugation-invariant {lean}`Ω`, then the reflected coefficient
squares to $`-1` almost everywhere on {lean}`Ω`: below the axis it squares to $`R J^2 R^{-1} = -1`.
-/
theorem ae_crReflectionCoeff_mul_self {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R : W ≃L[ℝ] W} {J : ℂ → W →L[ℝ] W} (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1) :
    ∀ᵐ z ∂volume.restrict Ω, crReflectionCoeff R J z * crReflectionCoeff R J z = -1 := by
  have hJ2' : ∀ᵐ z ∂volume, z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} → J z * J z = -1 :=
    (ae_restrict_iff' (Ω.isOpen.measurableSet.inter
      (measurableSet_le measurable_const measurable_im))).1 hJ2
  have hJ2c := conjLIE.measurePreserving.quasiMeasurePreserving.ae hJ2'
  refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
  filter_upwards [hJ2', hJ2c, Complex.ae_im_ne_zero]
    with z hz hzc hz0 hzΩ
  rcases lt_or_gt_of_ne hz0 with h0 | h0
  · have hJz := hzc ⟨hΩ hzΩ, by simpa using h0.le⟩
    simp only [conjLIE_apply] at hJz
    exact crReflectionCoeff_mul_self_of_im_neg h0 hJz
  · rw [crReflectionCoeff_of_im_pos h0]
    exact hz ⟨hzΩ, h0.le⟩

/-! ### The reflection theorem -/

section Reflection

variable (hR : Function.Involutive R)
include hR

/-- The test function $`z \mapsto R\, \varphi(\operatorname{conj}(z))` on a conjugation-invariant
open set. -/
private def reflectTest (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (φ : 𝓓(Ω, V)) : 𝓓(Ω, V) :=
  TestFunction.postcompCLM (R.toContinuousLinearEquiv : V →L[ℝ] V) (TestFunction.compConj hΩ φ)

omit [CompleteSpace V] hR in
private theorem reflectTest_apply (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (φ : 𝓓(Ω, V)) (z : ℂ) :
    (reflectTest (R := R) hΩ φ : ℂ → V) z = R ((φ : ℂ → V) (conj z)) := by
  simp [reflectTest]

omit [CompleteSpace V] hR in
private theorem fderiv_reflectTest (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (φ : 𝓓(Ω, V)) (z v : ℂ) :
    fderiv ℝ (reflectTest (R := R) hΩ φ : ℂ → V) z v =
      R (fderiv ℝ (φ : ℂ → V) (conj z) (conj v)) := by
  have hφ := (TestFunction.compConj hΩ φ).contDiff.differentiable (by simp) z
  have h : (reflectTest (R := R) hΩ φ : ℂ → V) =
      (R.toContinuousLinearEquiv : V →L[ℝ] V) ∘ (TestFunction.compConj hΩ φ : ℂ → V) := by
    simp [reflectTest]
  rw [h, fderiv_comp z (ContinuousLinearMap.differentiableAt _) hφ, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, TestFunction.fderiv_compConj_apply]
  simp

/-- *The pointwise reflection identity.* At a point {lean}`z` of the open upper half-plane, the
doubled pairing at {lean}`z` and at {lean}`conj z` adds up to the pairing of the formal adjoint of
$`\varphi + R\, \varphi(\operatorname{conj}(\cdot))` with {lean}`ξ` at {lean}`z`. -/
private theorem inner_crFormalAdjoint_crReflection_add (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (φ : 𝓓(Ω, V)) {z : ℂ} (hz : 0 < z.im) :
    ⟪crFormalAdjoint (crReflectionCoeff R.toContinuousLinearEquiv J)
        (crReflectionDeriv R.toContinuousLinearEquiv DJ)
        (crReflectionZeroth R.toContinuousLinearEquiv S) φ z,
        twistedReflection (R : V →L[ℝ] V) ξ z⟫_ℝ +
      ⟪crFormalAdjoint (crReflectionCoeff R.toContinuousLinearEquiv J)
        (crReflectionDeriv R.toContinuousLinearEquiv DJ)
        (crReflectionZeroth R.toContinuousLinearEquiv S) φ (conj z),
        twistedReflection (R : V →L[ℝ] V) ξ (conj z)⟫_ℝ =
      ⟪crFormalAdjoint J DJ S (φ + reflectTest (R := R) hΩ φ : 𝓓(Ω, V)) z, ξ z⟫_ℝ := by
  have hz' : (conj z).im < 0 := by simpa using hz
  have hd (v : ℂ) : fderiv ℝ ((φ + reflectTest (R := R) hΩ φ : 𝓓(Ω, V)) : ℂ → V) z v =
      fderiv ℝ (φ : ℂ → V) z v + R (fderiv ℝ (φ : ℂ → V) (conj z) (conj v)) := by
    rw [FunLike.coe_add, fderiv_add (φ.contDiff.differentiable (by simp) z)
      ((reflectTest hΩ φ).contDiff.differentiable (by simp) z),
      add_apply, fderiv_reflectTest]
  rw [inner_crFormalAdjoint, inner_crFormalAdjoint, inner_crFormalAdjoint, hd, hd]
  -- Evaluate every reflection: the goal becomes a linear identity between inner products of
  -- `φ`, its derivatives at `z` and `conj z`, their images under `R`, and `ξ z`, `J z (ξ z)`,
  -- `DJ z I (ξ z)`, `S z (ξ z)`, in which `R` sits on either side of `⟪·, ·⟫`.
  simp only [twistedReflection_of_im_pos hz, crReflectionCoeff_of_im_pos hz,
    crReflectionDeriv_of_im_pos hz, crReflectionZeroth_of_im_pos hz,
    twistedReflection_of_im_neg hz', RingHomCompTriple.comp_apply, RingHom.id_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    crReflectionCoeff_apply_of_im_neg hz', LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    R.symm_apply_eq.2 (hR _).symm, inner_neg_right, sub_neg_eq_add,
    crReflectionDeriv_apply_of_im_neg hz', conj_I, map_neg, neg_apply, neg_neg,
    crReflectionZeroth_apply_of_im_neg hz', map_one, inner_add_left, neg_add_rev, inner_neg_left,
    add_apply, reflectTest_apply]
  -- Move every `R` to the left slot (`R` is self-adjoint); then both sides agree term by term.
  simp only [← LinearIsometryEquiv.inner_map_left_eq_of_involutive hR, hR _]
  ring

/-- *Order-zero reflection for rough Cauchy–Riemann equations.* Let {lean}`Ω` be invariant under
conjugation, {lean}`R` an isometric involution of {lean}`V` whose fixed vectors lie in the boundary
subspace {lean}`Λ`, and {lean}`J`, {lean}`DJ`, {lean}`S` locally $`L^p` up to the real axis with
$`1/p + 1/q \le 1`. If {lean}`ξ` is a weak solution up to the real axis of
$`\partial_s \xi + J \partial_t \xi + S \xi = \eta` with boundary subspace {lean}`Λ`, then its
twisted reflection {lean}`TauCeti.twistedReflection R ξ` is a weak solution on all of {lean}`Ω` of
the equation with reflected coefficients and right-hand side. -/
theorem IsWeakCRSolutionHalf.isWeakCRSolution_crReflection
    (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΛ : ∀ v, R v = v → v ∈ Λ) (hJ : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J)
    (hDJ : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) DJ)
    (hS : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) S) (hpq : p⁻¹ + q⁻¹ ≤ 1) :
    IsWeakCRSolution q Ω (crReflectionCoeff R.toContinuousLinearEquiv J)
      (crReflectionDeriv R.toContinuousLinearEquiv DJ)
      (crReflectionZeroth R.toContinuousLinearEquiv S)
      (twistedReflection (R : V →L[ℝ] V) ξ) (twistedReflection (R : V →L[ℝ] V) η) := by
  have hH : MeasurableSet {z : ℂ | 0 < z.im} := measurableSet_lt measurable_const measurable_im
  have hξ := h.memLpLoc.twistedReflection hΩ (R : V →L[ℝ] V)
  have hη := locallyIntegrableOn_twistedReflection (fun _ hz => hΩ hz) (R : V →L[ℝ] V)
    h.locallyIntegrableOn
  have hint (φ : 𝓓(Ω, V)) := integrable_inner_crFormalAdjoint_of_memLpLoc
    ((memLpLoc_crReflectionCoeff_iff (R := R.toContinuousLinearEquiv) hΩ).2 hJ)
    ((memLpLoc_crReflectionDeriv_iff (R := R.toContinuousLinearEquiv) hΩ).2 hDJ)
    ((memLpLoc_crReflectionZeroth_iff (R := R.toContinuousLinearEquiv) hΩ).2 hS) hpq hξ φ
  refine isWeakCRSolution_iff.2 ⟨hξ, hη, fun φ => ⟨hint φ, ?_⟩⟩
  -- `φ + R φ(conj ·)` takes values in the fixed space of `R` on the real axis.
  have hψΛ (s : ℝ) : ((φ + reflectTest (R := R) hΩ φ : 𝓓(Ω, V)) : ℂ → V) s ∈ Λ := by
    refine hΛ _ ?_
    simp only [FunLike.coe_add, Pi.add_apply, reflectTest_apply, conj_ofReal, map_add, hR _]
    exact add_comm _ _
  rw [Complex.integral_eq_setIntegral_add_comp_conj (hint φ),
    Complex.integral_eq_setIntegral_add_comp_conj (φ.integrable_inner hη),
    setIntegral_congr_fun hH fun z hz => inner_crFormalAdjoint_crReflection_add hR hΩ φ hz,
    h.setIntegral_inner_crFormalAdjoint _ hψΛ]
  refine setIntegral_congr_fun hH fun z hz => ?_
  have hz0 : 0 < z.im := hz.out
  have hz' : (conj z).im < 0 := by simpa using hz0
  simp [reflectTest_apply, twistedReflection_of_im_pos hz0, twistedReflection_of_im_neg hz',
    inner_add_left, LinearIsometryEquiv.inner_map_left_eq_of_involutive hR]

/-! ### Regularity up to the boundary -/

/-- The twisted reflection of a weak Cauchy–Riemann solution has local $`W^{1,r}` regularity on
the full conjugation-invariant open set when the reflected coefficients satisfy the interior
Sobolev hypotheses. The integrability condition is $`1/p + 1/q < 1`, with finite $`1 < r \le p`. -/
theorem IsWeakCRSolutionHalf.memWkpLoc_twistedReflection [FiniteDimensional ℝ V]
    (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΛ : ∀ v, R v = v → v ∈ Λ)
    (hc : IsSobolevCRCoefficients p Ω (crReflectionCoeff R.toContinuousLinearEquiv J)
      (crReflectionDeriv R.toContinuousLinearEquiv DJ)
      (crReflectionZeroth R.toContinuousLinearEquiv S))
    (hp : 2 < p) (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1)
    (hpq : p⁻¹ + q⁻¹ < 1) (hr : 1 < r) (hr_top : r ≠ ⊤) (hrp : r ≤ p)
    (hη : MemLpLoc r ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) η) :
    MemWkpLoc r Ω 1 (twistedReflection (R : V →L[ℝ] V) ξ) := by
  have hw := h.isWeakCRSolution_crReflection hR hΩ hΛ
    ((memLpLoc_crReflectionCoeff_iff hΩ).1 hc.memLpLoc_coeff)
    ((memLpLoc_crReflectionDeriv_iff hΩ).1 hc.memLpLoc_deriv)
    ((memLpLoc_crReflectionZeroth_iff hΩ).1 hc.memLpLoc_zeroth) hpq.le
  have hJJ := ae_crReflectionCoeff_mul_self (R := R.toContinuousLinearEquiv) hΩ hJ2
  exact hw.memWkpLoc_one_of_le hc hp hJJ hpq hr hr_top hrp (hη.twistedReflection hΩ _)

/-- *$`W^{1,r}` regularity up to the real axis* (McDuff–Salamon, Lemma B.4.6 with a totally real
boundary condition). Let {lean}`Ω` be invariant under conjugation, {lean}`R` an isometric involution
of the finite-dimensional space {lean}`V` whose fixed vectors lie in {lean}`Λ`, and suppose that the
reflected coefficients are Sobolev coefficients on {lean}`Ω` for some $`p > 2`, with $`J^2 = -1`
almost everywhere on $`\Omega \cap \{0 \le t\}`. If $`\xi \in L^q_{\mathrm{loc}}` is a weak solution
up to the real axis with $`1/p + 1/q < 1`, and $`\eta \in L^r_{\mathrm{loc}}` up to the axis with
$`1 < r \le p` finite, then $`\xi \in W^{1,r}_{\mathrm{loc}}(\Omega \cap \{0 \le t\})`. -/
theorem IsWeakCRSolutionHalf.memWkpLoc_one [FiniteDimensional ℝ V]
    (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΛ : ∀ v, R v = v → v ∈ Λ)
    (hc : IsSobolevCRCoefficients p Ω (crReflectionCoeff R.toContinuousLinearEquiv J)
      (crReflectionDeriv R.toContinuousLinearEquiv DJ)
      (crReflectionZeroth R.toContinuousLinearEquiv S))
    (hp : 2 < p) (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1)
    (hpq : p⁻¹ + q⁻¹ < 1) (hr : 1 < r) (hr_top : r ≠ ⊤) (hrp : r ≤ p)
    (hη : MemLpLoc r ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) η) :
    MemWkpLoc r ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 ξ := by
  exact ((h.memWkpLoc_twistedReflection hR hΩ hΛ hc hp hJ2 hpq hr hr_top hrp hη).mono
    (inter_subset_left : (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} ⊆ Ω)).congr_ae
    (ae_restrict_of_ae_restrict_of_subset inter_subset_right (twistedReflection_ae_eq_restrict _ ξ))

/-- *$`W^{1,r}` regularity up to the real axis for Sobolev coefficients* (McDuff–Salamon, Lemma
B.4.6). Let {lean}`Ω` be invariant under conjugation, {lean}`R` an isometric involution of the
finite-dimensional space {lean}`V` whose fixed vectors lie in {lean}`Λ`, and $`p > 2`. Let {lean}`J`
be continuous on $`\Omega \cap \{0 \le t\}`, with $`J^2 = -1` almost everywhere there, with weak
derivative {lean}`DJ` on the open upper part, and anticommuting with {lean}`R` on
$`\Omega \cap \mathbb{R}`, and let {lean}`DJ`, {lean}`S` be locally $`L^p` up to the axis. If
$`\xi \in L^q_{\mathrm{loc}}` is a weak solution up to the real axis with $`1/p + 1/q < 1`, and
$`\eta \in L^r_{\mathrm{loc}}` up to the axis with $`1 < r \le p` finite, then
$`\xi \in W^{1,r}_{\mathrm{loc}}(\Omega \cap \{0 \le t\})`. -/
theorem IsWeakCRSolutionHalf.memWkpLoc_one_of_hasWeakFDerivOn [FiniteDimensional ℝ V]
    (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΛ : ∀ v, R v = v → v ∈ Λ)
    (hJW : HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) J DJ)
    (hJc : ContinuousOn J ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJR : ∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (J x v) = -J x (R v))
    (hDJ : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) DJ)
    (hS : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) S)
    (hp : 2 < p) (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1)
    (hpq : p⁻¹ + q⁻¹ < 1) (hr : 1 < r) (hr_top : r ≠ ⊤) (hrp : r ≤ p)
    (hη : MemLpLoc r ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) η) :
    MemWkpLoc r ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 ξ :=
  h.memWkpLoc_one hR hΩ hΛ
    (isSobolevCRCoefficients_crReflection hΩ (one_le_two.trans hp.le) hJW hJc hJR hDJ hS)
    hp hJ2 hpq hr hr_top hrp hη

end Reflection

/-! ### The constant structure $`J = i` with real boundary values -/

/-- For $`J = i` and $`R = \operatorname{conj}` on $`V = \mathbb{C}`, the reflected coefficient is
$`i` again, off the null real axis. The twisted reflection of $`z` by
{name (full := Filter.Tendsto.conj)}`conj` is $`z` off the axis
({name}`TauCeti.twistedReflection_conjCLE_id`). -/
theorem crReflectionCoeff_conjLIE_const_I_smul_id_ae_eq :
    crReflectionCoeff conjLIE.toContinuousLinearEquiv (fun _ => I • ContinuousLinearMap.id ℝ ℂ)
      =ᵐ[volume] fun _ => I • ContinuousLinearMap.id ℝ ℂ := by
  filter_upwards [Complex.ae_im_ne_zero] with z hz
  rcases lt_or_gt_of_ne hz with hz | hz
  · ext v
    simp [crReflectionCoeff_apply_of_im_neg hz]
  · exact crReflectionCoeff_of_im_pos hz

/-- *$`W^{1,r}` regularity up to the real axis for $`J = i`.* On a conjugation-invariant open set, a
locally $`L^q` weak solution up to the real axis of $`\partial_s \xi + i \partial_t \xi = \eta` with
real boundary values, for $`1 < q` and $`\eta \in L^r_{\mathrm{loc}}` up to the axis with
$`1 < r < \infty`, lies in $`W^{1,r}_{\mathrm{loc}}(\Omega \cap \{0 \le t\})`. -/
theorem IsWeakCRSolutionHalf.memWkpLoc_one_of_I {ξ η : ℂ → ℂ}
    (h : IsWeakCRSolutionHalf q Ω (Submodule.span ℝ {(1 : ℂ)})
      (fun _ => I • ContinuousLinearMap.id ℝ ℂ) 0 0 ξ η)
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hq : 1 < q) (hr : 1 < r) (hr_top : r ≠ ⊤)
    (hη : MemLpLoc r ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) η) :
    MemWkpLoc r ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 ξ := by
  have hR : Function.Involutive conjLIE := fun v => by simp
  have hΛ (v : ℂ) (hv : conjLIE v = v) : v ∈ Submodule.span ℝ {(1 : ℂ)} :=
    Submodule.mem_span_singleton.2 ⟨v.re, by
      simpa [Complex.real_smul] using Complex.conj_eq_iff_re.1 (by simpa using hv)⟩
  have hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}),
      (fun _ => I • ContinuousLinearMap.id ℝ ℂ) z * (fun _ => I • ContinuousLinearMap.id ℝ ℂ) z =
        (-1 : ℂ →L[ℝ] ℂ) := .of_forall fun _ => by
    ext v
    simp [← mul_assoc]
  have hpq : (⊤ : ℝ≥0∞)⁻¹ + q⁻¹ < 1 := by simpa [ENNReal.inv_lt_one] using hq
  -- The coefficients are constant, so the exponent `p = ∞` applies.
  exact h.memWkpLoc_one_of_hasWeakFDerivOn hR hΩ hΛ
    (hasWeakFDerivOn_iff.2 fun v => by simpa using hasWeakLineDerivOn_const _) continuousOn_const
    (fun x _ v => by simp) memLpLoc_zero memLpLoc_zero (by simp) hJ2 hpq hr hr_top le_top hη

end TauCeti
