/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HalfPlane.Reflection
import TauCeti.Analysis.Complex.CauchyRiemann.NormalDerivative
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Interior
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.PartialDerivative
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Complex.Wirtinger.RealBoundary.Reflection
import TauCeti.Analysis.Sobolev.Local.Multiplication.HalfDisc.Higher
import TauCeti.Analysis.Sobolev.Local.Reflection.Tangential
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Higher-order regularity up to the real axis for rough Cauchy–Riemann equations

Let $`\Omega \subseteq \mathbb{C}` be an open set invariant under complex conjugation, write
$`z = s + i t` and $`H = \Omega \cap \{0 \le t\}`, and let $`V` be a finite-dimensional real inner
product space with a continuous linear automorphism $`R` (for $`V = \mathbb{C}^n` with real boundary
values, coordinatewise conjugation). Consider a weak solution $`\xi` up to the real axis of

$`\partial_s \xi + J \partial_t \xi + S \xi = \eta`

with $`J^2 = -1`, $`p > 2`, $`1/p + 1/q < 1` and $`q \le p`. The order-zero reflection
{name}`TauCeti.IsWeakCRSolutionHalf.isWeakCRSolution_crReflection` turns it into a weak solution on
all of $`\Omega` of the reflected equation, for the coefficients
$`\operatorname{crReflectionCoeff}(R, J)`, $`\operatorname{crReflectionDeriv}(R, DJ)` and
$`\operatorname{crReflectionZeroth}(R, S)`, and the twisted reflections
{name}`TauCeti.twistedReflection` (with respect to $`R`) of $`\xi` and $`\eta`. Assume that the
reflected coefficients are Sobolev coefficients on $`\Omega`, the hypothesis of
{name}`TauCeti.IsWeakCRSolutionHalf.memWkpLoc_one`. This file proves that $`\xi` gains one
derivative over $`\eta` at every order up to the axis: if $`J, S \in W^{k,p}_{\mathrm{loc}}(H)` and
$`\eta \in W^{k,q}_{\mathrm{loc}}(H)`, then $`\xi \in W^{k+1,q}_{\mathrm{loc}}(H)`
({forward}`TauCeti.IsWeakCRSolutionHalf.memWkpLoc_succ`). This is the weak regularity statement of
McDuff–Salamon, Proposition B.4.9, with a totally real boundary condition and a zeroth-order term.

The reflected coefficient $`\operatorname{crReflectionCoeff}(R, J)` is in general only of class
$`W^{1,p}` across the axis, whatever the regularity of $`J` up to the axis, so the interior theorem
{name (scope := "TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HigherOrder.Basic")}`TauCeti.IsWeakCRSolution.memWkpLoc_succ`
does not apply to the doubled equation beyond $`k = 0`. The induction instead runs through the
tangential derivative $`\partial_s`:

* _Tangential step_ ({forward}`TauCeti.IsWeakCRSolution.crReflection_partial_one`). Reflection
  commutes with $`\partial_s`, and tangential weak derivatives glue across the axis with no boundary
  condition ({name}`TauCeti.HasWeakLineDerivOn.twistedReflection_one`). So the case $`e = 1` of the
  differentiated equation {name}`TauCeti.IsSobolevCRCoefficients.isWeakCRSolution_partial` on the
  doubled domain says that the reflection of $`\partial_s \xi` solves the reflected form of
  $`\partial_s (\partial_s \xi) + J \partial_t (\partial_s \xi) + (S + (\partial_s J) J) \partial_s \xi = \partial_s \eta - (\partial_s J) J (S \xi - \eta) - (\partial_s S) \xi`.
  The term $`(\partial_s J) \partial_t \xi` of the differentiated equation has been rewritten with
  $`\partial_t \xi = J (\partial_s \xi + S \xi - \eta)`, and its part
  $`(\partial_s J) J \partial_s \xi` moved into the zeroth-order coefficient, so that the right side
  is in $`W^{k,q}_{\mathrm{loc}}` as soon as $`\xi \in W^{k+1,q}_{\mathrm{loc}}`, also at $`k = 0`.
  The equation is again of the reflected kind, with the same $`J`.
* _Normal derivative_ ({forward}`TauCeti.memWkpLoc_succ_of_ae_cauchyRiemann_halfPlane`). Once
  $`\partial_s \xi \in W^{k+1,q}_{\mathrm{loc}}(H)`, the equation gives
  $`\partial_t \xi = J (\partial_s \xi + S \xi - \eta)`, using $`J^{-1} = -J`, which is in
  $`W^{k+1,q}_{\mathrm{loc}}(H)` by the half-disc products
  {name}`TauCeti.MemWkpLoc.clm_apply_succ_halfPlane`.

## Main results

* {forward}`TauCeti.IsWeakCRSolution.crReflection_partial_one`: the tangential derivative of a
  reflected solution is a reflected solution.
* {forward}`TauCeti.memWkpLoc_succ_of_ae_cauchyRiemann_halfPlane`: recovery of the normal
  derivative.
* {forward}`TauCeti.ae_cauchyRiemann_of_crReflection`,
  {forward}`TauCeti.hasWeakFDerivOn_of_crReflectionCoeff` and
  {forward}`TauCeti.memWkpLoc_one_twistedReflection`: the equation, the derivative of $`J` and
  order-one regularity, read off a reflected solution.
* {forward}`TauCeti.IsWeakCRSolution.memWkpLoc_succ_of_crReflection`: $`W^{k+1,q}` regularity up to
  the axis for a reflected solution.
* {forward}`TauCeti.IsWeakCRSolutionHalf.memWkpLoc_succ`: $`W^{k+1,q}` regularity up to the axis for
  a weak solution with a totally real boundary condition.
* {forward}`TauCeti.IsWeakCRSolutionHalf.memWkpLoc_succ_of_hasWeakFDerivOn`: the same with
  hypotheses on the half-plane coefficients in place of the hypothesis that the reflected
  coefficients are Sobolev coefficients: $`J` continuous up to the axis with weak derivative $`DJ`
  in $`L^p_{\mathrm{loc}}`, anticommuting with $`R` on the axis
  ({name}`TauCeti.isSobolevCRCoefficients_crReflection`).

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.4, Proposition B.4.9.
-/

public noncomputable section

open MeasureTheory TopologicalSpace Complex Set Filter ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {Ω : Opens ℂ} {R : V ≃L[ℝ] V} {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V}
  {ξ η : ℂ → V}

/-! ### Recovery of the normal derivative -/

/-- *Recovery of the normal derivative.* Let
$`\xi \in W^{k+1,q}_{\mathrm{loc}}(\Omega \cap \{0 \le t\})` have weak derivative {lean}`Dξ` on the
open upper part and solve $`\partial_s \xi + J \partial_t \xi + S \xi = \eta` almost everywhere on
$`\Omega \cap \{0 \le t\}`, with $`J^2 = -1` there, $`p > 2` and $`1 < q \le p`. If
$`J, S \in W^{k+1,p}_{\mathrm{loc}}` and $`\eta \in W^{k+1,q}_{\mathrm{loc}}` up to the axis and the
tangential derivative $`\partial_s \xi = D\xi \cdot 1` is in $`W^{k+1,q}_{\mathrm{loc}}` up to the
axis, then $`\xi \in W^{k+2,q}_{\mathrm{loc}}(\Omega \cap \{0 \le t\})`: the normal derivative is
$`\partial_t \xi = J (\partial_s \xi + S \xi - \eta)`. -/
theorem memWkpLoc_succ_of_ae_cauchyRiemann_halfPlane [FiniteDimensional ℝ V] {p q : ℝ≥0} {k : ℕ}
    (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p) {Dξ : ℂ → ℂ →L[ℝ] V}
    (hξ : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) ξ)
    (hDξ : HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) ξ Dξ)
    (heq : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}),
      Dξ z 1 + J z (Dξ z I) + S z (ξ z) = η z)
    (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1)
    (hJ : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) J)
    (hS : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) S)
    (hη : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) η)
    (h1 : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) (fun z => Dξ z 1)) :
    MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1 + 1) ξ := by
  have hI : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) (fun z => Dξ z I) :=
    (hJ.clm_apply_succ_halfPlane hp hq hqp
      ((h1.add (hS.clm_apply_succ_halfPlane hp hq hqp hξ)).sub hη)).congr_ae
      (((ae_cauchyRiemann_iff_ae_apply_I_eq
        (hJ2.mono fun _ => mul_self_eq_neg_one_iff_comp_eq_neg_id.1)).1 heq).mono
          fun _ => Eq.symm)
  refine memWkpLoc_succ_iff.2 ⟨hξ.memLpLoc, Dξ, hDξ, ?_⟩
  rw [fun_eq_smulRightL_reCLM_add_smulRightL_imCLM Dξ]
  exact (h1.clm_comp _).add (hI.clm_comp _)

/-! ### The tangential step on the doubled domain -/

omit [CompleteSpace V] in
/-- Off the real axis, the reflection of $`(\partial_s J) J` is the product of the reflections of
$`\partial_s J` and {lean}`J`. -/
private theorem crReflectionZeroth_comp_apply {z : ℂ} (hz : z.im ≠ 0) (v : V) :
    crReflectionZeroth R (fun w => (DJ w 1).comp (J w)) z v =
      crReflectionDeriv R DJ z 1 (crReflectionCoeff R J z v) := by
  rcases lt_or_gt_of_ne hz with hz | hz
  · simp [crReflectionZeroth_apply_of_im_neg hz, crReflectionDeriv_apply_of_im_neg hz,
      crReflectionCoeff_apply_of_im_neg hz]
  · simp [crReflectionZeroth_of_im_pos hz, crReflectionDeriv_of_im_pos hz,
      crReflectionCoeff_of_im_pos hz]

omit [CompleteSpace V] in
/-- Off the real axis, the right side of the tangential step is the reflection of
$`\partial_s \eta - (\partial_s J) J (S \xi - \eta) - (\partial_s S) \xi`. -/
private theorem twistedReflection_partial_one_rhs {DS : ℂ → ℂ →L[ℝ] V →L[ℝ] V}
    {Dη : ℂ → ℂ →L[ℝ] V} {z : ℂ} (hz : z.im ≠ 0) :
    twistedReflection (R : V →L[ℝ] V) (fun w => Dη w 1) z -
        crReflectionDeriv R DJ z 1 (crReflectionCoeff R J z
          (crReflectionZeroth R S z (twistedReflection (R : V →L[ℝ] V) ξ z) -
            twistedReflection (R : V →L[ℝ] V) η z)) -
        crReflectionZeroth R (fun w => DS w 1) z (twistedReflection (R : V →L[ℝ] V) ξ z) =
      twistedReflection (R : V →L[ℝ] V)
        (fun w => Dη w 1 - DJ w 1 (J w (S w (ξ w) - η w)) - DS w 1 (ξ w)) z := by
  rcases lt_or_gt_of_ne hz with hz | hz
  · simp [twistedReflection_of_im_neg hz, crReflectionZeroth_apply_of_im_neg hz,
      crReflectionDeriv_apply_of_im_neg hz, crReflectionCoeff_apply_of_im_neg hz]
  · simp [twistedReflection_of_im_pos hz, crReflectionZeroth_of_im_pos hz,
      crReflectionDeriv_of_im_pos hz, crReflectionCoeff_of_im_pos hz]

/-- *The tangential step.* Let {lean}`Ω` be invariant under conjugation, let the reflected
coefficients be Sobolev coefficients on {lean}`Ω` with $`1/p + 1/q \le 1` and $`p, q` finite, and
let the twisted reflection of {lean}`ξ` be a weak solution on {lean}`Ω` of the reflected equation
with right side the twisted reflection of {lean}`η`, of class $`W^{1,q}_{\mathrm{loc}}(\Omega)`. Let
$`J^2 = -1` almost everywhere on $`\Omega \cap \{0 \le t\}`, and let {lean}`Dξ`, {lean}`DS` and
{lean}`Dη` be weak derivatives of {lean}`ξ`, {lean}`S` and {lean}`η` on the open upper part, with
{lean}`Dξ` and {lean}`Dη` integrable and {lean}`DS` locally $`L^p` up to the axis, and
$`(\partial_s J) J \in L^p_{\mathrm{loc}}` up to the axis. Then the twisted reflection of
$`\partial_s \xi` is a weak solution on {lean}`Ω` of the reflected equation with zeroth-order
coefficient $`S + (\partial_s J) J` and right side the twisted reflection of
$`\partial_s \eta - (\partial_s J) J (S \xi - \eta) - (\partial_s S) \xi`. -/
theorem IsWeakCRSolution.crReflection_partial_one [FiniteDimensional ℝ V] {p q : ℝ≥0∞}
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hc : IsSobolevCRCoefficients p Ω (crReflectionCoeff R J) (crReflectionDeriv R DJ)
      (crReflectionZeroth R S))
    (h : IsWeakCRSolution q Ω (crReflectionCoeff R J) (crReflectionDeriv R DJ)
      (crReflectionZeroth R S) (twistedReflection (R : V →L[ℝ] V) ξ)
      (twistedReflection (R : V →L[ℝ] V) η))
    (hpq : p⁻¹ + q⁻¹ ≤ 1) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1)
    (hw : MemWkpLoc q Ω 1 (twistedReflection (R : V →L[ℝ] V) ξ))
    {Dξ Dη : ℂ → ℂ →L[ℝ] V} {DS : ℂ → ℂ →L[ℝ] V →L[ℝ] V}
    (hDξ : HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) ξ Dξ)
    (hDξ1 : MemLpLoc 1 ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) Dξ)
    (hDS : HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) S DS)
    (hDSp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) DS)
    (hDη : HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) η Dη)
    (hDη1 : MemLpLoc 1 ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) Dη)
    (hM : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (fun z => (DJ z 1).comp (J z))) :
    IsWeakCRSolution q Ω (crReflectionCoeff R J) (crReflectionDeriv R DJ)
      (crReflectionZeroth R (fun z => S z + (DJ z 1).comp (J z)))
      (twistedReflection (R : V →L[ℝ] V) (fun z => Dξ z 1))
      (twistedReflection (R : V →L[ℝ] V)
        (fun z => Dη z 1 - DJ z 1 (J z (S z (ξ z) - η z)) - DS z 1 (ξ z))) := by
  have hp1 : 1 ≤ p := ENNReal.inv_le_one.1 (le_self_add.trans hpq)
  have hq1 : 1 ≤ q := ENNReal.inv_le_one.1 (le_add_self.trans hpq)
  have hJJ := ae_crReflectionCoeff_mul_self (R := R) hΩ hJ2
  obtain ⟨Dξ', hDξ', hDξ'q⟩ := hw.exists_weakFDeriv_of_isOpen
  have heq := (hc.isWeakCRSolution_iff_ae hpq hp hq hDξ' hw.memLpLoc hDξ'q.memLpLoc
    h.locallyIntegrableOn).1 h
  -- The tangential derivatives of the reflected solution, zeroth-order term and right side.
  have hξs := (hDξ.hasWeakLineDerivOn 1).twistedReflection_one hΩ
    (h.memLpLoc.of_twistedReflection.mono_exponent hq1)
    (hDξ1.clm_comp (apply ℝ V 1)) (R : V →L[ℝ] V)
  have hSs : HasWeakLineDerivOn volume Ω (crReflectionZeroth R S)
      (crReflectionZeroth R fun z => DS z 1) 1 := by
    rw [crReflectionZeroth_def, crReflectionZeroth_def]
    exact (hDS.hasWeakLineDerivOn 1).twistedReflection_one hΩ
      (((memLpLoc_crReflectionZeroth_iff hΩ).1 hc.memLpLoc_zeroth).mono_exponent hp1)
      ((hDSp.clm_comp (apply ℝ (V →L[ℝ] V) 1)).mono_exponent hp1) _
  have hηs := (hDη.hasWeakLineDerivOn 1).twistedReflection_one hΩ
    ((memLpLoc_one_iff_locallyIntegrableOn Ω.isOpen.isLocallyClosed).2
      h.locallyIntegrableOn).of_twistedReflection
    (hDη1.clm_comp (apply ℝ V 1)) (R : V →L[ℝ] V)
  have hT := (hc.isWeakCRSolution_partial hpq hp hq hDξ' hw.memLpLoc hDξ'q.memLpLoc heq hSs
    ((memLpLoc_crReflectionZeroth_iff hΩ).2 (hDSp.clm_comp (apply ℝ (V →L[ℝ] V) 1)))
    hηs).add_zeroth ((memLpLoc_crReflectionZeroth_iff (R := R) hΩ).2 hM) hpq
  have hsol := (hDξ'.hasWeakLineDerivOn 1).ae_eq hξs
  refine (isWeakCRSolution_congr_ae .rfl .rfl
    (.of_forall fun z => (congrFun (crReflectionZeroth_add R S _) z).symm) hsol ?_).1 hT
  -- Eliminate `∂_t` of the reflected solution with the doubled equation.
  filter_upwards [heq, hJJ, ae_restrict_of_ae Complex.ae_im_ne_zero] with z hz hJz hz0
  rw [(add_apply_add_eq_iff_eq_apply_add_sub (mul_self_eq_neg_one_iff_comp_eq_neg_id.1 hJz)).1 hz,
    crReflectionZeroth_comp_apply hz0,
    ← twistedReflection_partial_one_rhs hz0]
  simp only [map_add, map_sub]
  abel

/-! ### Regularity of every order -/

/-- *The equation up to the axis from the reflected equation.* Let the reflected coefficients be
Sobolev coefficients on {lean}`Ω` with $`1/p + 1/q \le 1` and $`p, q` finite, and let the twisted
reflection of {lean}`ξ`, of class $`W^{1,q}_{\mathrm{loc}}(\Omega)`, be a weak solution on {lean}`Ω`
of the reflected equation with right side the twisted reflection of {lean}`η`. Then for every weak
derivative {lean}`Dξ` of {lean}`ξ` on the open upper part,
$`\partial_s \xi + J \partial_t \xi + S \xi = \eta` holds almost everywhere on
$`\Omega \cap \{0 \le t\}`. -/
theorem ae_cauchyRiemann_of_crReflection [FiniteDimensional ℝ V] {p q : ℝ≥0∞}
    (hc : IsSobolevCRCoefficients p Ω (crReflectionCoeff R J) (crReflectionDeriv R DJ)
      (crReflectionZeroth R S))
    (h : IsWeakCRSolution q Ω (crReflectionCoeff R J) (crReflectionDeriv R DJ)
      (crReflectionZeroth R S) (twistedReflection (R : V →L[ℝ] V) ξ)
      (twistedReflection (R : V →L[ℝ] V) η))
    (hpq : p⁻¹ + q⁻¹ ≤ 1) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hw : MemWkpLoc q Ω 1 (twistedReflection (R : V →L[ℝ] V) ξ)) {Dξ : ℂ → ℂ →L[ℝ] V}
    (hDξ : HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) ξ Dξ) :
    ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}),
      Dξ z 1 + J z (Dξ z I) + S z (ξ z) = η z := by
  obtain ⟨Dξ', hDξ', hDξ'q⟩ := hw.exists_weakFDeriv_of_isOpen
  have heq := (hc.isWeakCRSolution_iff_ae hpq hp hq hDξ' hw.memLpLoc hDξ'q.memLpLoc
    h.locallyIntegrableOn).1 h
  have hU : Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ≤ Ω :=
    fun z hz => (interior_subset hz).1
  have hD := (hDξ'.mono hU).ae_eq
    (hDξ.congr_ae ((ae_restrict_interior_inter_setOf_im_nonneg_im_pos Ω).mono fun _ hz =>
      (twistedReflection_of_im_pos hz).symm))
  rw [Measure.restrict_congr_set (inter_setOf_im_nonneg_ae_eq_interior Ω)]
  filter_upwards [ae_restrict_interior_inter_setOf_im_nonneg_im_pos Ω,
    ae_restrict_of_ae_restrict_of_subset hU heq, hD]
    with z hz0 hz hDz
  simpa [hDz, hz0] using hz

omit [CompleteSpace V] in
/-- If the reflected coefficients are Sobolev coefficients on {lean}`Ω`, then {lean}`DJ` is a weak
derivative of {lean}`J` on the open upper part, where the reflections agree with {lean}`J` and
{lean}`DJ`. -/
theorem hasWeakFDerivOn_of_crReflectionCoeff {p : ℝ≥0∞}
    (hc : IsSobolevCRCoefficients p Ω (crReflectionCoeff R J) (crReflectionDeriv R DJ)
      (crReflectionZeroth R S)) :
    HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) J DJ :=
  ((hc.hasWeakFDerivOn.mono (show Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ≤ Ω from
    fun _ hz => (interior_subset hz).1)).congr_ae
    ((ae_restrict_interior_inter_setOf_im_nonneg_im_pos Ω).mono fun _ hz => by
      simp [hz])).congr_ae_deriv
    ((ae_restrict_interior_inter_setOf_im_nonneg_im_pos Ω).mono fun _ hz => by simp [hz])

/-- *Order-one regularity on the doubled domain.* Let {lean}`Ω` be invariant under conjugation, let
the reflected coefficients be Sobolev coefficients on {lean}`Ω` for some $`p > 2`, with $`J^2 = -1`
almost everywhere on $`\Omega \cap \{0 \le t\}`, and let the twisted reflection of {lean}`ξ` be a
weak solution on {lean}`Ω` of the reflected equation with right side the twisted reflection of
{lean}`η`, for $`1/p + 1/q < 1` and $`q \le p`. If $`\eta \in L^q_{\mathrm{loc}}` up to the axis,
then the twisted reflection of {lean}`ξ` is in $`W^{1,q}_{\mathrm{loc}}(\Omega)`. -/
theorem memWkpLoc_one_twistedReflection [FiniteDimensional ℝ V] {p q : ℝ≥0}
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hp : 2 < p) (hq : 1 < q)
    (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1)
    (hpq : (p : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ < 1) (hqp : q ≤ p)
    (h : IsWeakCRSolution q Ω (crReflectionCoeff R J) (crReflectionDeriv R DJ)
      (crReflectionZeroth R S) (twistedReflection (R : V →L[ℝ] V) ξ)
      (twistedReflection (R : V →L[ℝ] V) η))
    (hc : IsSobolevCRCoefficients p Ω (crReflectionCoeff R J) (crReflectionDeriv R DJ)
      (crReflectionZeroth R S))
    (hη : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) η) :
    MemWkpLoc q Ω 1 (twistedReflection (R : V →L[ℝ] V) ξ) :=
  h.memWkpLoc_one_of_le hc (by exact_mod_cast hp) (ae_crReflectionCoeff_mul_self hΩ hJ2) hpq
    (by exact_mod_cast hq) ENNReal.coe_ne_top (by exact_mod_cast hqp) (hη.twistedReflection hΩ _)

/-- *$`W^{k+1,q}` regularity up to the real axis for a reflected solution.* Let {lean}`Ω` be
invariant under conjugation, let the reflected coefficients be Sobolev coefficients on {lean}`Ω` for
some $`p > 2`, with $`J^2 = -1` almost everywhere on $`\Omega \cap \{0 \le t\}`, and let the twisted
reflection of {lean}`ξ` be a weak solution on {lean}`Ω` of the reflected equation with right side
the twisted reflection of {lean}`η`, for $`1/p + 1/q < 1` and $`q \le p`. If
$`J, S \in W^{k,p}_{\mathrm{loc}}` and $`\eta \in W^{k,q}_{\mathrm{loc}}` up to the axis, then
$`\xi \in W^{k+1,q}_{\mathrm{loc}}(\Omega \cap \{0 \le t\})`. -/
theorem IsWeakCRSolution.memWkpLoc_succ_of_crReflection [FiniteDimensional ℝ V] {p q : ℝ≥0}
    {k : ℕ} (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hc : IsSobolevCRCoefficients p Ω (crReflectionCoeff R J) (crReflectionDeriv R DJ)
      (crReflectionZeroth R S))
    (h : IsWeakCRSolution q Ω (crReflectionCoeff R J) (crReflectionDeriv R DJ)
      (crReflectionZeroth R S) (twistedReflection (R : V →L[ℝ] V) ξ)
      (twistedReflection (R : V →L[ℝ] V) η))
    (hp : 2 < p) (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1)
    (hpq : (p : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ < 1) (hqp : q ≤ p)
    (hJ : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k J)
    (hS : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k S)
    (hη : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k η) :
    MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) ξ := by
  have hq : 1 < q := by
    have : (1 : ℝ≥0∞) < q := ENNReal.one_lt_right_of_inv_add_inv_lt_one hpq
    exact_mod_cast this
  have hDJ := hasWeakFDerivOn_of_crReflectionCoeff hc
  induction k generalizing S ξ η with
  | zero =>
    exact ((memWkpLoc_one_twistedReflection hΩ hp hq hJ2 hpq hqp h hc hη.memLpLoc).mono
      inter_subset_left).congr_ae
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (twistedReflection_ae_eq_restrict _ ξ))
  | succ k ih =>
    have hξ := ih hc h hJ.of_succ hS.of_succ hη.of_succ
    have hw := memWkpLoc_one_twistedReflection hΩ hp hq hJ2 hpq hqp h hc hη.memLpLoc
    obtain ⟨Dξ, hDξ, hDξk⟩ := hξ.exists_weakFDeriv
    obtain ⟨DS, hDS, hDSk⟩ := hS.exists_weakFDeriv
    obtain ⟨Dη, hDη, hDηk⟩ := hη.exists_weakFDeriv
    have hDJ1 := (hJ.memWkpLoc_of_hasWeakFDerivOn_inter_setOf_im_nonneg hDJ).clm_comp
      (apply ℝ (V →L[ℝ] V) 1)
    have hM := hDJ1.bilin_of_memWkpLoc_succ_halfPlane (compL ℝ V V V) hp (hq.trans_le hqp)
      le_rfl hJ
    have hT := h.crReflection_partial_one hΩ hc hpq.le ENNReal.coe_ne_top ENNReal.coe_ne_top hJ2
      hw hDξ (hDξk.memLpLoc.mono_exponent (by exact_mod_cast hq.le)) hDS hDSk.memLpLoc hDη
      (hDηk.memLpLoc.mono_exponent (by exact_mod_cast hq.le)) hM.memLpLoc
    -- The right side of the tangential step is in `W^{k,q}_loc` up to the axis.
    have hη' := ((hDηk.clm_comp (apply ℝ V 1)).sub
      (hDJ1.bilin_of_memWkpLoc_succ_halfPlane (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) hp hq hqp
        (hJ.clm_apply_succ_halfPlane hp hq hqp
          ((hS.clm_apply_succ_halfPlane hp hq hqp hξ).sub hη)))).sub
      ((hDSk.clm_comp (apply ℝ (V →L[ℝ] V) 1)).bilin_of_memWkpLoc_succ_halfPlane
        (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) hp hq hqp hξ)
    have hc' : IsSobolevCRCoefficients p Ω (crReflectionCoeff R J) (crReflectionDeriv R DJ)
        (crReflectionZeroth R fun z => S z + (DJ z 1).comp (J z)) := by
      have := hc.add_zeroth ((memLpLoc_crReflectionZeroth_iff (R := R) hΩ).2 hM.memLpLoc)
      rwa [← Pi.add_def, ← crReflectionZeroth_add] at this
    have h1 := ih hc' hT hJ.of_succ (hS.of_succ.add hM) hη'
    exact memWkpLoc_succ_of_ae_cauchyRiemann_halfPlane hp hq hqp hξ hDξ
      (ae_cauchyRiemann_of_crReflection hc h hpq.le ENNReal.coe_ne_top ENNReal.coe_ne_top
        hw hDξ) hJ2 hJ hS hη h1

/-- *$`W^{k+1,q}` regularity up to the real axis* (McDuff–Salamon, Proposition B.4.9, with a totally
real boundary condition). Let {lean}`Ω` be invariant under conjugation and {lean}`R` an isometric
involution of the finite-dimensional space {lean}`V` whose fixed vectors lie in {lean}`Λ`, and
suppose that the reflected coefficients are Sobolev coefficients on {lean}`Ω` for some $`p > 2`,
with $`J^2 = -1` almost everywhere on $`\Omega \cap \{0 \le t\}`. Let $`\xi \in L^q_{\mathrm{loc}}`
be a weak solution up to the real axis of $`\partial_s \xi + J \partial_t \xi + S \xi = \eta` with
boundary subspace {lean}`Λ`, for $`1/p + 1/q < 1` and $`q \le p`. If
$`J, S \in W^{k,p}_{\mathrm{loc}}` and $`\eta \in W^{k,q}_{\mathrm{loc}}` up to the axis, then
$`\xi \in W^{k+1,q}_{\mathrm{loc}}(\Omega \cap \{0 \le t\})`.

For $`k = 0` this is {name}`TauCeti.IsWeakCRSolutionHalf.memWkpLoc_one` with $`r = q`. -/
theorem IsWeakCRSolutionHalf.memWkpLoc_succ [FiniteDimensional ℝ V] {p q : ℝ≥0} {k : ℕ}
    {Λ : Submodule ℝ V} {R : V ≃ₗᵢ[ℝ] V} (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η)
    (hR : Function.Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hΛ : ∀ v, R v = v → v ∈ Λ)
    (hc : IsSobolevCRCoefficients p Ω (crReflectionCoeff R.toContinuousLinearEquiv J)
      (crReflectionDeriv R.toContinuousLinearEquiv DJ)
      (crReflectionZeroth R.toContinuousLinearEquiv S))
    (hp : 2 < p) (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1)
    (hpq : (p : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ < 1) (hqp : q ≤ p)
    (hJ : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k J)
    (hS : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k S)
    (hη : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k η) :
    MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) ξ :=
  (h.isWeakCRSolution_crReflection hR hΩ hΛ
    ((memLpLoc_crReflectionCoeff_iff hΩ).1 hc.memLpLoc_coeff)
    ((memLpLoc_crReflectionDeriv_iff hΩ).1 hc.memLpLoc_deriv)
    ((memLpLoc_crReflectionZeroth_iff hΩ).1 hc.memLpLoc_zeroth)
    hpq.le).memWkpLoc_succ_of_crReflection hΩ hc hp hJ2 hpq hqp hJ hS hη

/-- *$`W^{k+1,q}` regularity up to the real axis for Sobolev coefficients* (McDuff–Salamon,
Proposition B.4.9, with a totally real boundary condition). Let {lean}`Ω` be invariant under
conjugation and {lean}`R` an isometric involution of the finite-dimensional space {lean}`V` whose
fixed vectors lie in {lean}`Λ`, and $`p > 2`. Let {lean}`J` be continuous on
$`\Omega \cap \{0 \le t\}`, with $`J^2 = -1` almost everywhere there, with weak derivative
{lean}`DJ` on the open upper part, locally $`L^p` up to the axis, and anticommuting with {lean}`R`
on $`\Omega \cap \mathbb{R}`. Let $`\xi \in L^q_{\mathrm{loc}}` be a weak solution up to the real
axis of $`\partial_s \xi + J \partial_t \xi + S \xi = \eta` with boundary subspace {lean}`Λ`, for
$`1/p + 1/q < 1` and $`q \le p`. If $`J, S \in W^{k,p}_{\mathrm{loc}}` and
$`\eta \in W^{k,q}_{\mathrm{loc}}` up to the axis, then
$`\xi \in W^{k+1,q}_{\mathrm{loc}}(\Omega \cap \{0 \le t\})`. -/
theorem IsWeakCRSolutionHalf.memWkpLoc_succ_of_hasWeakFDerivOn [FiniteDimensional ℝ V]
    {p q : ℝ≥0} {k : ℕ} {Λ : Submodule ℝ V} {R : V ≃ₗᵢ[ℝ] V}
    (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η) (hR : Function.Involutive R)
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hΛ : ∀ v, R v = v → v ∈ Λ)
    (hJW : HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) J DJ)
    (hJc : ContinuousOn J ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJR : ∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (J x v) = -J x (R v))
    (hDJ : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) DJ)
    (hp : 2 < p) (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1)
    (hpq : (p : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ < 1) (hqp : q ≤ p)
    (hJ : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k J)
    (hS : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k S)
    (hη : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k η) :
    MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) ξ :=
  h.memWkpLoc_succ hR hΩ hΛ
    (isSobolevCRCoefficients_crReflection hΩ (by exact_mod_cast one_le_two.trans hp.le) hJW hJc
      hJR hDJ hS.memLpLoc) hp hJ2 hpq hqp hJ hS hη

end TauCeti
