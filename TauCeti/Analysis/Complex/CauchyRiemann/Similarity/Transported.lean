/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Complex.Wirtinger.Similarity.Transported
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# A Sobolev family of frames transports the complex structure

Let $`V` be a complex Banach space and $`\Omega \subseteq \mathbb{C}` open, and let $`\Phi`, a map
from $`\mathbb{C}` to the continuous $`\mathbb{R}`-linear equivalences of $`V`, be a family of
real-linear automorphisms which is continuous on $`\Omega` and has a weak derivative
$`D\Phi \in L^p_{\mathrm{loc}}(\Omega)`. Put $`J = \Phi i \Phi^{-1}`
({name}`TauCeti.transportedComplexStructure`) and

$`C = -(\partial_s \Phi + J \partial_t \Phi) \Phi^{-1}`, with $`\partial_s \Phi = D\Phi \cdot 1` and
$`\partial_t \Phi = D\Phi \cdot I`

({name}`TauCeti.transportedCoeff` applied to Φ and DΦ). Then $`C` is locally $`L^p` when
$`\Phi^{-1}` is also continuous on $`\Omega`
({forward}`TauCeti.memLpLoc_transportedCoeff_of_memLpLoc`), and for $`p \ge 2` every
$`\xi = \Phi \sigma` with $`\sigma` holomorphic is a weak solution of
$`\partial_s \xi + J \partial_t \xi + C \xi = 0`
({forward}`TauCeti.isWeakLinearCauchyRiemannOn_transportedComplexStructure`). This extends the
classical case of {module}`TauCeti.Analysis.Complex.Wirtinger.Similarity.Transported`, where $`\Phi`
is $`C^1`, $`D\Phi = \operatorname{fderiv}` and $`C` is continuous, to Sobolev frames; both proofs
rest on the pointwise identity
{name}`TauCeti.add_transportedComplexStructure_add_transportedCoeff_eq_zero`.

## Main declarations

* {forward}`TauCeti.memLpLoc_transportedCoeff_of_memLpLoc`: $`C \in L^p_{\mathrm{loc}}` for
  $`D\Phi \in L^p_{\mathrm{loc}}`.
* {forward}`TauCeti.isWeakLinearCauchyRiemannOn_transportedComplexStructure`: $`\Phi \sigma` is a
  weak solution.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 2.3 (Theorem 2.3.5, the Carleman similarity principle).
-/

public noncomputable section

open Complex ContinuousLinearMap MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {Φ : ℂ → V ≃L[ℝ] V}
  {DΦ : ℂ → ℂ →L[ℝ] V →L[ℝ] V}

/-- For a family {lean}`Φ` continuous on {lean}`Ω` with inverse continuous on {lean}`Ω` and a
locally $`L^p` derivative field {lean}`DΦ`, the coefficient
$`C = -(D\Phi \cdot 1 + J (D\Phi \cdot I)) \Phi^{-1}` is locally $`L^p`. -/
theorem memLpLoc_transportedCoeff_of_memLpLoc {p : ℝ≥0∞} {Ω : Set ℂ}
    (hΦ : ContinuousOn (fun w ↦ (Φ w : V →L[ℝ] V)) Ω)
    (hΨ : ContinuousOn (fun w ↦ ((Φ w).symm : V →L[ℝ] V)) Ω) (hDΦ : MemLpLoc p Ω DΦ) :
    MemLpLoc p Ω (transportedCoeff Φ DΦ) := by
  have hJ := continuousOn_transportedComplexStructure hΦ hΨ
  have h1 := hDΦ.clm_comp (apply ℝ (V →L[ℝ] V) 1)
  have hI := (hDΦ.clm_comp (apply ℝ (V →L[ℝ] V) I)).continuousOn_clm_comp hJ
  convert ((h1.add hI).clm_comp_continuousOn hΨ).neg using 1
  funext z
  ext v
  simp [transportedCoeff_apply]

variable [CompleteSpace V]

/-- *A Sobolev frame transports the complex structure.* Let $`2 \le p \le \infty`, and let {lean}`Φ`
be a family of real-linear automorphisms of a complex Banach space, continuous on an open set
{lean}`Ω`, with weak derivative $`D\Phi \in L^p_{\mathrm{loc}}(\Omega)`. For $`J = \Phi i \Phi^{-1}`
and $`C = -(D\Phi \cdot 1 + J (D\Phi \cdot I)) \Phi^{-1}`, every $`\xi = \Phi \sigma` with {lean}`σ`
holomorphic on {lean}`Ω` is a weak solution of $`\partial_s \xi + J \partial_t \xi + C \xi = 0` on
{lean}`Ω`. -/
theorem isWeakLinearCauchyRiemannOn_transportedComplexStructure {p : ℝ≥0∞} (hp : 2 ≤ p)
    {Ω : Opens ℂ} (hΦ : ContinuousOn (fun w ↦ (Φ w : V →L[ℝ] V)) Ω)
    (hDΦ : HasWeakFDerivOn volume Ω (fun w ↦ (Φ w : V →L[ℝ] V)) DΦ) (hDΦp : MemLpLoc p Ω DΦ)
    {σ : ℂ → V} (hσ : DifferentiableOn ℂ σ Ω) :
    IsWeakLinearCauchyRiemannOn p (Ω : Set ℂ) (transportedComplexStructure Φ)
      (transportedCoeff Φ DΦ) (fun z ↦ Φ z (σ z)) := by
  have hσ1 : ContDiffOn ℝ 1 σ Ω :=
    (hσ.contDiffOn Ω.isOpen).restrict_scalars ℝ
  have hDσ : ContinuousOn (fderiv ℝ σ) Ω := hσ1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  -- the weak Leibniz rule for `Φ σ`, with every factor locally `L²`
  have h2p : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ ≤ 1 := ENNReal.inv_two_add_inv_two.le
  have hD : HasWeakFDerivOn volume Ω (fun z ↦ Φ z (σ z))
      (fun z ↦ (DΦ z).flip (σ z) + (Φ z : V →L[ℝ] V) ∘L fderiv ℝ σ z) := by
    convert hDΦ.bilin_of_memLp (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) ENNReal.ofNat_ne_top
      ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top h2p h2p h2p
      (hσ1.hasWeakFDerivOn_fderiv (μ := volume))
      (fun K hK hKΩ ↦ memLpLoc_iff.1 hΦ.memLpLoc K hKΩ hK)
      (fun K hK hKΩ ↦ memLpLoc_iff.1 (hDΦp.mono_exponent hp) K hKΩ hK)
      (fun K hK hKΩ ↦ memLpLoc_iff.1 hσ1.continuousOn.memLpLoc K hKΩ hK)
      (fun K hK hKΩ ↦ memLpLoc_iff.1 hDσ.memLpLoc K hKΩ hK) using 1
    · simp only [ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe]
    · funext z
      ext1 v
      simp
  have h1 : MemLpLoc p Ω (fun z ↦ (DΦ z).flip (σ z)) := by
    convert (hDΦp.clm_comp ((ContinuousLinearMap.id ℝ (V →L[ℝ] V)).precompL ℂ))
      |>.clm_apply_continuousOn hσ1.continuousOn using 1
    funext z
    ext1 v
    simp
  have h2 : MemLpLoc p Ω (fun z ↦ (Φ z : V →L[ℝ] V) ∘L fderiv ℝ σ z) :=
    (hΦ.clm_comp hDσ).memLpLoc
  refine isWeakLinearCauchyRiemannOn_iff_of_isOpen.2 ⟨hΦ.clm_apply hσ1.continuousOn,
    (hΦ.clm_apply hσ1.continuousOn).memLpLoc, _, hD, h1.add h2, ?_⟩
  · refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 (.of_forall fun z hz ↦ ?_)
    simpa only [add_apply, flip_apply, comp_apply, ContinuousLinearEquiv.coe_coe] using
      add_transportedComplexStructure_add_transportedCoeff_eq_zero z (σ z)
        (differentiableAt_complex_iff_differentiableAt_real.1
          (hσ.differentiableAt (Ω.isOpen.mem_nhds hz))).2

end TauCeti
