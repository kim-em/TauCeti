/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HalfPlane.Basic
import TauCeti.Analysis.Sobolev.Local.Reflection.InnerIntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Green's formula up to the real axis for Sobolev solutions

Let $`\Omega \subseteq \mathbb{C}` be open, write $`z = s + i t` and $`U = \Omega \cap \{0 \le t\}`,
and let $`V` be a finite-dimensional real inner product space. For coefficient fields $`J, S` from
$`\mathbb{C}` to the continuous $`\mathbb{R}`-linear maps from $`V` to $`V` with weak derivative
$`DJ` of $`J` on the open upper part $`\Omega \cap \{0 < t\}`, and a field $`\xi` with weak
derivative $`D\xi` there, all locally $`L^p` or $`L^q` up to the axis, this file proves Green's
formula on the upper half-plane

$`\int_{0 < t} \langle D^* \varphi, \xi \rangle = \int_{0 < t} \langle \varphi, D\xi(1) + J(D\xi(I)) + S \xi \rangle`

for every test function $`\varphi \in \mathcal{D}(\Omega, V)` with
$`\langle \varphi(s), J(s) \xi(s) \rangle = 0` on $`\mathbb{R} \cap \Omega`, when $`J \xi` is
continuous on $`U` ({forward}`TauCeti.setIntegral_im_pos_inner_crFormalAdjoint_of_hasWeakFDerivOn`).
Here $`D^*` is the formal adjoint {name}`TauCeti.crFormalAdjoint`. This is the Sobolev form of
{name (scope := "TauCeti.Analysis.Complex.Wirtinger.HalfPlaneAdjoint.Dual")}`TauCeti.setIntegral_im_pos_inner_crFormalAdjoint_of_inner_eq_zero`,
which assumes $`C^1` data. As a consequence ({forward}`TauCeti.isWeakCRSolutionHalf_iff_ae`), when
$`\langle \Lambda, J(s) \xi(s) \rangle = 0` on $`\mathbb{R} \cap \Omega` the weak equation up to the
boundary {name}`TauCeti.IsWeakCRSolutionHalf` holds exactly when
$`D\xi(1) + J(D\xi(I)) + S \xi = \eta` almost everywhere on $`\Omega \cap \{0 < t\}`.

The derivative $`\partial_s` is tangent to the axis and produces no boundary term. For
$`\partial_t`, the pairing $`\langle \varphi, J \xi \rangle` vanishes on the axis. Both cases are
the integration by parts up to the axis against vector-valued test functions,
{name}`TestFunction.setIntegral_im_pos_inner_fderiv_eq_neg`.

## Main results

* {forward}`TauCeti.integrableOn_im_pos_inner_crFormalAdjoint_of_memLpLoc`: the pairing
  $`\langle D^* \varphi, \xi \rangle` is integrable on the upper half-plane for locally $`L^p`
  coefficients, and {forward}`TauCeti.setIntegral_im_pos_inner_crFormalAdjoint_eq_terms` splits its
  integral into four terms.
* {forward}`TauCeti.setIntegral_im_pos_inner_crFormalAdjoint_of_hasWeakFDerivOn`: Green's formula
  above.
* {forward}`TauCeti.isWeakCRSolutionHalf_iff_ae`: the weak equation up to the boundary for Sobolev
  data is the almost-everywhere equation in the open upper part, given the boundary condition.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.4, equation (B.4.3).
-/

public section

open MeasureTheory TopologicalSpace Complex Set Filter
open scoped InnerProductSpace ContDiff Distributions ENNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {Ω : Opens ℂ} {p q : ℝ≥0∞} {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V}
  {ξ η : ℂ → V} {Dξ : ℂ → ℂ →L[ℝ] V} {Λ : Submodule ℝ V}

omit [CompleteSpace V] in
/-- The four terms of the pairing $`\langle D^* \varphi, \xi \rangle` (see
{name}`TauCeti.inner_crFormalAdjoint`) are integrable on the upper half-plane for coefficients
locally $`L^p` up to the axis and $`1/p + 1/q \le 1`. -/
private theorem integrableOn_im_pos_crFormalAdjoint_terms
    (hJp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J)
    (hDJp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) DJ)
    (hSp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) S) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    (hξq : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ξ) (φ : 𝓓(Ω, V)) :
    IntegrableOn (fun z => ⟪fderiv ℝ (φ : ℂ → V) z 1, ξ z⟫_ℝ) {z : ℂ | 0 < z.im} ∧
      IntegrableOn (fun z => ⟪fderiv ℝ (φ : ℂ → V) z I, J z (ξ z)⟫_ℝ) {z : ℂ | 0 < z.im} ∧
      IntegrableOn (fun z => ⟪(φ : ℂ → V) z, DJ z I (ξ z)⟫_ℝ) {z : ℂ | 0 < z.im} ∧
      IntegrableOn (fun z => ⟪(φ : ℂ → V) z, S z (ξ z)⟫_ℝ) {z : ℂ | 0 < z.im} :=
  ⟨φ.integrableOn_im_pos_inner_fderiv_of_memLpLoc
      (hξq.mono_exponent (ENNReal.inv_le_one.1 (le_add_self.trans hpq))) 1,
    φ.integrableOn_im_pos_inner_fderiv_of_memLpLoc (hJp.memLpLoc_one_clm_apply hξq hpq) I,
    φ.integrableOn_im_pos_inner_of_memLpLoc
      ((hDJp.clm_comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) I)).memLpLoc_one_clm_apply hξq hpq),
    φ.integrableOn_im_pos_inner_of_memLpLoc (hSp.memLpLoc_one_clm_apply hξq hpq)⟩

/-- For coefficients {lean}`J`, {lean}`DJ`, {lean}`S` locally $`L^p` up to the axis and
$`1/p + 1/q \le 1`, the pairing $`\langle D^* \varphi, \xi \rangle` of the weak equation up to the
boundary is integrable on the upper half-plane for every field {lean}`ξ` locally $`L^q` up to the
axis. No relation between {lean}`J` and {lean}`DJ` is needed. -/
theorem integrableOn_im_pos_inner_crFormalAdjoint_of_memLpLoc
    (hJp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J)
    (hDJp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) DJ)
    (hSp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) S) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    (hξq : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ξ) (φ : 𝓓(Ω, V)) :
    IntegrableOn (fun z => ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ) {z : ℂ | 0 < z.im} := by
  obtain ⟨t1, t2, t3, t4⟩ := integrableOn_im_pos_crFormalAdjoint_terms hJp hDJp hSp hpq hξq φ
  simp only [inner_crFormalAdjoint]
  exact ((t1.neg.sub t2).sub t3).add t4

/-- The integral of $`\langle D^* \varphi, \xi \rangle` over the upper half-plane splits into the
integrals of its four terms, for coefficients locally $`L^p` up to the axis and $`1/p + 1/q \le 1`.
-/
theorem setIntegral_im_pos_inner_crFormalAdjoint_eq_terms
    (hJp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J)
    (hDJp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) DJ)
    (hSp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) S) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    (hξq : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ξ) (φ : 𝓓(Ω, V)) :
    ∫ z in {z : ℂ | 0 < z.im}, ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ =
      -(∫ z in {z : ℂ | 0 < z.im}, ⟪fderiv ℝ (φ : ℂ → V) z 1, ξ z⟫_ℝ) -
        (∫ z in {z : ℂ | 0 < z.im}, ⟪fderiv ℝ (φ : ℂ → V) z I, J z (ξ z)⟫_ℝ) -
        (∫ z in {z : ℂ | 0 < z.im}, ⟪(φ : ℂ → V) z, DJ z I (ξ z)⟫_ℝ) +
        ∫ z in {z : ℂ | 0 < z.im}, ⟪(φ : ℂ → V) z, S z (ξ z)⟫_ℝ := by
  obtain ⟨t1, t2, t3, t4⟩ := integrableOn_im_pos_crFormalAdjoint_terms hJp hDJp hSp hpq hξq φ
  -- Name the partial sums, so that `integral_add` and `integral_sub` match them.
  have t1' : IntegrableOn (fun z => -⟪fderiv ℝ (φ : ℂ → V) z 1, ξ z⟫_ℝ) {z : ℂ | 0 < z.im} :=
    t1.neg
  have t12 : IntegrableOn (fun z => -⟪fderiv ℝ (φ : ℂ → V) z 1, ξ z⟫_ℝ -
      ⟪fderiv ℝ (φ : ℂ → V) z I, J z (ξ z)⟫_ℝ) {z : ℂ | 0 < z.im} := t1.neg.sub t2
  have t123 : IntegrableOn (fun z => -⟪fderiv ℝ (φ : ℂ → V) z 1, ξ z⟫_ℝ -
      ⟪fderiv ℝ (φ : ℂ → V) z I, J z (ξ z)⟫_ℝ - ⟪(φ : ℂ → V) z, DJ z I (ξ z)⟫_ℝ)
      {z : ℂ | 0 < z.im} := t12.sub t3
  simp only [inner_crFormalAdjoint]
  rw [integral_add t123 t4, integral_sub t12 t3, integral_sub t1' t2, integral_neg]

variable [FiniteDimensional ℝ V]

/-- *Green's formula up to the real axis* for the real Cauchy–Riemann operator with Sobolev
coefficients. Let {lean}`DJ` and {lean}`Dξ` be weak derivatives of {lean}`J` and {lean}`ξ` on the
upper part of {lean}`Ω`, with {lean}`J`, {lean}`DJ`, {lean}`S` locally $`L^p` and {lean}`ξ`,
{lean}`Dξ` locally $`L^q` up to the axis, $`1/p + 1/q \le 1` and $`p, q` finite. If $`J \xi` is
continuous on $`\Omega \cap \{0 \le t\}` and $`\langle \varphi(s), J(s) \xi(s) \rangle = 0` on
$`\mathbb{R} \cap \Omega`, then
$`\int_{0 < t} \langle D^* \varphi, \xi \rangle = \int_{0 < t} \langle \varphi, D\xi(1) + J(D\xi(I)) + S \xi \rangle`.
-/
theorem setIntegral_im_pos_inner_crFormalAdjoint_of_hasWeakFDerivOn (hpq : p⁻¹ + q⁻¹ ≤ 1)
    (hp : p ≠ ⊤) (hq : q ≠ ⊤) (hJ : HasWeakFDerivOn volume Ω.upperHalf J DJ)
    (hJp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J)
    (hDJp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) DJ)
    (hSp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) S)
    (hξ : HasWeakFDerivOn volume Ω.upperHalf ξ Dξ)
    (hξq : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ξ)
    (hDξq : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) Dξ)
    (hJξ : ContinuousOn (fun z => J z (ξ z)) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (φ : 𝓓(Ω, V)) (hφ : ∀ s : ℝ, (s : ℂ) ∈ Ω → ⟪(φ : ℂ → V) s, J s (ξ s)⟫_ℝ = 0) :
    ∫ z in {z : ℂ | 0 < z.im}, ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ =
      ∫ z in {z : ℂ | 0 < z.im}, ⟪(φ : ℂ → V) z, Dξ z 1 + J z (Dξ z I) + S z (ξ z)⟫_ℝ := by
  have hq1 := ENNReal.inv_le_one.1 (le_add_self.trans hpq)
  have : Fact (1 ≤ p) := ⟨ENNReal.inv_le_one.1 (le_self_add.trans hpq)⟩
  have : Fact (1 ≤ q) := ⟨hq1⟩
  have hDJI : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) fun z => DJ z I :=
    hDJp.clm_comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) I)
  have hDξ1 : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) fun z => Dξ z 1 :=
    hDξq.clm_comp (ContinuousLinearMap.apply ℝ V 1)
  have hDξI : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) fun z => Dξ z I :=
    hDξq.clm_comp (ContinuousLinearMap.apply ℝ V I)
  -- The weak Leibniz rule for `J ξ` in the direction `I` on the upper part.
  have hJξW : HasWeakLineDerivOn volume Ω.upperHalf (fun z => J z (ξ z))
      (fun z => DJ z I (ξ z) + J z (Dξ z I)) I := by
    simpa using (hJ.hasWeakLineDerivOn I).bilin_of_memLp
      (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) hp hp hq hq hpq hpq hpq (hξ.hasWeakLineDerivOn I)
      (fun K hK hKΩ => memLpLoc_iff.1 hJp K (hKΩ.trans Ω.coe_upperHalf_subset) hK)
      (fun K hK hKΩ => memLpLoc_iff.1 hDJI K (hKΩ.trans Ω.coe_upperHalf_subset) hK)
      (fun K hK hKΩ => memLpLoc_iff.1 hξq K (hKΩ.trans Ω.coe_upperHalf_subset) hK)
      (fun K hK hKΩ => memLpLoc_iff.1 hDξI K (hKΩ.trans Ω.coe_upperHalf_subset) hK)
  have hA := hDJI.memLpLoc_one_clm_apply hξq hpq
  have hB := hJp.memLpLoc_one_clm_apply hDξI hpq
  -- Integration by parts in `s`, and in `t` for `J ξ`, whose boundary term vanishes.
  have h1 := φ.setIntegral_im_pos_inner_fderiv_eq_neg (hξ.hasWeakLineDerivOn 1)
    (hξq.mono_exponent hq1) (hDξ1.mono_exponent hq1) (Or.inl (by simp))
  have hI := φ.setIntegral_im_pos_inner_fderiv_eq_neg hJξW
    (hJp.memLpLoc_one_clm_apply hξq hpq) (hA.add hB) (Or.inr ⟨hJξ, hφ⟩)
  have i3 := φ.integrableOn_im_pos_inner_of_memLpLoc hA
  have i4 := φ.integrableOn_im_pos_inner_of_memLpLoc (hSp.memLpLoc_one_clm_apply hξq hpq)
  have i5 := φ.integrableOn_im_pos_inner_of_memLpLoc (hDξ1.mono_exponent hq1)
  have i6 := φ.integrableOn_im_pos_inner_of_memLpLoc hB
  have i56 : IntegrableOn (fun z => ⟪(φ : ℂ → V) z, Dξ z 1⟫_ℝ +
      ⟪(φ : ℂ → V) z, J z (Dξ z I)⟫_ℝ) {z : ℂ | 0 < z.im} := i5.add i6
  simp only [inner_add_right] at hI ⊢
  rw [integral_add i3 i6] at hI
  rw [setIntegral_im_pos_inner_crFormalAdjoint_eq_terms hJp hDJp hSp hpq hξq φ,
    integral_add i56 i4, integral_add i5 i6, h1, hI]
  ring

/-- *Weak solutions up to the boundary with a weak derivative.* Under the hypotheses on {lean}`J`,
{lean}`DJ`, {lean}`S`, {lean}`ξ` and {lean}`Dξ` of
{name}`TauCeti.setIntegral_im_pos_inner_crFormalAdjoint_of_hasWeakFDerivOn` and the boundary
condition $`\langle \Lambda, J(s) \xi(s) \rangle = 0` on $`\mathbb{R} \cap \Omega`, the field
{lean}`ξ` is a weak solution up to the boundary of
$`\partial_s \xi + J \partial_t \xi + S \xi = \eta` exactly when
$`D\xi(1) + J(D\xi(I)) + S \xi = \eta` almost everywhere on $`\Omega \cap \{0 < t\}`. -/
theorem isWeakCRSolutionHalf_iff_ae (hpq : p⁻¹ + q⁻¹ ≤ 1) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hJ : HasWeakFDerivOn volume Ω.upperHalf J DJ)
    (hJp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J)
    (hDJp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) DJ)
    (hSp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) S)
    (hξ : HasWeakFDerivOn volume Ω.upperHalf ξ Dξ)
    (hξq : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ξ)
    (hDξq : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) Dξ)
    (hJξ : ContinuousOn (fun z => J z (ξ z)) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hΛ : ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v ∈ Λ, ⟪v, J s (ξ s)⟫_ℝ = 0) :
    IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η ↔
      ∀ᵐ z ∂volume.restrict (Ω.upperHalf : Set ℂ),
        Dξ z 1 + J z (Dξ z I) + S z (ξ z) = η z := by
  have hsub := Ω.coe_upperHalf_subset
  have hc : IsSobolevCRCoefficients p Ω.upperHalf J DJ S :=
    ⟨hJ, hJp.mono_set hsub, hDJp.mono_set hsub, hSp.mono_set hsub⟩
  refine ⟨fun h => (hc.isWeakCRSolution_iff_ae hpq hp hq hξ (hξq.mono_set hsub)
    (hDξq.mono_set hsub) (h.locallyIntegrableOn.mono_set hsub)).1 h.isWeakCRSolution,
    fun h => ?_⟩
  have hH : MeasurableSet {z : ℂ | 0 < z.im} := measurableSet_lt measurable_const measurable_im
  -- `η` agrees almost everywhere on `Ω ∩ {0 ≤ t}` with the left-hand side, since `ℝ` is null.
  have hη : LocallyIntegrableOn η ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
    have hq1 := ENNReal.inv_le_one.1 (le_add_self.trans hpq)
    refine (((((hDξq.clm_comp (ContinuousLinearMap.apply ℝ V 1)).mono_exponent hq1).add
      (hJp.memLpLoc_one_clm_apply (hDξq.clm_comp (ContinuousLinearMap.apply ℝ V I)) hpq)).add
      (hSp.memLpLoc_one_clm_apply hξq hpq)).locallyIntegrableOn le_rfl
      (Ω.isOpen.isLocallyClosed_inter_setOfPred_le_im 0)).congr ?_
    rw [Measure.restrict_congr_set (ae_eq_set_inter (by rfl) (Complex.setOf_le_im_ae_eq 0)),
      ← Opens.coe_upperHalf]
    exact h
  refine isWeakCRSolutionHalf_iff.2 ⟨hξq, hη, fun φ hφΛ => ⟨?_, ?_⟩⟩
  · exact integrableOn_im_pos_inner_crFormalAdjoint_of_memLpLoc hJp hDJp hSp hpq hξq φ
  · rw [setIntegral_im_pos_inner_crFormalAdjoint_of_hasWeakFDerivOn hpq hp hq hJ hJp hDJp hSp hξ
      hξq hDξq hJξ φ fun s hs => hΛ s hs _ (hφΛ s)]
    refine setIntegral_congr_ae hH ?_
    filter_upwards [ae_imp_of_ae_restrict h] with z hz hz0
    by_cases hzΩ : z ∈ (Ω : Set ℂ)
    · rw [hz (Opens.mem_upperHalf.2 ⟨hzΩ, hz0⟩)]
    · simp [image_eq_zero_of_notMem_tsupport fun h' => hzΩ (φ.tsupport_subset h')]

end TauCeti
