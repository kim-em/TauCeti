/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.Basic
public import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
public import TauCeti.Analysis.Sobolev.Local.Morrey.Higher
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Cokernel
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularity and vanishing of weak cokernel elements of the linearized Floer operator

Let $`u : \mathbb{R} \times \mathbb{R} \to V` be a map into a finite-dimensional symplectic vector
space $`V`, and let $`D_u \xi = \partial_s \xi + J(z, u) \partial_t \xi + C(z) \xi` be the
linearized Floer operator at $`u` ({name}`TauCeti.SymplecticForm.floerLinearization`, written in
this form by {name}`TauCeti.SymplecticForm.floerLinearization_eq_add`). The transversality argument
of {module}`TauCeti.Geometry.Symplectic.Floer.Transversality.Cokernel` shows that a $`C^1` covector
field $`\eta` annihilating the range of the universal linearized operator vanishes. A cokernel
element of a Sobolev realization of $`D_u` is a priori only an $`L^q` covector field annihilating
$`D_u \xi` for every test map $`\xi`, so before that argument applies it has to be shown to be
regular. This file proves that such an $`\eta` is as regular as the data allow, and then that weak
cokernel elements of the universal operator vanish.

*Regularity.* When $`J` and $`u` are $`C^{k+1}` and the Hamiltonians $`C^{k+2}`, the coefficient
$`C` is $`C^k` ({name}`TauCeti.SymplecticForm.contDiffAt_floerLinearizationCoeff`), and $`\eta` is
in $`W^{k+1,r}_{\mathrm{loc}}` for every finite $`r`
({forward}`TauCeti.SymplecticForm.memWkpLoc_succ_of_forall_integral_apply_floerLinearization_eq_zero`).
By Morrey's embedding its precise representative is $`C^k`
({forward (full := TauCeti.SymplecticForm.contDiffOn_preciseRepresentative_of_forall_integral_apply_floerLinearization_eq_zero)}`contDiffOn_preciseRepresentative_of_forall_integral_apply_floerLinearization_eq_zero`,
in the namespace {name}`TauCeti.SymplecticForm`), so $`\eta` agrees almost everywhere with a
covector field that is $`C^k` where the data are regular
({forward (full := TauCeti.SymplecticForm.exists_contDiffOn_ae_eq_of_forall_integral_apply_floerLinearization_eq_zero)}`exists_contDiffOn_ae_eq_of_forall_integral_apply_floerLinearization_eq_zero`).
The case $`k = 1` gives the $`C^1` regularity used by unique continuation in the transversality
argument.

The Sobolev classes $`W^{k,r}_{\mathrm{loc}}` of Tau Ceti live on $`\mathbb{C}`, so the regularity
statements read the domain through {forward_lean}`e = (Complex.equivRealProdCLM : ℂ ≃L[ℝ] ℝ × ℝ)`,
$`s + i t \mapsto (s, t)`, which carries Lebesgue measure to Lebesgue measure: it is Mathlib's
measure-preserving {name}`Complex.measurableEquivRealProd`
({name}`Complex.coe_measurableEquivRealProd_eq_equivRealProdCLM`). On an open set
$`\Omega \subseteq \mathbb{C}`, a test function $`\varphi` on $`\Omega` gives the test map
$`\xi = \varphi \circ e^{-1}` on $`\mathbb{R} \times \mathbb{R}`, and
$`D_u \xi(e(w)) = \partial_s \varphi(w) + J_c(w) \partial_t \varphi(w) + S_c(w) \varphi(w)` with
$`J_c(w) = J(e w, u(e w))` and $`S_c(w) = C(e w)`
({forward}`TauCeti.SymplecticForm.floerLinearization_comp_equivRealProdCLM_symm`). These
coefficients are $`C^{k+1}` and $`C^k`, so $`\eta \circ e` annihilates a real Cauchy–Riemann
operator with such coefficients, and the regularity of its annihilators
({name}`TauCeti.memWkpLoc_succ_of_forall_integral_apply_cauchyRiemann_eq_zero`) applies. No inner
product on $`V` is needed.

*Vanishing.* Replacing $`\eta` by its $`C^1` representative changes none of the integrals against
it, so each of the transversality arguments of
{module}`TauCeti.Geometry.Symplectic.Floer.Transversality.Cokernel` applies to a locally $`L^q`
covector field, $`q > 1`, once the data have one more derivative than there: Hamiltonian variations
on a core
({forward (full := TauCeti.SymplecticForm.ae_eq_zero_of_integral_floerLinearization_of_integral_floerOperator_add_sub)}`ae_eq_zero_of_integral_floerLinearization_of_integral_floerOperator_add_sub`),
variations of a frozen almost complex structure
({forward (full := TauCeti.SymplecticForm.ae_eq_zero_of_integral_floerLinearization_of_integral_deriv_floerOperator)}`ae_eq_zero_of_integral_floerLinearization_of_integral_deriv_floerOperator`),
periodic variations of $`J_t` along a Floer trajectory
({forward (full := TauCeti.SymplecticForm.ae_eq_zero_of_integral_floerLinearization_of_setIntegral_deriv_floerOperator)}`ae_eq_zero_of_integral_floerLinearization_of_setIntegral_deriv_floerOperator`),
and variations of $`J_t` along a Floer strip, or any band $`\mathbb{R} \times T` over an open
interval $`T`
({forward (full := TauCeti.SymplecticForm.ae_eq_zero_of_integral_floerLinearization_of_setIntegral_deriv_floerOperator_timeDependent)}`ae_eq_zero_of_integral_floerLinearization_of_setIntegral_deriv_floerOperator_timeDependent`),
all in the namespace {name}`TauCeti.SymplecticForm`. In each case $`\eta = 0` almost everywhere, on
the band in the last case, where the annihilation of the range of $`D_u` is used only for the
regularity of $`\eta`. The surjectivity of the universal operator on $`L^2` of the cylinder that
follows from this, given closed range of finite codimension, is
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Transversality.Surjective")}`TauCeti.SymplecticForm.range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top`
in the namespace {name}`TauCeti.SymplecticForm`, in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Transversality.Surjective`.

## Main results

* {forward}`TauCeti.SymplecticForm.floerLinearization_comp_equivRealProdCLM_symm`: the linearized
  Floer operator of $`\varphi \circ e^{-1}` in the coordinate of $`\mathbb{C}`.
* {forward}`TauCeti.SymplecticForm.memWkpLoc_succ_of_forall_integral_apply_floerLinearization_eq_zero`:
  a locally $`L^q` ($`q > 1`) covector field annihilating $`D_u` on test maps is in
  $`W^{k+1,r}_{\mathrm{loc}}` for every finite $`r`.
* {forward (full := TauCeti.SymplecticForm.contDiffOn_preciseRepresentative_of_forall_integral_apply_floerLinearization_eq_zero)}`contDiffOn_preciseRepresentative_of_forall_integral_apply_floerLinearization_eq_zero`
  and
  {forward (full := TauCeti.SymplecticForm.exists_contDiffOn_ae_eq_of_forall_integral_apply_floerLinearization_eq_zero)}`exists_contDiffOn_ae_eq_of_forall_integral_apply_floerLinearization_eq_zero`,
  in the namespace {name}`TauCeti.SymplecticForm`: such a covector field has a $`C^k`
  representative.
* {forward (full := TauCeti.SymplecticForm.ae_eq_zero_of_integral_floerLinearization_of_integral_floerOperator_add_sub)}`ae_eq_zero_of_integral_floerLinearization_of_integral_floerOperator_add_sub`,
  {forward (full := TauCeti.SymplecticForm.ae_eq_zero_of_integral_floerLinearization_of_integral_deriv_floerOperator)}`ae_eq_zero_of_integral_floerLinearization_of_integral_deriv_floerOperator`,
  {forward (full := TauCeti.SymplecticForm.ae_eq_zero_of_integral_floerLinearization_of_setIntegral_deriv_floerOperator)}`ae_eq_zero_of_integral_floerLinearization_of_setIntegral_deriv_floerOperator`
  and, along a Floer strip,
  {forward (full := TauCeti.SymplecticForm.ae_eq_zero_of_integral_floerLinearization_of_setIntegral_deriv_floerOperator_timeDependent)}`ae_eq_zero_of_integral_floerLinearization_of_setIntegral_deriv_floerOperator_timeDependent`,
  in the namespace {name}`TauCeti.SymplecticForm`: weak cokernel elements of the universal operator
  vanish.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1 (the cokernel of the universal operator)
  and Appendix B.4 (Proposition B.4.9, elliptic regularity of weak solutions).
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Complex Set Function Filter Topology
open scoped Distributions ENNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}

/-- *The linearized Floer operator in the coordinate of $`\mathbb{C}`.* For
$`\varphi : \mathbb{C} \to V` and {forward_lean}`e = Complex.equivRealProdCLM`, the linearized Floer
operator of $`\varphi \circ e^{-1}` at $`e(w)` is the real Cauchy–Riemann operator
$`\partial_s + J(e(w), u(e(w))) \partial_t + C(e(w))` applied to {lean}`φ` at {lean}`w`, where
$`\partial_s \varphi = d\varphi(1)`, $`\partial_t \varphi = d\varphi(i)` and $`C` is
{name}`TauCeti.SymplecticForm.floerLinearizationCoeff`. -/
theorem floerLinearization_comp_equivRealProdCLM_symm (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (φ : ℂ → V) (w : ℂ) :
    ω.floerLinearization J Ks Kt u (φ ∘ equivRealProdCLM.symm) (equivRealProdCLM w) =
      fderiv ℝ φ w 1 + J (equivRealProdCLM w) (u (equivRealProdCLM w)) (fderiv ℝ φ w I) +
        ω.floerLinearizationCoeff J Ks Kt u (equivRealProdCLM w) (φ w) := by
  rw [floerLinearization_eq_add, ContinuousLinearEquiv.comp_right_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, comp_apply, equivRealProdCLM_symm_stdComplexLineReal,
    equivRealProdCLM_symm_stdComplexLineImag]

/-- *Weak cokernel elements of the linearized Floer operator are $`W^{k+1,r}_{\mathrm{loc}}`.* Let
$`\Omega \subseteq \mathbb{C}` be open and {forward_lean}`e = Complex.equivRealProdCLM`. Suppose
that over $`e '' \Omega` the map {lean}`u` is $`C^{k+1}`, the almost complex structure {lean}`J` is
$`C^{k+1}` and squares to $`-1` along {lean}`u`, and the Hamiltonians {lean}`Ks`, {lean}`Kt` are
$`C^{k+2}`. Let {lean}`η` be a covector field with $`\eta \circ e` locally $`L^q` on {lean}`Ω` for
some $`q > 1`, annihilating $`D_u \xi` under the pairing $`\int \eta(\cdot)` for every smooth
compactly supported $`\xi` supported over {lean}`Ω`. Then $`\eta \circ e` is in
$`W^{k+1,r}_{\mathrm{loc}}(\Omega)` for every finite {lean}`r`. -/
theorem memWkpLoc_succ_of_forall_integral_apply_floerLinearization_eq_zero {Ω : Opens ℂ}
    {k : ℕ}
    (hJ : ∀ w ∈ Ω, ContDiffAt ℝ (k + 1) (uncurry J) (equivRealProdCLM w, u (equivRealProdCLM w)))
    (hKs : ∀ w ∈ Ω,
      ContDiffAt ℝ (k + 2) (uncurry Ks) (equivRealProdCLM w, u (equivRealProdCLM w)))
    (hKt : ∀ w ∈ Ω,
      ContDiffAt ℝ (k + 2) (uncurry Kt) (equivRealProdCLM w, u (equivRealProdCLM w)))
    (hu : ∀ w ∈ Ω, ContDiffAt ℝ (k + 1) u (equivRealProdCLM w))
    (hJ2 : ∀ w ∈ Ω, J (equivRealProdCLM w) (u (equivRealProdCLM w)) *
      J (equivRealProdCLM w) (u (equivRealProdCLM w)) = -1)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} {q : ℝ≥0∞} (hq : 1 < q)
    (hη : MemLpLoc q Ω fun w ↦ η (equivRealProdCLM w))
    (hηD : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ equivRealProdCLM.symm ⁻¹' Ω →
        ∫ z, η z (ω.floerLinearization J Ks Kt u ξ z) = 0)
    {r : ℝ≥0∞} (hr_top : r ≠ ⊤) :
    MemWkpLoc r Ω (k + 1) fun w ↦ η (equivRealProdCLM w) := by
  set e : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  -- The coefficients of `D_u` in the coordinate of `ℂ`.
  have hg (w : ℂ) (hw : w ∈ Ω) : ContDiffAt ℝ (k + 1) (fun w ↦ (e w, u (e w))) w :=
    e.contDiff.contDiffAt.prodMk ((hu w hw).comp w e.contDiff.contDiffAt)
  have hJc : ContDiffOn ℝ (k + 1) (fun w ↦ J (e w) (u (e w))) Ω := fun w hw ↦
    ((hJ w hw).comp (f := fun w ↦ (e w, u (e w))) w (hg w hw)).contDiffWithinAt
  have hSc : ContDiffOn ℝ k (fun w ↦ ω.floerLinearizationCoeff J Ks Kt u (e w)) Ω := fun w hw ↦
    ((ω.contDiffAt_floerLinearizationCoeff (hJ w hw) (hKs w hw) (hKt w hw) (hu w hw)).comp w
      e.contDiff.contDiffAt).contDiffWithinAt
  refine memWkpLoc_succ_of_forall_integral_apply_cauchyRiemann_eq_zero hJc hSc hJ2 hq hη
    (fun φ ↦ ?_) hr_top
  -- A test function `φ` on `Ω` gives the test map `φ ∘ e⁻¹` supported over `Ω`.
  set U : Opens (ℝ × ℝ) := ⟨e.symm ⁻¹' Ω, Ω.isOpen.preimage e.symm.continuous⟩
  have hmaps : MapsTo e Ω U := fun w hw ↦ by simpa [U] using hw
  set ψ : 𝓓(U, V) := e.transportTestFunction ℝ hmaps φ
  have hψ : (ψ : ℝ × ℝ → V) = (φ : ℂ → V) ∘ e.symm := funext fun y ↦ by simp [ψ]
  have h := hηD ψ ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset
  rw [← volume_preserving_equiv_real_prod.integral_comp measurableEquivRealProd.measurableEmbedding,
    coe_measurableEquivRealProd_eq_equivRealProdCLM, hψ] at h
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ congrArg (η (e w))
    (floerLinearization_comp_equivRealProdCLM_symm ω J Ks Kt u _ w).symm)

/-- *Weak cokernel elements of the linearized Floer operator are $`C^k`.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.memWkpLoc_succ_of_forall_integral_apply_floerLinearization_eq_zero`,
the precise representative of $`\eta \circ e`, which agrees with $`\eta \circ e` almost everywhere
on {lean}`Ω` ({name}`TauCeti.MemLpLoc.ae_eq_preciseRepresentative`), is $`C^k` on {lean}`Ω`; for
$`k = 0` it is continuous. -/
theorem contDiffOn_preciseRepresentative_of_forall_integral_apply_floerLinearization_eq_zero
    {Ω : Opens ℂ} {k : ℕ}
    (hJ : ∀ w ∈ Ω, ContDiffAt ℝ (k + 1) (uncurry J) (equivRealProdCLM w, u (equivRealProdCLM w)))
    (hKs : ∀ w ∈ Ω,
      ContDiffAt ℝ (k + 2) (uncurry Ks) (equivRealProdCLM w, u (equivRealProdCLM w)))
    (hKt : ∀ w ∈ Ω,
      ContDiffAt ℝ (k + 2) (uncurry Kt) (equivRealProdCLM w, u (equivRealProdCLM w)))
    (hu : ∀ w ∈ Ω, ContDiffAt ℝ (k + 1) u (equivRealProdCLM w))
    (hJ2 : ∀ w ∈ Ω, J (equivRealProdCLM w) (u (equivRealProdCLM w)) *
      J (equivRealProdCLM w) (u (equivRealProdCLM w)) = -1)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} {q : ℝ≥0∞} (hq : 1 < q)
    (hη : MemLpLoc q Ω fun w ↦ η (equivRealProdCLM w))
    (hηD : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ equivRealProdCLM.symm ⁻¹' Ω →
        ∫ z, η z (ω.floerLinearization J Ks Kt u ξ z) = 0) :
    ContDiffOn ℝ k (MeasureTheory.preciseRepresentative volume fun w ↦ η (equivRealProdCLM w))
      Ω := by
  have hW := memWkpLoc_succ_of_forall_integral_apply_floerLinearization_eq_zero hJ hKs hKt hu hJ2
    hq hη hηD (r := 3) (by simp)
  have h3 : (2 : ℝ≥0∞) < 3 := by norm_num
  exact hW.contDiffOn_of_continuousOn h3
    ((hW.of_le le_add_self).continuousOn_preciseRepresentative h3)
    (hW.memLpLoc.ae_eq_preciseRepresentative (by norm_num))

/-- *Weak cokernel elements agree almost everywhere with $`C^k` fields.* Let
$`\Omega \subseteq \mathbb{R} \times \mathbb{R}` be open. Suppose that over {lean}`Ω` the map
{lean}`u` is $`C^{k+1}`, the almost complex structure {lean}`J` is $`C^{k+1}` and squares to $`-1`
along {lean}`u`, and the Hamiltonians {lean}`Ks`, {lean}`Kt` are $`C^{k+2}`. Let {lean}`η` be a
locally $`L^q` covector field on {lean}`Ω`, $`q > 1`, annihilating $`D_u \xi` under the pairing
$`\int \eta(\cdot)` for every smooth compactly supported $`\xi` supported in {lean}`Ω`. Then
{lean}`η` agrees almost everywhere on $`\mathbb{R} \times \mathbb{R}` with a covector field that is
$`C^k` on {lean}`Ω`. -/
theorem exists_contDiffOn_ae_eq_of_forall_integral_apply_floerLinearization_eq_zero
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {k : ℕ}
    (hJ : ∀ z ∈ Ω, ContDiffAt ℝ (k + 1) (uncurry J) (z, u z))
    (hKs : ∀ z ∈ Ω, ContDiffAt ℝ (k + 2) (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ Ω, ContDiffAt ℝ (k + 2) (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ Ω, ContDiffAt ℝ (k + 1) u z) (hJ2 : ∀ z ∈ Ω, J z (u z) * J z (u z) = -1)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} {q : ℝ≥0∞} (hq : 1 < q) (hη : MemLpLoc q Ω η)
    (hηD : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
      ∫ z, η z (ω.floerLinearization J Ks Kt u ξ z) = 0) :
    ∃ η' : ℝ × ℝ → V →L[ℝ] ℝ, ContDiffOn ℝ k η' Ω ∧ η =ᵐ[volume] η' := by
  classical
  set e : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set Ωc : Opens ℂ := ⟨e ⁻¹' Ω, hΩ.preimage e.continuous⟩
  -- Instance search does not see `volume` on `ℝ × ℝ` as a product measure.
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hηc : MemLpLoc q Ωc fun w ↦ η (e w) := (e.memLpLoc_comp_right_iff volume volume).2 hη
  have hg := contDiffOn_preciseRepresentative_of_forall_integral_apply_floerLinearization_eq_zero
    (Ω := Ωc) (fun w hw ↦ hJ _ hw) (fun w hw ↦ hKs _ hw) (fun w hw ↦ hKt _ hw) (fun w hw ↦ hu _ hw)
    (fun w hw ↦ hJ2 _ hw) hq hηc fun ξ hξ hξc hξΩ ↦
      hηD ξ hξ hξc (hξΩ.trans fun z hz ↦ by simpa [Ωc, e] using hz)
  set g := MeasureTheory.preciseRepresentative volume fun w ↦ η (e w)
  -- On `Ω` the field is the precise representative read through `e⁻¹`, elsewhere it is `η`.
  refine ⟨fun z ↦ if z ∈ Ω then g (e.symm z) else η z, ?_, ?_⟩
  · refine (hg.comp e.symm.contDiff.contDiffOn fun z hz ↦ ?_).congr fun z hz ↦ by simp [hz]
    simpa [Ωc, e] using hz
  · -- `η ∘ e = g` almost everywhere on `e⁻¹ Ω`, read on `ℝ × ℝ` through `e⁻¹`.
    have hae : ∀ᵐ w ∂volume, w ∈ Ωc → η (e w) = g w :=
      (ae_restrict_iff' Ωc.isOpen.measurableSet).1
        (hηc.ae_eq_preciseRepresentative hq.le)
    have he : MeasurePreserving e.symm volume volume :=
      Complex.measurePreserving_equivRealProdCLM_symm
    filter_upwards [he.quasiMeasurePreserving.ae hae] with z hz
    rw [e.apply_symm_apply] at hz
    split_ifs with hzΩ
    · exact hz (by simpa only [Ωc, Opens.mem_mk, Set.mem_preimage, e.apply_symm_apply] using hzΩ)
    · rfl

section Vanishing

/-! ### Weak cokernel elements of the universal operator vanish

The transversality arguments of {module}`TauCeti.Geometry.Symplectic.Floer.Transversality.Cokernel`
take a covector field that is $`C^1` on the plane, or in the strip case continuous on the band
$`\mathbb{R} \times T` and $`C^1` there. Applied to the $`C^1` representative of a weak cokernel
element, they show that a locally $`L^q` covector field annihilating the range of the universal
linearized operator vanishes almost everywhere, on the band in the strip case, once the data have
one more derivative than the classical statements ask for. -/

variable {U : Set (ℝ × ℝ)} {η : ℝ × ℝ → V →L[ℝ] ℝ} {q : ℝ≥0∞}

omit [FiniteDimensional ℝ V] in
/-- Integrals against two covector fields that agree almost everywhere agree. -/
private theorem integral_apply_congr {η' : ℝ × ℝ → V →L[ℝ] ℝ} {μ : Measure (ℝ × ℝ)}
    (hae : η =ᵐ[μ] η') (X : ℝ × ℝ → V) : ∫ z, η' z (X z) ∂μ = ∫ z, η z (X z) ∂μ :=
  integral_congr_ae (hae.mono fun z hz ↦ congrArg (fun f : V →L[ℝ] ℝ ↦ f (X z)) hz.symm)

/-- The smoothness orders $`1 + 1` and $`1 + 2` of the regularity results at $`k = 1`. -/
private theorem one_add_one_eq_two' : ((1 : ℕ) : WithTop ℕ∞) + 1 = 2 := by norm_num

private theorem one_add_two_eq_three' : ((1 : ℕ) : WithTop ℕ∞) + 2 = 3 := by norm_num

/-- *Hamiltonian variations on a core kill the weak cokernel of the universal operator.* Let
{lean}`J` be $`C^2` and the Hamiltonians $`K_s`, $`K_t` be $`C^3` near the graph of a map {lean}`u`,
$`C^2` over a connected open set {lean}`Ω`, with $`J(z, u z)^2 = -1` on {lean}`Ω`. Let {lean}`η` be
a locally $`L^q` covector field on {lean}`Ω`, $`q > 1`, annihilating $`D_u \xi` for every smooth
test map $`\xi` compactly supported in {lean}`Ω`, and annihilating the change of the Floer operator
under every smooth compactly supported variation $`\delta K` of $`K_s` supported in a neighbourhood
{lean}`W` of the graph of {lean}`u` over a nonempty open set $`U \subseteq \Omega`. Then $`\eta = 0`
almost everywhere on {lean}`Ω`. This is the weak form of
{name}`TauCeti.SymplecticForm.eqOn_zero_of_integral_floerLinearization_of_integral_floerOperator_add_sub`.
-/
theorem ae_eq_zero_of_integral_floerLinearization_of_integral_floerOperator_add_sub
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hJ : ∀ z ∈ Ω, ContDiffAt ℝ 2 (uncurry J) (z, u z))
    (hJJ : ∀ z ∈ Ω, J z (u z) ∘L J z (u z) = -ContinuousLinearMap.id ℝ V)
    (hKs : ∀ z ∈ Ω, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ Ω, ContDiffAt ℝ 3 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ Ω, ContDiffAt ℝ 2 u z)
    (hq : 1 < q) (hη : MemLpLoc q Ω η)
    (hD : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
      ∫ z, η z (ω.floerLinearization J Ks Kt u ξ z) = 0)
    (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω) {W : Set ((ℝ × ℝ) × V)}
    (hW : ∀ z ∈ U, W ∈ 𝓝 (z, u z))
    (hK : ∀ δK : ℝ × ℝ → V → ℝ, ContDiff ℝ (⊤ : ℕ∞) (uncurry δK) →
      HasCompactSupport (uncurry δK) → tsupport (uncurry δK) ⊆ W →
        ∫ z, η z (ω.floerOperator J (fun w y ↦ Ks w y + δK w y) Kt u z -
          ω.floerOperator J Ks Kt u z) = 0) :
    η =ᵐ[volume.restrict Ω] 0 := by
  obtain ⟨η', hη', hae⟩ :=
    exists_contDiffOn_ae_eq_of_forall_integral_apply_floerLinearization_eq_zero hΩ (k := 1)
      (one_add_one_eq_two' ▸ hJ) (one_add_two_eq_three' ▸ hKs) (one_add_two_eq_three' ▸ hKt)
      (one_add_one_eq_two' ▸ hu)
    (fun z hz ↦ by rw [ContinuousLinearMap.mul_def, hJJ z hz, ContinuousLinearMap.one_def]) hq hη hD
  have h0 := eqOn_zero_of_integral_floerLinearization_of_integral_floerOperator_add_sub hΩ hΩc
    (fun z hz ↦ (hJ z hz).of_le one_le_two) hJJ (fun z hz ↦ (hKs z hz).of_le (by norm_num))
    (fun z hz ↦ (hKt z hz).of_le (by norm_num))
    (fun z hz ↦ ((hu z hz).of_le one_le_two).contDiffWithinAt) (by simpa using hη')
    (fun ξ hξ hξc hξΩ ↦ (integral_apply_congr hae _).trans (hD ξ hξ hξc hξΩ)) hU hUne hUΩ hW
    fun δK h₁ h₂ h₃ ↦ (integral_apply_congr hae _).trans (hK δK h₁ h₂ h₃)
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
  rw [hz, h0 hzΩ, Pi.zero_apply]

/-- *Variations of a frozen almost complex structure kill the weak cokernel of the universal
operator.* Let {lean}`J` be a $`C^n` family of complex structures preserving {lean}`ω`, with
$`2 \le n`, frozen in the sense that it does not depend on the domain point, and let the
Hamiltonians $`K_s`, $`K_t` be $`C^3` near the graph of a map {lean}`u`, $`C^2` over a connected
open set {lean}`Ω`. Let {lean}`η` be a locally $`L^q` covector field on {lean}`Ω`, $`q > 1`,
annihilating $`D_u \xi` for every smooth test map $`\xi` compactly supported in {lean}`Ω`. Suppose
that on a nonempty open set $`U \subseteq \Omega`, every point $`z` is an injective point of
{lean}`u`, with {lean}`J` tamed by {lean}`ω` at $`u(z)` and $`\partial_t u - X_{K_t} \ne 0` at $`z`,
and that {lean}`η` annihilates the derivative of the Floer operator along $`J + \tau Y` for every
compactly supported $`C^n` field $`Y` of compatible variations of {lean}`J` supported in a
neighbourhood {lean}`W` of $`u(U)`. Then $`\eta = 0` almost everywhere on {lean}`Ω`. This is the
weak form of
{name}`TauCeti.SymplecticForm.eqOn_zero_of_integral_floerLinearization_of_integral_deriv_floerOperator`.
-/
theorem ae_eq_zero_of_integral_floerLinearization_of_integral_deriv_floerOperator {n : ℕ∞}
    {J : V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ n fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) (hn : 2 ≤ n)
    (hJω : ∀ x, ω.Invariant (J x)) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hKs : ∀ z ∈ Ω, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ Ω, ContDiffAt ℝ 3 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ Ω, ContDiffAt ℝ 2 u z)
    (hq : 1 < q) (hη : MemLpLoc q Ω η)
    (hD : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
      ∫ z, η z (ω.floerLinearization (fun _ x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap)
        Ks Kt u ξ z) = 0)
    (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω) (hJ₀ : ∀ z ∈ U, ω.Tames (J (u z)))
    (hinj : ∀ z ∈ U, (𝓝 (u z)).comap u ≤ 𝓝 z)
    (hξ₀ : ∀ z ∈ U, fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (Kt z) (u z) ≠ 0)
    {W : Set V} (hW : ∀ z ∈ U, W ∈ 𝓝 (u z))
    (hY : ∀ Y : V → V →L[ℝ] V, ContDiff ℝ n Y → HasCompactSupport Y → tsupport Y ⊆ W →
      (∀ x, (Y x : Module.End ℝ V) ∈ ω.compatibleTangentSpace (J x)) →
        ∫ z, η z (deriv (fun τ : ℝ ↦ ω.floerOperator
          (fun _ x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap + τ • Y x) Ks Kt u z)
            0) = 0) :
    η =ᵐ[volume.restrict Ω] 0 := by
  have hJ2 : ContDiff ℝ 2
      (uncurry fun (_ : ℝ × ℝ) x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) :=
    (hJ.of_le (WithTop.coe_le_coe.2 hn)).comp contDiff_snd
  obtain ⟨η', hη', hae⟩ :=
    exists_contDiffOn_ae_eq_of_forall_integral_apply_floerLinearization_eq_zero hΩ (k := 1)
      (fun _ _ ↦ (one_add_one_eq_two' ▸ hJ2).contDiffAt) (one_add_two_eq_three' ▸ hKs)
      (one_add_two_eq_three' ▸ hKt) (one_add_one_eq_two' ▸ hu) (fun z _ ↦ by ext v; simp) hq hη
      hD
  have h0 := eqOn_zero_of_integral_floerLinearization_of_integral_deriv_floerOperator hJ
    (one_le_two.trans hn) hJω hΩ hΩc (fun z hz ↦ (hKs z hz).of_le (by norm_num))
    (fun z hz ↦ (hKt z hz).of_le (by norm_num))
    (fun z hz ↦ ((hu z hz).of_le one_le_two).contDiffWithinAt) (by simpa using hη')
    (fun ξ hξ hξc hξΩ ↦ (integral_apply_congr hae _).trans (hD ξ hξ hξc hξΩ)) hU hUne hUΩ hJ₀
    hinj hξ₀ hW fun Y h₁ h₂ h₃ h₄ ↦ (integral_apply_congr hae _).trans (hY Y h₁ h₂ h₃ h₄)
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
  rw [hz, h0 hzΩ, Pi.zero_apply]

/-- *Periodic variations of $`J_t` kill the weak cokernel of the universal operator along a Floer
trajectory* (Floer, Hofer and Salamon). Let $`J(t, x)` be a $`C^n` family of complex structures
preserving {lean}`ω`, with $`2 \le n`, of period one in the time $`t` and tamed by {lean}`ω` along
{lean}`u`, and let {lean}`u` be a nonstationary $`C^2` solution of the Floer equation
$`\partial_s u + J_t(u)(\partial_t u - X_{H_t}(u)) = 0` for a $`C^3` Hamiltonian {lean}`H`. Suppose
that $`u(s, t)` tends to $`xm(t_0)` and $`xp(t_0)`, for continuous loops {lean}`xm` and {lean}`xp`,
as $`s \to -\infty` and $`s \to +\infty` and $`t \to t_0`. Let {lean}`η` be a locally $`L^q`
covector field, $`q > 1`, annihilating $`D_u \xi` for every smooth compactly supported test map
$`\xi`, and annihilating, over the strip $`\mathbb{R} \times (0, 1)`, the derivative of the Floer
operator along $`J + \tau Y` for every $`C^n` field $`Y` of period one in time, vanishing for $`x`
outside a compact set, with $`Y(t, x)` in the compatible tangent space of $`J(t, x)`. Then
$`\eta = 0` almost everywhere. This is the weak form of
{name}`TauCeti.SymplecticForm.eq_zero_of_integral_floerLinearization_of_setIntegral_deriv_floerOperator`.
-/
theorem ae_eq_zero_of_integral_floerLinearization_of_setIntegral_deriv_floerOperator {n : ℕ∞}
    {J : ℝ × V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ n fun p ↦ LinearMap.toContinuousLinearMap (J p).toLinearMap) (hn : 2 ≤ n)
    (hJω : ∀ p, ω.Invariant (J p)) (hJper : ∀ t x, J (t + 1, x) = J (t, x))
    (hJ₀ : ∀ z, ω.Tames (J (z.2, u z))) {H : ℝ → V → ℝ} (hH : ContDiff ℝ 3 (uncurry H))
    (hu : ContDiff ℝ 2 u)
    (hF : ∀ z, ω.floerOperator
      (fun z x ↦ LinearMap.toContinuousLinearMap (J (z.2, x)).toLinearMap) (fun _ _ ↦ 0)
        (fun z ↦ H z.2) u z = 0)
    (hne : ∃ z, fderiv ℝ u z stdComplexLineReal ≠ 0) {xm xp : ℝ → V} (hxm : Continuous xm)
    (hxp : Continuous xp) (hm : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (xm t)))
    (hp : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (xp t))) (hq : 1 < q) (hη : MemLpLoc q univ η)
    (hD : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ →
      ∫ z, η z (ω.floerLinearization
        (fun z x ↦ LinearMap.toContinuousLinearMap (J (z.2, x)).toLinearMap) (fun _ _ ↦ 0)
          (fun z ↦ H z.2) u ξ z) = 0)
    (hY : ∀ Y : ℝ × V → V →L[ℝ] V, ContDiff ℝ n Y → (∀ t x, Y (t + 1, x) = Y (t, x)) →
      (∀ᶠ p in comap Prod.snd (cocompact V), Y p = 0) →
      (∀ p, (Y p : Module.End ℝ V) ∈ ω.compatibleTangentSpace (J p)) →
        ∫ z in univ ×ˢ Ioo 0 1, η z (deriv (fun τ : ℝ ↦ ω.floerOperator
          (fun z x ↦ LinearMap.toContinuousLinearMap (J (z.2, x)).toLinearMap + τ • Y (z.2, x))
            (fun _ _ ↦ 0) (fun z ↦ H z.2) u z) 0) = 0) :
    η =ᵐ[volume] 0 := by
  have hg : ContDiff ℝ 3 fun p : (ℝ × ℝ) × V ↦ (p.1.2, p.2) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have hJ2 : ContDiff ℝ 2
      (uncurry fun (z : ℝ × ℝ) x ↦ LinearMap.toContinuousLinearMap (J (z.2, x)).toLinearMap) :=
    (hJ.of_le (WithTop.coe_le_coe.2 hn)).comp (hg.of_le (by norm_num))
  have hH' : ContDiff ℝ 3 (uncurry fun (z : ℝ × ℝ) ↦ H z.2) := hH.comp hg
  obtain ⟨η', hη', hae⟩ :=
    exists_contDiffOn_ae_eq_of_forall_integral_apply_floerLinearization_eq_zero isOpen_univ
      (k := 1) (fun _ _ ↦ (one_add_one_eq_two' ▸ hJ2).contDiffAt) (fun _ _ ↦ contDiffAt_const)
      (fun _ _ ↦ (one_add_two_eq_three' ▸ hH').contDiffAt)
      (fun _ _ ↦ (one_add_one_eq_two' ▸ hu).contDiffAt) (fun z _ ↦ by ext v; simp) hq hη
      fun ξ hξ hξc _ ↦ hD ξ hξ hξc
  have h0 := eq_zero_of_integral_floerLinearization_of_setIntegral_deriv_floerOperator hJ
    (one_le_two.trans hn) hJω hJper hJ₀ (hH.of_le (by norm_num)) hu hF hne hxm hxp hm hp
    (contDiffOn_univ.1 (by simpa using hη'))
    (fun ξ hξ hξc ↦ (integral_apply_congr hae _).trans (hD ξ hξ hξc))
    fun Y h₁ h₂ h₃ h₄ ↦ (integral_apply_congr (ae_restrict_of_ae hae) _).trans (hY Y h₁ h₂ h₃ h₄)
  exact hae.mono fun z hz ↦ by rw [hz, h0, Pi.zero_apply]

/-- *Variations of $`J_t` kill the weak cokernel of the universal operator along a Floer strip.* Let
$`T \subseteq \mathbb{R}` be open and preconnected, such as the interval $`(0, 1)` of a strip. Let
$`J(t, x)` be a $`C^n` family of complex structures preserving {lean}`ω`, with $`2 \le n`, tamed by
{lean}`ω` along {lean}`u` over the band $`\mathbb{R} \times T`, and let {lean}`u` be a map, $`C^2`
on the band, solving the Floer equation $`\partial_s u + J_t(u)(\partial_t u - X_{H_t}(u)) = 0`
there, for a $`C^3` Hamiltonian {lean}`H`, and not stationary there, with limits {lean}`xm` and
{lean}`xp` continuous on {lean}`T` along its ends. Let {lean}`η` be a locally $`L^q` covector field
on the band, $`q > 1`, annihilating $`D_u \xi` for every smooth test map $`\xi` compactly supported
in the band, and annihilating over the band the derivative of the Floer operator along $`J + \tau Y`
for every compactly supported $`C^n` field $`Y` supported in $`T \times V` and tangent to the
compatible structures. Then $`\eta = 0` almost everywhere on the band. This is the weak form of
{name}`SymplecticForm.eqOn_zero_of_setIntegral_apply_deriv_floerOperator_timeDependent_eq_zero`. -/
theorem ae_eq_zero_of_integral_floerLinearization_of_setIntegral_deriv_floerOperator_timeDependent
    {n : ℕ∞} {J : ℝ × V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ n fun p ↦ LinearMap.toContinuousLinearMap (J p).toLinearMap) (hn : 2 ≤ n)
    (hJω : ∀ p, ω.Invariant (J p)) {T : Set ℝ} (hT : IsOpen T) (hTc : IsPreconnected T)
    (hJ₀ : ∀ z ∈ univ ×ˢ T, ω.Tames (J (z.2, u z))) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 3 (uncurry H)) (hu : ContDiffOn ℝ 2 u (univ ×ˢ T))
    (hF : ∀ z ∈ univ ×ˢ T, ω.floerOperator
      (fun z x ↦ LinearMap.toContinuousLinearMap (J (z.2, x)).toLinearMap) (fun _ _ ↦ 0)
        (fun z ↦ H z.2) u z = 0)
    (hne : ∃ z ∈ univ ×ˢ T, fderiv ℝ u z stdComplexLineReal ≠ 0) {xm xp : ℝ → V}
    (hxm : ContinuousOn xm T) (hxp : ContinuousOn xp T)
    (hm : ∀ t ∈ T, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (xm t)))
    (hp : ∀ t ∈ T, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (xp t))) (hq : 1 < q)
    (hη : MemLpLoc q (univ ×ˢ T) η)
    (hD : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ → tsupport ξ ⊆ univ ×ˢ T →
      ∫ z, η z (ω.floerLinearization
        (fun z x ↦ LinearMap.toContinuousLinearMap (J (z.2, x)).toLinearMap) (fun _ _ ↦ 0)
          (fun z ↦ H z.2) u ξ z) = 0)
    (hY : ∀ Y : ℝ × V → V →L[ℝ] V, ContDiff ℝ n Y → HasCompactSupport Y →
      tsupport Y ⊆ T ×ˢ univ → (∀ p, (Y p : Module.End ℝ V) ∈ ω.compatibleTangentSpace (J p)) →
        ∫ z in univ ×ˢ T, η z (deriv (fun τ : ℝ ↦ ω.floerOperator
          (fun z x ↦ LinearMap.toContinuousLinearMap (J (z.2, x)).toLinearMap + τ • Y (z.2, x))
            (fun _ _ ↦ 0) (fun z ↦ H z.2) u z) 0) = 0) :
    η =ᵐ[volume.restrict (univ ×ˢ T)] 0 := by
  have hB : IsOpen (univ ×ˢ T : Set (ℝ × ℝ)) := isOpen_univ.prod hT
  have hg : ContDiff ℝ 3 fun p : (ℝ × ℝ) × V ↦ (p.1.2, p.2) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have hJ2 : ContDiff ℝ 2
      (uncurry fun (z : ℝ × ℝ) x ↦ LinearMap.toContinuousLinearMap (J (z.2, x)).toLinearMap) :=
    (hJ.of_le (WithTop.coe_le_coe.2 hn)).comp (hg.of_le (by norm_num))
  have hH' : ContDiff ℝ 3 (uncurry fun (z : ℝ × ℝ) ↦ H z.2) := hH.comp hg
  -- `η` agrees almost everywhere with a covector field `η'` that is `C¹` on the band.
  obtain ⟨η', hη', hae⟩ :=
    exists_contDiffOn_ae_eq_of_forall_integral_apply_floerLinearization_eq_zero hB
      (k := 1) (fun _ _ ↦ (one_add_one_eq_two' ▸ hJ2).contDiffAt) (fun _ _ ↦ contDiffAt_const)
      (fun _ _ ↦ (one_add_two_eq_three' ▸ hH').contDiffAt)
      (fun _ hz ↦ (one_add_one_eq_two' ▸ hu).contDiffAt (hB.mem_nhds hz))
      (fun z _ ↦ by ext v; simp) hq hη hD
  have h0 := eqOn_zero_of_setIntegral_apply_deriv_floerOperator_timeDependent_eq_zero hJ
    (one_le_two.trans hn) hJω hT hTc hJ₀ (hH.of_le (by norm_num)) hu hF hne hxm hxp hm hp
    hη'.continuousOn
    fun Y h₁ h₂ h₃ h₄ ↦ (integral_apply_congr (ae_restrict_of_ae hae) _).trans (hY Y h₁ h₂ h₃ h₄)
  exact (ae_restrict_iff' hB.measurableSet).2 (hae.mono fun z hz hzB ↦ by
    rw [hz, h0 hzB, Pi.zero_apply])

end Vanishing

end TauCeti.SymplecticForm
