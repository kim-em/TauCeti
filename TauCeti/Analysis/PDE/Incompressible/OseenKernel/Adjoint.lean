/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Basic
public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Convolution
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Analysis.PDE.Incompressible.OseenKernel.LerayProjection
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The adjoint of convolution with the Oseen kernel

On a finite-dimensional real inner product space $`E`, convolution with the Oseen kernel $`O_t`
({name}`TauCeti.oseenConvolutionL`) is the operator $`e^{t\Delta} \mathbb{P} \operatorname{div}` on
matrix fields in $`L^2`. This file identifies its adjoint on the solenoidal fields: for $`t > 0`, a
matrix field $`G \in L^2` and a solenoidal field $`\varphi \in L^2_{\sigma}`,

$`\langle O_t \star G, \varphi \rangle = -\int \langle G, \nabla(e^{t\Delta} \varphi) \rangle_{\mathrm{HS}}`,

with matrices paired by the Hilbert–Schmidt inner product
({forward}`TauCeti.inner_oseenConvolutionL_eq_neg_integral_hilbertSchmidtInner`). Formally this is
$`\langle e^{t\Delta} \mathbb{P} \operatorname{div}(G), \varphi \rangle = \langle \operatorname{div}(G), e^{t\Delta} \varphi \rangle = -\langle G, \nabla e^{t\Delta} \varphi \rangle`,
but $`\operatorname{div}(G)` need not be a function.

The identity bounds $`\langle O_t \star G, \varphi \rangle` by
$`\|G\|_2 \, \|\nabla e^{t\Delta} \varphi\|_2`. Since
$`\int_0^\infty \|\nabla e^{t\Delta} \varphi\|_2^2 \, dt` is finite, this controls the Duhamel
integral $`\int_0^t O_{t-s} \star F(s) \, ds` of a matrix field $`F \in L^2(0, T; L^2)` in the weak
sense, although the operator norms $`\|O_t \star \cdot\| \sim t^{-1/2}` are not square integrable at
$`t = 0`. This is how the forcing $`\operatorname{div}(F)` enters Duhamel's formula for the Stokes
system.

## Main declarations

* {forward}`TauCeti.oseenConvolutionL_eq_lerayProjection_heatSemigroup_of_contDiff`:
  $`O_t \star G = \mathbb{P} e^{t\Delta} g` for a $`C^1` matrix field $`G` whose divergence
  $`g = \sum_i \partial_i G \, e_i` lies in $`L^2`.
* {forward}`TauCeti.inner_oseenConvolutionL_eq_neg_integral_hilbertSchmidtInner`: the adjoint
  identity.

## The argument

Both sides of the adjoint identity are continuous and linear in $`G \in L^2`, so it suffices to
treat a smooth compactly supported $`G`, by density. Such a $`G` has the divergence
$`\operatorname{div}(G) = \sum_i \partial_i G \, e_i \in L^2`, so
$`O_t \star G = \mathbb{P} e^{t\Delta} \operatorname{div}(G)`. Since $`\mathbb{P}` and
$`e^{t\Delta}` are self-adjoint and $`\mathbb{P} \varphi = \varphi`, the pairing with $`\varphi` is
$`\langle \operatorname{div}(G), e^{t\Delta} \varphi \rangle`, and integration by parts
({name}`TauCeti.HasWeakFDerivOn.integral_hilbertSchmidtInner_eq_neg_integral_inner_sum_fderiv`)
turns it into $`-\int \langle G, \nabla e^{t\Delta} \varphi \rangle_{\mathrm{HS}}`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- *$`O_t \star G = \mathbb{P} e^{t\Delta} \operatorname{div}(G)` for a $`C^1` matrix field.* Let
{lean}`G : E → E →L[ℝ] E` be $`C^1`, and let {lean}`G` and its divergence
$`\sum_i \partial_i G \, e_i` in the second index, for an orthonormal basis $`e_i`, lie in $`L^2`,
as the classes {lean}`Gₗ` and {lean}`g`. Then for every $`t > 0`, convolution of {lean}`G` with the
Oseen kernel is the Leray projection of $`e^{t\Delta} g`. -/
theorem oseenConvolutionL_eq_lerayProjection_heatSemigroup_of_contDiff {t : ℝ≥0} (ht : t ≠ 0)
    {G : E → E →L[ℝ] E} (hG : ContDiff ℝ 1 G) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {Gₗ : Lp (E →L[ℝ] E) 2 (volume : Measure E)} (hGₗ : Gₗ =ᵐ[volume] G)
    {g : Lp E 2 (volume : Measure E)} (hg : g =ᵐ[volume] fun x ↦ ∑ i, fderiv ℝ G x (b i) (b i)) :
    oseenConvolutionL le_rfl (t : ℝ) Gₗ =
      lerayProjection volume (heatSemigroup ENNReal.ofNat_ne_top t g) := by
  have hdiv (a : E) : HasWeakDivergenceOn volume ⊤ (fun x ↦ adjoint (Gₗ x) a)
      fun x ↦ ⟪a, g x⟫_ℝ :=
    (hG.contDiffOn.hasWeakDivergenceOn_adjoint_apply b a).congr_ae
      (ae_restrict_of_ae (hGₗ.mono fun x hx ↦ by simp only [hx]))
      (ae_restrict_of_ae (hg.mono fun x hx ↦ by simp only [hx]))
  exact Lp.ext ((coeFn_oseenConvolutionL le_rfl (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)) Gₗ).trans
    (coeFn_lerayProjection_heatSemigroup_eq_oseenKernel_convolution ht (Lp.memLp Gₗ) g hdiv).symm)

/-- The adjoint identity for a $`C^1` compactly supported matrix field {lean}`G`, in the form
$`\langle O_t \star G, \varphi \rangle = -\int \langle G, D \rangle_{\mathrm{HS}}` with {lean}`D` a
weak derivative of $`e^{t\Delta} \varphi`. -/
private theorem inner_oseenConvolutionL_toLp_eq {t : ℝ≥0} (ht : t ≠ 0) {G : E → E →L[ℝ] E}
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) {φ : Lp E 2 (volume : Measure E)}
    (hφ : φ ∈ solenoidalLp E 2 volume) {D : E → E →L[ℝ] E}
    (hφD : HasWeakFDerivOn volume ⊤ (heatSemigroup ENNReal.ofNat_ne_top t φ) D) :
    ⟪oseenConvolutionL le_rfl (t : ℝ)
        ((hG.continuous.memLp_of_hasCompactSupport hGc (p := 2) (μ := volume)).toLp G), φ⟫_ℝ =
      -∫ x, (G x).hilbertSchmidtInner (D x) := by
  set b := stdOrthonormalBasis ℝ E
  set d : E → E := fun x ↦ ∑ i, fderiv ℝ G x (b i) (b i)
  have hdm : MemLp d 2 volume := hG.memLp_sum_fderiv_apply_of_hasCompactSupport hGc b
  have hsym := (isSelfAdjoint_heatSemigroup (H := E) t).isSymmetric (hdm.toLp d) φ
  simp only [coe_coe] at hsym
  rw [oseenConvolutionL_eq_lerayProjection_heatSemigroup_of_contDiff ht hG b (MemLp.coeFn_toLp _)
      hdm.coeFn_toLp, inner_lerayProjection_left_eq_right, lerayProjection_eq_self_iff.2 hφ, hsym,
    L2.inner_def,
    hφD.integral_hilbertSchmidtInner_eq_neg_integral_inner_sum_fderiv hG hGc (by simp) b, neg_neg]
  exact integral_congr_ae (hdm.coeFn_toLp.mono fun x hx ↦ by simp only [hx, d])

/-- *The adjoint of $`e^{t\Delta} \mathbb{P} \operatorname{div}`.* For $`t > 0`, a matrix field
$`G \in L^2` and a solenoidal field $`\varphi \in L^2_{\sigma}`, let $`D \in L^2` be a weak
derivative of $`e^{t\Delta} \varphi`. Then

$`\langle O_t \star G, \varphi \rangle = -\int \langle G, D \rangle_{\mathrm{HS}}`,

where $`O_t \star G` is convolution with the Oseen kernel and matrices are paired by the
Hilbert–Schmidt inner product. -/
theorem inner_oseenConvolutionL_eq_neg_integral_hilbertSchmidtInner {t : ℝ≥0} (ht : t ≠ 0)
    (G : Lp (E →L[ℝ] E) 2 (volume : Measure E)) {φ : Lp E 2 (volume : Measure E)}
    (hφ : φ ∈ solenoidalLp E 2 volume) {D : E → E →L[ℝ] E} (hD : MemLp D 2 volume)
    (hφD : HasWeakFDerivOn volume ⊤ (heatSemigroup ENNReal.ofNat_ne_top t φ) D) :
    ⟪oseenConvolutionL le_rfl (t : ℝ) G, φ⟫_ℝ = -∫ x, (G x).hilbertSchmidtInner (D x) := by
  set P := (hilbertSchmidtInnerSL (W := E) (V := E)).lpPairing (volume : Measure E) 2 2
  have hP (G : Lp (E →L[ℝ] E) 2 (volume : Measure E)) :
      ∫ x, (G x).hilbertSchmidtInner (D x) = P G (hD.toLp D) := by
    rw [lpPairing_eq_integral]
    refine integral_congr_ae (hD.coeFn_toLp.mono fun x hx ↦ ?_)
    simp only [hx, hilbertSchmidtInnerSL_apply, hilbertSchmidtInnerL_apply]
  -- Both sides are continuous in `G`; it suffices to check smooth compactly supported fields.
  set S : Set (Lp (E →L[ℝ] E) 2 (volume : Measure E)) :=
    {G | ∃ g : E → E →L[ℝ] E, G =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ (⊤ : ℕ∞) g}
  have hS : S ⊆ {G | ⟪oseenConvolutionL le_rfl (t : ℝ) G, φ⟫_ℝ = -P G (hD.toLp D)} := by
    rintro G' ⟨g, hG'g, hgc, hg⟩
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
    have hm := hg1.continuous.memLp_of_hasCompactSupport hgc (p := 2) (μ := (volume : Measure E))
    obtain rfl : G' = hm.toLp g := Lp.ext (hG'g.trans hm.coeFn_toLp.symm)
    rw [Set.mem_ofPred_eq, ← hP, inner_oseenConvolutionL_toLp_eq ht hg1 hgc hφ hφD]
    congr 1
    exact integral_congr_ae (hm.coeFn_toLp.mono
      fun x hx ↦ (congrArg (fun A ↦ A.hilbertSchmidtInner (D x)) hx).symm)
  have hclosed : IsClosed {G | ⟪oseenConvolutionL le_rfl (t : ℝ) G, φ⟫_ℝ = -P G (hD.toLp D)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  rw [hP]
  exact closure_minimal hS hclosed (Lp.dense_hasCompactSupport_contDiff ENNReal.ofNat_ne_top G)

end TauCeti
