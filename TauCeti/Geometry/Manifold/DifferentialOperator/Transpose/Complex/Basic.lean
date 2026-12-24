/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Basic
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Topology.Algebra.Support.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Formal adjoints of complexified operators

Let $`D` and $`D'` be real-linear operators on the real-valued smooth functions on a manifold $`M`
with $`D'` a formal transpose of $`D` for a measure $`\mu` ({name}`LinearMap.IsFormalTranspose`):
$`\int D(f)\, g \, d\mu = \int f \, D'(g) \, d\mu` whenever $`f` or $`g` has compact support. Their
complexifications ({name}`ContMDiffMap.complexifyLinearMap`), which act on complex-valued functions
by $`D` and $`D'` on real and imaginary parts, are then formally adjoint for the Hermitian pairing
$`\langle u, v \rangle_{\mathbb{C}} = \operatorname{conj}(u) \cdot v`:

$`\int \langle D(u), v \rangle_{\mathbb{C}} \, d\mu = \int \langle u, D'(v) \rangle_{\mathbb{C}} \, d\mu`

whenever $`u` or $`v` has compact support
({forward}`LinearMap.IsFormalTranspose.integral_inner_complexifyLinearMap`), provided $`D` and $`D'`
do not enlarge supports, as differential operators do. Expanding $`u = u_1 + i u_2` and
$`v = v_1 + i v_2`, the real part of $`\operatorname{conj}(D(u)) \cdot v` is
$`D u_1 v_1 + D u_2 v_2` and its imaginary part is $`D u_1 v_2 - D u_2 v_1`, so the identity follows
from four real ones.

This is how formal adjoints for the Hermitian pairing, which the pseudodifferential operators on
the complex-valued functions use, are computed from the real formal transposes of differential
operators.

## Main results

* {forward}`LinearMap.IsFormalTranspose.integral_inner_complexifyLinearMap`: complexifications of
  formally transposed support-preserving operators are formally adjoint for the Hermitian pairing.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [OpensMeasurableSpace M]
  {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  {D D' : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- *Complexified formal transposes are formal adjoints.* Let {lean}`D'` be a formal transpose of
{lean}`D` for {lean}`μ`, both not enlarging supports. Then the complexifications of {lean}`D` and
{lean}`D'` are formally adjoint for the Hermitian pairing:
$`\int \langle D(u), v \rangle_{\mathbb{C}} \, d\mu = \int \langle u, D'(v) \rangle_{\mathbb{C}} \, d\mu`
whenever the complex-valued smooth function {lean}`u` or {lean}`v` has compact support. -/
theorem IsFormalTranspose.integral_inner_complexifyLinearMap (h : D.IsFormalTranspose D' μ)
    (hD : ∀ f, tsupport (D f) ⊆ tsupport f) (hD' : ∀ g, tsupport (D' g) ⊆ tsupport g)
    {u v : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} (huv : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x, ⟪ContMDiffMap.complexifyLinearMap D u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, ContMDiffMap.complexifyLinearMap D' v x⟫_ℂ ∂μ := by
  -- The real and imaginary parts of a compactly supported function have compact support.
  have hc {w : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} (hw : HasCompactSupport w) :
      HasCompactSupport w.re ∧ HasCompactSupport w.im := by
    simpa only [← ContMDiffMap.re_apply, ← ContMDiffMap.im_apply] using And.intro hw.re hw.im
  have h₁₁ := huv.imp (hc · |>.1) (hc · |>.1)
  have h₁₂ := huv.imp (hc · |>.1) (hc · |>.2)
  have h₂₁ := huv.imp (hc · |>.2) (hc · |>.1)
  have h₂₂ := huv.imp (hc · |>.2) (hc · |>.2)
  -- Both products in the real identities are integrable, as one factor has compact support.
  have i₁₁ := ContMDiffMap.integrable_apply_mul_of_tsupport_subset (μ := μ) hD h₁₁
  have i₁₂ := ContMDiffMap.integrable_apply_mul_of_tsupport_subset (μ := μ) hD h₁₂
  have i₂₁ := ContMDiffMap.integrable_apply_mul_of_tsupport_subset (μ := μ) hD h₂₁
  have i₂₂ := ContMDiffMap.integrable_apply_mul_of_tsupport_subset (μ := μ) hD h₂₂
  have j₁₁ := ContMDiffMap.integrable_mul_apply_of_tsupport_subset (μ := μ) hD' h₁₁
  have j₁₂ := ContMDiffMap.integrable_mul_apply_of_tsupport_subset (μ := μ) hD' h₁₂
  have j₂₁ := ContMDiffMap.integrable_mul_apply_of_tsupport_subset (μ := μ) hD' h₂₁
  have j₂₂ := ContMDiffMap.integrable_mul_apply_of_tsupport_subset (μ := μ) hD' h₂₂
  -- Split both pairings into real and imaginary parts.
  obtain ⟨hL, hR⟩ : (fun x ↦ ⟪ContMDiffMap.complexifyLinearMap D u x, v x⟫_ℂ) = (fun x ↦
      ((D u.re x * v.re x + D u.im x * v.im x : ℝ) : ℂ) +
        Complex.I * ((D u.re x * v.im x - D u.im x * v.re x : ℝ) : ℂ)) ∧
      (fun x ↦ ⟪u x, ContMDiffMap.complexifyLinearMap D' v x⟫_ℂ) = fun x ↦
        ((u.re x * D' v.re x + u.im x * D' v.im x : ℝ) : ℂ) +
          Complex.I * ((u.re x * D' v.im x - u.im x * D' v.re x : ℝ) : ℂ) := by
    constructor <;> ext x <;>
      simp [Complex.ext_iff, RCLike.inner_apply] <;>
      constructor <;> ring
  have iL : Integrable (fun x ↦ D u.re x * v.re x + D u.im x * v.im x) μ := i₁₁.add i₂₂
  have iL' : Integrable (fun x ↦ D u.re x * v.im x - D u.im x * v.re x) μ := i₁₂.sub i₂₁
  have iR : Integrable (fun x ↦ u.re x * D' v.re x + u.im x * D' v.im x) μ := j₁₁.add j₂₂
  have iR' : Integrable (fun x ↦ u.re x * D' v.im x - u.im x * D' v.re x) μ := j₁₂.sub j₂₁
  rw [hL, hR, integral_add iL.ofReal (iL'.ofReal.const_mul _),
    integral_add iR.ofReal (iR'.ofReal.const_mul _), integral_const_mul, integral_const_mul]
  simp only [integral_complex_ofReal]
  rw [integral_add i₁₁ i₂₂, integral_sub i₁₂ i₂₁, integral_add j₁₁ j₂₂, integral_sub j₁₂ j₂₁,
    h.integral_mul_eq h₁₁, h.integral_mul_eq h₂₂, h.integral_mul_eq h₁₂, h.integral_mul_eq h₂₁]

end LinearMap
