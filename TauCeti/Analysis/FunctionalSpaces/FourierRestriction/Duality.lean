/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.FunctionalSpaces.FourierRestriction.Basic
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Duality of Fourier restriction norm spaces

Let $`(\Xi, m)` be a measure space of frequencies, $`h : \Xi \to \mathbb{R}` a dispersion relation
and $`w : \Xi \to \mathbb{R}` a weight that vanishes only on an $`m`-null set. The weights of the
Fourier restriction norm spaces $`X^{w,b}_h` and $`X^{1/w,-b}_h` are reciprocal:

$`w(\xi)^2 \langle\tau - h(\xi)\rangle^{2b} \cdot w(\xi)^{-2} \langle\tau - h(\xi)\rangle^{-2b} = 1`.

So the unweighted pairing
$`\langle G, F\rangle = \iint \langle\!\langle G(\tau, \xi), F(\tau, \xi)\rangle\!\rangle \, d\tau \, dm(\xi)`
of $`G \in X^{1/w,-b}_h` and $`F \in X^{w,b}_h` converges absolutely and it is bounded by
$`\|G\| \|F\|`
({forward (full := TauCeti.FourierRestrictionSpace.integrable_inner)}`integrable_inner` and
{forward (full := TauCeti.FourierRestrictionSpace.norm_integral_inner_le)}`norm_integral_inner_le`,
which need no completeness of $`E`). For complete $`E` it identifies $`X^{1/w,-b}_h` with the
antilinear dual of $`X^{w,b}_h`: every continuous linear functional on $`X^{w,b}_h` is
$`\langle G, \cdot\rangle` for exactly one $`G`, and its norm is $`\|G\|`. For scalar-valued
functions, $`\langle\!\langle G, F\rangle\!\rangle = \operatorname{conj}(G) \cdot F`, so this is the
pairing $`\iint F \cdot \operatorname{conj}(G) \, d\tau \, dm`.

On the space-time side, for $`\Xi = \mathbb{R}`, $`w = \langle\xi\rangle^s` and Plancherel's
theorem, this is the duality of $`X^{s,b}_h` and $`X^{-s,-b}_h` under the $`L^2` pairing of
functions of $`(t, x)`. It is what turns a bound on $`X^{w,b}_h` into a bound on $`X^{1/w,-b}_h` by
testing, as in the estimates for products with time cut-offs at negative $`b`.

The identification is the Riesz representation of the Hilbert space $`X^{w,b}_h`, composed with
multiplication by the weight of $`(1/w, -b)`, which is an isometry of $`X^{1/w,-b}_h` onto
$`X^{w,b}_h` ({name}`TauCeti.weightL2MulIsometry`).

## Main definitions

* {forward}`TauCeti.FourierRestrictionSpace.dualEquiv`: the conjugate-linear isometric equivalence
  of $`X^{1/w,-b}_h` with the continuous dual of $`X^{w,b}_h`,
  $`G \mapsto (F \mapsto \iint \langle\!\langle G, F\rangle\!\rangle \, d\tau \, dm)`.

## Main statements

* {forward}`TauCeti.FourierRestrictionSpace.dualEquiv_apply`: the functional of $`G` is the
  unweighted pairing $`F \mapsto \iint \langle\!\langle G, F\rangle\!\rangle \, d\tau \, dm`.
* {forward}`TauCeti.FourierRestrictionSpace.integral_inner_dualEquiv_symm_apply`: every continuous
  linear functional on $`X^{w,b}_h` is such a pairing.
* {forward}`TauCeti.FourierRestrictionSpace.integrable_inner`: the pairing converges absolutely.
* {forward}`TauCeti.FourierRestrictionSpace.norm_integral_inner_le`:
  $`\left|\iint \langle\!\langle G, F\rangle\!\rangle \, d\tau \, dm\right| \le \|G\| \, \|F\|`.

## References

* C. E. Kenig, G. Ponce, L. Vega, _A bilinear estimate with applications to the KdV equation_,
  J. Amer. Math. Soc. 9 (1996), 573–603, Definition 1.1.
* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.6.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti

namespace FourierRestrictionSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {m : Measure Ξ}
  {h w : Ξ → ℝ} {b : ℝ}

/-- If {lean}`w` vanishes only on an {lean}`m`-null set, the weights of $`(w^{-1}, -b)` and
$`(w, b)` multiply to $`1` almost everywhere. -/
private theorem ae_fourierRestrictionWeight_inv_neg_mul (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0) :
    ∀ᵐ p ∂(volume.prod m),
      fourierRestrictionWeight h w⁻¹ (-b) p * fourierRestrictionWeight h w b p = 1 := by
  filter_upwards [ae_fourierRestrictionWeight_pos h hw0 b] with p hp
  rw [fourierRestrictionWeight_inv_neg, Pi.inv_apply, inv_mul_cancel₀ hp.ne']

variable (𝕜) in
/-- Multiplication by the weight of $`(w^{-1}, -b)`, an isometry of $`X^{1/w,-b}_h` onto
$`X^{w,b}_h`. The two casts rewrite the Fourier restriction measures as the weighted measures of
{name}`TauCeti.weightL2MulIsometry`. -/
private def mulEquiv (hh : Measurable h) (hw : Measurable w) (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0) :
    FourierRestrictionSpace E m h w⁻¹ (-b) ≃ₗᵢ[𝕜] FourierRestrictionSpace E m h w b :=
  ((castLpₗᵢ (fourierRestrictionMeasure_def m h w⁻¹ (-b))).trans
    (weightL2MulIsometry 𝕜 (volume.prod m) (fourierRestrictionWeight h w b)
      (fourierRestrictionWeight h w⁻¹ (-b)) (ae_fourierRestrictionWeight_pos h hw0 b)
      (measurable_fourierRestrictionWeight hh hw b).aemeasurable
      (ae_fourierRestrictionWeight_inv_neg_mul hw0))).trans
    (castLpₗᵢ (fourierRestrictionMeasure_def m h w b).symm)

/-- The inner product of {lean}`mulEquiv 𝕜 hh hw hw0 G` with {lean}`F` in $`X^{w,b}_h` is the
unweighted pairing. -/
private theorem inner_mulEquiv (hh : Measurable h) (hw : Measurable w)
    (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0) (G : FourierRestrictionSpace E m h w⁻¹ (-b))
    (F : FourierRestrictionSpace E m h w b) :
    ⟪mulEquiv 𝕜 hh hw hw0 G, F⟫_𝕜 = ∫ p, ⟪G p, F p⟫_𝕜 ∂(volume.prod m) := by
  rw [mulEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.inner_map_eq_flip,
    castLpₗᵢ_symm, LinearIsometryEquiv.trans_apply, inner_weightL2MulIsometry_left]
  simp only [coeFn_castLpₗᵢ]

/-- The unweighted pairing of $`G \in X^{1/w,-b}_h` and $`F \in X^{w,b}_h` converges absolutely. -/
theorem integrable_inner (hh : Measurable h) (hw : Measurable w) (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0)
    (G : FourierRestrictionSpace E m h w⁻¹ (-b)) (F : FourierRestrictionSpace E m h w b) :
    Integrable (fun p => ⟪G p, F p⟫_𝕜) (volume.prod m) := by
  simpa only [coeFn_castLpₗᵢ] using integrable_inner_of_mul_eq_one
    (ae_fourierRestrictionWeight_pos h hw0 b)
    (measurable_fourierRestrictionWeight hh hw b).aemeasurable
    (ae_fourierRestrictionWeight_inv_neg_mul hw0)
    (castLpₗᵢ (𝕜 := 𝕜) (fourierRestrictionMeasure_def m h w⁻¹ (-b)) G)
    (castLpₗᵢ (𝕜 := 𝕜) (fourierRestrictionMeasure_def m h w b) F)

/-- *The duality bound.* For $`G \in X^{1/w,-b}_h` and $`F \in X^{w,b}_h`,
$`\left\|\iint \langle\!\langle G, F\rangle\!\rangle \, d\tau \, dm\right\| \le \|G\|_{X^{1/w,-b}} \, \|F\|_{X^{w,b}}`.
-/
theorem norm_integral_inner_le (hh : Measurable h) (hw : Measurable w) (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0)
    (G : FourierRestrictionSpace E m h w⁻¹ (-b)) (F : FourierRestrictionSpace E m h w b) :
    ‖∫ p, ⟪G p, F p⟫_𝕜 ∂(volume.prod m)‖ ≤ ‖G‖ * ‖F‖ := by
  rw [← inner_mulEquiv hh hw hw0 G F, ← (mulEquiv 𝕜 hh hw hw0).norm_map G]
  exact norm_inner_le_norm _ _

variable (𝕜) in
/-- *Duality.* If the weight {lean}`w` vanishes only on an {lean}`m`-null set, the unweighted
pairing
$`G \mapsto (F \mapsto \iint \langle\!\langle G(\tau, \xi), F(\tau, \xi)\rangle\!\rangle \, d\tau \, dm(\xi))`
is a conjugate-linear isometric equivalence of $`X^{1/w,-b}_h` with the continuous dual of
$`X^{w,b}_h`. So every continuous linear functional on $`X^{w,b}_h` is the pairing with exactly one
$`G \in X^{1/w,-b}_h`, and its norm is $`\|G\|`. -/
def dualEquiv [CompleteSpace E] (hh : Measurable h) (hw : Measurable w)
    (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0) :
    FourierRestrictionSpace E m h w⁻¹ (-b) ≃ₗᵢ⋆[𝕜]
      StrongDual 𝕜 (FourierRestrictionSpace E m h w b) :=
  (mulEquiv 𝕜 hh hw hw0).trans (InnerProductSpace.toDual 𝕜 _)

/-- The functional of $`G \in X^{1/w,-b}_h` on $`X^{w,b}_h` is the unweighted pairing
$`F \mapsto \iint \langle\!\langle G(\tau, \xi), F(\tau, \xi)\rangle\!\rangle \, d\tau \, dm(\xi)`.
-/
@[simp]
theorem dualEquiv_apply [CompleteSpace E] (hh : Measurable h) (hw : Measurable w)
    (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0) (G : FourierRestrictionSpace E m h w⁻¹ (-b))
    (F : FourierRestrictionSpace E m h w b) :
    dualEquiv 𝕜 hh hw hw0 G F = ∫ p, ⟪G p, F p⟫_𝕜 ∂(volume.prod m) := by
  rw [dualEquiv, LinearIsometryEquiv.trans_apply, InnerProductSpace.toDual_apply_apply,
    inner_mulEquiv]

/-- *Riesz representation.* Every continuous linear functional {lean}`φ` on $`X^{w,b}_h` is the
unweighted pairing with {lean}`(dualEquiv 𝕜 hh hw hw0).symm φ` $`\in X^{1/w,-b}_h`. -/
theorem integral_inner_dualEquiv_symm_apply [CompleteSpace E] (hh : Measurable h)
    (hw : Measurable w) (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0)
    (φ : StrongDual 𝕜 (FourierRestrictionSpace E m h w b))
    (F : FourierRestrictionSpace E m h w b) :
    ∫ p, ⟪(dualEquiv 𝕜 hh hw hw0).symm φ p, F p⟫_𝕜 ∂(volume.prod m) = φ F := by
  rw [← dualEquiv_apply hh hw hw0, LinearIsometryEquiv.apply_symm_apply]

end FourierRestrictionSpace

end TauCeti
