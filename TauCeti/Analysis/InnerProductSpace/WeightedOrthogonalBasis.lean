/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.MeasureTheory.Measure.WithDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# From an orthogonality relation to a Hilbert basis of a weighted measure

Given a family of real-valued functions $`f : \mathbb{N} \to \alpha \to \mathbb{R}`, an
almost-everywhere-positive weight $`w : \alpha \to \mathbb{R}`, and positive normalization constants
$`c : \mathbb{N} \to \mathbb{R}` satisfying the orthogonality relation
$`\int f(m, x)\, f(n, x)\, w(x)\, d\mu = \begin{cases} c(n) & \text{if } m = n \\ 0 & \text{otherwise} \end{cases}`,
the normalized functions $`f_n/\sqrt{c}_n`, viewed as elements of the weighted $`L^2` space
$`L^2(w\cdot\mu)` (with $`w\cdot\mu` standing for
{forward_lean}`MeasureTheory.Measure.withDensity μ (ENNReal.ofReal ∘ w)`), form an orthonormal
family; if in addition their span has trivial orthogonal complement, they form a
{name}`HilbertBasis`.

The construction is family-agnostic: the orthogonality relation and the completeness hypothesis
enter as arguments, so the same bridge serves every family that supplies them. The canonical
application is a family of orthogonal polynomials $`f(n) := \operatorname{eval}(p(n))` (Hermite,
Chebyshev, ...), but any orthogonal system of real-valued functions (e.g. trigonometric) fits the
same bridge. The scalars are generic over {forward_lean}`[RCLike 𝕜]`: the real function values are
cast through {name}`algebraMap` from $`\mathbb{R}` to $`\Bbbk`, so a single construction serves
both the real and complex $`L^2` spaces.

Two normalizations come out of one construction. The bare normalized functions are natively an
orthonormal basis of the *weighted measure* $`L^2(w\cdot\mu)`
({forward (full := TauCeti.hilbertBasisOfWeightedMeasure)}`hilbertBasisOfWeightedMeasure`); pushing
that basis across the {forward_lean (ns := TauCeti)}`weightL2Isometry` (multiplication by
$`\sqrt{w}`) yields the $`\sqrt{w}`-envelope basis of the *reference measure* $`L^2(\mu)`
({forward (full := TauCeti.hilbertBasisOfOrthogonalSystem)}`hilbertBasisOfOrthogonalSystem`), with
no separate proof. Each basis exports its element-level lemma
({forward}`TauCeti.coe_hilbertBasisOfWeightedMeasure` and
{forward}`TauCeti.coe_hilbertBasisOfOrthogonalSystem`), so downstream family instances specialize
rather than re-derive.

## Main definitions

* {forward}`TauCeti.bareNormalizedLp` — the normalized function $`f_n/\sqrt{c}_n` as a vector of
  $`L^2(w\cdot\mu; \Bbbk)`.
* {forward}`TauCeti.hilbertBasisOfWeightedMeasure` — the bare functions as a {name}`HilbertBasis` of
  $`L^2(w\cdot\mu)`.
* {forward}`TauCeti.hilbertBasisOfOrthogonalSystem` — the $`\sqrt{w}`-envelope basis of $`L^2(\mu)`,
  the {forward_lean (ns := TauCeti)}`weightL2Isometry`-image of the weighted-measure basis.

## Main statements

* {forward}`TauCeti.orthonormal_bareNormalizedLp` — orthonormality from the orthogonality relation.
* {forward}`TauCeti.coe_hilbertBasisOfWeightedMeasure`,
  {forward}`TauCeti.coe_hilbertBasisOfOrthogonalSystem` — the element-level characterizations
  (anti-vacuity pins).
* {forward}`TauCeti.coeFn_hilbertBasisOfOrthogonalSystem` — the envelope basis vector as the
  explicit function $`f_n\cdot\sqrt{w}/\sqrt{c}_n`, the form a family instance identifies with its
  own envelope family.
-/

public section

open MeasureTheory

namespace TauCeti

open scoped ENNReal NNReal

variable {𝕜 : Type*} [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
  (f : ℕ → α → ℝ) (w : α → ℝ) (c : ℕ → ℝ)

/-- The bare normalized function $`f_n/\sqrt{c}_n` as an element of $`L^2(w\cdot\mu; \Bbbk)`, where
$`w\cdot\mu =` {lean}`μ.withDensity (ENNReal.ofReal ∘ w)` and the real value is cast through
{lean}`algebraMap ℝ 𝕜`. -/
noncomputable def bareNormalizedLp {μ : Measure α}
    (hmem : ∀ n, MemLp (fun x => (algebraMap ℝ 𝕜) (f n x / Real.sqrt (c n))) 2
      (μ.withDensity (fun x => ENNReal.ofReal (w x)))) (n : ℕ) :
    Lp 𝕜 2 (μ.withDensity (fun x => ENNReal.ofReal (w x))) :=
  (hmem n).toLp _

/-- The {name}`Lp` representative of {name}`bareNormalizedLp` is the expected scalar-cast normalized
function. -/
theorem coeFn_bareNormalizedLp {μ : Measure α}
    (hmem : ∀ n, MemLp (fun x => (algebraMap ℝ 𝕜) (f n x / Real.sqrt (c n))) 2
      (μ.withDensity (fun x => ENNReal.ofReal (w x)))) (n : ℕ) :
    ⇑(bareNormalizedLp (𝕜 := 𝕜) f w c hmem n)
      =ᵐ[μ.withDensity (fun x => ENNReal.ofReal (w x))]
        fun x => (algebraMap ℝ 𝕜) (f n x / Real.sqrt (c n)) :=
  MemLp.coeFn_toLp _

/-- Changing the weighted measure back to {lean}`μ`: the $`w\cdot\mu`-integral of a real product of
function values equals the {lean}`μ`-integral of that product times the weight {lean}`w`. -/
private theorem integral_mul_withDensity {μ : Measure α}
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hwm : AEMeasurable w μ) (m n : ℕ) :
    (∫ x, f m x * f n x ∂(μ.withDensity (fun x => ENNReal.ofReal (w x))))
      = ∫ x, f m x * f n x * w x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hwm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hwnn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
  ring

/-- The $`w\cdot\mu`-integral of the product of two normalized real functions is the Kronecker
delta. -/
private theorem integral_bareNormalized_real {μ : Measure α}
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hwm : AEMeasurable w μ) (hc : ∀ n, 0 < c n)
    (horth : ∀ m n, (∫ x, f m x * f n x * w x ∂μ) = if m = n then c n else 0) (m n : ℕ) :
    (∫ x, (f m x / Real.sqrt (c m)) * (f n x / Real.sqrt (c n))
        ∂(μ.withDensity (fun x => ENNReal.ofReal (w x))))
      = if m = n then 1 else 0 := by
  have hcm := hc m
  have hcn := hc n
  calc
    (∫ x, (f m x / Real.sqrt (c m)) * (f n x / Real.sqrt (c n))
        ∂(μ.withDensity (fun x => ENNReal.ofReal (w x))))
        = (Real.sqrt (c m) * Real.sqrt (c n))⁻¹ *
            ∫ x, f m x * f n x
              ∂(μ.withDensity (fun x => ENNReal.ofReal (w x))) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          field_simp [Real.sqrt_ne_zero'.mpr hcm, Real.sqrt_ne_zero'.mpr hcn]
    _ = (Real.sqrt (c m) * Real.sqrt (c n))⁻¹ *
            ∫ x, f m x * f n x * w x ∂μ := by
          rw [integral_mul_withDensity f w hwnn hwm m n]
    _ = if m = n then 1 else 0 := by
          rw [horth]
          by_cases hmn : m = n
          · subst hmn
            rw [ite_eq_left rfl, ite_eq_left rfl, Real.mul_self_sqrt hcn.le,
              inv_mul_cancel₀ hcn.ne']
          · rw [ite_eq_right hmn, ite_eq_right hmn, mul_zero]

/-- The normalized bare functions have Kronecker-delta inner products in $`L^2(w\cdot\mu)`. -/
theorem inner_bareNormalizedLp {μ : Measure α}
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hwm : AEMeasurable w μ) (hc : ∀ n, 0 < c n)
    (horth : ∀ m n, (∫ x, f m x * f n x * w x ∂μ) = if m = n then c n else 0)
    (hmem : ∀ n, MemLp (fun x => (algebraMap ℝ 𝕜) (f n x / Real.sqrt (c n))) 2
      (μ.withDensity (fun x => ENNReal.ofReal (w x)))) (m n : ℕ) :
    inner 𝕜 (bareNormalizedLp (𝕜 := 𝕜) f w c hmem m) (bareNormalizedLp (𝕜 := 𝕜) f w c hmem n)
      = if m = n then 1 else 0 := by
  have hinner : ∀ a b : ℝ,
      inner 𝕜 ((algebraMap ℝ 𝕜) a) ((algebraMap ℝ 𝕜) b) = (algebraMap ℝ 𝕜) (a * b) := by
    intro a b
    simp [RCLike.inner_apply, RCLike.conj_ofReal, map_mul, mul_comm]
  calc
    inner 𝕜 (bareNormalizedLp (𝕜 := 𝕜) f w c hmem m) (bareNormalizedLp (𝕜 := 𝕜) f w c hmem n)
        = ∫ x, (algebraMap ℝ 𝕜)
              ((f m x / Real.sqrt (c m)) * (f n x / Real.sqrt (c n)))
            ∂(μ.withDensity (fun x => ENNReal.ofReal (w x))) := by
          rw [MeasureTheory.L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_bareNormalizedLp (𝕜 := 𝕜) f w c hmem m,
            coeFn_bareNormalizedLp (𝕜 := 𝕜) f w c hmem n] with x hxm hxn
          rw [hxm, hxn]
          exact hinner _ _
    _ = if m = n then 1 else 0 := by
          rw [integral_ofReal, integral_bareNormalized_real f w c hwnn hwm hc horth m n]
          by_cases hmn : m = n <;> simp [hmn]

/-- *Orthonormality from the orthogonality relation.* The normalized bare functions
$`f_n/\sqrt{c}_n` form an orthonormal family in $`L^2(w\cdot\mu)`. -/
theorem orthonormal_bareNormalizedLp {μ : Measure α}
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hwm : AEMeasurable w μ) (hc : ∀ n, 0 < c n)
    (horth : ∀ m n, (∫ x, f m x * f n x * w x ∂μ) = if m = n then c n else 0)
    (hmem : ∀ n, MemLp (fun x => (algebraMap ℝ 𝕜) (f n x / Real.sqrt (c n))) 2
      (μ.withDensity (fun x => ENNReal.ofReal (w x)))) :
    Orthonormal 𝕜 (bareNormalizedLp (𝕜 := 𝕜) f w c hmem) := by
  rw [orthonormal_iff_ite]
  exact inner_bareNormalizedLp f w c hwnn hwm hc horth hmem

/-- *The weighted-measure basis.* The normalized bare functions, orthonormal by the orthogonality
relation and complete by hypothesis, form a Hilbert basis of $`L^2(w\cdot\mu)` — the textbook
statement that a family of orthogonal functions is an orthonormal basis of its own weighted $`L^2`
space. -/
noncomputable def hilbertBasisOfWeightedMeasure {μ : Measure α}
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hwm : AEMeasurable w μ) (hc : ∀ n, 0 < c n)
    (horth : ∀ m n, (∫ x, f m x * f n x * w x ∂μ) = if m = n then c n else 0)
    (hmem : ∀ n, MemLp (fun x => (algebraMap ℝ 𝕜) (f n x / Real.sqrt (c n))) 2
      (μ.withDensity (fun x => ENNReal.ofReal (w x)))) (hcomplete :
      (Submodule.span 𝕜 (Set.range (bareNormalizedLp (𝕜 := 𝕜) f w c hmem)))ᗮ = ⊥) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (μ.withDensity (fun x => ENNReal.ofReal (w x)))) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_bareNormalizedLp f w c hwnn hwm hc horth hmem) hcomplete

/-- Element-level characterization of the weighted-measure basis. -/
theorem coe_hilbertBasisOfWeightedMeasure {μ : Measure α}
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hwm : AEMeasurable w μ) (hc : ∀ n, 0 < c n)
    (horth : ∀ m n, (∫ x, f m x * f n x * w x ∂μ) = if m = n then c n else 0)
    (hmem : ∀ n, MemLp (fun x => (algebraMap ℝ 𝕜) (f n x / Real.sqrt (c n))) 2
      (μ.withDensity (fun x => ENNReal.ofReal (w x)))) (hcomplete :
      (Submodule.span 𝕜 (Set.range (bareNormalizedLp (𝕜 := 𝕜) f w c hmem)))ᗮ = ⊥) :
    ⇑(hilbertBasisOfWeightedMeasure f w c hwnn hwm hc horth hmem hcomplete)
      = bareNormalizedLp (𝕜 := 𝕜) f w c hmem :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- *The $`\sqrt{w}`-envelope basis of $`L^2(\mu)`.* The {name}`weightL2Isometry`-image
(multiplication by $`\sqrt{w}`) of the weighted-measure basis; the $`\sqrt{w}`-normalized functions
$`f_n\cdot\sqrt{w}/\sqrt{c}_n` form a Hilbert basis of the reference measure $`L^2(\mu)`, obtained
with no separate proof. -/
noncomputable def hilbertBasisOfOrthogonalSystem {μ : Measure α}
    (hwpos : ∀ᵐ x ∂μ, 0 < w x) (hwm : AEMeasurable w μ) (hc : ∀ n, 0 < c n)
    (horth : ∀ m n, (∫ x, f m x * f n x * w x ∂μ) = if m = n then c n else 0)
    (hmem : ∀ n, MemLp (fun x => (algebraMap ℝ 𝕜) (f n x / Real.sqrt (c n))) 2
      (μ.withDensity (fun x => ENNReal.ofReal (w x)))) (hcomplete :
      (Submodule.span 𝕜 (Set.range (bareNormalizedLp (𝕜 := 𝕜) f w c hmem)))ᗮ = ⊥) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 μ) :=
  (hilbertBasisOfWeightedMeasure f w c (hwpos.mono fun _ hx => hx.le) hwm hc horth hmem
    hcomplete).mapₗᵢ (weightL2Isometry 𝕜 μ w hwpos hwm)

/-- Element-level characterization of the $`\sqrt{w}`-envelope basis: the
{name}`weightL2Isometry`-image of the weighted-measure basis vector. -/
theorem coe_hilbertBasisOfOrthogonalSystem {μ : Measure α}
    (hwpos : ∀ᵐ x ∂μ, 0 < w x) (hwm : AEMeasurable w μ) (hc : ∀ n, 0 < c n)
    (horth : ∀ m n, (∫ x, f m x * f n x * w x ∂μ) = if m = n then c n else 0)
    (hmem : ∀ n, MemLp (fun x => (algebraMap ℝ 𝕜) (f n x / Real.sqrt (c n))) 2
      (μ.withDensity (fun x => ENNReal.ofReal (w x)))) (hcomplete :
      (Submodule.span 𝕜 (Set.range (bareNormalizedLp (𝕜 := 𝕜) f w c hmem)))ᗮ = ⊥) (n : ℕ) :
    hilbertBasisOfOrthogonalSystem f w c hwpos hwm hc horth hmem hcomplete n
      = weightL2Isometry 𝕜 μ w hwpos hwm (bareNormalizedLp (𝕜 := 𝕜) f w c hmem n) := by
  rw [hilbertBasisOfOrthogonalSystem, HilbertBasis.mapₗᵢ_apply,
    coe_hilbertBasisOfWeightedMeasure f w c (hwpos.mono fun _ hx => hx.le) hwm hc horth hmem
      hcomplete]

/-- *The envelope basis vectors are the functions $`f_n\cdot\sqrt{w}/\sqrt{c}_n`.* Where
{name}`TauCeti.coe_hilbertBasisOfOrthogonalSystem` names the {lean}`n`-th vector as a
{name}`weightL2Isometry` image, this multiplies that image out, so a family instance can identify
the vector with its own envelope family by pointwise algebra alone.

Positivity of {lean}`w` is what makes the statement {lean}`μ`-almost-everywhere rather than merely
$`w\cdot\mu`-almost-everywhere: it makes {lean}`μ` absolutely continuous with respect to
$`w\cdot\mu`, so the representative of the weighted-measure basis vector may be read on {lean}`μ` as
well. -/
theorem coeFn_hilbertBasisOfOrthogonalSystem {μ : Measure α}
    (hwpos : ∀ᵐ x ∂μ, 0 < w x) (hwm : AEMeasurable w μ) (hc : ∀ n, 0 < c n)
    (horth : ∀ m n, (∫ x, f m x * f n x * w x ∂μ) = if m = n then c n else 0)
    (hmem : ∀ n, MemLp (fun x => (algebraMap ℝ 𝕜) (f n x / Real.sqrt (c n))) 2
      (μ.withDensity (fun x => ENNReal.ofReal (w x)))) (hcomplete :
      (Submodule.span 𝕜 (Set.range (bareNormalizedLp (𝕜 := 𝕜) f w c hmem)))ᗮ = ⊥) (n : ℕ) :
    ⇑(hilbertBasisOfOrthogonalSystem f w c hwpos hwm hc horth hmem hcomplete n)
      =ᵐ[μ] fun x => (algebraMap ℝ 𝕜) (f n x * Real.sqrt (w x) / Real.sqrt (c n)) := by
  rw [coe_hilbertBasisOfOrthogonalSystem f w c hwpos hwm hc horth hmem hcomplete n]
  filter_upwards [coeFn_weightL2Isometry 𝕜 μ w hwpos hwm
      (bareNormalizedLp (𝕜 := 𝕜) f w c hmem n),
    (coeFn_bareNormalizedLp (𝕜 := 𝕜) f w c hmem n).filter_mono
      (absolutelyContinuous_withDensity_ofReal hwm hwpos).ae_le] with x hx hbare
  rw [hx, hbare, Algebra.smul_def, ← map_mul]
  congr 1
  ring

end TauCeti
