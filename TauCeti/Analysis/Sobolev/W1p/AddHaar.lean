/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Sobolev.WeakDeriv.AddHaar
import scripts.DocRoles

set_option doc.verso true

/-!
# $`W^{1,p}(\Omega)` does not depend on the choice of Haar measure

Let $`\mu` and $`\nu` be additive Haar measures on a finite-dimensional real inner product space
$`E`. They differ by a positive finite factor, $`\nu = c \cdot \mu`
({name}`MeasureTheory.Measure.isAddLeftInvariant_eq_smul`), so they have the same null sets, the
same $`L^p` functions, and the same weak derivatives
({name}`TauCeti.HasWeakFDerivOn.of_isAddHaarMeasure`). Hence $`W^{1,p}(\Omega)` built on $`\mu` and
on $`\nu` consist of the same functions, with equivalent norms. This file packages this as a
continuous linear equivalence

$`\operatorname{addHaarEquivL}(\mu, \nu)`, a continuous $`\mathbb{R}`-linear equivalence from
$`W^{1,p}_\mu(\Omega)` to $`W^{1,p}_\nu(\Omega)`,

which keeps the value and the weak gradient of every function
({forward}`TauCeti.W1p.value_addHaarEquivL_ae`, {forward}`TauCeti.W1p.gradient_addHaarEquivL_ae`),
commutes with restriction to smaller open sets and with the embedding of test functions, and
preserves $`W^{1,p}_0(\Omega)` in both directions
({forward}`TauCeti.W1p.addHaarEquivL_mem_w1p0Submodule_iff`).

Results proved for one Haar measure, typically
{name (full := MeasureTheory.MeasureSpace.volume)}`volume`, transfer through it to every other
additive Haar measure, such as the one an energy form or a boundary-value problem is stated with.

## Main declarations

* {forward}`TauCeti.W1p.addHaarEquivL`: the equivalence, with
  {forward}`TauCeti.W1p.addHaarEquivL_symm`.
* {forward}`TauCeti.W1p.value_addHaarEquivL_ae` and
  {forward}`TauCeti.W1p.gradient_addHaarEquivL_ae`: it is the identity on values and gradients.
* {forward}`TauCeti.W1p.addHaarEquivL_restrictL` and
  {forward}`TauCeti.W1p.addHaarEquivL_ofTestFunctionₗ`: it commutes with restriction and with the
  embedding of test functions.
* {forward}`TauCeti.W1p.addHaarEquivL_mem_w1p0Submodule_iff`: it preserves zero boundary values.
* {forward}`TauCeti.W1p.exists_eLpNorm_value_le_of_isAddHaarMeasure`: bounds
  $`\|u\|_{L^s} \le C \|u\|_{W^{1,p}}` transfer from one Haar measure to another.
* {forward}`TauCeti.W1p.isCompactOperator_value_of_addHaar`: compactness of the value map
  $`W^{1,p}(\Omega) \to L^p(\Omega)` passes from one Haar measure to another.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Distributions

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] (mu nu : Measure E) [mu.IsAddHaarMeasure]
  [nu.IsAddHaarMeasure] {Omega U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The identity of value-gradient jets -/

omit [Fact (1 ≤ p)] in
/-- On an open set, $`\nu` is at most the finite multiple
$`\operatorname{addHaarScalarFactor}(\nu, \mu)` of $`\mu`. -/
private theorem restrict_le_smul_restrict (Omega : Opens E) :
    nu.restrict Omega ≤ (nu.addHaarScalarFactor mu : ℝ≥0∞) • mu.restrict Omega := by
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul nu mu]
  rw [Measure.restrict_smul]
  exact le_rfl

omit [Fact (1 ≤ p)] in
/-- Almost-everywhere statements on $`\Omega` pass from $`\mu` to $`\nu`. -/
private theorem ae_restrict_le (Omega : Opens E) :
    ae (nu.restrict Omega) ≤ ae (mu.restrict Omega) :=
  ((Measure.absolutelyContinuous_isAddHaarMeasure nu mu).restrict _).ae_le

/-- The identity of value-gradient jets, from $`L^p(\Omega, \mu)` to $`L^p(\Omega, \nu)`. -/
private def jetL : Sobolev1JetLp mu Omega p →L[ℝ] Sobolev1JetLp nu Omega p :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.coe_ne_top (restrict_le_smul_restrict mu nu Omega)

private theorem coeFn_jetL (J : Sobolev1JetLp mu Omega p) :
    jetL mu nu J =ᵐ[nu.restrict Omega] J :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ J

/-- The jet of a Sobolev function for $`\mu` is one for $`\nu`. -/
private theorem jetL_mem_w1pSubmodule (u : W1p mu Omega p) :
    jetL mu nu (u : Sobolev1JetLp mu Omega p) ∈ w1pSubmodule nu Omega p := by
  rw [mem_w1pSubmodule_iff_hasWeakFDerivOn]
  set J := jetL mu nu (u : Sobolev1JetLp mu Omega p)
  have hJ := coeFn_jetL mu nu (u : Sobolev1JetLp mu Omega p)
  have hvalue : Sobolev1JetLp.value J =ᵐ[nu.restrict Omega] W1p.value u := by
    filter_upwards [Sobolev1JetLp.value_apply_ae J,
      (W1p.value_apply_ae u).filter_mono (ae_restrict_le mu nu _), hJ] with x hJv huv hJu
    rw [hJv, huv, hJu]
  have hgradient : Sobolev1JetLp.gradient J =ᵐ[nu.restrict Omega] W1p.gradient u := by
    filter_upwards [Sobolev1JetLp.gradient_apply_ae J,
      (W1p.gradient_apply_ae u).filter_mono (ae_restrict_le mu nu _), hJ] with x hJg hug hJu
    rw [hJg, hug, hJu]
  refine ((W1p.hasWeakFDerivOn u).of_isAddHaarMeasure nu).congr_ae hvalue.symm
    |>.congr_ae_deriv ?_
  filter_upwards [hgradient] with x hx
  rw [Sobolev1JetLp.candidateWeakFDeriv_def, hx]

/-- The identity of $`W^{1,p}(\Omega)`, from $`\mu` to $`\nu`, as a bounded operator. -/
private def addHaarL : W1p mu Omega p →L[ℝ] W1p nu Omega p :=
  ContinuousLinearMap.codRestrict
    ((jetL mu nu).comp (w1pSubmodule mu Omega p).toSubmodule.subtypeL)
    (w1pSubmodule nu Omega p).toSubmodule (jetL_mem_w1pSubmodule mu nu)

private theorem value_addHaarL_ae (u : W1p mu Omega p) :
    W1p.value (addHaarL mu nu u) =ᵐ[nu.restrict Omega] W1p.value u := by
  filter_upwards [W1p.value_apply_ae (addHaarL mu nu u),
    coeFn_jetL mu nu (u : Sobolev1JetLp mu Omega p),
    (W1p.value_apply_ae u).filter_mono (ae_restrict_le mu nu _)] with x h1 h2 h3
  rw [h1, h3]
  exact congrArg WithLp.fst h2

private theorem gradient_addHaarL_ae (u : W1p mu Omega p) :
    W1p.gradient (addHaarL mu nu u) =ᵐ[nu.restrict Omega] W1p.gradient u := by
  filter_upwards [W1p.gradient_apply_ae (addHaarL mu nu u),
    coeFn_jetL mu nu (u : Sobolev1JetLp mu Omega p),
    (W1p.gradient_apply_ae u).filter_mono (ae_restrict_le mu nu _)] with x h1 h2 h3
  rw [h1, h3]
  exact congrArg WithLp.snd h2

private theorem addHaarL_addHaarL (u : W1p mu Omega p) :
    addHaarL nu mu (addHaarL mu nu u) = u := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_addHaarL_ae nu mu (addHaarL mu nu u),
    (value_addHaarL_ae mu nu u).filter_mono (ae_restrict_le nu mu _)] with x h1 h2
  rw [h1, h2]

/-! ### The equivalence -/

/-- *$`W^{1,p}(\Omega)` does not depend on the Haar measure.* For additive Haar measures $`\mu` and
$`\nu`, the identity on functions is a continuous linear equivalence between $`W^{1,p}(\Omega)`
built on $`\mu` and $`W^{1,p}(\Omega)` built on $`\nu`: it keeps the value
({forward}`TauCeti.W1p.value_addHaarEquivL_ae`) and the weak gradient
({forward}`TauCeti.W1p.gradient_addHaarEquivL_ae`). -/
def W1p.addHaarEquivL : W1p mu Omega p ≃L[ℝ] W1p nu Omega p :=
  ContinuousLinearEquiv.ofContinuousLinearMap (addHaarL mu nu) (addHaarL nu mu)
    (ContinuousLinearMap.ext (addHaarL_addHaarL nu mu))
    (ContinuousLinearMap.ext (addHaarL_addHaarL mu nu))

/-- The value of {lean}`u` is kept by {name}`TauCeti.W1p.addHaarEquivL`. -/
theorem W1p.value_addHaarEquivL_ae (u : W1p mu Omega p) :
    W1p.value (W1p.addHaarEquivL mu nu u) =ᵐ[nu.restrict Omega] W1p.value u :=
  value_addHaarL_ae mu nu u

/-- The weak gradient of {lean}`u` is kept by {name}`TauCeti.W1p.addHaarEquivL`. -/
theorem W1p.gradient_addHaarEquivL_ae (u : W1p mu Omega p) :
    W1p.gradient (W1p.addHaarEquivL mu nu u) =ᵐ[nu.restrict Omega] W1p.gradient u :=
  gradient_addHaarL_ae mu nu u

/-- The change of Haar measure preserves almost-everywhere nonnegativity of the value. -/
theorem W1p.value_addHaarEquivL_ae_nonneg {u : W1p mu Omega p}
    (hu : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) :
    ∀ᵐ x ∂nu.restrict Omega, 0 ≤ W1p.value (W1p.addHaarEquivL mu nu u) x := by
  filter_upwards [W1p.value_addHaarEquivL_ae mu nu u, hu.filter_mono (ae_restrict_le mu nu _)]
    with x h1 h2
  rw [h1]
  exact h2

/-- The inverse of the change of Haar measure from $`\mu` to $`\nu` is the one from $`\nu` to
$`\mu`. -/
@[simp]
theorem W1p.addHaarEquivL_symm :
    (W1p.addHaarEquivL mu nu : W1p mu Omega p ≃L[ℝ] W1p nu Omega p).symm =
      W1p.addHaarEquivL nu mu :=
  ContinuousLinearEquiv.symm_ofContinuousLinearMap _ _ _ _

/-- A Sobolev function for $`\nu` is equal to the image of one for $`\mu` exactly when their values
agree almost everywhere on $`\Omega`. -/
theorem W1p.addHaarEquivL_eq_iff {u : W1p mu Omega p} {v : W1p nu Omega p} :
    W1p.addHaarEquivL mu nu u = v ↔ W1p.value u =ᵐ[nu.restrict Omega] W1p.value v := by
  refine ⟨fun h => h ▸ (W1p.value_addHaarEquivL_ae mu nu u).symm, fun h => ?_⟩
  exact W1p.ext_value (Lp.ext ((W1p.value_addHaarEquivL_ae mu nu u).trans h))

/-- The change of Haar measure commutes with restriction to a smaller open set. -/
@[simp]
theorem W1p.addHaarEquivL_restrictL (hU : U ≤ Omega) (u : W1p mu Omega p) :
    W1p.addHaarEquivL mu nu (W1p.restrictL hU u) =
      W1p.restrictL hU (W1p.addHaarEquivL mu nu u) := by
  rw [W1p.addHaarEquivL_eq_iff]
  filter_upwards [(W1p.value_restrictL_ae hU u).filter_mono (ae_restrict_le mu nu _),
    W1p.value_restrictL_ae hU (W1p.addHaarEquivL mu nu u),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU)
      (W1p.value_addHaarEquivL_ae mu nu u)] with x h1 h2 h3
  rw [h1, h2, h3]

/-- The change of Haar measure sends an embedded test function to the same test function. -/
@[simp]
theorem W1p.addHaarEquivL_ofTestFunctionₗ (φ : 𝓓(Omega, ℝ)) :
    W1p.addHaarEquivL mu nu (W1p.ofTestFunctionₗ mu Omega p φ) =
      W1p.ofTestFunctionₗ nu Omega p φ := by
  rw [W1p.addHaarEquivL_eq_iff]
  filter_upwards [(W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) φ).filter_mono
      (ae_restrict_le mu nu _), W1p.value_ofTestFunctionₗ_ae (mu := nu) (p := p) φ]
    with x h1 h2
  rw [h1, h2]

omit [Fact (1 ≤ p)] in
/-- The change of Haar measure maps $`W^{1,p}_0(\Omega)` into $`W^{1,p}_0(\Omega)`. -/
private theorem addHaarEquivL_mem_w1p0Submodule [Fact (1 ≤ p)] {u : W1p mu Omega p}
    (hu : u ∈ w1p0Submodule mu Omega p) :
    W1p.addHaarEquivL mu nu u ∈ w1p0Submodule nu Omega p := by
  refine w1p0Submodule_subset_of_isClosed (p := p)
    ((w1p0Submodule nu Omega p).isClosed.preimage (W1p.addHaarEquivL mu nu).continuous)
    (fun φ => ?_) hu
  rw [Set.mem_preimage, W1p.addHaarEquivL_ofTestFunctionₗ]
  exact W1p.ofTestFunctionₗ_mem_w1p0Submodule φ

/-- *The change of Haar measure preserves zero boundary values*: {lean}`u` lies in
$`W^{1,p}_0(\Omega)` for $`\mu` exactly when its image lies in $`W^{1,p}_0(\Omega)` for $`\nu`. -/
@[simp]
theorem W1p.addHaarEquivL_mem_w1p0Submodule_iff {u : W1p mu Omega p} :
    W1p.addHaarEquivL mu nu u ∈ w1p0Submodule nu Omega p ↔ u ∈ w1p0Submodule mu Omega p := by
  refine ⟨fun hu => ?_, addHaarEquivL_mem_w1p0Submodule mu nu⟩
  have h := addHaarEquivL_mem_w1p0Submodule nu mu hu
  rwa [← W1p.addHaarEquivL_symm, ContinuousLinearEquiv.symm_apply_apply] at h

/-- *$`L^s` bounds on the values do not depend on the Haar measure.* If
$`\|u\|_{L^s(\Omega, \mu)} \le C \|u\|_{W^{1,p}_\mu(\Omega)}` for every
$`u \in W^{1,p}_{\mu}(\Omega)`, then $`\|u\|_{L^s(\Omega, \nu)} \le C' \|u\|_{W^{1,p}_\nu(\Omega)}`
for every $`u \in W^{1,p}_{\nu}(\Omega)`, for some constant $`C'`. -/
theorem W1p.exists_eLpNorm_value_le_of_isAddHaarMeasure {s : ℝ≥0∞}
    (h : ∃ C : ℝ≥0, ∀ u : W1p mu Omega p,
      eLpNorm (W1p.value u) s (mu.restrict Omega) ≤ C * ‖u‖ₑ) :
    ∃ C : ℝ≥0, ∀ u : W1p nu Omega p,
      eLpNorm (W1p.value u) s (nu.restrict Omega) ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC⟩ := h
  set c := nu.addHaarScalarFactor mu
  let A : W1p nu Omega p →L[ℝ] W1p mu Omega p :=
    (W1p.addHaarEquivL nu mu : W1p nu Omega p ≃L[ℝ] W1p mu Omega p)
  have hK : (c : ℝ≥0∞) ^ (1 / s).toReal * C * ‖A‖ₑ ≠ ∞ := by
    have : (c : ℝ≥0∞) ^ (1 / s).toReal ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top
    finiteness
  refine ⟨((c : ℝ≥0∞) ^ (1 / s).toReal * C * ‖A‖ₑ).toNNReal, fun u => ?_⟩
  rw [ENNReal.coe_toNNReal hK]
  -- `ν` is at most a finite multiple of `μ`, and the value of `u` is kept by the change of measure.
  calc eLpNorm (W1p.value u) s (nu.restrict Omega)
      ≤ (c : ℝ≥0∞) ^ (1 / s).toReal * eLpNorm (W1p.value u) s (mu.restrict Omega) :=
        eLpNorm_le_of_measure_le_smul (restrict_le_smul_restrict mu nu Omega)
    _ = (c : ℝ≥0∞) ^ (1 / s).toReal * eLpNorm (W1p.value (W1p.addHaarEquivL nu mu u)) s
          (mu.restrict Omega) := by
        rw [eLpNorm_congr_ae (W1p.value_addHaarEquivL_ae nu mu u)]
    _ ≤ (c : ℝ≥0∞) ^ (1 / s).toReal * (C * (‖A‖ₑ * ‖u‖ₑ)) := by
        gcongr
        refine (hC _).trans ?_
        gcongr
        simpa only [A, ContinuousLinearEquiv.coe_coe] using A.le_opENorm u
    _ = (c : ℝ≥0∞) ^ (1 / s).toReal * C * ‖A‖ₑ * ‖u‖ₑ := by ring

/-! ### Compactness of the value map -/

variable {mu nu} in
/-- *Rellich compactness does not depend on the Haar measure.* If the value map
$`W^{1,p}(\Omega) \to L^p(\Omega)` is a compact operator for one additive Haar measure $`\nu`, it is
one for every additive Haar measure $`\mu`: the value map for $`\mu` is the one for $`\nu` between
the change of measure {name}`TauCeti.W1p.addHaarEquivL` μ ν and the identity
$`L^p(\Omega, \nu) \to L^p(\Omega, \mu)`. -/
theorem W1p.isCompactOperator_value_of_addHaar
    (hK : IsCompactOperator (W1p.value (mu := nu) (Omega := Omega) (p := p))) :
    IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := p)) := by
  let C : Lp ℝ p (nu.restrict (Omega : Set E)) →L[ℝ] Lp ℝ p (mu.restrict (Omega : Set E)) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.coe_ne_top (restrict_le_smul_restrict nu mu Omega)
  convert (hK.clm_comp C).comp_clm
    (W1p.addHaarEquivL mu nu (Omega := Omega) (p := p)).toContinuousLinearMap using 1
  ext1 u
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.coe_ne_top
      (restrict_le_smul_restrict nu mu Omega) (W1p.value (W1p.addHaarEquivL mu nu u)),
    (W1p.value_addHaarEquivL_ae mu nu u).filter_mono (ae_restrict_le nu mu _)] with x h1 h2
  simp only [Function.comp_apply, C, ContinuousLinearEquiv.coe_coe] at h1 h2 ⊢
  rw [h1, h2]

end TauCeti
