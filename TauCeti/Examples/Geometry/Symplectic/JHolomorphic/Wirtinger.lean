/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Area
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the Wirtinger inequality and the energy–area chain on the complex line

For a compatible pair $`(\omega, J)` with metric $`g = \omega(\cdot, J \cdot)`, the partial
derivatives of a map $`u` from the standard complex line satisfy the pointwise chain

$`\tfrac{1}{2} |du|^2 \ge |\partial_s u \land \partial_t u|_g \ge \omega(\partial_s u, \partial_t u)`

({name}`TauCeti.SymplecticForm.two_mul_wedgeNorm_le_stdComplexLineEnergyDensity`,
{name}`TauCeti.SymplecticForm.Compatible.apply_le_wedgeNorm`). The first inequality is an equality
exactly when $`du` is conformal, the second exactly when $`du` has rank at most one or its image
plane is a $`J`-complex line with its complex orientation, and both together exactly when
$`\partial_t u = J \partial_s u`. This file tests these statements and their equality cases on
explicit vectors and maps into $`\mathbb{C}`, with the standard area form $`\omega = dx \land dy`
({name}`TauCeti.stdComplexSymplecticForm`), $`J = i` and the Euclidean metric. The energy density
{name}`TauCeti.SymplecticForm.stdComplexLineEnergyDensity` is the full $`|du|^2`, so
$`\tfrac{1}{2} |du|^2` is half of it. On $`\mathbb{C}` the energy density is
$`|\partial_s u|^2 + |\partial_t u|^2`
({name}`TauCeti.stdComplexSymplecticForm_stdComplexLineEnergyDensity`) and the metric area is
$`|\omega|` ({name}`TauCeti.stdComplexSymplecticForm_wedgeNorm`).

* *Witnesses for the Wirtinger equality case.* For $`v = 1` the vector $`w = i` gives the equality
  $`\omega(v, w) = 1 = |v \land w|`, with $`w = 0 v + 1 J v`
  ({forward (full := TauCeti.Examples.Wirtinger.stdComplexSymplecticForm_one_I)}`stdComplexSymplecticForm_one_I`).
  The vector $`w = -i` gives $`\omega(v, w) = -1 < 1 = |v \land w|`
  ({forward (full := TauCeti.Examples.Wirtinger.stdComplexSymplecticForm_one_neg_I)}`stdComplexSymplecticForm_one_neg_I`),
  although $`-i = 0 v + 1 (-J) v`: the equality planes of $`-J` are not those of $`J`. The vector
  $`w = 1 + i` gives the equality $`\omega(v, w) = 1 = |v \land w|`, with $`w = v + J v`, although
  $`g(v, w) = 1 \ne 0`
  ({forward (full := TauCeti.Examples.Wirtinger.stdComplexSymplecticForm_one_one_add_I)}`stdComplexSymplecticForm_one_one_add_I`):
  equality does not force $`w \bot v`.
* *The map $`u(s, t) = s`.* Its energy density is $`1`, so $`\tfrac{1}{2} |du|^2 = 1 / 2`, while its
  metric and symplectic areas are $`0`
  ({forward (full := TauCeti.Examples.Wirtinger.fderiv_ofReal_fst_densities)}`fderiv_ofReal_fst_densities`).
  The second inequality is an equality at rank one while the first is strict, and
  $`\partial_t u = 0 \ne i = J \partial_s u`
  ({forward (full := TauCeti.Examples.Wirtinger.not_isComplexLinearMap_fderiv_ofReal_fst)}`not_isComplexLinearMap_fderiv_ofReal_fst`).
* *Constant maps.* All three densities vanish and the differential is complex linear
  ({forward (full := TauCeti.Examples.Wirtinger.fderiv_const_densities)}`fderiv_const_densities`).
* *The map $`z \mapsto z^2`.* Here $`\partial_s u = 2 z` and $`\partial_t u = 2 i z`, and
  $`\tfrac{1}{2} |du|^2 = |\partial_s u \land \partial_t u| = \omega(\partial_s u, \partial_t u) = 4 |z|^2`
  at every point
  ({forward (full := TauCeti.Examples.Wirtinger.fderiv_sq_densities)}`fderiv_sq_densities`).
* *The map $`z \mapsto \operatorname{conj}(z)`.* Here $`\partial_s u = 1` and
  $`\partial_t u = -i = -J \partial_s u`, so
  $`\tfrac{1}{2} |du|^2 = |\partial_s u \land \partial_t u| = 1` but
  $`\omega(\partial_s u, \partial_t u) = -1`
  ({forward (full := TauCeti.Examples.Wirtinger.fderiv_conj_densities)}`fderiv_conj_densities`): the
  image planes are complex lines with the opposite orientation. Integrated over any measure $`\mu`,
  energy and metric area both equal the mass of $`\mu`, while the positive part of $`u^*\omega`
  integrates to zero
  ({forward (full := TauCeti.Examples.Wirtinger.stdComplexLineEnergy_fderiv_conj)}`stdComplexLineEnergy_fderiv_conj`,
  {forward (full := TauCeti.Examples.Wirtinger.stdComplexLineArea_fderiv_conj)}`stdComplexLineArea_fderiv_conj`,
  {forward (full := TauCeti.Examples.Wirtinger.lintegral_symplecticForm_fderiv_conj)}`lintegral_symplecticForm_fderiv_conj`).
  The orientation clause of the Wirtinger equality case is what separates $`\operatorname{conj}(z)`
  from $`z`.
* *The map $`x + i y \mapsto x + 2 i y`.* Here $`\partial_s u = 1` and
  $`\partial_t u = 2 i = 2 J \partial_s u`, so
  $`|\partial_s u \land \partial_t u| = 2 = \omega(\partial_s u, \partial_t u)`, the image planes
  being $`J`-complex with their complex orientation, but $`\tfrac{1}{2} |du|^2 = 5 / 2 > 2`
  ({forward (full := TauCeti.Examples.Wirtinger.fderiv_stretch_densities)}`fderiv_stretch_densities`),
  and $`u` is not $`J`-holomorphic
  ({forward (full := TauCeti.Examples.Wirtinger.not_isComplexLinearMap_fderiv_stretch)}`not_isComplexLinearMap_fderiv_stretch`).
  So the two equality cases are distinct: area equality without energy equality.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Lemma 2.2.1.
-/

public section

namespace TauCeti.Examples.Wirtinger

open Complex MeasureTheory SymplecticForm
open scoped ComplexConjugate

/-! ### Witnesses for the equality case of the Wirtinger inequality -/

/-- For $`v = 1` and $`w = i` the Wirtinger inequality is the equality
$`\omega(v, w) = 1 = |v \land w|`, and $`w = 0 v + 1 J v`. -/
theorem stdComplexSymplecticForm_one_I :
    stdComplexSymplecticForm 1 I = 1 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ) 1 I = 1 ∧
      I = (0 : ℝ) • (1 : ℂ) + (1 : ℝ) • AlmostComplexStructure.ofComplexModule ℂ 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · simp
  · simp [AlmostComplexStructure.ofComplexModule_apply]

/-- For $`v = 1` and $`w = -i` the Wirtinger inequality is strict,
$`\omega(v, w) = -1 < 1 = |v \land w|`, although $`w = 0 v + 1 (-J) v`: the equality planes
$`(v, -J v)` of $`-J` are not equality planes for $`J`. -/
theorem stdComplexSymplecticForm_one_neg_I :
    stdComplexSymplecticForm 1 (-I) = -1 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ) 1 (-I) = 1 ∧
      -I = (0 : ℝ) • (1 : ℂ) + (1 : ℝ) • (-AlmostComplexStructure.ofComplexModule ℂ) 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · simp
  · simp [AlmostComplexStructure.ofComplexModule_apply]

/-- For $`v = 1` the Wirtinger inequality is not an equality at $`w = -i`. -/
theorem stdComplexSymplecticForm_one_neg_I_lt_wedgeNorm :
    stdComplexSymplecticForm 1 (-I) <
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ) 1 (-I) := by
  obtain ⟨h₁, h₂, -⟩ := stdComplexSymplecticForm_one_neg_I
  rw [h₁, h₂]
  norm_num

/-- For $`v = 1` and $`w = 1 + i` the Wirtinger inequality is the equality
$`\omega(v, w) = 1 = |v \land w|`, with $`w = 1 v + 1 J v`, although $`g(v, w) = 1`: the equality
case does not force $`w` to be orthogonal to $`v`. -/
theorem stdComplexSymplecticForm_one_one_add_I :
    stdComplexSymplecticForm 1 (1 + I) = 1 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ) 1 (1 + I) =
        1 ∧
      stdComplexSymplecticForm.associatedBilinForm (AlmostComplexStructure.ofComplexModule ℂ) 1
        (1 + I) = 1 ∧
      1 + I = (1 : ℝ) • (1 : ℂ) + (1 : ℝ) • AlmostComplexStructure.ofComplexModule ℂ 1 := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [AlmostComplexStructure.ofComplexModule_apply]

/-! ### The map $`u(s, t) = s` -/

/-- The partial derivatives of $`u(s, t) = s` are $`\partial_s u = 1` and $`\partial_t u = 0`. -/
private lemma fderiv_ofReal_fst_apply (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p stdComplexLineReal = 1 ∧
      fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p stdComplexLineImag = 0 := by
  have h : fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p =
      ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).fderiv
  simp [h, stdComplexLineReal_eq, stdComplexLineImag_eq]

/-- For $`u(s, t) = s` the energy density $`|du|^2` is $`1`, so $`\tfrac{1}{2} |du|^2 = 1 / 2`,
while the metric area $`|\partial_s u \land \partial_t u|` and the symplectic area
$`\omega(\partial_s u, \partial_t u)` are $`0`: the second inequality of the chain is an equality at
rank one, the first is strict. -/
theorem fderiv_ofReal_fst_densities (p : ℝ × ℝ) :
    stdComplexSymplecticForm.stdComplexLineEnergyDensity
        (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p).toLinearMap = 1 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p stdComplexLineImag) = 0 ∧
      stdComplexSymplecticForm
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p stdComplexLineImag) = 0 := by
  obtain ⟨hs, ht⟩ := fderiv_ofReal_fst_apply p
  refine ⟨?_, ?_, ?_⟩
  · rw [stdComplexSymplecticForm_stdComplexLineEnergyDensity]
    simp [hs, ht]
  · simp [hs, ht]
  · simp [hs, ht]

/-- The differential of $`u(s, t) = s` is not complex linear:
$`\partial_t u = 0 \ne i = J \partial_s u`. -/
theorem not_isComplexLinearMap_fderiv_ofReal_fst (p : ℝ × ℝ) :
    ¬ IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule ℂ)
      (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p).toLinearMap := by
  obtain ⟨hs, ht⟩ := fderiv_ofReal_fst_apply p
  rw [isComplexLinearMap_stdComplexLine_iff]
  simp only [ContinuousLinearMap.coe_coe, hs, ht, AlmostComplexStructure.ofComplexModule_apply,
    smul_eq_mul, mul_one]
  exact Complex.I_ne_zero.symm

/-! ### Constant maps -/

/-- For a constant map all three densities vanish, and its differential is complex linear: the
combined equality case $`\partial_t u = J \partial_s u` includes rank zero. -/
theorem fderiv_const_densities (c : ℂ) (p : ℝ × ℝ) :
    stdComplexSymplecticForm.stdComplexLineEnergyDensity
        (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun _ : ℝ × ℝ => c) p).toLinearMap = 0 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun _ : ℝ × ℝ => c) p stdComplexLineReal)
        (fderiv ℝ (fun _ : ℝ × ℝ => c) p stdComplexLineImag) = 0 ∧
      stdComplexSymplecticForm
        (fderiv ℝ (fun _ : ℝ × ℝ => c) p stdComplexLineReal)
        (fderiv ℝ (fun _ : ℝ × ℝ => c) p stdComplexLineImag) = 0 ∧
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun _ : ℝ × ℝ => c) p).toLinearMap := by
  refine ⟨?_, by simp, by simp, ?_⟩
  · rw [stdComplexSymplecticForm_stdComplexLineEnergyDensity]
    simp
  · rw [isComplexLinearMap_stdComplexLine_iff]
    simp

/-! ### The map $`z \mapsto z^2` -/

/-- The partial derivatives of $`z \mapsto z^2`, with $`z = s + i t`, are $`\partial_s u = 2 z` and
$`\partial_t u = 2 i z`. -/
private lemma fderiv_sq_apply (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) p stdComplexLineReal =
        2 * equivRealProdCLM.symm p ∧
      fderiv ℝ (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) p stdComplexLineImag =
        2 * I * equivRealProdCLM.symm p := by
  have h := ((hasDerivAt_pow 2 (equivRealProdCLM.symm p)).hasFDerivAt.restrictScalars ℝ).comp p
    equivRealProdCLM.symm.hasFDerivAt
  -- The map is the composite of `z ↦ z ^ 2` with the coordinate equivalence.
  rw [show (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) =
    (fun z : ℂ => z ^ 2) ∘ equivRealProdCLM.symm from rfl, h.fderiv]
  constructor
  · simp
  · simp
    ring

/-- For the holomorphic map $`z \mapsto z^2` the whole chain is an equality,
$`\tfrac{1}{2} |du|^2 = |\partial_s u \land \partial_t u| = \omega(\partial_s u, \partial_t u) = 4 |z|^2`,
at every point $`z = s + i t`. -/
theorem fderiv_sq_densities (p : ℝ × ℝ) :
    stdComplexSymplecticForm.stdComplexLineEnergyDensity
        (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) p).toLinearMap / 2 =
        4 * ‖equivRealProdCLM.symm p‖ ^ 2 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) p stdComplexLineImag) =
        4 * ‖equivRealProdCLM.symm p‖ ^ 2 ∧
      stdComplexSymplecticForm
        (fderiv ℝ (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) p stdComplexLineImag) =
        4 * ‖equivRealProdCLM.symm p‖ ^ 2 := by
  obtain ⟨hs, ht⟩ := fderiv_sq_apply p
  set z := equivRealProdCLM.symm p
  have hω : stdComplexSymplecticForm (2 * z) (2 * I * z) = 4 * ‖z‖ ^ 2 := by
    simp only [stdComplexSymplecticForm_apply, Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [stdComplexSymplecticForm_stdComplexLineEnergyDensity]
    simp only [ContinuousLinearMap.coe_coe, hs, ht, norm_mul, Complex.norm_I, Complex.norm_ofNat]
    ring
  · rw [hs, ht, stdComplexSymplecticForm_wedgeNorm, hω, abs_of_nonneg (by positivity)]
  · rw [hs, ht, hω]

/-! ### The map $`z \mapsto \operatorname{conj}(z)` -/

/-- The partial derivatives of $`z \mapsto \operatorname{conj}(z)` are $`\partial_s u = 1` and
$`\partial_t u = -i`. -/
private lemma fderiv_conj_apply (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineReal = 1 ∧
      fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineImag = -I := by
  have h : fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p =
      (conjCLE : ℂ →L[ℝ] ℂ).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :=
    ((conjCLE : ℂ →L[ℝ] ℂ).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)).fderiv
  simp [h]

/-- For the antiholomorphic map $`z \mapsto \operatorname{conj}(z)`,
$`\tfrac{1}{2} |du|^2 = |\partial_s u \land \partial_t u| = 1` but
$`\omega(\partial_s u, \partial_t u) = -1`: the first inequality of the chain is an equality and the
second is not. -/
theorem fderiv_conj_densities (p : ℝ × ℝ) :
    stdComplexSymplecticForm.stdComplexLineEnergyDensity
        (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p).toLinearMap / 2 = 1 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineImag) = 1 ∧
      stdComplexSymplecticForm
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineImag) =
        -1 := by
  obtain ⟨hs, ht⟩ := fderiv_conj_apply p
  refine ⟨?_, ?_, ?_⟩
  · rw [stdComplexSymplecticForm_stdComplexLineEnergyDensity]
    simp only [ContinuousLinearMap.coe_coe, hs, ht]
    norm_num
  · simp [hs, ht]
  · simp [hs, ht]

/-- The image planes of $`z \mapsto \operatorname{conj}(z)` are complex lines with the opposite
orientation: $`\partial_t u = -J \partial_s u`. -/
theorem fderiv_conj_apply_stdComplexLineImag (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineImag =
      -AlmostComplexStructure.ofComplexModule ℂ
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineReal) := by
  obtain ⟨hs, ht⟩ := fderiv_conj_apply p
  simp [hs, ht, AlmostComplexStructure.ofComplexModule_apply]

/-- The energy of $`z \mapsto \operatorname{conj}(z)` over a measure {lean}`μ` is the mass of
{lean}`μ`. -/
theorem stdComplexLineEnergy_fderiv_conj {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (x : X → ℝ × ℝ) :
    stdComplexSymplecticForm.stdComplexLineEnergy (AlmostComplexStructure.ofComplexModule ℂ)
      (fun a => (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) (x a)).toLinearMap)
      μ = μ Set.univ := by
  rw [stdComplexLineEnergy_def]
  simp_rw [(fderiv_conj_densities _).1]
  simp

/-- The metric area of $`z \mapsto \operatorname{conj}(z)` over a measure {lean}`μ` is the mass of
{lean}`μ`, its energy.
-/
theorem stdComplexLineArea_fderiv_conj {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (x : X → ℝ × ℝ) :
    stdComplexSymplecticForm.stdComplexLineArea (AlmostComplexStructure.ofComplexModule ℂ)
      (fun a => (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) (x a)).toLinearMap)
      μ = μ Set.univ := by
  rw [stdComplexLineArea_def]
  simp_rw [ContinuousLinearMap.coe_coe, (fderiv_conj_densities _).2.1]
  simp

/-- The positive part of the symplectic area density $`u^*\omega` of
$`z \mapsto \operatorname{conj}(z)` integrates to zero over every measure. Compare
{name}`stdComplexLineEnergy_fderiv_conj` and {name}`stdComplexLineArea_fderiv_conj`, by which its
energy and metric area are the mass of the measure. -/
theorem lintegral_symplecticForm_fderiv_conj {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (x : X → ℝ × ℝ) :
    ∫⁻ a, ENNReal.ofReal (stdComplexSymplecticForm
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) (x a) stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) (x a) stdComplexLineImag))
      ∂μ = 0 := by
  simp_rw [(fderiv_conj_densities _).2.2]
  simp

/-! ### The map $`x + i y \mapsto x + 2 i y` -/

/-- The partial derivatives of $`x + i y \mapsto x + 2 i y` are $`\partial_s u = 1` and
$`\partial_t u = 2 i`. -/
private lemma fderiv_stretch_apply (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineReal = 1 ∧
      fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineImag = 2 * I := by
  set L : ℝ × ℝ →L[ℝ] ℂ := ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (2 * I)
  have hL : (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) = L := by
    ext q
    simp [L]
    ring
  rw [hL, L.fderiv]
  simp [L, stdComplexLineReal_eq, stdComplexLineImag_eq]

/-- For the stretch $`x + i y \mapsto x + 2 i y`,
$`|\partial_s u \land \partial_t u| = 2 = \omega(\partial_s u, \partial_t u)` but
$`\tfrac{1}{2} |du|^2 = 5 / 2`: the second inequality of the chain is an equality and the first is
not. -/
theorem fderiv_stretch_densities (p : ℝ × ℝ) :
    stdComplexSymplecticForm.stdComplexLineEnergyDensity
        (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p).toLinearMap / 2 = 5 / 2 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineImag) = 2 ∧
      stdComplexSymplecticForm
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineImag) = 2 := by
  obtain ⟨hs, ht⟩ := fderiv_stretch_apply p
  refine ⟨?_, ?_, ?_⟩
  · rw [stdComplexSymplecticForm_stdComplexLineEnergyDensity]
    simp only [ContinuousLinearMap.coe_coe, hs, ht, norm_mul, Complex.norm_I, Complex.norm_ofNat]
    norm_num
  · simp [hs, ht]
  · simp [hs, ht]

/-- The image planes of the stretch $`x + i y \mapsto x + 2 i y` are $`J`-complex lines with their
complex orientation: $`\partial_t u = 0 \partial_s u + 2 J \partial_s u`, which is the equality case
of the Wirtinger inequality
({name}`TauCeti.SymplecticForm.Compatible.apply_eq_wedgeNorm_iff_of_linearIndependent`). -/
theorem fderiv_stretch_apply_stdComplexLineImag (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineImag =
      (0 : ℝ) • fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineReal +
        (2 : ℝ) • AlmostComplexStructure.ofComplexModule ℂ
          (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineReal) := by
  obtain ⟨hs, ht⟩ := fderiv_stretch_apply p
  simp [hs, ht, AlmostComplexStructure.ofComplexModule_apply]

/-- The stretch $`x + i y \mapsto x + 2 i y` is not $`J`-holomorphic:
$`\partial_t u = 2 i \ne i = J \partial_s u`. -/
theorem not_isComplexLinearMap_fderiv_stretch (p : ℝ × ℝ) :
    ¬ IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule ℂ)
      (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p).toLinearMap := by
  obtain ⟨hs, ht⟩ := fderiv_stretch_apply p
  rw [isComplexLinearMap_stdComplexLine_iff]
  simp only [ContinuousLinearMap.coe_coe, hs, ht, AlmostComplexStructure.ofComplexModule_apply,
    smul_eq_mul, mul_one]
  intro h
  have := congrArg Complex.im h
  norm_num at this

end TauCeti.Examples.Wirtinger
