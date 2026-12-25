/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.CompactMonoid
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Algebra
public import TauCeti.NumberTheory.Padics.Measure.Units.Moments
public import TauCeti.NumberTheory.Padics.WeightSpace.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Units
import Mathlib.NumberTheory.Padics.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrating weights against measures on $`\mathbb{Z}_p^x`

Let $`K` be a complete ultrametric normed commutative $`\mathbb{Q}_p`-algebra, such as
$`\mathbb{C}_p`. Integrating a weight $`\kappa : \mathbb{Z}_p^x \to K^x` against a measure
$`\mu \in D(\mathbb{Z}_p^x, K)` gives the _measure pairing_

$`\operatorname{measurePairing}(K, \mu, \kappa) = \int \kappa(x)\, d\mu(x)`,

a $`K`-algebra homomorphism from the convolution algebra of $`K`-valued measures to the algebra of
$`K`-valued functions on weights. The weights separate $`K`-valued measures
({forward}`TauCeti.measurePairing_injective`), at every prime $`p`. The power weights
$`x \mapsto x^k` already suffice: their integrals are the positive moments of $`\mu`, and a measure
on $`\mathbb{Z}_p^x` whose positive moments vanish is zero
({name}`AbstractMeasure.units_eq_zero_of_positive_moments`), because its pushforward to
$`\mathbb{Z}_p` then has constant Amice transform.

For a complete normed field $`K` over $`\mathbb{Q}_p`, an integral measure
$`\nu \in D(\mathbb{Z}_p^x, \mathbb{Z}_p)` extends to a $`K`-valued measure of norm at most one, and
pairing it with weights gives the _measure function_

$`\operatorname{measureFun}(K, \nu, \kappa) = \int \kappa(x)\, d\nu(x)`

({forward}`TauCeti.measurePairing_extendCoefficients`). It is a bounded function on the set of
$`K`-valued weights; this is how an integral measure on $`\mathbb{Z}_p^x`, such as a $`p`-adic
$`L`-function, is evaluated at weights. No topology on the set of weights or on measures is
involved.

A field-valued weight takes values of norm one, because $`\mathbb{Z}_p^x` is compact, so
$`|\operatorname{measureFun}(K, \nu, \kappa)|` is at most the norm of the extended measure, which is
at most one ({forward}`TauCeti.norm_measureFun_le`, {forward}`TauCeti.norm_measureFun_le_one`).
Every Dirac measure attains this bound. Integration against a character is multiplicative for
convolution, so {forward}`TauCeti.measureFun` $`K` is a ring homomorphism from the convolution ring
of integral measures to the ring of $`K`-valued functions on weights. Since coefficient extension is
injective, the weights also separate integral measures ({forward}`TauCeti.measureFun_injective`).

## Main definitions

* {forward}`TauCeti.measurePairing` $`K`: the $`K`-algebra homomorphism
  $`\mu \mapsto (\kappa \mapsto \int \kappa\, d\mu)` on $`K`-valued measures.
* {forward}`TauCeti.measureFun` $`K`: the ring homomorphism
  $`\nu \mapsto (\kappa \mapsto \int \kappa\, d\nu)` on integral measures.

## Main results

* {forward}`TauCeti.measurePairing_dirac`:
  $`\operatorname{measurePairing}(K, \delta_x, \kappa) = \kappa(x)`.
* {forward}`TauCeti.measurePairing_injective`: weights separate $`K`-valued measures.
* {forward}`TauCeti.measurePairing_extendCoefficients`: the measure function is the measure pairing
  of the extended measure.
* {forward}`TauCeti.measureFun_dirac`:
  $`\operatorname{measureFun}(K, \delta_x, \kappa) = \kappa(x)`.
* {forward}`TauCeti.measureFun_inclusion_pow`: the integral of the power weight $`x \mapsto x^k` is
  the image in $`K` of the moment $`\nu(x \mapsto x^k)`.
* {forward}`TauCeti.norm_measureFun_le`, {forward}`TauCeti.norm_measureFun_le_one`: the bound
  $`|\operatorname{measureFun}(K, \nu, \kappa)| \le \|\nu_K\| \le 1`, attained by Dirac measures
  ({forward}`TauCeti.norm_measureFun_dirac`).
* {forward}`TauCeti.measureFun_injective`: weights separate integral measures.

## References

* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, §§3.6 and 4,
  Definition 3.34, Lemma 3.36, Proposition 3.16 and Remark 3.47.
-/

public section

open AbstractMeasure ContinuousMonoidHom
open scoped AbstractMeasure

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

section MeasurePairing

variable (K : Type*) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]

/-- The _measure pairing_ of {lean}`K`-valued measures on $`\mathbb{Z}_p^x` with {lean}`K`-valued
weights: a measure $`\mu \in D(\mathbb{Z}_p^x, K)` goes to the function
$`\kappa \mapsto \int \kappa\, d\mu` on weights. It is a {lean}`K`-algebra homomorphism for the
convolution product of measures. -/
noncomputable def measurePairing : D(ℤ_[p]ˣ, K) →ₐ[K] (WeightSpace p K → K) :=
  AlgHom.pi fun κ ↦ κ.unitsVal.characterIntegralAlgHom

variable {K}

/-- The measure pairing integrates the weight against the measure. -/
@[simp]
theorem measurePairing_apply (μ : D(ℤ_[p]ˣ, K)) (κ : WeightSpace p K) :
    measurePairing K μ κ = μ κ.unitsVal.toContinuousMap :=
  (AlgHom.pi_apply _ μ κ).trans (characterIntegralAlgHom_apply _ μ)

/-- The measure pairing of a Dirac measure is evaluation of the weight. -/
theorem measurePairing_dirac (x : ℤ_[p]ˣ) (κ : WeightSpace p K) :
    measurePairing K (dirac K x) κ = κ x := by
  simp

end MeasurePairing

section Separation

variable (K : Type*) [NormedCommRing K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
  [CompleteSpace K]

/-- *Weights separate measures on $`\mathbb{Z}_p^x`*: a measure on $`\mathbb{Z}_p^x` with values in
a complete ultrametric normed commutative $`\mathbb{Q}_p`-algebra {lean}`K`, such as
$`\mathbb{C}_p`, is determined by its integrals against the {lean}`K`-valued weights. The power
weights $`x \mapsto x^k` already suffice. -/
theorem measurePairing_injective : Function.Injective (measurePairing (p := p) K) := by
  -- The `ℤ_p`-algebra structure of `K` through `ℚ_p`, and its absence of additive torsion.
  let : Algebra ℤ_[p] K := Algebra.compHom K (algebraMap ℤ_[p] ℚ_[p])
  have : IsBoundedSMul ℤ_[p] K := .of_norm_smul_le fun r x ↦ norm_smul_le (r : ℚ_[p]) x
  let : Module ℚ K := Module.compHom K (algebraMap ℚ ℚ_[p])
  have := HasUniqueDiv.of_module_rat (M := K)
  refine (injective_iff_map_eq_zero _).2 fun μ hμ ↦
    units_eq_zero_of_positive_moments μ fun k _ ↦ ?_
  have h := congrFun hμ (WeightSpace.inclusion K ^ k)
  rw [measurePairing_apply, Pi.zero_apply] at h
  convert h using 2
  ext u
  simp [Algebra.compHom_smul_def, Algebra.smul_def]

end Separation

section MeasureFun

variable (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
  [CompleteSpace K]

/-- The _measure function_ of integral measures on $`\mathbb{Z}_p^x` with values in a complete
normed $`\mathbb{Q}_p`-algebra {lean}`K`: a measure $`\nu \in D(\mathbb{Z}_p^x, \mathbb{Z}_p)` goes
to the function $`\kappa \mapsto \int \kappa\, d\nu_K` on {lean}`K`-valued weights, where $`\nu_K`
is the coefficient extension of $`\nu` to {lean}`K`. It is a ring homomorphism for the convolution
product of measures.
-/
noncomputable def measureFun : D(ℤ_[p]ˣ, ℤ_[p]) →+* (WeightSpace p K → K) :=
  RingHom.pi fun κ ↦
    κ.unitsVal.extendedCharacterRingHom (padicIntAlgebraMap p K)
      (norm_padicIntAlgebraMap_le_one norm_one.le)

variable {K}

/-- The measure function integrates the weight against the coefficient extension of the
measure. -/
theorem measureFun_apply (ν : D(ℤ_[p]ˣ, ℤ_[p])) (κ : WeightSpace p K) :
    measureFun K ν κ =
      extendCoefficients (padicIntAlgebraMap p K) (norm_padicIntAlgebraMap_le_one norm_one.le) ν
        κ.unitsVal.toContinuousMap :=
  extendedCharacterRingHom_apply _ _ _ ν

/-- The measure function of an integral measure is the measure pairing of its coefficient
extension. -/
theorem measurePairing_extendCoefficients (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    measurePairing K (extendCoefficients (padicIntAlgebraMap p K)
      (norm_padicIntAlgebraMap_le_one norm_one.le) ν) = measureFun K ν :=
  funext fun κ ↦ by rw [measurePairing_apply, measureFun_apply]

/-- The measure function of a Dirac measure is evaluation of the weight. -/
@[simp]
theorem measureFun_dirac (x : ℤ_[p]ˣ) (κ : WeightSpace p K) :
    measureFun K (dirac ℤ_[p] x) κ = κ x :=
  (extendedCharacterRingHom_dirac _ _ _ x).trans (κ.unitsVal_apply x)

/-- The integral of the power weight $`x \mapsto x^k` is the image in {lean}`K` of the moment
$`\nu(x \mapsto x^k)`. -/
theorem measureFun_inclusion_pow (ν : D(ℤ_[p]ˣ, ℤ_[p])) (k : ℕ) :
    measureFun K ν (WeightSpace.inclusion K ^ k) =
      padicIntAlgebraMap p K (ν (PadicInt.unitsPowCharacter p k).toContinuousMap) := by
  rw [← characterIntegralAlgHom_apply]
  exact extendedCharacterRingHom_apply_eq_characterIntegralAlgHom _ _ _
    (continuous_padicIntAlgebraMap (continuous_algebraMap ℚ_[p] K)) _
    (fun x ↦ by simp [pow_apply]) ν

/-- Dirac measures attain the bound {forward}`norm_measureFun_le_one` at every weight. -/
theorem norm_measureFun_dirac (x : ℤ_[p]ˣ) (κ : WeightSpace p K) :
    ‖measureFun K (dirac ℤ_[p] x) κ‖ = 1 := by
  simpa using norm_apply_eq_one_of_compactSpace κ x

variable (K) in
/-- *Weights separate integral measures*: an integral measure on $`\mathbb{Z}_p^x` is determined by
its integrals against the {lean}`K`-valued weights. The power weights $`x \mapsto x^k` already
suffice. -/
theorem measureFun_injective : Function.Injective (measureFun (p := p) K) := fun ν ν' h ↦
  extendCoefficients_injective _ (norm_padicIntAlgebraMap_le_one norm_one.le)
    padicIntAlgebraMap_injective <| measurePairing_injective K <| by
    rw [measurePairing_extendCoefficients, measurePairing_extendCoefficients, h]

end MeasureFun

section Norm

variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
  [CompleteSpace K]

/-- The measure function is bounded by the norm of the coefficient extension of the measure. -/
theorem norm_measureFun_le (ν : D(ℤ_[p]ˣ, ℤ_[p])) (κ : WeightSpace p K) :
    ‖measureFun K ν κ‖ ≤ ‖toCLMEquiv
      (extendCoefficients (padicIntAlgebraMap p K) (norm_padicIntAlgebraMap_le_one norm_one.le)
        ν)‖ := by
  -- The weight takes values of norm one, so its test function has norm at most one.
  have hκ : ‖κ.unitsVal.toContinuousMap‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ by
      simpa using (norm_apply_eq_one_of_compactSpace κ x).le
  rw [measureFun_apply, ← coe_toCLMEquiv]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hκ)

/-- The measure function of an integral measure takes values in the closed unit ball. -/
theorem norm_measureFun_le_one (ν : D(ℤ_[p]ˣ, ℤ_[p])) (κ : WeightSpace p K) :
    ‖measureFun K ν κ‖ ≤ 1 :=
  (norm_measureFun_le ν κ).trans
    (norm_toCLMEquiv_extendCoefficients_le _ (norm_padicIntAlgebraMap_le_one norm_one.le) ν)

end Norm

/-! The measure function is additive on sums and multiplicative on convolutions of Dirac measures,
and $`\delta_a - \delta_b` vanishes at the trivial weight but not at the weight $`x \mapsto x`. Over
$`\mathbb{C}_p` the weights separate bounded measures at every prime. -/

section Examples

variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
  [CompleteSpace K]

example (a b : ℤ_[p]ˣ) (κ : WeightSpace p K) :
    measureFun K (dirac ℤ_[p] a + dirac ℤ_[p] b) κ = κ a + κ b := by
  simp

example (a b : ℤ_[p]ˣ) (κ : WeightSpace p K) :
    measureFun K (dirac ℤ_[p] a * dirac ℤ_[p] b) κ = κ a * κ b := by
  simp [dirac_mul_dirac]

example (a b : ℤ_[p]ˣ) : measureFun K (dirac ℤ_[p] a - dirac ℤ_[p] b) 1 = 0 := by
  simp

example {a b : ℤ_[p]ˣ} (hab : a ≠ b) :
    measureFun K (dirac ℤ_[p] a - dirac ℤ_[p] b) (WeightSpace.inclusion K) ≠ 0 := by
  simpa [sub_eq_zero, PadicInt.coe_inj, Units.val_inj] using hab

/-- Over `ℂ_p`, at every prime `p`, a bounded measure on `ℤ_pˣ` is determined by its integrals
against the weights. -/
example : Function.Injective (measurePairing (p := p) ℂ_[p]) :=
  measurePairing_injective ℂ_[p]

/-- Over `ℂ_p`, the measure function of an integral measure is bounded by one. -/
example (ν : D(ℤ_[p]ˣ, ℤ_[p])) (κ : WeightSpace p ℂ_[p]) : ‖measureFun ℂ_[p] ν κ‖ ≤ 1 :=
  norm_measureFun_le_one ν κ

end Examples

end TauCeti
