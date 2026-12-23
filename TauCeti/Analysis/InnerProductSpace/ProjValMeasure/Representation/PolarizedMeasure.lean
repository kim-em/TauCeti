/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
public import TauCeti.Analysis.InnerProductSpace.PolarizedMeasure
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Representation.DiagonalMeasure
public import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
public import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# Polarized complex measures of a continuous-function representation

Let $`\pi`, a unital star algebra homomorphism from $`C(K, \mathbb{C})` to the continuous
$`\mathbb{C}`-linear operators on $`H`, be a unital star representation on a complex Hilbert space,
with $`K` compact Hausdorff. Each vector $`\xi` has a finite regular diagonal measure $`\mu_{\xi}`,
with $`\int f \, d\mu_{\xi} = \langle \xi, \pi(f)\, \xi \rangle` for continuous $`f`
({name}`StarAlgHom.representationDiagMeasure`). Complex polarization of these diagonal measures
gives, for every pair of vectors, a complex measure

$`\mu_{\psi,\xi} = \frac{1}{4} \left(\mu_{\xi+\psi} + i \mu_{\xi+i\psi} - \mu_{\xi-\psi} - i \mu_{\xi-i\psi}\right)`

with $`\int f \, d\mu_{\psi,\xi} = \langle \psi, \pi(f)\, \xi \rangle` for every continuous $`f`,
the integral being taken through the multiplication pairing
$`\mathbb{C} \times \mathbb{C} \to \mathbb{C}`. Its variation is dominated by the average of the
four diagonal measures, so it is finite and regular. By the uniqueness theorem for scalar measures
of regular variation on a compact Hausdorff space
({name}`MeasureTheory.VectorMeasure.ext_of_integral_eq_on_continuousMap`), $`\mu_{\psi,\xi}` is the
only such measure. Uniqueness gives its algebraic laws: it is conjugate-linear in $`\psi`, linear in
$`\xi`, conjugate-symmetric, and on the diagonal it is $`\mu_{\xi}` regarded as a complex measure.

Integrating a bounded Borel symbol $`f` against these measures defines the matrix elements
$`\langle \psi, T_f \xi \rangle = \int f \, d\mu_{\psi,\xi}` of an operator $`T_f` that extends
$`\pi` from continuous to bounded Borel symbols
({name (scope := "TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Representation.BorelOperator")}`StarAlgHom.representationBorelOperator`).
The total variation bound $`|\mu_{\psi,\xi}|(K) \le 2 \|\psi\| \|\xi\|` makes this sesquilinear form
bounded.

## Main declarations

* {forward_lean}`StarAlgHom.representationPolarizedMeasure π ψ ξ`: the polarized complex measure
  $`\mu_{\psi,\xi}`.
* {forward}`StarAlgHom.integral_representationPolarizedMeasure`:
  $`\int f \, d\mu_{\psi,\xi} = \langle \psi, \pi(f)\, \xi \rangle` for continuous $`f`.
* {forward}`StarAlgHom.eq_representationPolarizedMeasure_iff`: characterization among complex
  measures of regular variation.
* {forward}`StarAlgHom.regular_variation_representationPolarizedMeasure`: the variation is regular.
* {forward}`StarAlgHom.variation_representationPolarizedMeasure_univ_le`: the total variation is at
  most $`2 \|\psi\| \|\xi\|`.
* {forward}`StarAlgHom.representationPolarizedMeasure_self`: the diagonal case.
* {forward}`StarAlgHom.representationPolarizedMeasure_add_left` and its companions: sesquilinearity.
* {forward}`StarAlgHom.representationPolarizedMeasure_swap_apply`: conjugate symmetry.

## References

* W. Rudin, _Real and Complex Analysis_, 3rd ed., McGraw-Hill (1987), Theorem 6.19.
* J. B. Conway, _A Course in Functional Analysis_, 2nd ed., Springer (1990), §IX.1.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.VectorMeasure ContinuousMap
open scoped InnerProductSpace ENNReal NNReal

namespace StarAlgHom

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
  [BorelSpace K]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (π : C(K, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- The diagonal measure at {lean}`v`, regarded as a complex measure with constant density $`1`. -/
private abbrev diagComplex (v : H) : ComplexMeasure K :=
  (representationDiagMeasure π v).withDensityᵥ fun _ => (1 : ℂ)

/-- The *polarized complex measure* $`\mu_{\psi,\xi}` of a representation of $`C(K, \mathbb{C})`,
the complex polarization
$`\frac{1}{4} \left(\mu_{\xi+\psi} + i \mu_{\xi+i\psi} - \mu_{\xi-\psi} - i \mu_{\xi-i\psi}\right)`
of the diagonal measures ({name}`TauCeti.polarizedMeasure`). It is the unique complex measure of
regular variation with $`\int f \, d\mu_{\psi,\xi} = \langle \psi, \pi(f)\, \xi \rangle` for every
continuous $`f` ({forward}`eq_representationPolarizedMeasure_iff`). It is conjugate-linear in
{lean}`ψ` and linear in {lean}`ξ`. -/
def representationPolarizedMeasure (ψ ξ : H) : ComplexMeasure K :=
  TauCeti.polarizedMeasure (representationDiagMeasure π) ψ ξ

/-- The value of the polarized measure on a measurable set, by the polarization formula. -/
theorem representationPolarizedMeasure_apply (ψ ξ : H) {B : Set K} (hB : MeasurableSet B) :
    representationPolarizedMeasure π ψ ξ B =
      (1 / 4 : ℂ) * ((representationDiagMeasure π (ξ + ψ)).real B +
        Complex.I * (representationDiagMeasure π (ξ + Complex.I • ψ)).real B -
        (representationDiagMeasure π (ξ - ψ)).real B -
        Complex.I * (representationDiagMeasure π (ξ - Complex.I • ψ)).real B) :=
  TauCeti.polarizedMeasure_apply _ ψ ξ hB

/-- The polarized measure has regular variation. -/
instance regular_variation_representationPolarizedMeasure (ψ ξ : H) :
    (representationPolarizedMeasure π ψ ξ).variation.Regular :=
  (Measure.absolutelyContinuous_of_le_smul
    (TauCeti.variation_polarizedMeasure_le (representationDiagMeasure π) ψ ξ)).regular

/-- Integration of a continuous function against the diagonal measure regarded as a complex
measure gives the diagonal matrix coefficient. -/
private theorem integral_diagComplex (v : H) (f : C(K, ℂ)) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; diagComplex π v] = ⟪v, π f v⟫_ℂ := by
  rw [integral_mul_withDensityᵥ_one, integral_representationDiagMeasure]

/-- Integrating a continuous function against the polarized measure gives the matrix coefficient
{lean}`⟪ψ, π f ξ⟫_ℂ`. -/
theorem integral_representationPolarizedMeasure (ψ ξ : H) (f : C(K, ℂ)) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; representationPolarizedMeasure π ψ ξ] =
      ⟪ψ, π f ξ⟫_ℂ := by
  have hf (μ : ComplexMeasure K) : μ.Integrable f := f.integrable _
  rw [representationPolarizedMeasure, TauCeti.polarizedMeasure_def, integral_smul_vectorMeasure_mul,
    integral_sub_vectorMeasure (hf _) (hf _), integral_sub_vectorMeasure (hf _) (hf _),
    integral_add_vectorMeasure (hf _) (hf _)]
  simp only [integral_smul_vectorMeasure_mul, integral_diagComplex]
  exact (π f).inner_polarization ψ ξ

/-- A complex measure of regular variation equals the polarized measure $`\mu_{\psi,\xi}` iff its
integral of every continuous $`f` is $`\langle \psi, \pi(f)\, \xi \rangle`. -/
theorem eq_representationPolarizedMeasure_iff (ψ ξ : H) (μ : ComplexMeasure K)
    [μ.variation.Regular] :
    μ = representationPolarizedMeasure π ψ ξ ↔
      ∀ f : C(K, ℂ), ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = ⟪ψ, π f ξ⟫_ℂ :=
  ⟨fun h => h ▸ integral_representationPolarizedMeasure π ψ ξ, fun h =>
    ext_of_integral_eq_on_continuousMap fun f => by
      rw [h, integral_representationPolarizedMeasure]⟩

/-- On the diagonal, the polarized measure is the diagonal measure $`\mu_{\xi}` regarded as a
complex measure, that is, with constant complex density $`1`. -/
theorem representationPolarizedMeasure_self (ξ : H) :
    representationPolarizedMeasure π ξ ξ =
      (representationDiagMeasure π ξ).withDensityᵥ fun _ => (1 : ℂ) := by
  have : ((representationDiagMeasure π ξ).withDensityᵥ fun _ => (1 : ℂ)).variation.Regular := by
    rw [Measure.variation_withDensityᵥ_one]
    infer_instance
  exact ((eq_representationPolarizedMeasure_iff π ξ ξ _).2 (integral_diagComplex π ξ)).symm

/-- On the diagonal, the polarized measure takes the real values of the diagonal measure. -/
theorem representationPolarizedMeasure_self_apply (ξ : H) {B : Set K} (hB : MeasurableSet B) :
    representationPolarizedMeasure π ξ ξ B = (representationDiagMeasure π ξ).real B := by
  simp [representationPolarizedMeasure_self, withDensityᵥ_one_apply hB]

/-- On the diagonal, the variation of the polarized measure is the diagonal measure. -/
@[simp]
theorem variation_representationPolarizedMeasure_self (ξ : H) :
    (representationPolarizedMeasure π ξ ξ).variation = representationDiagMeasure π ξ := by
  rw [representationPolarizedMeasure_self, Measure.variation_withDensityᵥ_one]

/-- The polarized measure is additive in its first argument. -/
theorem representationPolarizedMeasure_add_left (ψ ψ' ξ : H) :
    representationPolarizedMeasure π (ψ + ψ') ξ =
      representationPolarizedMeasure π ψ ξ + representationPolarizedMeasure π ψ' ξ :=
  ((eq_representationPolarizedMeasure_iff π _ _ _).2 fun f => by
    rw [integral_add_vectorMeasure (f.integrable _) (f.integrable _),
      integral_representationPolarizedMeasure, integral_representationPolarizedMeasure,
      inner_add_left]).symm

/-- The polarized measure is additive in its second argument. -/
theorem representationPolarizedMeasure_add_right (ψ ξ ξ' : H) :
    representationPolarizedMeasure π ψ (ξ + ξ') =
      representationPolarizedMeasure π ψ ξ + representationPolarizedMeasure π ψ ξ' :=
  ((eq_representationPolarizedMeasure_iff π _ _ _).2 fun f => by
    rw [integral_add_vectorMeasure (f.integrable _) (f.integrable _),
      integral_representationPolarizedMeasure, integral_representationPolarizedMeasure,
      _root_.map_add, inner_add_right]).symm

/-- The polarized measure is conjugate-homogeneous in its first argument. -/
theorem representationPolarizedMeasure_smul_left (c : ℂ) (ψ ξ : H) :
    representationPolarizedMeasure π (c • ψ) ξ =
      star c • representationPolarizedMeasure π ψ ξ :=
  ((eq_representationPolarizedMeasure_iff π _ _ _).2 fun f => by
    rw [integral_smul_vectorMeasure_mul, integral_representationPolarizedMeasure,
      inner_smul_left, starRingEnd_apply]).symm

/-- The polarized measure is homogeneous in its second argument. -/
theorem representationPolarizedMeasure_smul_right (c : ℂ) (ψ ξ : H) :
    representationPolarizedMeasure π ψ (c • ξ) = c • representationPolarizedMeasure π ψ ξ :=
  ((eq_representationPolarizedMeasure_iff π _ _ _).2 fun f => by
    rw [integral_smul_vectorMeasure_mul, integral_representationPolarizedMeasure, _root_.map_smul,
      inner_smul_right]).symm

/-- The polarized measure vanishes when its first argument is zero. -/
@[simp]
theorem representationPolarizedMeasure_zero_left (ξ : H) :
    representationPolarizedMeasure π 0 ξ = 0 := by
  simpa using representationPolarizedMeasure_add_left π 0 0 ξ

/-- The polarized measure vanishes when its second argument is zero. -/
@[simp]
theorem representationPolarizedMeasure_zero_right (ψ : H) :
    representationPolarizedMeasure π ψ 0 = 0 := by
  simpa using representationPolarizedMeasure_add_right π ψ 0 0

/-- The total variation of the polarized measure $`\mu_{\psi,\xi}` is at most $`2 \|\psi\| \|\xi\|`.
-/
theorem variation_representationPolarizedMeasure_univ_le (ψ ξ : H) :
    (representationPolarizedMeasure π ψ ξ).variation Set.univ ≤
      ENNReal.ofReal (2 * ‖ψ‖ * ‖ξ‖) :=
  TauCeti.variation_polarizedMeasure_univ_le _ (representationDiagMeasure_real_univ π)
    (representationPolarizedMeasure_smul_left π) (representationPolarizedMeasure_smul_right π) ψ ξ

/-- *Conjugate symmetry.* Exchanging the two vectors conjugates the polarized measure. -/
theorem representationPolarizedMeasure_swap_apply (ψ ξ : H) (B : Set K) :
    representationPolarizedMeasure π ξ ψ B =
      starRingEnd ℂ (representationPolarizedMeasure π ψ ξ B) :=
  TauCeti.polarizedMeasure_swap_apply _
    (fun _ v hc ↦ representationDiagMeasure_smul_of_norm_eq_one π hc v) ψ ξ B

end StarAlgHom
