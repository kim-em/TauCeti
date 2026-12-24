/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman
public import TauCeti.Geometry.Symplectic.Manifold.Prod
public import TauCeti.LinearAlgebra.Dimension.FactFinrank
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The Liouville measure of a product

Let $`\sigma` and $`\tau` be two-forms on second-countable manifolds $`M` and $`N` modelled on
spaces of dimensions $`2n` and $`2m`. The product $`M \times N` carries the product form
$`\sigma \oplus \tau = \operatorname{pr}_1^* \sigma + \operatorname{pr}_2^* \tau`
({name}`TauCeti.SmoothTwoForm.prod`), and its Liouville measure is the product of the Liouville
measures of the factors ({forward}`TauCeti.SmoothTwoForm.liouvilleMeasure_prod`):

$`|(\sigma \oplus \tau)^{n + m} / (n + m)!| = |\sigma^n / n!| \otimes |\tau^m / m!|`.

The volume form $`(\sigma \oplus \tau)^{n + m} / (n + m)!` takes the value
$`(\sigma^n / n!)(u) \cdot (\tau^m / m!)(w)` on the tangent vectors $`(u_i, 0)` followed by
$`(0, w_j)` ({name}`TauCeti.SmoothTwoForm.volumeForm_prod_apply_append`), and the measure of a top
form factoring in this way on product frames is the product measure
({name}`TauCeti.RoughForm.measure_eq_prod`). No nondegeneracy is needed: a degenerate factor makes
both sides vanish where it degenerates.

Pushing forward along a product map $`\mu \times \nu`, such as the moment map $`(\mu, \nu)` of the
product of two Hamiltonian torus actions, gives the product of the Duistermaat–Heckman measures
({forward}`TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure_prod`).

## Main results

* {forward}`TauCeti.SmoothTwoForm.liouvilleMeasure_prod`: the Liouville measure of a product is the
  product of the Liouville measures.
* {forward}`TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure_prod`: the Duistermaat–Heckman measure
  of a product map is the product of the Duistermaat–Heckman measures.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.1 (the Liouville and Duistermaat–Heckman measures).
-/

public section

noncomputable section

open Module MeasureTheory Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {n m : ℕ}

section Measure

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  [Fact (finrank ℝ E = 2 * n)] [Fact (finrank ℝ F = 2 * m)]

/-- *The Liouville measure of a product is the product of the Liouville measures.* For two-forms
{lean}`σ` and {lean}`τ` on second-countable manifolds modelled on spaces of dimensions $`2n` and
$`2m`, the Liouville measure $`|(\sigma \oplus \tau)^{n + m} / (n + m)!|` of the product form on
$`M \times N` is the product measure of $`|\sigma^n / n!|` and $`|\tau^m / m!|`. Neither form needs
to be nondegenerate. -/
@[simp]
theorem liouvilleMeasure_prod (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) :
    (prod σ τ).liouvilleMeasure (n + m) = (σ.liouvilleMeasure n).prod (τ.liouvilleMeasure m) := by
  rw [liouvilleMeasure_def, liouvilleMeasure_def, liouvilleMeasure_def]
  exact RoughForm.measure_eq_prod (Nat.mul_add 2 n m).symm
    ((σ.volumeForm n).isSmoothForm.of_le bot_le) ((τ.volumeForm m).isSmoothForm.of_le bot_le)
    fun x y v w ↦ volumeForm_prod_apply_append σ τ (x, y) v w

/-- *The Duistermaat–Heckman measure of a product.* For measurable maps {lean}`μ` on {lean}`M` and
{lean}`ν` on {lean}`N`, such as the moment maps of two Hamiltonian torus actions, the
Duistermaat–Heckman measure of $`\sigma \oplus \tau` and the product map $`\mu \times \nu` is the
product of the Duistermaat–Heckman measures of {lean}`μ` and of {lean}`ν`. -/
theorem duistermaatHeckmanMeasure_prod {G G' : Type*} [MeasurableSpace G] [MeasurableSpace G']
    (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) {μ : M → G} {ν : N → G'}
    (hμ : Measurable μ) (hν : Measurable ν) :
    (prod σ τ).duistermaatHeckmanMeasure (n + m) (Prod.map μ ν) =
      (σ.duistermaatHeckmanMeasure n μ).prod (τ.duistermaatHeckmanMeasure m ν) := by
  rw [duistermaatHeckmanMeasure_def, duistermaatHeckmanMeasure_def,
    duistermaatHeckmanMeasure_def, liouvilleMeasure_prod, Measure.map_prod_map _ _ hμ hν]

end Measure

end TauCeti.SmoothTwoForm
