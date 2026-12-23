/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Model
import scripts.DocRoles

set_option doc.verso true

/-!
# The composition law of the integrated action on a Banach space

Let $`e` be a vacuum for a Heisenberg datum $`\beta` and a measure $`\mu` on $`W`, and $`\varrho` a
representation of $`\beta` on a complex Banach space $`X`. The reproducing model $`M(\beta, e)` acts
on $`X` by the integrated action $`(v, f) \mapsto \int v(y) \cdot \varrho(y) f \, d\mu(y)`
({name}`TauCeti.HeisenbergDatum.Representation.integrated`). For a translation invariant $`\mu` this
action composes as the action of the model on itself does:
$`\int v \varrho \left(\int w \varrho f\right) = w(0) \cdot \int v \varrho f`. So the integrated
action of the vacuum vector, $`P f = \int e(y) \cdot \varrho(y) f \, d\mu(y)`, is idempotent and
$`P \varrho(y) P = e y \cdot P`; and a bounded linear map $`T` from the model to $`X` that
intertwines the Heisenberg operators with $`\varrho` is $`v \mapsto \int v \varrho \, (T(e))`, with
$`P(T(e)) = T(e)`.

## Main results

* {forward}`TauCeti.HeisenbergDatum.Representation.integrated_integrated`: for translation invariant
  $`\mu`, the composition law
  $`\int v \varrho \left(\int w \varrho f\right) = w(0) \cdot \int v \varrho f`.
* {forward}`TauCeti.HeisenbergDatum.Representation.isIdempotentElem_integrated_vacuum`,
  {forward}`TauCeti.HeisenbergDatum.Representation.integrated_vacuum_mul_mul_integrated_vacuum`: for
  translation invariant $`\mu`, $`P \cdot P = P` and $`P \cdot \varrho(y) \cdot P = e(y) \cdot P`.
* {forward}`TauCeti.HeisenbergDatum.Representation.eq_flip_integrated_of_intertwines`,
  {forward}`TauCeti.HeisenbergDatum.Representation.integrated_vacuum_apply_of_intertwines`: for
  translation invariant $`\mu`, an intertwiner $`T` out of the model is
  $`v \mapsto \int v \varrho \, (T(e))`, and $`P(T(e)) = T(e)`.

## References

* The reproducing model, its Heisenberg operators, the integrated action and superposition are
  those of {module}`TauCeti.Analysis.HeisenbergModel.Model`.
-/

public noncomputable section

open MeasureTheory ContinuousLinearMap

namespace TauCeti.HeisenbergDatum.Representation

open ReproducingModel (vacuum heisenbergRep integrated_vacuum)

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {β : HeisenbergDatum W}

variable [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  {μ : Measure W} {e : W → ℂ} [he : β.IsVacuum μ e]
  [μ.IsAddLeftInvariant] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] (ϱ : β.Representation X)

/-- The _composition law_ of the integrated action, for a translation invariant measure {lean}`μ`:
$`\int v(y) \cdot \varrho(y) \left(\int w(z) \cdot \varrho(z) f \, d\mu(z)\right) d\mu(y) = w(0) \cdot \int v(y) \cdot \varrho(y) f \, d\mu(y)`.
-/
@[simp]
theorem integrated_integrated (v w : ReproducingModel β μ e) (f : X) :
    ϱ.integrated μ e v (ϱ.integrated μ e w f) = w 0 • ϱ.integrated μ e v f := by
  -- `u ↦ ∫ u ϱ f` intertwines the model with `ϱ`, and the model acts on itself by
  -- `integrated_eq_smul`.
  have h := map_integrated_of_intertwines heisenbergRep ((ϱ.integrated μ e).flip f) v w
    (ϱ' := ϱ) fun y u ↦ by simp
  simpa using h.symm

/-- For a translation invariant measure {lean}`μ`, the integrated action $`P` of the vacuum vector
is idempotent. -/
theorem isIdempotentElem_integrated_vacuum :
    IsIdempotentElem (ϱ.integrated μ e (vacuum : ReproducingModel β μ e)) := by
  rw [IsIdempotentElem]
  ext f
  simp [he.apply_zero]

/-- For a translation invariant measure {lean}`μ`, the integrated action $`P` of the vacuum vector
satisfies $`P \cdot \varrho(y) \cdot P = e(y) \cdot P`. -/
theorem integrated_vacuum_mul_mul_integrated_vacuum (y : W) :
    ϱ.integrated μ e (vacuum : ReproducingModel β μ e) * ϱ y *
      ϱ.integrated μ e (vacuum : ReproducingModel β μ e) =
      e y • ϱ.integrated μ e (vacuum : ReproducingModel β μ e) := by
  ext f
  simp [← integrated_heisenbergRep, he.apply_neg]

/-- For a translation invariant measure {lean}`μ`, a bounded linear map {lean}`T` from the model to
{lean}`X` that intertwines the Heisenberg operators with {lean}`ϱ` is the integrated action on
$`T(e)`: $`T(v) = \int v(y) \cdot \varrho(y) (T(e)) \, d\mu(y)`. -/
theorem eq_flip_integrated_of_intertwines (T : ReproducingModel β μ e →L[ℂ] X)
    (hT : ∀ y v, T (heisenbergRep y v) = ϱ y (T v)) :
    T = (ϱ.integrated μ e).flip (T vacuum) := by
  ext v
  conv_lhs => rw [← integrated_vacuum v]
  exact map_integrated_of_intertwines _ T v vacuum hT

/-- For a translation invariant measure {lean}`μ`, the image $`T(e)` of the vacuum vector under a
bounded linear map that intertwines the Heisenberg operators with {lean}`ϱ` is fixed by the
integrated action of the vacuum vector. -/
theorem integrated_vacuum_apply_of_intertwines (T : ReproducingModel β μ e →L[ℂ] X)
    (hT : ∀ y v, T (heisenbergRep y v) = ϱ y (T v)) :
    ϱ.integrated μ e vacuum (T vacuum) = T vacuum :=
  congr($(ϱ.eq_flip_integrated_of_intertwines T hT) vacuum).symm

end TauCeti.HeisenbergDatum.Representation
