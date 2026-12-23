/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import TauCeti.MeasureTheory.Integral.PosSemidef
import scripts.DocRoles

set_option doc.verso true

/-!
# Mixtures of positive definite functions

An integral $`z \mapsto \int F(x, z)\, d\mu(x)` of positive definite functions $`F(x)` is positive
definite as soon as it exists at every point: its quadratic forms are integrals of nonnegative
quadratic forms.

## Main results

* {forward}`TauCeti.isPositiveDefinite_integral`: mixtures of positive definite functions on an
  involutive additive monoid.
* {forward}`TauCeti.isPositiveDefiniteSub_integral`: mixtures of positive definite functions on an
  additive group.

The result follows the file MSSS/RandomFields/SpaceTime.lean of B. Braams,
[lean-MSSS](https://github.com/bjbraams/lean-MSSS) ({url}`https://github.com/bjbraams/lean-MSSS`).

## References

* C. Gaetan, X. Guyon, _Spatial Statistics and Modeling_, Springer, 2010, Proposition 1.1(5b).
-/

public section

noncomputable section

open MeasureTheory
open scoped ComplexOrder

namespace TauCeti

/-- *Mixtures of positive definite functions on an involutive monoid.* If every $`F(x)` is positive
definite on an involutive additive monoid and every $`x \mapsto F x z` is {lean}`μ`-integrable, then
the mixture $`z \mapsto \int F(x, z)\, d\mu(x)` is positive definite. -/
theorem isPositiveDefinite_integral {M X : Type*} [AddMonoid M] [StarAddMonoid M]
    [MeasurableSpace X] {μ : Measure X} {F : X → M → ℂ} (hp : ∀ x, IsPositiveDefinite (F x))
    (hi : ∀ z, Integrable (fun x ↦ F x z) μ) :
    IsPositiveDefinite fun z ↦ ∫ x, F x z ∂μ := by
  apply IsPositiveDefinite.of_posSemidef
  refine Matrix.posSemidef_iff_forall_posSemidef_submatrix.mpr fun n v ↦ ?_
  exact posSemidef_integral (ae_of_all _ fun x ↦ (hp x).posSemidef.submatrix v)
    (fun i j ↦ hi (v i + star (v j)))

/-- *Mixtures* of positive definite functions: if every $`F(x)` is positive definite and
$`x \mapsto F x z` is {lean}`μ`-integrable for every $`z`, then $`z \mapsto \int F(x, z)\, d\mu(x)`
is positive definite. -/
theorem isPositiveDefiniteSub_integral {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} {F : X → G → ℂ} (hp : ∀ x, IsPositiveDefiniteSub (F x))
    (hi : ∀ z, Integrable (fun x ↦ F x z) μ) :
    IsPositiveDefiniteSub fun z ↦ ∫ x, F x z ∂μ :=
  isPositiveDefiniteSub_iff_isPositiveDefinite.mpr <|
    isPositiveDefinite_integral (fun x ↦ (hp x).isPositiveDefinite) fun _ ↦ hi _

end TauCeti
