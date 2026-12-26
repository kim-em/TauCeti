/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedEval.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# The evaluation of $`A\langle X\rangle_T` as a ring homomorphism

The additive and multiplicative laws of Wedhorn's evaluation are proved in
{module}`TauCeti.RingTheory.Huber.WeightedEval.Map` and
{module}`TauCeti.RingTheory.Huber.WeightedEval.Mul` as statements about individual $`T`-restricted
series. On $`A\langle X\rangle_T` itself — where restrictedness is carried by membership rather than
by a hypothesis — they assemble into a ring homomorphism, which is the shape Proposition 5.50 needs.

Its continuity is
{name (scope := "TauCeti.RingTheory.Huber.WeightedEval.Continuous")}`TauCeti.Huber.continuous_weightedEvalHom`
in {module -checked}`TauCeti.RingTheory.Huber.WeightedEval.Continuous`. The uniqueness that makes
5.50 a _universal_ property is
{name (scope := "TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Polynomial")}`TauCeti.Huber.weightedRestrictedSubring_ringHom_ext_of_continuous`
in {module -checked}`TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Polynomial`;
{module -checked}`TauCeti.RingTheory.Huber.WeightedEval.UniversalProperty` puts the two together,
and its $`\exists!` statement identifies this homomorphism as the only continuous one with these
values on the generators.

## Main definitions

* {forward}`TauCeti.Huber.weightedEvalHom`: evaluation as a ring homomorphism from
  $`A\langle X\rangle_T` to $`B`.

## Main results

* {forward}`TauCeti.Huber.coe_weightedEvalHom`: it is {name}`TauCeti.Huber.weightedEval` on the
  underlying series, which is how every computation about it is done.
* {forward}`TauCeti.Huber.weightedEvalHom_weightedC` and
  {forward}`TauCeti.Huber.weightedEvalHom_weightedX`: it sends $`\operatorname{weightedC}(a)` to
  $`\varphi a` and $`\operatorname{weightedX}(i)` to $`b_i`.

## References

* {cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_], Proposition 5.50.
-/

public section

open Pointwise Topology

namespace TauCeti.Huber

variable {k : ℕ} {A B : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B] [CompleteSpace B]
  [T3Space B] {φ : A →+* B} {T : Fin k → Set A} {b : Fin k → B}

/-- *Wedhorn's evaluation as a ring homomorphism* from $`A\langle X\rangle_T` to $`B`, sending a
series to the sum of its terms at {lean}`b` along {lean}`φ`.

It is a homomorphism on $`A\langle X\rangle_T` rather than on all of $`A[[X]]`: the ring laws below
hold for {lean}`T`-restricted series, and membership in
{name}`TauCeti.Huber.weightedRestrictedSubring` is what carries that restrictedness. The hypotheses
are those of the summability theorem — {lean}`φ` continuous at zero and the weighted monomials
bounded — together with {lean}`IsWeightFamily T` for the domain to be a ring. -/
noncomputable def weightedEvalHom (hT : IsWeightFamily T) (hφ : ContinuousAt φ 0)
    (hb : IsWeightBounded φ T b) : weightedRestrictedSubring T hT →+* B where
  toFun f := weightedEval φ b (f : MvPowerSeries (Fin k) A)
  map_one' := by
    rw [OneMemClass.coe_one, ← MvPowerSeries.monomial_zero_one, weightedEval_monomial]
    simp
  map_mul' f g := weightedEval_mul hφ hb (mem_weightedRestrictedSubring.mp f.property)
    (mem_weightedRestrictedSubring.mp g.property)
  map_zero' := weightedEval_zero φ b
  map_add' f g := weightedEval_add hφ hb (mem_weightedRestrictedSubring.mp f.property)
    (mem_weightedRestrictedSubring.mp g.property)

/-- The homomorphism is {name}`TauCeti.Huber.weightedEval` on the underlying series. The body is not
exported, so this is how a consumer computes with it. -/
@[simp]
theorem coe_weightedEvalHom (hT : IsWeightFamily T) (hφ : ContinuousAt φ 0)
    (hb : IsWeightBounded φ T b) (f : weightedRestrictedSubring T hT) :
    weightedEvalHom hT hφ hb f = weightedEval φ b (f : MvPowerSeries (Fin k) A) := (rfl)

/-- The homomorphism sends the constant series $`\operatorname{weightedC}(a)` to {lean}`φ a`. -/
theorem weightedEvalHom_weightedC (hT : IsWeightFamily T) (hφ : ContinuousAt φ 0)
    (hb : IsWeightBounded φ T b) (a : A) :
    weightedEvalHom hT hφ hb (weightedC T hT a) = φ a := by
  rw [coe_weightedEvalHom, coe_weightedC, weightedEval_C]

/-- The homomorphism sends the {lean}`i`-th variable $`\operatorname{weightedX}(i)` to $`b_i`. -/
theorem weightedEvalHom_weightedX (hT : IsWeightFamily T) (hφ : ContinuousAt φ 0)
    (hb : IsWeightBounded φ T b) (i : Fin k) :
    weightedEvalHom hT hφ hb (weightedX T hT i) = b i := by
  rw [coe_weightedEvalHom, coe_weightedX, weightedEval_X]

end TauCeti.Huber

end
