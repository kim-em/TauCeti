/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedEval.UniversalProperty
public import TauCeti.Topology.Algebra.Ring.Ideal
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# The map induced on a quotient of $`A\langle X\rangle_T`

Wedhorn's Example 6.38(a) presents a rational localisation $`A\langle T/s\rangle` as a quotient
$`C / \mathfrak{a}` of a ring of restricted power series, and one of the two maps that identify them
goes _out_ of that quotient. This file supplies it: an evaluation (a ring homomorphism from
$`A\langle X\rangle_T` to $`B`) that kills an ideal $`\mathfrak{a}` factors through
$`A\langle X\rangle_T / \mathfrak{a}`, and the factorisation is again continuous.

The same factorisation exists one level up, as
{name (scope := "TauCeti.RingTheory.Huber.Pair")}`TauCeti.Huber.Pair.Hom.quotientLift`
for morphisms of Huber pairs. The two differ in what the objects carry: a Huber pair comes with a
ring of integral elements and its morphisms must preserve it, whereas Wedhorn's
Proposition 5.50 — the universal property being transported here — speaks about ring
homomorphisms of topological rings and asks for no such structure. Use the pair-level version when
the source and target are Huber pairs, and this one otherwise.

## What is _not_ assumed, and why it is worth saying

$`\mathfrak{a}` is *not* assumed closed. Closedness of $`\mathfrak{a}` is what makes
$`C / \mathfrak{a}` separated ({name}`Ideal.Quotient.instT1Space`), and Example 6.38 does need it —
but for the _other_ direction, where $`C / \mathfrak{a}` is the complete Hausdorff nonarchimedean
*target* of the universal property of $`A\langle T/s\rangle`, alongside
{name (scope := "TauCeti.Topology.Algebra.Nonarchimedean.Quotient")}`Ideal.Quotient.instNonarchimedeanRing`.
For a map _out_ of $`C / \mathfrak{a}` none of that is used: the quotient topology exists for any
ideal, and it is all the argument needs. The hypothesis is therefore omitted rather than carried,
and a consumer that also needs $`C / \mathfrak{a}` to be a well-behaved target should assume
closedness alongside.

## Main definitions

* {forward}`TauCeti.Huber.weightedEvalQuotientHom`: the induced ring homomorphism
  from $`A\langle X\rangle_T / \mathfrak{a}` to $`B`.

## Main results

* {forward}`TauCeti.Huber.weightedEvalQuotientHom_comp_mk`: it is a factorisation of
  {name}`TauCeti.Huber.weightedEvalHom` through the quotient map. This is the property that
  characterises the induced map, and it determines its values on the images of the constants and of
  the variables.
* {forward}`TauCeti.Huber.continuous_weightedEvalQuotientHom`: the induced map is continuous.
* {forward}`TauCeti.Huber.existsUnique_continuous_ringHom_quotient_weightedRestrictedSubring`: it is
  the _only_ continuous homomorphism out of $`A\langle X\rangle_T / \mathfrak{a}` with the
  prescribed values on the images of the constants and the variables — the universal property of
  $`A\langle X\rangle_T` read on the quotient.

## References

* {cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_], Example 6.38(a), and Proposition 5.50 for the
  universal property this factors.
-/

public section

namespace TauCeti.Huber

variable {k : ℕ} {A B : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B] [CompleteSpace B]
  [T3Space B] {φ : A →+* B} {T : Fin k → Set A} {b : Fin k → B}

/-- *The map induced on $`A\langle X\rangle_T / \mathfrak{a}` by an evaluation that kills
{lean}`𝔞`.* Given the data of the universal property — {lean}`φ` continuous at zero and values
{lean}`b` making the weighted monomials bounded — together with an ideal {lean}`𝔞` contained in the
kernel of the resulting evaluation, this is the homomorphism from
$`A\langle X\rangle_T / \mathfrak{a}` to $`B` through which that evaluation factors.

Its continuity is {forward}`TauCeti.Huber.continuous_weightedEvalQuotientHom`. -/
noncomputable def weightedEvalQuotientHom (hT : IsWeightFamily T) (hφ : ContinuousAt φ 0)
    (hb : IsWeightBounded φ T b) {𝔞 : Ideal (weightedRestrictedSubring T hT)}
    (h𝔞 : 𝔞 ≤ RingHom.ker (weightedEvalHom hT hφ hb)) :
    weightedRestrictedSubring T hT ⧸ 𝔞 →+* B :=
  Ideal.Quotient.lift 𝔞 (weightedEvalHom hT hφ hb) fun _ hx ↦ RingHom.mem_ker.mp (h𝔞 hx)

variable {hT : IsWeightFamily T} {hφ : ContinuousAt φ 0} {hb : IsWeightBounded φ T b}
  {𝔞 : Ideal (weightedRestrictedSubring T hT)}
  {h𝔞 : 𝔞 ≤ RingHom.ker (weightedEvalHom hT hφ hb)}

/-- The induced map computes the evaluation on a representative. -/
@[simp]
theorem weightedEvalQuotientHom_mk (f : weightedRestrictedSubring T hT) :
    weightedEvalQuotientHom hT hφ hb h𝔞 (Ideal.Quotient.mk 𝔞 f) = weightedEvalHom hT hφ hb f :=
  Ideal.Quotient.lift_mk 𝔞 _ _

/-- *The defining factorisation*: composing the induced map with the quotient map returns the
evaluation. With {name}`Ideal.Quotient.ringHom_ext` this is what pins the induced map down. -/
@[simp]
theorem weightedEvalQuotientHom_comp_mk :
    (weightedEvalQuotientHom hT hφ hb h𝔞).comp (Ideal.Quotient.mk 𝔞) =
      weightedEvalHom hT hφ hb :=
  Ideal.Quotient.lift_comp_mk 𝔞 _ _

/-- *The induced map is continuous.* -/
theorem continuous_weightedEvalQuotientHom :
    Continuous (weightedEvalQuotientHom hT hφ hb h𝔞) :=
  Ideal.Quotient.continuous_lift 𝔞 (continuous_weightedEvalHom hT hφ hb) _

/-- *The universal property of $`A\langle X\rangle_T`, read on the quotient.* When {lean}`𝔞` lies in
the kernel of the evaluation, there is exactly one continuous ring homomorphism from
$`A\langle X\rangle_T / \mathfrak{a}` to $`B` taking the prescribed values on the images of the
constants and of the variables.

The witness is {name}`TauCeti.Huber.weightedEvalQuotientHom`, so a consumer holding a continuous
homomorphism with those values gets to identify it as that map. -/
theorem existsUnique_continuous_ringHom_quotient_weightedRestrictedSubring
    (hT : IsWeightFamily T) (hφ : ContinuousAt φ 0) (hb : IsWeightBounded φ T b)
    {𝔞 : Ideal (weightedRestrictedSubring T hT)}
    (h𝔞 : 𝔞 ≤ RingHom.ker (weightedEvalHom hT hφ hb)) :
    ∃! ψ : weightedRestrictedSubring T hT ⧸ 𝔞 →+* B, Continuous ψ ∧
      (∀ a, ψ (Ideal.Quotient.mk 𝔞 (weightedC T hT a)) = φ a) ∧
      ∀ i, ψ (Ideal.Quotient.mk 𝔞 (weightedX T hT i)) = b i :=
  ⟨weightedEvalQuotientHom hT hφ hb h𝔞, ⟨continuous_weightedEvalQuotientHom,
      -- the two prescribed values are the evaluation's own, read through the quotient
      fun a ↦ by simp, fun i ↦ by simp⟩,
    -- A competitor composed with the quotient map is a continuous homomorphism out of `A⟨X⟩_T`
    -- with the same values on the generators, so it is the evaluation; and a homomorphism out of
    -- a quotient is determined by that composite.
    fun _ ⟨hψ, hC, hX⟩ ↦ Ideal.Quotient.ringHom_ext <| by
      rw [weightedEvalQuotientHom_comp_mk]
      exact weightedRestrictedSubring_ringHom_ext_of_continuous hT
        (hψ.comp continuous_quot_mk) (continuous_weightedEvalHom hT hφ hb)
        (fun a ↦ (hC a).trans (weightedEvalHom_weightedC hT hφ hb a).symm)
        fun i ↦ (hX i).trans (weightedEvalHom_weightedX hT hφ hb i).symm⟩

/-- *The universal property of $`A\langle X\rangle_T` on the quotient, under Wedhorn's own
hypothesis.* The coordinatewise condition {name}`IsWeightedVarPowerBounded` — each weighted variable
power-bounded as a set, one index at a time — is the form Proposition 5.50 states, and this is the
version to cite as 5.50 on the quotient. -/
theorem
    existsUnique_continuous_ringHom_quotient_weightedRestrictedSubring_of_isWeightedVarPowerBounded
    (hT : IsWeightFamily T) (hφ : ContinuousAt φ 0) (hb : IsWeightedVarPowerBounded φ T b)
    {𝔞 : Ideal (weightedRestrictedSubring T hT)} (h𝔞 : 𝔞 ≤ RingHom.ker
      (weightedEvalHom hT hφ (isWeightBounded_of_isWeightedVarPowerBounded hb))) :
    ∃! ψ : weightedRestrictedSubring T hT ⧸ 𝔞 →+* B, Continuous ψ ∧
      (∀ a, ψ (Ideal.Quotient.mk 𝔞 (weightedC T hT a)) = φ a) ∧
      ∀ i, ψ (Ideal.Quotient.mk 𝔞 (weightedX T hT i)) = b i :=
  existsUnique_continuous_ringHom_quotient_weightedRestrictedSubring hT hφ
    (isWeightBounded_of_isWeightedVarPowerBounded hb) h𝔞

end TauCeti.Huber

end
