/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Basic
public import TauCeti.RingTheory.Valuation.ExtendOfPowMulMem
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending a valuation from a ring of definition to the whole Huber ring

A ring of definition $`A_0` of a Huber ring $`A` is open, so a topologically nilpotent $`s`
multiplies every element of $`A` into it: {name}`exists_mul_pow_mem_of_isTopologicallyNilpotent`
gives an $`n` with $`a \cdot s^n \in A_0`. By commutativity this is exactly the hypothesis under
which {name}`Valuation.extendOfPowMulMem` extends a valuation of a subring to the whole ring, so a
valuation $`w` of $`A_0` that does not vanish at $`s` has a unique extension to $`A`,

$`v(a) = w(s^n \cdot a) \cdot w(s)^{-n}`.

This file is that specialisation.
{forward (full := TauCeti.Huber.PairOfDefinition.extendValuation)}`PairOfDefinition.extendValuation`
is {name}`Valuation.extendOfPowMulMem` with scalar absorption as its hypothesis, and each interface
theorem below restates the corresponding one of the general layer for a pair of definition. Topology
enters only to produce the exponents; the construction itself, its well-definedness and its
uniqueness live in {module}`TauCeti.RingTheory.Valuation.ExtendOfPowMulMem`.

## Why this is not
{name (scope := "Mathlib.RingTheory.Valuation.ExtendToLocalization")}`Valuation.extendToLocalization`

Topological nilpotence of $`s` does not make $`s` invertible in $`A`, so the localisation
$`A_0[1/s]` along which Mathlib's
{name (scope := "Mathlib.RingTheory.Valuation.ExtendToLocalization")}`Valuation.extendToLocalization`
would extend need not map to $`A` at all. Take $`A = \mathbb{Z}_p` with $`A_0 = A` and $`s = p`,
where $`A_0[1/s] = \mathbb{Q}_p`. What does hold, and is all the construction needs, is the
one-sided statement that a power of $`s` carries each element of $`A` into $`A_0`.

## Main definitions

* {forward}`TauCeti.Huber.PairOfDefinition.extendValuation` : the extension of a valuation of the
  ring of definition to $`A`.

## Main results

* {forward}`TauCeti.Huber.PairOfDefinition.extendValuation_apply` : the defining formula, at *every*
  exponent that works, not just the chosen one. This is the interface; the definition goes
  through {name}`Classical.choose` and is not meant to be unfolded.
* {forward}`TauCeti.Huber.PairOfDefinition.extendValuation_coe` : the extension restricts to $`w`.
* {forward}`TauCeti.Huber.PairOfDefinition.eq_extendValuation` : *uniqueness* — any valuation of
  $`A` restricting to $`w` _is_ this one, so the extension is canonical.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Lemma 7.44(3), which is
  where this extension is used.

## Provenance

Adapted from [C. Birkbeck, _AINTLIB_](https://github.com/CBirkbeck/AINTLIB), branch
[dev/adic-spaces](https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces), commit
[37bbdaeb9][AINTLIB-37bbdae], [projects/AdicSpaces/Adic
spaces/Lemma745.lean](https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9/projects/AdicSpaces/Adic%20spaces/Lemma745.lean),
declaration exists_valuation_extension, which states this Huber-ring case existentially, as
$`\exists v_{\mathrm{ext}}, \ldots`. Here it is a definition, obtained by specialising the general
construction of {module}`TauCeti.RingTheory.Valuation.ExtendOfPowMulMem`, whose provenance note
records the rest of the adaptation.

[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
-/

public section

namespace TauCeti.Huber.PairOfDefinition

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- *The extension of {lean}`w` from the ring of definition to {lean}`A`.* For any $`n` with
$`s^n \cdot a \in A_0` — one exists because $`A_0` is open and {lean}`s` is topologically nilpotent
— the value is $`w(s^n \cdot a) \cdot w(s)^{-n}`, and {forward}`extendValuation_apply` says so at
every such $`n`. -/
noncomputable def extendValuation (P : PairOfDefinition A) (w : Valuation P.ringOfDefinition Γ₀)
    {s : A} (hs : s ∈ P.ringOfDefinition) (hnil : IsTopologicallyNilpotent s)
    (hw : w ⟨s, hs⟩ ≠ 0) : Valuation A Γ₀ :=
  w.extendOfPowMulMem hs (Commute.all s)
    (fun a ↦ by
      simpa only [mul_comm, SetLike.mem_coe] using exists_mul_pow_mem_of_isTopologicallyNilpotent
        hnil (P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem) a) hw

/-- *The defining formula*, at every exponent that carries {lean}`a` into the ring of definition. -/
theorem extendValuation_apply (P : PairOfDefinition A) (w : Valuation P.ringOfDefinition Γ₀)
    {s : A} (hs : s ∈ P.ringOfDefinition) (hnil : IsTopologicallyNilpotent s)
    (hw : w ⟨s, hs⟩ ≠ 0) (a : A) {n : ℕ} (hn : s ^ n * a ∈ P.ringOfDefinition) :
    P.extendValuation w hs hnil hw a = w ⟨s ^ n * a, hn⟩ * (w ⟨s, hs⟩)⁻¹ ^ n :=
  w.extendOfPowMulMem_apply hs (Commute.all s) _ hw a hn

/-- *The extension restricts to {lean}`w`* on the ring of definition. -/
@[simp]
theorem extendValuation_coe (P : PairOfDefinition A) (w : Valuation P.ringOfDefinition Γ₀)
    {s : A} (hs : s ∈ P.ringOfDefinition) (hnil : IsTopologicallyNilpotent s)
    (hw : w ⟨s, hs⟩ ≠ 0) (a : P.ringOfDefinition) :
    P.extendValuation w hs hnil hw (a : A) = w a :=
  w.extendOfPowMulMem_coe hs (Commute.all s) _ hw a

/-- *The extension is the only one*: a valuation of {lean}`A` restricting to {lean}`w` on the ring
of definition is {name}`TauCeti.Huber.PairOfDefinition.extendValuation` of $`P`. -/
theorem eq_extendValuation (P : PairOfDefinition A) (w : Valuation P.ringOfDefinition Γ₀)
    {s : A} (hs : s ∈ P.ringOfDefinition) (hnil : IsTopologicallyNilpotent s)
    (hw : w ⟨s, hs⟩ ≠ 0) (v : Valuation A Γ₀)
    (hv : ∀ a : P.ringOfDefinition, v (a : A) = w a) :
    v = P.extendValuation w hs hnil hw :=
  w.eq_extendOfPowMulMem hs (Commute.all s) _ hw v hv

end TauCeti.Huber.PairOfDefinition
