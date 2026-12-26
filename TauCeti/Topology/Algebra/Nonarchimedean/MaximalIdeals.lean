/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# Maximal ideals of complete linearly topologized rings

In a complete linearly topologized commutative ring, topologically nilpotent elements lie in every
maximal ideal: if $`a \notin \mathfrak{m}` then $`1 = r\cdot a + m` with $`m \in \mathfrak{m}`, and
$`m = 1 - r\cdot a` is a unit by the geometric series (Proposition 5.38), contradicting properness.
Consequently, as soon as the topologically nilpotent locus is open — as it is for a Huber ring —
every maximal ideal is open, being a neighborhood of each of its points.

These are the openness inputs of Wedhorn's Propositions 7.51 and 7.52 (see
{module -checked}`TauCeti.AlgebraicGeometry.AdicSpace.Spa.Points`), stated here beside the
completeness input {name}`IsTopologicallyNilpotent.isUnit_one_sub` they consume, since neither
mentions a valuation spectrum.

## Main results

* {forward}`IsTopologicallyNilpotent.mem_of_isMaximal` : topologically nilpotent elements lie in
  every maximal ideal.
* {forward}`Ideal.isOpen_of_isMaximal_of_isOpen_isTopologicallyNilpotent` : every maximal ideal is
  open once the topologically nilpotent locus is.

## Provenance

Adapted from AINTLIB (see References), section TopNilMaximal of the source file: the
geometric-series argument for maximal membership and the translation argument for openness are
that file's, with the openness proof rerouted through {name}`AddSubgroup.isOpen_of_mem_nhds`.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Propositions 5.38, 7.51,
  7.52.
* [C. Birkbeck, _AINTLIB_](https://github.com/CBirkbeck/AINTLIB), branch
  [dev/adic-spaces](https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces), commit
  [37bbdaeb][AINTLIB-37bbdae], [projects/AdicSpaces/Adic
  spaces/AdicSpectrum.lean](https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb/projects/AdicSpaces/Adic%20spaces/AdicSpectrum.lean).

[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
-/

public section

variable {A : Type*} [CommRing A] [UniformSpace A] [T2Space A] [CompleteSpace A]
  [IsTopologicalRing A] [IsUniformAddGroup A] [NonarchimedeanAddGroup A]
  [IsLinearTopology A A]

/-- *Topologically nilpotent elements lie in every maximal ideal*: otherwise {lean}`𝔪` and {lean}`a`
generate the unit ideal, $`1 = r\cdot a + m`, and $`m = 1 - r\cdot a` is a unit by the geometric
series (Proposition 5.38), contradicting properness. -/
theorem IsTopologicallyNilpotent.mem_of_isMaximal {a : A} (ha : IsTopologicallyNilpotent a)
    (𝔪 : Ideal A) [𝔪.IsMaximal] : a ∈ 𝔪 := by
  by_contra ha𝔪
  obtain ⟨r, m, hm, hrm⟩ := Ideal.IsMaximal.exists_inv ‹_› ha𝔪
  exact Ideal.IsMaximal.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem 𝔪 hm
    (eq_sub_of_add_eq' hrm ▸ (ha.mul_left r).isUnit_one_sub))

/-- *Every maximal ideal is open when the topologically nilpotent locus is*: the ideal is a
neighborhood of $`0`, since it contains the open set $`A^{\circ\circ}`. -/
theorem Ideal.isOpen_of_isMaximal_of_isOpen_isTopologicallyNilpotent
    (hopen : IsOpen {a : A | IsTopologicallyNilpotent a}) (𝔪 : Ideal A) [𝔪.IsMaximal] :
    IsOpen (𝔪 : Set A) :=
  𝔪.toAddSubgroup.isOpen_of_mem_nhds <| Filter.mem_of_superset
    (hopen.mem_nhds IsTopologicallyNilpotent.zero) fun _ ha ↦ ha.mem_of_isMaximal 𝔪

end
