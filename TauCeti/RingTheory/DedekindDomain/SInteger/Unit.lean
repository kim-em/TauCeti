/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.GroupTheory.Finiteness

import TauCeti.RingTheory.DedekindDomain.SInteger.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite generation of the $`S`-units

Mathlib defines the group {name}`Set.unit` $`S` $`K` of $`S`-units — the $`x : K^x` with $`v(x) = 1`
for every $`v \notin S` — and identifies it with the units of the ring of $`S`-integers, but says
nothing about its size. Its own module docstring records the gap:
{module}`Mathlib.RingTheory.DedekindDomain.SInteger` lists as future work _"finite generation of
$`S`-units and Dirichlet's $`S`-unit theorem"_, and
{module}`Mathlib.RingTheory.DedekindDomain.SelmerGroup` likewise carries *"TODO: proofs of
finiteness for global fields"*. This file supplies the finite-generation half.

## Main results

* {forward}`Set.unit_fg`: *if $`S` is finite and the $`\emptyset`-units are finitely generated, so
  are the $`S`-units.*
* {forward}`Set.unit_fg_of_units`: the same with the hypothesis over the base ring,
  {name}`Monoid.FG` of $`R^\times`
  — the form the arithmetic actually applies, since a caller holds $`R^x` and not the
  $`\emptyset`-units. An {attr}`instance`; the hypothesis is the {name}`Monoid` form because that is
  the one Mathlib registers for $`\mathcal{O} K`.
* {forward}`Set.unitValuation_ker`: the kernel of the $`S`-valuation map is the $`\emptyset`-units,
  which is the left-exactness
  $`1 \to R^\times \to \operatorname{integer}(S, K)^\times \to \prod_{v \in S} \mathbb{Z}`. This is
  in the same spirit as the TODO {module}`Mathlib.RingTheory.DedekindDomain.SInteger` records —
  "proof that $`S`-units is the kernel of a map to a product" — but is not that statement: the map
  here is defined _on_ the $`S`-units and its kernel is the $`\emptyset`-units.

The argument is one application of Mathlib's {name}`IsMulFG.of_ker_le`. Sending an $`S`-unit to its
tuple of valuations at the primes _in_ $`S` gives {forward}`Set.unitValuation`, a homomorphism to
$`\mathbb{Z}^S`; its image is a subgroup of a finitely generated commutative group and so is
finitely generated (Mathlib's {name}`CommGroup.isMulFG_subgroup`), and its kernel is the group of
$`\emptyset`-units ({forward}`Set.unitValuation_ker`), which is $`R^x`
({forward}`Set.unitEmptyEquivUnits`). An extension of finitely generated groups is finitely
generated.

{forward}`Set.unit_mono` — the $`S`-units grow with $`S` — is what lets
{forward (full := Set.unit_fg)}`unit_fg` identify the kernel subgroup with the $`\emptyset`-units
along {name}`Subgroup.subgroupOfEquivOfLe`; it is not in Mathlib.

The rank refinement — that the rank is exactly $`\operatorname{rank} R^x + |S|` when the class group
is finite — is a separate topic and is not here.

This is the second of the two finiteness inputs to the weak Mordell–Weil theorem: $`A(S, 2)` is
finite because the $`S`-class group is finite and *the $`S`-units are finitely generated*
(AEC VIII.1).

Throughout, $`R` is an _arbitrary_ Dedekind domain and $`K` its fraction field; $`R^x` and
$`\operatorname{integer}(S, K)^\times` are the unit groups in play. The motivating case is
$`R = \mathcal{O}_K` for a number field, but nothing here assumes it, so the ring-of-integers
notation is deliberately avoided.

## Relation to mathlib4#40791

*The names, statements and proofs here are taken from the open Mathlib pull request
[mathlib4#40791](https://github.com/leanprover-community/mathlib4/pull/40791), "feat(RingTheory/
DedekindDomain): dirichlet's s-unit theorem", by [vvvv-ops](https://github.com/vvvv-ops), open since
2026-06-19*, which adds a new module Mathlib.RingTheory.DedekindDomain.SUnit and proves exactly this
(and more: the rank formula and its number-field specialisation). Following that PR rather than
inventing a parallel API is deliberate — when Mathlib bumps past it, almost all of this file is
deleted outright instead of being reconciled name by name.
*{forward (full := Set.unit_fg_of_units)}`unit_fg_of_units` and
{forward (full := Set.algebraMap_unitEmptyEquivUnits_apply)}`algebraMap_unitEmptyEquivUnits_apply`
are the exceptions: they have no #40791 analogue, so at bump time they must be re-homed onto
Mathlib's {forward}`Set.unit_fg`, not dropped with the rest.*

*Four declarations here are not that PR's*, and are marked as such where they occur:

* {forward (full := Set.mem_unit_iff)}`mem_unit_iff` is the membership lemma for {name}`Set.unit`,
  which neither #40791 nor Mathlib states; it is the companion of {name}`Set.mem_integer_iff` next
  door, and {attr}`@[simp]` for the same reason.
* {forward (full := Set.unit_mono)}`unit_mono` is stated for an arbitrary $`S \subseteq S'`, of
  which #40791's lemma that the $`\emptyset`-units lie in the $`S`-units is the $`S = \emptyset`
  case.
* *{forward (full := Set.unit_fg_of_units)}`unit_fg_of_units` is new here*, with no counterpart in
  #40791: upstream gives {forward (full := Set.unitEmptyEquivUnits)}`unitEmptyEquivUnits` its
  consumer in the rank formula, which is not ported, so without this form the theorem is awkward to
  apply — a caller holds $`R^x`, not the $`\emptyset`-units.
* *{forward}`Set.algebraMap_unitEmptyEquivUnits_apply`
  is new here*, with no counterpart in #40791: it is the element-level characterisation of the
  composite {forward (full := Set.unitEmptyEquivUnits)}`unitEmptyEquivUnits`, so that a future user
  of that equiv need not unfold it.

The valuation lemma these proofs run on,
{name}`IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_one_iff`, is not here: it mentions no
$`S` and no {name}`Set.unit`, so it lives in
{module}`TauCeti.RingTheory.DedekindDomain.ValuationOfNeZero` beside the
{name (full := IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero)}`valuationOfNeZero` API it
belongs to.

Adapted from Michael Stoll's elliptic-curves formalisation
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves],
[EllipticCurves/Mathlib/SelmerGroup.lean][SelmerGroup] at commit
[66889eada51a][EllipticCurves-66889ea], Apache 2.0, by Michael Stoll), and then restated to match
mathlib4#40791 as described above. Following this repository's convention for adapted material, the
upstream authorship is credited here rather than in the copyright header.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[SelmerGroup]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/Mathlib/SelmerGroup.lean
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace Set

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (S : Set (HeightOneSpectrum R)) (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The {lean}`S`-valuation map on {lean}`S`-units: $`u \mapsto (v(u))_{v \in S}`, valued in
{lean}`↥S → Multiplicative ℤ`. -/
noncomputable def unitValuation : S.unit K →* (↥S → Multiplicative ℤ) :=
  MonoidHom.pi fun v ↦ (v : HeightOneSpectrum R).valuationOfNeZero.comp (S.unit K).subtype

@[simp]
theorem unitValuation_apply (u : S.unit K) (v : ↥S) :
    unitValuation S K u v = (v : HeightOneSpectrum R).valuationOfNeZero ((u : Kˣ)) := by
  rfl

/-- Membership in the {lean}`S`-units is the valuation condition defining it. Mathlib defines
{name}`Set.unit` as a {name}`Subgroup.copy` of exactly this set-builder but provides no membership
lemma, so this is {name}`Iff.rfl`; naming it means the proofs below go through a characterisation
rather than that definitional unfolding. The companion of {name}`Set.mem_integer_iff` for the other
half of the same API. -/
@[simp] theorem mem_unit_iff {x : Kˣ} :
    x ∈ S.unit K ↔ ∀ v ∉ S, (v : HeightOneSpectrum R).valuation K (x : K) = 1 := Iff.rfl

/-- The {lean}`S`-units grow with {lean}`S`: enlarging the set of allowed primes only weakens the
condition $`v(x) = 1` for $`v \notin S`. mathlib4#40791's lemma that the $`\emptyset`-units lie in
the $`S`-units is the case $`S = \emptyset`. -/
theorem unit_mono {S S' : Set (HeightOneSpectrum R)} (h : S ⊆ S') : S.unit K ≤ S'.unit K :=
  fun _ hx ↦ (mem_unit_iff ..).mpr fun v hv ↦ (mem_unit_iff ..).mp hx v fun hvS ↦ hv (h hvS)

/-- *The kernel of the {lean}`S`-valuation map is the $`\emptyset`-units.* Equivalently, an
{lean}`S`-unit lies in the kernel iff it has trivial valuation at every prime — i.e. it comes from a
unit of {lean}`R`. This is the exact
$`1 \to R^\times \to \operatorname{integer}(S, K)^\times \to \prod_{v \in S} \mathbb{Z}`
left-exactness. The codomain is the product {lean}`↥S → Multiplicative ℤ`; this theorem does not
assume {lean}`S` finite, so it is not the direct sum. -/
theorem unitValuation_ker :
    (unitValuation S K).ker = ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext u
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, funext_iff]
  constructor
  · intro h
    refine (mem_unit_iff ..).mpr fun v _ ↦ ?_
    by_cases hvS : v ∈ S
    · have := h ⟨v, hvS⟩
      rwa [unitValuation_apply, Pi.one_apply, valuationOfNeZero_eq_one_iff] at this
    · exact Set.unit_valuation_eq_one _ _ u hvS
  · intro h v
    rw [unitValuation_apply, Pi.one_apply, valuationOfNeZero_eq_one_iff]
    exact (mem_unit_iff ..).mp h v (Set.notMem_empty v)

/-- *Finite generation of the {lean}`S`-units, relative to the $`\emptyset`-units.* If {lean}`S` is
finite and the $`\emptyset`-units are finitely generated — for $`R = \mathcal{O}_K` a ring of
integers that is Dirichlet's unit theorem — then so are the {lean}`S`-units.
{forward}`unit_fg_of_units` is the form stated over $`R^x`, which is what a caller normally has. -/
theorem unit_fg [Finite S] (hu : Group.FG ((∅ : Set (HeightOneSpectrum R)).unit K)) :
    Group.FG (S.unit K) := by
  -- `Group.FG (↥S → Multiplicative ℤ)` is Mathlib's `Pi.instGroupFG` composed with
  -- `Group.fg_of_mul_group_fg` and `AddGroup.FG ℤ`; instance search finds it from `[Finite S]`
  -- and the range side from Mathlib's `CommGroup.isMulFG_subgroup`
  have : Group.FG (unitValuation S K).ker := by
    rw [unitValuation_ker]
    exact Group.fg_of_surjective
      (f := (Subgroup.subgroupOfEquivOfLe (unit_mono K S.empty_subset)).symm.toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe (unit_mono K S.empty_subset)).symm.surjective
  exact IsMulFG.of_ker_le (unitValuation S K) le_rfl

/-- The $`\emptyset`-units are exactly the units of the base ring:
{lean}`Set.unit (∅ : Set (HeightOneSpectrum R)) K ≃* Rˣ`. The $`\emptyset`-integers are the base
ring {lean}`R` ({name}`IsDedekindDomain.integerEmptyEquiv`), and $`S`-units are the units of the
$`S`-integers ({name}`Set.unitEquivUnitsInteger`).

It is a composite, so {forward}`algebraMap_unitEmptyEquivUnits_apply` below records what it does to
the underlying element. -/
noncomputable def unitEmptyEquivUnits : (∅ : Set (HeightOneSpectrum R)).unit K ≃* Rˣ :=
  (unitEquivUnitsInteger (∅ : Set (HeightOneSpectrum R)) K).trans
    (Units.mapEquiv (IsDedekindDomain.integerEmptyEquiv R K).toMulEquiv)

/-- *What {name}`unitEmptyEquivUnits` does to the underlying element:* it sends an $`\emptyset`-unit
to the unit of {lean}`R` with the same image in {lean}`K`.

*New here*, with no counterpart in mathlib4#40791: {name}`unitEmptyEquivUnits` is a composite whose
value on an element is not readable off the definition, and this is that value, so a future user
of the equiv need not unfold it. -/
@[simp]
theorem algebraMap_unitEmptyEquivUnits_apply (u : (∅ : Set (HeightOneSpectrum R)).unit K) :
    algebraMap R K ((unitEmptyEquivUnits K u : Rˣ) : R) = ((u : Kˣ) : K) := by
  -- unfold the composite through its own equations rather than through defeq:
  -- `unitEquivUnitsInteger` and `Units.mapEquiv` down to the underlying element of `K`, then
  -- `IsDedekindDomain.algebraMap_integerEmptyEquiv` for the identification of the `∅`-integers
  -- with `R`
  simp only [unitEmptyEquivUnits, RingEquiv.toMulEquiv_eq_coe, MulEquiv.trans_apply,
    Units.coe_mapEquiv, RingEquiv.coe_toMulEquiv, IsDedekindDomain.algebraMap_integerEmptyEquiv,
    val_unitEquivUnitsInteger_apply_coe]

/-- The units outside the empty set of primes are exactly the images of base-ring units. -/
theorem mem_unit_empty_iff {x : Kˣ} :
    x ∈ (∅ : Set (HeightOneSpectrum R)).unit K ↔
      ∃ u : Rˣ, algebraMap R K (u : R) = (x : K) := by
  constructor
  · intro hx
    exact ⟨unitEmptyEquivUnits K ⟨x, hx⟩, algebraMap_unitEmptyEquivUnits_apply K ⟨x, hx⟩⟩
  · rintro ⟨u, hu⟩
    refine (mem_unit_iff _ K).mpr fun v _ ↦ ?_
    rw [← hu]
    refine eq_one_of_one_le_mul_left (v.valuation_le_one (K := K) (u : R))
      (v.valuation_le_one (K := K) (↑u⁻¹ : R)) ?_
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]

/-- *Finite generation of the {lean}`S`-units, over the base ring.* If $`R^x` is finitely generated
and {lean}`S` is finite, then so is the group of {lean}`S`-units. This is {name}`unit_fg` with its
hypothesis transported along {name}`unitEmptyEquivUnits`, and it is the form the arithmetic uses —
the $`\emptyset`-units are not what a caller has in hand, $`R^x` is.

This is _not_ Dirichlet's {lean}`S`-unit theorem: finite generation of $`R^x` is assumed, not proved
(for $`R = \mathcal{O}_K` that assumption is Dirichlet's unit theorem itself), no rank is computed,
and {lean}`R` is an arbitrary Dedekind domain rather than the ring of integers of a global field.

The hypothesis is {lean}`[Monoid.FG Rˣ]`, not {lean}`[Group.FG Rˣ]`: they are equivalent
({name}`Group.fg_iff_monoid_fg`), but the instance Mathlib actually registers for the motivating
case is {name}`Monoid.FG` of $`(\mathcal{O} K)^\times` (Mathlib's module
Mathlib.NumberTheory.NumberField.Units.DirichletTheorem), and the only bridge that is an instance
runs the other way, so taking {name}`Group.FG` would leave this instance unable to fire where it is
meant to.

*New here*, with no counterpart in mathlib4#40791: upstream gives {name}`unitEmptyEquivUnits` its
consumer in the rank formula, which is not ported. -/
instance unit_fg_of_units [Finite S] [Monoid.FG Rˣ] : Group.FG (S.unit K) :=
  have : Group.FG Rˣ := Group.fg_iff_monoid_fg.mpr ‹_›
  unit_fg S K <| Group.fg_of_surjective (f := (unitEmptyEquivUnits K).symm.toMonoidHom)
    (unitEmptyEquivUnits K).symm.surjective

end Set

end
