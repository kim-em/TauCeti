/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.AdicHom.Basic
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.Padic.Basic
import TauCeti.NumberTheory.Padics.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The p-adic numbers are a Tate ring

$`\mathbb{Q}_p` is a Tate ring, with $`(\mathbb{Z}_p, (p))` as a pair of definition and $`p` as a
pseudouniformiser. Together with {name}`TauCeti.Huber.PadicInt.not_isTateRing` this is the example
separating the two notions: the same ideal of definition makes $`\mathbb{Z}_p` Huber but not Tate,
and $`\mathbb{Q}_p` Tate, the difference being that $`p` becomes a unit in $`\mathbb{Q}_p`.

The instance itself is not stated here: $`\mathbb{Q}_p` is a nontrivially normed field with an
ultrametric norm, so it is a Tate ring by
{name}`TauCeti.Huber.IsTateRing.of_nontriviallyNormedField`. This file records the explicit pair of
definition and pseudouniformiser.

No {name}`Ideal.comap` is needed here. Mathlib's $`\mathbb{Z}_p` is the subtype
$`\{x \in \mathbb{Q}_p \mid \|x\| \le 1\}` and {name}`PadicInt.subring` $`p` is a separate
declaration cutting out the same set, so $`\mathbb{Z}_p` and the type underlying
{name}`PadicInt.subring` $`p` are definitionally equal. That is why setting the field
{name}`TauCeti.Huber.PairOfDefinition.idealOfDefinition` to {name}`IsLocalRing.maximalIdeal` of
$`\mathbb{Z}_p` typechecks against the expected {name}`Ideal` of the type underlying
{name}`PadicInt.subring` $`p` below.

## Main definitions

* {forward}`TauCeti.Huber.Padic.pairOfDefinition`: the pair of definition $`(\mathbb{Z}_p, (p))` of
  $`\mathbb{Q}_p`.

## Main results

* {forward}`TauCeti.Huber.Padic.pairOfDefinition_ringOfDefinition` and
  {forward}`TauCeti.Huber.Padic.mem_pairOfDefinition_idealOfDefinition`: the two projections of the
  pair. The ring of definition is pinned down by an equation, the ideal of definition by the
  membership form $`\|x\| < 1` — see the note on that lemma for why.
* {forward}`TauCeti.Huber.Padic.isPseudoUniformizer_p`: $`p` is a pseudouniformiser of
  $`\mathbb{Q}_p`.
* {forward}`TauCeti.Huber.Padic.isAdicHom_algebraMap`: the inclusion
  $`\mathbb{Z}_p \to \mathbb{Q}_p` is adic although its source is not Tate.

## References

* {cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_], §6, where Huber and Tate rings are introduced
  (Proposition and Definition 6.1) and $`\mathbb{Q}_p` is the standard example of a Tate ring.
-/

public section

open Topology IsLocalRing

namespace TauCeti.Huber

namespace Padic

variable {p : ℕ} [Fact p.Prime]

/-- The unit ball $`\mathbb{Z}_p` is open in $`\mathbb{Q}_p`. This is Mathlib's
{name}`PadicInt.isOpenEmbedding_coe` read through {name}`Subtype.range_coe`. -/
private theorem isOpen_padicIntSubring :
    IsOpen ((_root_.PadicInt.subring p : Subring ℚ_[p]) : Set ℚ_[p]) := by
  have h := (_root_.PadicInt.isOpenEmbedding_coe (p := p)).isOpen_range
  rwa [Subtype.range_coe_subtype] at h

/-- {lean}`p` is a pseudouniformiser of $`\mathbb{Q}_p`: it is a unit, and its powers have norm
$`p^{-n} \to 0`. -/
theorem isPseudoUniformizer_p : IsPseudoUniformizer (p : ℚ_[p]) :=
  isPseudoUniformizer_iff_norm_lt_one.mpr
    ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero, _root_.Padic.norm_p_lt_one⟩

/-- The pair of definition $`(\mathbb{Z}_p, (p))` exhibiting $`\mathbb{Q}_p` as a Huber ring. -/
noncomputable def pairOfDefinition : PairOfDefinition ℚ_[p] where
  ringOfDefinition := _root_.PadicInt.subring p
  isOpen_ringOfDefinition := isOpen_padicIntSubring
  idealOfDefinition := maximalIdeal ℤ_[p]
  fg_idealOfDefinition := by
    rw [_root_.PadicInt.maximalIdeal_eq_span_p]; exact Submodule.fg_span_singleton _
  isAdic_idealOfDefinition := PadicInt.isAdic_maximalIdeal

/-- The ring of definition of {name}`pairOfDefinition` is $`\mathbb{Z}_p`.

The companion projection, the ideal of definition, is characterised by
{forward}`TauCeti.Huber.Padic.mem_pairOfDefinition_idealOfDefinition` in membership form rather than
by an equation; that lemma's docstring gives the reason. -/
@[simp]
theorem pairOfDefinition_ringOfDefinition :
    (pairOfDefinition (p := p)).ringOfDefinition = _root_.PadicInt.subring p := (rfl)

/-- *The ideal of definition of {name}`pairOfDefinition` is $`(p)`*, in membership form: an element
belongs exactly when its norm is less than one.

The membership form is used because the equation
{lean}`pairOfDefinition.idealOfDefinition = maximalIdeal ℤ_[p]` does not elaborate. The two sides
_are_ definitionally equal — marking {name}`pairOfDefinition` {attr}`@[expose]` makes that very
statement typecheck and closes it by {name}`rfl` — but at the transparency the elaborator uses it
will not unfold a definition whose body is unexposed, so checking {lean}`Ideal ℤ_[p]` against
{lean}`Ideal ↥(pairOfDefinition (p := p)).ringOfDefinition` fails with the note that
{name}`pairOfDefinition` "was not unfolded because their definition is not exposed". This is a limit
on elaboration, not a statement that the projection cannot reduce. Exposing the body is not worth it
here, since it would force the proof-only {name}`isOpen_padicIntSubring` public too; membership
sidesteps the issue entirely, as {lean}`x` already inhabits the dependent type. -/
@[simp]
theorem mem_pairOfDefinition_idealOfDefinition
    {x : (pairOfDefinition (p := p)).ringOfDefinition} :
    x ∈ (pairOfDefinition (p := p)).idealOfDefinition ↔ ‖(x : ℚ_[p])‖ < 1 := by
  simp only [pairOfDefinition]
  exact _root_.PadicInt.mem_nonunits

/-- The inclusion $`\mathbb{Z}_p \to \mathbb{Q}_p` is adic: it is continuous, and it sends every
open ideal of $`\mathbb{Z}_p`, which is nonzero, to the open unit ideal of the field
$`\mathbb{Q}_p`. -/
instance isAdicHom_algebraMap : IsAdicHom (algebraMap ℤ_[p] ℚ_[p]) := by
  apply IsAdicHom.of_continuous_isOpen_map PadicInt.isEmbedding_algebraMap.continuous
  intro I hI
  have hI0 : I ≠ ⊥ := IsDiscreteValuationRing.isOpen_iff.mp hI
  have hmap : I.map (algebraMap ℤ_[p] ℚ_[p]) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])).not.mpr hI0
  rw [(Ideal.eq_bot_or_top (I.map (algebraMap ℤ_[p] ℚ_[p]))).resolve_left hmap]
  exact isOpen_univ

end Padic

end TauCeti.Huber
