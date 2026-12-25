/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Basic
public import TauCeti.RepresentationTheory.Semisimple.Restriction
public import TauCeti.RepresentationTheory.SymmetricPower.Semisimple
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetric powers of semisimple representations of the archimedean Weil groups

For every $`m`, the $`m`-th symmetric power $`w \mapsto \operatorname{Sym}^m(r(w))` of a semisimple
finite-dimensional complex representation $`r` of $`W_{\mathbb{C}} = \mathbb{C}^x` or of
$`W_{\mathbb{R}} = \mathbb{C}^\times \sqcup j\mathbb{C}^\times` is again semisimple, and has
dimension $`\operatorname{binom}(n + m - 1, m)` when $`r` has dimension $`n`
({name}`SymmetricPower.finrank_eq_choose`).

For $`W_{\mathbb{C}}` this is {name}`Representation.isSemisimpleRepresentation_symmetricPower`:
$`\mathbb{C}^x` is commutative, so a semisimple representation is diagonalizable, and the symmetric
power of a diagonalizable action is diagonalizable. For $`W_{\mathbb{R}}`, restriction to the
subgroup $`\mathbb{C}^x` of index two detects semisimplicity in characteristic zero
({forward}`TauCeti.ClassFieldTheory.WeilGroupReal.isSemisimpleRepresentation_comp_includeComplex_iff`):
restriction to a normal subgroup whose index is invertible detects semisimplicity
({name}`Representation.isSemisimpleRepresentation_comp_subtype_iff`), and the index $`2` is
invertible in $`\mathbb{C}`. Symmetric powers commute with restriction, so the $`W_{\mathbb{C}}`
case gives the $`W_{\mathbb{R}}` case.

For a continuous complex representation $`\rho` of $`W = W_{\mathbb{C}}` or $`W_{\mathbb{R}}` on
a space $`V` with its module topology (a term of
{name (scope := "TauCeti.RepresentationTheory.Continuous.ContinuousRep.SymmetricPower")}`TauCeti.ContinuousRep`
over $`\mathbb{C}`), the symmetric power $`\operatorname{Sym}^m \rho` is again continuous
({name (scope := "TauCeti.RepresentationTheory.Continuous.ContinuousRep.SymmetricPower")}`TauCeti.ContinuousRep.symmetricPower`),
and semisimplicity of its underlying representation follows from
{name (scope := "TauCeti.RepresentationTheory.Continuous.ContinuousRep.SymmetricPower")}`TauCeti.ContinuousRep.isSemisimpleRepresentation_symmetricPower`
together with {name}`Representation.isSemisimpleRepresentation_symmetricPower` (for
$`W_{\mathbb{C}}`) or
{forward}`TauCeti.ClassFieldTheory.WeilGroupReal.isSemisimpleRepresentation_symmetricPower` (for
$`W_{\mathbb{R}}`). So the symmetric powers of a semisimple continuous $`n`-dimensional
representation of $`W_{\mathbb{C}}` or $`W_{\mathbb{R}}` are semisimple continuous representations
of dimension $`\operatorname{binom}(n + m - 1, m)`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.isSemisimpleRepresentation_comp_includeComplex_iff`:
  a finite-dimensional complex representation of $`W_{\mathbb{R}}` is semisimple if and only if its
  restriction to $`\mathbb{C}^x` is.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.isSemisimpleRepresentation_symmetricPower`: the
  symmetric powers of a semisimple finite-dimensional complex representation of $`W_{\mathbb{R}}`
  are semisimple.
-/

public section

namespace TauCeti.ClassFieldTheory

open Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

namespace WeilGroupReal

omit [FiniteDimensional ℂ V] in
/-- Restriction along {name}`includeComplex` factors through the restriction to its range. -/
private theorem comp_includeComplex_eq (ρ : Representation ℂ WeilGroupReal V) :
    ρ.comp includeComplex = (ρ.comp includeComplex.range.subtype).comp
      includeComplex.rangeRestrict :=
  MonoidHom.ext fun _ ↦ rfl

/-- *Restriction to $`\mathbb{C}^x` detects semisimplicity.* A finite-dimensional complex
representation of $`W_{\mathbb{R}}` is semisimple if and only if its restriction to
$`W_{\mathbb{C}} = \mathbb{C}^x` is: $`\mathbb{C}^x` is a normal subgroup of index two, and $`2` is
invertible in $`\mathbb{C}`. -/
@[simp]
theorem isSemisimpleRepresentation_comp_includeComplex_iff
    (ρ : Representation ℂ WeilGroupReal V) :
    IsSemisimpleRepresentation (ρ.comp includeComplex) ↔ IsSemisimpleRepresentation ρ := by
  rw [comp_includeComplex_eq, MonoidHom.isSemisimpleRepresentation_comp_surjective_iff _
    includeComplex.rangeRestrict_surjective]
  have : NeZero (includeComplex.range.index : ℂ) := ⟨by simp [index_range_includeComplex]⟩
  exact isSemisimpleRepresentation_comp_subtype_iff ρ _

/-- The restriction to $`\mathbb{C}^x` of a semisimple finite-dimensional complex representation of
$`W_{\mathbb{R}}` is semisimple. -/
instance isSemisimpleRepresentation_comp_includeComplex (ρ : Representation ℂ WeilGroupReal V)
    [ρ.IsSemisimpleRepresentation] : IsSemisimpleRepresentation (ρ.comp includeComplex) :=
  (isSemisimpleRepresentation_comp_includeComplex_iff ρ).mpr ‹_›

/-- *Symmetric powers of semisimple representations of $`W_{\mathbb{R}}` are semisimple.* The
restriction of $`\operatorname{Sym}^m \rho` to $`\mathbb{C}^x` is the {lean}`m`-th symmetric power
of the restriction of {lean}`ρ`, which is semisimple because $`\mathbb{C}^x` is commutative. -/
instance isSemisimpleRepresentation_symmetricPower (ρ : Representation ℂ WeilGroupReal V)
    [ρ.IsSemisimpleRepresentation] (m : ℕ) :
    IsSemisimpleRepresentation (ρ.symmetricPower m) := by
  rw [← isSemisimpleRepresentation_comp_includeComplex_iff, ← symmetricPower_comp]
  infer_instance

end WeilGroupReal

end TauCeti.ClassFieldTheory
