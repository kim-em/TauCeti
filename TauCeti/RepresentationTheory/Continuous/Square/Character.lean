/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Character
public import TauCeti.RepresentationTheory.Continuous.Square.Basic
public import TauCeti.RepresentationTheory.Tensor.Square
import scripts.DocRoles

set_option doc.verso true

/-!
# The characters of the two squares of a continuous representation

The symmetric square and the exterior square of a representation have characters
$`\chi_{\operatorname{Sym}^2}` and $`\chi_{\Lambda^2}`; away from characteristic two they are
determined by the character of the representation through
$`\chi_{\operatorname{Sym}^2}(g) = \frac{1}{2}(\chi(g)^2 + \chi(g^2))` and
$`\chi_{\Lambda^2}(g) = \frac{1}{2}(\chi(g)^2 - \chi(g^2))`
({name}`Representation.char_symmetricSquare` and {name}`Representation.char_exteriorSquare` of
{module}`TauCeti.RepresentationTheory.Tensor.Square`). For a representation with continuous
operator-valued action those closed formulas exhibit both square characters as continuous functions
of $`g`, which is what the first section records.

Neither continuity statement needs the symmetric or exterior square to be assembled as a
_continuous_ representation: the closed formulas are used as they stand, so only the continuity of
$`\chi` and of $`g \mapsto \chi(g \cdot g)`
({name}`ContRepresentation.continuous_character_mul_self`) enters.

The second section reads the _difference_ of the two square characters on the squares that
{module}`TauCeti.RepresentationTheory.Continuous.Square.Basic` does assemble as continuous
representations, the eigenspaces of the flip inside $`V \otimes_{\mathbb{k}} V`: there
$`\chi_{\operatorname{Sym}^2}(g) - \chi_{\Lambda^2}(g) = \chi(g^2)`, which is the linear-algebra
identity {name}`LinearMap.trace_symmetricTensorsRestrict_sub_trace_antisymmetricTensorsRestrict`
applied to $`\pi g`. Subtracting the two closed formulas above gives the same identity on the
powers, so the two sections agree wherever both apply.

## Main statements

* {forward}`ContRepresentation.continuous_character_symmetricPower_two` and
  {forward}`ContRepresentation.continuous_character_exteriorPower_two`: the two square characters of
  a continuous representation are continuous.
* {forward}`ContRepresentation.character_symmetricSquare_sub_character_exteriorSquare`: the
  characters of the symmetric and the exterior square differ by the character at the square,
  $`\chi_{\operatorname{Sym}^2}(g) - \chi_{\Lambda^2}(g) = \chi(g^2)`.

## Implementation notes

Nothing here needs a group, a measure, or compactness, so the statements are made over a topological
monoid; the consumers are
{module -checked}`TauCeti.RepresentationTheory.Compact.FrobeniusSchur.Basic`, where continuity
supplies the integrability of the two square characters against Haar measure, and
{module -checked}`TauCeti.RepresentationTheory.Compact.FrobeniusSchur.InvariantTensors`, where the
pointwise identity is integrated against it.

The two sections ask different things of the scalars. For the continuity statements they are a
complete nontrivially normed field $`\mathbb{k}` with $`2 \ne 0` — exactly what the trace functional
behind {name}`ContRepresentation.character` and the closed formulas ask for; the consumer
instantiates them at $`\mathbb{C}`. There $`\mathbb{k}` is in {lean}`Type` rather than {lean}`Type*`
because the symmetric- and exterior-power representations of
{module}`TauCeti.RepresentationTheory.SymmetricPower` and
{module}`TauCeti.RepresentationTheory.ExteriorPower`, whose characters are spoken of, are built over
a base ring in {lean}`Type`, so a field in an arbitrary universe would not even let the statements
be formed. The hypothesis $`2 \ne 0` is explicit rather than a {name}`CharZero`-style instance
because that is the shape {name}`Representation.char_symmetricSquare` and
{name}`Representation.char_exteriorSquare` carry. The pointwise identity instead needs the two
squares of {module}`TauCeti.RepresentationTheory.Continuous.Square.Basic`, whose carriers are
submodules of an inner product space, so its scalars are {forward_lean}`RCLike 𝕜`, in any universe,
and $`2` is invertible there by instance.

All declarations sit in the root {name}`ContRepresentation` namespace, so that
{forward}`ContRepresentation.continuous_character_symmetricPower_two` applied in dot notation to π
with the argument hπ elaborates. The ambient TauCeti constructions this file consumes are brought in
by {tactic}`open`.
-/

public section

open TauCeti

namespace ContRepresentation

section Powers

variable {𝕜 : Type} {G V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

include hπ in
/-- The symmetric-square character is continuous, being $`\frac{1}{2}(\chi(g)^2 + \chi(g^2))`. -/
theorem continuous_character_symmetricPower_two (h2 : (2 : 𝕜) ≠ 0) :
    Continuous fun g : G ↦ (π.toRepresentation.symmetricPower 2).character g := by
  have h : (fun g : G ↦ (π.toRepresentation.symmetricPower 2).character g)
      = fun g : G ↦ (character π hπ g ^ 2 + character π hπ (g * g)) / 2 := by
    funext g
    simpa only [coe_character] using
      Representation.char_symmetricSquare π.toRepresentation g h2
  rw [h]
  exact (((character π hπ).continuous.pow 2).add
    (continuous_character_mul_self π hπ)).div_const 2

include hπ in
/-- The exterior-square character is continuous, being $`\frac{1}{2}(\chi(g)^2 - \chi(g^2))`. -/
theorem continuous_character_exteriorPower_two (h2 : (2 : 𝕜) ≠ 0) :
    Continuous fun g : G ↦ (π.toRepresentation.exteriorPower 2).character g := by
  have h : (fun g : G ↦ (π.toRepresentation.exteriorPower 2).character g)
      = fun g : G ↦ (character π hπ g ^ 2 - character π hπ (g * g)) / 2 := by
    funext g
    simpa only [coe_character] using
      Representation.char_exteriorSquare π.toRepresentation g h2
  rw [h]
  exact (((character π hπ).continuous.pow 2).sub
    (continuous_character_mul_self π hπ)).div_const 2

end Powers

section TensorSquare

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

/-- *The two square characters differ by the character at the square*,
$`\chi_{\operatorname{Sym}^2\pi}(g) - \chi_{\Lambda^2\pi}(g) = \chi_{\pi}(g^2)`.

This is {name}`LinearMap.trace_symmetricTensorsRestrict_sub_trace_antisymmetricTensorsRestrict`
applied to the operator {lean}`π g`, whose square is {lean}`π (g * g)`. -/
theorem character_symmetricSquare_sub_character_exteriorSquare (g : G) :
    character (𝕜 := 𝕜) (V := symmetricTensors 𝕜 V) (symmetricSquare π)
          (continuous_symmetricSquare π hπ) g
        - character (𝕜 := 𝕜) (V := antisymmetricTensors 𝕜 V) (exteriorSquare π)
          (continuous_exteriorSquare π hπ) g
      = character π hπ (g * g) := by
  rw [character_apply, character_apply, character_apply, symmetricSquare_apply π g,
    exteriorSquare_apply π g,
    (π g : V →ₗ[𝕜] V).trace_symmetricTensorsRestrict_sub_trace_antisymmetricTensorsRestrict]
  congr 1
  rw [map_mul, ContinuousLinearMap.toLinearMap_mul, Module.End.mul_eq_comp]

end TensorSquare

end ContRepresentation
