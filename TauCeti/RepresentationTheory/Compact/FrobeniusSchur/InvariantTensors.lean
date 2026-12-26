/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.FrobeniusSchur.Basic
public import TauCeti.RepresentationTheory.Compact.Invariants
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frobenius-Schur indicator counts invariant tensors

For a finite-dimensional continuous representation $`\pi` of a compact group $`G`, the
Frobenius-Schur indicator $`\nu_2(\pi) = \int_G \chi_\pi(g^2) \, d\mu` of
{module}`TauCeti.RepresentationTheory.Compact.FrobeniusSchur.Basic` is the *signed count of
invariant tensors*,

$`\nu_2(\pi) = \dim (\operatorname{Sym}^2 V)^G - \dim (\Lambda^2 V)^G`,

the compact-group form of the finite-group identity
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Basic")}`TauCeti.Representation.frobeniusSchurIndicator_eq_sub_finrank_invariants`.

The two squares are realized _inside_ the tensor square $`V \otimes_{\mathbb{C}} V`, as the two
eigenspaces of the flip $`x \otimes y \mapsto y \otimes x` ({name}`TauCeti.symmetricTensors` and
{name}`TauCeti.antisymmetricTensors`). That is not a matter of taste: Haar averaging counts the
invariants of a _continuous_ representation, so the carrier has to be a topological vector space,
and the tensor square of a complex inner product space is one, whereas
$`\operatorname{Sym}[\mathbb{C}]^2 V` and $`\bigwedge[\mathbb{C}]^2 V` — a quotient and a subobject
of a {name}`PiTensorProduct` — carry no topology. In characteristic zero the eigenspaces are the
symmetric and exterior squares, so nothing is lost.

With the squares realized that way the proof is short. The tensor square of $`\pi` is
{name}`ContRepresentation.tprod` π π, the flip commutes with it, so each eigenspace is a
subrepresentation, and their characters differ by $`\chi_{\pi}(g^2)`: this is
{name}`ContRepresentation.character_symmetricSquare_sub_character_exteriorSquare`, whose
linear-algebra content is that composing $`f \otimes f` with the flip has trace $`tr (f \circ f)`.
Integrating that pointwise identity and reading each character integral as a dimension of invariants
({name}`ContRepresentation.integral_character_eq_finrank_invariants`) is the theorem.

Neither the two squares nor their character identity needs any of the analysis, so neither is built
here: the squares are defined and shown continuous, and their characters are compared, for a
continuous representation of a monoid on an inner product space over {forward_lean}`RCLike 𝕜` in
{module}`TauCeti.RepresentationTheory.Continuous.Square.Basic` and
{module}`TauCeti.RepresentationTheory.Continuous.Square.Character`. Only the indicator statements
below ask for a compact group and $`\mathbb{k} = \mathbb{C}`.

## Main statements

* {forward}`ContRepresentation.frobeniusSchurIndicator_eq_sub_finrank_invariants`: *the
  Frobenius-Schur indicator is the signed count of invariant tensors*,
  $`\nu_2(\pi) = \dim (\operatorname{Sym}^2 V)^G - \dim (\Lambda^2 V)^G`.
* {forward}`ContRepresentation.frobeniusSchurIndicator_eq_intCast`: it is therefore an integer, the
  first half of the reality trichotomy.

## Implementation notes

The carrier of {name}`ContRepresentation.character` is pinned by name at every use below: named
arguments set the scalar field $`\Bbbk` to ℂ and the carrier to {name}`TauCeti.symmetricTensors` ℂ V
(or its antisymmetric counterpart). It has to be: the carrier is an implicit argument that the
elaborator would have to read off the coercion
{name}`ContRepresentation.symmetricSquare` π, coerced to a function, and a submodule of
$`V \otimes_{\mathbb{C}} V` receives its topology both as a subtype and through the norm its
{name}`NormedAddCommGroup` instance carries, so that unification stalls between the two instance
paths. Pinning the carrier costs a few characters and makes every statement below elaborate on the
first try.

## References

The indicator is defined in {module}`TauCeti.RepresentationTheory.Compact.FrobeniusSchur.Basic`, and
the invariant counts use {module}`TauCeti.RepresentationTheory.Compact.Invariants`. The trichotomy
$`\nu_2 \in \{1, 0, -1\}` is proved in
{module -checked}`TauCeti.RepresentationTheory.Compact.FrobeniusSchur.Trichotomy`. The mathematical
development follows Daniel Bump, _Lie Groups_, second edition, Chapter 2, and T. Bröcker and T. tom
Dieck, _Representations of Compact Lie Groups_, Springer GTM 98 (1985), Chapter II.
-/

public section

open MeasureTheory

open TauCeti

namespace ContRepresentation

section CompactGroup

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable (π : ContRepresentation ℂ G V) (hπ : Continuous π)

include hπ

/-- *The Frobenius-Schur indicator is the signed count of invariant tensors*,
$`\nu_2(\pi) = \dim (\operatorname{Sym}^2 V)^G - \dim (\Lambda^2 V)^G`.

Integrate {name}`ContRepresentation.character_symmetricSquare_sub_character_exteriorSquare` and read
each of the two character integrals as the dimension of the invariants of its representation
({name}`ContRepresentation.integral_character_eq_finrank_invariants`). This is the compact-group
form of the finite-group
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Basic")}`TauCeti.Representation.frobeniusSchurIndicator_eq_sub_finrank_invariants`,
with the Haar integral in place of the average over the group. -/
theorem frobeniusSchurIndicator_eq_sub_finrank_invariants :
    frobeniusSchurIndicator π hπ
      = (Module.finrank ℂ (symmetricSquare π).invariants : ℂ)
        - (Module.finrank ℂ (exteriorSquare π).invariants : ℂ) := by
  have hs := integral_character_eq_finrank_invariants (𝕜 := ℂ) (V := symmetricTensors ℂ V)
    (symmetricSquare π) (continuous_symmetricSquare π hπ)
  have ha := integral_character_eq_finrank_invariants (𝕜 := ℂ) (V := antisymmetricTensors ℂ V)
    (exteriorSquare π) (continuous_exteriorSquare π hπ)
  have hIs : Integrable (fun g : G ↦ character (𝕜 := ℂ) (V := symmetricTensors ℂ V)
      (symmetricSquare π) (continuous_symmetricSquare π hπ) g) (haarProb G) := by
    exact integrable_continuousMap G (character (𝕜 := ℂ) (V := symmetricTensors ℂ V)
      (symmetricSquare π) (continuous_symmetricSquare π hπ))
  have hIa : Integrable (fun g : G ↦ character (𝕜 := ℂ) (V := antisymmetricTensors ℂ V)
      (exteriorSquare π) (continuous_exteriorSquare π hπ) g) (haarProb G) := by
    exact integrable_continuousMap G (character (𝕜 := ℂ) (V := antisymmetricTensors ℂ V)
      (exteriorSquare π) (continuous_exteriorSquare π hπ))
  calc frobeniusSchurIndicator π hπ
      = ∫ g, (character (𝕜 := ℂ) (V := symmetricTensors ℂ V) (symmetricSquare π)
            (continuous_symmetricSquare π hπ) g
          - character (𝕜 := ℂ) (V := antisymmetricTensors ℂ V) (exteriorSquare π)
            (continuous_exteriorSquare π hπ) g) ∂(haarProb G) := by
        rw [frobeniusSchurIndicator_def]
        exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦
          (character_symmetricSquare_sub_character_exteriorSquare π hπ g).symm)
    _ = (Module.finrank ℂ (symmetricSquare π).invariants : ℂ)
          - (Module.finrank ℂ (exteriorSquare π).invariants : ℂ) := by
        rw [integral_sub hIs hIa, hs, ha]

/-- *The Frobenius-Schur indicator of a compact group is an integer*, being the difference of two
dimensions. This is the first half of the reality trichotomy $`\nu_2 \in \{1, 0, -1\}`, and the
compact-group form of the finite-group
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Basic")}`TauCeti.Representation.frobeniusSchurIndicator_eq_intCast`;
that the integer is one of $`1`, $`0`, $`-1` for an irreducible needs Schur's lemma and is not
proved here. -/
theorem frobeniusSchurIndicator_eq_intCast :
    frobeniusSchurIndicator π hπ
      = ((Module.finrank ℂ (symmetricSquare π).invariants
          - Module.finrank ℂ (exteriorSquare π).invariants : ℤ) : ℂ) := by
  rw [frobeniusSchurIndicator_eq_sub_finrank_invariants π hπ]
  push_cast
  ring

end CompactGroup

end ContRepresentation
