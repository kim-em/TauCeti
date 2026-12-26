/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Averaging
public import TauCeti.RepresentationTheory.Continuous.Square.Character
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frobenius-Schur indicator of a compact group

For a finite-dimensional continuous representation $`\pi` of a compact group $`G`, the
*Frobenius-Schur indicator* is the Haar average of the character over squares,

$`\nu_2(\pi) = \int_G \chi_\pi(g^2) \, d\mu`,

with $`\mu` the normalized Haar measure of {module}`TauCeti.RepresentationTheory.Compact.Haar`. It
is the compact-group form of the finite average $`|G|^{-1} \sum_g \chi(g^2)` built in
{module -checked}`TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Basic`; the integral
replaces the average and nothing else changes in the statement.

What the indicator computes is the signed difference of the two square characters. Over any field
$`\chi_{\operatorname{Sym}^2}(g) - \chi_{\Lambda^2}(g) = \chi(g^2)`
({name}`Representation.char_symmetricSquare_sub_char_exteriorSquare`), so integrating that identity
gives

$`\nu_2(\pi) = \int_G \chi_{\operatorname{Sym}^2\pi} - \int_G \chi_{\Lambda^2\pi}`,

and the companion identity $`\chi(g)^2 = \chi_{\operatorname{Sym}^2}(g) + \chi_{\Lambda^2}(g)` gives
the two integrals separately in terms of $`\nu_2(\pi)` and $`\int_G \chi_{\pi}^2`. Those two
integrals are the (complexified) dimensions of the invariants of the two squares once the projection
onto invariants built from the Haar averaging operator is available; here only the character-level
identities are proved, which is what makes them independent of that development.

The two square characters are not, a priori, characters of _continuous_ representations: the
symmetric and exterior square of a continuous representation carry a continuous action, but that is
not what is used. The closed formulas
$`\chi_{\operatorname{Sym}^2}(g) = \frac{1}{2}(\chi(g)^2 + \chi(g^2))` and
$`\chi_{\Lambda^2}(g) = \frac{1}{2}(\chi(g)^2 - \chi(g^2))`, valid because $`2 \ne 0`, exhibit both
as continuous functions of $`g` directly, and that is all integration needs; that continuity is
{module}`TauCeti.RepresentationTheory.Continuous.Square.Character`, which needs neither a group nor
a measure, and only the integrability it yields is proved here.

For a *unitary* representation the indicator is real
({forward}`ContRepresentation.conj_frobeniusSchurIndicator`): conjugating the character inverts its
argument, $`(g^2)^{-1} = (g^{-1})^2`, and Haar measure on a compact group is inversion invariant.
Its modulus is at most $`\dim V`. That it takes only the values $`1`, $`0`, $`-1` on an irreducible
is the reality trichotomy, which is not proved here but in
{module -checked}`TauCeti.RepresentationTheory.Compact.FrobeniusSchur.Trichotomy`; the reading of
those three values as invariant bilinear forms is
{module -checked}`TauCeti.RepresentationTheory.Compact.FrobeniusSchur.InvariantForm`.

## Main definitions

* {forward}`ContRepresentation.frobeniusSchurIndicator`:
  $`\nu_2(\pi) = \int_G \chi_\pi(g^2) \, d\mu`.

## Main statements

* {forward}`ContRepresentation.frobeniusSchurIndicator_eq_of_equiv`: the indicator depends only on
  the equivalence class of the representation.
* {forward}`ContRepresentation.frobeniusSchurIndicator_eq_sub_integral`: *the indicator is the
  difference of the two square-character integrals*,
  $`\nu_2(\pi) = \int \chi_{\operatorname{Sym}^2\pi} - \int \chi_{\Lambda^2\pi}`.
* {forward}`ContRepresentation.integral_character_sq`: the two square-character integrals add up to
  $`\int \chi_\pi^2`, so together with the previous statement they determine both:
  {forward}`ContRepresentation.integral_character_symmetricPower_two` and
  {forward}`ContRepresentation.integral_character_exteriorPower_two` are the resulting closed forms
  $`\frac{1}{2}\left(\int \chi_\pi^2 \pm \nu_2(\pi)\right)`.
* {forward}`ContRepresentation.conj_frobeniusSchurIndicator` and
  {forward}`ContRepresentation.im_frobeniusSchurIndicator`: the indicator of a unitary
  representation is real.
* {forward}`ContRepresentation.norm_frobeniusSchurIndicator_le`: it has modulus at most $`\dim V`.
* {forward}`ContRepresentation.frobeniusSchurIndicator_trivial`: the indicator of the trivial
  representation is its dimension, in particular $`1` on the line.

## Implementation notes

The continuity hypothesis $`h\pi : \operatorname{Continuous}(\pi)` is the one
{name}`ContRepresentation.character` already carries: {name}`ContRepresentation` bundles continuous
action _operators_ without asking that the map to them be continuous. Since it is a {lean}`Prop`
argument, two indicators built from different continuity proofs are equal by proof irrelevance.

Everything below is declared in the *root* {name}`ContRepresentation` namespace rather than in
TauCeti.ContRepresentation, so that dot notation $`\pi.\operatorname{frobeniusSchurIndicator}(h\pi)`
for {forward}`ContRepresentation.frobeniusSchurIndicator` elaborates: {name}`ContRepresentation` is
Mathlib's type, and a namespace for it nested inside TauCeti does not support dot notation. The
ambient TauCeti names this file consumes, such as
{name}`TauCeti.haarProb` and {name}`TauCeti.integrable_continuousMap`, are brought in by
{tactic}`open`. The character and its formulas are methods in {name}`ContRepresentation`.

The scalars are $`\mathbb{C}`: the symmetric- and exterior-power representations of
{module}`TauCeti.RepresentationTheory.SymmetricPower` and
{module}`TauCeti.RepresentationTheory.ExteriorPower`, whose characters the square identities below
speak of, are built over a base ring in {lean}`Type`, so a general {name}`RCLike` field in an
arbitrary universe would not even let the statements be formed.

The mathematical development follows Daniel Bump, _Lie Groups_, second edition, Chapter 2, and
Bröcker-tom Dieck, _Representations of Compact Lie Groups_, Chapter II.
-/

public section

open _root_.ContRepresentation

open MeasureTheory

open TauCeti

namespace ContRepresentation

section CompactGroup

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- A continuous scalar function on a compact group is integrable against normalized Haar measure.
This is {name}`TauCeti.integrable_continuousMap` with the continuous map assembled from a bare
continuity proof, which is the shape every integral below needs. -/
private theorem integrable_of_continuous {f : G → ℂ} (hf : Continuous f) :
    Integrable f (haarProb G) :=
  integrable_continuousMap G (⟨f, hf⟩ : C(G, ℂ))

variable (π : ContRepresentation ℂ G V) (hπ : Continuous π)

/-- The character read along the squaring map is integrable against normalized Haar measure, so
the Frobenius-Schur indicator below is a genuine average and not the Bochner integral's junk
value. -/
theorem integrable_character_mul_self :
    Integrable (fun g : G ↦ character π hπ (g * g)) (haarProb G) :=
  integrable_of_continuous (continuous_character_mul_self π hπ)

/-- *The Frobenius-Schur indicator* of a finite-dimensional continuous representation of a compact
group: the Haar average $`\nu_2(\pi) = \int_G \chi_\pi(g^2) \, d\mu` of the character over squares.
-/
noncomputable def frobeniusSchurIndicator : ℂ :=
  ∫ g, character π hπ (g * g) ∂(haarProb G)

/-- The defining integral of the Frobenius-Schur indicator. -/
theorem frobeniusSchurIndicator_def :
    frobeniusSchurIndicator π hπ = ∫ g, character π hπ (g * g) ∂(haarProb G) :=
  (rfl)

/-- *Equivalent representations have the same Frobenius-Schur indicator*, since they have the
same character ({name}`Representation.char_iso`). The two continuity witnesses are unrelated: the
indicator reads only the underlying representation, so nothing links them. -/
theorem frobeniusSchurIndicator_eq_of_equiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (σ : ContRepresentation ℂ G W) (hσ : Continuous σ)
    (φ : Representation.Equiv π.toRepresentation σ.toRepresentation) :
    frobeniusSchurIndicator π hπ = frobeniusSchurIndicator σ hσ := by
  simp only [frobeniusSchurIndicator_def, coe_character, Representation.char_iso φ]

/-- The Frobenius-Schur indicator of the trivial representation is its dimension: every character
value is $`\dim V`, and Haar measure is normalized. On the line this is $`\nu_2 = 1`. -/
@[simp]
theorem frobeniusSchurIndicator_trivial :
    frobeniusSchurIndicator (ContRepresentation.trivial ℂ G V) continuous_const =
      (Module.finrank ℂ V : ℂ) := by
  -- `frobeniusSchurIndicator_def` gets its arguments explicitly: `continuous_const` has the
  -- required type only after unfolding `trivial`, which the matching of `rw` does not do.
  rw [frobeniusSchurIndicator_def (ContRepresentation.trivial ℂ G V) continuous_const]
  simp

/-! ### The two square characters

Over any field the difference of the symmetric-square and exterior-square characters is the
character at the square, and their sum is the square of the character. Integrating both identities
expresses the two square-character integrals through $`\nu_2(\pi)` and $`\int \chi_\pi^2`. -/

include hπ in
/-- The symmetric-square character is integrable against normalized Haar measure. -/
theorem integrable_character_symmetricPower_two :
    Integrable (fun g : G ↦ (π.toRepresentation.symmetricPower 2).character g) (haarProb G) :=
  integrable_of_continuous (continuous_character_symmetricPower_two π hπ two_ne_zero)

include hπ in
/-- The exterior-square character is integrable against normalized Haar measure. -/
theorem integrable_character_exteriorPower_two :
    Integrable (fun g : G ↦ (π.toRepresentation.exteriorPower 2).character g) (haarProb G) :=
  integrable_of_continuous (continuous_character_exteriorPower_two π hπ two_ne_zero)

/-- *The Frobenius-Schur indicator is the signed difference of the two square-character
integrals*, $`\nu_2(\pi) = \int \chi_{\operatorname{Sym}^2\pi} - \int \chi_{\Lambda^2\pi}`.

This is the Haar average of {name}`Representation.char_symmetricSquare_sub_char_exteriorSquare`,
which holds over every field, characteristic two included. Once the averaging projection identifies
$`\int \chi_\rho` with the dimension of the invariants of $`\rho`, the right-hand side becomes the
signed count $`\dim (\operatorname{Sym}^2 V)^G - \dim (\Lambda^2 V)^G` of the finite-group
statement. -/
theorem frobeniusSchurIndicator_eq_sub_integral :
    frobeniusSchurIndicator π hπ =
      (∫ g, (π.toRepresentation.symmetricPower 2).character g ∂(haarProb G))
        - ∫ g, (π.toRepresentation.exteriorPower 2).character g ∂(haarProb G) := by
  rw [frobeniusSchurIndicator_def,
    ← integral_sub (integrable_character_symmetricPower_two π hπ)
      (integrable_character_exteriorPower_two π hπ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simpa only [coe_character] using
    (Representation.char_symmetricSquare_sub_char_exteriorSquare π.toRepresentation g).symm

/-- *The two square-character integrals add up to the integral of the squared character*,
$`\int \chi_\pi^2 = \int \chi_{\operatorname{Sym}^2\pi} + \int \chi_{\Lambda^2\pi}`. Together with
{name}`ContRepresentation.frobeniusSchurIndicator_eq_sub_integral` this determines both. -/
theorem integral_character_sq :
    (∫ g, character π hπ g ^ 2 ∂(haarProb G)) =
      (∫ g, (π.toRepresentation.symmetricPower 2).character g ∂(haarProb G))
        + ∫ g, (π.toRepresentation.exteriorPower 2).character g ∂(haarProb G) := by
  rw [← integral_add (integrable_character_symmetricPower_two π hπ)
    (integrable_character_exteriorPower_two π hπ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simpa only [coe_character] using Representation.char_tensorSquare π.toRepresentation g

/-- The symmetric-square character integrates to
$`\frac{1}{2}\left(\int \chi_\pi^2 + \nu_2(\pi)\right)`. -/
theorem integral_character_symmetricPower_two :
    (∫ g, (π.toRepresentation.symmetricPower 2).character g ∂(haarProb G))
      = ((∫ g, character π hπ g ^ 2 ∂(haarProb G)) + frobeniusSchurIndicator π hπ) / 2 := by
  rw [integral_character_sq π hπ, frobeniusSchurIndicator_eq_sub_integral π hπ]
  field_simp
  ring

/-- The exterior-square character integrates to
$`\frac{1}{2}\left(\int \chi_\pi^2 - \nu_2(\pi)\right)`. -/
theorem integral_character_exteriorPower_two :
    (∫ g, (π.toRepresentation.exteriorPower 2).character g ∂(haarProb G))
      = ((∫ g, character π hπ g ^ 2 ∂(haarProb G)) - frobeniusSchurIndicator π hπ) / 2 := by
  rw [integral_character_sq π hπ, frobeniusSchurIndicator_eq_sub_integral π hπ]
  field_simp
  ring

end CompactGroup

section Unitary

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable (π : ContRepresentation ℂ G V) (hπ : Continuous π)

/-- *The Frobenius-Schur indicator of a unitary representation is real.*

Conjugating the character inverts its argument ({name}`ContRepresentation.character_apply_inv`), and
$`(g \cdot g)^{-1} = g^{-1} \cdot g^{-1}`, so the conjugate indicator is the Haar average of
$`g \mapsto \chi(g^{-1} \cdot g^{-1})`. Haar measure on a compact group is inversion invariant,
which returns that average to the original one. -/
@[simp]
theorem conj_frobeniusSchurIndicator (hunitary : IsUnitary π) :
    (starRingEnd ℂ) (frobeniusSchurIndicator π hπ) = frobeniusSchurIndicator π hπ := by
  rw [frobeniusSchurIndicator_def, ← integral_conj]
  have h : ∀ g : G, (starRingEnd ℂ) (character π hπ (g * g))
      = character π hπ (g⁻¹ * g⁻¹) := fun g ↦ by
    rw [← mul_inv_rev, character_apply_inv π hπ hunitary]
  rw [integral_congr_ae (Filter.Eventually.of_forall h)]
  exact integral_inv_eq_self (fun g : G ↦ character π hπ (g * g)) (haarProb G)

/-- The Frobenius-Schur indicator of a unitary representation has vanishing imaginary part: it is
a real number, the form in which the reality trichotomy $`\nu_2 \in \{1, 0, -1\}` is stated. -/
@[simp]
theorem im_frobeniusSchurIndicator (hunitary : IsUnitary π) :
    (frobeniusSchurIndicator π hπ).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_frobeniusSchurIndicator π hπ hunitary)

/-- The Frobenius-Schur indicator of a unitary representation has modulus at most the dimension:
every character value of a unitary representation does, and Haar measure is normalized. -/
theorem norm_frobeniusSchurIndicator_le (hunitary : IsUnitary π) :
    ‖frobeniusSchurIndicator π hπ‖ ≤ Module.finrank ℂ V := by
  rw [frobeniusSchurIndicator_def]
  simpa using norm_integral_le_of_norm_le_const (μ := haarProb G)
    (Filter.Eventually.of_forall fun g ↦ norm_character_apply_le π hπ hunitary (g * g))

end Unitary

end ContRepresentation
