/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- The untwisted Steinberg values and the four class representatives occur in the statements below,
-- and this module re-exports `Representation.ofLinearCharacter`, which the definitions below use.
public import TauCeti.RepresentationTheory.CharacterTable.GL2.CharacterValues
-- `TauCeti.irreducibleCharacters`, the set the linear characters are shown to belong to.
public import TauCeti.RepresentationTheory.CharacterTable.Table
-- Non-public: a one-dimensional representation is irreducible, inside a proof only.
import TauCeti.RepresentationTheory.Irreducible
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear characters and Steinberg twists of $`\operatorname{GL}_2(\mathbb{F}_q)`

Every multiplicative character $`\alpha` (a monoid homomorphism from $`F^\times` to
$`\mathbb{C}^\times`) gives a one-dimensional representation of $`\operatorname{GL}_2(F)` by
precomposition with the determinant. This file packages that representation as
{forward}`TauCeti.GL2Linear` of $`F` and $`\alpha`, proves that distinct $`\alpha` give distinct
character rows, and computes its character on the four families of conjugacy classes.

Tensoring with {name}`TauCeti.GL2Steinberg` of $`F` gives the corresponding Steinberg twist
{forward}`TauCeti.GL2SteinbergTwist` of $`F` and $`\alpha`. Its character is the pointwise product
of the determinant character and the untwisted Steinberg character, so the four values are

$`q \alpha(a^2)`, $`\alpha(ab)`, $`0`, and $`-\alpha(N_{E/F}(x))`

on scalar, split semisimple, non-semisimple, and elliptic representatives. These are the two
boundary rows of the principal series
$`\operatorname{Ind}_B^{\operatorname{GL}_2}(\alpha \otimes \alpha)`; their representation-level
splitting is
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.GL2.Boundary")}`TauCeti.nonempty_iso_GL2PrincipalSeries_self`
in {module -checked}`TauCeti.RepresentationTheory.CharacterTable.GL2.Boundary`.

## Main definitions

* {forward}`TauCeti.GL2LinearChar`: the character $`\alpha \circ \det` as a homomorphism to
  $`\mathbb{C}^x`.
* {forward}`TauCeti.GL2LinearRep`: the corresponding representation on the line $`\mathbb{C}`.
* {forward}`TauCeti.GL2Linear`: its one-dimensional representation.
* {forward}`TauCeti.GL2SteinbergTwist`: the determinant-character twist of the Steinberg
  representation.

## Main results

* {forward}`TauCeti.character_GL2Linear` and {forward}`TauCeti.character_GL2SteinbergTwist`: the
  character formulas at an arbitrary group element.
* {forward}`TauCeti.GL2LinearChar_comp_gl2BorelSubtype`: restriction to the Borel subgroup is the
  boundary character $`\alpha \otimes \alpha`.
* {forward}`TauCeti.GL2Linear_character_injective`: distinct multiplicative characters give distinct
  rows.
* {forward}`TauCeti.character_GL2Linear_mem_irreducibleCharacters`: the linear characters are
  irreducible characters of $`\operatorname{GL}_2(F)`.
* {forward}`TauCeti.character_GL2Linear_scalar`, {forward}`TauCeti.character_GL2Linear_diagGL`,
  {forward}`TauCeti.character_GL2Linear_jordanGL`, and
  {forward}`TauCeti.character_GL2Linear_gl2NonSplitTorusHom`, and likewise
  {forward}`TauCeti.character_GL2SteinbergTwist_scalar`,
  {forward}`TauCeti.character_GL2SteinbergTwist_diagGL`,
  {forward}`TauCeti.character_GL2SteinbergTwist_jordanGL`, and
  {forward}`TauCeti.character_GL2SteinbergTwist_gl2NonSplitTorusHom`, compute both families on the
  four class representatives.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), §5.2.
* C. Bonnafé, _Representations of $`\operatorname{SL}_2(\mathbb{F}_q)`_ (2011), Chapter 5.
-/

public section

open Matrix
open CategoryTheory.MonoidalCategory

namespace TauCeti

universe u

section CommRing

variable {F : Type u} [CommRing F]

/-! ### The linear representations -/

/-- *The determinant character attached to {lean}`α`.* This is the multiplicative character of
$`\operatorname{GL}_2(F)` sending $`g` to $`\alpha(\det g)`. -/
def GL2LinearChar (α : Fˣ →* ℂˣ) : GL (Fin 2) F →* ℂˣ :=
  α.comp Matrix.GeneralLinearGroup.det

@[simp]
theorem GL2LinearChar_apply (α : Fˣ →* ℂˣ) (g : GL (Fin 2) F) :
    GL2LinearChar α g = α (Matrix.GeneralLinearGroup.det g) :=
  (rfl)

/-- *The one-dimensional representation $`\alpha \circ \det` of $`\operatorname{GL}_2(F)`.* -/
def GL2LinearRep (α : Fˣ →* ℂˣ) : Representation ℂ (GL (Fin 2) F) ℂ :=
  Representation.ofLinearCharacter (GL2LinearChar α)

/-- {name}`TauCeti.GL2LinearRep` is the generic one-dimensional representation associated to
{name}`TauCeti.GL2LinearChar`. -/
theorem GL2LinearRep_def (α : Fˣ →* ℂˣ) :
    GL2LinearRep α = Representation.ofLinearCharacter (GL2LinearChar α) :=
  (rfl)

/-- *The one-dimensional representation $`\alpha \circ \det` of $`\operatorname{GL}_2(F)`, bundled
in {name}`FDRep`.* -/
noncomputable def GL2Linear (F : Type u) [CommRing F] (α : Fˣ →* ℂˣ) :
    FDRep ℂ (GL (Fin 2) F) :=
  FDRep.of (GL2LinearRep α)

/-- {name}`TauCeti.GL2Linear` is the one-dimensional representation associated to
{name}`TauCeti.GL2LinearChar`. -/
theorem GL2Linear_def (α : Fˣ →* ℂˣ) :
    GL2Linear F α = FDRep.of (GL2LinearRep α) :=
  (rfl)

/-- The linear representation has dimension one. -/
@[simp]
theorem finrank_GL2Linear (α : Fˣ →* ℂˣ) :
    Module.finrank ℂ (GL2Linear F α) = 1 :=
  Module.finrank_self ℂ

/-- *The character of {lean}`TauCeti.GL2Linear F α` is $`\alpha \circ \det`.* -/
@[simp]
theorem character_GL2Linear (α : Fˣ →* ℂˣ) (g : GL (Fin 2) F) :
    (GL2Linear F α).character g = (α (Matrix.GeneralLinearGroup.det g) : ℂ) := by
  rw [GL2Linear_def, GL2LinearRep_def]
  -- the carrier of `FDRep.of ρ` is the module that `ρ` acts on, here `ℂ` itself
  simpa only [FDRep.character, FDRep.of_ρ', Representation.character, GL2LinearChar_apply] using
    Representation.char_ofLinearCharacter (GL2LinearChar α) g

/-- *Determinant characters of $`\operatorname{GL}_2` remember their parameter.* Surjectivity of the
determinant shows that precomposition with it is injective. -/
theorem GL2LinearChar_injective : Function.Injective (GL2LinearChar (F := F)) := by
  intro α β h
  apply MonoidHom.ext
  intro a
  obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 2) a
  have := congrArg (fun χ : GL (Fin 2) F →* ℂˣ => χ g) h
  simpa [GL2LinearChar_apply, hg] using this

/-- *Distinct parameters give distinct linear character rows of $`\operatorname{GL}_2`.* -/
theorem GL2Linear_character_injective :
    Function.Injective fun α : Fˣ →* ℂˣ => (GL2Linear F α).character := by
  intro α β h
  apply GL2LinearChar_injective
  apply MonoidHom.ext
  intro g
  apply Units.ext
  have := congrFun h g
  simpa using this

/-- *The linear characters $`\alpha \circ \det` are irreducible characters of
$`\operatorname{GL}_2(F)`*, being the characters of one-dimensional representations. -/
@[simp]
theorem character_GL2Linear_mem_irreducibleCharacters (α : Fˣ →* ℂˣ) :
    (GL2Linear F α).character ∈ irreducibleCharacters ℂ (GL (Fin 2) F) :=
  have : Representation.IsIrreducible (GL2Linear F α).ρ :=
    Representation.isIrreducible_of_finrank_eq_one _ (finrank_GL2Linear α)
  character_mem_irreducibleCharacters (GL2Linear F α).ρ

/-- *The determinant character restricts to the boundary Borel character $`\alpha \otimes \alpha`.*
-/
@[simp]
theorem GL2LinearChar_comp_gl2BorelSubtype (α : Fˣ →* ℂˣ) :
    (GL2LinearChar α).comp (GL2Borel F).subtype = GL2Borel.linearChar α α := by
  apply MonoidHom.ext
  intro g
  exact (GL2Borel.linearChar_self α g).symm

/-- *The linear representation restricts to the one-dimensional Borel representation at the
boundary pair $`(\alpha, \alpha)`.* -/
@[simp]
theorem GL2LinearRep_comp_gl2BorelSubtype (α : Fˣ →* ℂˣ) :
    (GL2LinearRep α).comp (GL2Borel F).subtype = GL2Borel.linearRep α α := by
  rw [GL2LinearRep_def, Representation.ofLinearCharacter_comp,
    GL2LinearChar_comp_gl2BorelSubtype, GL2Borel.linearRep_def]

/-! ### The linear character row -/

/-- The linear character at a scalar matrix is $`\alpha(a^2)`. -/
theorem character_GL2Linear_scalar (α : Fˣ →* ℂˣ) (a : Fˣ) :
    (GL2Linear F α).character (Matrix.GeneralLinearGroup.scalar (Fin 2) a) = (α (a ^ 2) : ℂ) := by
  rw [character_GL2Linear, Matrix.GeneralLinearGroup.det_scalar]
  norm_num

/-- The linear character at a split semisimple representative is $`\alpha(ab)`. The formula does not
need the usual $`a \ne b` hypothesis because it is an identity for every diagonal matrix. -/
theorem character_GL2Linear_diagGL (α : Fˣ →* ℂˣ) (a b : Fˣ) :
    (GL2Linear F α).character (GeneralLinearGroup.diagonal ![a, b]) = (α (a * b) : ℂ) := by
  rw [character_GL2Linear, det_diagGL]
  simp [Fin.prod_univ_two]

/-- The linear character at a Jordan-form matrix {lean}`jordanGL a b` is $`\alpha(a^2)`. The value
does not depend on the upper-right entry {lean}`b`, so no hypothesis on it is needed; the matrix
represents the non-semisimple family exactly when $`b \ne 0`. -/
theorem character_GL2Linear_jordanGL (α : Fˣ →* ℂˣ) (a : Fˣ) (b : F) :
    (GL2Linear F α).character (jordanGL a b) = (α (a ^ 2) : ℂ) := by
  rw [character_GL2Linear, det_jordanGL]

end CommRing

section Field

variable {F : Type u} [Field F]

section Elliptic

variable {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]

/-- The linear character at a non-split-torus element is the character applied to its field norm. -/
theorem character_GL2Linear_gl2NonSplitTorusHom (α : Fˣ →* ℂˣ) (x : Eˣ) :
    (GL2Linear F α).character (GL2NonSplitTorusHom F E x) =
      (α (Algebra.normUnits F x) : ℂ) := by
  rw [character_GL2Linear, GL2NonSplitTorus.det_gl2NonSplitTorusHom]

end Elliptic

/-! ### The Steinberg twists -/

section FiniteField

variable [Fintype F]

/-- *The Steinberg representation twisted by $`\alpha \circ \det`.* These are the degree-$`q`
boundary constituents of the principal series. Their dimension and character values are proved
below;
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.GL2.Boundary")}`TauCeti.nonempty_iso_GL2PrincipalSeries_self`
identifies them as constituents. -/
noncomputable def GL2SteinbergTwist (F : Type u) [Field F] [Fintype F] (α : Fˣ →* ℂˣ) :
    FDRep ℂ (GL (Fin 2) F) :=
  GL2Linear F α ⊗ GL2Steinberg F

/-- A Steinberg twist is the tensor product of the determinant character with the untwisted
Steinberg representation. -/
theorem GL2SteinbergTwist_def (α : Fˣ →* ℂˣ) :
    GL2SteinbergTwist F α = GL2Linear F α ⊗ GL2Steinberg F :=
  (rfl)

/-- The Steinberg twist has dimension $`q`, being the tensor product of a line with the Steinberg
representation. -/
@[simp]
theorem finrank_GL2SteinbergTwist (α : Fˣ →* ℂˣ) :
    Module.finrank ℂ (GL2SteinbergTwist F α) = Fintype.card F := by
  -- The carrier of a tensor product in `FDRep` is the tensor product of the carriers.
  have hcarrier : Module.finrank ℂ (GL2SteinbergTwist F α) =
      Module.finrank ℂ (TensorProduct ℂ (GL2Linear F α) (GL2Steinberg F)) := rfl
  rw [hcarrier, Module.finrank_tensorProduct, finrank_GL2Linear, finrank_GL2Steinberg, one_mul]

/-- *The character of a Steinberg twist is the determinant character times the Steinberg
character.* -/
@[simp]
theorem character_GL2SteinbergTwist (α : Fˣ →* ℂˣ) (g : GL (Fin 2) F) :
    (GL2SteinbergTwist F α).character g =
      (α (Matrix.GeneralLinearGroup.det g) : ℂ) * (GL2Steinberg F).character g := by
  rw [GL2SteinbergTwist_def, congrFun (FDRep.char_tensor (GL2Linear F α) (GL2Steinberg F)) g,
    Pi.mul_apply, character_GL2Linear]

/-- The Steinberg twist at a scalar matrix is $`q \alpha(a^2)`. -/
theorem character_GL2SteinbergTwist_scalar (α : Fˣ →* ℂˣ) (a : Fˣ) :
    (GL2SteinbergTwist F α).character (Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
      (Fintype.card F : ℂ) * α (a ^ 2) := by
  rw [character_GL2SteinbergTwist, Matrix.GeneralLinearGroup.det_scalar,
    character_GL2Steinberg_scalar]
  norm_num
  ring

/-- The Steinberg twist at a split semisimple representative is $`\alpha(ab)`. -/
theorem character_GL2SteinbergTwist_diagGL (α : Fˣ →* ℂˣ) {a b : Fˣ} (hab : a ≠ b) :
    (GL2SteinbergTwist F α).character (GeneralLinearGroup.diagonal ![a, b]) = (α (a * b) : ℂ) := by
  rw [character_GL2SteinbergTwist, det_diagGL, character_GL2Steinberg_diagGL hab]
  simp [Fin.prod_univ_two]

/-- *Distinct parameters give distinct Steinberg-twist character rows.* At
$`\operatorname{diag}(a, 1)` the Steinberg character is $`1` whenever $`a \ne 1`, so the row
recovers $`\alpha(a)`; every character has value $`1` at the remaining element. -/
theorem GL2SteinbergTwist_character_injective :
    Function.Injective fun α : Fˣ →* ℂˣ => (GL2SteinbergTwist F α).character := by
  intro α β h
  apply MonoidHom.ext
  intro a
  apply Units.ext
  by_cases ha : a = 1
  · subst a
    simp
  · have hrow := congrFun h (GeneralLinearGroup.diagonal ![a, 1])
    have hrow' : (GL2SteinbergTwist F α).character (GeneralLinearGroup.diagonal ![a, 1]) =
        (GL2SteinbergTwist F β).character (GeneralLinearGroup.diagonal ![a, 1]) := hrow
    rw [character_GL2SteinbergTwist_diagGL α ha,
      character_GL2SteinbergTwist_diagGL β ha] at hrow'
    simpa using hrow'

/-- The Steinberg twist vanishes at a non-semisimple representative. -/
theorem character_GL2SteinbergTwist_jordanGL (α : Fˣ →* ℂˣ) (a : Fˣ) {b : F}
    (hb : b ≠ 0) :
    (GL2SteinbergTwist F α).character (jordanGL a b) = 0 := by
  rw [character_GL2SteinbergTwist, character_GL2Steinberg_jordanGL a hb, mul_zero]

section Elliptic

variable {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]

/-- The Steinberg twist at an elliptic element is the negative of {lean}`α` at its field norm. -/
theorem character_GL2SteinbergTwist_gl2NonSplitTorusHom (α : Fˣ →* ℂˣ) {x : Eˣ}
    (hx : (x : E) ∉ Set.range (algebraMap F E)) :
    (GL2SteinbergTwist F α).character (GL2NonSplitTorusHom F E x) =
      -(α (Algebra.normUnits F x) : ℂ) := by
  rw [character_GL2SteinbergTwist,
    GL2NonSplitTorus.det_gl2NonSplitTorusHom x,
    character_GL2Steinberg_gl2NonSplitTorusHom hx]
  ring

end Elliptic

end FiniteField

end Field

end TauCeti
