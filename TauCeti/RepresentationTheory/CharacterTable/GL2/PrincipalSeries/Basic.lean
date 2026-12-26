/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal series of $`\operatorname{GL}_2(\mathbb{F}_q)`

A pair of characters $`\alpha, \beta` (monoid homomorphisms from $`F^\times` to
$`\mathbb{C}^\times`) of the multiplicative group of a field inflates through the split torus to a
one-dimensional character of the Borel subgroup $`B = T U` of upper-triangular matrices, on which
the unipotent radical acts trivially. Inducing that character up to $`\operatorname{GL}_2` is
*parabolic induction*, and the resulting representation

$`\operatorname{GL2PrincipalSeries}(F, \alpha, \beta) = \operatorname{Ind}_B^{\operatorname{GL}_2}(\alpha \otimes \beta)`

is the *principal series*. Over a finite field with $`q` elements the Borel subgroup has index
$`q + 1`, so the principal series has dimension $`q + 1`.

This file builds the characters of $`B`, the one-dimensional representations carrying them, the
principal series itself, and its dimension. The irreducibility criterion $`\alpha \ne \beta` is
proved in
{module -checked}`TauCeti.RepresentationTheory.CharacterTable.GL2.PrincipalSeries.Irreducible`; the
decomposition of the boundary case $`\alpha = \beta` into a linear character and the Steinberg
representation is not proved here.

## Main definitions

* {forward}`TauCeti.GL2Borel.linearChar`: the character
  $`b \mapsto \alpha b_{11} \cdot \beta b_{22}` of the Borel subgroup obtained by inflating a pair
  of characters through the split torus.
* {forward}`TauCeti.GL2Borel.linearRep`: the one-dimensional representation carrying that character.
* {forward}`TauCeti.GL2BorelRep`: the same representation as an object of {lean}`FDRep ℂ` for $`B`.
* {forward}`TauCeti.GL2PrincipalSeries`: the principal series
  $`\operatorname{Ind}_B^{\operatorname{GL}_2}(\alpha \otimes \beta)`.

## Main statements

* {forward}`TauCeti.GL2Borel.linearChar_unipotentHom`: the character is trivial on the unipotent
  radical, so it is genuinely inflated from the split torus
  ({forward}`TauCeti.GL2Borel.linearChar_torusHom`).
* {forward}`TauCeti.GL2Borel.linearChar_inj`: the pair $`(\alpha, \beta)` is recovered from the
  character it inflates to, so distinct pairs give distinct one-dimensional representations of $`B`.
* {forward}`TauCeti.GL2Borel.linearChar_self`: for $`\alpha = \beta` the Borel character is the
  determinant twisted by $`\alpha`; this is the boundary case whose principal series is reducible.
* {forward}`TauCeti.GL2Borel.character_linearRep`: the character of a one-dimensional representation
  is the scalar it acts by.
* {forward}`TauCeti.GL2Borel.linearRep_def`: the representation is the generic one-dimensional
  representation associated to {forward}`TauCeti.GL2Borel.linearChar`.
* {forward}`TauCeti.GL2BorelRep_def`: the bundled Borel representation is
  {forward}`TauCeti.GL2Borel.linearRep`, the form to reason from when the action itself, and not
  only its character, is needed.
* {forward}`TauCeti.GL2Borel.nonempty_iso_borelRep_iff`: two inducing Borel lines are isomorphic
  exactly when their ordered parameter pairs agree.
* {forward}`TauCeti.finrank_GL2PrincipalSeries` and
  {forward}`TauCeti.character_one_GL2PrincipalSeries`: the principal series has dimension $`q + 1`.

## Implementation notes

{forward}`TauCeti.GL2Borel.linearChar` and {forward}`TauCeti.GL2Borel.linearRep` are stated over an
arbitrary commutative ring $`R` for the group — the Borel subgroup itself is defined over any
commutative ring — and over the weakest coefficients each needs: the character only multiplies
values in $`k^x`, so it lives over a {forward_lean}`CommMonoid k`, while the representation needs a
module structure on the line and so lives over a {forward_lean}`CommSemiring k`. Nothing in the
inflation uses finiteness or the complex numbers, and neither does its bundled form
{forward}`TauCeti.GL2BorelRep`, which is therefore stated over a {forward_lean}`CommRing F`; the
field and finiteness hypotheses enter only with {forward}`TauCeti.GL2PrincipalSeries`, where they
supply the finite index that makes induction finite-dimensional.

The construction is universe-polymorphic in $`F`. Although Mathlib's raw induced representation has
a carrier in the universe of the group, {name}`TauCeti.indFDRep` transports it to an equivalent
small model whose carrier lies in the universe of the coefficient ring. It therefore produces an
object of {lean}`FDRep ℂ` for $`\operatorname{GL}(\operatorname{Fin} 2, F)`
without restricting the universe of $`F`.

No {forward_lean}`[DecidableEq F]` hypothesis is assumed:
$`\operatorname{GL}(\operatorname{Fin} 2, F)` needs decidable equality only on the index type
{lean}`Fin 2`.

## References

* C. Bonnafé, _Representations of $`\operatorname{SL}_2(\mathbb{F}_q)`_ (2011), Chapter 5.
* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 5.2.
-/

public section

open CategoryTheory Matrix

namespace TauCeti

namespace GL2Borel

section CommMonoid

variable {R : Type*} [CommRing R] {k : Type*} [CommMonoid k]

/-! ### The linear characters of the Borel subgroup -/

/-- *The linear character of the Borel subgroup attached to a pair of characters.* The two diagonal
entries of an upper-triangular matrix are units, and {name}`TauCeti.GL2Borel.diag` reads them off;
the character $`\alpha \otimes \beta` sends $`b` to $`\alpha b_{11} \cdot \beta b_{22}`. It is
inflated from the split torus, being trivial on the unipotent radical. -/
def linearChar (α β : Rˣ →* kˣ) : GL2Borel R →* kˣ :=
  (α.comp (MonoidHom.fst Rˣ Rˣ) * β.comp (MonoidHom.snd Rˣ Rˣ)).comp diag

@[simp]
theorem linearChar_apply (α β : Rˣ →* kˣ) (g : GL2Borel R) :
    linearChar α β g = α (diag g).1 * β (diag g).2 :=
  (rfl)

/-- On the split torus the character is literally $`\alpha \otimes \beta`. -/
theorem linearChar_torusHom (α β : Rˣ →* kˣ) (p : Rˣ × Rˣ) :
    linearChar α β (torusHom p) = α p.1 * β p.2 := by
  simp

/-- *The character is trivial on the unipotent radical*, which is what makes it an inflation from
the split torus rather than a general character of the Borel subgroup. -/
theorem linearChar_unipotentHom (α β : Rˣ →* kˣ) (b : R) :
    linearChar α β (unipotentHom b) = 1 := by
  simp [diag_unipotentHom]

/-- *The pair of characters is recovered from the character it inflates to.* Restricting along the
two coordinate embeddings of the split torus returns {lean}`α` and {lean}`β`, so distinct pairs
inflate to distinct characters of $`B`, hence to non-isomorphic one-dimensional representations. -/
theorem linearChar_inj {α β α' β' : Rˣ →* kˣ} :
    linearChar (R := R) α β = linearChar α' β' ↔ α = α' ∧ β = β' := by
  refine ⟨fun h => ⟨MonoidHom.ext fun a => ?_, MonoidHom.ext fun d => ?_⟩, ?_⟩
  · have := congrArg (fun χ => χ (torusHom (a, 1))) h
    simpa [linearChar_torusHom] using this
  · have := congrArg (fun χ => χ (torusHom (1, d))) h
    simpa [linearChar_torusHom] using this
  · rintro ⟨rfl, rfl⟩
    rfl

/-- *The equal-character case is a determinant twist.* When the two characters agree, the Borel
character is the restriction of $`\alpha \circ \det`, the linear character of $`\operatorname{GL}_2`
whose principal series is the reducible one. -/
theorem linearChar_self (α : Rˣ →* kˣ) (g : GL2Borel R) :
    linearChar α α g = α (Matrix.GeneralLinearGroup.det (g : GL (Fin 2) R)) := by
  rw [det_diag, map_mul, linearChar_apply]

end CommMonoid

section CommSemiring

variable {R : Type*} [CommRing R] {k : Type*} [CommSemiring k]

/-! ### The one-dimensional representation carrying a linear character -/

/-- *The one-dimensional representation of the Borel subgroup* on which $`b` acts by the scalar
{lean}`TauCeti.GL2Borel.linearChar α β` evaluated at $`b`. This is the representation
$`\alpha \otimes \beta` that parabolic induction consumes. -/
def linearRep (α β : Rˣ →* kˣ) : Representation k (GL2Borel R) k :=
  Representation.ofLinearCharacter (linearChar α β)

/-- *The Borel representation is the one-dimensional representation associated to
{name}`TauCeti.GL2Borel.linearChar`.* -/
theorem linearRep_def (α β : Rˣ →* kˣ) :
    linearRep α β = Representation.ofLinearCharacter (linearChar α β) :=
  (rfl)

@[simp]
theorem linearRep_apply (α β : Rˣ →* kˣ) (g : GL2Borel R) (x : k) :
    linearRep α β g x = (linearChar α β g : k) * x :=
  Representation.ofLinearCharacter_apply (linearChar α β) g x

end CommSemiring

section Field

variable {R : Type*} [CommRing R] {k : Type*} [Field k]

/-- *The character of a one-dimensional representation is the scalar it acts by*: the trace of
multiplication by $`c` on the line {lean}`k` is $`c`. -/
@[simp]
theorem character_linearRep (α β : Rˣ →* kˣ) (g : GL2Borel R) :
    (linearRep (R := R) α β).character g = (linearChar α β g : k) := by
  exact Representation.char_ofLinearCharacter (linearChar α β) g

end Field

end GL2Borel

/-! ### The one-dimensional representation of the Borel subgroup over $`\mathbb{C}` -/

section CommRing

variable (F : Type*) [CommRing F]

/-- *The one-dimensional representation $`\alpha \otimes \beta` of the Borel subgroup*, bundled as
an object of {lean}`FDRep ℂ (GL2Borel F)`, which is the shape parabolic induction consumes. -/
noncomputable def GL2BorelRep (α β : Fˣ →* ℂˣ) : FDRep ℂ (GL2Borel F) :=
  FDRep.of (GL2Borel.linearRep (R := F) (k := ℂ) α β)

/-- The representation $`\alpha \otimes \beta` of the Borel subgroup is one-dimensional. -/
@[simp]
theorem finrank_GL2BorelRep (α β : Fˣ →* ℂˣ) :
    Module.finrank ℂ (GL2BorelRep F α β) = 1 :=
  Module.finrank_self ℂ

/-- *{name}`TauCeti.GL2BorelRep` is {name}`TauCeti.GL2Borel.linearRep` bundled into
{lean}`FDRep ℂ (GL2Borel F)`.*
Bundling changes the packaging, not the representation. This is the characterization downstream
results that need the action itself — rather than its character — reason from, so none of them
unfolds the definition. -/
theorem GL2BorelRep_def (α β : Fˣ →* ℂˣ) :
    GL2BorelRep F α β = FDRep.of (GL2Borel.linearRep (R := F) (k := ℂ) α β) :=
  (rfl)

/-- The character of {name}`TauCeti.GL2BorelRep` is {name}`TauCeti.GL2Borel.linearChar`. -/
@[simp]
theorem character_GL2BorelRep (α β : Fˣ →* ℂˣ) (g : GL2Borel F) :
    (GL2BorelRep F α β).character g = (GL2Borel.linearChar α β g : ℂ) :=
  GL2Borel.character_linearRep (R := F) (k := ℂ) α β g

/-- The Borel representation with two trivial parameters has constant character one. -/
@[simp]
theorem character_GL2BorelRep_one_one : (GL2BorelRep F 1 1).character = 1 := by
  funext b
  simp [character_GL2BorelRep]

end CommRing

namespace GL2Borel

variable {F : Type*} [CommRing F]

/-- *The inducing Borel lines remember their ordered parameter pair.* Two representations
$`\alpha \otimes \beta` and $`\gamma \otimes \delta` of the Borel subgroup are isomorphic exactly
when $`\alpha = \gamma` and $`\beta = \delta`. -/
@[simp]
theorem nonempty_iso_borelRep_iff (α β γ δ : Fˣ →* ℂˣ) :
    Nonempty (GL2BorelRep F α β ≅ GL2BorelRep F γ δ) ↔ α = γ ∧ β = δ := by
  rw [GL2BorelRep_def, GL2BorelRep_def, linearRep_def, linearRep_def,
    ← FDRep.ofLinearCharacter_def, ← FDRep.ofLinearCharacter_def,
    FDRep.nonempty_iso_ofLinearCharacter_iff, linearChar_inj]

end GL2Borel

/-! ### The principal series -/

section FiniteField

variable (F : Type*) [Field F] [Fintype F]

/-- *The principal series* $`\operatorname{Ind}_B^{\operatorname{GL}_2}(\alpha \otimes \beta)`: the
representation of $`\operatorname{GL}_2(\mathbb{F}_q)` induced from the one-dimensional character
$`\alpha \otimes \beta` of the Borel subgroup. This is parabolic induction in rank one. -/
noncomputable def GL2PrincipalSeries (α β : Fˣ →* ℂˣ) : FDRep ℂ (GL (Fin 2) F) :=
  indFDRep (GL2BorelRep F α β)

/-- *The principal series is the induction of {name}`TauCeti.GL2BorelRep`.* This is the
characterization downstream results reason from, so none of them unfolds the definition. -/
theorem GL2PrincipalSeries_def (α β : Fˣ →* ℂˣ) :
    GL2PrincipalSeries F α β = indFDRep (GL2BorelRep F α β) :=
  (rfl)

/-- *The principal series has dimension $`q + 1`*, the index of the Borel subgroup, because it is
induced from a one-dimensional representation. -/
@[simp]
theorem finrank_GL2PrincipalSeries (α β : Fˣ →* ℂˣ) :
    Module.finrank ℂ (GL2PrincipalSeries F α β) = Fintype.card F + 1 := by
  rw [GL2PrincipalSeries_def, finrank_indFDRep, finrank_GL2BorelRep, mul_one, GL2Borel.index_eq]

/-- *The principal series has dimension $`q + 1`*, read off the character at the identity. -/
theorem character_one_GL2PrincipalSeries (α β : Fˣ →* ℂˣ) :
    (GL2PrincipalSeries F α β).character 1 = (Fintype.card F : ℂ) + 1 := by
  rw [FDRep.char_one, finrank_GL2PrincipalSeries]
  push_cast
  ring

end FiniteField

end TauCeti
