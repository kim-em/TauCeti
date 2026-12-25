/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition
import scripts.DocRoles

set_option doc.verso true

/-!
# The semilocal character of a character of the norm-one ideles

Let $`E` be a CM field, $`\nu` a continuous character of the norm-one ideles of $`E` over its
maximal real subfield, with values in the circle, and $`S` a finite set of finite places of $`E`.
The *semilocal character* of $`\nu` at $`S`
({forward}`TauCeti.GlobalNumberFields.HeckeCharacter.semilocalCharacter`) is the multiplicative
character

  $`\chi(t) = \nu(t / \operatorname{conj}(t))`

of $`E_S = \prod_{v \in S} E_v` on its invertible elements, where $`t` is read as the idele with
components $`t_v` at the places of $`S` and $`1` elsewhere
({name}`IsDedekindDomain.FiniteAdeleRing.extendByOneUnits`), and $`\chi(t) = 0` on the elements that
are not invertible. For a split tame character $`\nu` ramified at $`S`
({name (scope := "TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SplitTame")}`TauCeti.CMType.IsSplitTame`)
it is the local character $`\chi_{\mathfrak{c}}` of the theta integrals with finite data at $`S`.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.semilocalCharacter`: the character $`\chi` of
  $`E_S`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.semilocalCharacter_apply_units`:
  $`\chi(t) = \nu(t / \operatorname{conj}(t))` on units.
* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.semilocalCharacter_apply_of_not_isUnit`:
  $`\chi` vanishes on non-units.
* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.norm_semilocalCharacter_apply_units`: $`\chi`
  has modulus one on units.
* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.semilocalCharacter_inv`,
  {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.semilocalCharacter_mul`: the semilocal
  character of $`\nu^{-1}` is the inverse of that of $`\nu`, and that of $`\nu \nu'` is the product.

## References

Adapted from the source's local character and the source's semilocal character of a bundled split
tame character in [src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean][SplitTameCharacters]
of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
at [bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0), which descends from lsernau/grh-lean. There
the character is read through the base change $`x \mapsto \nu(x / \operatorname{conj}(x))` of $`\nu`
to a Hecke character of $`E`, as the product over $`S` of its local components, and is attached to
the bundled split tame character; here it is defined for any character $`\nu` and any finite set
$`S`, through a single idele supported on $`S`.

[SplitTameCharacters]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite)
  (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)

/-- The *semilocal character* of a character {lean}`ν` of the norm-one ideles at a finite set
{lean}`S` of finite places: the multiplicative character
$`\chi(t) = \nu(t / \operatorname{conj}(t))` of $`\prod_{v \in S} E_v` on units, $`t` read as the
idele with components $`t_v` at the places of {lean}`S` and $`1` elsewhere, and $`0` on non-units.
-/
def semilocalCharacter : MulChar (∀ v : S, v.val.adicCompletion E) ℂ :=
  MulChar.ofUnitHom <| Circle.toUnits.comp <| ν.toMonoidHom.comp <|
    (ideleDivConj (E := E)).toMonoidHom.comp <|
      (IdeleGroup.ofFiniteIdele (𝓞 E) E).comp (extendByOneUnits hS)

/-- On a unit {lean}`t` of $`\prod_{v \in S} E_v`, the semilocal character is
$`\nu(t / \operatorname{conj}(t))`, for {lean}`t` read as the idele with components $`t_v` at the
places of {lean}`S` and $`1` elsewhere. -/
theorem semilocalCharacter_apply_units (t : (∀ v : S, v.val.adicCompletion E)ˣ) :
    semilocalCharacter hS ν t =
      ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E (extendByOneUnits hS t))) := by
  simp [semilocalCharacter]

/-- The semilocal character vanishes on the elements of $`\prod_{v \in S} E_v` that are not
invertible. -/
theorem semilocalCharacter_apply_of_not_isUnit {t : ∀ v : S, v.val.adicCompletion E}
    (ht : ¬IsUnit t) : semilocalCharacter hS ν t = 0 :=
  MulChar.map_nonunit _ ht

/-- The semilocal character has modulus one on the units of $`\prod_{v \in S} E_v`. -/
@[simp]
theorem norm_semilocalCharacter_apply_units (t : (∀ v : S, v.val.adicCompletion E)ˣ) :
    ‖semilocalCharacter hS ν t‖ = 1 := by
  rw [semilocalCharacter_apply_units, Circle.norm_coe]

/-- The semilocal character of $`\nu^{-1}` is the inverse of the semilocal character of {lean}`ν`.
-/
theorem semilocalCharacter_inv : semilocalCharacter hS ν⁻¹ = (semilocalCharacter hS ν)⁻¹ := by
  ext t
  rw [MulChar.inv_apply_eq_inv', semilocalCharacter_apply_units, semilocalCharacter_apply_units]
  simp

/-- The semilocal character of a product of characters is the product of their semilocal
characters. -/
theorem semilocalCharacter_mul (ν' : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) :
    semilocalCharacter hS (ν * ν') = semilocalCharacter hS ν * semilocalCharacter hS ν' := by
  ext t
  rw [MulChar.coeToFun_mul, Pi.mul_apply, semilocalCharacter_apply_units,
    semilocalCharacter_apply_units, semilocalCharacter_apply_units]
  simp

end TauCeti.GlobalNumberFields.HeckeCharacter
