/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.GL2EllipticInduction` is the subtrahend of the construction below.
public import TauCeti.RepresentationTheory.CharacterTable.GL2.EllipticInduction
-- `TauCeti.GL2ScalarUnipotentInduction` is the minuend of the construction below.
public import TauCeti.RepresentationTheory.CharacterTable.GL2.ScalarUnipotentInduction
-- `TauCeti.ClassFunction.ext_gl2NormalForm` proves the two symmetries below.
public import TauCeti.RepresentationTheory.CharacterTable.GL2.ClassFunction
-- `TauCeti.virtualCharacters` occurs in the statement that the difference is a virtual character.
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
-- Non-public: the `q`-power map on a finite field and on a quadratic extension of it is used only
-- inside the proofs of the two symmetries and of the parametrization.
import TauCeti.FieldTheory.Finite.FrobeniusFixed
-- Non-public: Dedekind independence of the characters of `Eˣ` is used only inside the proof that
-- distinct orbits give distinct virtual characters.
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
-- Non-public: lifting a unit of `E` lying in `F` to a unit of `F` is used only inside that proof.
import TauCeti.Algebra.Group.Units.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The cuspidal virtual character of $`\operatorname{GL}_2(\mathbb{F}_q)`

Let $`F` be a finite field with $`q` elements, $`E/F` a degree-$`2` extension, $`\theta` a character
of $`E^x` and $`\psi` a nontrivial additive character of $`F`. The *cuspidal virtual character*
{forward}`TauCeti.GL2CuspidalVirtualCharacter`, applied to $`F`, $`E`, $`\theta`, $`\psi`, is

$$`\chi\left(\operatorname{Ind}_{Z U}^{\operatorname{GL}_2(F)}
  (\theta|_{F^\times} \otimes \psi)\right)
  - \chi\left(\operatorname{Ind}_{E^\times}^{\operatorname{GL}_2(F)} \theta\right)`

It is the difference of the two induced characters computed in
{module}`TauCeti.RepresentationTheory.CharacterTable.GL2.ScalarUnipotentInduction` and
{module}`TauCeti.RepresentationTheory.CharacterTable.GL2.EllipticInduction`. The subtracted degrees
are $`[\operatorname{GL}_2(F) : Z U] = q^2 - 1` and $`[\operatorname{GL}_2(F) : E^x] = q (q - 1)`,
so the difference has degree $`q - 1`, and its four values on the conjugacy classes of
$`\operatorname{GL}_2(F)` are

* $`(q - 1) \theta(a)` at the central scalar $`a`;
* $`0` on the split regular semisimple classes;
* $`-\theta(a)` at a nontrivial Jordan block with eigenvalue $`a`;
* $`-(\theta(u) + \theta(u^q))` at the elliptic class of $`u : E^x` outside $`F`.

Classically, for $`\theta` in general position -- that is, $`\theta^q \ne \theta` -- these are the
character values of the cuspidal (discrete series) representation attached to $`\theta`. What is
established below is that the difference is a virtual character
({forward}`TauCeti.GL2CuspidalVirtualCharacter_mem_virtualCharacters`) with those four values and
degree $`q - 1`, together with the two symmetries the classical parametrization rests on and the
fact that the orbit $`\{\theta, \theta^q\}` is the exact fibre of the construction. The norm
computation showing that, for $`\theta^q \ne \theta` and $`\psi` nontrivial, it is an irreducible
character is
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.GL2.Cuspidal.Irreducible")}`TauCeti.GL2CuspidalVirtualCharacter_mem_irreducibleCharacters`,
in {module -checked}`TauCeti.RepresentationTheory.CharacterTable.GL2.Cuspidal.Irreducible`.

## The two symmetries

The four values do not mention $`\psi`, so the difference does not depend on which nontrivial
additive character was used to build it: the $`q - 1` summands of the Gelfand-Graev term at a Jordan
block are the values of $`\psi` on $`F^x`, and those sum to $`-1` whatever nontrivial $`\psi` is.
Nor does it change when $`\theta` is replaced by $`\theta^q`: the $`q`-power map fixes $`F^x`, so
the central and Jordan values are unchanged, and on the elliptic classes it exchanges the two
summands $`\theta(u)` and $`\theta(u^q)`. So the construction is constant on the orbits
$`\{\theta, \theta^q\}` of the $`q`-power map.

Both are proved by evaluating at the four normal forms, which is enough by
{name}`TauCeti.ClassFunction.ext_gl2NormalForm`.

## The parametrization by orbits

Classically it is that constancy in $`\theta` that lets the cuspidal series be indexed by the orbits
$`\{\theta, \theta^q\}` rather than by the characters themselves, and the other half of such an
indexing is that _distinct_ orbits give distinct virtual characters. That half is proved here, so
the orbit is exactly the fibre of the construction: the four values determine
$`u \mapsto \theta(u) + \theta(u^q)` on all of $`E^x` -- on the elliptic classes directly, and on
the units coming from $`F^x` because there the $`q`-power map is the identity and the central value
$`(q - 1) \theta(a)` recovers $`\theta(a)` -- and a sum of two characters of $`E^x` determines the
unordered pair of its summands, distinct characters being linearly independent over $`\mathbb{C}`.

## Main definitions

* {forward}`TauCeti.GL2CuspidalVirtualCharacter`: the difference of the two induced characters.

## Main results

* {forward}`TauCeti.GL2CuspidalVirtualCharacter_def` and
  {forward}`TauCeti.coe_GL2CuspidalVirtualCharacter`: the defining equation, as class functions and
  as functions on $`\operatorname{GL}_2(F)`.
* {forward}`TauCeti.GL2CuspidalVirtualCharacter_apply_scalar`,
  {forward}`TauCeti.GL2CuspidalVirtualCharacter_apply_diagGL`,
  {forward}`TauCeti.GL2CuspidalVirtualCharacter_apply_jordanGL` and
  {forward}`TauCeti.GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom`: *the four values*.
* {forward}`TauCeti.GL2CuspidalVirtualCharacter_apply_one`: *the degree is $`q - 1`*.
* {forward}`TauCeti.GL2CuspidalVirtualCharacter_mem_virtualCharacters`: the difference is a virtual
  character.
* {forward}`TauCeti.GL2CuspidalVirtualCharacter_eq_of_addChar_ne_one` and
  {forward}`TauCeti.GL2CuspidalVirtualCharacter_comp_powMonoidHom`: *the two symmetries*, in $`\psi`
  and in $`\theta`.
* {forward}`TauCeti.apply_add_apply_pow_card_eq_of_GL2CuspidalVirtualCharacter_eq`: the virtual
  character determines $`u \mapsto \theta(u) + \theta(u^q)` on all of $`E^x`.
* {forward}`TauCeti.eq_or_eq_comp_powMonoidHom_of_GL2CuspidalVirtualCharacter_eq`: *distinct orbits
  give distinct virtual characters*.
* {forward}`TauCeti.GL2CuspidalVirtualCharacter_eq_iff`: *the orbit $`\{\theta, \theta^q\}` is the
  exact fibre of the construction*, the two symmetries and the previous item together.
* {forward}`TauCeti.coe_GL2CuspidalVirtualCharacter_eq_coe_iff_of_addChar`: two parameters give the
  same virtual character for one additive character exactly when they do for any other.

## Implementation notes

The four values and the degree are {tactic}`simp` lemmas, as the character values of the two
inductions ({name}`TauCeti.character_GL2ScalarUnipotentInduction_scalar`,
{name}`TauCeti.character_GL2EllipticInduction_scalar` and their siblings) are; the defining
equations {forward}`TauCeti.GL2CuspidalVirtualCharacter_def`,
{forward}`TauCeti.coe_GL2CuspidalVirtualCharacter` and
{forward}`TauCeti.GL2CuspidalVirtualCharacter_apply` are not, since rewriting with them would undo
the values.

## References

* C. Bonnafé, _Representations of $`\operatorname{SL}_2(\mathbb{F}_q)`_, Springer (2011), Chapter 6.
* I. Piatetski-Shapiro, _Complex Representations of $`\operatorname{GL}(2, K)` for Finite Fields
  $`K`_, Contemporary Mathematics 16, AMS (1983), §5.
* W. Fulton and J. Harris, _Representation Theory: A First Course_, GTM 129, §5.2.
-/

public section

open Matrix

namespace TauCeti

variable (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

/-- *The cuspidal virtual character of $`\operatorname{GL}_2(\mathbb{F}_q)`* attached to a character
{lean}`θ` of $`E^x` and an additive character {lean}`ψ` of {lean}`F`: the character induced from the
scalar--unipotent subgroup by $`(a, t) \mapsto \theta(a) \psi(t)`, less the character induced from
the non-split torus by {lean}`θ`. For {lean}`ψ` nontrivial and {lean}`θ` in general position it is
the character of an irreducible representation, classically identified with the cuspidal
representation attached to {lean}`θ`
({name (scope := "TauCeti.RepresentationTheory.CharacterTable.GL2.Cuspidal.Irreducible")}`TauCeti.GL2CuspidalVirtualCharacter_mem_irreducibleCharacters`).
-/
noncomputable def GL2CuspidalVirtualCharacter (θ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ) :
    ClassFunction ℂ (GL (Fin 2) F) :=
  ClassFunction.ofFDRep
      (GL2ScalarUnipotentInduction F (θ.comp (Units.map (algebraMap F E : F →* E))) ψ) -
    ClassFunction.ofFDRep (GL2EllipticInduction F E θ)

variable {F E}

/-- The defining equation of the cuspidal virtual character, as class functions: it is the
difference of the class functions of the two induced representations. -/
theorem GL2CuspidalVirtualCharacter_def (θ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ) :
    GL2CuspidalVirtualCharacter F E θ ψ =
      ClassFunction.ofFDRep
          (GL2ScalarUnipotentInduction F (θ.comp (Units.map (algebraMap F E : F →* E))) ψ) -
        ClassFunction.ofFDRep (GL2EllipticInduction F E θ) :=
  (rfl)

/-- The defining equation of the cuspidal virtual character, as functions on
$`\operatorname{GL}_2(F)`: it is the difference of the two induced characters. -/
theorem coe_GL2CuspidalVirtualCharacter (θ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ) :
    (GL2CuspidalVirtualCharacter F E θ ψ).val =
      (GL2ScalarUnipotentInduction F (θ.comp (Units.map (algebraMap F E : F →* E))) ψ).character -
        (GL2EllipticInduction F E θ).character := by
  rw [GL2CuspidalVirtualCharacter_def, Submodule.coe_sub]
  exact congrArg₂ (· - ·) (funext (ClassFunction.ofFDRep_apply _))
    (funext (ClassFunction.ofFDRep_apply _))

/-- The defining equation of the cuspidal virtual character, pointwise. -/
theorem GL2CuspidalVirtualCharacter_apply (θ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ) (g : GL (Fin 2) F) :
    (GL2CuspidalVirtualCharacter F E θ ψ).val g =
      (GL2ScalarUnipotentInduction F (θ.comp (Units.map (algebraMap F E : F →* E))) ψ).character g -
        (GL2EllipticInduction F E θ).character g := by
  rw [coe_GL2CuspidalVirtualCharacter, Pi.sub_apply]

/-- *The cuspidal virtual character is a virtual character*, being a difference of two
characters.  This is what makes the classical norm-$`1` test available for it. -/
theorem GL2CuspidalVirtualCharacter_mem_virtualCharacters (θ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ) :
    (GL2CuspidalVirtualCharacter F E θ ψ).val ∈ virtualCharacters ℂ (GL (Fin 2) F) := by
  rw [coe_GL2CuspidalVirtualCharacter]
  exact sub_mem (character_mem_virtualCharacters _) (character_mem_virtualCharacters _)

/-! ### The four values -/

/-- *The cuspidal virtual character at a central element* is $`(q - 1) \theta(a)`: the two induced
characters contribute $`(q^2 - 1) \theta(a)` and $`q (q - 1) \theta(a)`. -/
@[simp]
theorem GL2CuspidalVirtualCharacter_apply_scalar (θ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ) (a : Fˣ) :
    (GL2CuspidalVirtualCharacter F E θ ψ).val
        (Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
      ((Fintype.card F : ℂ) - 1) * θ (Units.map (algebraMap F E : F →* E) a) := by
  rw [GL2CuspidalVirtualCharacter_apply, character_GL2ScalarUnipotentInduction_scalar,
    character_GL2EllipticInduction_scalar, MonoidHom.comp_apply, Nat.card_eq_fintype_card]
  ring

/-- *The cuspidal virtual character vanishes on the split regular semisimple classes*, both
induced characters doing so. -/
@[simp]
theorem GL2CuspidalVirtualCharacter_apply_diagGL (θ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ)
    {t : Fin 2 → Fˣ} (ht : t 0 ≠ t 1) :
    (GL2CuspidalVirtualCharacter F E θ ψ).val (GeneralLinearGroup.diagonal t) = 0 := by
  rw [GL2CuspidalVirtualCharacter_apply, character_GL2ScalarUnipotentInduction_diagGL _ _ ht,
    character_GL2EllipticInduction_diagGL _ _ _ ht, sub_zero]

/-- *The cuspidal virtual character at a nontrivial Jordan block* is $`-\theta(a)`: only the
Gelfand-Graev term contributes, and its value there is $`-\theta(a)` for every nontrivial {lean}`ψ`.
-/
@[simp]
theorem GL2CuspidalVirtualCharacter_apply_jordanGL (θ : Eˣ →* ℂˣ) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (a : Fˣ) {b : F} (hb : b ≠ 0) :
    (GL2CuspidalVirtualCharacter F E θ ψ).val (jordanGL a b) =
      -(θ (Units.map (algebraMap F E : F →* E) a) : ℂ) := by
  rw [GL2CuspidalVirtualCharacter_apply, character_GL2ScalarUnipotentInduction_jordanGL _ _ hψ a hb,
    character_GL2EllipticInduction_jordanGL _ _ _ a hb, sub_zero, MonoidHom.comp_apply]

/-- *The cuspidal virtual character at an elliptic element* is $`-(\theta(u) + \theta(u^q))`: only
the torus term contributes, and it contributes the two torus elements conjugate to the given one. -/
@[simp]
theorem GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom (θ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ)
    {u : Eˣ} (hu : (u : E) ∉ Set.range (algebraMap F E)) :
    (GL2CuspidalVirtualCharacter F E θ ψ).val (GL2NonSplitTorusHom F E u) =
      -((θ u : ℂ) + θ (u ^ Fintype.card F)) := by
  rw [GL2CuspidalVirtualCharacter_apply,
    character_GL2ScalarUnipotentInduction_gl2NonSplitTorusHom _ _ hu,
    character_GL2EllipticInduction_gl2NonSplitTorusHom _ _ _ hu, zero_sub,
    Nat.card_eq_fintype_card]

/-- *The cuspidal virtual character has degree $`q - 1`*, the difference $`(q^2 - 1) - q (q - 1)`
of the two inducing indices.  It is the dimension the cuspidal representation attached to {lean}`θ`
classically has. -/
@[simp]
theorem GL2CuspidalVirtualCharacter_apply_one (θ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ) :
    (GL2CuspidalVirtualCharacter F E θ ψ).val 1 = (Fintype.card F : ℂ) - 1 := by
  have hone : (1 : GL (Fin 2) F) = Matrix.GeneralLinearGroup.scalar (Fin 2) (1 : Fˣ) :=
    (map_one _).symm
  rw [hone, GL2CuspidalVirtualCharacter_apply_scalar]
  simp

/-! ### The two symmetries -/

/-- *The cuspidal virtual character does not depend on the nontrivial additive character* used
to build its Gelfand-Graev term: the four values do not mention {lean}`ψ`. -/
theorem GL2CuspidalVirtualCharacter_eq_of_addChar_ne_one (θ : Eˣ →* ℂˣ) {ψ ψ' : AddChar F ℂ}
    (hψ : ψ ≠ 1) (hψ' : ψ' ≠ 1) :
    GL2CuspidalVirtualCharacter F E θ ψ = GL2CuspidalVirtualCharacter F E θ ψ' := by
  refine ClassFunction.ext_gl2NormalForm E (fun a => ?_) (fun a b hab => ?_)
    (fun a => ?_) (fun x hx => ?_)
  · rw [GL2CuspidalVirtualCharacter_apply_scalar, GL2CuspidalVirtualCharacter_apply_scalar]
  · rw [GL2CuspidalVirtualCharacter_apply_diagGL _ _ (by simpa using hab),
      GL2CuspidalVirtualCharacter_apply_diagGL _ _ (by simpa using hab)]
  · rw [GL2CuspidalVirtualCharacter_apply_jordanGL _ hψ a one_ne_zero,
      GL2CuspidalVirtualCharacter_apply_jordanGL _ hψ' a one_ne_zero]
  · rw [GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom _ _ hx,
      GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom _ _ hx]

/-- *The cuspidal virtual character of $`\theta^q` is that of {lean}`θ`*: the $`q`-power map fixes
$`F^x`, so the central and Jordan values are unchanged, and it is an involution on $`E^x` exchanging
the two elliptic summands. So the construction is constant on the orbits $`\{\theta, \theta^q\}` of
the $`q`-power map; {forward}`TauCeti.eq_or_eq_comp_powMonoidHom_of_GL2CuspidalVirtualCharacter_eq`
is the converse, that distinct orbits give distinct virtual characters. -/
theorem GL2CuspidalVirtualCharacter_comp_powMonoidHom (θ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ) :
    GL2CuspidalVirtualCharacter F E (θ.comp (powMonoidHom (Fintype.card F))) ψ =
      GL2CuspidalVirtualCharacter F E θ ψ := by
  -- the restriction of `θ^q` to `Fˣ` is that of `θ`, so the Gelfand-Graev terms coincide
  have hcomp : (θ.comp (powMonoidHom (Fintype.card F))).comp
      (Units.map (algebraMap F E : F →* E)) = θ.comp (Units.map (algebraMap F E : F →* E)) :=
    MonoidHom.ext fun a => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, powMonoidHom_apply,
        ← Nat.card_eq_fintype_card, FiniteField.units_map_algebraMap_pow_natCard]
  refine ClassFunction.ext_gl2NormalForm E (fun a => ?_) (fun a b hab => ?_)
    (fun a => ?_) (fun x hx => ?_)
  · rw [GL2CuspidalVirtualCharacter_apply, GL2CuspidalVirtualCharacter_apply, hcomp,
      character_GL2EllipticInduction_scalar, character_GL2EllipticInduction_scalar,
      MonoidHom.comp_apply, powMonoidHom_apply, ← Nat.card_eq_fintype_card,
      FiniteField.units_map_algebraMap_pow_natCard]
  · rw [GL2CuspidalVirtualCharacter_apply_diagGL _ _ (by simpa using hab),
      GL2CuspidalVirtualCharacter_apply_diagGL _ _ (by simpa using hab)]
  · rw [GL2CuspidalVirtualCharacter_apply, GL2CuspidalVirtualCharacter_apply, hcomp,
      character_GL2EllipticInduction_jordanGL _ _ _ a one_ne_zero,
      character_GL2EllipticInduction_jordanGL _ _ _ a one_ne_zero]
  · rw [GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom _ _ hx,
      GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom _ _ hx,
      MonoidHom.comp_apply, MonoidHom.comp_apply, powMonoidHom_apply, powMonoidHom_apply,
      ← Nat.card_eq_fintype_card, FiniteField.units_pow_natCard_pow_natCard
        (Algebra.IsQuadraticExtension.finrank_eq_two F E).le x, add_comm]

/-! ### Distinct orbits give distinct virtual characters -/

/-- *The cuspidal virtual character determines the function $`u \mapsto \theta(u) + \theta(u^q)` on
all of $`E^x`.* Outside {lean}`F` this is the negative of one of the four values, read off the
elliptic classes. On a unit coming from $`F^x` the $`q`-power map is the identity, so both sides are
twice a single value, and the central value $`(q - 1) \theta(a)` supplies that value once $`q > 1`.
Neither reading uses the additive character, so the two may differ. -/
theorem apply_add_apply_pow_card_eq_of_GL2CuspidalVirtualCharacter_eq {θ θ' : Eˣ →* ℂˣ}
    {ψ ψ' : AddChar F ℂ}
    (h : GL2CuspidalVirtualCharacter F E θ ψ = GL2CuspidalVirtualCharacter F E θ' ψ')
    (u : Eˣ) :
    (θ u : ℂ) + θ (u ^ Fintype.card F) = (θ' u : ℂ) + θ' (u ^ Fintype.card F) := by
  by_cases hu : (u : E) ∈ Set.range (algebraMap F E)
  · obtain ⟨a, rfl⟩ := (mem_range_iff_exists_units_map_eq (algebraMap F E) u).mp hu
    have hfix : Units.map (algebraMap F E : F →* E) a ^ Fintype.card F =
        Units.map (algebraMap F E : F →* E) a := by
      rw [← Nat.card_eq_fintype_card]
      exact FiniteField.units_map_algebraMap_pow_natCard a
    have hcard : (1 : ℕ) < Fintype.card F := Fintype.one_lt_card
    have hq : ((Fintype.card F : ℂ) - 1) ≠ 0 :=
      sub_ne_zero.mpr (by rw [Ne, Nat.cast_eq_one]; exact hcard.ne')
    have hval := congrArg (fun f : ClassFunction ℂ (GL (Fin 2) F) =>
      f.val (Matrix.GeneralLinearGroup.scalar (Fin 2) a)) h
    simp only [GL2CuspidalVirtualCharacter_apply_scalar] at hval
    rw [hfix, mul_left_cancel₀ hq hval]
  · have hval := congrArg (fun f : ClassFunction ℂ (GL (Fin 2) F) =>
      f.val (GL2NonSplitTorusHom F E u)) h
    simp only [GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom _ _ hu] at hval
    exact neg_injective hval

/-- *Distinct orbits give distinct cuspidal virtual characters.* The construction determines
$`\theta + \theta^q` as a function on $`E^x`, and a sum of two characters of $`E^x` with values in
$`\mathbb{C}` determines the unordered pair of its summands, by Dedekind independence
({name}`MonoidHom.eq_and_eq_or_eq_and_eq_of_add_eq_add`). So {lean}`θ'` lies in the orbit
$`\{\theta, \theta^q\}`, which with {name}`TauCeti.GL2CuspidalVirtualCharacter_comp_powMonoidHom`
makes the orbit the exact fibre of the construction. -/
theorem eq_or_eq_comp_powMonoidHom_of_GL2CuspidalVirtualCharacter_eq {θ θ' : Eˣ →* ℂˣ}
    {ψ ψ' : AddChar F ℂ}
    (h : GL2CuspidalVirtualCharacter F E θ ψ = GL2CuspidalVirtualCharacter F E θ' ψ') :
    θ' = θ ∨ θ' = θ.comp (powMonoidHom (Fintype.card F)) := by
  rcases MonoidHom.eq_and_eq_or_eq_and_eq_of_add_eq_add
      (a := (Units.coeHom ℂ).comp θ)
      (b := (Units.coeHom ℂ).comp (θ.comp (powMonoidHom (Fintype.card F))))
      (c := (Units.coeHom ℂ).comp θ')
      (d := (Units.coeHom ℂ).comp (θ'.comp (powMonoidHom (Fintype.card F))))
      (by norm_num) (apply_add_apply_pow_card_eq_of_GL2CuspidalVirtualCharacter_eq h) with
    ⟨hac, -⟩ | ⟨had, -⟩
  · exact Or.inl ((MonoidHom.cancel_left Units.coeHom_injective).mp hac).symm
  · have hθ : θ = θ'.comp (powMonoidHom (Fintype.card F)) :=
      (MonoidHom.cancel_left Units.coeHom_injective).mp had
    refine Or.inr ?_
    rw [hθ, ← Nat.card_eq_fintype_card, MonoidHom.comp_assoc,
      FiniteField.units_powMonoidHom_comp_powMonoidHom
        (Algebra.IsQuadraticExtension.finrank_eq_two F E).le, MonoidHom.comp_id]

/-- *The orbit $`\{\theta, \theta^q\}` is the exact fibre of the cuspidal virtual character*: two
cuspidal virtual characters built from nontrivial additive characters agree exactly when their
inducing characters of $`E^x` lie in the same orbit. It is this indexing that the construction of
the discrete series rests on: for $`\theta^q \ne \theta` these virtual characters are irreducible
characters
({name (scope := "TauCeti.RepresentationTheory.CharacterTable.GL2.Cuspidal.Irreducible")}`TauCeti.GL2CuspidalVirtualCharacter_mem_irreducibleCharacters`).
-/
@[simp]
theorem GL2CuspidalVirtualCharacter_eq_iff (θ θ' : Eˣ →* ℂˣ) {ψ ψ' : AddChar F ℂ}
    (hψ : ψ ≠ 1) (hψ' : ψ' ≠ 1) :
    GL2CuspidalVirtualCharacter F E θ ψ = GL2CuspidalVirtualCharacter F E θ' ψ' ↔
      θ' = θ ∨ θ' = θ.comp (powMonoidHom (Fintype.card F)) := by
  refine ⟨eq_or_eq_comp_powMonoidHom_of_GL2CuspidalVirtualCharacter_eq, ?_⟩
  rintro (rfl | rfl)
  · exact GL2CuspidalVirtualCharacter_eq_of_addChar_ne_one _ hψ hψ'
  · rw [GL2CuspidalVirtualCharacter_comp_powMonoidHom]
    exact GL2CuspidalVirtualCharacter_eq_of_addChar_ne_one _ hψ hψ'

/-- Two parameters give the same virtual character for one additive character exactly when they do
for any other: the fibres of $`\theta \mapsto \chi_{\theta}` are the orbits $`\{\theta, \theta^q\}`
whatever {lean}`ψ` is. -/
theorem coe_GL2CuspidalVirtualCharacter_eq_coe_iff_of_addChar (θ θ' : Eˣ →* ℂˣ)
    (ψ ψ' : AddChar F ℂ) :
    (GL2CuspidalVirtualCharacter F E θ ψ).val = (GL2CuspidalVirtualCharacter F E θ' ψ).val ↔
      (GL2CuspidalVirtualCharacter F E θ ψ').val = (GL2CuspidalVirtualCharacter F E θ' ψ').val := by
  have key : ∀ ψ ψ' : AddChar F ℂ,
      (GL2CuspidalVirtualCharacter F E θ ψ).val = (GL2CuspidalVirtualCharacter F E θ' ψ).val →
        (GL2CuspidalVirtualCharacter F E θ ψ').val = (GL2CuspidalVirtualCharacter F E θ' ψ').val
            := by
    intro ψ ψ' h
    rcases eq_or_eq_comp_powMonoidHom_of_GL2CuspidalVirtualCharacter_eq (Subtype.ext h) with
      rfl | rfl
    · rfl
    · rw [GL2CuspidalVirtualCharacter_comp_powMonoidHom]
  exact ⟨key ψ ψ', key ψ' ψ⟩

end TauCeti
