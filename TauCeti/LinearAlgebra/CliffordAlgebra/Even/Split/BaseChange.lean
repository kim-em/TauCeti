/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.BaseChange
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Even
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of the even Clifford algebra of the standard split form

Let $`R \to S` be an algebra and $`q` = {forward_lean}`TauCeti.splitEvenForm R n` the standard split
quadratic form $`(f, x) \mapsto f x` on $`(R^n)^* \times R^n`. The base change
{name}`TauCeti.splitEvenSpaceBaseChange` of the split space carries $`q` to its image in $`S`, so
{name}`TauCeti.evenBaseChange` gives an $`R`-algebra map
$`\iota m_1 \iota m_2 \mapsto \iota {m_1}_S \iota {m_2}_S` between the even Clifford algebras of
$`q` and of {name}`TauCeti.splitEvenForm` $`S` $`n`. No hypothesis on $`2` is needed, unlike for
Mathlib's
{name (scope := "Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange")}`CliffordAlgebra.ofBaseChange`.

## Main definitions

* {forward}`TauCeti.splitEvenEvenBaseChange`: the base change map
  {forward_lean (ns := TauCeti)}`CliffordAlgebra.even (splitEvenForm R n) →ₐ[R] CliffordAlgebra.even (splitEvenForm S n)`.

## Main results

* {forward}`TauCeti.splitEvenEvenBaseChange_ι`: the base change map sends $`\iota m_1 \iota m_2` to
  $`\iota {m_1}_S \iota {m_2}_S`.
-/

public section

namespace TauCeti

open _root_.CliffordAlgebra

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)

/-- The base change map
{lean}`CliffordAlgebra.even (splitEvenForm R n) → CliffordAlgebra.even (splitEvenForm S n)` along an
algebra $`R \to S`, sending $`\iota m_1 \iota m_2` to $`\iota {m_1}_S \iota {m_2}_S`: the instance
of {name}`evenBaseChange` at {name}`splitEvenSpaceBaseChange`. -/
noncomputable def splitEvenEvenBaseChange :
    even (splitEvenForm R n) →ₐ[R] even (splitEvenForm S n) :=
  evenBaseChange (splitEvenSpaceBaseChange R S n) (splitEvenForm_splitEvenSpaceBaseChange R S n)

/-- The base change map sends $`\iota m_1 \iota m_2` to $`\iota {m_1}_S \iota {m_2}_S`. -/
@[simp]
theorem splitEvenEvenBaseChange_ι (m₁ m₂ : SplitEvenSpace R n) :
    splitEvenEvenBaseChange R S n ((even.ι _).bilin m₁ m₂) =
      (even.ι _).bilin (splitEvenSpaceBaseChange R S n m₁)
        (splitEvenSpaceBaseChange R S n m₂) :=
  evenBaseChange_ι _ _ m₁ m₂

end TauCeti
