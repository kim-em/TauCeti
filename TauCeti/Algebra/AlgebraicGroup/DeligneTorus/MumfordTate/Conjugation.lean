/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mumford–Tate group under automorphisms and change of basis

Let $`h : S \to G_{\mathbb{R}}` be a homomorphism from the Deligne torus to the real extension of an
affine group $`G` over $`\mathbb{Q}` with coordinate Hopf algebra $`H`. Twisting $`h` by an
automorphism of $`G` defined over $`\mathbb{Q}` moves its Mumford–Tate group by that automorphism.
For an inner automorphism, conjugation by a rational point $`g` of $`G`, the Mumford–Tate group of
the conjugate homomorphism $`g h g^{-1}` (that is, $`s \mapsto g h(s) g^{-1}`) is the conjugate
subgroup $`g \operatorname{MT}(h) g^{-1}`. In coordinates, twisting $`h` means precomposing it with
the real extension of a Hopf automorphism of $`H`, and the Mumford–Tate ideal moves by the inverse
image under that automorphism.

For $`G = \operatorname{GL}_d`, twisting $`h` by the coordinate automorphism of conjugation by an
invertible rational matrix $`P` conjugates its Mumford–Tate group by the rational point $`P`. This
is the coordinate input for showing that the Mumford–Tate group of a rational Hodge structure,
computed in a basis, is well defined up to conjugation.

## Main declarations

* {forward}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_innerConjugationIso`: twisting $`h` by
  conjugation by a rational point conjugates its Mumford–Tate group by that point.
* {forward}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_conjCoordinateIso`: for
  $`G = \operatorname{GL}_d`, twisting $`h` by conjugation by an invertible rational matrix $`P`
  conjugates the Mumford–Tate group by $`P`.

## References

* J. S. Milne, _Introduction to Shimura varieties_, §2, p. 31 (the aside after Definition 2.16).
* J. S. Milne, _Algebraic Groups_ (2017), §§3.5 and 10.20.
-/

public section

open CategoryTheory _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat

namespace TauCeti.DeligneTorus

variable {H : _root_.CommHopfAlgCat.{0} ℚ}

/-- *Conjugating {lean}`h` by a rational point conjugates its Mumford–Tate group.* Twisting
{lean}`h` by the coordinate automorphism of conjugation by a rational point {lean}`g` of $`G`
replaces its Mumford–Tate ideal by the conjugate ideal, which cuts out the conjugate subgroup. -/
theorem mumfordTateHopfIdeal_innerConjugationIso
    (g : HopfAlgebra.points (R := ℚ) (H := H) (CommAlgCat.of ℚ ℚ))
    (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    mumfordTateHopfIdeal (baseChangeMap (K := ℝ) (H.innerConjugationIso g).hom ≫ h) =
      (mumfordTateHopfIdeal h).conjugate g := by
  rw [← comapOfSurjective_mumfordTateHopfIdeal]
  ext x
  rw [HopfIdeal.mem_conjugate, HopfIdeal.mem_comapOfSurjective,
    ← innerConjugationIso_hom_toAlgHom, BialgHom.coe_toAlgHom]

/-- *Conjugating by a rational matrix conjugates the Mumford–Tate group.* For
$`G = \operatorname{GL}_d`, twisting $`h : S \to \operatorname{GL}_{d,\mathbb{R}}` by the coordinate
automorphism of conjugation by an invertible rational matrix {lean}`P` replaces its Mumford–Tate
ideal by its conjugate by the rational point {lean}`P`. This is the coordinate input for the
change-of-basis behaviour of Mumford–Tate groups. -/
theorem mumfordTateHopfIdeal_conjCoordinateIso {d : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin d) ℚ)
    (h : baseChange (K := ℝ) (GeneralLinear.coordinateHopfAlgebra ℚ d) ⟶
      _root_.CommHopfAlgCat.of ℝ S) :
    mumfordTateHopfIdeal (baseChangeMap (K := ℝ) (GeneralLinear.conjCoordinateIso P).hom ≫ h) =
      (mumfordTateHopfIdeal h).conjugate
        ((GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℚ) d).symm P) := by
  rw [GeneralLinear.conjCoordinateIso_eq_innerConjugationIso]
  exact mumfordTateHopfIdeal_innerConjugationIso _ h

end TauCeti.DeligneTorus
