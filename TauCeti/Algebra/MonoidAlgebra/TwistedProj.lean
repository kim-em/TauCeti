/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Algebra.MonoidAlgebra.CharEval.Basic
public import TauCeti.GroupTheory.Complement.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted component projections of group algebras across complements

Let $`O` be a commutative semiring (or commutative ring, where subtraction is not needed), $`G` a
commutative group, and $`P, H \le G` complementary subgroups ({name}`Subgroup.IsComplement'` for P
and H, e.g. $`G = P \times H`). Given a character $`\chi`, a monoid homomorphism from $`H` to
$`O^\times`, sending $`(p : G) \cdot (h : G) \mapsto \chi(h) \cdot p` defines a surjective
$`O`-algebra homomorphism {forward}`MonoidAlgebra.componentProj` (applied to hPH and χ) from
$`O[G]` to $`O[P]`, splitting the inclusion of $`O[P]` into $`O[G]` (an $`O`-algebra
homomorphism), and acting on $`O[H]` via character evaluation {name}`MonoidHom.charEval` of χ.

## Main definitions

* {forward}`MonoidAlgebra.componentProj`: the $`\chi`-twisted projection from $`O[G]` to $`O[P]` (an
  $`O`-algebra homomorphism) sending $`p \cdot h \mapsto \chi(h)\, p`.

## Main results

* {forward}`MonoidAlgebra.componentProj_single`, {forward}`MonoidAlgebra.componentProj_single_mul`,
  {forward}`MonoidAlgebra.componentProj_comp_mapDomainAlgHom_left`,
  {forward}`MonoidAlgebra.componentProj_comp_mapDomainAlgHom_right`, and
  {forward}`MonoidAlgebra.componentProj_surjective`: evaluation on basis elements, splitting on
  $`O[P]`, evaluation on $`O[H]`, and surjectivity.
* {forward}`MonoidAlgebra.charEval_comp_componentProj` and
  {forward}`MonoidAlgebra.charEval_componentProj`: evaluating {forward}`MonoidAlgebra.componentProj`
  applied to hPH and χ at $`\varphi`, a monoid homomorphism from $`P` to $`O^\times`, agrees with
  evaluating at {name}`Subgroup.IsComplement'.extendChar` applied to hPH, φ and χ.

## References

* S. Dasgupta, M. Kakde, _On the Brumer–Stark conjecture_, Ann. of Math. (2) 197 (2023), §2.2.
-/

public section

namespace MonoidAlgebra

section CommSemiring

variable {O G : Type*} [CommSemiring O] [CommGroup G] {P H : Subgroup G}

/-- *The {lean}`χ`-twisted component projection {lean}`O[G] →ₐ[O] O[P]`* across complementary
subgroups {lean}`P.IsComplement' H`: the {lean}`O`-algebra homomorphism sending
$`(p : G) \cdot (h : G)` to $`\chi(h) \cdot p` for $`p \in P` and $`h \in H` (Dasgupta–Kakde, §2.2).
-/
noncomputable def componentProj (hPH : P.IsComplement' H) (χ : H →* Oˣ) :
    MonoidAlgebra O G →ₐ[O] MonoidAlgebra O P :=
  lift O (MonoidAlgebra O P) G
    (hPH.extendChar (MonoidAlgebra.of O P)
      (((algebraMap O (MonoidAlgebra O P)).toMonoidHom.comp (Units.coeHom O)).comp χ))

/-- {name}`componentProj` evaluates at {lean}`single g a` via the coordinates of
{lean}`hPH.prodMulEquiv.symm g`. -/
theorem componentProj_single (hPH : P.IsComplement' H) (χ : H →* Oˣ) (g : G) (a : O) :
    componentProj hPH χ (single g a) =
      single (hPH.prodMulEquiv.symm g).1 (a * (χ (hPH.prodMulEquiv.symm g).2 : O)) := by
  simp [componentProj, Subgroup.IsComplement'.extendChar_apply, of_apply, smul_single]

/-- {name}`componentProj` sends {lean}`single ((p : G) * (h : G)) a` to
{lean}`single p (a * (χ h : O))` for $`p \in P` and $`h \in H`. -/
@[simp]
theorem componentProj_single_mul (hPH : P.IsComplement' H) (χ : H →* Oˣ)
    (p : P) (h : H) (a : O) :
    componentProj hPH χ (single ((p : G) * (h : G)) a) = single p (a * (χ h : O)) := by
  simp [componentProj, Subgroup.IsComplement'.extendChar_mul, of_apply, smul_single]

/-- {name}`componentProj` sends {lean}`single (p : G) a` for $`p : P` to {lean}`single p a`. -/
@[simp]
theorem componentProj_single_left (hPH : P.IsComplement' H) (χ : H →* Oˣ) (p : P) (a : O) :
    componentProj hPH χ (single (p : G) a) = single p a := by
  simpa using componentProj_single_mul hPH χ p 1 a

/-- {name}`componentProj` sends {lean}`single (h : G) a` for $`h : H` to
{lean}`(single 1 (a * (χ h : O)) : MonoidAlgebra O P)`. -/
@[simp]
theorem componentProj_single_right (hPH : P.IsComplement' H) (χ : H →* Oˣ) (h : H) (a : O) :
    componentProj hPH χ (single (h : G) a) = single 1 (a * (χ h : O)) := by
  simpa using componentProj_single_mul hPH χ 1 h a

/-- {name}`componentProj` is a left inverse to the canonical inclusion {lean}`O[P] →ₐ[O] O[G]`. -/
@[simp]
theorem componentProj_comp_mapDomainAlgHom_left (hPH : P.IsComplement' H) (χ : H →* Oˣ) :
    (componentProj hPH χ).comp (mapDomainAlgHom O O P.subtype) =
      AlgHom.id O (MonoidAlgebra O P) := by
  apply MonoidAlgebra.algHom_ext
  · intro p
    simp
  · ext

/-- Applying {name}`componentProj` to an element pushed forward from $`O[P]` recovers it. -/
theorem componentProj_mapDomainAlgHom_left (hPH : P.IsComplement' H) (χ : H →* Oˣ)
    (y : MonoidAlgebra O P) :
    componentProj hPH χ (mapDomainAlgHom O O P.subtype y) = y :=
  DFunLike.congr_fun (componentProj_comp_mapDomainAlgHom_left hPH χ) y

/-- {name}`componentProj` is surjective, with right inverse {lean}`mapDomainAlgHom O O P.subtype`.
-/
theorem componentProj_surjective (hPH : P.IsComplement' H) (χ : H →* Oˣ) :
    Function.Surjective (componentProj hPH χ) :=
  Function.RightInverse.surjective (componentProj_mapDomainAlgHom_left hPH χ)

/-- On $`O[H] \subseteq O[G]`, {lean}`componentProj hPH χ` acts as scalar evaluation
{lean}`χ.charEval` composed with the structure map {lean}`O →ₐ[O] O[P]`. -/
@[simp]
theorem componentProj_comp_mapDomainAlgHom_right (hPH : P.IsComplement' H) (χ : H →* Oˣ) :
    (componentProj hPH χ).comp (mapDomainAlgHom O O H.subtype) =
      (Algebra.ofId O (MonoidAlgebra O P)).comp χ.charEval := by
  apply MonoidAlgebra.algHom_ext
  · intro h
    simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, smul_single]
  · ext

/-- On $`O[H] \subseteq O[G]`, {lean}`componentProj hPH χ` acts as scalar evaluation
{lean}`χ.charEval` followed by {lean}`algebraMap O O[P]`. -/
theorem componentProj_mapDomainAlgHom_right (hPH : P.IsComplement' H) (χ : H →* Oˣ)
    (y : MonoidAlgebra O H) :
    componentProj hPH χ (mapDomainAlgHom O O H.subtype y) =
      algebraMap O (MonoidAlgebra O P) (χ.charEval y) :=
  DFunLike.congr_fun (componentProj_comp_mapDomainAlgHom_right hPH χ) y

/-- Composing character evaluation at {lean}`φ : P →* Oˣ` with {lean}`componentProj hPH χ` gives
character evaluation at the extended character {lean}`hPH.extendChar φ χ : G →* Oˣ`. -/
@[simp]
theorem charEval_comp_componentProj (hPH : P.IsComplement' H) (φ : P →* Oˣ) (χ : H →* Oˣ) :
    φ.charEval.comp (componentProj hPH χ) = (hPH.extendChar φ χ).charEval := by
  apply MonoidAlgebra.algHom_ext
  · intro g
    obtain ⟨⟨p, h⟩, rfl⟩ := hPH.prodMulEquiv.surjective g
    rw [Subgroup.IsComplement'.prodMulEquiv_apply]
    simp [mul_comm (χ h : O)]
  · ext

/-- Evaluating {lean}`componentProj hPH χ x` at a character {lean}`φ : P →* Oˣ` agrees with
evaluating {lean}`x` at the extended character {lean}`hPH.extendChar φ χ : G →* Oˣ`. -/
@[simp]
theorem charEval_componentProj (hPH : P.IsComplement' H) (φ : P →* Oˣ) (χ : H →* Oˣ)
    (x : MonoidAlgebra O G) :
    φ.charEval (componentProj hPH χ x) = (hPH.extendChar φ χ).charEval x :=
  DFunLike.congr_fun (charEval_comp_componentProj hPH φ χ) x

end CommSemiring

end MonoidAlgebra
