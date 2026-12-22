/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of the endomorphism ring of an abelian variety

Extending the base field along $`K \to L` sends an endomorphism of an abelian variety $`A` over $`K`
to an endomorphism of the base change of $`A` to $`L`. This assignment is a ring homomorphism
{forward}`TauCeti.AlgebraicGeometry.AbelianVariety.End.baseChange` from $`\operatorname{End}(A)` to
the endomorphisms of {name}`TauCeti.AlgebraicGeometry.AbelianVariety.baseChange` of $`A` to $`L`: it
is additive because base change respects the pointwise group law on homomorphisms
({name (full := TauCeti.AlgebraicGeometry.AbelianVariety.Hom.baseChangeMonoidHom)}`AbelianVariety.Hom.baseChangeMonoidHom`),
and multiplicative because it is functorial
({name (full := TauCeti.AlgebraicGeometry.AbelianVariety.Hom.baseChange_comp)}`AbelianVariety.Hom.baseChange_comp`).

* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.End.baseChange)}`AbelianVariety.End.baseChange`:
  the ring homomorphism, with
  {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.End.toHom_baseChange)}`AbelianVariety.End.toHom_baseChange`
  translating it back into base change of morphisms;
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.End.baseChange_congr)}`AbelianVariety.End.baseChange_congr`:
  base change commutes with the identification of endomorphism rings along an isomorphism of abelian
  varieties;
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.baseChange_mulBy)}`AbelianVariety.baseChange_mulBy`:
  multiplication by $`n` base changes to multiplication by $`n`.

The last statement is the concrete check that the ring homomorphism is the expected one: $`[n]` is
the image of the integer $`n` in the endomorphism ring, and a ring homomorphism preserves integers,
so $`[n]` is intrinsic to the abelian variety and does not depend on the base field. This is what
allows a statement about $`[n]` being an isogeny to be checked after base change to an algebraic
closure; that statement is not formalized here.

No external mathematics is vendored. The ring structure is Mathlib's, transported along the
already-established base-change functoriality of abelian-variety homomorphisms.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

namespace AbelianVariety

open scoped Hom

variable {K : Type u} [Field K]

noncomputable section

namespace End

variable (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]

/-- Extension of the base field along $`K \to L`, as a ring homomorphism between endomorphism rings.

Addition in an endomorphism ring is the pointwise group law of the abelian variety and
multiplication is composition, so additivity is {name}`AbelianVariety.Hom.baseChange_mul` and
multiplicativity is {name}`AbelianVariety.Hom.baseChange_comp` (composition being taken in the
reversed order in which {name}`AbelianVariety.End` multiplies).

The action is characterized by {forward}`AbelianVariety.End.toHom_baseChange` and
{forward}`AbelianVariety.End.baseChange_ofHom`, so the implementation is not exposed. -/
def baseChange : End A →+* End (A.baseChange L) where
  toFun x := ofHom (Hom.baseChange (toHom x) L)
  map_one' := by
    apply toHom_injective
    simp only [toHom_ofHom, toHom_one, Hom.baseChange_id]
  map_mul' x y := by
    apply toHom_injective
    simp only [toHom_ofHom, toHom_mul, Hom.baseChange_comp]
  map_zero' := by
    apply toHom_injective
    simp only [toHom_ofHom, toHom_zero, Hom.baseChange_one]
  map_add' x y := by
    apply toHom_injective
    simp only [toHom_ofHom, toHom_add, Hom.baseChange_mul]

variable {A L}

/-- The endomorphism denoted by a base-changed element of the endomorphism ring is the base change
of the endomorphism denoted by that element. -/
@[simp]
lemma toHom_baseChange (x : End A) :
    toHom (baseChange A L x) = Hom.baseChange (toHom x) L :=
  toHom_ofHom _

/-- Base change of an endomorphism, read back in the endomorphism ring. -/
@[simp]
lemma baseChange_ofHom (f : A ⟶ A) :
    baseChange A L (ofHom f) = ofHom (Hom.baseChange f L) := by
  apply toHom_injective
  simp only [toHom_baseChange, toHom_ofHom]

variable {B : AbelianVariety K}

/-- Base change commutes with conjugation by an isomorphism of abelian varieties: conjugating and
then extending the base field is the same as extending the base field and conjugating by the
base-changed isomorphism, {name}`CategoryTheory.Functor.mapIso` for
{name}`AbelianVariety.baseChangeFunctor`.

{name}`Functor.mapIso` produces an isomorphism
{lean}`(baseChangeFunctor L).obj A ≅ (baseChangeFunctor L).obj B` and
{name}`AbelianVariety.baseChangeFunctor_obj` identifies its endpoints with the base changes, so the
conjugating isomorphism is the composite of the three; writing it that way keeps the statement
type-correct without unfolding the functor. -/
@[simp]
lemma baseChange_congr (e : A ≅ B) (L : Type u) [Field L] [Algebra K L] (x : End A) :
    baseChange B L (congr e x) =
      congr (eqToIso (baseChangeFunctor_obj L A).symm ≪≫ (baseChangeFunctor L).mapIso e ≪≫
        eqToIso (baseChangeFunctor_obj L B)) (baseChange A L x) := by
  apply toHom_injective
  -- Both sides unfold to a conjugate of `Hom.baseChange (toHom x) L`, the transport isomorphisms
  -- of `baseChangeFunctor_obj` cancelling because they are equalities of the same object.
  simp

end End

/-! ## Multiplication by $`n` -/

variable (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]

/-- Multiplication by {lean}`n` is compatible with extension of the base field. -/
@[simp]
lemma baseChange_mulBy (n : ℤ) :
    Hom.baseChange (mulBy A n) L = mulBy (A.baseChange L) n := by
  -- `[n]` is the `n`-th power of the identity for the pointwise group law, and base change
  -- preserves that law and the identity.
  rw [mulBy_eq_zpow, mulBy_eq_zpow, Hom.baseChange_zpow, Hom.baseChange_id]

end

end AbelianVariety

end AlgebraicGeometry

end TauCeti
