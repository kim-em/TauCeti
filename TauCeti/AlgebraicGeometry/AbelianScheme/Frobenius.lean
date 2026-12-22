/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
public import TauCeti.FieldTheory.Finite.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius of abelian schemes over finite fields

We lift the group-scheme endomorphism {name}`AlgebraicGeometry.Scheme.qPowerFrobeniusGrpHom` to
{forward (full := TauCeti.AlgebraicGeometry.AbelianScheme.frobenius)}`AbelianScheme.frobenius`. Its
underlying scheme morphism is given by
{forward (full := TauCeti.AlgebraicGeometry.AbelianScheme.frobenius_toOverHom_left)}`AbelianScheme.frobenius_toOverHom_left`,
and
{forward (full := TauCeti.AlgebraicGeometry.AbelianScheme.frobenius_naturality)}`AbelianScheme.frobenius_naturality`
shows it commutes with homomorphisms.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {k : Type*} [Field k] [Finite k] (A B : AbelianScheme (Spec (CommRingCat.of k)))

local instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

/-- The {lean}`Nat.card k`-power Frobenius endomorphism of an abelian scheme over a finite field
{lean}`k`. -/
noncomputable def frobenius : A ⟶ A :=
  InducedCategory.homMk
    (Scheme.qPowerFrobeniusGrpHom k _ (FiniteField.natCard_eq_ringChar_pow_log k) (Grp.mk A.toOver))

/-- The image of {name}`frobenius` under {name}`toGrpFunctor` is the group-scheme Frobenius. -/
@[simp]
lemma toGrpFunctor_map_frobenius :
    toGrpFunctor.map A.frobenius =
      Scheme.qPowerFrobeniusGrpHom k _ (FiniteField.natCard_eq_ringChar_pow_log k)
        (Grp.mk A.toOver) := by
  rfl

/-- The scheme morphism underlying {name}`frobenius` is the {lean}`Nat.card k`-power Frobenius. -/
@[simp]
lemma frobenius_toOverHom_left :
    (toOverHom A.frobenius).left =
      Scheme.qPowerFrobenius k A.toOver.hom _ (FiniteField.natCard_eq_ringChar_pow_log k) := by
  rw [← toGrpFunctor_map_hom_hom, toGrpFunctor_map_frobenius,
    Scheme.qPowerFrobeniusGrpHom_hom_hom,
    Scheme.qPowerFrobeniusOver_left]

variable {A B}

/-- Every homomorphism of abelian schemes over a finite field commutes with their
{lean}`Nat.card k`-power Frobenius endomorphisms. -/
@[reassoc]
lemma frobenius_naturality (f : A ⟶ B) : A.frobenius ≫ f = f ≫ B.frobenius :=
  InducedCategory.hom_ext
    (Scheme.qPowerFrobeniusGrpHom_naturality k _ (FiniteField.natCard_eq_ringChar_pow_log k) f.hom)

end TauCeti.AlgebraicGeometry.AbelianScheme
