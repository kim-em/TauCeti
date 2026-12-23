/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.AlgebraicGeometry.FiniteEtale.Basic
public import TauCeti.RingTheory.Etale.Limits
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite colimits of finite étale schemes over an affine base

Finite étale schemes over an affine scheme $`\operatorname{Spec} R` have all finite colimits. In
particular they have quotients by finite groups, the half of Lenstra's axiom (G2) for a Galois
category that {module -checked}`TauCeti.AlgebraicGeometry.FiniteEtale.Limits` leaves open, here over
an affine base.

Finite étale schemes over $`\operatorname{Spec} R` are anti-equivalent to finite étale $`R`-algebras
({name}`TauCeti.FiniteEtaleScheme.finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme`), and finite étale
$`R`-algebras are closed under finite products and equalizers in commutative $`R`-algebras
({module}`TauCeti.RingTheory.Etale.Limits`). Finite colimits of finite étale
$`\operatorname{Spec} R`-schemes are therefore computed on coordinate algebras: the global-sections
functor {forward_lean}`AlgebraicGeometry.algΓ R` sends them to the corresponding finite limits of
commutative $`R`-algebras. For instance, the coequalizer of two morphisms
$`\operatorname{Spec} B \rightrightarrows \operatorname{Spec} A` has coordinate algebra the
equalizer of the corresponding algebra maps $`A \rightrightarrows B`, and the quotient of
$`\operatorname{Spec} A` by a finite group acting on it has coordinate algebra the limit of the
action diagram, the subalgebra of invariants.

## Main results

* {name}`CategoryTheory.Limits.HasFiniteColimits` for
  $`\operatorname{FiniteEtaleScheme}(\operatorname{Spec} R)`: finite étale schemes over an affine
  base have finite colimits.
* {forward_lean (ns := TauCeti)}`CategoryTheory.Limits.PreservesFiniteColimits
  (CategoryTheory.Functor.comp (finiteEtaleSchemeProperty (AlgebraicGeometry.Spec R)).ι
    (AlgebraicGeometry.algΓ R))`: global sections send these finite colimits to finite limits of
  coordinate algebras.
* {forward_lean (ns := TauCeti)}`CategoryTheory.Limits.HasColimitsOfShape
  (CategoryTheory.SingleObj (M : MonCat)) (FiniteEtaleScheme (AlgebraicGeometry.Spec R))` for a
  finite monoid $`M` in any universe: quotients of finite étale schemes over an affine base by
  finite monoid actions, in particular by finite group actions.
* {forward_lean (ns := TauCeti)}`CategoryTheory.Limits.PreservesColimitsOfShape
  (CategoryTheory.SingleObj (M : MonCat))
  (CategoryTheory.Functor.comp (finiteEtaleSchemeProperty (AlgebraicGeometry.Spec R)).ι
    (AlgebraicGeometry.algΓ R))`: global sections send these quotients to the invariants of the
  coordinate algebra.

## References

* H. W. Lenstra, _Galois theory for schemes_, Definition 3.1 and Section 5.
* The Stacks Project, Section 58.5 (tag 0BL8), _Finite étale covers of schemes_.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti

namespace FiniteEtaleScheme

variable (R : CommRingCat.{u})

/-- *Finite étale schemes over an affine base have finite colimits.* They are the opposites of
the finite limits of finite étale algebras. -/
instance : HasFiniteColimits (FiniteEtaleScheme (Spec R)) :=
  ⟨fun _ _ _ ↦ Adjunction.hasColimitsOfShape_of_equivalence
    (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme R).inverse⟩

/-- *Finite colimits of finite étale schemes over {lean}`Spec R` are computed on coordinate
algebras.* The global-sections functor {lean}`algΓ R` sends a finite colimit of finite étale
{lean}`Spec R`-schemes to the finite limit of their coordinate algebras in commutative
{lean}`R`-algebras. -/
instance : PreservesFiniteColimits ((finiteEtaleSchemeProperty (Spec R)).ι ⋙ algΓ R) :=
  have := preservesFiniteColimits_op (CommAlgCat.finiteEtale.{u} R).ι
  preservesFiniteColimits_of_natIso
    (finiteEtaleCommAlgCatOpEquivFiniteEtaleSchemeInverseCompInclusionIso R)

/-- *Finite étale schemes over an affine base have quotients by finite monoids*, in any
universe. For a finite group this is the quotient required by Lenstra's axiom (G2) for a Galois
category. -/
instance {M : Type*} [Monoid M] [Finite M] :
    HasColimitsOfShape (SingleObj M) (FiniteEtaleScheme (Spec R)) := by
  -- `SingleObj M` is a finite category only for `M : Type`, so transfer to `Fin n`.
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin M
  let := e.symm.monoid
  exact hasColimitsOfShape_of_equivalence e.symm.mulEquiv.toSingleObjEquiv

/-- *Quotients by finite monoids are computed on coordinate algebras.* The global-sections functor
{lean}`algΓ R` sends the quotient of a finite étale {lean}`Spec R`-scheme by a finite monoid action
to the limit of the action on its coordinate algebra, the subalgebra of invariants. -/
instance {M : Type*} [Monoid M] [Finite M] :
    PreservesColimitsOfShape (SingleObj M) ((finiteEtaleSchemeProperty (Spec R)).ι ⋙ algΓ R) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin M
  let := e.symm.monoid
  exact preservesColimitsOfShape_of_equiv e.symm.mulEquiv.toSingleObjEquiv _

end FiniteEtaleScheme

end TauCeti
