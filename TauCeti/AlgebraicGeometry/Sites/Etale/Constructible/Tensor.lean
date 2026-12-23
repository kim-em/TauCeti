/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible
public import TauCeti.AlgebraicGeometry.Sites.Etale.Monoidal.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor products of constructible étale sheaves

Let $`X` be a scheme and $`\Lambda` a commutative ring. This file shows that constructible étale
sheaves of $`\Lambda`-modules on $`X` are closed under tensor products and contain the unit, the
constant sheaf $`\Lambda`. A common refinement of the two stratifications reduces the statement to
finite lisse sheaves on each stratum ({name}`CategoryTheory.Sheaf.IsFiniteLisse.tensor`), since the
inverse image along a stratum commutes with tensor products
({name}`AlgebraicGeometry.Scheme.Hom.isIso_smallEtalePullback_δ`).

## Main declarations

* {forward}`CategoryTheory.Sheaf.IsConstructibleOn.tensor`: if $`F` and $`G` are constructible on an
  open $`U`, so is $`F \otimes G`.
* {forward}`AlgebraicGeometry.Scheme.constructibleSheaf_tensor`: the tensor product of two
  constructible sheaves is constructible.
* The instance {forward}`AlgebraicGeometry.Scheme.isMonoidal_constructibleSheaf`: constructible
  sheaves form a monoidal subcategory ({name}`CategoryTheory.ObjectProperty.IsMonoidal`).

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, _SGA 4_, Exposé IX, §§2–3.
* The Stacks Project, Sections 59.71–59.74.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Scheme
  TauCeti.AlgebraicGeometry.Scheme

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]
  {F G : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)} {U : X.Opens}

/-- *Tensor products of constructible sheaves.* If {lean}`F` and {lean}`G` are constructible on an
open {lean}`U`, so is $`F \otimes G`: on the strata of a common refinement of the two
stratifications both are finite lisse, and the inverse image along a stratum commutes with tensor
products. -/
theorem IsConstructibleOn.tensor (hF : F.IsConstructibleOn U) (hG : G.IsConstructibleOn U) :
    (F ⊗ G).IsConstructibleOn U := by
  obtain ⟨S, hS⟩ := isConstructibleOn_iff.mp hF
  obtain ⟨T, hT⟩ := isConstructibleOn_iff.mp hG
  refine isConstructibleOn_iff.mpr ⟨S.inf T, fun p ↦ ?_⟩
  exact (((S.inf_refines_left T).isFiniteLisse hS p).tensor
    ((S.inf_refines_right T).isFiniteLisse hT p)).of_iso
      (asIso (Functor.OplaxMonoidal.δ (((S.inf T).f p).smallEtalePullback _) F G)).symm

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Scheme

open CategoryTheory.Sheaf

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]
  {F G : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)}

/-- *Tensor products of constructible sheaves.* The tensor product of two constructible étale
sheaves of {lean}`Λ`-modules is constructible. -/
theorem constructibleSheaf_tensor (hF : X.constructibleSheaf Λ F)
    (hG : X.constructibleSheaf Λ G) : X.constructibleSheaf Λ (F ⊗ G) :=
  constructibleSheaf_iff.mpr fun U hU ↦
    (constructibleSheaf_iff.mp hF U hU).tensor (constructibleSheaf_iff.mp hG U hU)

/-- Constructible étale sheaves of {lean}`Λ`-modules form a monoidal subcategory. -/
instance isMonoidal_constructibleSheaf : (X.constructibleSheaf Λ).IsMonoidal where
  prop_unit := constructibleSheaf_of_isFiniteLisse isFiniteLisse_tensorUnit
  prop_tensor _ _ hF hG := constructibleSheaf_tensor hF hG

end AlgebraicGeometry.Scheme
