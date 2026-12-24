/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import TauCeti.FieldTheory.IntermediateField.Map
import TauCeti.Algebra.Algebra.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting abelian Galois extensions along ring equivalences

Mathlib's {name}`IsGalois.of_equiv_equiv` transports the Galois property along a commuting square of
ring equivalences $`(f : K \simeq_{+*} K', g : L \simeq_{+*} L')`. Conjugation by $`(f, g)` also
identifies the automorphism groups $`\operatorname{Gal}(L/K)` and $`\operatorname{Gal}(L'/K')` as
groups ({name}`RingEquiv.algAutCongr`), so commutativity of the Galois group transports across the
same square.

## Main results

* {forward}`IsAbelianGalois.of_equiv_equiv`: if $`L/K` is abelian Galois, then so is $`L'/K'` along
  any compatible pair of ring equivalences.
* {forward}`IsAbelianGalois.iff_of_equiv_equiv`: equivalence of {name}`IsAbelianGalois` across a
  commuting square of ring equivalences.
* {forward}`RingEquiv.isAbelianGalois_mapIntermediateField`: transporting an intermediate field
  along compatible ring equivalences ({name}`RingEquiv.mapIntermediateField`) preserves
  {name}`IsAbelianGalois`.
-/

public section

namespace IsAbelianGalois

variable {K L K' L' : Type*} [Field K] [Field L] [Algebra K L]
  [Field K'] [Field L'] [Algebra K' L']

/-- *Abelian Galois extensions transport along compatible ring equivalences.* Given ring
isomorphisms {lean}`f : K ≃+* K'` and {lean}`g : L ≃+* L'` commuting with {name}`algebraMap`, if
$`L/K` is abelian Galois then so is $`L'/K'`. -/
theorem of_equiv_equiv [IsAbelianGalois K L] (f : K ≃+* K') (g : L ≃+* L')
    (hcomp : (algebraMap K' L').comp (f : K →+* K') = (g : L →+* L').comp (algebraMap K L)) :
    IsAbelianGalois K' L' :=
  have := IsGalois.of_equiv_equiv (f := f) (g := g) hcomp
  have := (RingEquiv.algAutCongr f g fun c ↦ (RingHom.congr_fun hcomp c).symm)
    |>.surjective.isMulCommutative
  {}

/-- *Abelian Galoisness is invariant under compatible ring equivalences.* -/
theorem iff_of_equiv_equiv (f : K ≃+* K') (g : L ≃+* L')
    (hcomp : (algebraMap K' L').comp (f : K →+* K') = (g : L →+* L').comp (algebraMap K L)) :
    IsAbelianGalois K L ↔ IsAbelianGalois K' L' :=
  ⟨fun _ ↦ of_equiv_equiv f g hcomp,
    fun _ ↦ of_equiv_equiv f.symm g.symm <| RingHom.ext fun x ↦
      g.eq_symm_apply.mpr <| by simpa using (RingHom.congr_fun hcomp (f.symm x)).symm⟩

end IsAbelianGalois

namespace RingEquiv

variable {K K' Ω Ω' : Type*} [Field K] [Field K'] [Field Ω] [Field Ω']
  [Algebra K Ω] [Algebra K' Ω']

/-- Transporting an abelian Galois intermediate field along compatible ring equivalences yields an
abelian Galois intermediate field. -/
instance isAbelianGalois_mapIntermediateField (ρ : Ω ≃+* Ω') (σ : K ≃+* K')
    (hρ : ∀ c : K, ρ (algebraMap K Ω c) = algebraMap K' Ω' (σ c))
    (F : IntermediateField K Ω) [IsAbelianGalois K F] :
    IsAbelianGalois K' (ρ.mapIntermediateField σ hρ F) :=
  IsAbelianGalois.of_equiv_equiv σ (ρ.intermediateFieldMap σ hρ F) <|
    RingHom.ext fun c ↦ (ρ.intermediateFieldMap_algebraMap σ hρ F c).symm

end RingEquiv

end
