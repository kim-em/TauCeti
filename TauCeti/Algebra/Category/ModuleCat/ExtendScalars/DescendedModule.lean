/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The descended module of a coalgebra for `B ⊗_A -`

Let `f : A →+* B` be a ring map and `(N, ρ)` a coalgebra for the comonad of
`extendScalars f ⊣ restrictScalars f`, that is, a `B`-module `N` with a coaction
`ρ : N → B ⊗_A N` satisfying the counit and coassociativity laws. Its descended `A`-module is the
equalizer `M = {n ∈ N | ρ n = 1 ⊗ n}` (`ModuleCat.descendedModule`), which is the equalizer
computed in Beck's comonadicity theorem (`ModuleCat.comparisonRightAdjointObjIsoDescendedModule`).
When `f` is faithfully flat, extension of scalars is comonadic (Mathlib's
`ModuleCat.comonadicExtendScalars`), and `B ⊗_A M ≅ N`
(`ModuleCat.extendScalarsDescendedModuleIso`).

## Main declarations

* `ModuleCat.descendedSubmodule` and `ModuleCat.descendedModule`: the submodule
  `{n | ρ n = 1 ⊗ n}` of `N` regarded as an `A`-module (`ModuleCat.mem_descendedSubmodule_iff`).
* `ModuleCat.descendedModuleIsLimit`: it is the equalizer of `ρ` and `n ↦ 1 ⊗ n`.
* `ModuleCat.extendScalarsDescendedModuleIso`: for faithfully flat `f`, `B ⊗_A M ≅ N`.
-/

public section

universe u

open CategoryTheory Limits
open scoped ChangeOfRings

namespace ModuleCat

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
  (K : (extendRestrictScalarsAdj f).toComonad.Coalgebra)

/-- The `A`-submodule `{n | ρ n = 1 ⊗ n}` of a coalgebra `(N, ρ)` for `B ⊗_A -`. -/
noncomputable def descendedSubmodule : Submodule A ((restrictScalars f).obj K.A) :=
  LinearMap.eqLocus ((restrictScalars f).map K.a).hom
    ((extendRestrictScalarsAdj f).unit.app ((restrictScalars f).obj K.A)).hom

/-- An element lies in the descended submodule if and only if its coaction is `1 ⊗ n`. -/
lemma mem_descendedSubmodule_iff (n : (restrictScalars f).obj K.A) :
    n ∈ descendedSubmodule f K ↔
      K.a n = (show (extendScalars f).obj ((restrictScalars f).obj K.A) from (1 : B) ⊗ₜ[A, f] n) :=
  Iff.rfl

/-- The descended `A`-module of a coalgebra `(N, ρ)` for `B ⊗_A -`: the elements of `N` on which
the coaction is `n ↦ 1 ⊗ n`. -/
noncomputable def descendedModule : ModuleCat.{u} A :=
  ModuleCat.of A (descendedSubmodule f K)

/-- The inclusion of the descended module into `N`, as a morphism of `A`-modules. -/
noncomputable def descendedModuleι : descendedModule f K ⟶ (restrictScalars f).obj K.A :=
  ofHom (Y := (restrictScalars f).obj K.A) (descendedSubmodule f K).subtype

/-- The inclusion of the descended module equalizes the coaction and `n ↦ 1 ⊗ n`. -/
lemma descendedModuleι_comp :
    descendedModuleι f K ≫ (restrictScalars f).map K.a =
      descendedModuleι f K ≫
        (extendRestrictScalarsAdj f).unit.app ((restrictScalars f).obj K.A) := by
  ext x
  exact x.property

/-- The descended module is the equalizer of the coaction and `n ↦ 1 ⊗ n`. -/
noncomputable def descendedModuleIsLimit :
    IsLimit (Fork.ofι _ (descendedModuleι_comp f K)) :=
  Fork.IsLimit.mk _
    (fun s ↦ ofHom (X := s.pt) (LinearMap.codRestrict (descendedSubmodule f K) s.ι.hom
      fun x ↦ congr($(s.condition).hom x)))
    (fun s ↦ rfl)
    (fun s m hm ↦ by ext x; exact Subtype.ext congr($(hm).hom x))

/-- The equalizer used in Beck's comonadicity theorem is the descended module. -/
noncomputable def comparisonRightAdjointObjIsoDescendedModule :
    Comonad.ComonadicityInternal.comparisonRightAdjointObj (extendRestrictScalarsAdj f) K ≅
      descendedModule f K :=
  (limit.isLimit _).conePointUniqueUpToIso (descendedModuleIsLimit f K)

/-- For a faithfully flat ring map `f`, extending scalars of the descended module recovers `N`:
`B ⊗_A M ≅ N`. -/
noncomputable def extendScalarsDescendedModuleIso (hf : f.FaithfullyFlat) :
    (extendScalars f).obj (descendedModule f K) ≅ K.A := by
  -- Beck's comonadicity theorem for this adjunction, as in `ModuleCat.comonadicExtendScalars`; the
  -- comparison functor is then an equivalence, so the counit of its adjunction is an isomorphism.
  have := preservesFiniteLimits_extendScalars_of_flat hf.flat
  have := reflectsIsomorphisms_extendScalars_of_faithfullyFlat hf
  have : Comonad.HasEqualizerOfIsCosplitPair (extendScalars.{u, u, u} f) := ⟨inferInstance⟩
  have : Comonad.PreservesLimitOfIsCosplitPair (extendScalars.{u, u, u} f) := ⟨inferInstance⟩
  have := (Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
    (extendRestrictScalarsAdj f)).eqv
  exact (extendScalars f).mapIso (comparisonRightAdjointObjIsoDescendedModule f K).symm ≪≫
    (Comonad.forget _).mapIso (asIso ((Comonad.ComonadicityInternal.comparisonAdjunction
      (extendRestrictScalarsAdj f)).counit.app K))

end ModuleCat
