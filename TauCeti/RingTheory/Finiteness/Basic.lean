/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.RingHom
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness of modules under change of scalars

For a surjective ring homomorphism $`f` from $`S` to $`R`, an $`R`-module $`M` is finitely generated
over $`S` under scalar pullback {name}`Module.compHom` applied to $`M` and $`f` if and only if it is
finitely generated over $`R`.

For a scalar tower $`R`, $`A`, $`M`, the $`A`-submodules of $`M` that are finitely generated over
$`R` are closed under binary sups and under images by $`A`-linear maps.

## Main results

* {forward}`Module.Finite.compHom_iff_of_surjective`: scalar pullback along a surjective ring
  homomorphism preserves and reflects {name}`Module.Finite`.
* {forward}`Module.Finite.compHom_of_surjective`: scalar pullback along a surjective ring
  homomorphism preserves {name}`Module.Finite`.
* {forward}`Submodule.FG.restrictScalars_sup`, {forward}`Submodule.FG.restrictScalars_map`: finite
  generation over $`R` of $`A`-submodules passes to sups and to images under $`A`-linear maps.
-/

public section

namespace Module.Finite

/-- Scalar pullback along a surjective ring homomorphism {lean}`f : S →+* R` preserves and reflects
{name}`Module.Finite`. -/
theorem compHom_iff_of_surjective {R S M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
    [Module R M] (f : S →+* R) (hf : Function.Surjective f) :
    (letI : Module S M := Module.compHom M f; Module.Finite S M) ↔ Module.Finite R M := by
  let : Module S M := Module.compHom M f
  have : RingHomSurjective f := ⟨hf⟩
  exact LinearMap.finite_iff_of_bijective
    ({ toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      M →ₛₗ[f] M)
    Function.bijective_id

/-- If {lean}`M` is a finite {lean}`R`-module and {lean}`f : S →+* R` is surjective, then {lean}`M`
is a finite {lean}`S`-module under scalar pullback {lean}`Module.compHom M f`. -/
theorem compHom_of_surjective {R S M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
    [Module R M] [Module.Finite R M] (f : S →+* R) (hf : Function.Surjective f) :
    letI : Module S M := Module.compHom M f
    Module.Finite S M :=
  (compHom_iff_of_surjective f hf).2 inferInstance

end Module.Finite

namespace Submodule.FG

variable {R A M M' : Type*} [Semiring R] [Semiring A] [AddCommMonoid M] [Module R M] [Module A M]
  [SMul R A] [IsScalarTower R A M]

/-- Finite generation over {lean}`R` passes to the sup of two {lean}`A`-submodules. -/
theorem restrictScalars_sup {N N' : Submodule A M} (hN : (N.restrictScalars R).FG)
    (hN' : (N'.restrictScalars R).FG) : ((N ⊔ N').restrictScalars R).FG := by
  rw [Submodule.restrictScalars_sup]
  exact hN.sup hN'

/-- Finite generation over {lean}`R` passes to the image of an {lean}`A`-submodule under an
{lean}`A`-linear map. -/
theorem restrictScalars_map [AddCommMonoid M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
    {N : Submodule A M} (hN : (N.restrictScalars R).FG) (f : M →ₗ[A] M') :
    ((N.map f).restrictScalars R).FG := by
  rw [Submodule.restrictScalars_map]
  exact hN.map _

end Submodule.FG
