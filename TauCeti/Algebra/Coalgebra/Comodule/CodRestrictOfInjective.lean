/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Factoring a comodule morphism through an injective morphism

Let $`C` be a flat coalgebra over a commutative semiring $`R`. A morphism of right $`C`-comodules
$`f : M \to N` whose values lie in the range of an injective morphism $`i : P \to N` factors
uniquely through $`i`, and the factorization $`M \to P` is again a morphism of comodules. This is
the comodule version of {name}`LinearMap.codRestrictOfInjective`. Flatness makes
$`i \otimes id : P \otimes C \to N \otimes C` injective, which is what transfers the compatibility
with the coactions from $`f` to its factorization.

## Main declarations

* {forward}`TauCeti.Comodule.Hom.codRestrictOfInjective`: the factorization of $`f` through $`i`.
* {forward}`TauCeti.Comodule.Hom.codRestrictOfInjective_comp_apply` and
  {forward}`TauCeti.Comodule.Hom.codRestrictOfInjective_comp`: composing the factorization with $`i`
  recovers $`f`.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule.Hom

variable {R C M N P : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]
  [AddCommMonoid N] [Module R N] [Comodule R C N]
  [AddCommMonoid P] [Module R P] [Comodule R C P]

/-- The factorization of a comodule morphism $`f : M \to N` through an injective comodule morphism
$`i : P \to N` whose range contains the values of {lean}`f`, as a morphism of comodules $`M \to P`.
-/
noncomputable def codRestrictOfInjective (f : Hom R C M N) (i : Hom R C P N)
    (hi : Function.Injective i) (hf : ∀ m, f m ∈ LinearMap.range i.toLinearMap) :
    Hom R C M P where
  toLinearMap := LinearMap.codRestrictOfInjective f.toLinearMap i.toLinearMap hi hf
  map_coact := by
    ext m
    apply Module.Flat.rTensor_preserves_injective_linearMap i.toLinearMap hi
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_def,
      ← LinearMap.comp_apply (TensorProduct.map i.toLinearMap LinearMap.id),
      ← TensorProduct.map_comp, LinearMap.codRestrictOfInjective_comp, LinearMap.id_comp,
      f.map_coact_apply, i.map_coact_apply]
    exact congrArg _ (LinearMap.codRestrictOfInjective_comp_apply ..).symm

/-- Applying {lean}`i` to the factorization of {lean}`f` through {lean}`i` recovers {lean}`f`. -/
@[simp]
theorem codRestrictOfInjective_comp_apply (f : Hom R C M N) (i : Hom R C P N)
    (hi : Function.Injective i) (hf : ∀ m, f m ∈ LinearMap.range i.toLinearMap) (m : M) :
    i (f.codRestrictOfInjective i hi hf m) = f m :=
  LinearMap.codRestrictOfInjective_comp_apply ..

/-- Composing {lean}`i` with the factorization of {lean}`f` through {lean}`i` recovers {lean}`f`. -/
@[simp]
theorem codRestrictOfInjective_comp (f : Hom R C M N) (i : Hom R C P N)
    (hi : Function.Injective i) (hf : ∀ m, f m ∈ LinearMap.range i.toLinearMap) :
    i.comp (f.codRestrictOfInjective i hi hf) = f :=
  ext fun m ↦ codRestrictOfInjective_comp_apply f i hi hf m

end TauCeti.Comodule.Hom
