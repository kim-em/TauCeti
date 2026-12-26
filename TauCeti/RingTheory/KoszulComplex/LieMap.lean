/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.ExteriorPower
public import TauCeti.RingTheory.KoszulComplex.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Derivation
import scripts.DocRoles

set_option doc.verso true

/-!
# Leibniz rules for exterior multiplication and the Koszul differential

The derivation action {name}`exteriorPower.lieMap` applied to $`n` and $`f` of an endomorphism $`f`
on the exterior powers of a module over a commutative ring satisfies Leibniz rules with exterior
multiplication by a vector ({name}`TauCeti.ExteriorAlgebra.wedgeLeft`) and with the contraction by a
linear functional ({name}`TauCeti.koszulDifferential`):

* {forward}`exteriorPower.lieMap_wedgeLeft`: $`D (m \land x) = f m \land x + m \land D x`;
* {forward}`exteriorPower.lieMap_koszulDifferential`:
  $`D(\iota_{\varphi}(y)) = \iota_{\varphi}(D(y)) - \iota_{\varphi \circ f}(y)`, the exterior-power
  case of {name}`CliffordAlgebra.derivation_contractLeft`.
-/

public section

open Module

/-- *The Leibniz rule for exterior multiplication by a vector*: the derivation action of an
endomorphism {lean}`f` on $`m \land x` is $`f m \land x + m \land f x`. This is the case of
{name}`exteriorPower.lieMap_wedge` for {name}`TauCeti.ExteriorAlgebra.wedgeLeft`, whose target
degree is $`n + 1` rather than $`1 + n`. -/
theorem exteriorPower.lieMap_wedgeLeft {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : Module.End R M) (m : M) (n : ℕ) (x : ⋀[R]^n M) :
    lieMap (n + 1) f (TauCeti.ExteriorAlgebra.wedgeLeft m n x) =
      TauCeti.ExteriorAlgebra.wedgeLeft (f m) n x +
        TauCeti.ExteriorAlgebra.wedgeLeft m n (lieMap n f x) :=
  Subtype.ext <| by
    simp only [← ExteriorAlgebra.derivationOfEnd_apply_coe,
      TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, Submodule.coe_add,
      TauCeti.derivationLieAlgebra.leibniz, ExteriorAlgebra.derivationOfEnd_ι]

/-- *The Leibniz rule for contraction*: the derivation action $`D` of an endomorphism {lean}`f` and
the contraction $`\iota_{\varphi}` by a linear functional {lean}`φ`
({name}`TauCeti.koszulDifferential`) satisfy
$`D(\iota_{\varphi}(y)) = \iota_{\varphi}(D(y)) - \iota_{\varphi \circ f}(y)`. -/
theorem exteriorPower.lieMap_koszulDifferential {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : Module.End R M) (φ : Module.Dual R M) (n : ℕ) (y : ⋀[R]^(n + 1) M) :
    lieMap n f (TauCeti.koszulDifferential φ n y) =
      TauCeti.koszulDifferential φ n (lieMap (n + 1) f y) -
        TauCeti.koszulDifferential (φ ∘ₗ f) n y := by
  refine Subtype.ext ?_
  simp only [← ExteriorAlgebra.derivationOfEnd_apply_coe,
    TauCeti.coe_koszulDifferential_apply, Submodule.coe_sub]
  exact CliffordAlgebra.derivation_contractLeft (ExteriorAlgebra.derivationOfEnd R M f)
    (ExteriorAlgebra.derivationOfEnd_ι f) φ _
