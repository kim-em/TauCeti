/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Verma
public import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Verma module as an induced module

The Verma module $`M(\lambda)` of {module}`TauCeti.Algebra.Lie.HighestWeight.Verma` is defined as
the quotient of $`U(L)` by the left ideal of Verma relations. This file proves that it is the module
induced from the one-dimensional module $`K_\lambda` of the Borel subalgebra $`\mathfrak{b}`:

$`U(L) \otimes_{U(\mathfrak{b})} K_\lambda \simeq M(\lambda)`

as left $`U(L)`-modules, where the tensor product is the extension of scalars
{name}`TauCeti.BalancedExtension` along the algebra map $`U(\mathfrak{b}) \to U(L)` induced by the
inclusion $`\mathfrak{b} \to L`, and $`U(\mathfrak{b})` acts on $`K_\lambda` through the Borel
character {name}`TauCeti.borelCharacter` applied to $`H`, $`b` and $`\mathit{lam}`,
$`h + n \mapsto \lambda(h)`. The equivalence sends $`1 \otimes 1` to the canonical generator
$`v_\lambda`, and more generally $`u \otimes a` to $`a \bullet (u \cdot v_\lambda)`.

It specializes {name}`LieSubalgebra.balancedExtensionEquivQuotient` along
{name}`TauCeti.vermaIdeal_eq_span_range_ι_sub_algebraMap`. The comparison does not use that
$`M(\lambda)` is nonzero.

## Main definitions

* {forward}`TauCeti.balancedExtensionEquivVermaModule`: the $`U(L)`-linear equivalence
  $`U(L) \otimes_{U(\mathfrak{b})} K_\lambda \simeq M(\lambda)`.

## Main results

* {forward}`TauCeti.balancedExtensionEquivVermaModule_tmul` and
  {forward}`TauCeti.balancedExtensionEquivVermaModule_tmul_one_one`: the equivalence sends
  $`u \otimes a` to $`a \cdot [u]`, and $`1 \otimes 1` to the canonical generator.
* {forward}`TauCeti.balancedExtensionEquivVermaModule_symm_cyclicMk` and
  {forward}`TauCeti.balancedExtensionEquivVermaModule_symm_vermaGenerator`: its inverse sends $`[u]`
  to $`u \otimes 1`, and the canonical generator to $`1 \otimes 1`.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §20.3.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (IsKilling.rootSystem H).Base) (lam : Dual K H)

local notation "U" => _root_.UniversalEnvelopingAlgebra K L
local notation "Φ" => RingHomClass.toRingHom
  (UniversalEnvelopingAlgebra.map K (LieSubalgebra.incl (borelSubalgebra H b)))

/-- *The Verma module is induced from the Borel subalgebra.* The extension of scalars
$`U(L) \otimes_{U(\mathfrak{b})} K_\lambda`, along the algebra map $`U(\mathfrak{b}) \to U(L)`, of
the one-dimensional $`U(\mathfrak{b})`-module of the Borel character of weight {lean}`lam` is
isomorphic as a left $`U(L)`-module to the Verma module $`M(\lambda)`. The isomorphism sends
$`1 \otimes 1` to the canonical generator
({forward}`balancedExtensionEquivVermaModule_tmul_one_one`). -/
noncomputable def balancedExtensionEquivVermaModule :
    letI := (borelCharacter H b lam).envelopingModule
    BalancedExtension Φ K ≃ₗ[U] VermaModule b lam :=
  ((borelSubalgebra H b).balancedExtensionEquivQuotient (borelCharacter H b lam)).trans <|
    (Submodule.quotEquivOfEq _ _ <| (vermaIdeal_eq_span_range_ι_sub_algebraMap b lam).symm.trans <|
      Submodule.ext fun _ ↦ (UniversalEnvelopingAlgebra.cyclicMk_eq_zero_iff _).symm).trans <|
    (UniversalEnvelopingAlgebra.cyclicMk (vermaIdeal b lam)).quotKerEquivOfSurjective
      (UniversalEnvelopingAlgebra.cyclicMk_surjective _)

/-- The induced-module comparison sends $`u \otimes a` to $`a \cdot [u]`. -/
@[simp]
theorem balancedExtensionEquivVermaModule_tmul (w : U) (a : K) :
    letI := (borelCharacter H b lam).envelopingModule
    balancedExtensionEquivVermaModule b lam (BalancedExtension.tmul Φ w a) =
      a • UniversalEnvelopingAlgebra.cyclicMk (vermaIdeal b lam) w := by
  let := (borelCharacter H b lam).envelopingModule
  rw [balancedExtensionEquivVermaModule, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LieSubalgebra.balancedExtensionEquivQuotient_tmul, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.map_smul_of_tower]

/-- The induced-module comparison sends $`1 \otimes 1` to the canonical generator $`v_\lambda`. -/
theorem balancedExtensionEquivVermaModule_tmul_one_one :
    letI := (borelCharacter H b lam).envelopingModule
    balancedExtensionEquivVermaModule b lam (BalancedExtension.tmul Φ 1 1) =
      vermaGenerator b lam := by
  let := (borelCharacter H b lam).envelopingModule
  rw [balancedExtensionEquivVermaModule_tmul, one_smul, UniversalEnvelopingAlgebra.cyclicMk_one]

/-- The inverse of the induced-module comparison sends $`[u]` to $`u \otimes 1`. -/
@[simp]
theorem balancedExtensionEquivVermaModule_symm_cyclicMk (w : U) :
    letI := (borelCharacter H b lam).envelopingModule
    (balancedExtensionEquivVermaModule b lam).symm
      (UniversalEnvelopingAlgebra.cyclicMk (vermaIdeal b lam) w) =
      BalancedExtension.tmul Φ w 1 := by
  let := (borelCharacter H b lam).envelopingModule
  rw [LinearEquiv.symm_apply_eq, balancedExtensionEquivVermaModule_tmul, one_smul]

/-- The inverse of the induced-module comparison sends the canonical generator to $`1 \otimes 1`. -/
@[simp]
theorem balancedExtensionEquivVermaModule_symm_vermaGenerator :
    letI := (borelCharacter H b lam).envelopingModule
    (balancedExtensionEquivVermaModule b lam).symm (vermaGenerator b lam) =
      BalancedExtension.tmul Φ 1 1 := by
  let := (borelCharacter H b lam).envelopingModule
  rw [LinearEquiv.symm_apply_eq, balancedExtensionEquivVermaModule_tmul_one_one]

end TauCeti
