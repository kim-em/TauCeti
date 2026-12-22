/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear equivalences induce algebra equivalences of trivial square-zero extensions

Let $`R` be a commutative semiring and let $`M`, $`N` be symmetric $`R`-bimodules: modules over $`R`
and over $`R^{mop}` whose two actions agree ({name}`IsCentralScalar` for $`R` and $`M`), which is
what makes $`R \oplus M` an $`R`-algebra. Mathlib's {name}`TrivSqZeroExt.map` sends an $`R`-linear
map $`f \colon M \to N` to the algebra homomorphism from $`R \oplus M` to $`R \oplus N` that fixes
$`R` and applies $`f` to the square-zero part. This file packages the case of a linear equivalence:
{forward}`LinearEquiv.trivSqZeroExtCongr` applied to $`e` is an algebra equivalence with inverse
{forward}`LinearEquiv.trivSqZeroExtCongr` applied to $`e^{-1}`, and the map sending $`e` to
{forward}`LinearEquiv.trivSqZeroExtCongr` of $`e` is a group homomorphism from the linear
automorphisms of $`M` to the algebra automorphisms of $`R \oplus M`.

For the dual numbers $`R[\varepsilon] = R \oplus R` this homomorphism sends the multiplication by a
unit $`u` to the automorphism $`\varepsilon \mapsto u \cdot \varepsilon`; when $`R` has no nonzero
$`a` with $`a^2 = 0` and $`2 \cdot a = 0` (for instance when $`R` is reduced or $`2` is invertible)
these are all the automorphisms of $`R[\varepsilon]`
({name (scope := "TauCeti.Algebra.DualNumber.Automorphism")}`TauCeti.DualNumber.linearEquivEquivAlgEquiv`).

## Main definitions

* {forward}`LinearEquiv.trivSqZeroExtCongr`: the algebra equivalence between $`R \oplus M` and
  $`R \oplus N` induced by a linear equivalence between $`M` and $`N` of symmetric bimodules.
* {forward}`TauCeti.TrivSqZeroExt.congrHom`: the group homomorphism from the $`R`-linear
  automorphisms of $`M` to the $`R`-algebra automorphisms of $`R \oplus M` for a symmetric bimodule
  $`M`.
-/

public section

@[inherit_doc] local notation "tsze" => TrivSqZeroExt

open TrivSqZeroExt

variable {R M N P : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [AddCommMonoid N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
  [AddCommMonoid P] [Module R P] [Module Rᵐᵒᵖ P] [IsCentralScalar R P]

namespace LinearEquiv

/-- The algebra equivalence between $`R \oplus M` and $`R \oplus N` induced by a linear equivalence
{lean}`e : M ≃ₗ[R] N` of symmetric {lean}`R`-bimodules ({lean}`Module Rᵐᵒᵖ M` and
{lean}`IsCentralScalar R M`, and likewise for {lean}`N`): it fixes {lean}`R` and applies {lean}`e`
to the square-zero part. As a map it is {lean}`TrivSqZeroExt.map (e : M →ₗ[R] N)`
({forward}`LinearEquiv.coe_trivSqZeroExtCongr`), and its inverse is
{lean}`e.symm.trivSqZeroExtCongr` ({forward}`LinearEquiv.trivSqZeroExtCongr_symm`).
-/
def trivSqZeroExtCongr (e : M ≃ₗ[R] N) : tsze R M ≃ₐ[R] tsze R N :=
  AlgEquiv.ofAlgHom (map e.toLinearMap) (map e.symm.toLinearMap)
    (by rw [← map_comp_map, LinearEquiv.comp_symm, map_id])
    (by rw [← map_comp_map, LinearEquiv.symm_comp, map_id])

@[simp]
theorem toAlgHom_trivSqZeroExtCongr (e : M ≃ₗ[R] N) :
    (e.trivSqZeroExtCongr : tsze R M →ₐ[R] tsze R N) = map e.toLinearMap := by
  rw [trivSqZeroExtCongr, AlgEquiv.toAlgHom_ofAlgHom]

@[simp]
theorem coe_trivSqZeroExtCongr (e : M ≃ₗ[R] N) : ⇑e.trivSqZeroExtCongr = map e.toLinearMap := by
  rw [← AlgEquiv.coe_toAlgHom, toAlgHom_trivSqZeroExtCongr]

@[simp]
theorem trivSqZeroExtCongr_symm (e : M ≃ₗ[R] N) :
    e.trivSqZeroExtCongr.symm = e.symm.trivSqZeroExtCongr := by
  rw [trivSqZeroExtCongr, trivSqZeroExtCongr, AlgEquiv.ofAlgHom_symm]
  simp_rw [LinearEquiv.symm_symm]

@[simp]
theorem trivSqZeroExtCongr_refl : (LinearEquiv.refl R M).trivSqZeroExtCongr = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective <| by
    rw [toAlgHom_trivSqZeroExtCongr, LinearEquiv.refl_toLinearMap, map_id, AlgEquiv.refl_toAlgHom]

@[simp]
theorem trivSqZeroExtCongr_trans (e : M ≃ₗ[R] N) (e' : N ≃ₗ[R] P) :
    (e.trans e').trivSqZeroExtCongr = e.trivSqZeroExtCongr.trans e'.trivSqZeroExtCongr :=
  AlgEquiv.ext fun x ↦ TrivSqZeroExt.ext (by simp) (by simp)

theorem trivSqZeroExtCongr_injective :
    Function.Injective (trivSqZeroExtCongr : (M ≃ₗ[R] N) → _) := fun e e' h ↦
  LinearEquiv.ext fun m ↦ inr_injective (R := R) <| by
    simpa using congrArg (fun g ↦ g (inr m)) h

end LinearEquiv

namespace TauCeti.TrivSqZeroExt

variable (R M) in
/-- The group homomorphism from the linear automorphisms of a symmetric {lean}`R`-bimodule {lean}`M`
to the algebra automorphisms of $`R \oplus M`, sending $`e` to
{name}`LinearEquiv.trivSqZeroExtCongr` applied to $`e`.
It is injective ({name}`LinearEquiv.trivSqZeroExtCongr_injective`). -/
def congrHom : (M ≃ₗ[R] M) →* (tsze R M ≃ₐ[R] tsze R M) where
  toFun := LinearEquiv.trivSqZeroExtCongr
  map_one' := LinearEquiv.trivSqZeroExtCongr_refl
  map_mul' e e' := LinearEquiv.trivSqZeroExtCongr_trans e' e

@[simp]
theorem coe_congrHom : ⇑(congrHom R M) = LinearEquiv.trivSqZeroExtCongr := (rfl)

end TauCeti.TrivSqZeroExt
