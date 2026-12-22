/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic

import TauCeti.Algebra.Module.Injective.AdditiveClosure
import TauCeti.LinearAlgebra.Pi.Retract
import scripts.DocRoles

set_option doc.verso true

/-!
# Additive closures of modules

In {name}`ModuleCat` over $`A`, an $`A`-module $`Y` lies in the additive closure
$`\operatorname{add}(X)` of an $`A`-module $`X` exactly when $`Y` is a retract of a finite power
{forward_lean}`Fin n → X`, with $`A`-linear maps $`s : Y \to X^n` and $`r : X^n \to Y` such that
$`r \circ s = id` ({forward}`ModuleCat.additiveClosure_iff_exists_comp_eq_id_pi`). This translates
the categorical notion, defined through biproducts, into the linear-algebraic form used for modules.

In particular, if a ring $`\Gamma` acts faithfully and $`A`-linearly on a finitely generated
$`A`-module $`M`, every finitely generated projective and injective $`\Gamma`-module lies in
$`\operatorname{add}(M)` ({forward}`ModuleCat.additiveClosure_of_projective_of_injective`).

## Main results

* {forward}`ModuleCat.additiveClosure_iff_exists_comp_eq_id_pi`: $`Y \in \operatorname{add}(X)`
  exactly when $`Y` is a retract of a finite power of $`X`.
* {forward}`ModuleCat.additiveClosure_of_projective_of_injective`: a finitely generated
  projective-injective $`\Gamma`-module lies in the additive closure of a faithful finitely
  generated module.
-/

public section

namespace ModuleCat

open CategoryTheory TauCeti

universe v

/-- *Additive closures in {name}`ModuleCat` through finite powers.* An {lean}`A`-module {lean}`Y`
lies in the additive closure of {lean}`X` exactly when it is a retract of a finite power
{forward_lean}`Fin n → X`. -/
theorem additiveClosure_iff_exists_comp_eq_id_pi {A : Type*} [Ring A] {X Y : ModuleCat.{v} A} :
    additiveClosure X Y ↔
      ∃ (n : ℕ) (s : Y →ₗ[A] (Fin n → X)) (r : (Fin n → X) →ₗ[A] Y), r ∘ₗ s = .id := by
  rw [additiveClosure_iff_exists_sum_comp_eq_id]
  constructor
  · rintro ⟨n, a, b, h⟩
    refine ⟨n, LinearMap.pi fun j ↦ (a j).hom, ∑ j, (b j).hom ∘ₗ LinearMap.proj j,
      LinearMap.comp_eq_id_of_sum_comp_eq_id ?_⟩
    simpa using congrArg Hom.hom h
  · rintro ⟨n, s, r, h⟩
    refine ⟨n, fun j ↦ ofHom (LinearMap.proj j ∘ₗ s),
      fun j ↦ ofHom (r ∘ₗ LinearMap.single A (fun _ ↦ X) j), hom_ext ?_⟩
    simpa [LinearMap.comp_assoc] using LinearMap.sum_comp_eq_id_of_comp_eq_id h

/-- *A finitely generated projective-injective module lies in the additive closure.* Let {lean}`Γ`
act faithfully and {lean}`A`-linearly on a finitely generated {lean}`A`-module {lean}`M`, for
instance {lean}`Γ` equal to {lean}`Module.End A M`. Then every finitely generated projective and
injective {lean}`Γ`-module {lean}`P` lies in the additive closure of {lean}`M` in
{lean}`ModuleCat Γ`. -/
theorem additiveClosure_of_projective_of_injective (A : Type*) [Semiring A] {Γ : Type*} [Ring Γ]
    (M : Type v) [AddCommGroup M] [Module A M] [Module Γ M] [SMulCommClass Γ A M]
    [FaithfulSMul Γ M] [Module.Finite A M] (P : ModuleCat.{v} Γ) [Module.Finite Γ P]
    [Module.Projective Γ P] [Module.Injective Γ P] : additiveClosure (ModuleCat.of Γ M) P :=
  additiveClosure_iff_exists_comp_eq_id_pi.2
    (exists_comp_eq_id_pi_of_projective_of_injective A M P)

end ModuleCat
