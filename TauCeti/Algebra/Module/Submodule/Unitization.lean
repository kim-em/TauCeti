/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.RingTheory.Ideal.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Left {name}`Unitization` module actions on submodules

Given a commutative semiring $`R` and a nonunital associative semiring $`A` with an $`R`-module
structure satisfying {name}`IsScalarTower` for $`R`, $`A`, $`A` and {name}`SMulCommClass` for $`R`,
$`A`, $`A`, any $`R`-submodule $`L` (a {name}`Submodule` of $`A` over $`R`) closed under left
multiplication by $`A` carries a left {forward_lean}`Unitization R A`-module structure given by
$`(r, a) \cdot x = r \cdot x + a \cdot x`. This action is compatible with multiplication in
{forward_lean}`Unitization R A` via {name}`Unitization.inr` and with the $`R`-module structure on
$`L` ({name}`IsScalarTower` for $`R`, {forward_lean}`Unitization R A` and $`L`), and elements of
the annihilator {name}`Module.annihilator` of $`L` over {forward_lean}`Unitization R A` are
characterized by
$`\forall x \in L,\ \operatorname{fst}(u) \cdot x + \operatorname{snd}(u) \cdot x = 0`.

{forward}`Submodule.unitizationModule` is provided as an {attr}`@[instance_reducible]` definition
taking the left-absorption hypothesis explicitly rather than as a global typeclass instance.

## Main definitions and results

* {forward}`Submodule.unitizationModule`: the left {forward_lean}`Unitization R A`-module structure
  $`(r, a) \cdot x = r \cdot x + a \cdot x` on an $`R`-submodule $`L` (a {name}`Submodule` of $`A`
  over $`R`) closed under left multiplication by $`A`.
* {forward}`Submodule.coe_unitizationModule_smul` and
  {forward}`Submodule.inr_coe_unitizationModule_smul`: coercion formulas for $`(r, a) \cdot x` into
  $`A` and into {forward_lean}`Unitization R A`.
* {forward}`Submodule.isScalarTower_unitizationModule`: scalar compatibility
  {name}`IsScalarTower` for $`R`, {forward_lean}`Unitization R A` and $`L`.
* {forward}`Submodule.mem_annihilator_unitization_iff`: membership characterization for
  {name}`Module.annihilator` of $`L` over {forward_lean}`Unitization R A`.
* {forward}`Submodule.unitizationIdeal`: the left ideal $`0 \oplus L` of
  {forward_lean}`Unitization R A`, with membership characterization
  {forward}`Submodule.mem_unitizationIdeal`.
-/

public section

namespace Submodule

section Semiring

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Left scalar action $`(r, a) \cdot x = r \cdot x + a \cdot x` of {lean}`Unitization R A` on an
{lean}`R`-submodule {lean}`L : Submodule R A` closed under left multiplication by {lean}`A`. -/
@[instance_reducible]
private def unitizationSMul (L : Submodule R A) (hmul : ∀ a : A, ∀ x ∈ L, a * x ∈ L) :
    SMul (Unitization R A) L where
  smul u x := ⟨u.fst • (x : A) + u.snd * (x : A),
    L.add_mem (L.smul_mem u.fst x.property) (hmul u.snd x x.property)⟩

/-- Left {lean}`Unitization R A`-module structure $`(r, a) \cdot x = r \cdot x + a \cdot x` on an
{lean}`R`-submodule {lean}`L : Submodule R A` closed under left multiplication by {lean}`A`.
Provided as an {attr}`@[instance_reducible]` definition taking the left-absorption hypothesis
explicitly rather than a global instance. -/
@[instance_reducible]
def unitizationModule (L : Submodule R A) (hmul : ∀ a : A, ∀ x ∈ L, a * x ∈ L) :
    Module (Unitization R A) L :=
  letI := L.unitizationSMul hmul
  Function.Injective.module (Unitization R A)
    ((Unitization.inrHom R R A).toAddMonoidHom.comp L.subtype.toAddMonoidHom)
    (Unitization.inr_injective.comp Subtype.coe_injective)
    (fun u x => by
      ext
      · simp
      · simp; rfl)

@[simp]
theorem coe_unitizationModule_smul (L : Submodule R A) (hmul : ∀ a : A, ∀ x ∈ L, a * x ∈ L)
    (u : Unitization R A) (x : L) :
    (letI := L.unitizationModule hmul; ((u • x : L) : A)) = u.fst • (x : A) + u.snd * (x : A) :=
  (rfl)

/-- Coercing $`(r, a) \cdot x` from {lean}`L` into {lean}`Unitization R A` agrees with
multiplication in {lean}`Unitization R A`. -/
theorem inr_coe_unitizationModule_smul (L : Submodule R A) (hmul : ∀ a : A, ∀ x ∈ L, a * x ∈ L)
    (u : Unitization R A) (x : L) :
    (letI := L.unitizationModule hmul; (((u • x : L) : A) : Unitization R A)) =
      u * ((x : A) : Unitization R A) := by
  let _ := L.unitizationModule hmul
  ext
  · simp
  · simp

/-- The left {lean}`Unitization R A`-module structure on {lean}`L` is compatible with its
{lean}`R`-module structure. -/
theorem isScalarTower_unitizationModule (L : Submodule R A) (hmul : ∀ a : A, ∀ x ∈ L, a * x ∈ L) :
    letI := L.unitizationModule hmul
    IsScalarTower R (Unitization R A) L := by
  let _ := L.unitizationModule hmul
  exact ⟨fun r u x => Subtype.ext <| by simp [smul_add, mul_smul, smul_mul_assoc]⟩

/-- Membership in {name}`Module.annihilator` of $`L` over {forward_lean}`Unitization R A` for the
unitization left action. -/
theorem mem_annihilator_unitization_iff (L : Submodule R A) (hmul : ∀ a : A, ∀ x ∈ L, a * x ∈ L)
    {u : Unitization R A} :
    (letI := L.unitizationModule hmul; u ∈ Module.annihilator (Unitization R A) L) ↔
      ∀ x ∈ L, u.fst • x + u.snd * x = 0 := by
  let _ := L.unitizationModule hmul
  rw [Module.mem_annihilator]
  refine ⟨fun h x hx => congrArg Subtype.val (h ⟨x, hx⟩), fun h x => Subtype.ext (h x x.property)⟩

/-- The left ideal $`0 \oplus L` of {lean}`Unitization R A`, for an {lean}`R`-submodule
{lean}`L : Submodule R A` closed under left multiplication by {lean}`A`: the elements with scalar
part $`0` whose {lean}`A`-part lies in {lean}`L`. -/
def unitizationIdeal (L : Submodule R A) (hmul : ∀ a : A, ∀ x ∈ L, a * x ∈ L) :
    Ideal (Unitization R A) where
  carrier := {z | z.fst = 0 ∧ z.snd ∈ L}
  add_mem' hz hw := ⟨by simp [hz.1, hw.1], L.add_mem hz.2 hw.2⟩
  zero_mem' := ⟨Unitization.fst_zero, L.zero_mem⟩
  smul_mem' c z hz := ⟨by simp [hz.1], by
    simpa [hz.1] using L.add_mem (L.smul_mem c.fst hz.2) (hmul c.snd _ hz.2)⟩

@[simp]
theorem mem_unitizationIdeal {L : Submodule R A} {hmul : ∀ a : A, ∀ x ∈ L, a * x ∈ L}
    {z : Unitization R A} : z ∈ L.unitizationIdeal hmul ↔ z.fst = 0 ∧ z.snd ∈ L :=
  Iff.rfl

end Semiring

end Submodule
