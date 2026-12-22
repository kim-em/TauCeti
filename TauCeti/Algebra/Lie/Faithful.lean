/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
import scripts.DocRoles

set_option doc.verso true

/-!
# The faithfulness dictionary for Lie representations

A representation of a Lie algebra $`L` on a module $`M` can be given in two equivalent ways: as a
Lie algebra homomorphism $`\rho` over $`R` from $`L` to {name}`Module.End` $`R` $`M`, or as a Lie
module structure on $`M`. The two passages are Mathlib's definitions

* {name}`LieRingModule.compLieHom` applied to $`M` and ρ (with {name}`LieModule.compLieHom` applied
  to $`M` and ρ), the action $`[x, m] = \rho(x)(m)` obtained by pulling back the tautological action
  of {name}`Module.End` $`R` $`M` along $`\rho`; and
* {name}`LieModule.toEnd` $`R` $`L` $`M`, the representation $`x \mapsto [x, \cdot]` of a Lie
  module.

Neither is an instance, so that a homomorphism into {name}`Module.End` $`R` $`M` never silently
becomes a module structure. This file proves that the two passages are mutually inverse
({forward}`LieModule.toEnd_compLieHom_moduleEnd` and {forward}`LieRingModule.compLieHom_toEnd`), and
that they match the notions of faithfulness on the two sides: the action through $`\rho` is
{name}`LieModule.IsFaithful` exactly when $`\rho` is injective, exactly when $`\ker(\rho) = \bot`,
and its kernel {name}`LieModule.ker` is $`\ker(\rho)`. In the other direction, Mathlib's
{name}`LieModule.isFaithful_iff` and {name}`LieModule.isFaithful_iff_ker_eq_bot` say that a Lie
module is faithful exactly when its representation {name}`LieModule.toEnd` is injective, exactly
when its kernel is trivial.

These statements are special cases of the corresponding facts for the pull-back of an arbitrary Lie
module along an arbitrary Lie algebra homomorphism $`f` over $`R` from $`L_1` to $`L_2`, which are
proved first: the pulled-back representation is $`\operatorname{toEnd}(R, L_2, M) \circ f`, its
kernel is the preimage of the kernel of the $`L_2`-action, and it is faithful exactly when
$`\operatorname{toEnd}(R, L_2, M) \circ f` is injective.

Faithfulness is injectivity, not merely nonvanishing: the adjoint representation of the Heisenberg
algebra is nonzero yet kills the centre
({name (scope := "TauCeti.Algebra.Lie.Heisenberg.Basic")}`TauCeti.not_isFaithful_self_heisenberg`),
and so does the adjoint representation of $`sl_2` in characteristic two
({name (scope := "TauCeti.Algebra.Lie.Sl2.Basic")}`TauCeti.isFaithful_self_slFinTwo_iff_two_ne_zero`).

## Main results

* {forward}`LieModule.toEnd_compLieHom`, {forward}`LieModule.ker_compLieHom`,
  {forward}`LieModule.isFaithful_compLieHom_iff`: the representation, kernel and faithfulness of a
  Lie module pulled back along a homomorphism.
* {forward}`LieModule.toEnd_compLieHom_moduleEnd`: the Lie module defined by a representation
  $`\rho` has representation $`\rho`.
* {forward}`LieRingModule.compLieHom_toEnd`: pulling the tautological action back along the
  representation of a Lie module recovers its Lie module structure.
* {forward}`LieRingModule.compLieHom_id`: pulling back along the identity recovers the original
  action.
* {forward}`LieModuleHom.compLieHom`: pulling back a morphism preserves its underlying function,
  identities, and composition.
* {forward}`LieModule.ker_compLieHom_moduleEnd`: the kernel of the action through $`\rho` is
  $`\ker(\rho)`.
* {forward}`LieHom.mem_ker_iff_forall_apply_eq_zero`: membership in $`\ker(\rho)` can be tested
  pointwise.
* {forward}`LieModule.isFaithful_compLieHom_moduleEnd_iff` and
  {forward}`LieModule.isFaithful_compLieHom_moduleEnd_iff_ker_eq_bot`: the action through $`\rho` is
  faithful exactly when $`\rho` is injective, exactly when $`\ker(\rho) = \bot`.
-/

public section

universe u v w w₁

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieHom

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M]

/-- An element lies in the kernel of an explicit Lie representation {lean}`ρ` if and only if its
endomorphism vanishes on every vector. For a Lie module action, the corresponding criterion is
{name}`LieModule.mem_ker`. -/
theorem mem_ker_iff_forall_apply_eq_zero (ρ : L →ₗ⁅R⁆ Module.End R M) (x : L) :
    x ∈ ρ.ker ↔ ∀ m : M, ρ x m = 0 := by
  rw [LieHom.mem_ker, LinearMap.ext_iff]
  simp only [LinearMap.zero_apply]

end LieHom

namespace LieModule

section CompLieHom

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} (M : Type w₁)
variable [CommRing R] [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
variable [AddCommGroup M] [Module R M] [LieRingModule L₂ M] [LieModule R L₂ M]

/-! ### Pulling a Lie module back along a homomorphism -/

/-- The representation of a Lie module pulled back along {lean}`f : L₁ →ₗ⁅R⁆ L₂` is the composite of
the representation of the original module with {lean}`f`. -/
theorem toEnd_compLieHom (f : L₁ →ₗ⁅R⁆ L₂) :
    letI := LieRingModule.compLieHom M f
    haveI := LieModule.compLieHom (R := R) M f
    toEnd R L₁ M = (toEnd R L₂ M).comp f := by
  let _ := LieRingModule.compLieHom M f
  have _ := LieModule.compLieHom (R := R) M f
  ext x m
  rw [toEnd_apply_apply, LieHom.comp_apply, toEnd_apply_apply]
  exact LieRingModule.compLieHom_apply M f x m

/-- The kernel of the action of {lean}`L₁` on a Lie module pulled back along {lean}`f : L₁ →ₗ⁅R⁆ L₂`
is the preimage under {lean}`f` of the kernel of the action of {lean}`L₂`. -/
theorem ker_compLieHom (f : L₁ →ₗ⁅R⁆ L₂) :
    letI := LieRingModule.compLieHom M f
    haveI := LieModule.compLieHom (R := R) M f
    LieModule.ker R L₁ M = (LieModule.ker R L₂ M).comap f := by
  let _ := LieRingModule.compLieHom M f
  have _ := LieModule.compLieHom (R := R) M f
  rw [LieModule.ker, toEnd_compLieHom, LieHom.ker_comp, LieModule.ker]

/-- A Lie module pulled back along {lean}`f : L₁ →ₗ⁅R⁆ L₂` is faithful exactly when the composite of
{lean}`f` with the representation of the original module is injective. -/
theorem isFaithful_compLieHom_iff (f : L₁ →ₗ⁅R⁆ L₂) :
    letI := LieRingModule.compLieHom M f
    haveI := LieModule.compLieHom (R := R) M f
    IsFaithful R L₁ M ↔ Function.Injective (toEnd R L₂ M ∘ f) := by
  let _ := LieRingModule.compLieHom M f
  have _ := LieModule.compLieHom (R := R) M f
  rw [isFaithful_iff, toEnd_compLieHom, LieHom.coe_comp]

end CompLieHom

/-! ### Representations and Lie modules -/

section Representation

variable {R : Type u} {L : Type v} {M : Type w₁}
variable [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]

/-- *A representation is the representation of its Lie module.* Letting {lean}`L` act on {lean}`M`
through {lean}`ρ : L →ₗ⁅R⁆ Module.End R M`, the representation {name}`LieModule.toEnd` of the
resulting Lie module is {lean}`ρ` itself. -/
theorem toEnd_compLieHom_moduleEnd (ρ : L →ₗ⁅R⁆ Module.End R M) :
    letI := LieRingModule.compLieHom M ρ
    haveI := LieModule.compLieHom (R := R) M ρ
    toEnd R L M = ρ := by
  rw [toEnd_compLieHom, toEnd_module_end, LieHom.id_comp]

/-- The kernel of the action of {lean}`L` on {lean}`M` through {lean}`ρ : L →ₗ⁅R⁆ Module.End R M` is
the kernel of {lean}`ρ`. -/
theorem ker_compLieHom_moduleEnd (ρ : L →ₗ⁅R⁆ Module.End R M) :
    letI := LieRingModule.compLieHom M ρ
    haveI := LieModule.compLieHom (R := R) M ρ
    LieModule.ker R L M = ρ.ker := by
  rw [LieModule.ker, toEnd_compLieHom_moduleEnd]

/-- *The faithfulness dictionary.* The action of {lean}`L` on {lean}`M` through
{lean}`ρ : L →ₗ⁅R⁆ Module.End R M` is faithful exactly when {lean}`ρ` is injective. -/
theorem isFaithful_compLieHom_moduleEnd_iff (ρ : L →ₗ⁅R⁆ Module.End R M) :
    letI := LieRingModule.compLieHom M ρ
    haveI := LieModule.compLieHom (R := R) M ρ
    IsFaithful R L M ↔ Function.Injective ρ := by
  rw [isFaithful_iff, toEnd_compLieHom_moduleEnd]

/-- The action of {lean}`L` on {lean}`M` through {lean}`ρ : L →ₗ⁅R⁆ Module.End R M` is faithful
exactly when {lean}`ρ` has trivial kernel. -/
theorem isFaithful_compLieHom_moduleEnd_iff_ker_eq_bot (ρ : L →ₗ⁅R⁆ Module.End R M) :
    letI := LieRingModule.compLieHom M ρ
    haveI := LieModule.compLieHom (R := R) M ρ
    IsFaithful R L M ↔ ρ.ker = ⊥ := by
  rw [isFaithful_compLieHom_moduleEnd_iff, LieHom.ker_eq_bot]

end Representation

end LieModule

namespace LieRingModule

variable (R : Type u) (L : Type v) (M : Type w₁)
variable [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
variable [LieRingModule L M] [LieModule R L M]

/-- *A Lie module is the module of its representation.* Pulling the tautological action of
{lean}`Module.End R M` on {lean}`M` back along the representation {lean}`LieModule.toEnd R L M` of a
Lie module recovers the given Lie module structure. Together with
{name}`LieModule.toEnd_compLieHom_moduleEnd`, this says that the passages between representations
and Lie modules are mutually inverse. -/
theorem compLieHom_toEnd :
    LieRingModule.compLieHom M (LieModule.toEnd R L M) = ‹LieRingModule L M› := by
  -- Both structures have the bracket `⁅x, m⁆`: the pulled-back bracket is `toEnd R L M x m`,
  -- which is `⁅x, m⁆` by the definition of `LieModule.toEnd` (`LieModule.toEnd_apply_apply` is
  -- proved by `rfl`); the remaining fields are propositions, so structure eta closes the goal.
  rfl

/-- Pulling a Lie ring module back along {name}`LieHom.id` recovers the original action. -/
@[simp]
theorem compLieHom_id {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [LieRingModule L M] :
    compLieHom M (LieHom.id : L →ₗ⁅R⁆ L) = ‹LieRingModule L M› :=
  rfl

end LieRingModule

namespace LieModuleHom

section CompLieHom

variable {R L₁ L₂ M N P : Type*} [CommRing R]
variable [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
variable [AddCommGroup M] [Module R M] [LieRingModule L₂ M]
variable [AddCommGroup N] [Module R N] [LieRingModule L₂ N]
variable [AddCommGroup P] [Module R P] [LieRingModule L₂ P]

/-- Pull a Lie module morphism back along {lean}`f`, keeping its underlying linear map. -/
def compLieHom (φ : M →ₗ⁅R,L₂⁆ N) (f : L₁ →ₗ⁅R⁆ L₂) :
    @LieModuleHom R L₁ M N _ _ _ _ _ _
      (LieRingModule.compLieHom M f) (LieRingModule.compLieHom N f) :=
  letI := LieRingModule.compLieHom M f
  letI := LieRingModule.compLieHom N f
  { __ := φ.toLinearMap
    map_lie' := fun {x m} ↦ φ.map_lie (f x) m }

/-- Pullback along {lean}`f` leaves the underlying function of a Lie module morphism unchanged. -/
@[simp]
theorem coe_compLieHom (φ : M →ₗ⁅R,L₂⁆ N) (f : L₁ →ₗ⁅R⁆ L₂) : ⇑(φ.compLieHom f) = φ := by rfl

/-- Pullback along {lean}`f` preserves the identity morphism of {lean}`M`. -/
@[simp]
theorem compLieHom_id (f : L₁ →ₗ⁅R⁆ L₂) :
    (LieModuleHom.id : M →ₗ⁅R,L₂⁆ M).compLieHom f =
      @LieModuleHom.id R L₁ M _ _ _ _ (LieRingModule.compLieHom M f) := by
  refine DFunLike.ext _ _ fun m ↦ ?_
  simp only [coe_compLieHom, LieModuleHom.id_apply]

/-- Pullback along {lean}`f` preserves composition of Lie module morphisms. -/
@[simp]
theorem compLieHom_comp (ψ : N →ₗ⁅R,L₂⁆ P) (φ : M →ₗ⁅R,L₂⁆ N) (f : L₁ →ₗ⁅R⁆ L₂) :
    (ψ.comp φ).compLieHom f =
      @LieModuleHom.comp R L₁ M N P _ _ _ _ _ _ _ _
        (LieRingModule.compLieHom M f) (LieRingModule.compLieHom N f)
        (LieRingModule.compLieHom P f) (ψ.compLieHom f) (φ.compLieHom f) := by
  refine DFunLike.ext _ _ fun m ↦ ?_
  simp only [coe_compLieHom, LieModuleHom.comp_apply]

end CompLieHom

end LieModuleHom
