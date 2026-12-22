/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AlternatingMap
public import TauCeti.Algebra.Lie.ExteriorPower
import scripts.DocRoles

set_option doc.verso true

/-!
# The exterior powers of a Lie module

A Lie algebra $`L` acting on a module $`M` acts on each exterior power $`\bigwedge^k M` by
derivations: $`x` acts on a decomposable wedge one factor at a time,
$`[x, m_1 \wedge \cdots \wedge m_k] = \sum_i m_1 \wedge \cdots \wedge [x, m_i] \wedge \cdots \wedge m_k`.
This is the action {forward_lean}`exteriorPower.lieMap k (LieModule.toEnd R L M x)`
of the endomorphism $`[x, -]` of $`M`. It is a scoped instance, like the action
{name}`ExteriorAlgebra.LieAction.instLieRingModule` on the whole exterior algebra: an exterior power
can carry other $`L`-module structures.

The universal property of $`\bigwedge^k M` is $`L`-equivariant:
{name}`exteriorPower.alternatingMapLinearEquiv` is an isomorphism of Lie modules from the
alternating maps $`M^k \to N` to the linear maps $`\bigwedge^k M \to N`
({forward}`exteriorPower.LieAction.alternatingMapLieModuleEquiv`). So the homomorphisms of Lie
modules $`\bigwedge^k M \to N` are the $`L`-invariant alternating maps.

## Main definitions

* {forward}`exteriorPower.LieAction.instLieRingModule`,
  {forward}`exteriorPower.LieAction.instLieModule`: the scoped Lie module structure of
  $`\bigwedge^k M`.
* {forward}`exteriorPower.LieAction.alternatingMapLieModuleEquiv`: the universal property of
  $`\bigwedge^k M` as an isomorphism of Lie modules.

## Main results

* {forward}`exteriorPower.LieAction.lie_ιMulti`: the action on a decomposable wedge.

## References

* J. Dixmier, _Enveloping Algebras_, §1.2.14.
-/

public section

namespace exteriorPower.LieAction

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
  (L : Type*) [LieRing L] [LieAlgebra R L] [LieRingModule L M] [LieModule R L M] (k : ℕ)

/-- *The exterior powers of a Lie module.* {lean}`L` acts on $`\bigwedge^k M` through the
derivations {name}`exteriorPower.lieMap` in degree $`k` of {name}`LieModule.toEnd` applied to $`R`,
$`L`, $`M` and $`x` extending its action on {lean}`M`. Scoped, like
{name}`ExteriorAlgebra.LieAction.instLieRingModule`: an exterior power can carry other
{lean}`L`-module structures. -/
noncomputable scoped instance instLieRingModule : LieRingModule L (⋀[R]^k M) :=
  LieRingModule.compLieHom _ ((exteriorPower.lieMap k).comp (LieModule.toEnd R L M))

/-- The exterior powers of a Lie module are Lie modules over the base ring. -/
noncomputable scoped instance instLieModule : LieModule R L (⋀[R]^k M) :=
  LieModule.compLieHom _ _

variable {R M L k}

/-- The action of {lean}`x` on $`\bigwedge^k M` is the action of the endomorphism $`[x, -]` of
{lean}`M`. -/
theorem lie_def (x : L) (y : ⋀[R]^k M) :
    ⁅x, y⁆ = exteriorPower.lieMap k (LieModule.toEnd R L M x) y :=
  rfl

/-- {lean}`L` acts on a decomposable wedge one factor at a time. -/
@[simp]
theorem lie_ιMulti (x : L) (v : Fin k → M) :
    ⁅x, exteriorPower.ιMulti R k v⁆ =
      ∑ i, exteriorPower.ιMulti R k (Function.update v i ⁅x, v i⁆) := by
  simp [lie_def]

variable {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- *The universal property of $`\bigwedge^k M` is an isomorphism of Lie modules* from the
alternating maps $`M^k \to N` to the linear maps $`\bigwedge^k M \to N`: the linear map of the
bracket of $`x` with an alternating map is the bracket of $`x` with its linear map. The underlying
linear equivalence is {name}`exteriorPower.alternatingMapLinearEquiv`. -/
noncomputable def alternatingMapLieModuleEquiv :
    (M [⋀^Fin k]→ₗ[R] N) ≃ₗ⁅R,L⁆ (⋀[R]^k M →ₗ[R] N) :=
  { exteriorPower.alternatingMapLinearEquiv with
    map_lie' := by
      intros
      ext
      simp }

@[simp]
theorem alternatingMapLieModuleEquiv_apply (ω : M [⋀^Fin k]→ₗ[R] N) :
    alternatingMapLieModuleEquiv (L := L) ω = exteriorPower.alternatingMapLinearEquiv ω :=
  (rfl)

@[simp]
theorem alternatingMapLieModuleEquiv_symm_apply (g : ⋀[R]^k M →ₗ[R] N) :
    (alternatingMapLieModuleEquiv (L := L)).symm g =
      exteriorPower.alternatingMapLinearEquiv.symm g :=
  (rfl)

end exteriorPower.LieAction
