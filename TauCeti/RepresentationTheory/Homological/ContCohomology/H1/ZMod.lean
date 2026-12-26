/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZMod.SMulCommClass
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module
public import TauCeti.Topology.Algebra.ConstMulAction.ZMod
public import TauCeti.Topology.Algebra.ContinuousZModDual
import scripts.DocRoles

set_option doc.verso true

/-!
# The {forward_lean}`ZMod n`-module structure on $`H^1` and its continuous-dual interpretation

For a topological group $`G` acting continuously on a {forward_lean}`ZMod n`-module $`A`, the
quotient $`H^1(G, A) = Z^1/B^1` carries a {forward_lean}`ZMod n`-module structure: a scalar acts on
the class of a cocycle as on the cocycle. This is the {forward_lean}`ZMod n` case of the $`R`-module
structure {name}`TauCeti.ContCohomology.H1.instModule`, available because the scalars of
{forward_lean}`ZMod n` act through integer multiples, so they commute with every action
({name}`TauCeti.ZMod.smulCommClass'`) and act continuously
({name}`TauCeti.ZMod.continuousConstSMul`). It needs no profiniteness and no pro-$`p` hypothesis: it
holds for every $`n` and every continuous action.

When the action is trivial, a continuous $`1`-cocycle is a continuous character, so
{name}`TauCeti.ContCohomology.H1EquivOfSmulEqSelf` identifies $`H^1(G, \operatorname{ZMod}(n))`
additively with the continuous character group, and {forward}`TauCeti.h1EquivContinuousZModDual`
upgrades that to an isomorphism of {forward_lean}`ZMod n`-modules with the continuous
{forward_lean}`ZMod n`-dual {forward}`TauCeti.continuousZModDual` of $`n` and $`G` that the module
structure makes meaningful. The modulus $`n` is arbitrary, so this is a statement about modules;
when $`n` is prime, {forward_lean}`ZMod n` is a field and the statement is one about vector spaces.
The two application lemmas {forward}`TauCeti.h1EquivContinuousZModDual_apply_mk` and
{forward}`TauCeti.h1EquivContinuousZModDual_symm_apply` compute the isomorphism in both directions,
so the identification is usable without unfolding it.

Taking $`n` to be a prime $`p` and $`G` a pro-$`p` group makes this the coefficient-level input to
the $`H^1` interpretation of such a group: the pro-$`p` consequence, the identification of
$`H^1(G, \mathbb{F}_p)` with the continuous $`\mathbb{F}_p`-dual of the Frattini quotient and the
transfer of Burnside's basis theorem, is in
{module -checked}`TauCeti.Topology.Algebra.Group.Profinite.ProP.H1Dual`.

## Main definitions

* {forward}`TauCeti.h1EquivContinuousZModHom`: for a trivial action, $`H^1(G, A)` is the module of
  continuous homomorphisms from $`G` to the additive group of $`A`.
* {forward}`TauCeti.h1EquivContinuousZModDual`: for a trivial action,
  $`H^1(G, \operatorname{ZMod}(n))` is the continuous {forward_lean}`ZMod n`-dual
  {forward}`TauCeti.continuousZModDual` of $`n` and $`G`, as {forward_lean}`ZMod n`-modules.

## Main results

* {forward}`TauCeti.h1EquivContinuousZModDual_apply_mk`: the class of a continuous $`1`-cocycle is
  sent to the character it defines.
* {forward}`TauCeti.h1EquivContinuousZModDual_symm_apply`: a continuous character is sent to the
  class of the $`1`-cocycle it defines.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, Section 2.8.
* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, (3.9.1).
-/

public section

namespace TauCeti

open ContCohomology

universe u v

-- For prime `p`, `AddCommGroup (ZMod p)` is also derivable from `[IsSimpleAddGroup (ZMod p)]
-- [AddGroup.IsNilpotent (ZMod p)]`; that structure is not reducibly the ring one, so the
-- `DistribMulAction G (ZMod p)` hypothesis below would not match what `H1` expects. Preferring the
-- ring path locally keeps a single additive structure on `ZMod p` in every statement here.
attribute [local instance 2000] Ring.toAddCommGroup

section ContinuousHom

variable {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type v} [AddCommGroup A] [Module (ZMod n) A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [DistribMulAction G A] [ContinuousSMul G A]
  (htriv : ∀ (g : G) (a : A), g • a = a)

include htriv

/-- For a trivial action on a {lean}`ZMod n`-module {lean}`A`, first cohomology is the
{lean}`ZMod n`-module of continuous homomorphisms from {lean}`G` to the additive group of {lean}`A`.
-/
noncomputable def h1EquivContinuousZModHom :
    H1 G A ≃ₗ[ZMod n] Additive (G →ₜ* Multiplicative A) :=
  (H1EquivOfSmulEqSelf htriv).toLinearEquiv
    (ZMod.map_smul (H1EquivOfSmulEqSelf htriv))

/-- The underlying additive equivalence of {name}`h1EquivContinuousZModHom` is
{name}`H1EquivOfSmulEqSelf`. -/
@[simp]
theorem h1EquivContinuousZModHom_apply (x : H1 G A) :
    h1EquivContinuousZModHom (n := n) htriv x = H1EquivOfSmulEqSelf htriv x :=
  congrFun (AddEquiv.coe_toLinearEquiv (H1EquivOfSmulEqSelf htriv)
    (ZMod.map_smul (H1EquivOfSmulEqSelf htriv))) x

/-- Applying {name}`H1EquivOfSmulEqSelf` to the inverse of the linear equivalence recovers the
continuous homomorphism. -/
@[simp]
theorem H1EquivOfSmulEqSelf_h1EquivContinuousZModHom_symm_apply
    (f : Additive (G →ₜ* Multiplicative A)) :
    H1EquivOfSmulEqSelf htriv
      ((h1EquivContinuousZModHom (n := n) htriv).symm f) = f := by
  rw [← h1EquivContinuousZModHom_apply (n := n) htriv,
    LinearEquiv.apply_symm_apply]

end ContinuousHom

section ContinuousDual

variable {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [DistribMulAction G (ZMod n)]
  [ContinuousSMul G (ZMod n)] (htriv : ∀ (g : G) (m : ZMod n), g • m = m)

include htriv

/-- *$`H^1(G, \operatorname{ZMod}(n))` is the continuous {lean}`ZMod n`-dual of {lean}`G`.* A class
of $`H^1(G, \operatorname{ZMod}(n))` is sent to the continuous homomorphism
{lean}`G → Multiplicative (ZMod n)` that its cocycle defines, which for trivial coefficients is that
cocycle itself, as an isomorphism of {lean}`ZMod n`-modules. -/
noncomputable def h1EquivContinuousZModDual :
    H1 G (ZMod n) ≃ₗ[ZMod n] continuousZModDual n G :=
  h1EquivContinuousZModHom (n := n) htriv

/-- The continuous-dual equivalence has the same underlying map as
{name}`H1EquivOfSmulEqSelf`. -/
@[simp]
theorem h1EquivContinuousZModDual_apply (x : H1 G (ZMod n)) :
    h1EquivContinuousZModDual htriv x = H1EquivOfSmulEqSelf htriv x :=
  h1EquivContinuousZModHom_apply htriv x

/-- The image of a class of $`H^1(G, \operatorname{ZMod}(n))` is the character its cocycle defines:
evaluated at {lean}`g` it is the cocycle's value at {lean}`g`, read in the multiplicative encoding
of {lean}`ZMod n`. -/
theorem h1EquivContinuousZModDual_apply_mk (f : Z1 G (ZMod n)) (g : G) :
    Additive.toMul (h1EquivContinuousZModDual htriv (f : H1 G (ZMod n))) g
      = Multiplicative.ofAdd ((f : G → ZMod n) g) := by
  simp [h1EquivContinuousZModDual]

/-- The inverse image of a continuous character is the class of the $`1`-cocycle it defines. -/
@[simp]
theorem h1EquivContinuousZModDual_symm_apply (φ : continuousZModDual n G) :
    (h1EquivContinuousZModDual htriv).symm φ
      = ((Z1EquivOfSmulEqSelf htriv).symm φ : H1 G (ZMod n)) :=
  -- `h1EquivContinuousZModDual` is `H1EquivOfSmulEqSelf` read as a `ZMod n`-module isomorphism,
  -- so the inverse of the former is the inverse of the latter.
  (congrFun (AddEquiv.coe_toLinearEquiv_symm (H1EquivOfSmulEqSelf htriv)
      (ZMod.map_smul (H1EquivOfSmulEqSelf htriv))) φ).trans
    (H1EquivOfSmulEqSelf_symm_apply htriv φ)

end ContinuousDual

end TauCeti
