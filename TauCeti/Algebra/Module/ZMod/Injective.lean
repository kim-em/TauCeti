/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.Algebra.Module.Injective.PrincipalIdealRing
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\mathbb{Z}/n\mathbb{Z}` is an injective module over itself

For $`n \ne 0` the ring $`\mathbb{Z}/n\mathbb{Z}` is self-injective: every
$`\mathbb{Z}/n\mathbb{Z}`-linear map from an ideal of $`\mathbb{Z}/n\mathbb{Z}` to
$`\mathbb{Z}/n\mathbb{Z}` extends to the whole ring, which is Baer's criterion ({name}`Module.Baer`)
for the module $`\mathbb{Z}/n\mathbb{Z}` over itself. Consequently
$`\operatorname{Hom}(-, \mathbb{Z}/n\mathbb{Z})` is exact on the abelian groups killed by $`n`,
which is what makes the dual $`M \mapsto \operatorname{Hom}(M, \mathbb{Z}/n\mathbb{Z})` of a finite
abelian group of exponent dividing $`n` behave like the dual of a vector space; the duality
statements for the finite $`\mathbb{Z}/p^i[G]`-modules of a profinite group rest on this.

The ring $`\mathbb{Z}/n\mathbb{Z}` is the quotient of the principal ideal domain $`\mathbb{Z}` by
the nonzero ideal $`(n)` ({name}`Int.quotientSpanNatEquivZMod`), so this is the special case
{name}`Module.Injective.quotient_self` of the self-injectivity of a principal ideal domain modulo a
nonzero ideal, transported along that ring isomorphism by Mathlib's
{name}`Module.Injective.of_ringEquiv`. The hypothesis $`n \ne 0` is necessary: $`\mathbb{Z}` is not
injective over itself, since the map $`2\mathbb{Z} \to \mathbb{Z}`, $`2 \mapsto 1`, does not extend.

## Main results

* {forward}`Module.Baer.zmod_self`: $`\mathbb{Z}/n\mathbb{Z}` satisfies Baer's criterion over
  itself, for $`n \ne 0`.
* {forward}`Module.Baer.of_addEquiv_zmod`: a $`\mathbb{Z}/n\mathbb{Z}`-module isomorphic to
  $`\mathbb{Z}/n\mathbb{Z}` as an additive group satisfies Baer's criterion, for $`n \ne 0`.
* {forward}`Module.Baer.exists_module_of_addEquiv_zmod`: an additive group isomorphic to
  $`\mathbb{Z}/n\mathbb{Z}` carries a $`\mathbb{Z}/n\mathbb{Z}`-module structure satisfying Baer's
  criterion, for $`n \ne 0`.
-/

public section

/-- *$`\mathbb{Z}/n\mathbb{Z}` is self-injective*, in the form of Baer's criterion: for $`n \ne 0`,
every {lean}`ZMod n`-linear map from an ideal of {lean}`ZMod n` to {lean}`ZMod n` extends to a
linear map on {lean}`ZMod n`. By {name}`Module.Baer.extension_property`, every {lean}`ZMod n`-linear
map into {lean}`ZMod n` then extends along any injective linear map of {lean}`ZMod n`-modules. This
is {name}`Module.Injective.quotient_self` for $`\mathbb{Z} / (n)`, transported along
{name}`Int.quotientSpanNatEquivZMod`. -/
theorem Module.Baer.zmod_self (n : ℕ) [NeZero n] : Module.Baer (ZMod n) (ZMod n) :=
  have := Module.Injective.quotient_self (I := Ideal.span {(n : ℤ)}) <| by
    simpa only [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero] using NeZero.ne n
  .of_injective <| .of_ringEquiv (Int.quotientSpanNatEquivZMod n)
    (Int.quotientSpanNatEquivZMod n).toSemilinearEquiv

/-- *A $`\mathbb{Z}/n\mathbb{Z}`-module additively isomorphic to $`\mathbb{Z}/n\mathbb{Z}` is
self-injective*: for $`n \ne 0`, a {lean}`ZMod n`-module {lean}`W` with an additive isomorphism
{lean}`W ≃+ ZMod n` satisfies Baer's criterion over {lean}`ZMod n`. Every additive homomorphism of
{lean}`ZMod n`-modules is linear, so the isomorphism transports {name}`Module.Baer.zmod_self`. -/
theorem Module.Baer.of_addEquiv_zmod {n : ℕ} [NeZero n] {W : Type*} [AddCommGroup W]
    [Module (ZMod n) W] (e : W ≃+ ZMod n) : Module.Baer (ZMod n) W :=
  Module.Baer.of_equiv (e.symm.toLinearEquiv fun c x => ZMod.map_smul _ c x)
    (Module.Baer.zmod_self n)

/-- *An additive group isomorphic to $`\mathbb{Z}/n\mathbb{Z}` is a self-injective
$`\mathbb{Z}/n\mathbb{Z}`-module*: for $`n \ne 0`, an additive group {lean}`W` with
{lean}`W ≃+ ZMod n` is killed by {lean}`n`, so it carries a {lean}`ZMod n`-module structure
({name}`AddCommGroup.zmodModule`), and for it {lean}`W` satisfies Baer's criterion over
{lean}`ZMod n` ({name}`Module.Baer.of_addEquiv_zmod`). -/
theorem Module.Baer.exists_module_of_addEquiv_zmod {n : ℕ} [NeZero n] {W : Type*}
    [AddCommGroup W] (e : W ≃+ ZMod n) : ∃ _ : Module (ZMod n) W, Module.Baer (ZMod n) W :=
  let : Module (ZMod n) W := AddCommGroup.zmodModule fun x ↦ e.injective <| by
    rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  ⟨this, Module.Baer.of_addEquiv_zmod e⟩
