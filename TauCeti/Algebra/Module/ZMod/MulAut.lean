/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.ZMod
import scripts.DocRoles

set_option doc.verso true

/-!
# Automorphisms of a monoid whose additive copy is a $`\mathbb{Z}/n\mathbb{Z}`-module

Let $`Q` be a commutative monoid whose additive copy {forward_lean}`Additive Q` is a
{forward_lean}`ZMod n`-module, for instance an elementary abelian $`p`-group viewed as an
$`\mathbb{F}_p`-vector space through {name}`AddCommGroup.zmodModule`. The module structure already
supplies additive inverses, so a group instance on $`Q` is not needed. Every additive endomorphism
of a {forward_lean}`ZMod n`-module is {forward_lean}`ZMod n`-linear ({name}`ZMod.map_smul`), so the
group automorphisms of $`Q` are exactly the {forward_lean}`ZMod n`-linear automorphisms of
{forward_lean}`Additive Q`. This file records that identification as an isomorphism of groups;
composed with a basis it presents the automorphism group of a finite elementary abelian $`p`-group
as a general linear group over $`\mathbb{F}_p`.

## Main definitions

* {forward}`TauCeti.mulAutEquivZModLinearEquiv`: the group isomorphism
  $`\operatorname{MulAut}(Q) \simeq_{*} (\operatorname{Additive}(Q) \simeq_{\operatorname{ZMod}(n)} \operatorname{Additive}(Q))`,
  the second equivalence being $`\operatorname{ZMod}(n)`-linear.
-/

public section

namespace TauCeti

variable (n : ℕ) (Q : Type*) [CommMonoid Q] [Module (ZMod n) (Additive Q)]

/-- *Monoid automorphisms are linear automorphisms.* For a commutative monoid {lean}`Q` whose
additive copy is a {lean}`ZMod n`-module, an automorphism of {lean}`Q`, read additively, is a
{lean}`ZMod n`-linear automorphism of {lean}`Additive Q`, and every linear automorphism arises this
way. -/
def mulAutEquivZModLinearEquiv : MulAut Q ≃* (Additive Q ≃ₗ[ZMod n] Additive Q) where
  toFun σ := (MulEquiv.toAdditive σ).toLinearEquiv (by
    let := Module.addCommMonoidToAddCommGroup (ZMod n) (M := Additive Q)
    exact ZMod.map_smul (MulEquiv.toAdditive σ))
  invFun e := MulEquiv.toAdditive.symm e.toAddEquiv
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {n Q}

/-- The linear automorphism attached to {lean}`σ` acts on {lean}`Additive Q` as {lean}`σ` acts on
{lean}`Q`. -/
@[simp]
theorem mulAutEquivZModLinearEquiv_apply (σ : MulAut Q) (x : Additive Q) :
    mulAutEquivZModLinearEquiv n Q σ x = Additive.ofMul (σ x.toMul) :=
  (rfl)

/-- The group automorphism attached to a linear automorphism {lean}`e` acts on {lean}`Q` as
{lean}`e` acts on {lean}`Additive Q`. -/
@[simp]
theorem mulAutEquivZModLinearEquiv_symm_apply (e : Additive Q ≃ₗ[ZMod n] Additive Q) (x : Q) :
    (mulAutEquivZModLinearEquiv n Q).symm e x = (e (Additive.ofMul x)).toMul :=
  (rfl)

end TauCeti
