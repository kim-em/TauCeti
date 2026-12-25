/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L0.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Order and lattice structure on $`L^0(\mu; E)`

Pointwise almost-everywhere order and lattice operations on the type of almost-everywhere equal
classes of functions from $`\Omega` to $`E` with respect to $`\mu` ({name}`MeasureTheory.AEEqFun`)
transfer along {name}`TauCeti.L0.toAEEqFun` to {name}`TauCeti.L0` for an arbitrary measure $`\mu`.

## Main declarations

* {forward}`TauCeti.L0.instPreorder`, {forward}`TauCeti.L0.instPartialOrder`: almost-everywhere
  pointwise order on $`L_0 E \mu`, characterized by {forward}`TauCeti.L0.coeFn_le` and
  {forward}`TauCeti.L0.ofFun_le_ofFun`.
* {forward}`TauCeti.L0.instSemilatticeSup`, {forward}`TauCeti.L0.instSemilatticeInf`,
  {forward}`TauCeti.L0.instLattice`: pointwise join-semilattice, meet-semilattice, and lattice
  structures on $`L_0 E \mu` when $`E` has continuous semilattice or lattice operations.
-/

public noncomputable section

open MeasureTheory

namespace TauCeti.L0

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [TopologicalSpace E]

/-- Almost-everywhere pointwise preorder on {lean}`L0 E μ`, lifted from {lean}`Ω →ₘ[μ] E`. -/
instance instPreorder [Preorder E] : Preorder (L0 E μ) :=
  Preorder.lift toAEEqFun

/-- Order on {lean}`L0 E μ` is the almost-everywhere pointwise order inherited from
{lean}`Ω →ₘ[μ] E`. -/
theorem le_def [Preorder E] {f g : L0 E μ} : f ≤ g ↔ f.toAEEqFun ≤ g.toAEEqFun :=
  (Iff.rfl)

/-- Order between constructed random variables is almost-everywhere pointwise order. -/
@[simp]
theorem ofFun_le_ofFun [Preorder E] {f g : Ω → E} {hf : AEStronglyMeasurable f μ}
    {hg : AEStronglyMeasurable g μ} :
    ofFun f hf ≤ ofFun g hg ↔ f ≤ᵐ[μ] g := by
  rw [le_def, toAEEqFun_ofFun, toAEEqFun_ofFun]
  exact AEEqFun.mk_le_mk hf hg

/-- Order in {lean}`L0 E μ` is equivalent to almost-everywhere pointwise order of representatives.
-/
theorem coeFn_le [Preorder E] {f g : L0 E μ} : (f : Ω → E) ≤ᵐ[μ] g ↔ f ≤ g := by
  rw [le_def, ← AEEqFun.coeFn_le]

/-- Almost-everywhere pointwise partial order on {lean}`L0 E μ`, lifted from {lean}`Ω →ₘ[μ] E`. -/
instance instPartialOrder [PartialOrder E] : PartialOrder (L0 E μ) :=
  PartialOrder.lift toAEEqFun toAEEqFun_injective

/-- Pointwise join-semilattice structure on {lean}`L0 E μ`, inherited from {lean}`Ω →ₘ[μ] E`. -/
instance instSemilatticeSup [SemilatticeSup E] [ContinuousSup E] : SemilatticeSup (L0 E μ) where
  sup f g := ⟨f.toAEEqFun ⊔ g.toAEEqFun⟩
  le_sup_left f g := AEEqFun.le_sup_left f.toAEEqFun g.toAEEqFun
  le_sup_right f g := AEEqFun.le_sup_right f.toAEEqFun g.toAEEqFun
  sup_le _ _ _ hf hg := AEEqFun.sup_le _ _ _ hf hg

/-- Forgetting the wrapper preserves suprema. -/
@[simp]
theorem toAEEqFun_sup [SemilatticeSup E] [ContinuousSup E] (f g : L0 E μ) :
    (f ⊔ g).toAEEqFun = f.toAEEqFun ⊔ g.toAEEqFun :=
  (rfl)

/-- Representative of $`f \sqcup g` in {lean}`L0 E μ` agrees with {lean}`fun x ↦ f x ⊔ g x` almost
everywhere. -/
theorem coeFn_sup [SemilatticeSup E] [ContinuousSup E] (f g : L0 E μ) :
    ((f ⊔ g : L0 E μ) : Ω → E) =ᵐ[μ] fun x ↦ f x ⊔ g x :=
  AEEqFun.coeFn_sup f.toAEEqFun g.toAEEqFun

/-- Constructing random variables commutes with suprema. -/
@[simp]
theorem ofFun_sup_ofFun [SemilatticeSup E] [ContinuousSup E] (f g : Ω → E)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ofFun f hf ⊔ ofFun g hg = ofFun (f ⊔ g) (hf.sup hg) := by
  refine ext ((coeFn_sup _ _).trans ?_)
  filter_upwards [coeFn_ofFun f hf, coeFn_ofFun g hg, coeFn_ofFun (f ⊔ g) (hf.sup hg)] with
    x hfx hgx hfgx
  rw [hfx, hgx, hfgx, Pi.sup_apply]

/-- Pointwise meet-semilattice structure on {lean}`L0 E μ`, inherited from {lean}`Ω →ₘ[μ] E`. -/
instance instSemilatticeInf [SemilatticeInf E] [ContinuousInf E] : SemilatticeInf (L0 E μ) where
  inf f g := ⟨f.toAEEqFun ⊓ g.toAEEqFun⟩
  inf_le_left f g := AEEqFun.inf_le_left f.toAEEqFun g.toAEEqFun
  inf_le_right f g := AEEqFun.inf_le_right f.toAEEqFun g.toAEEqFun
  le_inf _ _ _ hf hg := AEEqFun.le_inf _ _ _ hf hg

/-- Forgetting the wrapper preserves infima. -/
@[simp]
theorem toAEEqFun_inf [SemilatticeInf E] [ContinuousInf E] (f g : L0 E μ) :
    (f ⊓ g).toAEEqFun = f.toAEEqFun ⊓ g.toAEEqFun :=
  (rfl)

/-- Representative of $`f \sqcap g` in {lean}`L0 E μ` agrees with {lean}`fun x ↦ f x ⊓ g x` almost
everywhere. -/
theorem coeFn_inf [SemilatticeInf E] [ContinuousInf E] (f g : L0 E μ) :
    ((f ⊓ g : L0 E μ) : Ω → E) =ᵐ[μ] fun x ↦ f x ⊓ g x :=
  AEEqFun.coeFn_inf f.toAEEqFun g.toAEEqFun

/-- Constructing random variables commutes with infima. -/
@[simp]
theorem ofFun_inf_ofFun [SemilatticeInf E] [ContinuousInf E] (f g : Ω → E)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ofFun f hf ⊓ ofFun g hg = ofFun (f ⊓ g) (hf.inf hg) := by
  refine ext ((coeFn_inf _ _).trans ?_)
  filter_upwards [coeFn_ofFun f hf, coeFn_ofFun g hg, coeFn_ofFun (f ⊓ g) (hf.inf hg)] with
    x hfx hgx hfgx
  rw [hfx, hgx, hfgx, Pi.inf_apply]

/-- Lattice structure on {lean}`L0 E μ`, combining the pointwise join- and meet-semilattice
structures. -/
instance instLattice [Lattice E] [TopologicalLattice E] : Lattice (L0 E μ) where

end TauCeti.L0
