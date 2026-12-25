/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Max
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoints of endpoint-preserving monotone maps on finite linear orders

Every top-preserving monotone map $`f : \alpha \to o \beta` from a finite linear order $`\alpha`
with top into a preorder $`\beta` with top and decidable $`\le` admits a left adjoint
{forward}`OrderHom.leftAdjoint` applied to $`f` and $`hf`, a monotone map $`\beta \to_o \alpha`,
given at $`y` by the least $`x` with $`y \le f x`. When both orders have a bottom element,
{forward}`OrderHom.leftAdjoint` applied to $`f` and $`hf` automatically preserves $`\bot`. Dually,
every bottom-preserving monotone map $`g : \beta \to o \alpha` from a finite linear order $`\beta`
with bottom into a preorder $`\alpha` with bottom and decidable $`\le` admits a right adjoint
{forward}`OrderHom.rightAdjoint` applied to $`g` and $`hg`, a monotone map $`\alpha \to_o \beta`,
given at $`x` by the greatest $`y` with $`g y \le x`. When both orders have a top element,
{forward}`OrderHom.rightAdjoint` applied to $`g` and $`hg` automatically preserves $`\top`.

On finite bounded linear orders these two constructions are mutually inverse and contravariantly
functorial ({forward}`OrderHom.leftAdjoint_comp`, {forward}`OrderHom.rightAdjoint_comp`), yielding
the duality between top-preserving and bottom-preserving monotone maps. Moreover, if $`f` also
preserves $`\bot` (resp. $`g` also preserves $`\top`), then {forward}`OrderHom.leftAdjoint` of $`f`
reflects $`\bot` ({forward}`OrderHom.leftAdjoint_eq_bot_iff`,
{forward}`OrderHom.leftAdjoint_ne_bot`) and {forward}`OrderHom.rightAdjoint` of $`g` reflects
$`\top` ({forward}`OrderHom.rightAdjoint_eq_top_iff`, {forward}`OrderHom.rightAdjoint_ne_top`).

## Main declarations

* {forward}`OrderHom.leftAdjoint`: the left adjoint of a top-preserving monotone map from a finite
  linear order.
* {forward}`OrderHom.rightAdjoint`: the right adjoint of a bottom-preserving monotone map from a
  finite linear order.
* {forward}`OrderHom.galoisConnection_leftAdjoint`,
  {forward}`OrderHom.galoisConnection_rightAdjoint`: the defining Galois connections.
* {forward}`OrderHom.rightAdjoint_leftAdjoint`, {forward}`OrderHom.leftAdjoint_rightAdjoint`: the
  mutual inverse laws on finite bounded linear orders.
-/

public section

namespace OrderHom

section LeftAdjoint

variable {α β : Type*} [LinearOrder α] [Fintype α] [OrderTop α] [Preorder β] [OrderTop β]
  [DecidableLE β]

private def leftAdjointFun (f : α →o β) (hf : f ⊤ = ⊤) (y : β) : α :=
  (Finset.univ.filter (fun x : α ↦ y ≤ f x)).min'
    ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf ▸ le_top⟩⟩

private theorem leftAdjointFun_gc (f : α →o β) (hf : f ⊤ = ⊤) :
    GaloisConnection (leftAdjointFun f hf) f := by
  intro y x
  constructor
  · intro h
    have hmem := Finset.min'_mem (Finset.univ.filter (fun z : α ↦ y ≤ f z))
      ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf ▸ le_top⟩⟩
    exact (Finset.mem_filter.mp hmem).2.trans (f.monotone h)
  · intro h
    exact Finset.min'_le (Finset.univ.filter fun z : α ↦ y ≤ f z) x
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- The left adjoint $`\beta \to o \alpha` of a top-preserving monotone map
$`f : \alpha \to o \beta` from a finite linear order with top. -/
def leftAdjoint (f : α →o β) (hf : f ⊤ = ⊤) : β →o α where
  toFun := leftAdjointFun f hf
  monotone' := (leftAdjointFun_gc f hf).monotone_l

/-- The Galois connection {lean}`f.leftAdjoint hf` $`\dashv` {lean}`f`. -/
theorem galoisConnection_leftAdjoint (f : α →o β) (hf : f ⊤ = ⊤) :
    GaloisConnection (f.leftAdjoint hf) f :=
  leftAdjointFun_gc f hf

/-- Inequality characterization of the left adjoint: {lean}`f.leftAdjoint hf y ≤ x ↔ y ≤ f x`. -/
@[simp]
theorem leftAdjoint_le_iff (f : α →o β) (hf : f ⊤ = ⊤) {y : β} {x : α} :
    f.leftAdjoint hf y ≤ x ↔ y ≤ f x :=
  f.galoisConnection_leftAdjoint hf y x

/-- The left adjoint of a top-preserving map automatically preserves $`\bot` when both orders have
bottom elements. -/
@[simp]
theorem leftAdjoint_bot [OrderBot α] [OrderBot β] (f : α →o β) (hf : f ⊤ = ⊤) :
    f.leftAdjoint hf ⊥ = ⊥ :=
  (f.galoisConnection_leftAdjoint hf).l_bot

/-- Uniqueness of {name}`OrderHom.leftAdjoint` from a Galois connection. -/
theorem leftAdjoint_eq_of_galoisConnection {f : α →o β} (hf : f ⊤ = ⊤) {l : β →o α}
    (hl : GaloisConnection l f) : f.leftAdjoint hf = l :=
  OrderHom.ext _ _ <| funext fun _ ↦
    (f.galoisConnection_leftAdjoint hf).l_unique hl fun _ ↦ rfl

end LeftAdjoint

/-- The left adjoint of the identity monotone map is the identity. -/
@[simp]
theorem leftAdjoint_id {α : Type*} [LinearOrder α] [Fintype α] [OrderTop α] :
    (OrderHom.id : α →o α).leftAdjoint rfl = OrderHom.id :=
  leftAdjoint_eq_of_galoisConnection rfl GaloisConnection.id

/-- Contravariant functoriality of {name}`OrderHom.leftAdjoint`: for top-preserving maps {lean}`f`
and {lean}`g`, {lean}`(g.comp f).leftAdjoint` equals
{lean}`(f.leftAdjoint hf).comp (g.leftAdjoint hg)`. -/
@[simp]
theorem leftAdjoint_comp {α β γ : Type*} [LinearOrder α] [Fintype α] [OrderTop α]
    [LinearOrder β] [Fintype β] [OrderTop β] [Preorder γ] [OrderTop γ] [DecidableLE γ]
    {f : α →o β} (hf : f ⊤ = ⊤) {g : β →o γ} (hg : g ⊤ = ⊤)
    (hgf : (g.comp f) ⊤ = ⊤ := (congrArg g hf).trans hg) :
    (g.comp f).leftAdjoint hgf = (f.leftAdjoint hf).comp (g.leftAdjoint hg) :=
  leftAdjoint_eq_of_galoisConnection hgf <|
    (g.galoisConnection_leftAdjoint hg).compose (f.galoisConnection_leftAdjoint hf)

section RightAdjoint

variable {α β : Type*} [Preorder α] [OrderBot α] [DecidableLE α]
  [LinearOrder β] [Fintype β] [OrderBot β]

/-- The right adjoint $`\alpha \to o \beta` of a bottom-preserving monotone map
$`g : \beta \to o \alpha` from a finite linear order {lean}`β` with bottom into a preorder {lean}`α`
with bottom and decidable $`\le`. -/
def rightAdjoint (g : β →o α) (hg : g ⊥ = ⊥) : α →o β :=
  OrderHom.dual.symm ((OrderHom.dual g).leftAdjoint hg)

/-- The Galois connection {lean}`g` $`\dashv` {lean}`g.rightAdjoint hg`. -/
theorem galoisConnection_rightAdjoint (g : β →o α) (hg : g ⊥ = ⊥) :
    GaloisConnection g (g.rightAdjoint hg) :=
  ((OrderHom.dual g).galoisConnection_leftAdjoint hg).dual

/-- Inequality characterization of the right adjoint: {lean}`y ≤ g.rightAdjoint hg x ↔ g y ≤ x`. -/
@[simp]
theorem le_rightAdjoint_iff (g : β →o α) (hg : g ⊥ = ⊥) {y : β} {x : α} :
    y ≤ g.rightAdjoint hg x ↔ g y ≤ x :=
  (g.galoisConnection_rightAdjoint hg y x).symm

/-- The right adjoint of a bottom-preserving map automatically preserves $`\top` when both orders
have top elements. -/
@[simp]
theorem rightAdjoint_top [OrderTop α] [OrderTop β] (g : β →o α) (hg : g ⊥ = ⊥) :
    g.rightAdjoint hg ⊤ = ⊤ :=
  (OrderHom.dual g).leftAdjoint_bot hg

/-- Uniqueness of {name}`OrderHom.rightAdjoint` from a Galois connection. -/
theorem rightAdjoint_eq_of_galoisConnection {g : β →o α} (hg : g ⊥ = ⊥) {r : α →o β}
    (hr : GaloisConnection g r) : g.rightAdjoint hg = r :=
  OrderHom.dual.symm_apply_eq.mpr <|
    leftAdjoint_eq_of_galoisConnection hg hr.dual

end RightAdjoint

/-- The right adjoint of the identity monotone map is the identity. -/
@[simp]
theorem rightAdjoint_id {β : Type*} [LinearOrder β] [Fintype β] [OrderBot β] :
    (OrderHom.id : β →o β).rightAdjoint rfl = OrderHom.id :=
  OrderHom.dual.symm_apply_eq.mpr leftAdjoint_id

/-- Contravariant functoriality of {name}`OrderHom.rightAdjoint`: for bottom-preserving maps
{lean}`g` and {lean}`h`, {lean}`(h.comp g).rightAdjoint` equals
{lean}`(g.rightAdjoint hg).comp (h.rightAdjoint hh)`. -/
@[simp]
theorem rightAdjoint_comp {α β γ : Type*} [LinearOrder α] [Fintype α] [OrderBot α]
    [LinearOrder β] [Fintype β] [OrderBot β] [Preorder γ] [OrderBot γ] [DecidableLE γ]
    {g : β →o α} (hg : g ⊥ = ⊥) {h : α →o γ} (hh : h ⊥ = ⊥)
    (hhg : (h.comp g) ⊥ = ⊥ := (congrArg h hg).trans hh) :
    (h.comp g).rightAdjoint hhg = (g.rightAdjoint hg).comp (h.rightAdjoint hh) :=
  (OrderHom.dual.symm_apply_eq.mpr
    (leftAdjoint_comp (f := OrderHom.dual g) hg (g := OrderHom.dual h) hh hhg)).trans
    (OrderHom.symm_dual_comp _ _)

/-- When a top-preserving monotone map $`f : \alpha \to o \beta` also preserves $`\bot`, its left
adjoint takes the value $`\bot` only at $`\bot`. -/
@[simp]
theorem leftAdjoint_eq_bot_iff {α β : Type*} [LinearOrder α] [Fintype α] [OrderTop α] [OrderBot α]
    [PartialOrder β] [OrderTop β] [OrderBot β] [DecidableLE β]
    (f : α →o β) (hf : f ⊤ = ⊤) (hbot : f ⊥ = ⊥) {y : β} :
    f.leftAdjoint hf y = ⊥ ↔ y = ⊥ := by
  rw [(f.galoisConnection_leftAdjoint hf).l_eq_bot, hbot, le_bot_iff]

/-- When a top-preserving monotone map $`f : \alpha \to o \beta` also preserves $`\bot`, its left
adjoint maps non-bottom elements to non-bottom elements. -/
theorem leftAdjoint_ne_bot {α β : Type*} [LinearOrder α] [Fintype α] [OrderTop α] [OrderBot α]
    [PartialOrder β] [OrderTop β] [OrderBot β] [DecidableLE β]
    (f : α →o β) (hf : f ⊤ = ⊤) (hbot : f ⊥ = ⊥) {y : β} (hy : y ≠ ⊥) :
    f.leftAdjoint hf y ≠ ⊥ :=
  (f.leftAdjoint_eq_bot_iff hf hbot).not.mpr hy

/-- When a bottom-preserving monotone map $`g : \beta \to o \alpha` also preserves $`\top`, its
right adjoint takes the value $`\top` only at $`\top`. -/
@[simp]
theorem rightAdjoint_eq_top_iff {α β : Type*} [PartialOrder α] [OrderTop α] [OrderBot α]
    [DecidableLE α] [LinearOrder β] [Fintype β] [OrderTop β] [OrderBot β]
    (g : β →o α) (hg : g ⊥ = ⊥) (htop : g ⊤ = ⊤) {x : α} :
    g.rightAdjoint hg x = ⊤ ↔ x = ⊤ :=
  leftAdjoint_eq_bot_iff (OrderHom.dual g) hg htop

/-- When a bottom-preserving monotone map $`g : \beta \to o \alpha` also preserves $`\top`, its
right adjoint maps non-top elements to non-top elements. -/
theorem rightAdjoint_ne_top {α β : Type*} [PartialOrder α] [OrderTop α] [OrderBot α]
    [DecidableLE α] [LinearOrder β] [Fintype β] [OrderTop β] [OrderBot β]
    (g : β →o α) (hg : g ⊥ = ⊥) (htop : g ⊤ = ⊤) {x : α} (hx : x ≠ ⊤) :
    g.rightAdjoint hg x ≠ ⊤ :=
  leftAdjoint_ne_bot (OrderHom.dual g) hg htop hx

section Inverse

variable {α β : Type*} [LinearOrder α] [Fintype α] [BoundedOrder α]
  [LinearOrder β] [Fintype β] [BoundedOrder β]

/-- On finite bounded linear orders, taking the right adjoint of {lean}`f.leftAdjoint hf` (which
preserves $`\bot` by {name}`OrderHom.leftAdjoint_bot`) recovers {lean}`f`. -/
@[simp]
theorem rightAdjoint_leftAdjoint (f : α →o β) (hf : f ⊤ = ⊤)
    (hbot : f.leftAdjoint hf ⊥ = ⊥ := f.leftAdjoint_bot hf) :
    (f.leftAdjoint hf).rightAdjoint hbot = f :=
  rightAdjoint_eq_of_galoisConnection hbot (f.galoisConnection_leftAdjoint hf)

/-- On finite bounded linear orders, taking the left adjoint of {lean}`g.rightAdjoint hg` (which
preserves $`\top` by {name}`OrderHom.rightAdjoint_top`) recovers {lean}`g`. -/
@[simp]
theorem leftAdjoint_rightAdjoint (g : β →o α) (hg : g ⊥ = ⊥)
    (htop : g.rightAdjoint hg ⊤ = ⊤ := g.rightAdjoint_top hg) :
    (g.rightAdjoint hg).leftAdjoint htop = g :=
  leftAdjoint_eq_of_galoisConnection htop (g.galoisConnection_rightAdjoint hg)

end Inverse

end OrderHom
