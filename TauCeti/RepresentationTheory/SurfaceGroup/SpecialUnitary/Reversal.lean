/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary
import TauCeti.Data.List.ProdOfFn
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Reversing a tuple inverts its ordered commutator product

For a tuple $`x = (A_1, B_1, \ldots, A_g, B_g)` of pairs in any type, the tuple
{forward_lean}`TauCeti.reverseSwap x` is $`(B_g, A_g, \ldots, B_1, A_1)`: its $`j`-th pair is the
$`(g + 1 - j)`-th pair of $`x` with its two entries exchanged. In a group, since
$`[B, A] = [A, B]^{-1}`, the ordered commutator product of
{forward_lean (ns := TauCeti)}`reverseSwap x` is the inverse of that of $`x`
({forward}`TauCeti.commutatorProduct_reverseSwap`). Hence
{forward (full := TauCeti.reverseSwap)}`reverseSwap` maps the twisted relation set
{forward_lean (ns := TauCeti)}`relationSet r ζ g` onto
{forward_lean (ns := TauCeti)}`relationSet r ζ⁻¹ g`
({forward}`TauCeti.reverseSwap_mem_relationSet_inv_iff`), for every $`\zeta : \mathbb{C}` and with
no hypothesis on $`\zeta`: a scalar matrix $`\zeta \cdot 1` lying in $`\operatorname{SU}(r)` with
$`r \ge 1` has $`\zeta \ne 0`, and for $`r = 0` all matrices coincide. It commutes with simultaneous
conjugation ({forward}`TauCeti.reverseSwap_conjAct_smul`) and is an involution
({forward}`TauCeti.reverseSwap_reverseSwap`).

Reversing the orientation of a closed surface $`X` replaces the degree $`d` of a bundle by $`-d`,
and so $`\zeta = \exp(2\pi i d/r)` by $`\zeta^{-1}`; on holonomies, the standard generators of the
punctured surface with reversed orientation are read off in the reverse order, which is the map
{forward (full := TauCeti.reverseSwap)}`reverseSwap`. This is the algebraic part of the comparison
of the representation models of $`X` and of $`X` with the opposite orientation (Wehrheim–Woodward,
_Floer field theory for coprime rank and degree_, Remark 3.3.7); the induced homeomorphisms of
relation sets and of their quotients by conjugation are in
{module -checked}`TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Reversal`.

## Main definitions

* {forward}`TauCeti.reverseSwap`: the tuple $`(A_j, B_j)_j \mapsto (B_{g+1-j}, A_{g+1-j})_j`.

## Main results

* {forward}`TauCeti.commutatorProduct_reverseSwap`:
  {forward (full := TauCeti.reverseSwap)}`reverseSwap` inverts the ordered commutator product.
* {forward}`TauCeti.reverseSwap_conjAct_smul`: {forward (full := TauCeti.reverseSwap)}`reverseSwap`
  commutes with simultaneous conjugation.
* {forward}`TauCeti.reverseSwap_mem_relationSet_inv_iff`,
  {forward}`TauCeti.reverseSwap_mem_relationSet_iff`:
  {forward (full := TauCeti.reverseSwap)}`reverseSwap` exchanges
  {forward_lean (ns := TauCeti)}`relationSet r ζ g` and
  {forward_lean (ns := TauCeti)}`relationSet r ζ⁻¹ g`.

## References

* Katrin Wehrheim and Chris T. Woodward, _Floer field theory for coprime rank and degree_,
  arXiv:1601.04924, Remark 3.3.7.
-/

public section

open Matrix
open scoped commutatorElement

namespace TauCeti

section General

variable {α : Type*} {g : ℕ}

/-- The reversal $`(A_1, B_1, \ldots, A_g, B_g) \mapsto (B_g, A_g, \ldots, B_1, A_1)` of a tuple of
pairs: the $`j`-th pair of {lean}`reverseSwap x` is the $`(g + 1 - j)`-th pair of {lean}`x` with its
entries exchanged. In a group it inverts the ordered commutator product
({forward}`TauCeti.commutatorProduct_reverseSwap`), and in $`\operatorname{SU}(r)` it relates the
holonomy descriptions of a surface and of the same surface with the opposite orientation. -/
def reverseSwap (x : Fin g → α × α) : Fin g → α × α :=
  fun j => (x j.rev).swap

@[simp]
theorem reverseSwap_apply (x : Fin g → α × α) (j : Fin g) : reverseSwap x j = (x j.rev).swap :=
  (rfl)

/-- {name}`reverseSwap` is an involution. -/
@[simp]
theorem reverseSwap_reverseSwap (x : Fin g → α × α) : reverseSwap (reverseSwap x) = x :=
  funext fun j => by simp

/-- {name}`reverseSwap` as an involutive function on tuples. -/
theorem reverseSwap_involutive : Function.Involutive (reverseSwap : (Fin g → α × α) → _) :=
  reverseSwap_reverseSwap

/-- *Reversal inverts the ordered commutator product* in any group:
$`[B_g, A_g] \cdots [B_1, A_1] = ([A_1, B_1] \cdots [A_g, B_g])^{-1}`. -/
@[simp]
theorem commutatorProduct_reverseSwap {G : Type*} [Group G] (x : Fin g → G × G) :
    commutatorProduct g (reverseSwap x) = (commutatorProduct g x)⁻¹ := by
  simp [commutatorProduct_apply, List.inv_prod_ofFn, commutatorElement_inv]

/-- {name}`reverseSwap` commutes with simultaneous conjugation in any group. -/
@[simp]
theorem reverseSwap_conjAct_smul {G : Type*} [Group G] (u : ConjAct G) (x : Fin g → G × G) :
    reverseSwap (u • x) = u • reverseSwap x :=
  (rfl)

end General

/-- {name}`reverseSwap` maps {lean}`relationSet r ζ g` into {lean}`relationSet r ζ⁻¹ g`. -/
theorem reverseSwap_mem_relationSet_inv {r : ℕ} {ζ : ℂ} {g : ℕ}
    {x : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ × Matrix.specialUnitaryGroup (Fin r) ℂ}
    (hx : x ∈ relationSet r ζ g) : reverseSwap x ∈ relationSet r ζ⁻¹ g := by
  rw [mem_relationSet, commutatorProduct_reverseSwap]
  exact Matrix.specialUnitaryGroup.coe_inv_of_coe_eq_smul_one (mem_relationSet.1 hx)

/-- *Reversal exchanges the twisted relation sets of {lean}`ζ` and $`\zeta^{-1}`.* For every
$`\zeta : \mathbb{C}`, a tuple satisfies $`[A_1, B_1] \cdots [A_g, B_g] = \zeta \cdot 1` exactly
when its reversal satisfies the relation with $`\zeta^{-1}`. -/
theorem reverseSwap_mem_relationSet_inv_iff {r : ℕ} {ζ : ℂ} {g : ℕ}
    {x : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ × Matrix.specialUnitaryGroup (Fin r) ℂ} :
    reverseSwap x ∈ relationSet r ζ⁻¹ g ↔ x ∈ relationSet r ζ g := by
  refine ⟨fun h => ?_, reverseSwap_mem_relationSet_inv⟩
  simpa using reverseSwap_mem_relationSet_inv h

/-- The reversal of a tuple lies in {lean}`relationSet r ζ g` exactly when the tuple lies in
{lean}`relationSet r ζ⁻¹ g`. -/
theorem reverseSwap_mem_relationSet_iff {r : ℕ} {ζ : ℂ} {g : ℕ}
    {x : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ × Matrix.specialUnitaryGroup (Fin r) ℂ} :
    reverseSwap x ∈ relationSet r ζ g ↔ x ∈ relationSet r ζ⁻¹ g := by
  simpa using (reverseSwap_mem_relationSet_inv_iff (ζ := ζ⁻¹) (x := x))

end TauCeti
