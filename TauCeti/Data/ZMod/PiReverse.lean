/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Reversing a list-indexed product of cyclic groups

For a list $`l` of type {lean}`List ℕ`, the product $`\prod_i \operatorname{ZMod}(l_i)` of the
cyclic rings over the positions of $`l` is written
{forward_lean}`fun l : List ℕ => (i : Fin l.length) → ZMod l[i]`, as in
{name (scope := "TauCeti.GroupTheory.FiniteAbelian.InvariantFactors")}`TauCeti.AddCommGroup.invariantFactors`.
Listing the factors in the opposite order gives an isomorphic ring: position $`j` of the reversed
list {name}`List.reverse` of $`l` is position $`\operatorname{length}(l) - 1 - j` of $`l`.

## Main definitions

* {forward_lean}`TauCeti.ZMod.piReverseRingEquiv l`: the ring isomorphism between the products over
  $`l` and over {name}`List.reverse` of $`l` that reindexes the factors.

## Main results

* {forward}`TauCeti.ZMod.val_piReverseRingEquiv_apply`: the coordinate $`j` of the image of $`x` has
  the canonical representative of the coordinate $`\operatorname{length}(l) - 1 - j` of $`x`.
-/

public section

namespace TauCeti

namespace ZMod

variable (l : List ℕ)

/-- The ring isomorphism
$`\prod_i \operatorname{ZMod}(l_i) \simeq_{+*} \prod_j \operatorname{ZMod}(\operatorname{reverse}(l)_j)`
between the products of the cyclic rings over the positions of a list {lean}`l` and over the
positions of its reverse: coordinate $`j` of the image is coordinate
$`\operatorname{length}(l) - 1 - j` of the argument. -/
def piReverseRingEquiv :
    ((i : Fin l.length) → _root_.ZMod l[i]) ≃+*
      ((j : Fin l.reverse.length) → _root_.ZMod l.reverse[j]) :=
  let σ : Fin l.reverse.length ≃ Fin l.length := (finCongr List.length_reverse).trans Fin.revPerm
  have hσ (j : Fin l.reverse.length) : l.reverse[j] = l[σ j] := by
    have hj : (j : ℕ) < l.length := by simpa using j.isLt
    simp only [List.getElem_reverse, σ, Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply,
      Fin.getElem_fin, Fin.val_rev, Fin.val_cast]
    congr 1
    omega
  (RingEquiv.piCongrLeft (fun i ↦ _root_.ZMod l[i]) σ).symm.trans
    (RingEquiv.piCongrRight fun j ↦ (_root_.ZMod.ringEquivCongr (hσ j)).symm)

variable {l}

/-- Coordinate {lean}`j` of the image of {lean}`x` under {name}`TauCeti.ZMod.piReverseRingEquiv` has
the canonical representative of coordinate {lean}`l.length - 1 - j` of {lean}`x`. -/
@[simp]
theorem val_piReverseRingEquiv_apply (x : (i : Fin l.length) → _root_.ZMod l[i])
    (j : Fin l.reverse.length) :
    (piReverseRingEquiv l x j).val = (x (Fin.rev (j.cast List.length_reverse))).val := by
  simp only [piReverseRingEquiv, RingEquiv.trans_apply, RingEquiv.piCongrRight_apply,
    RingEquiv.piCongrLeft, RingEquiv.symm_symm, RingEquiv.piCongrLeft'_apply,
    _root_.ZMod.ringEquivCongr_symm, Equiv.symm_symm]
  exact _root_.ZMod.ringEquivCongr_val _ _

end ZMod

end TauCeti
