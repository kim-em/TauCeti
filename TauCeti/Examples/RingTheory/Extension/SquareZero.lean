/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.RingTheory.Extension.SquareZero.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A nonsplit square-zero extension

The extension $`\mathbb{Z}/4 \to \mathbb{Z}/2` of $`\mathbb{Z}/2` by $`\mathbb{Z}/2` over
$`\mathbb{Z}`, with kernel $`2\mathbb{Z}/4\mathbb{Z}`, does not split, since there is no ring map
$`\mathbb{Z}/2 \to \mathbb{Z}/4`. Its class in
$`\operatorname{Exal}_{\mathbb{Z}}(\mathbb{Z}/2, \mathbb{Z}/2)` is therefore nonzero.

## Main results

* {forward}`TauCeti.SquareZeroExtension.zmodFour_extensionClass_ne_zero`: the extension
  $`\mathbb{Z}/4 \to \mathbb{Z}/2` has a nonzero class.
-/

public section

namespace TauCeti

namespace SquareZeroExtension

/-- The square-zero extension $`\mathbb{Z}/4 \to \mathbb{Z}/2` of $`\mathbb{Z}/2` by $`\mathbb{Z}/2`
over $`\mathbb{Z}`, whose kernel $`2\mathbb{Z}/4\mathbb{Z}` is identified with $`\mathbb{Z}/2` by
$`m \mapsto 2m`. -/
@[expose] def zmodFour : SquareZeroExtension.{0} ℤ (ZMod 2) (ZMod 2) where
  Ring := ZMod 4
  π := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toIntAlgHom
  π_surjective := by decide
  ι := AddMonoidHom.mk' (fun m ↦ 2 * (m.val : ZMod 4)) (by decide)
  ι_injective := by decide
  exact y := by
    rw [Set.mem_range]
    revert y
    decide
  mul_ι := by decide

/-- The extension $`\mathbb{Z}/4 \to \mathbb{Z}/2` does not split: there is no ring map
$`\mathbb{Z}/2 \to \mathbb{Z}/4`. -/
theorem isEmpty_splitting_zmodFour : IsEmpty zmodFour.Splitting := by
  refine ⟨fun s ↦ ?_⟩
  have h := map_add s.toAlgHom 1 1
  rw [(by decide : (1 + 1 : ZMod 2) = 0), map_zero, map_one] at h
  exact absurd h (by decide : (0 : ZMod 4) ≠ 1 + 1)

/-- The extension $`\mathbb{Z}/4 \to \mathbb{Z}/2` has a nonzero class in
$`\operatorname{Exal}_{\mathbb{Z}}(\mathbb{Z}/2, \mathbb{Z}/2)`. -/
theorem zmodFour_extensionClass_ne_zero : zmodFour.extensionClass ≠ 0 := by
  rw [Ne, extensionClass_eq_zero_iff, not_nonempty_iff]
  exact isEmpty_splitting_zmodFour

end SquareZeroExtension

end TauCeti
