/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.GaloisRepresentation.Unramified.WeilCharacter
import Mathlib.NumberTheory.Padics.PadicNumbers

set_option doc.verso true

/-!
# Checks: unramified characters of the Weil group

The unramified Weil character is defined for every $`\alpha`: on $`W_K` there is a continuous
character sending an arithmetic Frobenius lift to $`p \in \mathbb{Q}_p^x`, although no continuous
character of $`G_K` into $`\mathbb{Q}_p^x` does, since a continuous character of a compact group
into $`\mathbb{Q}_p^x` has values of norm $`1`. It is trivial on inertia.
-/

open TauCeti TauCeti.GaloisRep TauCeti.ClassFieldTheory ValuativeRel

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Some arithmetic Frobenius lift in `W_K` is sent to `p` by the unramified Weil character of
`p ∈ ℚ_pˣ`. -/
example (p : ℕ) [Fact p.Prime] :
    ∃ w : WeilGroup K, IsArithFrobeniusLift K (weilToAbsolute K w) ∧
      weilUnramifiedCharacter K (Units.mk0 (p : ℚ_[p]) (NeZero.ne _)) w =
        Units.mk0 (p : ℚ_[p]) (NeZero.ne _) := by
  obtain ⟨w, hw⟩ := exists_isArithFrobeniusLift_weilToAbsolute K
  exact ⟨w, hw, weilUnramifiedCharacter_apply_of_isArithFrobeniusLift _ hw⟩

/-- The unramified Weil character is trivial on inertia. -/
example (p : ℕ) [Fact p.Prime] (w : WeilGroup K)
    (hw : weilToAbsolute K w ∈ inertiaSubgroup K) :
    weilUnramifiedCharacter K (Units.mk0 (p : ℚ_[p]) (NeZero.ne _)) w = 1 :=
  weilUnramifiedCharacter_apply_of_mem_inertiaSubgroup _ hw
