/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.DFinsupp.Sigma
import scripts.DocRoles

set_option doc.verso true

/-!
# Simp lemmas for {name}`DFinsupp.sigmaCurryEquiv`

Provides {attr}`@[simp]` evaluation lemmas {forward}`DFinsupp.sigmaCurryEquiv_apply` and
{forward}`DFinsupp.sigmaCurryEquiv_symm_apply` identifying {name}`DFinsupp.sigmaCurryEquiv` and its
inverse with {name}`DFinsupp.sigmaCurry` and {name}`DFinsupp.sigmaUncurry`.
-/

public section

namespace DFinsupp

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*} {δ : ∀ i, α i → Type*} [∀ i j, Zero (δ i j)]

/-- Evaluating {name}`DFinsupp.sigmaCurryEquiv` gives {name}`DFinsupp.sigmaCurry`. -/
@[simp]
theorem sigmaCurryEquiv_apply (f : Π₀ i : Σ i, α i, δ i.fst i.snd) :
    sigmaCurryEquiv f = sigmaCurry f :=
  (rfl)

/-- Evaluating {lean}`(DFinsupp.sigmaCurryEquiv (δ := δ)).symm` gives {name}`DFinsupp.sigmaUncurry`.
-/
@[simp]
theorem sigmaCurryEquiv_symm_apply (f : Π₀ i, Π₀ j : α i, δ i j) :
    sigmaCurryEquiv.symm f = sigmaUncurry f :=
  (rfl)

end DFinsupp
