/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.IonescuTulcea.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting off the last coordinate of a prefix

A prefix through time $`n + 1` of a dependent sequence is its prefix through time $`n` together with
its last coordinate. {forward}`MeasurableEquiv.IicProdSucc` is this splitting, built from Mathlib's
{name}`MeasurableEquiv.IicProdIoc`. At time $`0`, a prefix is a single coordinate, read through
{name}`MeasurableEquiv.piUnique` ({forward}`MeasurableEquiv.piUnique_comp_frestrictLe_zero`).
-/

public section

open Finset Preorder

namespace MeasurableEquiv

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]

/-- A prefix through time $`n + 1` is a prefix through time {lean}`n` together with its last
coordinate. -/
def IicProdSucc (n : ℕ) : ((i : Iic n) → X i) × X (n + 1) ≃ᵐ ((i : Iic (n + 1)) → X i) :=
  (prodCongr (refl _) (piSingleton n)).trans (IicProdIoc n.le_succ)

/-- {name}`MeasurableEquiv.IicProdSucc` glues a prefix through time {lean}`n` and a last coordinate
into a prefix through time $`n + 1`. -/
theorem coe_IicProdSucc (n : ℕ) :
    ⇑(IicProdSucc (X := X) n) = fun p ↦ _root_.IicProdIoc n (n + 1) (p.1, piSingleton n p.2) :=
  (rfl)

/-- The inverse of {name}`MeasurableEquiv.IicProdSucc` splits off the last coordinate. -/
theorem coe_IicProdSucc_symm (n : ℕ) :
    ⇑(IicProdSucc (X := X) n).symm =
      fun x ↦ (frestrictLe₂ n.le_succ x, x ⟨n + 1, mem_Iic.2 le_rfl⟩) := (rfl)

/-- Splitting the prefix through time $`n + 1` of a trajectory gives its prefix through time
{lean}`n` and its coordinate at time $`n + 1`. -/
theorem IicProdSucc_symm_comp_frestrictLe (n : ℕ) :
    (IicProdSucc (X := X) n).symm ∘ frestrictLe (n + 1) =
      fun x ↦ (frestrictLe n x, x (n + 1)) := (rfl)

/-- Reading the prefix through time $`0` of a trajectory through {name}`MeasurableEquiv.piUnique`
gives its coordinate at time $`0`. This holds by {name}`rfl`, because the default element of
{lean}`Iic 0` is $`\langle 0, \_ \rangle`. -/
theorem piUnique_comp_frestrictLe_zero :
    piUnique (fun i : Iic 0 ↦ X i) ∘ frestrictLe 0 = fun x ↦ x 0 := (rfl)

end MeasurableEquiv
