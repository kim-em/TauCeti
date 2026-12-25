/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling back σ-algebras along iterates

For a σ-algebra $`K` on $`X` and a map $`f : X \to X` (or an equivalence $`e : X \simeq X`), these
lemmas compare the pullbacks {forward_lean}`MeasurableSpace.comap (f^[n]) K` and
$`\operatorname{comap}((e^{-1})^{[n]}, K)` along iterates.

* {forward}`MeasurableSpace.comap_iterate_add_comap_symm_iterate`: pulling
  $`\operatorname{comap}((e^{-1})^{[m]}, K)` back along {forward_lean}`e^[m + j]` gives
  {forward_lean}`MeasurableSpace.comap (e^[j]) K`.
* {forward}`MeasurableSpace.antitone_comap_iterate`,
  {forward}`MeasurableSpace.monotone_comap_symm_iterate`: when
  {forward_lean}`MeasurableSpace.comap e K ≤ K`, the pullbacks
  {forward_lean}`MeasurableSpace.comap (e^[n]) K` decrease and
  $`\operatorname{comap}((e^{-1})^{[n]}, K)` increase.
* {forward}`MeasurableSpace.comap_comap_symm_iterate_le`,
  {forward}`MeasurableSpace.comap_iterate_comap_symm_iterate_le`: when
  {forward_lean}`MeasurableSpace.comap e K ≤ K`, pulling back along $`e` or its forward iterates
  maps each $`\operatorname{comap}((e^{-1})^{[m]}, K)` into itself.
* {forward}`Measurable.comap_iterate_le`: the pullbacks of a sub-σ-algebra along the iterates of a
  measurable map are sub-σ-algebras.
-/

public section

namespace MeasurableSpace

variable {X : Type*} {K : MeasurableSpace X}

/-- Pulling {lean}`K.comap (e.symm^[m])` back along {lean}`e^[m + j]` gives {lean}`K.comap (e^[j])`.
-/
theorem comap_iterate_add_comap_symm_iterate (e : X ≃ X) (K : MeasurableSpace X) (m j : ℕ) :
    (K.comap (e.symm^[m])).comap (e^[m + j]) = K.comap (e^[j]) := by
  rw [MeasurableSpace.comap_comp]
  congr 1
  funext x
  simp only [Function.comp_apply, Function.iterate_add_apply]
  exact e.left_inv.iterate m _

/-- If pulling back along {lean}`f` maps {lean}`K` into itself, the pullbacks
{forward_lean}`MeasurableSpace.comap (f^[n]) K` decrease. -/
theorem antitone_comap_iterate {f : X → X} (h : K.comap f ≤ K) :
    Antitone fun n : ℕ ↦ K.comap (f^[n]) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono h

/-- If pulling back along {lean}`e` maps {lean}`K` into itself, the pullbacks
$`\operatorname{comap}((e^{-1})^{[n]}, K)` increase. -/
theorem monotone_comap_symm_iterate {e : X ≃ X} (h : K.comap e ≤ K) :
    Monotone fun n : ℕ ↦ K.comap (e.symm^[n]) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
  refine MeasurableSpace.comap_mono ?_
  calc K = (K.comap e).comap e.symm := by
        rw [MeasurableSpace.comap_comp, e.self_comp_symm, MeasurableSpace.comap_id]
    _ ≤ K.comap e.symm := MeasurableSpace.comap_mono h

/-- If pulling back along {lean}`e` maps {lean}`K` into itself, it maps each
{lean}`K.comap (e.symm^[m])` into itself. -/
theorem comap_comap_symm_iterate_le {e : X ≃ X} (h : K.comap e ≤ K) (m : ℕ) :
    (K.comap (e.symm^[m])).comap e ≤ K.comap (e.symm^[m]) := by
  have hcomm : Function.Commute (⇑e.symm) (⇑e) := fun x ↦ by simp
  rw [MeasurableSpace.comap_comp, (hcomm.iterate_left m).comp_eq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono h

/-- If pulling back along {lean}`e` maps {lean}`K` into itself, so does pulling back along the
forward iterates of {lean}`e` on each {lean}`K.comap (e.symm^[m])`. -/
theorem comap_iterate_comap_symm_iterate_le {e : X ≃ X} (h : K.comap e ≤ K) (m p : ℕ) :
    (K.comap (e.symm^[m])).comap (e^[p]) ≤ K.comap (e.symm^[m]) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono (comap_comap_symm_iterate_le h m)).trans ih

end MeasurableSpace

/-- The pullbacks of a sub-σ-algebra along the iterates of a measurable map are
sub-σ-algebras. -/
theorem Measurable.comap_iterate_le {X : Type*} {mX : MeasurableSpace X} {f : X → X}
    (hf : Measurable f) {K : MeasurableSpace X} (hle : K ≤ mX) (m : ℕ) :
    K.comap (f^[m]) ≤ mX :=
  (MeasurableSpace.comap_mono hle).trans (hf.iterate m).comap_le
