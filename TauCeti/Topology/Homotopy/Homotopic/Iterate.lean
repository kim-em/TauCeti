/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterates of homotopic self-maps

A homotopy $`H` between continuous self-maps $`f_0` and $`f_1` of a space $`X` is a family of
self-maps $`f_{\tau} = H (\tau, \cdot)`, $`\tau \in [0, 1]`. Iterating each of them $`n` times gives
a homotopy {forward}`ContinuousMap.Homotopy.iterate` applied to $`H` and $`n` from $`f_0^n` to
$`f_1^n`, whose map at time $`\tau` is $`f_{\tau}^n`. It is continuous jointly in the time and the
point, by induction on $`n`.

So if two continuous self-maps $`f g : X \to X` are homotopic, then so are their iterates $`f^n` and
$`g^n`. Homotopy invariants of a self-map, such as the Lefschetz numbers of its iterates, are
therefore invariants of the iterates as well.

## Main definitions

* {forward}`ContinuousMap.Homotopy.iterate`: the homotopy $`\tau \mapsto f_{\tau}^n` from $`f_0^n`
  to $`f_1^n`.

## Main results

* {forward}`ContinuousMap.Homotopic.iterate`: iterates of homotopic self-maps are homotopic.
-/

public section

open Function

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

namespace Homotopy

variable {f₀ f₁ : C(X, X)}

/-- The *{lean}`n`-th iterate of a homotopy* {lean}`H` of self-maps $`f_{\tau}` of {lean}`X`: the
homotopy $`\tau \mapsto f_{\tau}^n` from $`f_0^n` to $`f_1^n`. -/
def iterate (H : f₀.Homotopy f₁) (n : ℕ) :
    (⟨f₀^[n], f₀.continuous.iterate n⟩ : C(X, X)).Homotopy ⟨f₁^[n], f₁.continuous.iterate n⟩ where
  toFun p := (fun z ↦ H (p.1, z))^[n] p.2
  continuous_toFun := by
    induction n with
    | zero => exact continuous_snd
    | succ n ih =>
      simp only [iterate_succ_apply']
      exact H.continuous.comp (continuous_fst.prodMk ih)
  map_zero_left z := by simp
  map_one_left z := by simp

/-- The map of {lean}`ContinuousMap.Homotopy.iterate H n` at time $`\tau` is $`f_{\tau}^n`. -/
@[simp]
theorem iterate_apply (H : f₀.Homotopy f₁) (n : ℕ) (p : unitInterval × X) :
    H.iterate n p = (fun z ↦ H (p.1, z))^[n] p.2 :=
  (rfl)

end Homotopy

namespace Homotopic

/-- *Iterates of homotopic self-maps are homotopic.* If {lean}`f` is homotopic to {lean}`g`, then
$`f^n` is homotopic to $`g^n` for every {lean}`n`. -/
theorem iterate {f g : C(X, X)} (H : f.Homotopic g) (n : ℕ) :
    (⟨f^[n], f.continuous.iterate n⟩ : C(X, X)).Homotopic ⟨g^[n], g.continuous.iterate n⟩ :=
  H.map fun F ↦ F.iterate n

end Homotopic

end ContinuousMap
