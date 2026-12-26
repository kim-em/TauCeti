/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Path
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopies given by maps on $`\mathbb{R} \times X`

A continuous map $`F : \mathbb{R} \times X \to Y` with $`F (0, \cdot) = f` and $`F (1, \cdot) = g`
restricts to a homotopy from $`f` to $`g` on $`[0, 1] \times X`
({forward}`TauCeti.homotopyOfRealProd`). Smooth homotopies of manifolds are usually given in this
form, since smoothness is a condition on an open domain. When every $`F (s, \cdot)` on $`[0, 1]` is
a loop, the restriction is a free homotopy of loops ({forward}`TauCeti.loopHomotopyOfRealProd`).
-/

public section

open scoped unitInterval

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)} {F : ℝ × X → Y}

/-- The homotopy from {lean}`f` to {lean}`g` obtained by restricting a continuous map
$`F : \mathbb{R} \times X \to Y`, with $`F (0, \cdot) = f` and $`F (1, \cdot) = g`, to
$`[0, 1] \times X`. -/
def homotopyOfRealProd (hF : Continuous F) (h₀ : ∀ x, F (0, x) = f x) (h₁ : ∀ x, F (1, x) = g x) :
    ContinuousMap.Homotopy f g where
  toFun p := F (p.1, p.2)
  continuous_toFun := hF.comp (continuous_subtypeVal.prodMap continuous_id)
  map_zero_left := h₀
  map_one_left := h₁

/-- The homotopy obtained by restricting {lean}`F` to $`[0, 1] \times X` takes the values of
{lean}`F`. -/
@[simp]
theorem homotopyOfRealProd_apply (hF : Continuous F) (h₀ : ∀ x, F (0, x) = f x)
    (h₁ : ∀ x, F (1, x) = g x) (p : I × X) :
    homotopyOfRealProd hF h₀ h₁ p = F (p.1, p.2) :=
  (rfl)

section Loop

variable {x y : Y} {γ₀ : Path x x} {γ₁ : Path y y} {F : ℝ × I → Y}

/-- The free homotopy of loops from {lean}`γ₀` to {lean}`γ₁` obtained by restricting a continuous
map $`F : \mathbb{R} \times [0, 1] \to Y`, with $`F (0, \cdot) = \gamma_0`,
$`F (1, \cdot) = \gamma_1` and every $`F (s, \cdot)` a loop, to $`[0, 1] \times [0, 1]`. -/
def loopHomotopyOfRealProd (hF : Continuous F) (h₀ : ∀ t, F (0, t) = γ₀ t)
    (h₁ : ∀ t, F (1, t) = γ₁ t) (hp : ∀ s, F (s, 0) = F (s, 1)) :
    ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1 where
  toHomotopy := homotopyOfRealProd hF h₀ h₁
  prop' s := by simpa using hp s

/-- The free homotopy of loops obtained by restricting {lean}`F` to $`[0, 1] \times [0, 1]` takes
the values of {lean}`F`. -/
@[simp]
theorem loopHomotopyOfRealProd_apply (hF : Continuous F) (h₀ : ∀ t, F (0, t) = γ₀ t)
    (h₁ : ∀ t, F (1, t) = γ₁ t) (hp : ∀ s, F (s, 0) = F (s, 1)) (q : I × I) :
    loopHomotopyOfRealProd hF h₀ h₁ hp q = F (q.1, q.2) :=
  (rfl)

end Loop

end TauCeti
