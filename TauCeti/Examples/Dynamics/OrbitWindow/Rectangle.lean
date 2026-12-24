/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.OrbitWindow
import TauCeti.Dynamics.SymbolicDynamics.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# Worked example: rectangular orbit labels of the $`\mathbb{Z}^2` shift

The group {lean}`Multiplicative (ℤ × ℤ)` acts on configurations
$`x : \mathbb{Z} \times \mathbb{Z} \to A` by Mathlib's {name}`arrowAction`,
$`(g \cdot x)(v) = x(g^{-1} \cdot v) = x(v - \operatorname{toAdd}(g))`. For the coordinate label
$`x \mapsto x 0`, the orbit label along the window
{forward_lean (ns := TauCeti.OrbitWindowExamples)}`rectangleWindow m n` of the elements
$`\operatorname{ofAdd}(-i, -j)` with $`i < m`, $`j < n` reads $`x(i, j)` at
$`\operatorname{ofAdd}(-i, -j)`
({forward (full := TauCeti.OrbitWindowExamples.orbitLabel_rectangleWindow_apply)}`orbitLabel_rectangleWindow_apply`):
it is the rectangular pattern of $`x` on $`[0, m) \times [0, n)`, and two configurations have the
same orbit label exactly when they agree on that rectangle
({forward (full := TauCeti.OrbitWindowExamples.orbitLabel_rectangleWindow_eq_iff)}`orbitLabel_rectangleWindow_eq_iff`).
-/

public section

open Multiplicative

namespace TauCeti.OrbitWindowExamples

/-- The window of the elements {forward_lean}`ofAdd (-i, -j)` of {lean}`Multiplicative (ℤ × ℤ)`,
with $`i < m` and $`j < n`. Under the shift action it observes the rectangle
$`[0, m) \times [0, n)`. -/
def rectangleWindow (m n : ℕ) : Finset (Multiplicative (ℤ × ℤ)) :=
  (Finset.range m ×ˢ Finset.range n).image fun p ↦ ofAdd (-(p.1 : ℤ), -(p.2 : ℤ))

/-- The rectangle window consists of the elements {forward_lean}`ofAdd (-i, -j)` with $`i < m` and
$`j < n`. -/
@[simp]
theorem mem_rectangleWindow {m n : ℕ} {g : Multiplicative (ℤ × ℤ)} :
    g ∈ rectangleWindow m n ↔ ∃ i < m, ∃ j < n, g = ofAdd (-(i : ℤ), -(j : ℤ)) := by
  simp only [rectangleWindow, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

/-- {forward_lean}`ofAdd (-i, -j)` lies in the rectangle window when $`i < m` and $`j < n`. -/
theorem ofAdd_mem_rectangleWindow {m n i j : ℕ} (hi : i < m) (hj : j < n) :
    ofAdd (-(i : ℤ), -(j : ℤ)) ∈ rectangleWindow m n :=
  mem_rectangleWindow.2 ⟨i, hi, j, hj, rfl⟩

variable {A : Type*} {m n : ℕ}

attribute [local instance] arrowAction

/-- Along the rectangle window, the orbit label of the coordinate label $`x \mapsto x 0` reads the
configuration on the rectangle: at {forward_lean}`ofAdd (-i, -j)` it is {lean}`x (i, j)`. -/
theorem orbitLabel_rectangleWindow_apply (x : ℤ × ℤ → A) {i j : ℕ} (hi : i < m) (hj : j < n) :
    orbitLabel (rectangleWindow m n) (fun y : ℤ × ℤ → A ↦ y 0) x
      ⟨ofAdd (-(i : ℤ), -(j : ℤ)), ofAdd_mem_rectangleWindow hi hj⟩ = x (i, j) := by
  rw [orbitLabel_apply, SymbolicDynamics.FullShift.arrowAction_multiplicative_smul_eq_shift]
  simp

/-- Two configurations have the same orbit label along the rectangle window exactly when they
agree on the rectangle $`[0, m) \times [0, n)`. -/
theorem orbitLabel_rectangleWindow_eq_iff {x y : ℤ × ℤ → A} :
    orbitLabel (rectangleWindow m n) (fun z : ℤ × ℤ → A ↦ z 0) x =
        orbitLabel (rectangleWindow m n) (fun z : ℤ × ℤ → A ↦ z 0) y ↔
      ∀ i < m, ∀ j < n, x (i, j) = y (i, j) := by
  refine ⟨fun h i hi j hj ↦ ?_, fun h ↦ funext fun ⟨g, hg⟩ ↦ ?_⟩
  · have := congrFun h ⟨_, ofAdd_mem_rectangleWindow hi hj⟩
    rwa [orbitLabel_rectangleWindow_apply, orbitLabel_rectangleWindow_apply] at this
  · obtain ⟨i, hi, j, hj, rfl⟩ := mem_rectangleWindow.1 hg
    rw [orbitLabel_rectangleWindow_apply x hi hj, orbitLabel_rectangleWindow_apply y hi hj]
    exact h i hi j hj

end TauCeti.OrbitWindowExamples
