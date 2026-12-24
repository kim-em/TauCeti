/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.LinearAlgebra.BilinearForm.PolarizationForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical symplectic form on a cotangent space

For a real vector space $`V`, the product $`V \times V^*` is the linear model of its cotangent
bundle. It carries the canonical symplectic form

$`\omega((v, \alpha), (w, \beta)) = \beta(v) - \alpha(w)`.

This file packages the real case of the standard polarized form {name}`TauCeti.polarizationForm` as
a {forward_lean (ns := TauCeti.SymplecticForm)}`SymplecticForm`, and records the two canonical
Lagrangian subspaces: the zero section $`V \times \{0\}` and a cotangent fiber $`\{0\} \times V^*`.
These are the pointwise linear-algebra inputs for cotangent bundles in exact Lagrangian Floer
theory.

## Main declarations

* {forward}`TauCeti.cotangentSymplecticForm`: the canonical symplectic form on
  $`V \times V^*`.
* {forward}`TauCeti.cotangentSymplecticForm_apply`: its evaluation formula.
* {forward}`TauCeti.cotangentZeroSection`: the linear zero section $`V \times \{0\}`.
* {forward}`TauCeti.cotangentFiber`: the linear cotangent fiber $`\{0\} \times V^*`.
* {forward}`TauCeti.SymplecticForm.isLagrangian_cotangentZeroSection`: the zero section is
  Lagrangian.
* {forward}`TauCeti.SymplecticForm.isLagrangian_cotangentFiber`: the cotangent fiber is Lagrangian.

The sign convention is the standard one $`\omega = -d\lambda`, where the tautological one-form is
$`\lambda_{(q,p)}(\delta q, \delta p) = p(\delta q)`.
-/

public section

namespace TauCeti

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The canonical symplectic form on the linear cotangent space $`V \times V^*`, with formula
$`\omega((v, \alpha), (w, \beta)) = \beta(v) - \alpha(w)`. -/
noncomputable def cotangentSymplecticForm : SymplecticForm (V × Module.Dual ℝ V) where
  toBilinForm := polarizationForm ℝ V
  isAlt := polarizationForm_isAlt ℝ V
  nondegenerate := polarizationForm_nondegenerate ℝ V

/-- Evaluation of the canonical cotangent symplectic form. -/
@[simp]
lemma cotangentSymplecticForm_apply (x y : V × Module.Dual ℝ V) :
    cotangentSymplecticForm x y = y.2 x.1 - x.2 y.1 :=
  polarizationForm_apply x y

/-- The zero section $`V \times \{0\}` in the linear cotangent space $`V \times V^*`. -/
def cotangentZeroSection : Submodule ℝ (V × Module.Dual ℝ V) :=
  LinearMap.range (LinearMap.inl ℝ V (Module.Dual ℝ V))

/-- The cotangent fiber $`\{0\} \times V^*` in the linear cotangent space $`V \times V^*`. -/
def cotangentFiber : Submodule ℝ (V × Module.Dual ℝ V) :=
  LinearMap.range (LinearMap.inr ℝ V (Module.Dual ℝ V))

@[simp]
lemma mem_cotangentZeroSection_iff {x : V × Module.Dual ℝ V} :
    x ∈ cotangentZeroSection ↔ x.2 = 0 := by
  rw [cotangentZeroSection, LinearMap.range_inl, Submodule.mem_fst]

@[simp]
lemma mem_cotangentFiber_iff {x : V × Module.Dual ℝ V} :
    x ∈ cotangentFiber ↔ x.1 = 0 := by
  rw [cotangentFiber, LinearMap.range_inr, Submodule.mem_snd]

namespace SymplecticForm

/-- The symplectic orthogonal of the zero section is the zero section itself. -/
@[simp]
lemma orthogonal_cotangentZeroSection :
    (cotangentSymplecticForm (V := V)).orthogonal cotangentZeroSection =
      cotangentZeroSection := by
  ext x
  rw [SymplecticForm.mem_orthogonal_iff, mem_cotangentZeroSection_iff]
  constructor
  · intro hx
    apply LinearMap.ext
    intro v
    have := hx (v, 0) (by simp)
    simpa using this
  · intro hx y hy
    simp only [mem_cotangentZeroSection_iff] at hy
    simp [hx, hy]

/-- The symplectic orthogonal of a cotangent fiber is that fiber itself. -/
@[simp]
lemma orthogonal_cotangentFiber :
    (cotangentSymplecticForm (V := V)).orthogonal cotangentFiber = cotangentFiber := by
  ext x
  rw [SymplecticForm.mem_orthogonal_iff, mem_cotangentFiber_iff]
  constructor
  · intro hx
    exact (Module.forall_dual_apply_eq_zero_iff ℝ x.1).mp fun α => by
      have := hx (0, α) (by simp)
      simpa using this
  · intro hx y hy
    simp only [mem_cotangentFiber_iff] at hy
    simp [hx, hy]

/-- The zero section is Lagrangian for the canonical cotangent symplectic form. -/
lemma isLagrangian_cotangentZeroSection :
    (cotangentSymplecticForm (V := V)).IsLagrangian
      (cotangentZeroSection (V := V)) := by
  simp [isLagrangian_iff, isIsotropic_iff_le, isCoisotropic_iff_le,
    orthogonal_cotangentZeroSection]

/-- The vertical subspace $`\{0\} \times V^*` is Lagrangian for the canonical cotangent symplectic
form. -/
lemma isLagrangian_cotangentFiber :
    (cotangentSymplecticForm (V := V)).IsLagrangian (cotangentFiber (V := V)) := by
  simp [isLagrangian_iff, isIsotropic_iff_le, isCoisotropic_iff_le,
    orthogonal_cotangentFiber]

end SymplecticForm

end TauCeti
