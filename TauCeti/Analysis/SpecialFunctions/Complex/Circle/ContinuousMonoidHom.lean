/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous homomorphisms out of the circle through {name}`Circle.exp`

Mathlib's exponential $`\operatorname{Circle.exp}(t) = e^{it}` is a surjective continuous
homomorphism from the real line onto the circle with kernel $`2\pi\mathbb{Z}`, and a quotient map.
So a continuous homomorphism $`f : \mathbb{R} \to G` with $`f (2\pi) = 1` descends to a continuous
homomorphism $`\psi : \operatorname{Circle} \to G` with
$`\psi(\operatorname{Circle.exp}(t)) = f(t)`. This file packages that descent as an instance of
{name}`ContinuousMonoidHom.liftOfIsQuotientMap` for {name}`Circle.expContinuousMonoidHom`.

## Main declarations

* {forward}`Circle.isQuotientMap_expContinuousMonoidHom`: {name}`Circle.exp`, packaged as a
  continuous homomorphism, is a quotient map.
* {forward}`ContinuousMonoidHom.ext_circleExp`: continuous homomorphisms out of the circle agreeing
  on every {forward_lean}`Circle.exp t` are equal.
* {forward}`ContinuousMonoidHom.circleLift`: the continuous homomorphism from {name}`Circle` to $`G`
  induced by a continuous homomorphism from {name}`Multiplicative` $`\mathbb{R}` to $`G` that is
  trivial at $`2\pi`.
* {forward}`ContinuousMonoidHom.circleLift_circleExp`: its value at {forward_lean}`Circle.exp t` is
  $`f(t)`.
* {forward}`ContinuousMonoidHom.circleLift_unique`: it is the only such continuous homomorphism.
-/

public section

noncomputable section

open Real

namespace Circle

/-- {name}`Circle.expContinuousMonoidHom` is a quotient map from the real line onto the circle. -/
theorem isQuotientMap_expContinuousMonoidHom :
    Topology.IsQuotientMap expContinuousMonoidHom := by
  rw [show ⇑expContinuousMonoidHom = exp ∘ Multiplicative.toAdd from
    funext expContinuousMonoidHom_apply]
  exact isAddQuotientCoveringMap_exp.toIsQuotientMap.comp
    (isOpenMap_toAdd.isQuotientMap continuous_toAdd Multiplicative.toAdd.surjective)

end Circle

namespace ContinuousMonoidHom

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- Continuous homomorphisms out of the circle are determined by their values on
{forward_lean}`Circle.exp t`. -/
theorem ext_circleExp {ψ φ : Circle →ₜ* G} (h : ∀ t : ℝ, ψ (Circle.exp t) = φ (Circle.exp t)) :
    ψ = φ :=
  ext fun z ↦ by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact h t

/-- *Descent through {name}`Circle.exp`.* A continuous homomorphism $`f : \mathbb{R} \to G` with
$`f (2\pi) = 1` induces the continuous homomorphism $`\operatorname{Circle.exp}(t) \mapsto f(t)`
from the circle ({forward}`ContinuousMonoidHom.circleLift_circleExp`). -/
def circleLift (f : Multiplicative ℝ →ₜ* G) (hf : f (.ofAdd (2 * π)) = 1) : Circle →ₜ* G :=
  liftOfIsQuotientMap Circle.expContinuousMonoidHom Circle.isQuotientMap_expContinuousMonoidHom f
    fun t ht ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.coe_ofClass, Circle.expContinuousMonoidHom_apply] at ht
      rw [MonoidHom.mem_ker, MonoidHom.coe_ofClass]
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 ht
      have hper : Function.Periodic (fun s : ℝ ↦ f (.ofAdd s)) (2 * π) := fun s ↦ by
        beta_reduce
        rw [ofAdd_add, map_mul, hf, mul_one]
      rw [← ofAdd_toAdd t, hn, hper.int_mul_eq, ofAdd_zero, map_one]

/-- The descent of {lean}`f` through {name}`Circle.exp` sends {lean}`Circle.exp t` to {lean}`f t`.
-/
@[simp]
theorem circleLift_circleExp (f : Multiplicative ℝ →ₜ* G) (hf : f (.ofAdd (2 * π)) = 1)
    (t : ℝ) : circleLift f hf (Circle.exp t) = f (.ofAdd t) := by
  rw [← toAdd_ofAdd t, ← Circle.expContinuousMonoidHom_apply, circleLift,
    liftOfIsQuotientMap_comp_apply, toAdd_ofAdd]

/-- *Uniqueness of the descent through {name}`Circle.exp`.* A continuous homomorphism {lean}`ψ` out
of the circle with $`\psi(\operatorname{Circle.exp}(t)) = f(t)` for every $`t` is
{lean}`circleLift f hf`. -/
theorem circleLift_unique (f : Multiplicative ℝ →ₜ* G) (hf : f (.ofAdd (2 * π)) = 1)
    {ψ : Circle →ₜ* G} (h : ∀ t : ℝ, ψ (Circle.exp t) = f (.ofAdd t)) :
    ψ = circleLift f hf :=
  ext_circleExp fun t ↦ by rw [h, circleLift_circleExp]

end ContinuousMonoidHom
