/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Topology.Circle.FreeLoop

import TauCeti.Topology.Instances.AddCircle.Lift
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifts of circle maps to the real line

Every circle map $`f : S^1 \to S^1` lifts through the covering {name}`Circle.exp`,
$`\mathbb{R} \to S^1`, to a continuous $`F : \mathbb{R} \to \mathbb{R}` with
$`\exp(F(\theta)) = f(\exp \theta)` ({forward}`Circle.exists_lift_continuousMap`), since
$`\mathbb{R}` is simply connected. A full turn of the argument moves any such lift by
$`2\pi` times the degree of $`f` ({forward}`Circle.lift_add_two_pi`). Lifts compose,
so the degree is multiplicative under composition ({forward}`ContinuousMap.circleDegree_comp`),
and a homeomorphism of the circle has degree $`1` or $`-1`
({forward}`Homeomorph.circleDegree_eq_one_or_eq_neg_one`); so the degree is a
group homomorphism {forward}`Circle.homeomorphDegree` from the homeomorphisms of the circle,
$`S^1 \simeq_t S^1`, to the units $`\mathbb{Z}^\times`. A lift of a homeomorphism of degree $`1`
is strictly increasing ({forward}`Circle.strictMono_lift`, transported from
{name}`AddCircle.strictMono_or_strictAnti_of_lift`), and conversely a circle map with a continuous
strictly increasing lift that moves by $`2\pi` under a full turn is bijective
({forward}`Circle.bijective_of_strictMono_lift`, via {name}`AddCircle.homeomorphOfLift`).

## Main results

* {forward}`Circle.exists_lift_continuousMap`: circle maps lift through {name}`Circle.exp`.
* {forward}`Circle.lift_add_two_pi`, {forward}`Circle.lift_add_int_mul_two_pi`: a lift of $`f` moves
  by $`2\pi \cdot \deg f` under a full turn, and by $`2\pi` when $`f` has degree $`1`
  ({forward}`Circle.lift_add_two_pi_of_circleDegree_eq_one`).
* {forward}`ContinuousMap.circleDegree_comp`: $`\deg (f \circ g) = \deg f \cdot \deg g`.
* {forward}`Homeomorph.circleDegree_eq_one_or_eq_neg_one`: homeomorphisms of the circle have degree
  $`\pm1`.
* {forward}`Circle.homeomorphDegree`: the degree as a homomorphism from the group of homeomorphisms
  $`S^1 \to S^1` to $`\mathbb{Z}^\times`.
* {forward}`Circle.strictMono_lift`: lifts of homeomorphisms of degree $`1` are strictly increasing.
* {forward}`Circle.bijective_of_strictMono_lift`: a circle map with a continuous strictly increasing
  lift that moves by $`2\pi` under a full turn is bijective.
-/

public section

open Function Real TauCeti

namespace Circle

/-- *Circle maps lift to the real line.* Every continuous $`f : S^1 \to S^1` has a continuous lift
$`F : \mathbb{R} \to \mathbb{R}` through {name}`Circle.exp`, $`\exp(F(\theta)) = f(\exp \theta)`. -/
theorem exists_lift_continuousMap (f : C(Circle, Circle)) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ θ, exp (F θ) = f (exp θ) := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp ⟨exp, exp.continuous⟩) 0 (Complex.arg (f (exp 0))) (exp_arg _)
  exact ⟨F, F.continuous, fun θ ↦ congr_fun hF θ⟩

variable {f : C(Circle, Circle)} {F : ℝ → ℝ}

/-- *A full turn moves a lift by the degree.* If {lean}`F` lifts the circle map {lean}`f` through
{name}`Circle.exp`, then $`F (\theta + 2\pi) = F \theta + 2\pi \cdot \deg f`. -/
theorem lift_add_two_pi (hF : Continuous F) (hFf : ∀ θ, exp (F θ) = f (exp θ)) (θ : ℝ) :
    F (θ + 2 * π) = F θ + f.circleDegree * (2 * π) := by
  -- `F (· + 2π)` is another lift of `f`, so it differs from `F` by a constant number of turns
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add_of_exp_eq (G := fun θ ↦ F (θ + 2 * π)) (G' := F)
    (by fun_prop) hF fun θ ↦ by rw [hFf, hFf, exp_add_two_pi]
  -- that number is the degree, read on the angle function `t ↦ F (2πt)` of `f`'s loop
  have hdeg := f.sub_eq_circleDegree_mul (θ := fun t : unitInterval ↦ F (2 * π * t))
    (by fun_prop) fun t ↦ by rw [hFf, unitToCircle_apply]
  have h0 := hm 0
  simp only [Set.Icc.coe_one, mul_one, Set.Icc.coe_zero, mul_zero, zero_add] at hdeg h0
  have hmd : (m : ℝ) * (2 * π) = f.circleDegree * (2 * π) := by linarith
  rw [hm θ, hmd]

/-- A lift of {lean}`f` moves by $`2\pi n \cdot \deg f` under {lean}`n` full turns. -/
theorem lift_add_int_mul_two_pi (hF : Continuous F) (hFf : ∀ θ, exp (F θ) = f (exp θ)) (θ : ℝ)
    (n : ℤ) : F (θ + n * (2 * π)) = F θ + n * (f.circleDegree * (2 * π)) :=
  AddCircle.lift_add_int_mul (lift_add_two_pi hF hFf) θ n

/-- A lift of a circle map of degree $`1` moves by $`2\pi` under a full turn. -/
theorem lift_add_two_pi_of_circleDegree_eq_one (hd : f.circleDegree = 1) (hF : Continuous F)
    (hFf : ∀ θ, exp (F θ) = f (exp θ)) (θ : ℝ) : F (θ + 2 * π) = F θ + 2 * π := by
  rw [lift_add_two_pi hF hFf, hd, Int.cast_one, one_mul]

end Circle

namespace ContinuousMap

open Circle

/-- *The degree is multiplicative*: $`\deg (f \circ g) = \deg f \cdot \deg g` for circle maps. -/
@[simp]
theorem circleDegree_comp (f g : C(Circle, Circle)) :
    (f.comp g).circleDegree = f.circleDegree * g.circleDegree := by
  obtain ⟨F, hF, hFf⟩ := exists_lift_continuousMap f
  obtain ⟨G, hG, hGg⟩ := exists_lift_continuousMap g
  -- `F ∘ G` lifts `f ∘ g`; compare the two ways of computing its value after a full turn
  have hFG : ∀ θ, Circle.exp (F (G θ)) = f.comp g (Circle.exp θ) := fun θ ↦ by
    rw [hFf, hGg, comp_apply]
  have h₁ := lift_add_two_pi (hF.comp hG) hFG 0
  have h₂ := lift_add_int_mul_two_pi hF hFf (G 0) g.circleDegree
  simp only [Function.comp_apply, zero_add] at h₁
  have hG0 := lift_add_two_pi hG hGg 0
  rw [zero_add] at hG0
  rw [hG0, h₂] at h₁
  have hπ : (2 * π) ≠ 0 := by positivity
  exact_mod_cast mul_right_cancel₀ hπ (by push_cast; linear_combination -h₁ :
    ((f.comp g).circleDegree : ℝ) * (2 * π) = (f.circleDegree * g.circleDegree : ℤ) * (2 * π))

end ContinuousMap

/-- *Homeomorphisms of the circle have degree $`\pm1`*, as
$`\deg f \cdot \deg f^{-1} = \deg id = 1`. -/
theorem Homeomorph.circleDegree_eq_one_or_eq_neg_one (f : Circle ≃ₜ Circle) :
    f.toContinuousMap.circleDegree = 1 ∨ f.toContinuousMap.circleDegree = -1 := by
  have h : f.toContinuousMap.comp f.symm.toContinuousMap = ContinuousMap.id Circle :=
    ContinuousMap.ext fun z ↦ f.apply_symm_apply z
  have := ContinuousMap.circleDegree_comp f.toContinuousMap f.symm.toContinuousMap
  rw [h, ContinuousMap.circleDegree_id] at this
  exact Int.eq_one_or_neg_one_of_mul_eq_one this.symm

namespace Circle

/-- The *degree of a homeomorphism* of the circle, as a homomorphism to the units $`\{\pm 1\}` of
$`\mathbb{Z}` ({name}`Homeomorph.circleDegree_eq_one_or_eq_neg_one`,
{name}`ContinuousMap.circleDegree_comp`). -/
noncomputable def homeomorphDegree : (Circle ≃ₜ Circle) →* ℤˣ where
  toFun f := (Int.isUnit_iff.2 (Homeomorph.circleDegree_eq_one_or_eq_neg_one f)).unit
  map_one' := Units.ext <| by
    have h : (1 : Circle ≃ₜ Circle).toContinuousMap = ContinuousMap.id Circle :=
      ContinuousMap.ext Homeomorph.one_apply
    simp only [IsUnit.unit_spec, h, ContinuousMap.circleDegree_id, Units.val_one]
  map_mul' f g := Units.ext <| by
    have h : (f * g : Circle ≃ₜ Circle).toContinuousMap =
        f.toContinuousMap.comp g.toContinuousMap :=
      ContinuousMap.ext (Homeomorph.mul_apply f g)
    simp only [IsUnit.unit_spec, h, ContinuousMap.circleDegree_comp, Units.val_mul]

@[simp]
theorem coe_homeomorphDegree (f : Circle ≃ₜ Circle) :
    (homeomorphDegree f : ℤ) = f.toContinuousMap.circleDegree :=
  IsUnit.unit_spec _

open AddCircle in
/-- *Lifts of degree-one homeomorphisms of the circle are strictly increasing.* This is
{name}`AddCircle.strictMono_or_strictAnti_of_lift`, transported along
{name}`AddCircle.homeomorphCircle'`; its orientation-reversing case is excluded by the degree. -/
theorem strictMono_lift {f : Circle ≃ₜ Circle} (hd : f.toContinuousMap.circleDegree = 1)
    {F : ℝ → ℝ} (hF : Continuous F) (hFf : ∀ θ, exp (F θ) = f (exp θ)) : StrictMono F := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hφ : ∀ θ : ℝ, homeomorphCircle'.trans (f.trans homeomorphCircle'.symm) θ = F θ :=
    fun θ ↦ by
      rw [Homeomorph.trans_apply, Homeomorph.trans_apply, homeomorphCircle'_apply_mk, ← hFf,
        ← homeomorphCircle'_apply_mk, Homeomorph.symm_apply_apply]
  refine (strictMono_or_strictAnti_of_lift hF hφ).elim And.left fun ⟨_, h⟩ ↦ ?_
  -- a lift cannot move by both `2π` and `-2π` under a full turn
  have h₁ := h 0
  have h₂ := lift_add_two_pi_of_circleDegree_eq_one hd hF hFf 0
  rw [zero_add] at h₁ h₂
  linarith [pi_pos]

open AddCircle in
/-- *A circle map with a strictly increasing lift of degree one is bijective.* If {lean}`G` is a
continuous strictly increasing lift of {lean}`g` through {name}`Circle.exp` with
$`G (\theta + 2\pi) = G \theta + 2\pi`, then {lean}`g` is bijective. Transport the bijectivity of
{name}`AddCircle.homeomorphOfLift` along {name}`AddCircle.homeomorphCircle'`. -/
theorem bijective_of_strictMono_lift {g : Circle → Circle} {G : ℝ → ℝ} (hG : StrictMono G)
    (hGc : Continuous G) (hper : ∀ θ, G (θ + 2 * π) = G θ + 2 * π)
    (hGg : ∀ θ, exp (G θ) = g (exp θ)) : Bijective g := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hφ : ∀ θ : ℝ, (homeomorphCircle'.symm ∘ g ∘ homeomorphCircle') θ = G θ := fun θ ↦ by
    rw [comp_apply, comp_apply, homeomorphCircle'_apply_mk, ← hGg, ← homeomorphCircle'_apply_mk,
      Homeomorph.symm_apply_apply]
  have hbij := (homeomorphOfLift _ two_pi_pos.ne' hG.injective hGc hper hφ).bijective
  rwa [coe_homeomorphOfLift, homeomorphCircle'.symm.bijective.of_comp_iff',
    homeomorphCircle'.bijective.of_comp_iff] at hbij

end Circle
