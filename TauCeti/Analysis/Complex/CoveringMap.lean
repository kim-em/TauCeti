/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
import scripts.DocRoles

set_option doc.verso true

/-!
# Monodromy of the exponential covering map

The exponential map $`\exp : \mathbb{C} \to \mathbb{C} \setminus \{0\}` is a covering map
({name}`Complex.isCoveringMap_exp`) whose fibre over a point $`x` is a coset of $`2\pi i\mathbb{Z}`.
This file computes its monodromy: transporting a point of the fibre along a path $`\gamma` of
$`\mathbb{C} \setminus \{0\}` adds the displacement $`f(1) - f(0)` of any continuous logarithm $`f`
of $`\gamma`. In particular the loop $`t \mapsto x e^{2\pi i n t}`, which winds $`n` times around
the origin, acts on the fibre over $`x` by translation by $`2\pi i n`. So the fundamental group of
$`\mathbb{C} \setminus \{0\}` acts on the fibre $`2\pi i\mathbb{Z}` over $`1` through translations
by $`2\pi i\mathbb{Z}`.

## Main results

* {forward}`Complex.coe_monodromy_exp`: monodromy along a path adds the displacement of a logarithm
  of the path.
* {forward}`Complex.coe_monodromy_exp_of_winding`: monodromy along the loop winding $`n` times
  around the origin adds $`2\pi i n`.
* {forward}`Complex.coe_monodromyPerm_exp`: under the quotient-cover identification of the
  fundamental group with $`\mathbb{Z}`, an arbitrary loop class acts on the fibre by integer
  translation.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, §1.1 (the computation of
  $`\pi_1(S^1)` by lifting loops along the exponential).
-/

public section

open Real

namespace Complex

/-- *Monodromy of the exponential cover is translation by the displacement of a logarithm.* If
{lean}`f` is a continuous logarithm of a path {lean}`γ` from {lean}`x` to {lean}`y` in
$`\mathbb{C} \setminus \{0\}`, then transporting a point {lean}`e` of the fibre of {name}`exp` over
{lean}`x` along {lean}`γ` gives {lean}`e + (f 1 - f 0)`. -/
theorem coe_monodromy_exp {x y : {z : ℂ // z ≠ 0}} (γ : Path x y) (f : C(unitInterval, ℂ))
    (hf : ∀ t, exp (f t) = γ t)
    (e : (fun z : ℂ ↦ (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {x}) :
    (isCoveringMap_exp.monodromy (.mk γ) e : ℂ) = e + (f 1 - f 0) := by
  have he : exp (e : ℂ) = exp (f 0) := by
    rw [hf, γ.source]
    exact congrArg Subtype.val e.property
  -- The lift of `γ` starting at `e` is `t ↦ e - f 0 + f t`.
  rw [isCoveringMap_exp.monodromy_eq_apply_one (Γ := ⟨fun t ↦ (e : ℂ) - f 0 + f t, by fun_prop⟩)
    (funext fun t ↦ Subtype.ext ?_) (by simp)]
  · simp only [ContinuousMap.coe_mk]
    ring
  · simp [exp_add, exp_sub, he, hf, x.property]

/-- *The loop winding {lean}`n` times around the origin translates the fibre by $`2\pi i n`.* If
{lean}`γ` is the loop $`t \mapsto x e^{2\pi i n t}` at {lean}`x` in $`\mathbb{C} \setminus \{0\}`,
then transporting a point {lean}`e` of the fibre of {name}`exp` over {lean}`x` along {lean}`γ` gives
$`e + 2\pi i n`. -/
theorem coe_monodromy_exp_of_winding {x : {z : ℂ // z ≠ 0}} (n : ℤ) (γ : Path x x)
    (hγ : ∀ t : unitInterval, (γ t : ℂ) = x * exp (2 * π * I * n * (t : ℝ)))
    (e : (fun z : ℂ ↦ (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {x}) :
    (isCoveringMap_exp.monodromy (.mk γ) e : ℂ) = e + 2 * π * I * n := by
  have he : exp (e : ℂ) = x := congrArg Subtype.val e.property
  rw [coe_monodromy_exp γ ⟨fun t ↦ (e : ℂ) + 2 * π * I * n * (t : ℝ), by fun_prop⟩
    (fun t ↦ by simp [exp_add, he, hγ])]
  simp

/-- *The exponential monodromy representation is integer translation.* Choosing a lift {lean}`e₀`
identifies the fundamental group with $`\mathbb{Z}` via Mathlib's quotient-cover equivalence and
{name}`AddSubgroup.zmultiplesEquivInt`. A class with integer coordinate $`n` translates every point
of the fibre by $`n \cdot (2\pi i)`. At $`x = 1` with $`e_0 = 0`, the fibre is $`2\pi i\mathbb{Z}`
itself. -/
theorem coe_monodromyPerm_exp {x : {z : ℂ // z ≠ 0}}
    (e₀ : (fun z : ℂ ↦ (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {x})
    (γ : FundamentalGroup {z : ℂ // z ≠ 0} x)
    (e : (fun z : ℂ ↦ (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {x}) :
    let w := (isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e₀).trans
      (MulOpposite.opMulEquiv.symm.trans
        (AddSubgroup.zmultiplesEquivInt
          (by simp [Real.pi_ne_zero] : (2 * π * I : ℂ) ≠ 0)).toMultiplicative)
    (isCoveringMap_exp.monodromyPerm x γ e : ℂ) = e + (w γ).toAdd * (2 * π * I) := by
  let ν := AddSubgroup.zmultiplesEquivInt
    (by simp [Real.pi_ne_zero] : (2 * π * I : ℂ) ≠ 0)
  have h := isAddQuotientCoveringMap_exp.unop_fundamentalGroupToMulOpposite_smul
    (e := e) (γ := γ)
  rw [← isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_eq e₀ e] at h
  -- Express Mathlib's multiplicatively tagged subgroup action as addition in ℂ.
  change ((isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e₀ γ).unop.toAdd : ℂ) + e =
    (isCoveringMap_exp.monodromyPerm x γ e : ℂ) at h
  rw [← h, add_comm]
  have hn := congrArg Subtype.val (ν.symm_apply_apply
    (isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e₀ γ).unop.toAdd).symm
  dsimp only [ν] at hn
  rw [AddSubgroup.coe_zmultiplesEquivInt_symm_apply, zsmul_eq_mul] at hn
  exact congrArg ((e : ℂ) + ·) hn

end Complex
