/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.ExteriorPower
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.ExteriorPower.Square
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetric exterior product of linear maps on the second exterior power

When $`2` is invertible in a commutative ring $`R`, any two linear maps $`f, g` from $`M` to $`N`
(linear over $`R`) induce an $`R`-linear map {forward}`exteriorPower.symmMap₂`
$`\operatorname{symmMap}_2(f, g) : \bigwedge^2_R M \to \bigwedge^2_R N` given on pure wedges by
$`(f \wedge g)(u \wedge v) = \frac{1}{2}(f(u) \wedge g(v) + g(u) \wedge f(v))`. On the diagonal
$`\operatorname{symmMap}_2(f, f) = \operatorname{map}(2, f)`, and pairing an endomorphism with
{name}`id` gives half the derivation action {name}`exteriorPower.lieMap` in degree $`2`.
Polarizing {name (full := exteriorPower.map)}`map` in degree $`2` yields
$`\operatorname{symmMap}_2(f, g) = \frac{1}{2}(\operatorname{map}(2, f + g) - \operatorname{map}(2, f) - \operatorname{map}(2, g))`.

In Riemannian geometry (Böhm–Wilking, Section 2; cf. Besse, Section 1.G for the unnormalized
bilinear-form Kulkarni–Nomizu product $`h \odot k`), this $`\frac{1}{2}`-normalized operator wedge
product is the operator-side counterpart of the Kulkarni–Nomizu product, expressing the scalar
curvature operator via $`id \land id = id` and the traceless-Ricci operator via
$`\operatorname{Ric}_0 \land \operatorname{id}`.

## Main definitions

* {forward}`exteriorPower.symmMap₂`:
  $`(f, g) \mapsto (u \wedge v \mapsto \frac{1}{2}(f(u) \wedge g(v) + g(u) \wedge f(v)))`.

## Main results

* {forward}`exteriorPower.symmMap₂_apply_ιMulti`, {forward}`exteriorPower.symmMap₂_comm`,
  {forward}`exteriorPower.symmMap₂_self`,
  {forward}`exteriorPower.symmMap₂_eq_invOf_two_smul_map_add_sub`,
  {forward}`exteriorPower.symmMap₂_id_right`, {forward}`exteriorPower.symmMap₂_id_left`,
  {forward}`exteriorPower.symmMap₂_comp_symmMap₂`, {forward}`exteriorPower.map_comp_symmMap₂`,
  {forward}`exteriorPower.symmMap₂_comp_map`, and
  {forward}`LinearEquiv.exteriorPower_arrowCongr_symmMap₂`.

## References

* C. Böhm and B. Wilking, _Manifolds with positive curvature operators are space forms_,
  Ann. of Math. 167 (2008), 1079–1097, Section 2.
* A. L. Besse, _Einstein Manifolds_, Springer (1987), Section 1.G.
-/

public section

namespace exteriorPower

variable {R M N : Type*} [CommRing R] [Invertible (2 : R)]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private noncomputable def symmWedgeBilin (f g : M →ₗ[R] N) : M →ₗ[R] M →ₗ[R] ⋀[R]^2 N :=
  LinearMap.mk₂ R (fun u v ↦ ⅟(2 : R) • (ιMulti R 2 ![f u, g v] + ιMulti R 2 ![g u, f v]))
    (fun _ _ _ ↦ by simp only [map_add, ιMulti_two_add_left]; module)
    (fun _ _ _ ↦ by simp only [map_smul, ιMulti_two_smul_left]; module)
    (fun _ _ _ ↦ by simp only [map_add, ιMulti_two_add_right]; module)
    (fun _ _ _ ↦ by simp only [map_smul, ιMulti_two_smul_right]; module)

private theorem isAlt_symmWedgeBilin (f g : M →ₗ[R] N) : (symmWedgeBilin f g).IsAlt := fun x ↦ by
  simp [symmWedgeBilin, ιMulti_two_swap (f x) (g x)]

/-- The symmetric exterior product of two linear maps $`f, g` from $`M` to $`N` (linear over $`R`)
on the second exterior power, characterized by
$`\operatorname{symmMap}_2(f, g)(u \wedge v) = \frac{1}{2}(f(u) \wedge g(v) + g(u) \wedge f(v))`. -/
noncomputable def symmMap₂ :
    (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] N) →ₗ[R] (⋀[R]^2 M →ₗ[R] ⋀[R]^2 N) := by
  refine LinearMap.mk₂ R (fun f g ↦ alternatingMapLinearEquiv
    (isAlt_symmWedgeBilin f g).toAlternatingMap) ?_ ?_ ?_ ?_ <;>
  refine fun _ _ _ ↦ linearMap_ext_ιMulti_two fun _ _ ↦ ?_ <;>
  simp only [LinearMap.add_apply, LinearMap.smul_apply, symmWedgeBilin,
    alternatingMapLinearEquiv_apply_ιMulti, LinearMap.IsAlt.toAlternatingMap_apply,
    LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ιMulti_two_add_left,
    ιMulti_two_add_right, ιMulti_two_smul_left, ιMulti_two_smul_right] <;> module

/-- On $`u \land v`, {lean}`symmMap₂ f g` evaluates to
$`\frac{1}{2}(f(u) \wedge g(v) + g(u) \wedge f(v))`. -/
@[simp] theorem symmMap₂_apply_ιMulti (f g : M →ₗ[R] N) (u v : M) :
    symmMap₂ f g (ιMulti R 2 ![u, v]) =
      ⅟(2 : R) • (ιMulti R 2 ![f u, g v] + ιMulti R 2 ![g u, f v]) := by
  simp [symmMap₂, symmWedgeBilin]

/-- Tuple-indexed form of {name}`symmMap₂_apply_ιMulti`. -/
theorem symmMap₂_apply_ιMulti_tuple (f g : M →ₗ[R] N) (v : Fin 2 → M) :
    symmMap₂ f g (ιMulti R 2 v) =
      ⅟(2 : R) • (ιMulti R 2 ![f (v 0), g (v 1)] + ιMulti R 2 ![g (v 0), f (v 1)]) := by
  rw [← symmMap₂_apply_ιMulti, ← FinVec.etaExpand_eq v]; rfl

/-- {name}`symmMap₂` is symmetric in its two linear-map arguments. -/
theorem symmMap₂_comm (f g : M →ₗ[R] N) : symmMap₂ f g = symmMap₂ g f :=
  linearMap_ext_ιMulti_two fun _ _ ↦ by simp only [symmMap₂_apply_ιMulti, add_comm]

/-- On the diagonal $`(f, f)`, {name}`symmMap₂` agrees with {lean}`exteriorPower.map 2 f`. -/
@[simp] theorem symmMap₂_self (f : M →ₗ[R] N) : symmMap₂ f f = map 2 f :=
  linearMap_ext_ιMulti_two fun _ _ ↦ by simp only [symmMap₂_apply_ιMulti, map_apply_ιMulti_two,
    ← two_smul R, smul_smul, invOf_mul_self, one_smul]

/-- Polarization identity expressing {lean}`symmMap₂ f g` in terms of {name}`exteriorPower.map` in
degree $`2`. -/
theorem symmMap₂_eq_invOf_two_smul_map_add_sub (f g : M →ₗ[R] N) :
    symmMap₂ f g = ⅟(2 : R) • (map 2 (f + g) - map 2 f - map 2 g) := by
  have h : map 2 (f + g) - map 2 f - map 2 g = (2 : R) • symmMap₂ f g := by
    rw [← symmMap₂_self (f + g), ← symmMap₂_self f, ← symmMap₂_self g]
    simp only [map_add, LinearMap.add_apply, symmMap₂_comm g f, two_smul]
    abel
  rw [h, smul_smul, invOf_mul_self, one_smul]

/-- Pairing an endomorphism {lean}`f` with {name}`id` gives half the derivation action
{lean}`lieMap 2 f`. -/
theorem symmMap₂_id_right (f : Module.End R M) :
    symmMap₂ f LinearMap.id = ⅟(2 : R) • lieMap 2 f :=
  linearMap_ext_ιMulti_two fun _ _ ↦ by simp only [symmMap₂_apply_ιMulti, LinearMap.id_apply,
    LinearMap.smul_apply, lieMap_two_apply_ιMulti]

/-- Pairing {name}`id` with an endomorphism {lean}`f` gives half the derivation action
{lean}`lieMap 2 f`. -/
theorem symmMap₂_id_left (f : Module.End R M) :
    symmMap₂ LinearMap.id f = ⅟(2 : R) • lieMap 2 f := by rw [symmMap₂_comm, symmMap₂_id_right]

variable {P : Type*} [AddCommGroup P] [Module R P]

/-- Composition law for {name}`symmMap₂`:
$`(f_1 \wedge g_1) \circ (f_2 \wedge g_2) = \frac{1}{2}((f_1 \circ f_2) \wedge (g_1 \circ g_2) + (f_1 \circ g_2) \wedge (g_1 \circ f_2))`.
-/
theorem symmMap₂_comp_symmMap₂ (f₁ g₁ : N →ₗ[R] P) (f₂ g₂ : M →ₗ[R] N) :
    (symmMap₂ f₁ g₁).comp (symmMap₂ f₂ g₂) =
      ⅟(2 : R) • (symmMap₂ (f₁.comp f₂) (g₁.comp g₂) + symmMap₂ (f₁.comp g₂) (g₁.comp f₂)) :=
  linearMap_ext_ιMulti_two fun _ _ ↦ by simp only [LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.add_apply, symmMap₂_apply_ιMulti, map_smul, map_add]; module

/-- Naturality of {name}`symmMap₂` under post-composition with {lean}`map 2 h`. -/
theorem map_comp_symmMap₂ (h : N →ₗ[R] P) (f g : M →ₗ[R] N) :
    (map 2 h).comp (symmMap₂ f g) = symmMap₂ (h.comp f) (h.comp g) := by
  rw [← symmMap₂_self h, symmMap₂_comp_symmMap₂, symmMap₂_comm (h.comp g) (h.comp f), ← two_smul R,
    smul_smul, invOf_mul_self, one_smul]

/-- Naturality of {name}`symmMap₂` under pre-composition with {lean}`map 2 h`. -/
theorem symmMap₂_comp_map (f g : N →ₗ[R] P) (h : M →ₗ[R] N) :
    (symmMap₂ f g).comp (map 2 h) = symmMap₂ (f.comp h) (g.comp h) := by
  rw [← symmMap₂_self h, symmMap₂_comp_symmMap₂, ← two_smul R, smul_smul, invOf_mul_self, one_smul]

end exteriorPower

namespace LinearEquiv

variable {R M N M' N' : Type*} [CommRing R] [Invertible (2 : R)]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- Transporting {lean}`exteriorPower.symmMap₂ f g` along domain and codomain equivalences
{lean}`e₁` and {lean}`e₂` transports each factor via {name}`LinearEquiv.arrowCongr` of {lean}`e₁`
and {lean}`e₂`. -/
theorem exteriorPower_arrowCongr_symmMap₂ (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (f g : M →ₗ[R] N) :
    ((e₁.exteriorPower 2).arrowCongr (e₂.exteriorPower 2)) (exteriorPower.symmMap₂ f g) =
      exteriorPower.symmMap₂ (e₁.arrowCongr e₂ f) (e₁.arrowCongr e₂ g) :=
  exteriorPower.linearMap_ext_ιMulti_two fun u v ↦ by
    rw [LinearEquiv.arrowCongr_apply]
    simp only [LinearEquiv.exteriorPower_symm, LinearEquiv.exteriorPower_apply_ιMulti,
      exteriorPower.symmMap₂_apply_ιMulti_tuple, map_smul, map_add, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, LinearEquiv.arrowCongr_apply]
    congr 2

end LinearEquiv
