/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reflection
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import scripts.DocRoles

set_option doc.verso true

/-!
# The root of a positive definite binary quadratic form

A positive definite integral form $`f = a x^2 + b x y + c y^2` of discriminant $`-D < 0` has exactly
one root $`\tau` in the upper half-plane, $`\tau = (-b + i \sqrt{D}) / (2 a)`: the quadratic
$`a z^2 + b z + c` has the two conjugate roots $`(-b \pm i \sqrt{D}) / (2 a)`, and $`a > 0` puts the
one with $`+` in $`\mathbb{H}`. This file defines $`\tau` as
{forward}`TauCeti.BinaryQuadraticForm.root` and shows that it is compatible with the actions of
$`\operatorname{SL}(2, \mathbb{Z})`:
$`\operatorname{root}(\gamma \cdot f) = \gamma \cdot \operatorname{root}(f)`, where
$`\gamma \cdot f = f \circ \gamma^{-1}` is the action of the basic file on binary quadratic forms
and $`\gamma \cdot \tau` is the Möbius action. Since
{forward (full := TauCeti.BinaryQuadraticForm.root)}`root` is moreover injective for fixed $`D`, it
identifies the stabiliser of $`f` with that of $`\tau`.

This is how the reduction theory of positive definite forms is transported to the upper half-plane:
$`f` is reduced exactly when $`\tau` lies in the standard fundamental domain (up to the boundary
identifications), and the automorphism group of $`f` is the stabiliser of $`\tau`, of order $`4`
when $`\tau` lies in the $`\operatorname{SL}(2, \mathbb{Z})`-orbit of $`i`, $`6` when it lies in
that of $`\rho`, and $`2` otherwise
({name (scope := "TauCeti.NumberTheory.Modular.Stabilizer")}`TauCeti.ModularGroup.card_stabilizer_of_orbit_eq_I`,
{name (scope := "TauCeti.NumberTheory.Modular.Stabilizer")}`TauCeti.ModularGroup.card_stabilizer_of_orbit_eq_ρ`
and
{name (scope := "TauCeti.NumberTheory.Modular.Stabilizer")}`TauCeti.ModularGroup.card_stabilizer_eq_two_of_orbit_ne_I_of_orbit_ne_ρ`).

## Main definitions

* {forward}`TauCeti.BinaryQuadraticForm.root`: the root $`(-b + i \sqrt{D}) / (2 a)` in
  $`\mathbb{H}` of a form in $`\operatorname{posDef}(D)`.

## Main results

* {forward}`TauCeti.BinaryQuadraticForm.eq_root_iff`: $`\operatorname{root}(f)` is the only point of
  $`\mathbb{H}` at which $`a z^2 + b z + c` vanishes.
* {forward}`TauCeti.BinaryQuadraticForm.discrim_neg_of_quadratic_upperHalfPlane`: an integral
  quadratic relation $`a \tau^2 + b \tau + c = 0` satisfied by $`\tau \in \mathbb{H}` with
  $`a \ne 0` has negative discriminant.
* {forward}`TauCeti.BinaryQuadraticForm.root_smul`:
  $`\operatorname{root}(\gamma \cdot f) = \gamma \cdot \operatorname{root}(f)`.
* {forward}`TauCeti.BinaryQuadraticForm.root_injective`: for fixed $`D`, a form is determined by its
  root.
* {forward}`TauCeti.BinaryQuadraticForm.normSq_root`: $`|\operatorname{root}(f)|^2 = c / a`.
* {forward}`TauCeti.BinaryQuadraticForm.conj_denom_mul_denom_root`:
  $`\operatorname{conj}(\operatorname{denom}(\gamma, \operatorname{root}(f))) \cdot
  \operatorname{denom}(\gamma, \operatorname{root}(f)) = (\gamma \cdot f).a / f.a`.
* {forward}`TauCeti.BinaryQuadraticForm.stabilizer_root`: the stabiliser of
  $`\operatorname{root}(f)` in $`\operatorname{SL}(2, \mathbb{Z})` is the stabiliser of $`f`.
* {forward}`TauCeti.BinaryQuadraticForm.root_of_eq_reflected`: the root of the reflected form
  $`a x^2 - b x y + c y^2` is the reflection $`-\operatorname{conj}(\tau)` of the root $`\tau` of
  $`a x^2 + b x y + c y^2`.
* {forward}`TauCeti.BinaryQuadraticForm.root_of_eq_smul`,
  {forward}`TauCeti.BinaryQuadraticForm.root_eq_root_of_eq_primPart`: positive definite forms
  related by scalar multiplication (in particular, a form and its primitive part) have the same root
  in $`\mathbb{H}`.

## References

* H. Cohen, _A Course in Computational Algebraic Number Theory_, Graduate Texts in Mathematics
  138, Springer, 1993, §5.3.
* D. Zagier, _Zetafunktionen und quadratische Körper_, Springer, 1981, §8.
-/

public section

open Complex ComplexConjugate
open UpperHalfPlane hiding I
open scoped MatrixGroups

namespace TauCeti

namespace BinaryQuadraticForm

variable {D : ℕ} [NeZero D]

/-- The root $`(-b + i \sqrt{D}) / (2 a)` in the upper half-plane of a positive definite form
$`a x^2 + b x y + c y^2` of discriminant $`-D`. -/
noncomputable def root (f : posDef D) : ℍ :=
  ⟨⟨-(f.val.b : ℝ) / (2 * f.val.a), √(D : ℝ) / (2 * f.val.a)⟩,
    by have := NeZero.pos D; have := (mem_posDef.1 f.property).2; positivity⟩

/-- The real part of the root of $`a x^2 + b x y + c y^2` is $`-b / (2 a)`. -/
@[simp]
theorem re_root (f : posDef D) : (root f).re = -(f.val.b : ℝ) / (2 * f.val.a) :=
  (rfl)

/-- The imaginary part of the root of $`a x^2 + b x y + c y^2` is $`\sqrt{D} / (2 a)`. -/
@[simp]
theorem im_root (f : posDef D) : (root f).im = √(D : ℝ) / (2 * f.val.a) :=
  (rfl)

/-- As a complex number, the root of $`a x^2 + b x y + c y^2` is $`(-b + i \sqrt{D}) / (2 a)`. -/
theorem coe_root (f : posDef D) : (root f : ℂ) = (-(f.val.b : ℂ) + √(D : ℝ) * I) / (2 * f.val.a)
    := by
  simp [← (root f).re_add_im, add_div, mul_div_right_comm]

/-- {lean}`root f` is the only point of the upper half-plane at which $`a z^2 + b z + c` vanishes:
the other root $`(-b - i \sqrt{D}) / (2 a)` lies in the lower half-plane. -/
theorem eq_root_iff (f : posDef D) (z : ℍ) :
    z = root f ↔ (f.val.a : ℂ) * z ^ 2 + f.val.b * z + f.val.c = 0 := by
  obtain ⟨hD, ha⟩ := mem_posDef.1 f.property
  -- Over `ℂ` the discriminant `-D` of a form in `posDef D` is the square of `i √D`.
  have hd : discrim (f.val.a : ℂ) f.val.b f.val.c = (√(D : ℝ) * I) * (√(D : ℝ) * I) := by
    rw [mul_mul_mul_comm, ← ofReal_mul, Real.mul_self_sqrt D.cast_nonneg]
    simpa [discrim, discrim_def] using congrArg (Int.cast : ℤ → ℂ) hD
  rw [sq, quadratic_eq_zero_iff (mod_cast ha.ne') hd, ← coe_root, UpperHalfPlane.ext_iff,
    or_iff_left fun h ↦ z.coe_im_pos.not_ge ?_]
  simp [h, div_im, div_nonpos_iff, ha.le, mul_nonneg]

/-- An integral quadratic relation $`a \tau^2 + b \tau + c = 0` satisfied by $`\tau \in \mathbb{H}`
with $`a \ne 0` has strictly negative discriminant $`b^2 - 4 a c < 0`. -/
theorem discrim_neg_of_quadratic_upperHalfPlane {τ : ℍ} {a b c : ℤ} (ha : a ≠ 0)
    (hrel : (a : ℂ) * (τ : ℂ) ^ 2 + b * (τ : ℂ) + c = 0) :
    (⟨a, b, c⟩ : BinaryQuadraticForm ℤ).discrim < 0 := by
  have him := congrArg Complex.im hrel; have hre := congrArg Complex.re hrel
  simp only [sq, add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, coe_re, coe_im,
    add_re, mul_re, sub_zero, zero_im, zero_re] at him hre
  have h2ax : 2 * (a : ℝ) * τ.re + b = 0 :=
    (mul_eq_zero.mp (by linear_combination him : (2 * (a : ℝ) * τ.re + b) * τ.im = 0)).resolve_right
      τ.im_ne_zero
  have hdiscR : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) = -(4 * (a : ℝ) ^ 2 * τ.im ^ 2) := by
    push_cast; linear_combination (2 * (a : ℝ) * τ.re + b) * h2ax - 4 * (a : ℝ) * hre
  have : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [discrim_def, discrim]
  exact_mod_cast hdiscR.trans_lt (neg_lt_zero.mpr (by positivity))

/-- The root map is $`\operatorname{SL}(2, \mathbb{Z})`-equivariant:
{lean}`root (γ • f) = γ • root f`, with the action $`\gamma \cdot f = f \circ \gamma^{-1}` on forms
and the Möbius action on $`\mathbb{H}`. -/
@[simp]
theorem root_smul (γ : SL(2, ℤ)) (f : posDef D) : root (γ • f) = γ • root f := by
  have hden : (γ 1 0 : ℂ) * root f + γ 1 1 ≠ 0 := denom_ne_zero γ (root f)
  rw [eq_comm, eq_root_iff]
  push_cast [coe_specialLinearGroup_apply, smul_a, smul_b, smul_c, eq_intCast]
  -- `(γ • f)(γ • τ, 1) (r τ + s)² = (det γ)² f(τ, 1)` for `γ = !![p, q; r, s]` and `τ = root f`
  grind [(eq_root_iff f _).1 rfl]

/-- For fixed {lean}`D`, a positive definite form is determined by its root. -/
theorem root_injective : Function.Injective (root (D := D)) := by
  rintro ⟨⟨a, b, c⟩, hf⟩ ⟨⟨a', b', c'⟩, hg⟩ h
  obtain ⟨hdf, ha : 0 < a⟩ := mem_posDef.1 hf
  obtain ⟨hdg, -⟩ := mem_posDef.1 hg
  -- the imaginary part `√D / (2 a)` of the root gives `a`
  obtain rfl : a = a' := by simpa [div_eq_mul_inv, NeZero.ne] using congrArg UpperHalfPlane.im h
  -- the real part `-b / (2 a)` then gives `b`
  obtain rfl : b = b' := by simpa [ha.ne'] using congrArg UpperHalfPlane.re h
  -- and the discriminant `b² - 4 a c = -D` gives `c`
  obtain rfl : c = c' := by simpa [discrim_def, discrim, ha.ne'] using hdf.trans hdg.symm
  rfl

/-- The squared absolute value of the root of $`a x^2 + b x y + c y^2` is $`c / a`. -/
@[simp]
theorem normSq_root (f : posDef D) : Complex.normSq (root f) = f.val.c / f.val.a := by
  obtain ⟨hdf, hfa⟩ := mem_posDef.1 f.property
  have hD : (f.val.b : ℝ) ^ 2 - 4 * f.val.a * f.val.c = -D := mod_cast hdf
  rw [Complex.normSq_apply, coe_re, coe_im, re_root, im_root]
  field_simp
  linear_combination hD + Real.sq_sqrt D.cast_nonneg

/-- The product
$`\operatorname{conj}(\operatorname{denom}(\gamma, \operatorname{root}(f))) \cdot \operatorname{denom}(\gamma, \operatorname{root}(f))`
equals the ratio {lean}`((γ • f).val.a : ℂ) / (f.val.a : ℂ)` of leading coefficients. -/
theorem conj_denom_mul_denom_root (f : posDef D) (γ : SL(2, ℤ)) :
    conj (denom γ (root f)) * denom γ (root f) = ((γ • f).val.a : ℂ) / (f.val.a : ℂ) := by
  have hfa : (f.val.a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mem_posDef.mp f.property).2.ne'
  have hgfa : ((γ • f).val.a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mem_posDef.mp (γ • f).property).2.ne'
  have hsqrt : √(D : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos D))).ne'
  have hden : Complex.normSq (denom γ (root f)) ≠ 0 :=
    (Complex.normSq_pos.mpr (denom_ne_zero γ (root f))).ne'
  have him := congrArg UpperHalfPlane.im (root_smul γ f)
  rw [im_root, _root_.ModularGroup.im_smul_eq_div_normSq, im_root] at him
  have hnorm : Complex.normSq (denom γ (root f)) = ((γ • f).val.a : ℝ) / (f.val.a : ℝ) := by
    field_simp at him ⊢; linarith
  rw [mul_comm, Complex.mul_conj, hnorm]; push_cast; rfl

/-- The stabiliser of the root of {lean}`f` in $`\operatorname{SL}(2, \mathbb{Z})` is the stabiliser
of {lean}`f`. -/
@[simp]
theorem stabilizer_root (f : posDef D) :
    MulAction.stabilizer SL(2, ℤ) (root f) = MulAction.stabilizer SL(2, ℤ) f := by
  ext γ
  simp only [MulAction.mem_stabilizer_iff, ← root_smul, root_injective.eq_iff]

/-- The root of the reflected form $`a x^2 - b x y + c y^2` is the reflection
$`J \cdot \tau = -\operatorname{conj}(\tau)` of the root $`\tau` of $`a x^2 + b x y + c y^2`. -/
theorem root_of_eq_reflected {f g : posDef D} (hg : g.val = f.val.reflected) :
    root g = J • root f := by
  refine UpperHalfPlane.ext_re_im ?_ ?_
  · rw [re_root, J_smul_re, re_root, hg, reflected_a, reflected_b]
    push_cast
    ring
  · rw [im_root, J_smul_im, im_root, hg, reflected_a]

/-- Positive definite forms related by scalar multiplication have the same root in the upper
half-plane. -/
theorem root_of_eq_smul {D' : ℕ} [NeZero D'] {f : posDef D} {g : posDef D'} {k : ℤ}
    (hf : f.val = k • g.val) : root f = root g := by
  have hfa : 0 < f.val.a := (mem_posDef.mp f.property).2
  have hk0 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr fun hk ↦ by simp [hf, hk] at hfa
  refine (eq_root_iff g (root f)).mpr ?_
  have hrel := (eq_root_iff f (root f)).mp rfl
  simp only [hf, smul_a', smul_b', smul_c', smul_eq_mul, Int.cast_mul] at hrel
  exact (mul_eq_zero.mp (by linear_combination hrel :
    (k : ℂ) * ((g.val.a : ℂ) * (root f : ℂ) ^ 2 + g.val.b *
        (root f : ℂ) + g.val.c) = 0)).resolve_left
    hk0

/-- A positive definite form and its primitive part have the same root in the upper half-plane. -/
theorem root_eq_root_of_eq_primPart {D' : ℕ} [NeZero D'] {f : posDef D} {g : posDef D'}
    (hg : g.val = f.val.primPart) : root g = root f :=
  (root_of_eq_smul (k := f.val.content)
    (by rw [hg, natCast_zsmul, f.val.content_smul_primPart])).symm

end BinaryQuadraticForm

end TauCeti
