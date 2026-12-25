/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAlgGeom.Basic
public import Mathlib.Algebra.Group.End
import scripts.DocRoles

set_option doc.verso true

/-!
# Twists of a free $`G`-group by the powers of an element

Let {forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A` be an element of the free $`G`-group
$`G[X] = G * F(X)` and attach to every variable $`v` a pair of integers $`(l, r)`. The substitution
$`v \mapsto A^l \cdot v \cdot A^r` is a $`G`-endomorphism $`\operatorname{twistHom}(A, e)` of
$`G[X]`; evaluating its image of a word at a point $`u` is evaluating the word at the point
$`v \mapsto A(u)^l \cdot u(v) \cdot A(u)^r`
({forward (full := TauCeti.GroupAlgGeom.eval_twistHom)}`eval_twistHom`). When the substitution for
{forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A` fixes
{forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A`, so do the substitutions for the natural
powers of {forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A`
({forward (full := TauCeti.GroupAlgGeom.twistHom_pow_self)}`twistHom_pow_self`), and they fix every
element that the substitution for {forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A` fixes
({forward (full := TauCeti.GroupAlgGeom.twistHom_pow_apply_eq_self_of_apply_eq_self)}`twistHom_pow_apply_eq_self_of_apply_eq_self`).
When the substitutions for {forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A` and for $`A^{-1}`
fix {forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A`, so do the substitutions for all the
powers $`A^k` ({forward (full := TauCeti.GroupAlgGeom.twistHom_zpow_self)}`twistHom_zpow_self`), and
they fix every element that the substitution for
{forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A` fixes
({forward (full := TauCeti.GroupAlgGeom.twistHom_zpow_apply_eq_self_of_apply_eq_self)}`twistHom_zpow_apply_eq_self_of_apply_eq_self`).
These form a one-parameter group of $`G`-automorphisms of $`G[X]`: the automorphism
$`\operatorname{twist}(A, e, h_1, h_2)` for {forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A`
itself has $`k`-th power the substitution for $`A^k`
({forward (full := TauCeti.GroupAlgGeom.twist_pow_apply)}`twist_pow_apply`,
{forward (full := TauCeti.GroupAlgGeom.twist_zpow_apply)}`twist_zpow_apply`), and its inverse is the
substitution for $`A^{-1}`
({forward (full := TauCeti.GroupAlgGeom.twist_symm_apply)}`twist_symm_apply`).

The Nielsen-type automorphisms used to parametrise the solutions of quadratic equations are of this
form: a block of variables is multiplied on the left or on the right, or conjugated, by a word
{forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A` that the substitution fixes. See \[IFT\],
§7.1, Lemma 41, where the powers of such automorphisms are computed.

## Main definitions

* {forward}`TauCeti.GroupAlgGeom.twistHom` of $`A` and $`e`: the $`G`-endomorphism
  $`v \mapsto A^{l} \cdot v \cdot A^{r}` with $`(l, r) = e(v)`.
* {forward_lean}`TauCeti.GroupAlgGeom.twist A e h₁ h₂`: the same substitution as an automorphism
  of $`G[X]`, when the substitutions for
  {forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A` and for $`A^{-1}` fix
  {forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A`.
* {forward_lean}`TauCeti.GroupAlgGeom.blockExp f e`: the exponents that are $`e(a)` at the variable
  $`f(a)` of an injective family $`f` and zero at the other variables, used to twist a block of
  variables.
* {forward}`TauCeti.GroupAlgGeom.TwistData`: a word
  {forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A` with exponents
  {forward (full := TauCeti.GroupAlgGeom.TwistData.e)}`e` such that the substitutions for
  {forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A` and for $`A^{-1}` fix
  {forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A`, and its automorphism
  {forward}`TauCeti.GroupAlgGeom.TwistData.toMulAut`. The automorphism forgets the word, which
  lifting a point along the twist needs.

## References

* \[IFT\] O. Kharlampovich, A. Myasnikov, _Implicit function theorem over free groups_, J. Algebra
  290 (2005), §7.1.
-/

public section

open Monoid.Coprod

namespace TauCeti.GroupAlgGeom

/-! ### Exponents supported on a family of variables -/

section BlockExp

variable {X : Type*} {ι : Sort*} {f : ι → X} {e : ι → ℤ × ℤ}

/-- The exponents on {lean}`X` that are $`e(a)` at the variable $`f(a)` of an injective family
{lean}`f` ({forward}`blockExp_apply`) and zero at the variables outside the family
({forward}`blockExp_eq_zero`). -/
noncomputable def blockExp (f : ι → X) (e : ι → ℤ × ℤ) : X → ℤ × ℤ :=
  Function.extend f e 0

theorem blockExp_def (f : ι → X) (e : ι → ℤ × ℤ) : blockExp f e = Function.extend f e 0 := (rfl)

theorem blockExp_apply (hf : f.Injective) (a : ι) : blockExp f e (f a) = e a :=
  hf.extend_apply _ _ a

theorem blockExp_eq_zero {v : X} (h : ∀ a, f a = v → e a = 0) : blockExp f e v = 0 := by
  classical
  rw [blockExp_def, Function.extend_def]
  split_ifs with hv
  · exact h _ (Classical.choose_spec hv)
  · rfl

end BlockExp

/-! ### Twists -/

variable {G X : Type*} [Group G] {A B C : GX G X} {e : X → ℤ × ℤ}

/-- The {lean}`G`-endomorphism of $`G[X]` substituting $`A^l \cdot v \cdot A^r` for every variable
$`v`, where $`(l, r) = e(v)`. -/
def twistHom (A : GX G X) (e : X → ℤ × ℤ) : GX G X →* GX G X :=
  eval inl fun v => A ^ (e v).1 * inr (FreeGroup.of v) * A ^ (e v).2

theorem twistHom_def (A : GX G X) (e : X → ℤ × ℤ) :
    twistHom A e = eval inl fun v => A ^ (e v).1 * inr (FreeGroup.of v) * A ^ (e v).2 := (rfl)

@[simp]
theorem twistHom_comp_inl (A : GX G X) (e : X → ℤ × ℤ) : (twistHom A e).comp inl = inl :=
  eval_comp_inl ..

@[simp]
theorem twistHom_inl (A : GX G X) (e : X → ℤ × ℤ) (g : G) : twistHom A e (inl g) = inl g := by
  simp [twistHom]

@[simp]
theorem twistHom_inr_of (A : GX G X) (e : X → ℤ × ℤ) (v : X) :
    twistHom A e (inr (FreeGroup.of v)) = A ^ (e v).1 * inr (FreeGroup.of v) * A ^ (e v).2 := by
  simp [twistHom]

/-- The twist by the identity element is the identity. -/
@[simp]
theorem twistHom_one (e : X → ℤ × ℤ) : twistHom (1 : GX G X) e = MonoidHom.id _ := by
  simp [twistHom]

/-- Twists by commuting elements compose to the twist by their product, when the outer twist
fixes the element of the inner one. -/
theorem twistHom_comp (hC : twistHom B e C = C) (hBC : Commute B C) :
    (twistHom B e).comp (twistHom C e) = twistHom (B * C) e := by
  refine hom_ext (by ext; simp) (FreeGroup.ext_hom _ _ fun v => ?_)
  simp only [MonoidHom.comp_apply, twistHom_inr_of, map_mul, map_zpow, hC, hBC.mul_zpow]
  rw [(hBC.zpow_zpow _ _).eq]
  simp only [mul_assoc]

/-- If the substitution for {lean}`A` fixes {lean}`A` and {lean}`w`, then the substitution for every
natural power of {lean}`A` fixes {lean}`w`. -/
theorem twistHom_pow_apply_eq_self_of_apply_eq_self (h₁ : twistHom A e A = A)
    {w : GX G X} (hw : twistHom A e w = w) (n : ℕ) : twistHom (A ^ n) e w = w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← twistHom_comp (by rw [map_pow, h₁]) (Commute.self_pow A n),
      MonoidHom.comp_apply, ih, hw]

/-- If the substitution for {lean}`A` fixes {lean}`A`, then so does the substitution for every
natural power of {lean}`A`. -/
theorem twistHom_pow_self (h₁ : twistHom A e A = A) (n : ℕ) : twistHom (A ^ n) e A = A :=
  twistHom_pow_apply_eq_self_of_apply_eq_self h₁ h₁ n

/-- If the substitution for {lean}`A` fixes {lean}`A`, then the substitutions for two natural powers
of {lean}`A` compose to the substitution for the product. -/
theorem twistHom_pow_comp (h₁ : twistHom A e A = A) (j k : ℕ) :
    (twistHom (A ^ j) e).comp (twistHom (A ^ k) e) = twistHom (A ^ (j + k)) e := by
  rw [pow_add]
  exact twistHom_comp (by rw [map_pow, twistHom_pow_self h₁ j]) ((Commute.refl A).pow_pow j k)

/-- If the substitutions for {lean}`A` and for $`A^{-1}` fix {lean}`A` and the substitution for
{lean}`A` fixes {lean}`w`, then the substitution for every integer power of {lean}`A` fixes
{lean}`w`. -/
theorem twistHom_zpow_apply_eq_self_of_apply_eq_self (h₁ : twistHom A e A = A)
    (h₂ : twistHom A⁻¹ e A = A) {w : GX G X} (hw : twistHom A e w = w) (k : ℤ) :
    twistHom (A ^ k) e w = w := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, twistHom_pow_apply_eq_self_of_apply_eq_self h₁ hw]
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    refine twistHom_pow_apply_eq_self_of_apply_eq_self (by rw [map_inv, h₂]) ?_ n
    -- The substitution for `A⁻¹` undoes the substitution for `A`, which fixes `w`.
    nth_rw 1 [← hw]
    rw [← MonoidHom.comp_apply, twistHom_comp h₂ (Commute.refl A).inv_left, inv_mul_cancel,
      twistHom_one, MonoidHom.id_apply]

/-- If the substitutions for {lean}`A` and for $`A^{-1}` fix {lean}`A`, then so does the
substitution for every integer power of {lean}`A`. -/
theorem twistHom_zpow_self (h₁ : twistHom A e A = A) (h₂ : twistHom A⁻¹ e A = A) (k : ℤ) :
    twistHom (A ^ k) e A = A :=
  twistHom_zpow_apply_eq_self_of_apply_eq_self h₁ h₂ h₁ k

/-- Evaluating the image of a word under the substitution $`v \mapsto A^l \cdot v \cdot A^r` at a
point {lean}`u` is evaluating the word at the point $`v \mapsto A(u)^l \cdot u(v) \cdot A(u)^r`. -/
@[simp]
theorem eval_twistHom {H : Type*} [Group H] (ι : G →* H) (u : X → H) (A : GX G X)
    (e : X → ℤ × ℤ) (w : GX G X) :
    eval ι u (twistHom A e w) =
      eval ι (fun v => eval ι u A ^ (e v).1 * u v * eval ι u A ^ (e v).2) w := by
  rw [twistHom_def, ← MonoidHom.comp_apply, MonoidHom.comp_eval, eval_comp_inl]
  simp [Function.comp_def]

/-- The automorphism of $`G[X]` substituting $`A^l \cdot v \cdot A^r` for every variable $`v`, where
$`(l, r) = e(v)`, when the substitutions for {lean}`A` and for $`A^{-1}` fix {lean}`A`. Its inverse
is the substitution for $`A^{-1}`. -/
def twist (A : GX G X) (e : X → ℤ × ℤ) (h₁ : twistHom A e A = A) (h₂ : twistHom A⁻¹ e A = A) :
    MulAut (GX G X) :=
  MonoidHom.toMulEquiv (twistHom A e) (twistHom A⁻¹ e)
    (by simpa using twistHom_comp h₂ (Commute.refl A).inv_left)
    (by simpa using twistHom_comp (C := A⁻¹) (by rw [map_inv, h₁]) (Commute.refl A).inv_right)

section Twist

variable (h₁ : twistHom A e A = A) (h₂ : twistHom A⁻¹ e A = A)
include h₁ h₂

@[simp]
theorem twist_apply (w : GX G X) : twist A e h₁ h₂ w = twistHom A e w := (rfl)

/-- The inverse of the twist by {lean}`A` is the substitution for $`A^{-1}`. -/
@[simp]
theorem twist_symm_apply (w : GX G X) : (twist A e h₁ h₂).symm w = twistHom A⁻¹ e w := (rfl)

/-- The twist fixes the element it twists by. -/
theorem twist_self : twist A e h₁ h₂ A = A := h₁

/-- The substitutions for two integer powers of {lean}`A` compose to the substitution for the
product, when the substitutions for {lean}`A` and for $`A^{-1}` fix {lean}`A`. -/
theorem twistHom_zpow_comp (j k : ℤ) :
    (twistHom (A ^ j) e).comp (twistHom (A ^ k) e) = twistHom (A ^ (j + k)) e := by
  rw [zpow_add]
  exact twistHom_comp (by rw [map_zpow, twistHom_zpow_self h₁ h₂ j])
    ((Commute.refl A).zpow_zpow j k)

/-- The {lean}`n`-th power of the twist by {lean}`A` is the substitution
$`v \mapsto (A^n)^l \cdot v \cdot (A^n)^r`, for every natural number {lean}`n`. -/
@[simp]
theorem twist_pow_apply (n : ℕ) (w : GX G X) :
    (twist A e h₁ h₂ ^ n) w = twistHom (A ^ n) e w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, twist_apply, pow_succ',
      ← twistHom_comp (by rw [map_pow, h₁]) ((Commute.refl A).pow_right n), MonoidHom.comp_apply]

/-- The {lean}`k`-th power of the twist by {lean}`A` is the substitution
$`v \mapsto (A^k)^l \cdot v \cdot (A^k)^r`, for every integer {lean}`k`. -/
@[simp]
theorem twist_zpow_apply (k : ℤ) (w : GX G X) :
    (twist A e h₁ h₂ ^ k) w = twistHom (A ^ k) e w := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simp
  · rw [zpow_neg, zpow_natCast, MulAut.inv_apply, eq_comm, MulEquiv.eq_symm_apply,
      twist_pow_apply, ← zpow_natCast, ← MonoidHom.comp_apply, twistHom_zpow_comp h₁ h₂,
      add_neg_cancel, zpow_zero, twistHom_one, MonoidHom.id_apply]

end Twist

/-! ### Twist data -/

/-- A twist datum of $`G[X]`: a word {forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A` and
pairs of integers $`e(v) = (l, r)` such that the substitutions $`v \mapsto A^l \cdot v \cdot A^r`
and $`v \mapsto {A^{-1}}^l \cdot v \cdot {A^{-1}}^r` fix
{forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A`. It determines the automorphism
$`\operatorname{twist}(A, e, \_, \_)` of $`G[X]` ({forward}`TwistData.toMulAut`) and records the
word {forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A`, which the automorphism alone does not
determine: lifting a point along the twist (\[IFT\], §7.2, (85)) extends the centralizer of the
value of {forward (full := TauCeti.GroupAlgGeom.TwistData.A)}`A`. -/
@[ext]
structure TwistData (G X : Type*) [Group G] where
  /-- The word by which the variables are multiplied. -/
  A : GX G X
  /-- The exponents $`(l, r)` of the left and the right factor at each variable. -/
  e : X → ℤ × ℤ
  /-- The substitution for {name (full := TauCeti.GroupAlgGeom.TwistData.A)}`A` fixes
  {name (full := TauCeti.GroupAlgGeom.TwistData.A)}`A`. -/
  twistHom_self : twistHom A e A = A
  /-- The substitution for $`A^{-1}` fixes {name (full := TauCeti.GroupAlgGeom.TwistData.A)}`A`. -/
  twistHom_inv_self : twistHom A⁻¹ e A = A

namespace TwistData

/-- The automorphism $`v \mapsto A^l \cdot v \cdot A^r` of $`G[X]` given by a twist datum. -/
def toMulAut (d : TwistData G X) : MulAut (GX G X) :=
  twist d.A d.e d.twistHom_self d.twistHom_inv_self

@[simp]
theorem toMulAut_apply (d : TwistData G X) (w : GX G X) : d.toMulAut w = twistHom d.A d.e w := (rfl)

/-- The inverse of the automorphism of a twist datum is the substitution for $`A^{-1}`. -/
@[simp]
theorem toMulAut_symm_apply (d : TwistData G X) (w : GX G X) :
    d.toMulAut.symm w = twistHom d.A⁻¹ d.e w := (rfl)

/-- The {lean}`n`-th power of the automorphism of a twist datum is the substitution for $`A^n`. -/
@[simp]
theorem toMulAut_pow_apply (d : TwistData G X) (n : ℕ) (w : GX G X) :
    (d.toMulAut ^ n) w = twistHom (d.A ^ n) d.e w :=
  twist_pow_apply d.twistHom_self d.twistHom_inv_self n w

/-- The {lean}`k`-th power of the automorphism of a twist datum is the substitution for $`A^k`, for
every integer {lean}`k`. -/
@[simp]
theorem toMulAut_zpow_apply (d : TwistData G X) (k : ℤ) (w : GX G X) :
    (d.toMulAut ^ k) w = twistHom (d.A ^ k) d.e w :=
  twist_zpow_apply d.twistHom_self d.twistHom_inv_self k w

end TwistData

end TauCeti.GroupAlgGeom
