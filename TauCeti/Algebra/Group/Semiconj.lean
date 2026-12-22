/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.IsApply
public import Mathlib.Algebra.Group.Semiconj.Defs
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Semiconjugation lemmas

If $`F \cdot T^q = T \cdot F` in a monoid (so $`F` conjugates $`T^q` to $`T` when $`F` is
invertible), then iterating gives $`F^k \cdot T^{q^k} = T \cdot F^k`. In a group with
$`F = \varphi^{-1}` this is the familiar consequence $`\varphi^k \tau \varphi^{-k} = \tau^{q^k}` of
the relation $`\varphi \tau \varphi^{-1} = \tau^q` between a Frobenius element and a tame inertia
generator.

For endomorphism-like maps whose multiplication is composition ({name}`IsMulApplyEqComp`), a
semiconjugation $`g \cdot A = B \cdot g` acts pointwise as $`g(A(v)) = B(g(v))`
({forward}`SemiconjBy.apply_apply`, with the {name}`Commute` specialization
{forward}`Commute.apply_apply`). When the maps also preserve $`0` ({name}`ZeroHomClass`), $`g` maps
the kernel of $`A` into the kernel of $`B` ({forward}`SemiconjBy.apply_eq_zero`).

## Main results

* {forward}`SemiconjBy.pow_left_pow_pow`: if $`F` semiconjugates $`T^q` to $`T`, then $`F^k`
  semiconjugates $`T^{q^k}` to $`T`.
* {forward}`MonoidHom.semiconjBy_map_inv_of_map_conj_eq_pow`: if
  $`u(\varphi \tau \varphi^{-1}) = u(\tau)^q` for a monoid hom $`u` out of a group, then
  $`u \varphi^{-1}` semiconjugates $`u \tau^q` to $`u \tau`.
* {forward}`SemiconjBy.apply_apply`, {forward}`Commute.apply_apply`: pointwise form
  $`g(A(v)) = B(g(v))` (resp. $`f(g(v)) = g(f(v))`) of a semiconjugation or commutation of
  endomorphism-like maps.
* {forward}`SemiconjBy.apply_eq_zero`: if $`g \cdot A = B \cdot g` and $`A(v) = 0`, then
  $`B(g(v)) = 0`.
-/

public section

/-- *Iterated semiconjugation onto a power.* If $`F \cdot T^q = T \cdot F`, then
$`F^k \cdot T^{q^k} = T \cdot F^k` for every {lean}`k`. -/
theorem SemiconjBy.pow_left_pow_pow {M : Type*} [Monoid M] {T F : M} {q : ℕ}
    (h : SemiconjBy F (T ^ q) T) (k : ℕ) : SemiconjBy (F ^ k) (T ^ q ^ k) T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' F, Nat.pow_succ, pow_mul]
    exact h.mul_left (ih.pow_right q)

/-- If a monoid hom {lean}`u` out of a group satisfies $`u(\varphi \tau \varphi^{-1}) = u(\tau)^q`,
then {lean}`u φ⁻¹` semiconjugates {lean}`u τ ^ q` to {lean}`u τ`, that is
{lean}`u φ⁻¹ * u τ ^ q = u τ * u φ⁻¹`. Combined with {name}`SemiconjBy.pow_left_pow_pow` this gives
$`u(\varphi^{-k}) \cdot u(\tau)^{q^k} = u(\tau) \cdot u(\varphi^{-k})`. -/
theorem MonoidHom.semiconjBy_map_inv_of_map_conj_eq_pow {G M : Type*} [Group G] [Monoid M]
    {u : G →* M} {τ φ : G} {q : ℕ} (h : u (φ * τ * φ⁻¹) = u τ ^ q) :
    SemiconjBy (u φ⁻¹) (u τ ^ q) (u τ) := by
  rw [SemiconjBy, ← h, ← map_mul, ← map_mul]
  congr 1
  group

/-- If $`g \cdot A = B \cdot g` for endomorphism-like maps, then {lean}`g (A v) = B (g v)`. -/
theorem SemiconjBy.apply_apply {F M : Type*} [Mul F] [FunLike F M M] [IsMulApplyEqComp F]
    {g A B : F} (h : SemiconjBy g A B) (v : M) : g (A v) = B (g v) := by
  rw [← mul_apply_eq_comp, h.eq, mul_apply_eq_comp]

/-- If $`f \cdot g = g \cdot f` for endomorphism-like maps, then {lean}`f (g v) = g (f v)`.

This specializes {name}`SemiconjBy.apply_apply` to {name}`Commute` so dot notation
{lean}`h.apply_apply` is available on {lean}`h : Commute f g`. -/
theorem Commute.apply_apply {F M : Type*} [Mul F] [FunLike F M M] [IsMulApplyEqComp F]
    {f g : F} (h : Commute f g) (v : M) : f (g v) = g (f v) :=
  SemiconjBy.apply_apply h v

/-- If $`g \cdot A = B \cdot g` for endomorphism-like maps preserving $`0` and {lean}`A v = 0`, then
{lean}`B (g v) = 0`. -/
theorem SemiconjBy.apply_eq_zero {F M : Type*} [Mul F] [Zero M] [FunLike F M M]
    [IsMulApplyEqComp F] [ZeroHomClass F M M] {g A B : F} (h : SemiconjBy g A B) {v : M}
    (hv : A v = 0) : B (g v) = 0 := by
  rw [← h.apply_apply, hv, map_zero]
