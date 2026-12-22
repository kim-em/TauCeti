/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.NoncommRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Commutation with homotopy projectors, $`1 - a \cdot u` and finite sums

An element of a ring commuting with $`u` also commutes with $`1 - a \cdot u`, for any scalar $`a`
acting compatibly with the multiplication. For an operator $`u`, $`1 - a \cdot u` is the operator
whose generalised kernel at a zero $`a` of the Fredholm determinant of $`u` carries the Riesz
projector. Likewise an element commuting with $`u` commutes with $`1 - u^n`; in particular $`u`
commutes with $`1 - u^n`, the operator whose kernel consists of the points of period $`n` of $`u`.

Each member of a pairwise commuting finite family commutes with the family's sum, so it preserves
the eigenvalue equations of that sum.

The product of two elements which anticommute with $`b` commutes with $`b`. If $`F \cdot F = 1`, the
commutator $`F \cdot X - X \cdot F` anticommutes with $`F`; an element $`\gamma` anticommuting with
$`F` turns the anticommutator $`F \cdot X + X \cdot F` into minus the commutator of $`F` with
$`\gamma \cdot X`; and if $`\eta` anticommutes with $`F`, the anticommutator of $`X \cdot \eta` with
$`F` is $`(F \cdot X - X \cdot F) \cdot \eta`. These are the algebraic steps behind the commutator
identities of the conditional trace of a Fredholm module.

Powers of an element against an inhomogeneous recurrence: in a semiring, not necessarily
commutative, let $`C` commute with $`u` and let $`W_k` satisfy $`C W_0 = d_0` and
$`C W_{k+1} = d_{k+1} + u W_k` for $`k < h`. If $`d_j = 0` for $`j < h`, then
$`C^{h + 1} W_h = C^h d_h`. For $`C = 1 - a \cdot u`, $`W_k` the values at $`a` of the Hasse
derivatives of the Fredholm resolvent of $`u` and $`d_k` the corresponding scalar multiples of $`1`,
this is the identity behind the Riesz projector at a good zero $`a` of order $`h` of the Fredholm
determinant: one where the order-$`h` Hasse derivative of the determinant at $`a` is moreover a
unit, so that $`C^h d_h` can be normalised to $`C^h`.

If $`a` commutes with $`b` and $`a \cdot b = 0`, the cross terms of $`(a + b)^m` vanish, so
$`(a + b)^m = a^m + b^m` for $`m \ne 0`.

A square-zero differential commutes with any element $`e` satisfying a homotopy identity
$`d \cdot h + h \cdot d = 1 - e`.

Ring elements $`r` and $`s` with $`r + s = 1` commute, since $`s = 1 - r`. Scalar multiples
$`g i \cdot 1` of the identity commute pairwise, as for the scalar operators of a Koszul complex.

## Main results

* {forward}`TauCeti.commute_of_add_eq_one`: elements $`r` and $`s` with $`r + s = 1` commute.
* {forward}`TauCeti.pairwise_commute_smul_one`: scalar multiples $`g i \cdot 1` of the identity
  commute pairwise.
* {forward}`Commute.of_smul_left` cancels a scalar acting injectively and compatibly with
  multiplication.
* {forward}`Commute.one_sub_smul_left`, {forward}`Commute.one_sub_smul_right`: commutation with
  $`1 - a \cdot u`.
* {forward}`Commute.one_sub_pow_left`, {forward}`Commute.one_sub_pow_right`: commutation with
  $`1 - u^n`.
* {forward}`Commute.pow_succ_mul_eq_pow_mul_of_mul_eq`: $`C^{h + 1} W_h = C^h d_h` when $`C`
  commutes with $`u` and $`W_k` satisfies the inhomogeneous recurrence $`C W_0 = d_0`,
  $`C W_{k+1} = d_{k+1} + u W_k` for $`k < h`, with $`d_j = 0` for $`j < h`.
* {forward}`Commute.add_pow_eq_pow_add_pow_of_mul_eq_zero`: $`(a + b)^m = a^m + b^m` for $`m \ne 0`
  when $`a` commutes with $`b` and $`a \cdot b = 0`.
* {forward}`TauCeti.commute_of_sq_zero_of_homotopy`: commutation of a square-zero differential with
  its homotopy projector.
* {forward}`TauCeti.commute_mul_of_mul_eq_neg_mul`: a product of two elements anticommuting with
  $`b` commutes with $`b`.
* {forward}`TauCeti.mul_mul_sub_mul_eq_neg_of_mul_self_eq_one`: if $`F \cdot F = 1`, the commutator
  $`F \cdot X - X \cdot F` anticommutes with $`F`.
* {forward}`TauCeti.mul_mul_add_mul_eq_neg_of_mul_eq_neg_mul`: if $`\gamma` anticommutes with $`F`,
  then
  $`\gamma \cdot (F \cdot X + X \cdot F) = -(F \cdot (\gamma \cdot X) - \gamma \cdot X \cdot F)`.
* {forward}`TauCeti.mul_mul_add_mul_mul_eq_of_mul_eq_neg_mul`: if $`\eta` anticommutes with $`F`,
  then $`F \cdot (X \cdot \eta) + X \cdot \eta \cdot F = (F \cdot X - X \cdot F) \cdot \eta`.
* {forward}`Finset.sum_smul_smul_eq_smul_smul`: if the sum of a pairwise commuting family scales
  $`x` by $`\mu`, it scales $`p a \cdot x` by $`\mu` for each member $`p a`. The vector
  $`p a \cdot x` may be zero.
-/

public section

namespace Commute

/-- Cancelling an injective scalar action preserves commutation. -/
theorem of_smul_left {R A : Type*} [Mul A] [SMul R A] [IsScalarTower R A A]
    [SMulCommClass R A A] {r t : A} {c : R} (h : Commute (c • r) t)
    (hc : IsSMulRegular A c) : Commute r t :=
  hc ((smul_mul_assoc c r t).symm.trans (h.eq.trans (mul_smul_comm c t r)))

section OneSubSmul

variable {R A : Type*} [Ring A] [SMul R A] [IsScalarTower R A A] [SMulCommClass R A A] {u x : A}

/-- An element commuting with {lean}`u` commutes with $`1 - a \cdot u`, on the left. -/
theorem one_sub_smul_left (h : Commute u x) (a : R) : Commute (1 - a • u) x :=
  (Commute.one_left x).sub_left (h.smul_left a)

/-- An element commuting with {lean}`u` commutes with $`1 - a \cdot u`, on the right. -/
theorem one_sub_smul_right (h : Commute x u) (a : R) : Commute x (1 - a • u) :=
  (h.symm.one_sub_smul_left a).symm

end OneSubSmul

section OneSubPow

variable {A : Type*} [Ring A] {u x : A}

/-- An element commuting with {lean}`u` commutes with $`1 - u^n`, on the left. -/
theorem one_sub_pow_left (h : Commute u x) (n : ℕ) : Commute (1 - u ^ n) x :=
  (Commute.one_left x).sub_left (h.pow_left n)

/-- An element commuting with {lean}`u` commutes with $`1 - u^n`, on the right. -/
theorem one_sub_pow_right (h : Commute x u) (n : ℕ) : Commute x (1 - u ^ n) :=
  (h.symm.one_sub_pow_left n).symm

end OneSubPow

/-- Let {lean}`C` commute with {lean}`u`, and let $`W_k` satisfy $`C W_0 = d_0` and
$`C W_{k+1} = d_{k+1} + u W_k` for $`k < h`. If $`d_j = 0` for $`j < h`, then
$`C^{h + 1} W_h = C^h d_h`. -/
theorem pow_succ_mul_eq_pow_mul_of_mul_eq {A : Type*} [Semiring A] {C u : A} {W d : ℕ → A}
    (hu : Commute u C) (h0 : C * W 0 = d 0) {h : ℕ}
    (hsucc : ∀ k < h, C * W (k + 1) = d (k + 1) + u * W k) (hd : ∀ j < h, d j = 0) :
    C ^ (h + 1) * W h = C ^ h * d h := by
  induction h with
  | zero => simpa using h0
  | succ h ih =>
    -- `C ^ (h + 1) W_h = 0` by induction, and `u` commutes past `C ^ (h + 1)`
    have hz : C ^ (h + 1) * W h = 0 := by
      rw [ih (fun k hk ↦ hsucc k (by omega)) fun j hj ↦ hd j (by omega), hd h (by omega),
        mul_zero]
    calc C ^ (h + 1 + 1) * W (h + 1) = C ^ (h + 1) * (d (h + 1) + u * W h) := by
          rw [pow_succ, mul_assoc, hsucc h (by omega)]
      _ = C ^ (h + 1) * d (h + 1) + u * (C ^ (h + 1) * W h) := by
          rw [mul_add, (hu.pow_right (h + 1)).symm.left_comm]
      _ = C ^ (h + 1) * d (h + 1) := by rw [hz, mul_zero, add_zero]

/-- If {lean}`a` commutes with {lean}`b` and $`a \cdot b = 0`, then the cross terms of $`(a + b)^m`
vanish: $`(a + b)^m = a^m + b^m` for $`m \ne 0`. -/
theorem add_pow_eq_pow_add_pow_of_mul_eq_zero {A : Type*} [Semiring A] {a b : A}
    (hc : Commute a b) (h : a * b = 0) {m : ℕ} (hm : m ≠ 0) : (a + b) ^ m = a ^ m + b ^ m := by
  induction m with
  | zero => exact absurd rfl hm
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm'
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm'
      have ha : a ^ (k + 1) * b = 0 := by rw [pow_succ, mul_assoc, h, mul_zero]
      have hb : b ^ (k + 1) * a = 0 := by rw [pow_succ, mul_assoc, ← hc.eq, h, mul_zero]
      rw [pow_succ, ih hm', add_mul, mul_add, mul_add, ha, hb, add_zero, zero_add, ← pow_succ,
        ← pow_succ]

end Commute

namespace TauCeti

/-- Elements {lean}`r` and {lean}`s` with $`r + s = 1` commute, since $`s = 1 - r`. -/
theorem commute_of_add_eq_one {α : Type*} [NonAssocRing α] {r s : α} (h : r + s = 1) :
    Commute r s := by
  rw [eq_sub_of_add_eq' h]
  exact (Commute.one_right _).sub_right (Commute.refl _)

/-- A square-zero differential commutes with an element satisfying its contracting homotopy
identity. Thus contraction constructions can derive this compatibility rather than requiring
it separately from callers. No idempotence assumption on that element is needed. -/
theorem commute_of_sq_zero_of_homotopy {A : Type*} [Ring A] {d h e : A}
    (hd : d * d = 0) (hdh : d * h + h * d = 1 - e) : Commute d e := by
  have he : e = 1 - (d * h + h * d) := by rw [hdh, sub_sub_cancel]
  have hddh : d * (d * h) = 0 := by
    simpa only [mul_assoc, zero_mul] using congrArg (· * h) hd
  rw [commute_iff_eq, he]
  noncomm_ring [hd, hddh]

/-- If {lean}`a` and {lean}`w` both anticommute with {lean}`b`, then their product $`a \cdot w`
commutes with {lean}`b`. -/
theorem commute_mul_of_mul_eq_neg_mul {A : Type*} [Semigroup A] [HasDistribNeg A] {a w b : A}
    (ha : a * b = -(b * a)) (hw : w * b = -(b * w)) : Commute (a * w) b := by
  rw [commute_iff_eq, mul_assoc, hw, mul_neg, ← mul_assoc, ha, neg_mul, neg_neg, mul_assoc]

/-- If $`F \cdot F = 1`, the commutator $`F \cdot X - X \cdot F` anticommutes with {lean}`F`. -/
theorem mul_mul_sub_mul_eq_neg_of_mul_self_eq_one {A : Type*} [Ring A] {F : A} (hF : F * F = 1)
    (X : A) : F * (F * X - X * F) = -((F * X - X * F) * F) := by
  have h : F * (F * X - X * F) + (F * X - X * F) * F = F * F * X - X * (F * F) := by
    noncomm_ring
  rw [eq_neg_iff_add_eq_zero, h, hF, one_mul, mul_one, sub_self]

/-- If {lean}`γ` anticommutes with {lean}`F`, then {lean}`γ * (F * X + X * F)` is minus the
commutator of {lean}`F` with $`\gamma X`. -/
theorem mul_mul_add_mul_eq_neg_of_mul_eq_neg_mul {A : Type*} [Ring A] {F γ : A}
    (hγ : γ * F = -(F * γ)) (X : A) :
    γ * (F * X + X * F) = -(F * (γ * X) - γ * X * F) := by
  calc γ * (F * X + X * F) = γ * F * X + γ * X * F := by noncomm_ring
    _ = -(F * γ) * X + γ * X * F := by rw [hγ]
    _ = _ := by noncomm_ring

/-- If {lean}`η` anticommutes with {lean}`F`, the anticommutator of $`X \eta` with {lean}`F` is
$`(F X - X F) \eta`. -/
theorem mul_mul_add_mul_mul_eq_of_mul_eq_neg_mul {A : Type*} [Ring A] {F η : A}
    (hη : F * η = -(η * F)) (X : A) :
    F * (X * η) + X * η * F = (F * X - X * F) * η := by
  have h : η * F = -(F * η) := by rw [hη, neg_neg]
  calc F * (X * η) + X * η * F = F * X * η + X * (η * F) := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

/-- Multiplications by scalars commute with each other. -/
theorem pairwise_commute_smul_one {R ι A : Type*} [MulOneClass A] [SMul R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (g : ι → R) :
    Pairwise fun i j ↦ Commute (g i • (1 : A)) (g j • 1) :=
  fun _ _ _ ↦ (Commute.one_left _).smul_left _

end TauCeti

namespace Finset

/-- If the sum of a pairwise commuting family scales {lean}`x` by {lean}`μ`, it also scales
{lean}`p a • x` by {lean}`μ` for each member {lean}`p a` of the family, since {lean}`p a` commutes
with the sum. -/
theorem sum_smul_smul_eq_smul_smul {K A M ι : Type*} [Semiring A] [MulAction A M] [SMul K M]
    [SMulCommClass A K M] (s : Finset ι) (p : ι → A)
    (hcomm : (s : Set ι).Pairwise fun i j => Commute (p i) (p j)) {a : ι} (ha : a ∈ s)
    {x : M} {μ : K} (heigen : (∑ i ∈ s, p i) • x = μ • x) :
    (∑ i ∈ s, p i) • p a • x = μ • p a • x := by
  have hsumcomm : Commute (∑ i ∈ s, p i) (p a) := .sum_left _ _ _ fun i hi =>
    (eq_or_ne i a).elim (fun hia => hia ▸ .refl _) (hcomm hi ha)
  rw [smul_smul, hsumcomm.eq, mul_smul, heigen, smul_comm]

end Finset
