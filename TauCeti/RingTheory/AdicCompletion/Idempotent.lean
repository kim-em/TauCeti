/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Idempotents
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Ideal.Extended
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting idempotents in adically complete algebras

Let $`R` be a commutative ring, $`I` an ideal of $`R`, and $`S` an $`R`-algebra, possibly
noncommutative, that is $`I`-adically complete as an $`R`-module. Every element idempotent modulo
$`I \cdot S` is congruent modulo $`I \cdot S` to an idempotent of $`S`. Consequently, idempotents
lift along any ring homomorphism $`f : S \to T` whose kernel is $`I \cdot S`: every idempotent of
$`T` in the range of $`f` is the image of an idempotent of $`S`.

Mathlib lifts idempotents along a ring homomorphism whose kernel is nil
({name}`exists_isIdempotentElem_eq_of_ker_isNilpotent`), which covers a quotient by a nilpotent
ideal. The kernel $`I \cdot S` is not nil in general, for instance $`p \cdot \mathbb{Z}_p[G]` in the
group algebra of a finite group over $`\mathbb{Z}_p`, and completeness replaces nilpotence. For
commutative $`S` the statement also follows from Hensel's lemma
({name (scope := "TauCeti.RingTheory.Henselian.Idempotent")}`TauCeti.HenselianRing.exists_isIdempotentElem_sub_mem`);
the point here is that $`S` may be noncommutative, such as a matrix algebra or the endomorphism ring
of a module.

The proof is Newton's iteration for the polynomial $`X^2 - X`. If $`a = x^2 - x`, then
$`x' = x + a \cdot (1 - 2 \cdot x)` satisfies $`x'^2 - x' = a^2 \cdot (4 \cdot a - 3)`, so the
defect $`a` is squared at each step while $`x' - x` is a multiple of $`a`. Starting from any lift of
the idempotent, the iterates form an $`I`-adic Cauchy sequence, and its limit is an idempotent lift.
Every element involved is a polynomial in a single element of $`S`, so noncommutativity of $`S`
plays no role. The polynomials have no constant term, so if $`c \cdot x_0 = x_0` and
$`x_0 \cdot d = x_0` for given $`c` and $`d`, the iterates and their limit satisfy the same two
equations. For idempotent $`c` and $`d` these equations say exactly that an element lies in the
corner $`cSd`, so the lift of an element of $`cSd` can be chosen in $`cSd`.

## Main results

* {forward}`IsHausdorff.eq_zero_of_isIdempotentElem_of_mem`: an idempotent in $`I \cdot S` vanishes
  when $`S` is $`I`-adically Hausdorff.
* {forward}`IsHausdorff.eq_of_isIdempotentElem_of_sub_mem_radical`: for commutative $`S`, two
  idempotents congruent modulo the radical of $`I S` are equal.

* {forward}`IsAdicComplete.exists_isIdempotentElem_sub_mem_of_mul_eq`: an element $`x_0` idempotent
  modulo $`I \cdot S` is congruent to an idempotent $`e` of $`S` such that $`c \cdot e = e` and
  $`e \cdot d = e` for given $`c` and $`d` with $`c \cdot x_0 = x_0` and $`x_0 \cdot d = x_0`; for
  idempotent $`c = d`, the lift of an element of the corner ring $`cSc` lies in $`cSc`.
* {forward}`IsAdicComplete.exists_isIdempotentElem_sub_mem`: an element idempotent modulo
  $`I \cdot S` is congruent to an idempotent of $`S`.
* {forward}`IsAdicComplete.exists_isIdempotentElem_eq`: idempotents lift along a ring homomorphism
  with kernel $`I \cdot S` out of an $`I`-adically complete $`R`-algebra $`S`.

## References

* C. W. Curtis, I. Reiner, _Methods of Representation Theory, Vol. I_, §6.
* T. Y. Lam, _A First Course in Noncommutative Rings_, §21.
-/

public section

/-- *An idempotent in $`I \cdot S` vanishes* when the algebra {lean}`S` is {lean}`I`-adically
Hausdorff. -/
theorem IsHausdorff.eq_zero_of_isIdempotentElem_of_mem {R S : Type*} [CommRing R] [Ring S]
    [Algebra R S] (I : Ideal R) [IsHausdorff I S] {e : S} (he : IsIdempotentElem e)
    (h : e ∈ I • (⊤ : Submodule R S)) : e = 0 := by
  refine IsHausdorff.haus' (I := I) e fun n ↦ SModEq.zero.mpr ?_
  rcases n with _ | n
  · simp [Ideal.map_top]
  rw [← he.pow_succ_eq n, ← Ideal.mem_map_algebraMap_iff, Ideal.map_algebraMap_pow]
  exact Ideal.pow_mem_pow ((Ideal.mem_map_algebraMap_iff _).mpr h) _

/-- *Idempotents congruent modulo the radical of $`I S` are equal* when the commutative algebra
{lean}`S` is {lean}`I`-adically Hausdorff. Equivalently, idempotents that agree modulo every prime
ideal over $`I S` are equal. Compare
{name (scope := "TauCeti.RingTheory.Idempotents.Jacobson")}`IsIdempotentElem.eq_of_commute_of_sub_mem_jacobson`,
which asks the difference to lie in the Jacobson radical instead; here only Hausdorffness is
assumed. -/
theorem IsHausdorff.eq_of_isIdempotentElem_of_sub_mem_radical {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (I : Ideal R) [IsHausdorff I S] {e e' : S}
    (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (h : e - e' ∈ (I.map (algebraMap R S)).radical) : e = e' := by
  -- For idempotents `a`, `b` with `a - b` in the radical, `a * (1 - b) = (a - b) * (1 - b)` is an
  -- idempotent in the radical, so a power of it, which is itself, lies in `I S`; hence `a = a * b`.
  have key {a b : S} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
      (hab : a - b ∈ (I.map (algebraMap R S)).radical) : a = a * b := by
    have hf : IsIdempotentElem (a * (1 - b)) := ha.mul hb.one_sub
    have hsplit : a * (1 - b) = (a - b) * (1 - b) := by
      rw [sub_mul, hb.mul_one_sub_self, sub_zero]
    obtain ⟨m, hm⟩ := Ideal.mul_mem_right (1 - b) _ hab
    rw [← hsplit] at hm
    have hmem : a * (1 - b) ∈ I.map (algebraMap R S) := by
      rw [← hf.pow_succ_eq m, pow_succ]
      exact Ideal.mul_mem_right _ _ hm
    have h0 := eq_zero_of_isIdempotentElem_of_mem I hf ((Ideal.mem_map_algebraMap_iff _).mp hmem)
    rwa [mul_one_sub, sub_eq_zero] at h0
  calc e = e * e' := key he he' h
    _ = e' * e := mul_comm _ _
    _ = e' := (key he' he (by rwa [← neg_sub, neg_mem_iff])).symm

namespace IsAdicComplete

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (I : Ideal R)

variable {S : Type*} [NonAssocRing S] in
/-- One step of Newton's iteration for $`X^2 - X`. -/
private def newtonIdempotent (x : S) : S :=
  x + (x * x - x) * (1 - 2 * x)

variable {S : Type*} [NonAssocRing S] in
private theorem newtonIdempotent_sub (x : S) :
    newtonIdempotent x - x = (x * x - x) * (1 - 2 * x) := by
  rw [newtonIdempotent, add_sub_cancel_left]

/-- The defect $`x^2 - x` is squared by a Newton step. -/
private theorem newtonIdempotent_mul_self_sub (x : S) :
    newtonIdempotent x * newtonIdempotent x - newtonIdempotent x =
      (x * x - x) * ((x * x - x) * (4 * (x * x - x) - 3)) := by
  simp only [newtonIdempotent]
  noncomm_ring

/-- A Newton step is $`3x^2 - 2x^3`, a polynomial without constant term, written with {lean}`x` on
the left. -/
private theorem newtonIdempotent_eq_mul_left (x : S) :
    newtonIdempotent x = x * (x * (3 - 2 * x)) := by
  simp only [newtonIdempotent]
  noncomm_ring

/-- A Newton step is $`3x^2 - 2x^3`, a polynomial without constant term, written with {lean}`x` on
the right. -/
private theorem newtonIdempotent_eq_mul_right (x : S) :
    newtonIdempotent x = (3 - 2 * x) * x * x := by
  simp only [newtonIdempotent]
  noncomm_ring

/-- If $`c \cdot x = x`, a Newton step from {lean}`x` satisfies the same equation. -/
private theorem mul_newtonIdempotent {c x : S} (hc : c * x = x) :
    c * newtonIdempotent x = newtonIdempotent x := by
  rw [newtonIdempotent_eq_mul_left, ← mul_assoc, hc]

/-- If $`x \cdot d = x`, a Newton step from {lean}`x` satisfies the same equation. -/
private theorem newtonIdempotent_mul {d x : S} (hd : x * d = x) :
    newtonIdempotent x * d = newtonIdempotent x := by
  rw [newtonIdempotent_eq_mul_right, mul_assoc, hd]

/-- The {lean}`n`-th Newton iterate of an element idempotent modulo $`I \cdot S` has defect in
$`I^{n + 1} \cdot S`. -/
private theorem iterate_newtonIdempotent_defect_mem {x₀ : S}
    (hx₀ : x₀ * x₀ - x₀ ∈ I • (⊤ : Submodule R S)) (n : ℕ) :
    newtonIdempotent^[n] x₀ * newtonIdempotent^[n] x₀ - newtonIdempotent^[n] x₀ ∈
      I ^ (n + 1) • (⊤ : Submodule R S) := by
  induction n with
  | zero => simpa only [zero_add, pow_one, Function.iterate_zero_apply] using hx₀
  | succ n ih =>
    rw [Function.iterate_succ_apply', newtonIdempotent_mul_self_sub]
    rw [← Ideal.mem_map_algebraMap_iff] at ih ⊢
    refine Ideal.map_mono (Ideal.pow_le_pow_right (by omega : n + 1 + 1 ≤ n + 1 + (n + 1))) ?_
    rw [pow_add, Ideal.map_algebraMap_mul]
    exact Ideal.mul_mem_mul ih (Ideal.mul_mem_right _ _ ih)

/-- An element of an {lean}`I`-adically complete, possibly noncommutative {lean}`R`-algebra that is
idempotent modulo $`I \cdot S` is congruent modulo $`I \cdot S` to an idempotent $`e`, which for
given {lean}`c` and {lean}`d` with $`c \cdot x_0 = x_0` and $`x_0 \cdot d = x_0` satisfies
$`c \cdot e = e` and $`e \cdot d = e`. For an idempotent $`c = d` these equations say that
{lean}`x₀` and $`e` lie in the corner ring $`cSc`. -/
theorem exists_isIdempotentElem_sub_mem_of_mul_eq [IsAdicComplete I S] {x₀ c d : S}
    (hx₀ : x₀ * x₀ - x₀ ∈ I • (⊤ : Submodule R S)) (hc : c * x₀ = x₀) (hd : x₀ * d = x₀) :
    ∃ e : S, IsIdempotentElem e ∧ e - x₀ ∈ I • (⊤ : Submodule R S) ∧ c * e = e ∧ e * d = e := by
  let x : ℕ → S := fun n ↦ newtonIdempotent^[n] x₀
  have hx_zero : x 0 = x₀ := rfl
  have hx_succ (n : ℕ) : x (n + 1) = newtonIdempotent (x n) :=
    Function.iterate_succ_apply' _ _ _
  have hdefect := iterate_newtonIdempotent_defect_mem I hx₀
  have hstep (n : ℕ) : x (n + 1) - x n ∈ I ^ (n + 1) • (⊤ : Submodule R S) := by
    rw [hx_succ, newtonIdempotent_sub, ← Ideal.mem_map_algebraMap_iff]
    exact Ideal.mul_mem_right _ _ ((Ideal.mem_map_algebraMap_iff _).mpr (hdefect n))
  -- The iterates form a Cauchy sequence, whose limit is the required idempotent.
  have hcauchy {m n : ℕ} (hmn : m ≤ n) : x m ≡ x n [SMOD (I ^ m • ⊤ : Submodule R S)] := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      refine ih.trans (SModEq.sub_mem.mpr ?_)
      rw [← neg_sub, neg_mem_iff]
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (hstep n)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) x hcauchy
  have hLx (n : ℕ) : L - x n ∈ I ^ n • (⊤ : Submodule R S) := by
    rw [← neg_sub, neg_mem_iff]
    exact SModEq.sub_mem.mp (hL n)
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · refine sub_eq_zero.mp <| IsHausdorff.haus' (I := I) (L * L - L) fun n ↦
      SModEq.sub_mem.mpr ?_
    -- Writing `δ = L - x n`, the defect of `L` is that of `x n` plus `x n * δ + δ * L - δ`.
    have hLn := hLx n
    have hsplit : L * L - L - 0 =
        (x n * x n - x n) + x n * (L - x n) + (L - x n) * L - (L - x n) := by
      noncomm_ring
    rw [hsplit]
    rw [← Ideal.mem_map_algebraMap_iff] at hLn ⊢
    refine sub_mem (add_mem (add_mem ?_ (Ideal.mul_mem_left _ _ hLn))
      (Ideal.mul_mem_right _ _ hLn)) hLn
    exact Ideal.map_mono (Ideal.pow_le_pow_right (by omega))
      ((Ideal.mem_map_algebraMap_iff _).mpr (hdefect n))
  · have h1 : L - x 1 ∈ I • (⊤ : Submodule R S) := by
      simpa only [pow_one, neg_sub] using neg_mem (SModEq.sub_mem.mp (hL 1))
    have h01 : x 1 - x₀ ∈ I • (⊤ : Submodule R S) := by
      simpa only [zero_add, pow_one, hx_zero] using hstep 0
    simpa only [sub_add_sub_cancel] using add_mem h1 h01
  -- The iterates satisfy `c * y = y` and `y * d = y`, and hence so does their limit.
  · have hcx (n : ℕ) : c * x n = x n := by
      induction n with | zero => exact hc | succ n ih => rw [hx_succ, mul_newtonIdempotent ih]
    simpa only [LinearMap.mulLeft_apply] using IsHausdorff.map_eq_of_forall_sub_mem I
      (LinearMap.mulLeft R c) (fun n ↦ by simpa only [LinearMap.mulLeft_apply] using hcx n) hLx
  · have hxd (n : ℕ) : x n * d = x n := by
      induction n with | zero => exact hd | succ n ih => rw [hx_succ, newtonIdempotent_mul ih]
    simpa only [LinearMap.mulRight_apply] using IsHausdorff.map_eq_of_forall_sub_mem I
      (LinearMap.mulRight R d) (fun n ↦ by simpa only [LinearMap.mulRight_apply] using hxd n) hLx

/-- An element of an {lean}`I`-adically complete, possibly noncommutative {lean}`R`-algebra that is
idempotent modulo $`I \cdot S` is congruent modulo $`I \cdot S` to an idempotent. -/
theorem exists_isIdempotentElem_sub_mem [IsAdicComplete I S] {x₀ : S}
    (hx₀ : x₀ * x₀ - x₀ ∈ I • (⊤ : Submodule R S)) :
    ∃ e : S, IsIdempotentElem e ∧ e - x₀ ∈ I • (⊤ : Submodule R S) :=
  (exists_isIdempotentElem_sub_mem_of_mul_eq I hx₀ (one_mul x₀) (mul_one x₀)).imp
    fun _ h ↦ ⟨h.1, h.2.1⟩

/-- *Idempotents lift modulo $`I \cdot S` in an {lean}`I`-adically complete algebra.* Let {lean}`S`
be an {lean}`R`-algebra, possibly noncommutative, which is {lean}`I`-adically complete as an
{lean}`R`-module, and let {lean}`f : S →+* T` be a ring homomorphism whose kernel is $`I \cdot S`.
Every idempotent of {lean}`T` in the range of {lean}`f` is the image of an idempotent of {lean}`S`.
The target {lean}`T` need not be associative.

This is the complete analogue of {name}`exists_isIdempotentElem_eq_of_ker_isNilpotent`, which asks
the kernel to be nil instead. -/
theorem exists_isIdempotentElem_eq [IsAdicComplete I S] {T : Type*} [NonAssocRing T]
    (f : S →+* T) (hf : ∀ x, f x = 0 ↔ x ∈ I • (⊤ : Submodule R S)) {e : T} (he : e ∈ f.range)
    (he' : IsIdempotentElem e) : ∃ e' : S, IsIdempotentElem e' ∧ f e' = e := by
  obtain ⟨x, rfl⟩ := he
  obtain ⟨e', he', hx⟩ := exists_isIdempotentElem_sub_mem I (x₀ := x)
    ((hf _).mp (by simp [he'.eq]))
  exact ⟨e', he', sub_eq_zero.mp (by simpa using (hf _).mpr hx)⟩

end IsAdicComplete
