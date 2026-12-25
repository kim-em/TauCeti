/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer denominators of finite adeles of a number field

For a number field $`K` with finite adeles $`\mathbb{A}_f` and integral finite adeles
{forward_lean}`Ô`, a compact set of finite adeles has a common denominator $`b \in \mathcal{O}_K`, a
nonzero element with $`a b \in \hat{O}` for every $`a` in the set
({name}`IsDedekindDomain.FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles_of_isCompact`). The
index $`m = [\mathcal{O}_K : b \mathcal{O}_K]` is a positive integer lying in $`b \mathcal{O}_K`, so
$`m a \in \hat{O}` as well
({forward}`NumberField.FiniteAdeleRing.exists_natCast_mul_mem_integralAdeles_of_isCompact`). A
single finite adele and finitely many finite adeles form compact sets, so the same holds for them
({forward}`NumberField.FiniteAdeleRing.exists_natCast_mul_mem_integralAdeles` and
{forward}`NumberField.FiniteAdeleRing.exists_natCast_mul_forall_mem_integralAdeles`).
-/

public section

namespace NumberField.FiniteAdeleRing

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing

variable {K : Type*} [Field K] [NumberField K]

/-- *A compact set of finite adeles has a common integer denominator*: some positive integer
$`m` makes $`m a` an integral finite adele for every $`a` in the set. -/
theorem exists_natCast_mul_mem_integralAdeles_of_isCompact {s : Set 𝔸ᶠ[K]} (hs : IsCompact s) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ a ∈ s, (m : 𝔸ᶠ[K]) * a ∈ integralAdeles (𝓞 K) K := by
  obtain ⟨b, hb, hab⟩ := mul_nonZeroDivisor_mem_integralAdeles_of_isCompact (R := 𝓞 K) hs
  have hb0 : Ideal.span {b} ≠ ⊥ := by simpa using nonZeroDivisors.ne_zero hb
  -- the positive integer `[𝓞_K : b 𝓞_K]` is a multiple `c b` of `b`
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Submodule.natCast_cardQuot_mem (Ideal.span {b}))
  refine ⟨(Ideal.span {b}).cardQuot, (Ring.HasFiniteQuotients.cardQuot_pos _ hb0).ne',
    fun a ha ↦ ?_⟩
  have h_eq : ((Ideal.span {b}).cardQuot : 𝔸ᶠ[K]) * a =
      algebraMap (𝓞 K) 𝔸ᶠ[K] c * (a * algebraMap (𝓞 K) 𝔸ᶠ[K] b) := by
    rw [← map_natCast (algebraMap (𝓞 K) 𝔸ᶠ[K]), ← hc, map_mul]
    ring
  rw [h_eq]
  exact mul_mem ((integralAdeles (𝓞 K) K).algebraMap_mem c) (hab a ha)

/-- Some positive integer multiple of a finite adele is integral. -/
theorem exists_natCast_mul_mem_integralAdeles (a : 𝔸ᶠ[K]) :
    ∃ m : ℕ, m ≠ 0 ∧ (m : 𝔸ᶠ[K]) * a ∈ integralAdeles (𝓞 K) K := by
  obtain ⟨m, hm, hma⟩ := exists_natCast_mul_mem_integralAdeles_of_isCompact
    (isCompact_singleton (x := a))
  exact ⟨m, hm, hma a (Set.mem_singleton a)⟩

/-- Some positive integer multiple of each of finitely many finite adeles is integral, with one
integer for all of them. -/
theorem exists_natCast_mul_forall_mem_integralAdeles {κ : Type*} [Finite κ] (a : κ → 𝔸ᶠ[K]) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ k, (m : 𝔸ᶠ[K]) * a k ∈ integralAdeles (𝓞 K) K := by
  obtain ⟨m, hm, hma⟩ := exists_natCast_mul_mem_integralAdeles_of_isCompact
    (Set.finite_range a).isCompact
  exact ⟨m, hm, fun k ↦ hma _ ⟨k, rfl⟩⟩

end NumberField.FiniteAdeleRing
