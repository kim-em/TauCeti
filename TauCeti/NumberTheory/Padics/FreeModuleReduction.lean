/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.QuotSMulTop
import scripts.DocRoles

set_option doc.verso true

/-!
# Reduction modulo $`p` of finite free $`\mathbb{Z}_p`-modules

A finite free $`\mathbb{Z}_p`-module $`M` of rank $`r` is isomorphic to $`\mathbb{Z}_p^r`, so its
reduction $`M / pM` is isomorphic to $`(\mathbb{Z}_p / p)^r \simeq \mathbb{F}_p^r` and has $`p^r`
elements.

For the free $`\mathbb{Z}_p`-module $`\mathbb{Z}_p[X]` of finitely supported functions from $`X`
to $`\mathbb{Z}_p`, the integral lattice $`\mathbb{Z}[X]`, the finitely supported functions from
$`X` to $`\mathbb{Z}` ({name}`Finsupp`), embedded by the integral cast
({name}`Finsupp.mapRange.addMonoidHom` applied to {name}`Int.castAddHom`), already surjects onto
$`\mathbb{Z}_p[X] / p \mathbb{Z}_p[X]`, and it is $`p`-saturated in $`\mathbb{Z}_p[X]`. So the
cokernel of $`\mathbb{Z}[X] \to \mathbb{Z}_p[X]` is uniquely $`p`-divisible.

## Main results

* {forward}`TauCeti.natCard_quotient_padicInt_smul_top`: reduction modulo $`p` of a finite free
  $`\mathbb{Z}_p`-module of rank $`r` has $`p^r` elements.
* {forward}`TauCeti.PadicInt.exists_finsupp_eq_mapRange_intCast_add`: every element of
  $`\mathbb{Z}_p[X]` lies in $`\mathbb{Z}[X]` modulo $`p`.
* {forward}`TauCeti.PadicInt.mem_range_finsupp_mapRange_intCast_of_smul_mem`: an element of
  $`\mathbb{Z}_p[X]` whose $`p`-fold lies in $`\mathbb{Z}[X]` lies in $`\mathbb{Z}[X]`.
-/

public section

namespace TauCeti

open scoped Pointwise

universe u

variable (p : ℕ) [Fact p.Prime]

/-- *The reduction of a finite free $`\mathbb{Z}_p`-module has the expected cardinality.* If
{lean}`M` is free of finite rank over $`\mathbb{Z}_p`, then $`M / pM` has
{lean}`p ^ Module.finrank ℤ_[p] M` elements.
-/
theorem natCard_quotient_padicInt_smul_top (M : Type u) [AddCommGroup M] [Module ℤ_[p] M]
    [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M] :
    Nat.card (M ⧸ (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] M)) =
      p ^ Module.finrank ℤ_[p] M := by
  rw [QuotSMulTop.natCard_eq_pow_finrank,
    PadicInt.natCard_quotient_span (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
    PadicInt.valuation_p, pow_one]

namespace PadicInt

variable {p} {X : Type*}

/-- Every element of $`\mathbb{Z}_p[X]` = {lean}`X →₀ ℤ_[p]` lies in the integral lattice
$`\mathbb{Z}[X]` modulo {lean}`p`: every {lean}`p`-adic integer is congruent to an integer
modulo {lean}`p`. -/
theorem exists_finsupp_eq_mapRange_intCast_add (v : X →₀ ℤ_[p]) :
    ∃ w : X →₀ ℤ, ∃ y : X →₀ ℤ_[p],
      v = Finsupp.mapRange.addMonoidHom (Int.castAddHom ℤ_[p]) w + (p : ℤ) • y := by
  classical
  have h (a : ℤ_[p]) : ∃ n : ℤ, ∃ z, a = n + p * z := by
    obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range a
    rw [PadicInt.maximalIdeal_eq_span_p (p := p)] at hn
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hn
    exact ⟨n, z, by push_cast; linear_combination -hz⟩
  choose n z hz using h
  -- choose the decomposition `0 = 0 + p • 0` at `0`, so that both parts are finitely supported
  refine ⟨v.mapRange (fun a ↦ if a = 0 then 0 else n a) (by simp),
    v.mapRange (fun a ↦ if a = 0 then 0 else z a) (by simp), Finsupp.ext fun x ↦ ?_⟩
  by_cases hx : v x = 0
  · simp [hx]
  · simpa [hx] using hz (v x)

/-- An element of $`\mathbb{Z}_p[X]` = {lean}`X →₀ ℤ_[p]` whose {lean}`p`-fold lies in the
integral lattice $`\mathbb{Z}[X]` lies in $`\mathbb{Z}[X]` itself: if $`p a = n` for an integer
$`n`, then $`\|n\| < 1`, so $`p \mid n` and $`a = n / p`. -/
theorem mem_range_finsupp_mapRange_intCast_of_smul_mem {v : X →₀ ℤ_[p]}
    (h : (p : ℤ) • v ∈ (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℤ_[p])).range) :
    v ∈ (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℤ_[p])).range := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w.mapRange (· / (p : ℤ)) (Int.zero_ediv _), Finsupp.ext fun x ↦ ?_⟩
  have hx : (p : ℤ_[p]) * v x = w x := by
    have := DFunLike.congr_fun hw x
    simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply,
      Int.coe_castAddHom] at this
    rw [this, smul_apply, zsmul_eq_mul, Int.cast_natCast]
  obtain ⟨m, hm⟩ := (PadicInt.norm_int_lt_one_iff_dvd (w x)).mp <|
    (PadicInt.norm_lt_one_iff_dvd _).mpr ⟨v x, hx.symm⟩
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, Int.coe_castAddHom, hm,
    Int.mul_ediv_cancel_left _ hp]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) ?_
  rw [hx, hm]
  push_cast
  ring

end PadicInt

end TauCeti
