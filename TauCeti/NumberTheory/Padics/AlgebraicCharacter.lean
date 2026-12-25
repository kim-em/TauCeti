/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.UnitsCharacter
public import TauCeti.RingTheory.AlgebraicCharacter
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraic characters of $`\mathbb{Q}_p^x`

Over $`K = E = \mathbb{Q}_p` the only embedding is the identity, so the algebraic characters of
$`\mathbb{Q}_p^x` ({name}`TauCeti.algebraicCharacters`) are the powers $`x \mapsto x^m`. A character
of $`\mathbb{Q}_p^x` is determined by its value $`c` at $`p` and its restriction to
$`\mathbb{Z}_p^x` ({name}`TauCeti.padicUnits_hom_ext`). This file decides which such data give an
algebraic character: if $`\delta(u) = u^n` on $`\mathbb{Z}_p^x`, then $`\delta` is algebraic exactly
when $`c = p^n`. The exponent is read off on $`\mathbb{Z}_p^x`, at the topological generator of
$`1 + q\mathbb{Z}_p`, which has infinite order.

## Main results

* {forward}`TauCeti.eq_algebraicCharacter_padic_iff`: such a $`\delta` is $`x \mapsto x^k` exactly
  when $`k = n` and $`c = p^n`.
* {forward}`TauCeti.mem_algebraicCharacters_padic_iff`: such a $`\delta` is an algebraic character
  exactly when $`c = p^n`.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  $`(\varphi, \Gamma)`-modules*, J. Amer. Math. Soc. 27 (2014), Notation 6.2.7.
-/

public section

noncomputable section

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

/-- A character {lean}`δ` of $`\mathbb{Q}_p^x` with $`\delta(p) = c` and $`\delta(u) = u^n` for
$`u \in \mathbb{Z}_p^x` is the algebraic character $`x \mapsto x^k` exactly when $`k = n` and
$`c = p^n`. -/
theorem eq_algebraicCharacter_padic_iff {δ : ℚ_[p]ˣ →* ℚ_[p]ˣ} {c : ℚ_[p]ˣ} {n : ℤ}
    (hp : δ (padicPrimeUnit p) = c)
    (hu : ∀ u : ℤ_[p]ˣ, δ (padicIntUnitsInclusion p u) = padicIntUnitsInclusion p u ^ n)
    (k : (ℚ_[p] →ₐ[ℚ_[p]] ℚ_[p]) → ℤ) :
    δ = algebraicCharacter ℚ_[p] ℚ_[p] ℚ_[p] k ↔
      k (Algebra.ofId ℚ_[p] ℚ_[p]) = n ∧ c = padicPrimeUnit p ^ n := by
  have hk (x : ℚ_[p]ˣ) : algebraicCharacter ℚ_[p] ℚ_[p] ℚ_[p] k x =
      x ^ k (Algebra.ofId ℚ_[p] ℚ_[p]) := by
    rw [algebraicCharacter_self, MonoidHom.zpow_apply]
    exact congrArg (· ^ _) (Units.ext (by simp))
  constructor
  · intro hδ
    -- Compare the values at the topological generator `γ` of `1 + qℤ_p`, of infinite order.
    have hγ := DFunLike.congr_fun hδ (padicIntUnitsInclusion p (padicUnitsGenerator p))
    rw [hk, hu, ← map_zpow, ← map_zpow] at hγ
    have hkn : k (Algebra.ofId ℚ_[p] ℚ_[p]) = n := (injective_zpow_iff_not_isOfFinOrder.2
      (not_isOfFinOrder_padicUnitsGenerator (p := p))
      (by simpa using congrArg (fun x : ℚ_[p]ˣ ↦ padicUnitPart p x) hγ)).symm
    exact ⟨hkn, by rw [← hp, hδ, hk, hkn]⟩
  · rintro ⟨hkn, rfl⟩
    exact padicUnits_hom_ext (by rw [hp, hk, hkn]) fun u ↦ by rw [hu, hk, hkn]

/-- A character {lean}`δ` of $`\mathbb{Q}_p^x` with $`\delta(p) = c` and $`\delta(u) = u^n` for
$`u \in \mathbb{Z}_p^x` is an algebraic character exactly when $`c = p^n`. -/
theorem mem_algebraicCharacters_padic_iff {δ : ℚ_[p]ˣ →* ℚ_[p]ˣ} {c : ℚ_[p]ˣ} {n : ℤ}
    (hp : δ (padicPrimeUnit p) = c)
    (hu : ∀ u : ℤ_[p]ˣ, δ (padicIntUnitsInclusion p u) = padicIntUnitsInclusion p u ^ n) :
    δ ∈ algebraicCharacters ℚ_[p] ℚ_[p] ℚ_[p] ↔ c = padicPrimeUnit p ^ n := by
  rw [mem_algebraicCharacters]
  exact ⟨fun ⟨k, hk⟩ ↦ ((eq_algebraicCharacter_padic_iff hp hu k).1 hk.symm).2,
    fun hc ↦ ⟨fun _ ↦ n, ((eq_algebraicCharacter_padic_iff hp hu _).2 ⟨rfl, hc⟩).symm⟩⟩

end TauCeti
