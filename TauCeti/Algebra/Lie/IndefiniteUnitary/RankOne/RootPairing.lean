/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RootPairing
public import TauCeti.Algebra.Lie.IndefiniteUnitary.Cartan
public import TauCeti.Algebra.Lie.IndefiniteUnitary.RankOne
import scripts.DocRoles

set_option doc.verso true

/-!
# The restricted root system of $`\mathfrak{su}(1, n)` has type $`BC_1`

On
$`\mathfrak{su}(1, r + 1) = \operatorname{specialIndefiniteUnitaryLieAlgebra}(\operatorname{Unit}, \operatorname{Option}(r))`,
with the Cartan involution $`\theta X = -X^H` and the maximal abelian subspace
$`\mathfrak{a} = \mathbb{R}H` of $`\mathfrak{p}`
({name}`TauCeti.isMaximalAbelianInP_rankOneSuCartan`), the restricted roots are
$`\pm\lambda, \pm 2\lambda` for nonempty $`r` ({name}`TauCeti.restrictedRoots_rankOneSuCartan`).
This file reads off the restricted root pairing
{name}`LieEquiv.IsCartanInvolution.restrictedRootPairing` of this example:

* the indivisible restricted roots, those $`\mu` with $`\mu / 2` not a restricted root, are
  $`\pm\lambda` ({forward}`TauCeti.isIndivisible_rankOneSuRestrictedRootPairing_iff`), so the
  indivisible subsystem is $`\{\pm\lambda\}`, of type $`A_1`
  ({forward}`TauCeti.image_setOf_isIndivisible_rankOneSuRestrictedRootPairing`);
* $`2\lambda` is not indivisible, so the restricted root system is not reduced
  ({forward}`TauCeti.not_isReduced_rankOneSuRestrictedRootPairing`): it has type $`BC_1`.

The multiplicities are $`m_{\pm\lambda} = 2 \cdot \operatorname{card}(r)`
({name}`TauCeti.finrank_restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_one`) and
$`m_{\pm 2\lambda} = 1`
({name}`TauCeti.finrank_restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_four`).

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §4.
-/

public section

open LieAlgebra Module Submodule Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {r : Type*} [Fintype r] [DecidableEq r]

variable (r) in
/-- *The restricted root pairing of $`\mathfrak{su}(1, r + 1)`*, for the Cartan involution
$`X \mapsto -X^H` and $`\mathfrak{a} = \mathbb{R}H`. -/
noncomputable abbrev rankOneSuRestrictedRootPairing :
    RootPairing (rankOneSuCartan r).restrictedRoots ℝ (Dual ℝ (rankOneSuCartan r))
      (rankOneSuCartan r) :=
  (isCartanInvolution_restrictNegConjTranspose_specialIndefiniteUnitaryLieAlgebra
    (p := Unit) (q := Option r)).restrictedRootPairing isMaximalAbelianInP_rankOneSuCartan

/-- A functional on $`\mathfrak{a}` is $`\pm\lambda` exactly when its value at $`H` is $`\pm1`. -/
private theorem eq_or_eq_neg_rankOneSuRestrictedRoot_iff (μ : Dual ℝ (rankOneSuCartan r)) :
    (μ = rankOneSuRestrictedRoot r ∨ μ = -rankOneSuRestrictedRoot r) ↔
      μ rankOneSuCartanElement = 1 ∨ μ rankOneSuCartanElement = -1 := by
  have hneg : (-1 : ℝ) • rankOneSuRestrictedRoot r = -rankOneSuRestrictedRoot r :=
    LinearMap.ext fun x ↦ by simp
  rw [← eq_smul_rankOneSuRestrictedRoot_iff, ← eq_smul_rankOneSuRestrictedRoot_iff, one_smul,
    hneg]

/-- *The indivisible restricted roots of $`\mathfrak{su}(1, r + 1)` are $`\pm\lambda`*: a restricted
root {lean}`μ` has $`\mu / 2` not a restricted root exactly when $`\mu = \pm\lambda`. -/
theorem isIndivisible_rankOneSuRestrictedRootPairing_iff [Nonempty r]
    (μ : (rankOneSuCartan r).restrictedRoots) :
    (rankOneSuRestrictedRootPairing r).IsIndivisible μ ↔
      (μ : Dual ℝ (rankOneSuCartan r)) = rankOneSuRestrictedRoot r ∨
        (μ : Dual ℝ (rankOneSuCartan r)) = -rankOneSuRestrictedRoot r := by
  rw [LieEquiv.IsCartanInvolution.isIndivisible_restrictedRootPairing_iff,
    mem_restrictedRoots_rankOneSuCartan_iff, eq_or_eq_neg_rankOneSuRestrictedRoot_iff,
    LinearMap.smul_apply, smul_eq_mul]
  have hμ := mem_restrictedRoots_rankOneSuCartan_iff.mp μ.property
  set a := (μ : Dual ℝ (rankOneSuCartan r)) rankOneSuCartanElement
  constructor
  · intro h
    rcases hμ with h1 | h4
    · rcases mul_self_eq_one_iff.mp h1 with h | h
      · exact Or.inl h
      · exact Or.inr h
    · exact absurd (Or.inl (by nlinarith)) h
  · rintro (h | h) (h' | h') <;> rw [h] at h' <;> norm_num at h'

/-- *The indivisible subsystem of $`\mathfrak{su}(1, r + 1)` is $`\{\pm\lambda\}`*, of type $`A_1`.
-/
theorem image_setOf_isIndivisible_rankOneSuRestrictedRootPairing [Nonempty r] :
    Subtype.val '' {μ | (rankOneSuRestrictedRootPairing r).IsIndivisible μ} =
      {rankOneSuRestrictedRoot r, -rankOneSuRestrictedRoot r} := by
  ext μ
  simp only [mem_image, mem_ofPred_eq, isIndivisible_rankOneSuRestrictedRootPairing_iff,
    mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hν, hνμ⟩ ↦ hνμ ▸ hν, fun hμ ↦ ⟨⟨μ, ?_⟩, hμ, rfl⟩⟩
  rw [restrictedRoots_rankOneSuCartan]
  rcases hμ with rfl | rfl <;> simp

/-- *The restricted root system of $`\mathfrak{su}(1, r + 1)` is not reduced*: $`\lambda` and
$`2\lambda` are both restricted roots, so $`2\lambda` is not indivisible. Together with
{name}`restrictedRoots_rankOneSuCartan`, it has type $`BC_1`. -/
theorem not_isReduced_rankOneSuRestrictedRootPairing [Nonempty r] :
    ¬ (rankOneSuRestrictedRootPairing r).IsReduced := by
  intro hred
  have hroot : rankOneSuRestrictedRoot r ∈ (rankOneSuCartan r).restrictedRoots := by
    rw [restrictedRoots_rankOneSuCartan]
    simp
  have h2 : (2 : ℝ) • rankOneSuRestrictedRoot r ∈ (rankOneSuCartan r).restrictedRoots := by
    rw [restrictedRoots_rankOneSuCartan]
    simp
  have := HasUniqueDiv.of_isTorsionFree ℝ (Dual ℝ (rankOneSuCartan r))
  exact (rankOneSuRestrictedRootPairing r).nsmul_notMem_range_root (n := 2) (i := ⟨_, hroot⟩)
    ⟨⟨_, h2⟩, by simp [two_smul]⟩

end TauCeti
