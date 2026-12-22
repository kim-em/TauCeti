/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Basic.Real.Basic
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.CartanInvolution.Spectral
import scripts.DocRoles

set_option doc.verso true

/-!
# The restricted root space decomposition

Let $`\theta` be a Cartan involution of a real Lie algebra $`\mathfrak{g}_0` and $`\mathfrak{a}` an
abelian subspace of the $`-1`-eigenspace $`\mathfrak{p}` of $`\theta`. The operators
$`\operatorname{ad}(H)`, $`H \in \mathfrak{a}`, commute, and each is self-adjoint for the positive
definite twisted Killing form $`B_{\theta}(x, y) = -B(x, \theta y)`, hence diagonalizable over
$`\mathbb{R}`. So they are simultaneously diagonalizable, and $`\mathfrak{g}_0` is the internal
direct sum of the restricted root spaces $`\mathfrak{g}_{\lambda}`, $`\lambda \in \mathfrak{a}^*`:

$`\mathfrak{g}_0 = \mathfrak{g}_0 \oplus \bigoplus_{\lambda \in \Sigma} \mathfrak{g}_{\lambda}`.

This is the direct route of Knapp's construction, which needs no group: only the joint eigenspaces
of $`ad \mathfrak{a}` for linear eigenvalue functions are nonzero, since {name}`LieAlgebra.ad` is
linear.

## Main results

* {forward}`LieEquiv.IsCartanInvolution.iSup_restrictedRootSpace_eq_top`: the restricted root spaces
  of an abelian subspace of $`\mathfrak{p}` span $`\mathfrak{g}_0`.
* {forward}`LieEquiv.IsCartanInvolution.isNilpotent_ad_of_mem_restrictedRootSpace`: consequently
  $`\operatorname{ad}(x)` is nilpotent for $`x` in the restricted root space of a nonzero
  functional.
* {forward}`LieEquiv.IsCartanInvolution.isInternal_restrictedRootSpace`: $`\mathfrak{g}_0` is their
  internal direct sum.
* {forward}`LieEquiv.IsCartanInvolution.restrictedRootSpace_zero_sup_iSup_restrictedRoots_eq_top`:
  $`\mathfrak{g}_0 = \mathfrak{g}_0 + \sum_{\lambda \in \Sigma} \mathfrak{g}_{\lambda}`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §4.
-/

public section

open LieAlgebra Module

namespace LieEquiv.IsCartanInvolution

open Submodule

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}

/-- *The restricted root spaces span.* For a Cartan involution {lean}`θ` of a real Lie algebra and
an abelian subspace {lean}`𝔞` of $`\mathfrak{p}`, the restricted root spaces
$`\mathfrak{g}_{\lambda}`, $`\lambda \in \mathfrak{a}^*`, span the Lie algebra. -/
theorem iSup_restrictedRootSpace_eq_top (hθ : θ.IsCartanInvolution) (h𝔞 : 𝔞 ≤ θ.cartanP)
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) : ⨆ μ : Dual ℝ 𝔞, 𝔞.restrictedRootSpace μ = ⊤ := by
  have : FiniteDimensional ℝ L := hθ.finiteDimensional
  have hcomm : Pairwise fun H H' : 𝔞 ↦ Commute (ad ℝ L H) (ad ℝ L H') := fun H H' _ ↦
    TauCeti.LieAlgebra.commute_ad_of_lie_eq_zero (hab _ H.property _ H'.property)
  have h := TauCeti.iSup_iInf_eigenspace_eq_top_of_iSup_eigenspace_eq_top
    (fun H : 𝔞 ↦ ad ℝ L H) hcomm fun H ↦ hθ.iSup_eigenspace_ad_eq_top (h𝔞 H.property)
  refine eq_top_iff.mpr (h.symm.le.trans (iSup_le fun χ ↦ ?_))
  by_cases hχ : ⨅ H : 𝔞, End.eigenspace (ad ℝ L H) (χ H) = ⊥
  · exact hχ.le.trans bot_le
  obtain ⟨μ, rfl⟩ := exists_dual_eq_of_iInf_eigenspace_ne_bot hχ
  exact le_iSup_of_le μ restrictedRootSpace_eq_iInf.ge

/-- For a Cartan involution {lean}`θ` of a real Lie algebra and an abelian subspace {lean}`𝔞` of
$`\mathfrak{p}`, {forward_lean}`ad x` is nilpotent for {lean}`x` in the restricted root space of a
nonzero functional. -/
theorem isNilpotent_ad_of_mem_restrictedRootSpace (hθ : θ.IsCartanInvolution)
    (h𝔞 : 𝔞 ≤ θ.cartanP) (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) {μ : Dual ℝ 𝔞} (hμ : μ ≠ 0)
    {x : L} (hx : x ∈ 𝔞.restrictedRootSpace μ) : IsNilpotent (ad ℝ L x) :=
  have := hθ.finiteDimensional
  Submodule.isNilpotent_ad_of_mem_restrictedRootSpace (hθ.iSup_restrictedRootSpace_eq_top h𝔞 hab)
    hμ hx

open scoped Classical in
/-- *The restricted root space decomposition.* For a Cartan involution {lean}`θ` of a real Lie
algebra and an abelian subspace {lean}`𝔞` of $`\mathfrak{p}`, the Lie algebra is the internal direct
sum of the restricted root spaces $`\mathfrak{g}_{\lambda}`, $`\lambda \in \mathfrak{a}^*`. -/
theorem isInternal_restrictedRootSpace (hθ : θ.IsCartanInvolution) (h𝔞 : 𝔞 ≤ θ.cartanP)
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) : DirectSum.IsInternal 𝔞.restrictedRootSpace :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_restrictedRootSpace
    (hθ.iSup_restrictedRootSpace_eq_top h𝔞 hab)

/-- *$`\mathfrak{g}_0 = \mathfrak{g}_0 + \sum_{\lambda \in \Sigma} \mathfrak{g}_{\lambda}`.* For a
Cartan involution {lean}`θ` of a real Lie algebra and an abelian subspace {lean}`𝔞` of
$`\mathfrak{p}`, the Lie algebra is spanned by the centralizer $`\mathfrak{g}_0` of {lean}`𝔞` and
the restricted root spaces of the restricted roots. -/
theorem restrictedRootSpace_zero_sup_iSup_restrictedRoots_eq_top (hθ : θ.IsCartanInvolution)
    (h𝔞 : 𝔞 ≤ θ.cartanP) (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) :
    𝔞.restrictedRootSpace 0 ⊔ ⨆ μ ∈ 𝔞.restrictedRoots, 𝔞.restrictedRootSpace μ = ⊤ := by
  refine eq_top_iff.mpr ((hθ.iSup_restrictedRootSpace_eq_top h𝔞 hab).symm.le.trans
    (iSup_le fun μ ↦ ?_))
  by_cases h0 : μ = 0
  · exact h0 ▸ le_sup_left
  by_cases hbot : 𝔞.restrictedRootSpace μ = ⊥
  · exact hbot.le.trans bot_le
  exact le_sup_of_le_right (le_iSup₂_of_le μ (mem_restrictedRoots.mpr ⟨h0, hbot⟩) le_rfl)

end LieEquiv.IsCartanInvolution
