/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The vector $`H_\lambda` of a restricted root and the bracket $`[E, \theta E]`

Let $`\theta` be a Cartan involution of a Lie algebra $`\mathfrak{g}_0` over an ordered field $`K`
(for instance a real Lie algebra) and $`\mathfrak{a}` a subspace of its $`-1`-eigenspace
$`\mathfrak{p}`. The Killing form $`B` is positive definite on $`\mathfrak{p}`, hence nondegenerate
on $`\mathfrak{a}`, so $`H \mapsto B(H, \cdot)` is a linear equivalence from $`\mathfrak{a}` to its
dual ({forward}`LieEquiv.IsCartanInvolution.killingEquivDual`). Its inverse sends a functional
$`\lambda` on $`\mathfrak{a}` to the unique $`H_\lambda \in \mathfrak{a}` with
$`B(H_\lambda, H) = \lambda(H)` for $`H \in \mathfrak{a}`. For $`\lambda \neq 0`,
$`\lambda(H_\lambda) = B(H_\lambda, H_\lambda) > 0`.

When $`\mathfrak{a}` is maximal abelian in $`\mathfrak{p}` and $`E \in \mathfrak{g}_\lambda`, the
bracket $`[E, \theta E]` lies in $`\mathfrak{g}_0 \cap \mathfrak{p} = \mathfrak{a}`, and pairing it
with $`H \in \mathfrak{a}` gives
$`B([E, \theta E], H) = B(E, [\theta E, H]) = \lambda(H) B(E, \theta E)`, so
$`[E, \theta E] = B(E, \theta E) H_\lambda` (Knapp, Ch. VI, Prop. 6.52). With
$`[H_\lambda, E] = \lambda(H_\lambda) E` and
$`[H_\lambda, \theta E] = -\lambda(H_\lambda) \theta E`, this is the first step towards the copy of
$`\mathfrak{sl}_2(\mathbb{R})` spanned by $`E`, $`\theta E` and $`H_\lambda`.

## Main definitions

* {forward}`LieEquiv.IsCartanInvolution.killingEquivDual`: the linear equivalence
  $`\mathfrak{a} \simeq \operatorname{Dual}(\mathfrak{a})` induced by the Killing form; $`H_\lambda`
  is the inverse ({name}`LinearEquiv.symm`) of
  {forward}`LieEquiv.IsCartanInvolution.killingEquivDual` for hθ and h𝔞, applied to $`\lambda`.

## Main results

* {forward}`LieEquiv.IsCartanInvolution.killingForm_killingEquivDual_symm`:
  $`B(H_\lambda, H) = \lambda(H)`.
* {forward}`LieEquiv.IsCartanInvolution.apply_killingEquivDual_symm_pos`: $`\lambda(H_\lambda) > 0`
  for $`\lambda \neq 0`.
* {forward}`LieEquiv.IsCartanInvolution.lie_apply_eq_smul_killingEquivDual_symm`:
  $`[E, \theta E] = B(E, \theta E) H_\lambda` for $`E \in \mathfrak{g}_\lambda`, $`\mathfrak{a}`
  maximal abelian in $`\mathfrak{p}`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §4, Proposition 6.52.
-/

public section

open LieAlgebra LieModule Module

namespace LieEquiv.IsCartanInvolution

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L} {𝔞 : Submodule K L}

/-- *The Killing form as an equivalence $`\mathfrak{a} \simeq \operatorname{Dual}(\mathfrak{a})`*:
for a Cartan involution {lean}`θ` and a subspace {lean}`𝔞` of $`\mathfrak{p}`, the linear
equivalence $`H \mapsto B(H, \cdot)` from {lean}`𝔞` to its dual, where $`B` is the Killing form. Its
inverse sends a functional $`\lambda` on {lean}`𝔞` to the unique $`H_\lambda \in \mathfrak{a}` with
$`B(H_\lambda, H) = \lambda(H)` for all $`H \in \mathfrak{a}`. -/
noncomputable def killingEquivDual (hθ : θ.IsCartanInvolution) (h𝔞 : 𝔞 ≤ θ.cartanP) :
    𝔞 ≃ₗ[K] Dual K 𝔞 :=
  have := hθ.finiteDimensional
  ((killingForm K L).restrict 𝔞).toDual (hθ.nondegenerate_killingForm_restrict h𝔞)

variable (hθ : θ.IsCartanInvolution) (h𝔞 : 𝔞 ≤ θ.cartanP)

/-- {name}`killingEquivDual` sends $`X \in \mathfrak{a}` to $`B(X, \cdot)`. -/
@[simp]
theorem killingEquivDual_apply_apply (X H : 𝔞) :
    hθ.killingEquivDual h𝔞 X H = killingForm K L X H :=
  have := hθ.finiteDimensional
  LinearMap.BilinForm.toDual_def (hθ.nondegenerate_killingForm_restrict h𝔞)

/-- $`B(H_\lambda, H) = \lambda(H)` for $`H \in \mathfrak{a}`. -/
@[simp]
theorem killingForm_killingEquivDual_symm (μ : Dual K 𝔞) (H : 𝔞) :
    killingForm K L ((hθ.killingEquivDual h𝔞).symm μ) H = μ H := by
  rw [← hθ.killingEquivDual_apply_apply h𝔞, LinearEquiv.apply_symm_apply]

/-- $`H_\lambda` is characterized by $`B(H_\lambda, H) = \lambda(H)` for $`H \in \mathfrak{a}`. -/
theorem eq_killingEquivDual_symm_iff (μ : Dual K 𝔞) (X : 𝔞) :
    X = (hθ.killingEquivDual h𝔞).symm μ ↔ ∀ H : 𝔞, killingForm K L X H = μ H := by
  simp [LinearEquiv.eq_symm_apply, LinearMap.ext_iff]

/-- $`\lambda(H_\lambda) = B(H_\lambda, H_\lambda) > 0` for $`\lambda \neq 0`. -/
theorem apply_killingEquivDual_symm_pos {μ : Dual K 𝔞} (hμ : μ ≠ 0) :
    0 < μ ((hθ.killingEquivDual h𝔞).symm μ) := by
  rw [← hθ.killingForm_killingEquivDual_symm h𝔞 μ]
  exact hθ.killingForm_restrict_pos h𝔞 _ ((LinearEquiv.map_ne_zero_iff _).mpr hμ)

/-- *$`[E, \theta E] = B(E, \theta E) H_\lambda`* for $`E \in \mathfrak{g}_\lambda`, when {lean}`𝔞`
is maximal abelian in $`\mathfrak{p}` (Knapp, Prop. 6.52). -/
theorem lie_apply_eq_smul_killingEquivDual_symm (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    {μ : Dual K 𝔞} {E : L} (hE : E ∈ 𝔞.restrictedRootSpace μ) :
    ⁅E, θ E⁆ =
      killingForm K L E (θ E) • ((hθ.killingEquivDual h𝔞.le_cartanP).symm μ : L) := by
  have hθE := apply_mem_restrictedRootSpace_neg h𝔞.le_cartanP hE
  have h0 : ⁅E, θ E⁆ ∈ 𝔞.restrictedRootSpace 0 := by
    simpa using Submodule.lie_mem_restrictedRootSpace hE hθE
  have hp : ⁅E, θ E⁆ ∈ θ.cartanP := by
    rw [mem_cartanP, LieEquiv.map_lie, hθ.involutive E, ← lie_skew]
  have hX : ⁅E, θ E⁆ ∈ 𝔞 := by
    rw [← h𝔞.restrictedRootSpace_zero_inf_cartanP]
    exact Submodule.mem_inf.mpr ⟨h0, hp⟩
  have key : (⟨⁅E, θ E⁆, hX⟩ : 𝔞) =
      (hθ.killingEquivDual h𝔞.le_cartanP).symm (killingForm K L E (θ E) • μ) := by
    rw [eq_killingEquivDual_symm_iff]
    intro H
    -- `killingForm K L` is the abbreviation `traceForm K L L`, so the invariance applies.
    have hH := (Submodule.mem_restrictedRootSpace.mp hθE) H
    rw [traceForm_apply_lie_apply, ← lie_skew, hH]
    simp [mul_comm]
  simpa using congrArg Subtype.val (key.trans (map_smul _ _ _))

end LieEquiv.IsCartanInvolution
