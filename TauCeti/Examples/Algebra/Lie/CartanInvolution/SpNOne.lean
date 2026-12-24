/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Symplectic.QuaternionicUnitary.RankOne

set_option doc.verso true

/-!
# Check: the restricted roots of $`\mathfrak{sp}(n, 1)`

For $`n \ge 2`, take $`\mathfrak{sp}(1, n)` =
{lean}`fun n : ℕ => TauCeti.quaternionicUnitaryLieAlgebra Unit (Option (Fin (n - 1)))` applied to
$`n` (isomorphic to $`\mathfrak{sp}(n, 1)` by negating the form) with the Cartan involution
$`\theta(X) = -X^{H}`, and $`\mathfrak{a} = \mathbb{R}H`. Then $`\mathfrak{a}` is maximal abelian in
$`\mathfrak{p}`, $`\Sigma = \{\pm\lambda, \pm 2\lambda\}`, $`m_{\pm\lambda} = 4(n - 1)` and
$`m_{\pm 2\lambda} = 3`.
-/

public section

open LieAlgebra Module

namespace TauCeti.Examples.RestrictedRootSpNOne

variable (n : ℕ) (hn : 2 ≤ n)

/-- `X ↦ -Xᴴ` is a Cartan involution of `𝔰𝔭(1, n)`. -/
example : ((quaternionicUnitaryLieAlgebra Unit (Option (Fin (n - 1)))).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_quaternionicUnitaryLieAlgebra).IsCartanInvolution :=
  isCartanInvolution_restrictNegConjTranspose_quaternionicUnitaryLieAlgebra _ _

/-- `𝔞 = ℝH` is maximal abelian in `𝔭`. -/
example : ((quaternionicUnitaryLieAlgebra Unit (Option (Fin (n - 1)))).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_quaternionicUnitaryLieAlgebra).IsMaximalAbelianInP
      (rankOneSpCartan (Fin (n - 1))) :=
  isMaximalAbelianInP_rankOneSpCartan

include hn in
/-- `Σ = {±λ, ±2λ}` for `𝔰𝔭(n, 1)`, `n ≥ 2`. -/
example : (rankOneSpCartan (Fin (n - 1))).restrictedRoots =
    {rankOneSpRestrictedRoot _, -rankOneSpRestrictedRoot _, (2 : ℝ) • rankOneSpRestrictedRoot _,
      -((2 : ℝ) • rankOneSpRestrictedRoot _)} :=
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  restrictedRoots_rankOneSpCartan

/-- `m_λ = 4(n - 1)`. -/
example : finrank ℝ ((rankOneSpCartan (Fin (n - 1))).restrictedRootSpace
    (rankOneSpRestrictedRoot _)) = 4 * (n - 1) := by
  rw [finrank_restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_one (by simp), Fintype.card_fin]

/-- `m_{-λ} = 4(n - 1)`. -/
example : finrank ℝ ((rankOneSpCartan (Fin (n - 1))).restrictedRootSpace
    (-rankOneSpRestrictedRoot _)) = 4 * (n - 1) := by
  rw [finrank_restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_one (by simp), Fintype.card_fin]

/-- `m_{2λ} = 3`. -/
example : finrank ℝ ((rankOneSpCartan (Fin (n - 1))).restrictedRootSpace
    ((2 : ℝ) • rankOneSpRestrictedRoot _)) = 3 :=
  finrank_restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_four (by simp; norm_num)

/-- `m_{-2λ} = 3`. -/
example : finrank ℝ ((rankOneSpCartan (Fin (n - 1))).restrictedRootSpace
    (-((2 : ℝ) • rankOneSpRestrictedRoot _))) = 3 :=
  finrank_restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_four (by simp; norm_num)

end TauCeti.Examples.RestrictedRootSpNOne
