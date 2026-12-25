/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Pi.BlockTuple
public import TauCeti.LinearAlgebra.Pi.FunLeft
public import TauCeti.NumberTheory.LocalField.SigmaAnalyticCharacter
import TauCeti.LinearAlgebra.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Dimensions of the Levi-block character spaces of the diagonal torus

Let $`K` be a finite extension of $`\mathbb{Q}_p` of degree $`d`, and $`E` a field containing
$`\mathbb{Q}_p` as in {module}`TauCeti.NumberTheory.LocalField.AdditiveCharacter`. Write
$`H = \operatorname{Hom}(K^x, E)` for the continuous additive characters of $`K^x`, of dimension
$`1 + d` over $`E` ({name}`TauCeti.finrank_continuousAddHom_units`), and identify the additive
characters of the diagonal torus $`T(K) = (K^x)^n` of $`\operatorname{GL}_n(K)` with
{forward_lean}`Fin n → H` through $`\psi(t) = \sum_i \psi_i(t_i)`.

This file computes the dimensions of the subspaces of {forward_lean}`Fin n → H` attached to the Levi
subgroups of standard parabolics:

* for $`0 < j < n`, the block tuples at $`j` ({name}`TauCeti.blockTuple`), the characters pulled
  back from the two block determinants of the Levi of the maximal parabolic $`P_j`, have dimension
  $`2 (1 + d)`;
* the constant tuples, the characters $`\psi \circ \det` pulled back from the centre, have dimension
  $`1 + d`;
* for a block map $`b : \operatorname{Fin} n \to \kappa` onto $`r` blocks, the characters smooth up
  to twists by the block determinants,
  $`\operatorname{Hom}_{\mathrm{sm}}(T(K), E) + \sum_i \{\psi_i \circ \det_i\}`, have dimension
  $`n + r d`;
* for an embedding $`\sigma : K \to E`, the locally $`\sigma`-analytic characters of $`T(K)`, the
  tuples of locally $`\sigma`-analytic characters of $`K^x` ({name}`AlgHom.sigmaAnalyticAddHom`),
  that are smooth up to twists by the block determinants have dimension $`n + r`; for a single block
  this is the space
  $`\operatorname{Hom}_{\sigma,g'}(T(K), E) = \operatorname{Hom}_{g'}(T(K), E) \cap \operatorname{Hom}_{\sigma}(T(K), E)`,
  of dimension $`n + 1`. Here $`g' = \mathfrak{sl}_n` is the derived Lie algebra of
  $`\mathfrak{gl}_n`, and $`\operatorname{Hom}_{g'}(T(K), E)`, the characters whose derivative
  vanishes on the trace-zero diagonal matrices, is the single-block case
  $`\operatorname{Hom}_{\mathrm{sm}}(T(K), E) + \{\psi \circ \det\}` of the previous bullet.

## References

* Y. Ding, _p-adic Hodge parameters in the crystabelline representations of $`\operatorname{GL}_n`_,
  Publ. Math. IHÉS 142 (2025), §2.1, Corollary 2.15, §3.1.4 and proof of Theorem 3.21.
-/

public section

open Module Set

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]
  (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FinitePadicExtension K p]
  (E : Type*) [Field E] [Algebra ℚ_[p] E] [TopologicalSpace E] [IsTopologicalRing E]
  [ContinuousSMul ℚ_[p] E] [T2Space E]

/-- For $`0 < j < n`, the characters of the diagonal torus pulled back from the two block
determinants of the Levi of $`P_j` form a space of dimension $`2 (1 + [K : \mathbb{Q}_p])`. -/
theorem finrank_range_blockTuple_continuousAddHom_units {n j : ℕ} (hj₀ : 0 < j) (hjn : j < n) :
    finrank E (LinearMap.range (blockTuple E (continuousAddHom (Additive Kˣ) E E) n j)) =
      2 * (1 + finrank ℚ_[p] K) := by
  rw [finrank_range_blockTuple hj₀ hjn, finrank_continuousAddHom_units p K E]

/-- For $`0 < n`, the characters of the diagonal torus pulled back from the centre form a space of
dimension $`1 + [K : \mathbb{Q}_p]`. -/
theorem finrank_range_const_continuousAddHom_units {n : ℕ} (hn : 0 < n) :
    finrank E (LinearMap.range
      (LinearMap.const : continuousAddHom (Additive Kˣ) E E →ₗ[E] Fin n → _)) =
      1 + finrank ℚ_[p] K := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [LinearMap.finrank_range_const, finrank_continuousAddHom_units p K E]

/-- For a block map $`b : \iota \to \kappa` onto the blocks of a Levi subgroup, the tuples of
continuous characters that are smooth up to tuples constant on each block form a space of dimension
$`\operatorname{card} \iota + \operatorname{card} \kappa \cdot [K : \mathbb{Q}_p]`; for the diagonal
torus of $`\operatorname{GL}_n(K)` and $`r` blocks this is $`n + r [K : \mathbb{Q}_p]`. -/
theorem finrank_pi_ker_addLogDeriv_sup_range_funLeft {ι κ : Type*} [Fintype ι] [Fintype κ]
    {b : ι → κ} (hb : Function.Surjective b) :
    finrank E ↥(Submodule.pi univ (fun _ ↦ LinearMap.ker (addLogDeriv p K E)) ⊔
      LinearMap.range (LinearMap.funLeft E (continuousAddHom (Additive Kˣ) E E) b)) =
      Fintype.card ι + Fintype.card κ * finrank ℚ_[p] K := by
  have := finite_continuousAddHom_units p K E
  rw [Submodule.finrank_pi_sup_range_funLeft _ hb, finrank_ker_addLogDeriv K E,
    finrank_continuousAddHom_units p K E, mul_one, Nat.add_sub_cancel_left]

/-- For an embedding $`\sigma : K \to E` and a block map $`b : \iota \to \kappa` onto the blocks of
a Levi subgroup, the tuples of locally {lean}`σ`-analytic characters that are smooth up to tuples
constant on each block form a space of dimension
$`\operatorname{card} \iota + \operatorname{card} \kappa`. For the diagonal torus of
$`\operatorname{GL}_n(K)` and a single block this is
$`\dim_E \operatorname{Hom}_{\sigma,g'}(T(K), E) = n + 1`, where
$`\operatorname{Hom}_{\sigma,g'}(T(K), E) = \operatorname{Hom}_{g'}(T(K), E) \cap \operatorname{Hom}_{\sigma}(T(K), E)`.
Here $`g' = \mathfrak{sl}_n` is the derived Lie algebra of $`\mathfrak{gl}_n`, and
$`\operatorname{Hom}_{g'}(T(K), E) = \operatorname{Hom}_{\mathrm{sm}}(T(K), E) + \{\psi \circ \det\}`
is the space of characters smooth up to a twist by $`\psi \circ \det`, which for
{forward_lean}`κ = Unit` is the first factor {name (full := Submodule.pi)}`pi`
{name (full := LinearMap.ker)}`ker` ⊔ {name (full := LinearMap.range)}`range`
{name (full := LinearMap.funLeft)}`funLeft` of the statement. -/
theorem finrank_pi_ker_addLogDeriv_sup_range_funLeft_inf_pi_sigmaAnalyticAddHom {ι κ : Type*}
    [Fintype ι] [Fintype κ] {b : ι → κ} (hb : Function.Surjective b) (σ : K →ₐ[ℚ_[p]] E) :
    finrank E ↥((Submodule.pi univ (fun _ ↦ LinearMap.ker (addLogDeriv p K E)) ⊔
      LinearMap.range (LinearMap.funLeft E (continuousAddHom (Additive Kˣ) E E) b)) ⊓
        Submodule.pi univ fun _ ↦ σ.sigmaAnalyticAddHom) =
      Fintype.card ι + Fintype.card κ := by
  have := finite_continuousAddHom_units p K E
  rw [Submodule.pi_sup_range_funLeft_inf_pi σ.ker_addLogDeriv_le_sigmaAnalyticAddHom,
    Submodule.finrank_pi_sup_map_funLeft σ.ker_addLogDeriv_le_sigmaAnalyticAddHom hb,
    finrank_ker_addLogDeriv K E, σ.finrank_sigmaAnalyticAddHom]
  omega

end TauCeti
