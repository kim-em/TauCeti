/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Cofinite
public import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.Analysis.Normed.Module.Annihilator
import scripts.DocRoles

set_option doc.verso true

/-!
# Spanning $`L^p` by duality

Let $`1 < p < \infty`, let $`H` be a uniformly convex Banach space, such as a Hilbert space, and let
$`S \le L^p(\mu; H)` be a closed subspace of finite codimension, such as the range of a Fredholm
operator. This file shows that $`S` and the span of a set $`T \subseteq L^p(\mu; H)` together span
$`L^p(\mu; H)` as soon as every covector field $`\eta \in L^{p'}(\mu; H^\star)` that annihilates
$`S` and $`T` under the integral pairing $`g \mapsto \int \eta\, g \, d\mu` vanishes almost
everywhere ({forward}`MeasureTheory.Lp.sup_span_eq_top_of_forall_ae_eq_zero`).

This is the functional-analytic half of the usual proof that a universal operator is onto
(McDuff–Salamon, Proposition 3.2.1). Every subspace containing $`S` is closed, so by the Hahn–Banach
theorem it is everything once every continuous functional annihilating it vanishes, and such a
functional is integration against some $`\eta \in L^{p'}(\mu; H^\star)`
({name}`MeasureTheory.Lp.strongDualEquiv`). The remaining half, that a weak cokernel element
vanishes, is the analytic input of each application.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α 𝕜 H : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {μ : Measure α}
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H] [UniformConvexSpace H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Spanning $`L^p` by duality.* For $`1 < p < \infty` and a uniformly convex Banach space
{lean}`H`, a closed subspace {lean}`S` of $`L^p(\mu; H)` of finite codimension and the span of a set
{lean}`T` together span $`L^p(\mu; H)` when every covector field $`\eta \in L^{p'}(\mu; H^\star)`
with $`\int \eta\, g \, d\mu = 0` for all $`g \in S` and all $`g \in T` vanishes almost everywhere.
-/
theorem sup_span_eq_top_of_forall_ae_eq_zero (hp : 1 < p) (hp_top : p ≠ ∞)
    {S : Submodule 𝕜 (Lp H p μ)} (hSc : IsClosed (S : Set (Lp H p μ))) (hSf : S.CoFG)
    {T : Set (Lp H p μ)}
    (h : ∀ η : Lp (StrongDual 𝕜 H) p.conjExponent μ, (∀ g ∈ S, ∫ x, η x (g x) ∂μ = 0) →
      (∀ g ∈ T, ∫ x, η x (g x) ∂μ = 0) → η =ᵐ[μ] 0) :
    S ⊔ Submodule.span 𝕜 T = ⊤ := by
  -- The sum contains the closed subspace `S`, of finite codimension, so it is closed, and it is
  -- everything once every continuous functional annihilating it vanishes.
  have hc : IsClosed ((S ⊔ Submodule.span 𝕜 T : Submodule 𝕜 _) : Set (Lp H p μ)) := by
    have : FiniteDimensional 𝕜 (Lp H p μ ⧸ S) := hSf
    exact Submodule.isClosed_mono_of_finiteDimensional_quotient hSc le_sup_left
  rw [← hc.submodule_topologicalClosure_eq, Submodule.eq_top_iff']
  refine fun f ↦ (Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero _ f).2 fun Λ hΛ ↦ ?_
  -- The functional `Λ` is integration against a covector field `η` in `L^{p'}`, for the conjugate
  -- exponent `p' > 1`.
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have : p.conjExponent.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent hp.le).symm
  set η := (strongDualEquiv 𝕜 μ p.conjExponent p hp hp_top).symm Λ
  have hηΛ (g : Lp H p μ) : ∫ x, η x (g x) ∂μ = Λ g :=
    integral_strongDualEquiv_symm_apply hp hp_top Λ g
  have h0 := h η (fun g hg ↦ (hηΛ g).trans (hΛ g (Submodule.mem_sup_left hg)))
    fun g hg ↦ (hηΛ g).trans (hΛ g (Submodule.mem_sup_right (Submodule.subset_span hg)))
  rw [← hηΛ]
  exact integral_eq_zero_of_ae (h0.mono fun x hx ↦ by simp [hx])

end MeasureTheory.Lp
