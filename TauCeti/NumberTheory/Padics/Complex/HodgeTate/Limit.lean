/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist
import TauCeti.Analysis.Normed.Ring.Ultra
import scripts.DocRoles

set_option doc.verso true

/-!
# Limits of Hodge–Tate jumps under uniform trace readouts

Combining the general ultrametric readout limit theorem
{name}`TendstoUniformly.tendsto_sum_mul_of_isUltrametricDist` (in
{module}`TauCeti.Analysis.Normed.Ring.Ultra`) with cyclotomic twisting of Hodge–Tate jumps yields
convergence and relation transfer for Hodge–Tate jump multiplicities under uniform trace limits:

* {forward}`PadicComplex.tendsto_hodgeTateJump_of_cyclotomic_twist`: specialization to
  {name}`PadicComplex.hodgeTateJump` via
  {name (full := PadicComplex.hodgeTateJump_twist_of_cyclotomic)}`hodgeTateJump_twist_of_cyclotomic`.
* {forward}`PadicComplex.rel_hodgeTateJump_of_cyclotomic_twist`: transfer of multiset relations
  $`(R', R_0)` on Hodge–Tate jumps across a family of embeddings
  $`\gamma : \alpha \to (K \to \mathbb{C}_p)` of ring homomorphisms from $`K` to $`\mathbb{C}_p`.
* {forward}`PadicComplex.hasHodgeTateJumps_of_tendsto_hodgeTateJump`: constancy of
  {name}`PadicComplex.HasHodgeTateJumps` along weighted limits with weights summing to $`1`.

## References

* L. Berger, _Limites de représentations cristallines_, Compositio Math. 140 (2004), 1473–1498;
  T. Liu, _Torsion p-adic Galois representations and a conjecture of Fontaine_, Ann. Sci. ENS 40
  (2007), 633–674; P. Wake and C. Wang-Erickson, _Deformation conditions for pseudorepresentations_,
  Forum Math. Sigma 7 (2019).
* Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), [src/Lib/PadicHodge/Limit/TraceLimit.lean][TraceLimit] (the source's lemma
  [New.GaloisRep.IsTraceLimit.tendsto\_jump][TraceLimit-612], the source's lemma
  [New.GaloisRep.IsTraceLimit.jumpsRelAt][TraceLimit-671]).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[TraceLimit]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Limit/TraceLimit.lean
[TraceLimit-612]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Limit/TraceLimit.lean#L612
[TraceLimit-671]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Limit/TraceLimit.lean#L671
-/

public section

open Filter Topology

namespace PadicComplex

section CyclotomicTwistLimit

variable {p : ℕ} [Fact p.Prime] {Γ K A I V : Type*} [Monoid Γ] [SeminormedCommRing K]
  [AddCommMonoid V] [Module K V] {ι : I → Type*} [∀ η, Fintype (ι η)]
  {W : (η : I) → ι η → Type*} [∀ η i, AddCommMonoid (W η i)] [∀ η i, Module K (W η i)]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {F : Filter I}
  {r r' : Representation K Γ V} {ρ ρ' : (η : I) → (i : ι η) → Representation K Γ (W η i)}
  {a : (η : I) → ι η → K} {tr : A → K} {tr_approx : (η : I) → ι η → A → K}

/-- Weighted Hodge–Tate jumps converge along {lean}`F` when cyclotomic twists {lean}`r'` and
$`\rho' \eta i` (by a scalar $`b : \Gamma \to K` matching $`\operatorname{twist}(c)` near $`1`) have
their shifted jumps at $`w - c` uniformly read out along an isometric {lean}`γ : K →+* ℂ_[p]` from
uniformly convergent weighted traces. -/
theorem tendsto_hodgeTateJump_of_cyclotomic_twist {S : I → Type*} [∀ η, Fintype (S η)]
    {γ : K →+* ℂ_[p]} (hγ : ∀ x : K, ‖γ x‖ = ‖x‖) (b : Γ → K) (c : ℤ)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (b g) = twist c (j g).toRingEquiv)
    (h_twist_r : ∀ x : V, ∀ᶠ g in comap j (𝓝 1), r' g x = b g • r g x)
    (h_twist_ρ : ∀ η i (x : W η i), ∀ᶠ g in comap j (𝓝 1), ρ' η i g x = b g • ρ η i g x)
    (h_conv : TendstoUniformly (fun η y ↦ ∑ i : ι η, a η i * tr_approx η i y) tr F)
    (w : ℤ) (t : ℂ_[p]) (y : (η : I) → S η → A) (z : (η : I) → S η → ℂ_[p])
    (hz : ∀ᶠ η in F, ∀ s : S η, ‖z η s‖ ≤ 1)
    (hc : ∀ᶠ η in F,
      (hodgeTateJump j r' γ (w - c) : ℂ_[p]) = t * ∑ s : S η, z η s * γ (tr (y η s)))
    (hc_approx : ∀ᶠ η in F, ∀ i : ι η,
      (hodgeTateJump j (ρ' η i) γ (w - c) : ℂ_[p]) =
        t * ∑ s : S η, z η s * γ (tr_approx η i (y η s))) :
    Tendsto (fun η : I ↦ ∑ i : ι η, a η i * (hodgeTateJump j (ρ η i) γ w : K)) F
      (nhds (hodgeTateJump j r γ w : K)) := by
  have hr_eq := hodgeTateJump_twist_of_cyclotomic b c h_char h_twist_r w
  have hρ_eq := fun η i ↦ hodgeTateJump_twist_of_cyclotomic b c h_char (h_twist_ρ η i) w
  exact h_conv.tendsto_sum_mul_of_isUltrametricDist hγ t y z hz
    (hc.mono fun η hη ↦ by simpa only [hr_eq, map_natCast] using hη)
    (hc_approx.mono fun η hη i ↦ by simpa only [hρ_eq η i, map_natCast] using hη i)

/-- Relation transfer for Hodge–Tate jumps across embeddings {lean}`γ : α → (K →+* ℂ_[p])`: if the
jumps of each $`\rho \eta i` are {lean}`R'`-related to $`J' \eta i`, the cyclotomic-twisted jumps
admit uniform trace readouts, and $`(R', R_0)` passes to weighted limits along {lean}`F`, then the
jumps of {lean}`r` are {lean}`R₀`-related to {lean}`J`. -/
theorem rel_hodgeTateJump_of_cyclotomic_twist {α : Type*} {γ : α → (K →+* ℂ_[p])}
    (hγ : ∀ τ (x : K), ‖γ τ x‖ = ‖x‖) (b : Γ → K) (c : ℤ)
    (h_char : ∀ τ, ∀ᶠ g in comap j (𝓝 1), γ τ (b g) = twist c (j g).toRingEquiv)
    (h_twist_r : ∀ x : V, ∀ᶠ g in comap j (𝓝 1), r' g x = b g • r g x)
    (h_twist_ρ : ∀ η i (x : W η i), ∀ᶠ g in comap j (𝓝 1), ρ' η i g x = b g • ρ η i g x)
    (h_conv : TendstoUniformly (fun η y ↦ ∑ i : ι η, a η i * tr_approx η i y) tr F)
    {S : α → ℤ → I → Type*} [∀ τ u η, Fintype (S τ u η)]
    (t : α → ℤ → ℂ_[p]) (y : ∀ τ u (η : I), S τ u η → A) (z : ∀ τ u (η : I), S τ u η → ℂ_[p])
    (hz : ∀ τ u, ∀ᶠ η in F, ∀ s : S τ u η, ‖z τ u η s‖ ≤ 1)
    (hc : ∀ τ u, ∀ᶠ η in F, (hodgeTateJump j r' (γ τ) (u - c) : ℂ_[p]) =
      t τ u * ∑ s : S τ u η, z τ u η s * γ τ (tr (y τ u η s)))
    (hc_approx : ∀ τ u, ∀ᶠ η in F, ∀ i : ι η, (hodgeTateJump j (ρ' η i) (γ τ) (u - c) : ℂ_[p]) =
      t τ u * ∑ s : S τ u η, z τ u η s * γ τ (tr_approx η i (y τ u η s)))
    {R₀ R' : ℕ → ℕ → Prop} {J : α → Multiset ℤ} {J' : (η : I) → ι η → α → Multiset ℤ}
    (h_jump : ∀ η i τ u, R' ((J' η i τ).count u) (hodgeTateJump j (ρ η i) (γ τ) u))
    (h_rel : ∀ (τ : α) (u : ℤ) (x : (η : I) → ι η → ℕ) (n : ℕ),
      (∀ η i, R' ((J' η i τ).count u) (x η i)) →
      Tendsto (fun η : I ↦ ∑ i : ι η, a η i * (x η i : K)) F (nhds (n : K)) →
      R₀ ((J τ).count u) n) :
    ∀ τ u, R₀ ((J τ).count u) (hodgeTateJump j r (γ τ) u) :=
  fun τ u ↦ h_rel τ u _ _ (fun η i ↦ h_jump η i τ u)
    (tendsto_hodgeTateJump_of_cyclotomic_twist (hγ τ) b c (h_char τ) h_twist_r h_twist_ρ h_conv
      u (t τ u) (y τ u) (z τ u) (hz τ u) (hc τ u) (hc_approx τ u))

end CyclotomicTwistLimit

/-- If every $`\rho \eta i` has Hodge–Tate jump multiset {lean}`J`, the weights
{lean}`fun η => ∑ i, a η i` converge to $`1` along a nontrivial filter {lean}`F`, and weighted jumps
converge to those of {lean}`r` in a Hausdorff characteristic-zero topological semiring {lean}`K`,
then {lean}`r` has Hodge–Tate jump multiset {lean}`J`. -/
theorem hasHodgeTateJumps_of_tendsto_hodgeTateJump
    {p : ℕ} [Fact p.Prime] {Γ K I V : Type*} [Monoid Γ]
    [CommSemiring K] [TopologicalSpace K] [T2Space K] [ContinuousMul K] [CharZero K]
    [AddCommMonoid V] [Module K V] {ι : I → Type*} [∀ η, Fintype (ι η)]
    {W : (η : I) → ι η → Type*} [∀ η i, AddCommMonoid (W η i)] [∀ η i, Module K (W η i)]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {F : Filter I} [F.NeBot] {γ : K →+* ℂ_[p]}
    {r : Representation K Γ V} {ρ : (η : I) → (i : ι η) → Representation K Γ (W η i)}
    {a : (η : I) → ι η → K} {J : Multiset ℤ} (hJ : ∀ η i, HasHodgeTateJumps j (ρ η i) γ J)
    (ha : Tendsto (fun η : I ↦ ∑ i : ι η, a η i) F (nhds (1 : K)))
    (h_tendsto : ∀ w : ℤ,
      Tendsto (fun η : I ↦ ∑ i : ι η, a η i * (hodgeTateJump j (ρ η i) γ w : K)) F
        (nhds (hodgeTateJump j r γ w : K))) :
    HasHodgeTateJumps j r γ J := by
  rw [hasHodgeTateJumps_iff]
  intro w
  have h_const : Tendsto (fun η : I ↦ ∑ i : ι η, a η i * (hodgeTateJump j (ρ η i) γ w : K)) F
      (nhds (J.count w : K)) := by
    have h1 : (fun η : I ↦ ∑ i : ι η, a η i * (hodgeTateJump j (ρ η i) γ w : K)) =
        fun η : I ↦ (∑ i : ι η, a η i) * (J.count w : K) := by
      funext η
      simp_rw [(hasHodgeTateJumps_iff (j := j) (ρ := ρ η _) (γ := γ) (J := J)).mp (hJ η _) w,
        ← Finset.sum_mul]
    rw [h1]
    simpa only [one_mul] using ha.mul_const (J.count w : K)
  exact Nat.cast_injective (tendsto_nhds_unique (h_tendsto w) h_const)

end PadicComplex
