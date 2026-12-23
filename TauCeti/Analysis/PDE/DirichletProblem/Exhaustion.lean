/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Normed.Operator.Coercive
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dirichlet problem along an exhaustion of the domain

Let $`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` be a divergence-form operator
whose energy form $`B` is bounded and coercive on $`H^1_0(\Omega)`, with $`C \|w\|^2 \le B(w, w)`,
and let $`\mathcal{l} \in H^{-1}(\Omega)`. The same coercivity constant works on every open
$`U \subseteq \Omega`, because zero extension $`H^1_0(U) \to H^1_0(\Omega)` is an isometry that
preserves the energy, so the Dirichlet problem $`L w = \mathcal{l}` on $`U`, tested against
$`H^1_0(U)` through zero extension, also has a unique weak solution. This file compares it with the
solution $`u` on $`\Omega`.

The zero extension of $`w` is the Galerkin approximation of $`u` in the closed subspace of
$`H^1_0(\Omega)` formed by the zero extensions of $`H^1_0(U)`:
$`B(u - w, v) = \mathcal{l}(v) - \mathcal{l}(v) = 0` for every such $`v`. Céa's lemma
({name}`LinearMap.norm_sub_le_div_mul_norm_sub`) therefore gives

$`\|u - w\| \le \|B\| / C \cdot \|u - v\|` for every $`v \in H^1_0(U)`,

with $`\|B\|` the norm of $`B` on $`H^1(\Omega)` and $`v`, $`w` identified with their zero
extensions ({forward}`TauCeti.PDE.norm_sub_extendByZeroL_le_of_forall_energyFormH1_eq`). Along an
increasing family of open sets $`U k` covering $`\Omega`, the zero extensions of the spaces
$`H^1_0(U k)` are dense in $`H^1_0(\Omega)` ({name}`TauCeti.W1p0.dense_iUnion_range_extendByZeroL`),
so the solutions on $`U k` converge to $`u` in $`H^1_0(\Omega)`
({forward}`TauCeti.PDE.tendsto_extendByZeroL_of_forall_energyFormH1_eq`). No boundedness or
regularity of $`\Omega` or of the $`U k` is used beyond the coercivity of $`B` on $`H^1_0(\Omega)`.

For an $`L^2` datum $`f` the problems on $`U k` have the datum $`f` restricted to $`U k`
({forward}`TauCeti.PDE.tendsto_extendByZeroL_of_isWeakSolutionDirichlet`). For instance, for
$`L = -\Delta + \lambda` with $`\lambda > 0` on $`\Omega = \mathbb{R}^n`, whose energy form is
coercive on $`H^1(\mathbb{R}^n)`
({name}`TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_mass_lower_bound`), and an
exhaustion of $`\mathbb{R}^n` by balls, the weak solutions of $`(\lambda - \Delta) w = f` on the
balls with zero boundary values, extended by zero, converge in $`H^1(\mathbb{R}^n)` to the weak
solution of $`(\lambda - \Delta) u = f` on $`\mathbb{R}^n`. This is the stationary half of the
comparison between the heat flows of bounded domains with the Dirichlet condition and the heat flow
of $`\mathbb{R}^n`, as the domains exhaust $`\mathbb{R}^n`.

## Main declarations

* {forward}`TauCeti.PDE.dirichletForcing_extendByZeroL`: the $`L^2` forcing functional tested
  against a zero extension is the integral over the smaller set.
* {forward}`TauCeti.PDE.norm_sub_extendByZeroL_le_of_forall_energyFormH1_eq`: Céa's estimate
  comparing the solutions on $`U \subseteq \Omega` and on $`\Omega`.
* {forward}`TauCeti.PDE.tendsto_extendByZeroL_of_forall_energyFormH1_eq`: convergence of the
  solutions along an exhaustion, for data in $`H^{-1}(\Omega)`.
* {forward}`TauCeti.PDE.tendsto_extendByZeroL_of_isWeakSolutionDirichlet`: the same for data in
  $`L^2(\Omega)`.

## References

* J. Céa, _Approximation variationnelle des problèmes aux limites_, Ann. Inst. Fourier 14 (1964),
  345–444.
* L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 6.2.
-/

public section

namespace TauCeti

namespace PDE

open Filter MeasureTheory Set TopologicalSpace Topology

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega U : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {C : ℝ}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
-- The shortcut instances of the energy-form file, so that the operator norm of the bundled
-- energy form `TauCeti.PDE.energyFormH1L` is found by instance search.
attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

/-- *The $`L^2` forcing functional on a zero extension.* For open sets $`U \subseteq \Omega`,
$`f \in L^2(\Omega)` and $`v \in H^1_0(U)`, testing {lean}`f` against the zero extension of
{lean}`v` to $`\Omega` is integrating $`f v` over {lean}`U`. -/
theorem dirichletForcing_extendByZeroL (hU : U ≤ Omega) (f : Lp ℝ 2 (mu.restrict Omega))
    (v : W1p0 mu U 2) :
    dirichletForcing f (W1p0.extendByZeroL hU v) =
      ∫ x in U, f x * W1p.value (v : W1p mu U 2) x ∂mu := by
  rw [dirichletForcing_apply_eq_setIntegral, W1p0.value_extendByZeroL]
  exact setIntegral_extendByZeroLpₗᵢ ℝ _ _ (fun x y => f x * y) (fun _ => mul_zero _) _

/-- *Céa's estimate for the Dirichlet problem on a smaller domain.* Let the energy form $`B` of
$`(a, b, c)` satisfy $`C \|w\|^2 \le B(w, w)` on $`H^1_0(\Omega)` with $`C > 0`, let
$`u \in H^1_0(\Omega)` solve $`B(u, v) = \mathcal{l}(v)` for every $`v \in H^1_0(\Omega)`, and for
an open $`U \subseteq \Omega` let $`w \in H^1_0(U)` solve $`B(w, v) = \mathcal{l}(v)` for every
$`v \in H^1_0(U)`, both {lean}`v` and {lean}`w` extended by zero to $`\Omega`. Then, for every
$`v \in H^1_0(U)`,

$`\|u - w\| \le \|B\| / C \cdot \|u - v\|`,

where $`\|B\|` is the norm of the energy form as a bounded bilinear form on $`H^1(\Omega)`. So the
solution on {lean}`U` approximates {lean}`u` as well as $`H^1_0(U)` does, up to the factor
$`\|B\| / C`. -/
theorem norm_sub_extendByZeroL_le_of_forall_energyFormH1_eq
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hC : 0 < C)
    (hlower : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    {ℓ : StrongDual ℝ (W1p0 mu Omega 2)} {u : W1p0 mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      ℓ v)
    (hU : U ≤ Omega) {w : W1p0 mu U 2}
    (hw : ∀ v : W1p0 mu U 2, energyFormH1 a b c (w : W1p mu U 2) (v : W1p mu U 2) =
      ℓ (W1p0.extendByZeroL hU v))
    (v : W1p0 mu U 2) :
    ‖u - W1p0.extendByZeroL hU w‖ ≤
      ‖energyFormH1L hcoeff‖ / C * ‖u - W1p0.extendByZeroL hU v‖ := by
  refine (energyFormH1L0 hcoeff).toLinearMap₁₂.norm_sub_le_div_mul_norm_sub hC
    (fun x ↦ by
      rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, energyFormH1L0_apply, mul_assoc,
        ← sq]
      exact hlower x)
    (fun x y ↦ by
      rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, energyFormH1L0_apply,
        ← energyFormH1L_apply hcoeff, ← Submodule.norm_coe x, ← Submodule.norm_coe y]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        ((energyFormH1L hcoeff).le_opNorm₂ _ _)))
    (S := LinearMap.range (W1p0.extendByZeroL (mu := mu) (p := 2) hU).toLinearMap)
    ⟨w, rfl⟩ ⟨v, rfl⟩ ?_
  rintro _ ⟨y, rfl⟩
  simp only [ContinuousLinearMap.coe_coe, map_sub, LinearMap.sub_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, energyFormH1L0_apply, hu,
    energyFormH1_extendByZeroL, hw, sub_self]

/-- *The Dirichlet problem along an exhaustion.* Let the energy form $`B` of $`(a, b, c)` be
coercive on $`H^1_0(\Omega)` and let $`u \in H^1_0(\Omega)` solve $`B(u, v) = \mathcal{l}(v)` for
every $`v \in H^1_0(\Omega)`. Let $`U k \subseteq \Omega` be a monotone family of open sets, indexed
by a directed order, that covers $`\Omega`, and let $`w k \in H^1_0(U k)` solve
$`B(w k, v) = \mathcal{l}(v)` for every $`v \in H^1_0(U k)`, extended by zero to $`\Omega`. Then the
zero extensions of the $`w k` converge to {lean}`u` in $`H^1_0(\Omega)`.

The solutions $`w k` exist and are unique by Lax–Milgram, since coercivity passes to smaller
domains ({name}`TauCeti.PDE.isCoercive_energyFormH1L0_of_domain_le`). -/
theorem tendsto_extendByZeroL_of_forall_energyFormH1_eq {κ : Type*} [Preorder κ]
    [IsDirectedOrder κ] [Nonempty κ]
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    {ℓ : StrongDual ℝ (W1p0 mu Omega 2)} {u : W1p0 mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      ℓ v)
    {U : κ → Opens (EuclideanSpace ℝ ι)} (hmono : Monotone U) (hU : ∀ k, U k ≤ Omega)
    (hcover : (Omega : Set (EuclideanSpace ℝ ι)) ⊆ ⋃ k, (U k : Set (EuclideanSpace ℝ ι)))
    {w : ∀ k, W1p0 mu (U k) 2}
    (hw : ∀ k, ∀ v : W1p0 mu (U k) 2,
      energyFormH1 a b c (w k : W1p mu (U k) 2) (v : W1p mu (U k) 2) =
        ℓ (W1p0.extendByZeroL (hU k) v)) :
    Tendsto (fun k ↦ W1p0.extendByZeroL (hU k) (w k)) atTop (𝓝 u) := by
  obtain ⟨C, hC, hle⟩ := hcoercive
  have hlower : ∀ x : W1p0 mu Omega 2,
      C * ‖x‖ ^ 2 ≤ energyFormH1 a b c (x : W1p mu Omega 2) (x : W1p mu Omega 2) := fun x ↦ by
    rw [sq, ← mul_assoc, ← energyFormH1L0_apply hcoeff]; exact hle x
  have hK : 0 ≤ ‖energyFormH1L hcoeff‖ / C := by positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have harith : ∀ K : ℝ, 0 ≤ K → K * (ε / (K + 1)) < ε := fun K hK ↦ by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  -- Approximate `u` by a zero extension from one `U k₀`; it stays one from every larger `U k`.
  obtain ⟨y, hy, hdist⟩ := (W1p0.dense_iUnion_range_extendByZeroL hmono.directed_le hU
    hcover).exists_dist_lt u
      (div_pos hε (by positivity : (0 : ℝ) < ‖energyFormH1L hcoeff‖ / C + 1))
  obtain ⟨k₀, v, rfl⟩ := mem_iUnion.1 hy
  filter_upwards [eventually_ge_atTop k₀] with k hk
  have hv : W1p0.extendByZeroL (hU k) (W1p0.extendByZeroL (hmono hk) v) =
      W1p0.extendByZeroL (hU k₀) v := W1p0.extendByZeroL_extendByZeroL _ _ v
  have hcea := norm_sub_extendByZeroL_le_of_forall_energyFormH1_eq hcoeff hC hlower hu (hU k)
    (hw k) (W1p0.extendByZeroL (hmono hk) v)
  rw [hv] at hcea
  rw [dist_eq_norm] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
  calc ‖u - W1p0.extendByZeroL (hU k) (w k)‖
      ≤ ‖energyFormH1L hcoeff‖ / C * ‖u - W1p0.extendByZeroL (hU k₀) v‖ := hcea
    _ ≤ ‖energyFormH1L hcoeff‖ / C * (ε / (‖energyFormH1L hcoeff‖ / C + 1)) :=
        mul_le_mul_of_nonneg_left hdist.le hK
    _ < ε := harith _ hK

/-- *The Dirichlet problem with an $`L^2` datum along an exhaustion.* Let the energy form of
$`(a, b, c)` be coercive on $`H^1_0(\Omega)`, let $`f \in L^2(\Omega)` and let
$`u \in H^1_0(\Omega)` be the weak solution of $`L u = f` in $`\Omega`, $`u = 0` on
$`\partial\Omega`. Let $`U k \subseteq \Omega` be a monotone family of open sets, indexed by a
directed order, that covers $`\Omega`, and let $`w k \in H^1_0(U k)` be the weak solution of
$`L w = f` in $`U k`, $`w = 0` on $`\partial(U k)`: $`B(w k, v) = \int_{U k} f v` for every
$`v \in H^1_0(U k)`. Then the zero extensions of the $`w k` converge to {lean}`u` in
$`H^1_0(\Omega)`. -/
theorem tendsto_extendByZeroL_of_isWeakSolutionDirichlet {κ : Type*} [Preorder κ]
    [IsDirectedOrder κ] [Nonempty κ]
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (hu : IsWeakSolutionDirichlet a b c f u)
    {U : κ → Opens (EuclideanSpace ℝ ι)} (hmono : Monotone U) (hU : ∀ k, U k ≤ Omega)
    (hcover : (Omega : Set (EuclideanSpace ℝ ι)) ⊆ ⋃ k, (U k : Set (EuclideanSpace ℝ ι)))
    {w : ∀ k, W1p0 mu (U k) 2}
    (hw : ∀ k, ∀ v : W1p0 mu (U k) 2,
      energyFormH1 a b c (w k : W1p mu (U k) 2) (v : W1p mu (U k) 2) =
        ∫ x in U k, f x * W1p.value (v : W1p mu (U k) 2) x ∂mu) :
    Tendsto (fun k ↦ W1p0.extendByZeroL (hU k) (w k)) atTop (𝓝 u) :=
  tendsto_extendByZeroL_of_forall_energyFormH1_eq hcoeff hcoercive
    hu.energyFormH1_eq_dirichletForcing hmono hU hcover fun k v ↦
      (hw k v).trans (dirichletForcing_extendByZeroL (hU k) f v).symm

end PDE

end TauCeti
