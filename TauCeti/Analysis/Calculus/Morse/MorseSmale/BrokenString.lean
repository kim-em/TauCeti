/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MorseSmale.MetricVariation
import scripts.DocRoles

set_option doc.verso true

/-!
# Universal surjectivity along a broken string, with endpoint matching

Let $`f` be a $`C^2` function on a finite-dimensional real inner product space $`E`, and let
$`\gamma 0, \ldots, \gamma n` be negative gradient trajectories, $`\gamma j` running from a critical
point $`p(j)` at $`-\infty` to a critical point $`q(j)` at $`+\infty`. When $`f` is Morse–Bott, the
critical points lie on critical manifolds, and a *broken string* is such a family with
$`q(j) = p(j + 1)`: consecutive pieces meet at a point of the intermediate critical manifold
$`C(j + 1)`, whose tangent space is $`T_{q(j)} C(j + 1) = \ker \operatorname{Hess} f(q(j))`. The
spaces of broken strings are the iterated fibre products
$`\mathcal{M}(C(0), C(1)) \times_{C(1)} \mathcal{M}(C(1), C(2)) \times_{C(2)} \cdots` of the spaces
of trajectories between consecutive critical manifolds, over the endpoint maps.

Along each piece the linearized trajectory equation is studied on spaces weighted by $`\exp(w, j)`,
with free endpoint variables $`v(j, 0) \in \ker \operatorname{Hess} f(p(j))` at $`-\infty` and
$`v(j, 1) \in \ker \operatorname{Hess} f(q(j))` at $`+\infty`, which record the motion of the ends
inside the critical manifolds. The extended operator $`L(j)` is
$`\operatorname{coprod}(\operatorname{trajectoryOperator}(\operatorname{AL}(j)), \operatorname{endTailL}(w(j), \chi(j), \operatorname{id}_{E}, \operatorname{Hess} f \circ \gamma(j)))`,
with $`\operatorname{AL}(j)` the class of
$`\operatorname{Hess} f(\gamma(j)) - c(j) \cdot \operatorname{id}`
({name}`TauCeti.WeakDerivStep.endTailL`). Varying the metric by a field $`H` of symmetric operators
adds the metric variation $`\exp(w(j)) \cdot H(\gamma(j))(\nabla f(\gamma(j)))` along each piece
({name}`TauCeti.metricVariations`). The linearization of the fibre product additionally carries the
*matching map* $`v \mapsto (v j 1 - v (j + 1) 0)_j`, valued in $`\prod_j T_{q(j)} C(j + 1)`, the
derivative of the conditions $`\gamma j (+\infty) = \gamma (j + 1) (-\infty)`.

This file proves that *one metric variation, localized in disjoint windows at regular levels of
the pieces, makes the universal linearization of the whole broken string onto, matching map
included*. Precisely:

* the free endpoint variables can be prescribed arbitrarily: for every family $`v` of free variables
  and every family $`g` of paths in $`L^2(\mathbb{R}, E)`, there are one field $`H` and paths
  $`\xi j` with $`g(j) - L(j)(\xi(j), v(j)) = \exp(w(j)) \cdot H(\gamma(j))(\nabla f(\gamma(j)))`
  for every piece ({forward}`TauCeti.exists_forall_exists_sub_coprod_endTailL_ae_eq`). With
  $`g = 0`, the free endpoint variables of the kernel of the universal linearization take every
  value: the endpoint map of the universal trajectory space is a submersion;
* hence the matching map can be prescribed together with the equations: for every family $`z(j)` of
  vectors of $`T_{q j} C (j + 1)` there are such $`H` and $`\xi`, and free variables $`v` with
  $`v(j, 1) - v(j + 1, 0) = z(j)`
  ({forward}`TauCeti.exists_forall_sub_eq_and_exists_sub_coprod_endTailL_ae_eq`). This is the
  surjectivity of the universal linearization of the iterated fibre product, the input to the
  Sard–Smale theorem for the simultaneous transversality of all of them.

The windows must be avoided by the other pieces. As in
{name}`TauCeti.exists_forall_sub_ae_eq_of_forall_mem_nhds_range_sup_metricVariations_eq_top`, this
holds when the ranges of values $`[f(q(j)), f(p(j))]` of the pieces overlap at most at their ends,
and for a broken string this follows from the matching of the ends, since $`f` decreases along each
piece ({name}`TauCeti.le_or_le_of_forall_castSucc_eq_succ`).

Along each piece, the weighted trajectory operator without free variables already spans
$`L^2(\mathbb{R}, E)` together with the metric variations localized near a regular point
({name}`TauCeti.range_trajectoryOperator_sub_smul_id_sup_metricVariations_eq_top`), so the end tails
of any prescribed free variables can be moved to the right-hand side; the windows of the pieces are
disjoint, so one field serves them all.

## Main results

* {forward}`TauCeti.exists_forall_exists_sub_coprod_endTailL_ae_eq`: one localized metric variation
  makes the universal linearization onto with arbitrarily prescribed free endpoint variables.
* {forward}`TauCeti.exists_forall_sub_eq_and_exists_sub_coprod_endTailL_ae_eq`: the universal
  linearization of the iterated fibre product, with its matching map, is onto.

## References

* M. Schwarz, _Morse Homology_, Progress in Mathematics *111*, Birkhäuser, 1993, Chapter 2
  (transversality of the universal section by variations of the metric).
* A. Banyaga and D. E. Hurtubise, _Cascades and perturbed Morse–Bott functions_, Algebr. Geom.
  Topol. *13* (2013), 237–275, arXiv:1110.4609, Definitions 10–11 and Lemma 12 (transversality of
  the fibre products of Morse–Bott trajectory spaces over the endpoint maps).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ}

local notation "μ⊤" => volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)

/-- *Prescribed free endpoint variables along a broken string.* Let {lean}`f` be a $`C^2` function
on a finite-dimensional real inner product space, and $`\gamma j`, for $`j` in a finite type,
negative gradient trajectories from critical points $`p(j)` at $`-\infty` to critical points $`q(j)`
at $`+\infty`, possibly degenerate, whose ranges of values $`[f(q(j)), f(p(j))]` overlap at most at
their ends, as for the pieces of a broken string
({name}`TauCeti.le_or_le_of_forall_castSucc_eq_succ`). Along each piece take the operator
$`\xi \mapsto \xi' + (\operatorname{Hess} f(\gamma(j)) - c(j))\,\xi` on the spaces weighted by
$`\exp(w(j))`, with slopes $`c(j)` tending to non-eigenvalues of the Hessians at the ends, extended
by finitely many spaces $`K(j, i)` of free variables through cutoffs $`\chi j i`; for a Morse–Bott
broken string these are $`\ker \operatorname{Hess} f(p(j))` at $`-\infty` and
$`\ker \operatorname{Hess} f(q(j))` at $`+\infty`.

Then for neighbourhoods $`U(j)` of regular points $`\gamma(j)(s_0(j))`, every family {lean}`g` of
paths in $`L^2(\mathbb{R}, E)` and every family {lean}`v` of free variables, there is one smooth
compactly supported field $`H` of symmetric operators, supported in the windows
$`U(j) \cap f^{-1}(f(q(j)), f(p(j)))`, such that for every piece some path $`\xi` solves
$`g(j) - L(j)(\xi, v(j)) = \exp(w(j)) \cdot H(\gamma(j))(\nabla f(\gamma(j)))`, where $`L(j)` is the
extended operator. So the universal linearization along all pieces at once, by one metric variation,
is onto even when the free variables are prescribed; for $`g = 0` this says that the free endpoint
variables of its kernel take every value. -/
theorem exists_forall_exists_sub_coprod_endTailL_ae_eq {ι : Type*} [Finite ι]
    (hf : ContDiff ℝ 2 f) {γ : ι → ℝ → E} (hγ : ∀ j, IsIntegralCurve (γ j) (fun _ x ↦ -∇ f x))
    {p q : ι → E} (hbot : ∀ j, Tendsto (γ j) atBot (𝓝 (p j)))
    (htop : ∀ j, Tendsto (γ j) atTop (𝓝 (q j)))
    (hlevel : ∀ i j, i ≠ j → f (p j) ≤ f (q i) ∨ f (p i) ≤ f (q j))
    {s₀ : ι → ℝ} (hcrit : ∀ j, ∇ f (γ j (s₀ j)) ≠ 0)
    {c : ι → ℝ → ℝ} (hc : ∀ j, Continuous (c j)) {δminus δplus : ι → ℝ}
    (hcbot : ∀ j, Tendsto (c j) atBot (𝓝 (δminus j)))
    (hctop : ∀ j, Tendsto (c j) atTop (𝓝 (δplus j)))
    (hδminus : ∀ j, ¬Module.End.HasEigenvalue (hessianOperator f (p j) : E →ₗ[ℝ] E) (δminus j))
    (hδplus : ∀ j, ¬Module.End.HasEigenvalue (hessianOperator f (q j) : E →ₗ[ℝ] E) (δplus j))
    {w : ι → ℝ → ℝ} (hw : ∀ j, Continuous (w j))
    {AL : ι → Lp (E →L[ℝ] E) ∞ (μ⊤)}
    (hAL : ∀ j, AL j =ᵐ[μ⊤]
      fun s ↦ hessianOperator f (γ j s) - c j s • ContinuousLinearMap.id ℝ E)
    {κ : ι → Type*} [∀ j, Fintype (κ j)] {χ : ∀ j, κ j → ℝ → ℝ} {K : ∀ j, κ j → Submodule ℝ E}
    (hmem : ∀ j i, ∀ v ∈ K j i,
      MemLp (endTail (w j) (χ j i) (.id ℝ E) (fun s ↦ hessianOperator f (γ j s)) v) 2)
    {U : ι → Set E} (hU : ∀ j, U j ∈ 𝓝 (γ j (s₀ j)))
    (g : ι → Lp E 2 (μ⊤)) (v : ∀ j, Π i, K j i) :
    ∃ H : E → E →L[ℝ] E, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      tsupport H ⊆ ⋃ j, U j ∩ f ⁻¹' Ioo (f (q j)) (f (p j)) ∧ (∀ y, IsSelfAdjoint (H y)) ∧
      ∀ j, ∃ ξ, g j - ((WeakDerivStep.trajectoryOperator (p := 2) (AL j)).coprod
        (WeakDerivStep.endTailL (w j) (χ j) (.id ℝ E) (fun s ↦ hessianOperator f (γ j s))
          (hmem j))) (ξ, v j) =ᵐ[μ⊤]
        fun s ↦ Real.exp (w j s) • H (γ j s) (∇ f (γ j s)) := by
  -- Move the end tails of the prescribed free variables to the right-hand side, and solve with
  -- the weighted operators without free variables, which span `L²` with the metric variations.
  obtain ⟨ξ, H, hHs, hHc, hHU, hHsa, hH⟩ :=
    exists_forall_sub_ae_eq_of_forall_mem_nhds_range_sup_metricVariations_eq_top
      (hf.differentiable (by norm_num)) hγ hbot htop hlevel hcrit
      (fun j ↦ (WeakDerivStep.trajectoryOperator (p := 2) (AL j)).toLinearMap)
      (fun j V hV ↦ range_trajectoryOperator_sub_smul_id_sup_metricVariations_eq_top hf (hγ j)
        (hbot j) (htop j) (hc j) (hcbot j) (hctop j) (hδminus j) (hδplus j) (hw j) (hAL j) hV
        (hcrit j))
      hU fun j ↦ g j - WeakDerivStep.endTailL (w j) (χ j) (.id ℝ E)
        (fun s ↦ hessianOperator f (γ j s)) (hmem j) (v j)
  refine ⟨H, hHs, hHc, hHU, hHsa, fun j ↦ ⟨ξ j, ?_⟩⟩
  convert hH j using 1
  rw [ContinuousLinearMap.coprod_apply, sub_add_eq_sub_sub_swap, ContinuousLinearMap.coe_coe]

/-- *The universal linearization of a broken string, with its matching map, is onto.* Under the
hypotheses of {name}`TauCeti.exists_forall_exists_sub_coprod_endTailL_ae_eq`, for pieces indexed by
$`j \le n` with free variables $`\ker \operatorname{Hess} f(p(j))` at $`-\infty` and
$`\ker \operatorname{Hess} f(q(j))` at $`+\infty`, let moreover $`z(j)`, for $`j < n`, be vectors of
$`\ker \operatorname{Hess} f(q(j))`. For a broken string, where $`q(j) = p(j + 1)`, this is the
tangent space $`T_{q j} C (j + 1)` of the critical manifold at which the pieces $`j` and $`j + 1`
meet, and $`v \mapsto (v j 1 - v (j + 1) 0)_j` is the derivative of the matching conditions
$`\gamma j (+\infty) = \gamma (j + 1) (-\infty)` of the iterated fibre product of the trajectory
spaces. Then there are free endpoint variables $`v` with $`v(j, 1) - v(j + 1, 0) = z(j)` and one
smooth compactly supported field $`H` of symmetric operators, supported in the windows
$`U(j) \cap f^{-1}(f(q(j)), f(p(j)))`, such that for every piece some path $`\xi` solves
$`g(j) - L(j)(\xi, v(j)) = \exp(w(j)) \cdot H(\gamma(j))(\nabla f(\gamma(j)))`. This is the
surjectivity of the universal linearization of the iterated fibre product, by metric variations in
disjoint regular-level windows. -/
theorem exists_forall_sub_eq_and_exists_sub_coprod_endTailL_ae_eq {n : ℕ} (hf : ContDiff ℝ 2 f)
    {γ : Fin (n + 1) → ℝ → E} (hγ : ∀ j, IsIntegralCurve (γ j) (fun _ x ↦ -∇ f x))
    {p q : Fin (n + 1) → E} (hbot : ∀ j, Tendsto (γ j) atBot (𝓝 (p j)))
    (htop : ∀ j, Tendsto (γ j) atTop (𝓝 (q j)))
    (hlevel : ∀ i j, i ≠ j → f (p j) ≤ f (q i) ∨ f (p i) ≤ f (q j))
    {s₀ : Fin (n + 1) → ℝ} (hcrit : ∀ j, ∇ f (γ j (s₀ j)) ≠ 0)
    {c : Fin (n + 1) → ℝ → ℝ} (hc : ∀ j, Continuous (c j)) {δminus δplus : Fin (n + 1) → ℝ}
    (hcbot : ∀ j, Tendsto (c j) atBot (𝓝 (δminus j)))
    (hctop : ∀ j, Tendsto (c j) atTop (𝓝 (δplus j)))
    (hδminus : ∀ j, ¬Module.End.HasEigenvalue (hessianOperator f (p j) : E →ₗ[ℝ] E) (δminus j))
    (hδplus : ∀ j, ¬Module.End.HasEigenvalue (hessianOperator f (q j) : E →ₗ[ℝ] E) (δplus j))
    {w : Fin (n + 1) → ℝ → ℝ} (hw : ∀ j, Continuous (w j))
    {AL : Fin (n + 1) → Lp (E →L[ℝ] E) ∞ (μ⊤)}
    (hAL : ∀ j, AL j =ᵐ[μ⊤]
      fun s ↦ hessianOperator f (γ j s) - c j s • ContinuousLinearMap.id ℝ E)
    {χ : Fin (n + 1) → Fin 2 → ℝ → ℝ}
    (hmem : ∀ j i, ∀ v ∈ ![LinearMap.ker (hessianOperator f (p j) : E →ₗ[ℝ] E),
      LinearMap.ker (hessianOperator f (q j) : E →ₗ[ℝ] E)] i,
      MemLp (endTail (w j) (χ j i) (.id ℝ E) (fun s ↦ hessianOperator f (γ j s)) v) 2)
    {U : Fin (n + 1) → Set E} (hU : ∀ j, U j ∈ 𝓝 (γ j (s₀ j)))
    (g : Fin (n + 1) → Lp E 2 (μ⊤))
    (z : Fin n → E)
    (hz : ∀ j, z j ∈ LinearMap.ker (hessianOperator f (q j.castSucc) : E →ₗ[ℝ] E)) :
    ∃ v : ∀ j, Π i, ↥(![LinearMap.ker (hessianOperator f (p j) : E →ₗ[ℝ] E),
        LinearMap.ker (hessianOperator f (q j) : E →ₗ[ℝ] E)] i),
      (∀ j : Fin n, ((v j.castSucc 1 : E) - v j.succ 0) = z j) ∧
      ∃ H : E → E →L[ℝ] E, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
        tsupport H ⊆ ⋃ j, U j ∩ f ⁻¹' Ioo (f (q j)) (f (p j)) ∧ (∀ y, IsSelfAdjoint (H y)) ∧
        ∀ j, ∃ ξ, g j - ((WeakDerivStep.trajectoryOperator (p := 2) (AL j)).coprod
          (WeakDerivStep.endTailL (w j) (χ j) (.id ℝ E) (fun s ↦ hessianOperator f (γ j s))
            (hmem j))) (ξ, v j) =ᵐ[μ⊤]
          fun s ↦ Real.exp (w j s) • H (γ j s) (∇ f (γ j s)) := by
  -- Put `z j` at the outgoing end of the piece `j`, and `0` at every other end.
  let v : ∀ j, Π i, ↥(![LinearMap.ker (hessianOperator f (p j) : E →ₗ[ℝ] E),
      LinearMap.ker (hessianOperator f (q j) : E →ₗ[ℝ] E)] i) :=
    Fin.snoc (fun j ↦ Pi.single 1 ⟨z j, hz j⟩) 0
  have hv0 (k : Fin (n + 1)) : (v k 0 : E) = 0 := by
    induction k using Fin.lastCases with
    | last => simp [v]
    | cast k =>
      rw [show v k.castSucc = Pi.single 1 ⟨z k, hz k⟩ from Fin.snoc_castSucc ..,
        Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), Submodule.coe_zero]
  have hv1 (k : Fin n) : (v k.castSucc 1 : E) = z k := by
    rw [show v k.castSucc = Pi.single 1 ⟨z k, hz k⟩ from Fin.snoc_castSucc .., Pi.single_eq_same]
  exact ⟨v, fun j ↦ by rw [hv1, hv0, sub_zero],
    exists_forall_exists_sub_coprod_endTailL_ae_eq hf hγ hbot htop hlevel hcrit hc hcbot hctop
      hδminus hδplus hw hAL hmem hU g v⟩

end TauCeti
