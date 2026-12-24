/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.Analysis.Sobolev.Wkp.FirstOrderZero
import scripts.DocRoles

set_option doc.verso true

/-!
# Higher-order Rellich–Kondrachov on bounded Lipschitz domains

Let $`U` be a bounded open subset of a finite-dimensional real inner product space $`F`, such as
{forward_lean}`EuclideanSpace ℝ (Fin n)`, satisfying the intrinsic Lipschitz-domain condition $`U`
is a Lipschitz domain with respect to $`E'`, and let $`\mu` be an additive Haar measure on $`F`. For
$`1 \le p \le \infty` and every natural $`k`, forgetting the highest weak derivative is a compact
operator $`W^{k+1,p}(U) \to W^{k,p}(U)`, and hence so are every truncation
$`W^{k,p}(U) \to W^{j,p}(U)` with $`j < k` and the $`L^p` value map on $`W^{k+1,p}(U)`. Unlike the
interior statement
{name (scope := "TauCeti.Analysis.Sobolev.Wkp.Local.Compactness")}`TauCeti.Wkp.isCompactOperator_restrictL_lowerOrderL`,
no restriction to a compactly contained subdomain is needed: the estimate holds up to the boundary.

The proof applies the domain-independent lifting
{name}`TauCeti.Wkp.isCompactOperator_lowerOrderL_of_isCompactOperator_w1pValue` to the first-order
theorem {name}`TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomain`. That lifting inducts on
the order: the lower-order component is compact by induction, and the highest retained derivative
field is compact coordinatewise, since each scalar coordinate is a $`W^{1,p}(U)` function.

The model-space domains $`\Omega \subseteq \mathbb{R} \times E` with a uniform Lipschitz constant
({name}`Set.IsLipschitzDomainWith`) and their images under linear isometries are special cases,
through {name}`Set.IsLipschitzDomainWith.isLipschitzDomain` and
{name}`Set.isLipschitzDomain_image_linearIsometryEquiv_iff`.

## Main declarations

* {forward}`TauCeti.Wkp.isCompactOperator_lowerOrderL_of_isLipschitzDomain`: compactness of
  $`W^{k+1,p}(U) \to W^{k,p}(U)`.
* {forward}`TauCeti.Wkp.isCompactOperator_toOrderL_of_isLipschitzDomain` and
  {forward}`TauCeti.Wkp.isCompactOperator_valueL_of_isLipschitzDomain`: truncation
  $`W^{k,p}(U) \to W^{j,p}(U)` for $`j < k`, in particular the $`L^p` value map on $`W^{k+1,p}(U)`,
  is compact.
* {forward}`TauCeti.Wkp.exists_subseq_tendsto_lowerOrder_of_isLipschitzDomain`: a bounded sequence
  in $`W^{k+1,p}(U)` has a subsequence converging in $`W^{k,p}(U)`.
* {forward}`TauCeti.Wkp.exists_pos_mul_norm_le_of_mem_w1p0Submodule`: *Peetre's argument*: an
  operator $`T : W^{2,p}(U) \to Y` into a normed space with $`\|u\| \le D (\|T u\| + \|u\|_{L^p})`
  that is injective on functions with zero boundary values is bounded below there. It is
  {name}`TauCeti.Wkp.exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator`, the same
  argument on any open set on which $`W^{2,p}(U) \to L^p(U)` is compact.

## References

* R. A. Adams and J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Theorem 6.3, part I; the
  higher-order statement follows by applying the first-order theorem to the weak derivatives.
-/

public section

noncomputable section

namespace TauCeti

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {U : Opens F}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace Wkp

/-- *Higher-order Rellich–Kondrachov on bounded Lipschitz domains.* Let {lean}`U` be a bounded open
subset of a finite-dimensional real inner product space satisfying the intrinsic Lipschitz-domain
condition, $`\mu` an additive Haar measure and $`1 \le p \le \infty`. Forgetting the highest weak
derivative is a compact operator $`W^{k+1,p}(U) \to W^{k,p}(U)` for every {lean}`k`. -/
theorem isCompactOperator_lowerOrderL_of_isLipschitzDomain
    (hU : (U : Set F).IsLipschitzDomain E') (hb : IsBounded (U : Set F)) (k : ℕ) :
    IsCompactOperator (lowerOrderL (mu := mu) (Omega := U) (p := p) k) :=
  isCompactOperator_lowerOrderL_of_isCompactOperator_w1pValue
    (W1p.isCompactOperator_value_of_isLipschitzDomain hU hb) k

/-- *Compactness of truncation on bounded Lipschitz domains.* Let {lean}`U` be a bounded Lipschitz
domain, $`\mu` an additive Haar measure and $`1 \le p \le \infty`. For $`j < k`, forgetting the weak
derivatives above order {lean}`j` is a compact operator $`W^{k,p}(U) \to W^{j,p}(U)`. -/
theorem isCompactOperator_toOrderL_of_isLipschitzDomain
    (hU : (U : Set F).IsLipschitzDomain E') (hb : IsBounded (U : Set F)) {j k : ℕ} (h : j < k) :
    IsCompactOperator (toOrderL (mu := mu) (Omega := U) (p := p) h.le) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact isCompactOperator_toOrderL_of_isCompactOperator_lowerOrderL (Nat.le_of_lt_succ h)
    (isCompactOperator_lowerOrderL_of_isLipschitzDomain hU hb m)

/-- *Rellich–Kondrachov into $`L^p` at every order.* On a bounded Lipschitz domain {lean}`U` with an
additive Haar measure, the $`L^p` value map $`W^{k+1,p}(U) \to L^p(U)` is compact, for
$`1 \le p \le \infty`. -/
theorem isCompactOperator_valueL_of_isLipschitzDomain
    (hU : (U : Set F).IsLipschitzDomain E') (hb : IsBounded (U : Set F)) (k : ℕ) :
    IsCompactOperator (valueL (mu := mu) (Omega := U) (p := p) (k + 1)) :=
  isCompactOperator_valueL_of_isCompactOperator_lowerOrderL
    (isCompactOperator_lowerOrderL_of_isLipschitzDomain hU hb k)

/-- On a bounded Lipschitz domain {lean}`U` with an additive Haar measure, a bounded sequence in
$`W^{k+1,p}(U)` has a subsequence whose lower-order parts converge in $`W^{k,p}(U)`, for
$`1 \le p \le \infty`. -/
theorem exists_subseq_tendsto_lowerOrder_of_isLipschitzDomain
    (hU : (U : Set F).IsLipschitzDomain E') (hb : IsBounded (U : Set F)) (k : ℕ)
    {u : ℕ → Wkp mu U p (k + 1)} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ w : Wkp mu U p k, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ lowerOrder k (u (φ n))) atTop (𝓝 w) := by
  obtain ⟨w, φ, hφ, hw⟩ :=
    (isCompactOperator_lowerOrderL_of_isLipschitzDomain hU hb k).exists_subseq_tendsto hu
  refine ⟨w, φ, hφ, ?_⟩
  simpa only [ContinuousLinearMap.coe_coe, lowerOrderL_apply k (u (φ _))] using hw

/-- *Peetre's argument on $`W^{2,p}(U) \cap W^{1,p}_0(U)`.* On a bounded Lipschitz domain {lean}`U`
with an additive Haar measure, an operator $`T : W^{2,p}(U) \to Y` into a normed space with
$`\|u\| \le D (\|T u\| + \|u\|_{L^p})` that is injective on functions with zero boundary values is
bounded below there. This is
{name}`TauCeti.Wkp.exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator`, the
compactness coming from the Rellich–Kondrachov theorem. -/
theorem exists_pos_mul_norm_le_of_mem_w1p0Submodule
    (hU : (U : Set F).IsLipschitzDomain E') (hb : IsBounded (U : Set F))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : Wkp mu U p 2 →L[ℝ] Y) {D : ℝ}
    (hest : ∀ u, firstOrder 1 u ∈ w1p0Submodule mu U p → ‖u‖ ≤ D * (‖T u‖ + ‖value 2 u‖))
    (hinj : ∀ u, firstOrder 1 u ∈ w1p0Submodule mu U p → T u = 0 → u = 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ u, firstOrder 1 u ∈ w1p0Submodule mu U p → κ * ‖u‖ ≤ ‖T u‖ :=
  exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator
    (isCompactOperator_valueL_of_isLipschitzDomain hU hb 1) T hest hinj

end Wkp

end TauCeti
