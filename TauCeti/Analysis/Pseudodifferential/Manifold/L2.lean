/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.LinearAlgebra.LinearPMap.CommonDomain
public import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
public import TauCeti.Geometry.Manifold.Sobolev.L2
import TauCeti.Analysis.InnerProductSpace.LinearPMap.CommonDomain
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain
import TauCeti.Geometry.Manifold.ContMDiffMap.L2
import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Estimate
import TauCeti.Analysis.Pseudodifferential.Manifold.Adjoint
import TauCeti.Analysis.Pseudodifferential.Manifold.Fredholm
import TauCeti.Analysis.Pseudodifferential.Manifold.Parametrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudodifferential operators on a compact manifold as operators in $`L^2`

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`\mu` a finite measure on $`M` with a
smooth positive density ({name}`TauCeti.HasSmoothPositiveDensity`), and $`\psi_i` cutoffs in charts
$`c_i` whose readings on $`M` add up to $`1`, with Sobolev spaces $`H^s(M)`
({name}`TauCeti.chartSobolevSpace`). For $`s \ge 0` these are subspaces of $`L^2(M, \mu)`
({name}`TauCeti.chartSobolevToLp`), with $`H^0(M) = L^2(M, \mu)`
({name}`TauCeti.chartSobolevSpaceZeroEquivLp`).

A classical pseudodifferential operator $`P` of order $`m \ge 0` extends to a bounded operator
$`H^m(M) \to H^0(M)` ({name}`TauCeti.chartSobolevExtension`). Read in $`L^2(M, \mu)`, this is an
unbounded operator with domain $`H^m(M)`, its *realization in $`L^2`*
({forward}`TauCeti.chartSobolevRealization`): a function $`f \in L^2` lies in its domain exactly
when $`f \in H^m(M)` ({forward}`TauCeti.mem_domain_chartSobolevRealization_iff`), and its value is
then the extension of $`P` applied to $`f`. It is the partial operator
{name}`LinearMap.domainOperator` of the pair formed by the injection $`H^m(M) \to L^2(M, \mu)` and
the extension of $`P`; rewrite with {forward}`TauCeti.chartSobolevRealization_def` to use the graph
and domain lemmas of {name (full := LinearMap.domainOperator)}`domainOperator`, and evaluate with
{forward}`TauCeti.chartSobolevRealization_apply`. On smooth functions it is $`P`
({forward}`TauCeti.chartSobolevRealization_toLp`), and its domain is dense
({forward}`TauCeti.dense_domain_chartSobolevRealization`).

* *Compositions.* If $`P` and $`Q` are classical pseudodifferential operators of orders
  $`m, m' \ge 0`, every $`f` in the domain $`H^{m' + m}(M)` of the realization of $`Q \circ P` lies
  in the domain of that of $`P`, $`P(f)` lies in the domain of that of $`Q`, and
  {forward_lean}`Q (P f) = (Q ∘ P) f` ({forward}`TauCeti.chartSobolevRealization_comp_apply`). When
  $`P` is elliptic, these two conditions characterize the domain of the realization of $`Q \circ P`
  ({forward}`TauCeti.IsClassicalElliptic.mem_domain_chartSobolevRealization_comp_iff`), by elliptic
  regularity. The realization of the identity, with domain $`H^0(M)`, is the identity
  ({forward}`TauCeti.chartSobolevRealization_one`).
* *Formal adjoints.* If $`Q` is a classical pseudodifferential operator of order $`m` and a formal
  adjoint of $`P` for $`\mu`,
  $`\int \langle P(u), v \rangle \, d\mu = \int \langle u, Q(v) \rangle \, d\mu` for smooth $`u` and
  $`v`, then the realizations of $`P` and $`Q` are formal adjoints of each other in $`L^2`
  ({forward}`TauCeti.isFormalAdjoint_chartSobolevRealization`), so the realization of $`Q` lies in
  the adjoint of that of $`P` ({forward}`TauCeti.chartSobolevRealization_le_adjoint`). In particular
  the realization of a formally self-adjoint operator is *symmetric*.
* *Closedness.* If $`P` is elliptic, its realization is a *closed* operator
  ({forward}`TauCeti.IsClassicalElliptic.isClosed_chartSobolevRealization`). This rests on the
  elliptic estimate $`\|x\|_{H^m} \le C (\|P x\|_{H^0} + \|x\|_{H^0})` on all of $`H^m(M)`
  ({name}`TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_chartSobolevExtension_add`), which
  bounds the norm of the Hilbert space $`H^m(M)` by the graph norm
  ({name}`ContinuousLinearMap.isClosed_domainOperator_of_norm_le`).
* *Weak solutions.* If $`n \ne 0` and $`P` is elliptic, every $`f \in L^2(M, \mu)` with
  $`\langle f, P(u) \rangle = \langle g, u \rangle` for some $`g \in L^2(M, \mu)` and all smooth
  $`u`, that is, every weak solution of $`P^*(f) = g` for the formal adjoint $`P^*` of $`P`, lies in
  $`H^m(M)` ({forward}`TauCeti.IsClassicalElliptic.exists_chartSobolevToLp_eq_of_forall_inner_eq`).
  Indeed, for a parametrix $`S` with $`P \circ S - 1` of order $`-\infty`, testing against $`S(u)`
  gives $`f = S^*(g) - R^*(f)`, where the formal adjoints $`S^*` and $`R^*` of $`S` and
  $`R = P \circ S - 1` have order $`-m` and so map $`L^2(M, \mu)` into $`H^m(M)`.
* *Adjoints.* Consequently the adjoint of the realization of an elliptic $`P` is the realization of
  its formal adjoint, with the same domain $`H^m(M)`
  ({forward}`TauCeti.IsClassicalElliptic.adjoint_chartSobolevRealization`): the domain of the
  adjoint consists exactly of the $`f` above. In particular the realization of a formally
  self-adjoint elliptic operator is *self-adjoint*
  ({forward}`TauCeti.IsClassicalElliptic.isSelfAdjoint_chartSobolevRealization`).

## Main definitions

* {forward}`TauCeti.chartSobolevRealization`: the realization of $`P` in $`L^2(M, \mu)` with domain
  $`H^m(M)`.

## Main results

* {forward}`TauCeti.chartSobolevRealization_toLp`: on smooth functions the realization is $`P`.
* {forward}`TauCeti.dense_domain_chartSobolevRealization`: its domain is dense.
* {forward}`TauCeti.chartSobolevRealization_comp_apply`,
  {forward}`TauCeti.IsClassicalElliptic.mem_domain_chartSobolevRealization_comp_iff`: the
  realization of a composition, and its domain when the first factor is elliptic.
* {forward}`TauCeti.isFormalAdjoint_chartSobolevRealization`,
  {forward}`TauCeti.chartSobolevRealization_le_adjoint`: formal adjoints give formally adjoint
  realizations.
* {forward}`TauCeti.IsClassicalElliptic.isClosed_chartSobolevRealization`: the realization of an
  elliptic operator is closed.
* {forward}`TauCeti.IsClassicalElliptic.exists_chartSobolevToLp_eq_of_forall_inner_eq`: weak $`L^2`
  solutions of an elliptic equation lie in $`H^m(M)`.
* {forward}`TauCeti.IsClassicalElliptic.adjoint_chartSobolevRealization`: the adjoint of the
  realization of an elliptic operator is the realization of its formal adjoint.
* {forward}`TauCeti.IsClassicalElliptic.isSelfAdjoint_chartSobolevRealization`: a formally
  self-adjoint elliptic operator has a self-adjoint realization.

## References

* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter I, §8 (operators on a compact manifold as closed operators in $`L^2`, their closedness
  from the elliptic estimate and their adjoints).
* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds).
-/

public section

noncomputable section

open MeasureTheory Set OpenPartialHomeomorph
open scoped ENNReal NNReal ContDiff Manifold Distributions BesselPotentialSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) {ι : Type*} [Fintype ι]
  {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
  (P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) {m : ℝ} (hm : 0 ≤ m)

/-! ### The realization in $`L^2` -/

/-- The *realization in $`L^2(M, \mu)`* of an operator {lean}`P` on the smooth functions of a
compact manifold, with domain the Sobolev space $`H^m(M)` of a chart partition, $`m \ge 0`: the
partial operator {name}`LinearMap.domainOperator` of the pair formed by the injection
{name}`TauCeti.chartSobolevToLp`, $`H^m(M) \to L^2(M, \mu)`, and
$`P_e = \operatorname{chartSobolevExtension}(P, m, 0)`, the extension $`H^m(M) \to H^0(M)` of
{lean}`P` ({name}`TauCeti.chartSobolevExtension`) read in $`L^2` through $`H^0(M) = L^2(M, \mu)`.
Its domain is the image of $`H^m(M)`, and it sends the image of $`x` to that of $`P_e x`. The
extension is meaningful when {lean}`P` satisfies the a priori estimate
$`\|P u\|_{H^0} \le C \|u\|_{H^m}` on smooth functions, for instance when {lean}`P` is a classical
pseudodifferential operator of order {lean}`m`; it then agrees with {lean}`P` on smooth functions
({forward}`TauCeti.chartSobolevRealization_toLp`). Otherwise the extension, and with it the
realization, is a junk value unrelated to {lean}`P`. -/
def chartSobolevRealization : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ :=
  LinearMap.domainOperator (chartSobolevToLp μ hc ψ hμ hψ hm).toLinearMap
    ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ : chartSobolevSpace hc ψ 0 →L[ℂ] Lp ℂ 2 μ) ∘L
      chartSobolevExtension hc ψ hc ψ P m 0).toLinearMap
    (chartSobolevToLp_injective hc ψ hμ hψ hm)

/-- The realization is the partial operator {name}`LinearMap.domainOperator` of the injection
$`H^m(M) \to L^2(M, \mu)` and the extension of {lean}`P` read in $`L^2`; rewrite with this lemma to
apply the graph and domain lemmas of {name (full := LinearMap.domainOperator)}`domainOperator`, and
evaluate with {forward}`TauCeti.chartSobolevRealization_apply`. -/
theorem chartSobolevRealization_def :
    chartSobolevRealization hμ hc ψ hψ P hm =
      LinearMap.domainOperator (chartSobolevToLp μ hc ψ hμ hψ hm).toLinearMap
        ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ : chartSobolevSpace hc ψ 0 →L[ℂ] Lp ℂ 2 μ) ∘L
          chartSobolevExtension hc ψ hc ψ P m 0).toLinearMap
        (chartSobolevToLp_injective hc ψ hμ hψ hm) :=
  (rfl)

/-- *Evaluation of the realization.* The realization sends the image in $`L^2(M, \mu)` of
$`x \in H^m(M)` to the image of $`\operatorname{chartSobolevExtension}(P, m, 0, x)`. -/
theorem chartSobolevRealization_apply {y : (chartSobolevRealization hμ hc ψ hψ P hm).domain}
    {x : chartSobolevSpace hc ψ m} (hx : chartSobolevToLp μ hc ψ hμ hψ hm x = y) :
    chartSobolevRealization hμ hc ψ hψ P hm y =
      chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ (chartSobolevExtension hc ψ hc ψ P m 0 x) :=
  -- The domain of the realization depends on it, so `chartSobolevRealization_def` cannot be
  -- rewritten here; `domainOperator_apply` applies through the definitional unfolding instead.
  LinearMap.domainOperator_apply _ _ _ hx

/-- *The domain of the realization is $`H^m(M)`.* An element of $`L^2(M, \mu)` lies in the domain of
the realization exactly when it is the image of an element of $`H^m(M)`. -/
theorem mem_domain_chartSobolevRealization_iff {f : Lp ℂ 2 μ} :
    f ∈ (chartSobolevRealization hμ hc ψ hψ P hm).domain ↔
      ∃ x, chartSobolevToLp μ hc ψ hμ hψ hm x = f := by
  rw [chartSobolevRealization_def]
  exact LinearMap.mem_domain_domainOperator_iff _ _ _

/-- The image in $`L^2(M, \mu)` of an element of $`H^m(M)` lies in the domain of the realization. -/
theorem chartSobolevToLp_mem_domain_chartSobolevRealization (x : chartSobolevSpace hc ψ m) :
    chartSobolevToLp μ hc ψ hμ hψ hm x ∈ (chartSobolevRealization hμ hc ψ hψ P hm).domain :=
  (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ P hm).2 ⟨x, rfl⟩

/-- Smooth functions lie in the domain of the realization. -/
theorem toLp_mem_domain_chartSobolevRealization
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) ∈
      (chartSobolevRealization hμ hc ψ hψ P hm).domain := by
  rw [← chartSobolevToLp_toChartSobolevSpace hc ψ hμ hψ hm u]
  exact chartSobolevToLp_mem_domain_chartSobolevRealization hμ hc ψ hψ P hm _

/-- *On smooth functions the realization is {lean}`P`.* For a classical pseudodifferential operator
{lean}`P` of order {lean}`m`, the realization of {lean}`P` sends the class of a smooth function
{lean}`u` in $`L^2` to the class of {lean}`P u`. -/
theorem chartSobolevRealization_toLp (hP : P ∈ classicalPseudodifferentialOperators m)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartSobolevRealization hμ hc ψ hψ P hm
        ⟨ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u),
          toLp_mem_domain_chartSobolevRealization hμ hc ψ hψ P hm u⟩ =
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass (P u)) := by
  rw [chartSobolevRealization_apply hμ hc ψ hψ P hm
      (chartSobolevToLp_toChartSobolevSpace hc ψ hμ hψ hm u),
    chartSobolevExtension_toChartSobolevSpace_of_mem hP hψ (by linarith),
    chartSobolevSpaceZeroEquivLp_toChartSobolevSpace]

/-- *Smooth eigenfunctions are eigenvectors of the realization.* For a classical pseudodifferential
operator {lean}`P` of order {lean}`m`, if a smooth function {lean}`u` satisfies {lean}`P u = z • u`,
then the realization of {lean}`P` sends the class of {lean}`u` in $`L^2` to {lean}`z` times that
class.
-/
theorem chartSobolevRealization_toLp_of_eq_smul (hP : P ∈ classicalPseudodifferentialOperators m)
    {u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {z : ℂ} (hPu : P u = z • u) :
    chartSobolevRealization hμ hc ψ hψ P hm
        ⟨ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u),
          toLp_mem_domain_chartSobolevRealization hμ hc ψ hψ P hm u⟩ =
      z • ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) := by
  rw [chartSobolevRealization_toLp hμ hc ψ hψ P hm hP, hPu, ← ContMDiffMap.toL2_apply, map_smul,
    ContMDiffMap.toL2_apply]

/-- The domain $`H^m(M)` of the realization is dense in $`L^2(M, \mu)`: it contains the smooth
functions. -/
theorem dense_domain_chartSobolevRealization :
    Dense ((chartSobolevRealization hμ hc ψ hψ P hm).domain : Set (Lp ℂ 2 μ)) :=
  (ContMDiffMap.denseRange_toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ).mono <| by
    rintro _ ⟨u, rfl⟩
    rw [SetLike.mem_coe, ContMDiffMap.toL2_apply]
    exact toLp_mem_domain_chartSobolevRealization hμ hc ψ hψ P hm u

/-- *Formal adjoints have formally adjoint realizations.* If {lean}`P` and {lean}`Q` are classical
pseudodifferential operators of order $`m \ge 0` and {lean}`Q` is a formal adjoint of {lean}`P` for
{lean}`μ`, then $`\langle P(f), g \rangle = \langle f, Q(g) \rangle` in $`L^2(M, \mu)` for $`f` and
$`g` in their common domain $`H^m(M)`. -/
theorem isFormalAdjoint_chartSobolevRealization (hP : P ∈ classicalPseudodifferentialOperators m)
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : Q ∈ classicalPseudodifferentialOperators m)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (Q v x) ∂μ) :
    (chartSobolevRealization hμ hc ψ hψ P hm).IsFormalAdjoint
      (chartSobolevRealization hμ hc ψ hψ Q hm) := by
  rw [chartSobolevRealization_def, chartSobolevRealization_def]
  refine LinearMap.isFormalAdjoint_domainOperator_iff.2 fun x y ↦ ?_
  have h := inner_chartSobolevToLp_eq_of_forall_integral_inner_eq hc ψ hμ hψ hPQ hm le_rfl hm
    le_rfl
    (chartSobolevExtension_toChartSobolevSpace_of_mem hP hψ (by linarith))
    (chartSobolevExtension_toChartSobolevSpace_of_mem hQ hψ (by linarith)) x y
  simpa using h

/-- *The realization of a formal adjoint lies in the adjoint.* If {lean}`P` and {lean}`Q` are
classical pseudodifferential operators of order $`m \ge 0` and {lean}`Q` is a formal adjoint of
{lean}`P` for {lean}`μ`, the adjoint of the realization of {lean}`P` extends the realization of
{lean}`Q`. For a formally self-adjoint {lean}`P` this says that the realization of {lean}`P` is
symmetric. -/
theorem chartSobolevRealization_le_adjoint (hP : P ∈ classicalPseudodifferentialOperators m)
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : Q ∈ classicalPseudodifferentialOperators m)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (Q v x) ∂μ) :
    chartSobolevRealization hμ hc ψ hψ Q hm ≤ (chartSobolevRealization hμ hc ψ hψ P hm).adjoint :=
  (isFormalAdjoint_chartSobolevRealization hμ hc ψ hψ P hm hP hQ hPQ).le_adjoint
    (dense_domain_chartSobolevRealization hμ hc ψ hψ P hm)

/-- *The realization of an elliptic operator is closed.* If {lean}`P` is an elliptic classical
pseudodifferential operator of order $`m \ge 0`, its realization in $`L^2(M, \mu)` with domain
$`H^m(M)` is a closed operator: by the elliptic estimate, the norm of the Hilbert space $`H^m(M)` is
bounded by the graph norm. -/
theorem IsClassicalElliptic.isClosed_chartSobolevRealization
    (hP : P ∈ classicalPseudodifferentialOperators m) (hPe : IsClassicalElliptic m P) :
    (chartSobolevRealization hμ hc ψ hψ P hm).IsClosed := by
  rw [chartSobolevRealization_def]
  set J₀ := chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ
  -- The norm on `H⁰(M)` is bounded by that on `L²`.
  set E₀ := (J₀.symm : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ 0)
  have hJ₀ (y : chartSobolevSpace hc ψ 0) : ‖y‖ ≤ ‖E₀‖ * ‖J₀ y‖ := by
    simpa [E₀] using E₀.le_opNorm (J₀ y)
  obtain ⟨C, hC⟩ := hPe.exists_norm_le_mul_norm_chartSobolevExtension_add hP hc ψ hψ
    (zero_add m) hm
  -- The elliptic estimate bounds the norm of `H^m(M)` by the graph norm.
  refine ContinuousLinearMap.isClosed_domainOperator_of_norm_le (C := |C| * ‖E₀‖) fun x ↦ ?_
  calc ‖x‖ ≤ C * (‖chartSobolevExtension hc ψ hc ψ P m 0 x‖ +
        ‖chartSobolevInclusion hc ψ hm x‖) := hC x
    _ ≤ |C| * (‖E₀‖ * ‖J₀ (chartSobolevExtension hc ψ hc ψ P m 0 x)‖ +
        ‖E₀‖ * ‖J₀ (chartSobolevInclusion hc ψ hm x)‖) :=
        mul_le_mul (le_abs_self C) (add_le_add (hJ₀ _) (hJ₀ _)) (by positivity) (abs_nonneg C)
    _ = |C| * ‖E₀‖ * (‖chartSobolevToLp μ hc ψ hμ hψ hm x‖ +
        ‖((J₀ : chartSobolevSpace hc ψ 0 →L[ℂ] Lp ℂ 2 μ) ∘L
          chartSobolevExtension hc ψ hc ψ P m 0) x‖) := by
        rw [chartSobolevToLp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
        ring

/-! ### Compositions -/

/-- *The realization of the identity.* With domain $`H^0(M) = L^2(M, \mu)`, the realization of the
identity operator is the identity of $`L^2(M, \mu)`. -/
@[simp]
theorem chartSobolevRealization_one :
    chartSobolevRealization hμ hc ψ hψ 1 le_rfl =
      (LinearMap.id : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).toPMap ⊤ := by
  set J₀ := chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ
  have hext : chartSobolevExtension hc ψ hc ψ 1 0 0 = 1 :=
    LinearMap.rangeClosureExtension_eq _ fun u ↦ by simp
  have hJ₀ (f : Lp ℂ 2 μ) : chartSobolevToLp μ hc ψ hμ hψ le_rfl (J₀.symm f) = f := by
    simp [J₀]
  refine LinearPMap.ext (top_unique fun f _ ↦ ?_) fun f hf _ ↦ ?_
  · exact (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ 1 le_rfl).2 ⟨_, hJ₀ f⟩
  · rw [chartSobolevRealization_apply hμ hc ψ hψ 1 le_rfl (y := ⟨f, hf⟩) (hJ₀ f), hext]
    simp [J₀]

section Comp

variable {P} {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m' r : ℝ} (hm' : 0 ≤ m') (hr : 0 ≤ r)

/-- *The realization of a composition.* Let {lean}`P` and {lean}`Q` be classical pseudodifferential
operators of orders $`m, m' \ge 0`, and $`r = m' + m`. Every {lean}`f` in the domain $`H^r(M)` of
the realization of $`Q \circ P` lies in the domain $`H^m(M)` of the realization of {lean}`P`, its
image $`P(f)` lies in the domain $`H^{m'}(M)` of the realization of {lean}`Q`, and
{forward_lean}`Q (P f) = (Q ∘ P) f`. -/
theorem chartSobolevRealization_comp_apply (hP : P ∈ classicalPseudodifferentialOperators m)
    (hQ : Q ∈ classicalPseudodifferentialOperators m') (hmr : m' + m = r)
    (f : (chartSobolevRealization hμ hc ψ hψ (Q ∘ₗ P) hr).domain) :
    ∃ (hf : (f : Lp ℂ 2 μ) ∈ (chartSobolevRealization hμ hc ψ hψ P hm).domain)
      (hPf : chartSobolevRealization hμ hc ψ hψ P hm ⟨f, hf⟩ ∈
        (chartSobolevRealization hμ hc ψ hψ Q hm').domain),
      chartSobolevRealization hμ hc ψ hψ Q hm' ⟨_, hPf⟩ =
        chartSobolevRealization hμ hc ψ hψ (Q ∘ₗ P) hr f := by
  obtain ⟨x, hx⟩ := (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ _ hr).1 f.property
  have hmr' : m ≤ r := by linarith
  -- `f` is the image of `x ∈ H^r(M) ⊆ H^m(M)`, and `P f` that of `P x ∈ H^{m'}(M)`.
  have hxm : chartSobolevToLp μ hc ψ hμ hψ hm (chartSobolevInclusion hc ψ hmr' x) = f := by
    rw [chartSobolevToLp_chartSobolevInclusion, hx]
  have hf : (f : Lp ℂ 2 μ) ∈ (chartSobolevRealization hμ hc ψ hψ P hm).domain := by
    rw [← hxm]
    exact chartSobolevToLp_mem_domain_chartSobolevRealization hμ hc ψ hψ P hm _
  have hPx : chartSobolevToLp μ hc ψ hμ hψ hm' (chartSobolevExtension hc ψ hc ψ P r m' x) =
      chartSobolevRealization hμ hc ψ hψ P hm ⟨f, hf⟩ := by
    rw [chartSobolevRealization_apply hμ hc ψ hψ P hm (y := ⟨f, hf⟩) hxm, chartSobolevToLp_apply,
      ← ContinuousLinearMap.comp_apply,
      ← chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem hP hψ
        hmr' hm' (by simp) (by linarith), ContinuousLinearMap.comp_apply]
  have hPf : chartSobolevRealization hμ hc ψ hψ P hm ⟨f, hf⟩ ∈
      (chartSobolevRealization hμ hc ψ hψ Q hm').domain := by
    rw [← hPx]
    exact chartSobolevToLp_mem_domain_chartSobolevRealization hμ hc ψ hψ Q hm' _
  refine ⟨hf, hPf, ?_⟩
  rw [chartSobolevRealization_apply hμ hc ψ hψ Q hm' (y := ⟨_, hPf⟩) hPx,
    chartSobolevRealization_apply hμ hc ψ hψ _ hr (y := f) hx, ← ContinuousLinearMap.comp_apply,
    chartSobolevExtension_comp_of_mem hQ hP hψ hψ (by linarith) (by simp)]

/-- *The domain of the realization of a composition with an elliptic operator.* Let {lean}`P` be an
elliptic classical pseudodifferential operator of order $`m \ge 0`, {lean}`Q` a classical
pseudodifferential operator of order $`m' \ge 0`, and $`r = m' + m`. An element {lean}`f` of
$`L^2(M, \mu)` lies in the domain $`H^r(M)` of the realization of $`Q \circ P` exactly when it lies
in the domain $`H^m(M)` of the realization of {lean}`P` and $`P(f)` lies in the domain $`H^{m'}(M)`
of the realization of {lean}`Q`. The forward direction holds without ellipticity
({name}`TauCeti.chartSobolevRealization_comp_apply`); the converse is elliptic regularity. -/
theorem IsClassicalElliptic.mem_domain_chartSobolevRealization_comp_iff
    (hPe : IsClassicalElliptic m P) (hQ : Q ∈ classicalPseudodifferentialOperators m')
    (hmr : m' + m = r) {f : Lp ℂ 2 μ} :
    f ∈ (chartSobolevRealization hμ hc ψ hψ (Q ∘ₗ P) hr).domain ↔
      ∃ hf : f ∈ (chartSobolevRealization hμ hc ψ hψ P hm).domain,
        chartSobolevRealization hμ hc ψ hψ P hm ⟨f, hf⟩ ∈
          (chartSobolevRealization hμ hc ψ hψ Q hm').domain := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  refine ⟨fun hf ↦ ?_, fun ⟨hf, hPf⟩ ↦ ?_⟩
  · obtain ⟨hf, hPf, -⟩ :=
      chartSobolevRealization_comp_apply hμ hc ψ hψ hm hm' hr hP hQ hmr ⟨f, hf⟩
    exact ⟨hf, hPf⟩
  -- `f` is the image of `x ∈ H^m(M)`, and `P x ∈ H⁰(M)` that of `y ∈ H^{m'}(M)`.
  obtain ⟨x, hx⟩ := (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ P hm).1 hf
  obtain ⟨y, hy⟩ := (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ Q hm').1 hPf
  rw [chartSobolevRealization_apply hμ hc ψ hψ P hm (y := ⟨f, hf⟩) hx, chartSobolevToLp_apply]
    at hy
  replace hy := (chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).injective hy
  obtain rfl : m' = r - m := by linarith
  -- By elliptic regularity, `x` lies in `H^r(M)`.
  have h₀ : (0 : ℝ) ≤ m - m := by simp
  obtain ⟨x', rfl⟩ := hPe.exists_chartSobolevInclusion_eq hP hψ hψ (by linarith : m ≤ r) (x := x)
    (y := y) <| chartSobolevInclusion_injective hc ψ h₀ <| by
      rw [chartSobolevInclusion_chartSobolevInclusion_apply, hy, ← ContinuousLinearMap.comp_apply,
        ← chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem hP
          hψ le_rfl h₀ (by simp) le_rfl,
        chartSobolevInclusion_self, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  rw [← hx, chartSobolevToLp_chartSobolevInclusion]
  exact chartSobolevToLp_mem_domain_chartSobolevRealization hμ hc ψ hψ _ hr x'

end Comp

/-! ### Self-adjointness -/

section SelfAdjoint

/-- Let {lean}`T` be a classical pseudodifferential operator of order $`-m \le 0` with a formal
adjoint {lean}`T'` of order $`-m`. Then the extension of {lean}`T'` to $`H^0(M) \to H^m(M)`, read in
$`L^2(M, \mu)`, is adjoint to {lean}`T` against smooth functions:
$`\langle T'(g), u \rangle = \langle g, T(u) \rangle` for $`g \in L^2(M, \mu)` and smooth {lean}`u`.
-/
private theorem inner_chartSobolevToLp_chartSobolevExtension_eq
    {T T' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : T ∈ classicalPseudodifferentialOperators (-m))
    (hT' : T' ∈ classicalPseudodifferentialOperators (-m))
    (hTT' : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, inner ℂ (T u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (T' v x) ∂μ)
    (g : Lp ℂ 2 μ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    inner ℂ (chartSobolevToLp μ hc ψ hμ hψ hm
        (chartSobolevExtension hc ψ hc ψ T' 0 m
          ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm g)))
        (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u)) =
      inner ℂ g (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass (T u))) := by
  have hm' : m ≤ 0 - -m := by linarith
  have h := inner_chartSobolevToLp_eq_of_forall_integral_inner_eq hc ψ hμ hψ hTT' le_rfl hm le_rfl
    hm (chartSobolevExtension_toChartSobolevSpace_of_mem hT hψ hm')
    (chartSobolevExtension_toChartSobolevSpace_of_mem hT' hψ hm') (toChartSobolevSpace hc ψ 0 u)
    ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm g)
  simp only [chartSobolevExtension_toChartSobolevSpace_of_mem hT hψ hm',
    chartSobolevToLp_toChartSobolevSpace, chartSobolevToLp_zero, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, chartSobolevSpaceZeroEquivLp_toChartSobolevSpace] at h
  rw [← inner_conj_symm, ← h, inner_conj_symm]

variable [NeZero n] {P}

/-- *Elliptic regularity for weak $`L^2` solutions.* Let {lean}`M` be a compact manifold modelled on
$`\mathbb{R}^n` with $`n \ne 0`, {lean}`μ` a finite measure with a smooth positive density, and
{lean}`P` an elliptic classical pseudodifferential operator of order $`m \ge 0`. If
$`f, g \in L^2(M, \mu)` satisfy $`\langle f, P(u) \rangle = \langle g, u \rangle` for every smooth
$`u`, that is, the formal adjoint of {lean}`P` sends {lean}`f` to {lean}`g` weakly, then {lean}`f`
lies in the Sobolev space $`H^m(M)`.
-/
theorem IsClassicalElliptic.exists_chartSobolevToLp_eq_of_forall_inner_eq
    (hPe : IsClassicalElliptic m P) {f g : Lp ℂ 2 μ}
    (hfg : ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      inner ℂ f (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass (P u))) =
        inner ℂ g (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u))) :
    ∃ x : chartSobolevSpace hc ψ m, chartSobolevToLp μ hc ψ hμ hψ hm x = f := by
  -- A right parametrix `S` of order `-m`, with `R = P ∘ S - 1` of order `-∞`, and the formal
  -- adjoints `S'` and `R'` of `S` and `R`, of order `-m`.
  obtain ⟨S, hS, hR, -⟩ := hPe.exists_comp_sub_id_mem_smoothingPseudodifferentialOperators
    (isProperlySupported_of_compactSpace P)
  set R := P ∘ₗ S - LinearMap.id with hR_def
  obtain ⟨S', hS', hSS', -⟩ :=
    exists_mem_classicalPseudodifferentialOperators_forall_integral_inner_eq hμ hS
  obtain ⟨R', hR', hRR', -⟩ :=
    exists_mem_classicalPseudodifferentialOperators_forall_integral_inner_eq hμ
      (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators (-m) hR)
  set J₀ := chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ
  refine ⟨chartSobolevExtension hc ψ hc ψ S' 0 m (J₀.symm g) -
    chartSobolevExtension hc ψ hc ψ R' 0 m (J₀.symm f), ext_inner_right ℂ fun w ↦ ?_⟩
  -- Both sides have the same inner products with the classes of smooth functions, which are dense.
  refine (ContMDiffMap.denseRange_toLp (I := 𝓘(ℝ, CoordinateSpace n)) μ ℂ).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  -- Testing against `u`: `⟪f, u⟫ = ⟪f, P (S u)⟫ - ⟪f, R u⟫ = ⟪g, S u⟫ - ⟪f, R u⟫`.
  have hRu : ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass (R u)) =
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass (P (S u))) - ContinuousMap.toLp 2 μ ℂ
          (ContinuousMap.ofClass u) := by
    simp only [← ContMDiffMap.toL2_apply, hR_def, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply, map_sub]
  rw [map_sub, inner_sub_left,
    inner_chartSobolevToLp_chartSobolevExtension_eq hμ hc ψ hψ hm hS hS' hSS',
    inner_chartSobolevToLp_chartSobolevExtension_eq hμ hc ψ hψ hm
      (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators (-m) hR) hR'
      hRR',
    hRu, inner_sub_right, hfg, sub_sub_cancel]

/-- *The adjoint of the realization is the realization of the formal adjoint.* Let {lean}`M` be a
compact manifold modelled on $`\mathbb{R}^n` with $`n \ne 0`, {lean}`μ` a finite measure with a
smooth positive density, and {lean}`P` an elliptic classical pseudodifferential operator of order
$`m \ge 0` with a formal adjoint {lean}`Q`:
$`\int \langle P(u), v \rangle \, d\mu = \int \langle u, Q(v) \rangle \, d\mu` for all smooth $`u`
and $`v`. Then the adjoint of the realization of {lean}`P` in $`L^2(M, \mu)` with domain $`H^m(M)`
is the realization of {lean}`Q`, with the same domain $`H^m(M)`. -/
theorem IsClassicalElliptic.adjoint_chartSobolevRealization (hPe : IsClassicalElliptic m P)
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (Q v x) ∂μ) :
    (chartSobolevRealization hμ hc ψ hψ P hm).adjoint =
      chartSobolevRealization hμ hc ψ hψ Q hm := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  have hQ := mem_classicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hP
    (isProperlySupported_of_compactSpace Q) fun u v _ _ ↦ hPQ u v
  have hle := chartSobolevRealization_le_adjoint hμ hc ψ hψ P hm hP hQ hPQ
  refine (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun f hf ↦ ?_)).symm
  -- An element `f` of the domain of the adjoint satisfies `⟪f, P u⟫ = ⟪g, u⟫` for all smooth `u`,
  -- for `g` its image.
  obtain ⟨x, rfl⟩ := hPe.exists_chartSobolevToLp_eq_of_forall_inner_eq hμ hc ψ hψ hm
    (g := (chartSobolevRealization hμ hc ψ hψ P hm).adjoint ⟨f, hf⟩) fun u ↦ by
      have h := LinearPMap.adjoint_isFormalAdjoint (dense_domain_chartSobolevRealization hμ hc ψ hψ
        P hm) ⟨f, hf⟩ ⟨_, toLp_mem_domain_chartSobolevRealization hμ hc ψ hψ P hm u⟩
      rw [chartSobolevRealization_toLp hμ hc ψ hψ P hm hP u] at h
      exact h.symm
  exact chartSobolevToLp_mem_domain_chartSobolevRealization hμ hc ψ hψ Q hm x

/-- *Formally self-adjoint elliptic operators have self-adjoint realizations.* On a compact manifold
modelled on $`\mathbb{R}^n` with $`n \ne 0`, with a finite measure {lean}`μ` that has a smooth
positive density, the realization in $`L^2(M, \mu)` with domain $`H^m(M)` of a formally self-adjoint
elliptic classical pseudodifferential operator of order $`m \ge 0` is self-adjoint. -/
theorem IsClassicalElliptic.isSelfAdjoint_chartSobolevRealization (hPe : IsClassicalElliptic m P)
    (hPP : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (P v x) ∂μ) :
    IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm) :=
  LinearPMap.isSelfAdjoint_def.mpr (hPe.adjoint_chartSobolevRealization hμ hc ψ hψ hm hPP)

end SelfAdjoint

end TauCeti
