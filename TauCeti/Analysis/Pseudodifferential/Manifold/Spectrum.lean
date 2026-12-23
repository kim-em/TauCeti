/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Northcott
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
public import TauCeti.Analysis.Pseudodifferential.Manifold.L2
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.Analysis.Pseudodifferential.Manifold.Fredholm
import TauCeti.Geometry.Manifold.ContMDiffMap.L2
import TauCeti.Geometry.Manifold.Sobolev.Smooth
import TauCeti.Topology.Algebra.Module.LinearPMap.CommonDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectrum of an elliptic operator on a compact manifold

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`\mu` a finite measure on $`M` with a
smooth positive density ({name}`TauCeti.HasSmoothPositiveDensity`), and $`P` a classical
pseudodifferential operator of order $`m > 0`. Its realization in $`L^2(M, \mu)`
({name}`TauCeti.chartSobolevRealization`) is the unbounded operator with domain the Sobolev space
$`H^m(M)` acting by $`P`. This file proves that, for a formally self-adjoint elliptic $`P`, this
realization has *compact resolvent*, and that $`L^2(M, \mu)` has a Hilbert basis of *smooth
eigenfunctions* of $`P` with real eigenvalues, only finitely many of which lie in any bounded set.
This is the eigenfunction expansion through which functions of such an operator, its powers among
them, are defined by their action on the eigenvalues.

* *Compact resolvent.* The domain $`H^m(M)` embeds compactly in $`L^2(M, \mu)` by Rellich's theorem
  ({name}`TauCeti.isCompactOperator_chartSobolevToLp`), so the resolvent $`(\lambda - P)^{-1}`,
  which maps $`L^2(M, \mu)` boundedly onto $`H^m(M)`, is compact at every point of the resolvent
  set. So the realization has compact resolvent exactly when its resolvent set is nonempty
  ({forward}`TauCeti.hasCompactResolvent_chartSobolevRealization_iff`), and its spectrum then meets
  every bounded set of $`\mathbb{C}` in finitely many points
  ({forward}`TauCeti.finite_inter_spectrum_chartSobolevRealization`), and it consists of eigenvalues
  ({forward}`TauCeti.mem_spectrum_chartSobolevRealization_iff`). The resolvent set need not be
  nonempty for a general elliptic operator, but the realization of a formally self-adjoint elliptic
  operator is self-adjoint
  ({name}`TauCeti.IsClassicalElliptic.isSelfAdjoint_chartSobolevRealization`), so $`i` lies in its
  resolvent set and it has compact resolvent
  ({forward}`TauCeti.IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization`).
* *Eigenfunctions are smooth.* If $`P` is elliptic of order $`m > 0` and $`x \in H^s(M)` satisfies
  $`P x = z x` in $`H^r(M)` for some $`z \in \mathbb{C}`, in any Sobolev orders with $`r + m \le s`,
  then $`x` is a smooth function
  ({forward}`TauCeti.IsClassicalElliptic.exists_toChartSobolevSpace_eq_of_chartSobolevExtension_eq_smul`).
  Elliptic regularity on the Sobolev scale
  ({name}`TauCeti.IsClassicalElliptic.exists_chartSobolevInclusion_eq`) turns $`x \in H^t(M)` into
  $`P x = z x \in H^t(M)`, hence $`x \in H^{t + m}(M)`; starting from $`t = s` this puts $`x` in
  every $`H^{s + k m}(M)`, and an element of every Sobolev space is smooth
  ({name}`TauCeti.mem_range_toChartSobolevSpace_iff`). Classical orders are compared only in integer
  steps ({name}`TauCeti.classicalPseudodifferentialOperators_le`), so for a non-integer $`m` the
  operator $`P - z` is not a classical operator of order $`m` in general, and the regularity of its
  kernel ({name}`TauCeti.IsClassicalElliptic.ker_chartSobolevExtension`) does not apply directly. In
  particular the eigenvectors of the realization in $`L^2(M, \mu)` are the classes of smooth
  eigenfunctions
  ({forward}`TauCeti.IsClassicalElliptic.exists_toLp_eq_of_chartSobolevRealization_eq_smul`).
* *Elliptic regularity in $`L^2`.* For an elliptic $`P` of order $`m \ge 0`, an element $`y` of the
  domain of the realization $`A` and $`t \ge 0`, $`A y \in H^t(M)` exactly when
  $`y \in H^{t + m}(M)`
  ({forward}`TauCeti.IsClassicalElliptic.chartSobolevRealization_apply_mem_range_iff`). So the
  kernel of $`A` lies in every $`H^t(M)`
  ({forward}`TauCeti.IsClassicalElliptic.ker_chartSobolevRealization_subset_range_chartSobolevToLp`)
  and consists of smooth functions
  ({forward}`TauCeti.IsClassicalElliptic.exists_toLp_eq_of_mem_ker_chartSobolevRealization`).
* *The eigenbasis.* A self-adjoint operator with compact resolvent has a Hilbert basis of
  eigenvectors with real eigenvalues
  ({name}`IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent`). For a
  formally self-adjoint elliptic $`P` these eigenvectors are smooth eigenfunctions of $`P`
  ({forward}`TauCeti.IsClassicalElliptic.exists_hilbertBasis_toLp_eq`). For any orthonormal family
  of eigenfunctions, the eigenvalues in a bounded set are finitely many
  ({forward}`TauCeti.northcott_norm_of_orthonormal_toLp`), since the compact resolvent at a point
  $`\zeta` multiplies the eigenfunction for $`\lambda` by $`(\zeta - \lambda)^{-1}` and sends an
  orthonormal family to a relatively compact set. So each eigenvalue has finite multiplicity, and
  the eigenvalues of $`P` form a discrete subset of $`\mathbb{C}`
  ({forward}`TauCeti.IsClassicalElliptic.finite_inter_setOf_exists_ne_zero_eq_smul`).

## Main results

* {forward}`TauCeti.hasCompactResolvent_chartSobolevRealization_iff`: for $`m > 0`, the realization
  has compact resolvent exactly when its resolvent set is nonempty.
* {forward}`TauCeti.finite_inter_spectrum_chartSobolevRealization`: its spectrum is then discrete.
* {forward}`TauCeti.mem_spectrum_chartSobolevRealization_iff`: and it consists of eigenvalues.
* {forward}`TauCeti.IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization`: the
  realization of a formally self-adjoint elliptic operator of positive order has compact resolvent.
* {forward}`TauCeti.IsClassicalElliptic.exists_toChartSobolevSpace_eq_of_chartSobolevExtension_eq_smul`,
  {forward}`TauCeti.IsClassicalElliptic.exists_toLp_eq_of_chartSobolevRealization_eq_smul`:
  eigenfunctions of an elliptic operator of positive order in any Sobolev space, and in $`L^2`, are
  smooth.
* {forward}`TauCeti.IsClassicalElliptic.chartSobolevRealization_apply_mem_range_iff`: elliptic
  regularity of the realization in $`L^2`.
* {forward}`TauCeti.IsClassicalElliptic.exists_toLp_eq_of_mem_ker_chartSobolevRealization`: the
  kernel of the realization of an elliptic operator consists of smooth functions.
* {forward}`TauCeti.IsClassicalElliptic.exists_hilbertBasis_toLp_eq`: $`L^2(M, \mu)` has a Hilbert
  basis of smooth eigenfunctions of a formally self-adjoint elliptic operator of positive order,
  with real eigenvalues.
* {forward}`TauCeti.northcott_norm_of_orthonormal_toLp`: the eigenvalues of an orthonormal family of
  smooth eigenfunctions lie in a bounded set only finitely often.
* {forward}`TauCeti.IsClassicalElliptic.finite_inter_setOf_exists_ne_zero_eq_smul`: a formally
  self-adjoint elliptic operator of positive order has only finitely many eigenvalues in a bounded
  set.

## References

* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter I, §8 (the spectrum of an elliptic operator on a compact manifold, Theorem 8.3, and the
  eigenbasis of a self-adjoint elliptic operator, Theorem 8.4).
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter III, Theorem 5.8 (the spectral decomposition of a self-adjoint elliptic operator).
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
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) {m : ℝ}

/-! ### Compact resolvent -/

/-- *Compact resolvent of a realization of positive order.* For $`m > 0`, the realization in
$`L^2(M, \mu)` of an operator {lean}`P` with domain $`H^m(M)` has compact resolvent exactly when its
resolvent set is nonempty: the domain embeds compactly in $`L^2(M, \mu)`. -/
theorem hasCompactResolvent_chartSobolevRealization_iff (hm : 0 < m) :
    (chartSobolevRealization hμ hc ψ hψ P hm.le).HasCompactResolvent ↔
      (chartSobolevRealization hμ hc ψ hψ P hm.le).continuousResolventSet.Nonempty := by
  refine ⟨LinearPMap.HasCompactResolvent.nonempty_continuousResolventSet, fun ⟨z, hz⟩ ↦ ?_⟩
  rw [chartSobolevRealization_def] at hz ⊢
  exact ContinuousLinearMap.hasCompactResolvent_domainOperator
    (isCompactOperator_chartSobolevToLp hc ψ hμ hψ hm)
    (ContinuousLinearMap.mem_continuousResolventSet_domainOperator_iff.1 hz)

/-- *The spectrum of a realization of positive order is discrete.* For $`m > 0`, if the realization
in $`L^2(M, \mu)` of an operator {lean}`P` with domain $`H^m(M)` has a resolvent point, then its
spectrum meets every bounded set of $`\mathbb{C}` in finitely many points. -/
theorem finite_inter_spectrum_chartSobolevRealization (hm : 0 < m)
    (h₀ : (chartSobolevRealization hμ hc ψ hψ P hm.le).continuousResolventSet.Nonempty) {s : Set ℂ}
    (hs : Bornology.IsBounded s) :
    (s ∩ (chartSobolevRealization hμ hc ψ hψ P hm.le).spectrum).Finite := by
  rw [chartSobolevRealization_def] at h₀ ⊢
  exact ContinuousLinearMap.finite_inter_spectrum_domainOperator
    (isCompactOperator_chartSobolevToLp hc ψ hμ hψ hm) h₀ hs

/-- *The spectrum of a realization of positive order consists of eigenvalues.* For $`m > 0`, if the
realization in $`L^2(M, \mu)` of an operator {lean}`P` with domain $`H^m(M)` has a resolvent point,
then {lean}`z` lies in its spectrum exactly when it is an eigenvalue: the kernel of the shift by
{lean}`z` is nonzero. -/
theorem mem_spectrum_chartSobolevRealization_iff (hm : 0 < m)
    (h₀ : (chartSobolevRealization hμ hc ψ hψ P hm.le).continuousResolventSet.Nonempty) {z : ℂ} :
    z ∈ (chartSobolevRealization hμ hc ψ hψ P hm.le).spectrum ↔
      ((chartSobolevRealization hμ hc ψ hψ P hm.le).subScalar z).ker ≠ ⊥ := by
  rw [chartSobolevRealization_def] at h₀ ⊢
  exact ContinuousLinearMap.mem_spectrum_domainOperator_iff
    (isCompactOperator_chartSobolevToLp hc ψ hμ hψ hm) h₀

/-- *Formally self-adjoint elliptic operators have compact resolvent.* On a compact manifold
modelled on $`\mathbb{R}^n` with $`n \ne 0`, with a finite measure {lean}`μ` that has a smooth
positive density, the realization in $`L^2(M, \mu)` with domain $`H^m(M)` of a formally self-adjoint
elliptic classical pseudodifferential operator of order $`m > 0` has compact resolvent. -/
theorem IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization [NeZero n] {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 < m)
    (hPP : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (P v x) ∂μ) :
    (chartSobolevRealization hμ hc ψ hψ P hm.le).HasCompactResolvent :=
  (hasCompactResolvent_chartSobolevRealization_iff hμ hc ψ hψ P hm).2
    ⟨_,
      (hPe.isSelfAdjoint_chartSobolevRealization hμ hc ψ hψ hm.le hPP).I_mem_continuousResolventSet⟩

/-! ### Smoothness of eigenfunctions -/

omit [MeasurableSpace M] [BorelSpace M] in
include hψ in
/-- *Eigenfunctions of an elliptic operator are smooth.* On a compact manifold, let {lean}`P` be an
elliptic classical pseudodifferential operator of order $`m > 0`, and let $`r + m \le s`. If
$`x \in H^s(M)` satisfies $`P x = z x` in $`H^r(M)` for some $`z \in \mathbb{C}`, then {lean}`x` is
a smooth function $`u` with $`P u = z u`. -/
theorem IsClassicalElliptic.exists_toChartSobolevSpace_eq_of_chartSobolevExtension_eq_smul {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 < m) {r s : ℝ} (hrs : r + m ≤ s) {z : ℂ}
    {x : chartSobolevSpace hc ψ s}
    (hx : chartSobolevExtension hc ψ hc ψ P s r x =
      z • chartSobolevInclusion hc ψ (by linarith) x) :
    ∃ u, P u = z • u ∧ toChartSobolevSpace hc ψ s u = x := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  -- The equation `P x = z x` already holds in `H^{s - m}(M)`.
  replace hx : chartSobolevExtension hc ψ hc ψ P s (s - m) x =
      z • chartSobolevInclusion hc ψ (sub_le_self s hm.le) x := by
    have hr : r ≤ s - m := by linarith
    refine chartSobolevInclusion_injective hc ψ hr ?_
    have h := DFunLike.congr_fun
      (chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem
        (hc' := hc) (φ := ψ) hP hψ le_rfl hr hr le_rfl) x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, chartSobolevInclusion_self,
      one_apply_eq_self, hx] at h
    rw [← h, map_smul, chartSobolevInclusion_chartSobolevInclusion_apply]
  -- `x` lies in every `H^{s + k m}(M)`.
  have hxk (k : ℕ) : ∃ y : chartSobolevSpace hc ψ (s + k * m),
      chartSobolevInclusion hc ψ
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hm.le)) y = x := by
    induction k with
    | zero =>
      refine ⟨chartSobolevInclusion hc ψ (by simp) x, ?_⟩
      simp
    | succ k ih =>
      -- If `x ∈ H^{s + k m}(M)`, then `P x = z x ∈ H^{s + k m}(M)`, so `x ∈ H^{s + (k + 1) m}(M)`.
      obtain ⟨y, hy⟩ := ih
      have hk : s + (k + 1 : ℕ) * m - m ≤ s + k * m := by push_cast; linarith
      refine hPe.exists_chartSobolevInclusion_eq hP hψ hψ _
        (y := chartSobolevInclusion hc ψ hk (z • y)) ?_
      rw [hx, ← hy]
      simp
  -- So `x` lies in every Sobolev space, hence is smooth.
  obtain ⟨u, rfl⟩ := (mem_range_toChartSobolevSpace_iff hc ψ hψ x).2 fun t hst ↦ by
    obtain ⟨k, hk⟩ := exists_nat_ge ((t - s) / m)
    have hkt : t ≤ s + k * m := by rw [div_le_iff₀ hm] at hk; linarith
    obtain ⟨y, rfl⟩ := hxk k
    exact ⟨chartSobolevInclusion hc ψ hkt y, chartSobolevInclusion_chartSobolevInclusion_apply ..⟩
  refine ⟨u, toChartSobolevSpace_injective hc ψ hψ (s - m) ?_, rfl⟩
  rw [← chartSobolevExtension_toChartSobolevSpace_of_mem hP hψ le_rfl, hx, map_smul]
  simp

/-- *Eigenvectors of the realization are smooth eigenfunctions.* On a compact manifold, let
{lean}`P` be an elliptic classical pseudodifferential operator of order $`m > 0`. If an element
{lean}`f` of the domain of its realization in $`L^2(M, \mu)` satisfies $`P f = z f`, then {lean}`f`
is the class of a smooth function $`u` with $`P u = z u`. -/
theorem IsClassicalElliptic.exists_toLp_eq_of_chartSobolevRealization_eq_smul {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 < m) {z : ℂ}
    {f : (chartSobolevRealization hμ hc ψ hψ P hm.le).domain}
    (hf : chartSobolevRealization hμ hc ψ hψ P hm.le f = z • (f : Lp ℂ 2 μ)) :
    ∃ u, P u = z • u ∧ ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) = f := by
  obtain ⟨x, hx⟩ := (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ P hm.le).1 f.property
  rw [chartSobolevRealization_apply hμ hc ψ hψ P hm.le hx, ← hx, chartSobolevToLp_apply,
    ← map_smul] at hf
  obtain ⟨u, hPu, rfl⟩ := hPe.exists_toChartSobolevSpace_eq_of_chartSobolevExtension_eq_smul hc ψ
    hψ hm (zero_add m).le ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).injective hf)
  exact ⟨u, hPu, by rw [← hx, chartSobolevToLp_toChartSobolevSpace]⟩

/-! ### Elliptic regularity in $`L^2` -/

omit [MeasurableSpace M] [BorelSpace M] in
include hψ in
/-- Elliptic regularity on the Sobolev scale
({name}`TauCeti.IsClassicalElliptic.exists_chartSobolevInclusion_eq`), with the orders $`s - m` and
$`T - m` written as {lean}`r` and {lean}`t`. -/
private theorem IsClassicalElliptic.exists_chartSobolevInclusion_eq_of_add_eq {P}
    (hPe : IsClassicalElliptic m P) {r s t T : ℝ} (hrs : r + m = s) (htT : t + m = T)
    (hrt : r ≤ t) {x : chartSobolevSpace hc ψ s} {z : chartSobolevSpace hc ψ t}
    (hxz : chartSobolevExtension hc ψ hc ψ P s r x = chartSobolevInclusion hc ψ hrt z) :
    ∃ x' : chartSobolevSpace hc ψ T, chartSobolevInclusion hc ψ (by linarith) x' = x := by
  obtain rfl : r = s - m := by linarith
  obtain rfl : t = T - m := by linarith
  exact hPe.exists_chartSobolevInclusion_eq
    (hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)) hψ hψ _ hxz

/-- *Elliptic regularity in $`L^2`.* On a compact manifold, let {lean}`P` be an elliptic classical
pseudodifferential operator of order $`m \ge 0`, with realization $`A` in $`L^2(M, \mu)` of domain
$`H^m(M)`. For {lean}`y` in the domain of $`A` and $`t \ge 0`, $`A y \in H^t(M)` if and only if
$`y \in H^{t + m}(M)`. -/
theorem IsClassicalElliptic.chartSobolevRealization_apply_mem_range_iff {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 ≤ m) {t : ℝ} (ht : 0 ≤ t)
    (y : (chartSobolevRealization hμ hc ψ hψ P hm).domain) :
    chartSobolevRealization hμ hc ψ hψ P hm y ∈ range (chartSobolevToLp μ hc ψ hμ hψ ht) ↔
      (y : Lp ℂ 2 μ) ∈ range (chartSobolevToLp μ hc ψ hμ hψ (add_nonneg ht hm)) := by
  obtain ⟨x, hx⟩ := (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ P hm).1 y.property
  rw [chartSobolevRealization_apply hμ hc ψ hψ P hm hx]
  constructor
  · -- If `P x ∈ H^t(M)`, then `x ∈ H^{t + m}(M)`.
    rintro ⟨z, hz⟩
    rw [chartSobolevToLp_apply] at hz
    obtain ⟨x', rfl⟩ := hPe.exists_chartSobolevInclusion_eq_of_add_eq hc ψ hψ (zero_add m) rfl ht
      ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).injective hz).symm
    exact ⟨x', by rw [← hx, chartSobolevToLp_chartSobolevInclusion]⟩
  · -- If `x ∈ H^{t + m}(M)`, then `P x ∈ H^t(M)`.
    rintro ⟨x', hx'⟩
    have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
    have hxx' : chartSobolevInclusion hc ψ (le_add_of_nonneg_left ht : m ≤ t + m) x' = x :=
      chartSobolevToLp_injective hc ψ hμ hψ hm (by rw [chartSobolevToLp_chartSobolevInclusion,
        hx', hx])
    refine ⟨chartSobolevExtension hc ψ hc ψ P (t + m) t x', ?_⟩
    rw [chartSobolevToLp_apply, ← hxx']
    congr 1
    exact (DFunLike.congr_fun
      (chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem hP hψ
        (le_add_of_nonneg_left ht) ht (by simp) (by simp)) x').symm

/-- *The kernel of the realization is regular.* On a compact manifold, let {lean}`P` be an elliptic
classical pseudodifferential operator of order $`m \ge 0`. The kernel of its realization in
$`L^2(M, \mu)` lies in $`H^t(M)` for every $`t \ge 0`. -/
theorem IsClassicalElliptic.ker_chartSobolevRealization_subset_range_chartSobolevToLp {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    ((chartSobolevRealization hμ hc ψ hψ P hm).ker : Set (Lp ℂ 2 μ)) ⊆
      range (chartSobolevToLp μ hc ψ hμ hψ ht) := by
  intro f hf
  obtain ⟨y, rfl, hy⟩ := LinearPMap.mem_ker_iff.1 hf
  -- `A y = 0` lies in `H^t(M)`, so `y ∈ H^{t + m}(M) ⊆ H^t(M)`.
  refine range_chartSobolevToLp_subset hc ψ hμ hψ ht (le_add_of_nonneg_right hm) ?_
  exact (hPe.chartSobolevRealization_apply_mem_range_iff hμ hc ψ hψ hm ht y).1
    ⟨0, by rw [hy, map_zero]⟩

/-- *The kernel of the realization consists of smooth functions.* On a compact manifold, let
{lean}`P` be an elliptic classical pseudodifferential operator of order $`m \ge 0`. Every element of
the kernel of its realization in $`L^2(M, \mu)` is the class of a smooth function. -/
theorem IsClassicalElliptic.exists_toLp_eq_of_mem_ker_chartSobolevRealization {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 ≤ m) {f : Lp ℂ 2 μ}
    (hf : f ∈ (chartSobolevRealization hμ hc ψ hψ P hm).ker) :
    ∃ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) = f :=
  (exists_toLp_eq_iff_forall_mem_range_chartSobolevToLp hc ψ hμ hψ f).2 fun _ ht ↦
    hPe.ker_chartSobolevRealization_subset_range_chartSobolevToLp hμ hc ψ hψ hm ht hf

/-! ### The eigenbasis -/

/-- *The eigenvalues of orthonormal eigenfunctions are discrete.* If the realization in
$`L^2(M, \mu)` of a classical pseudodifferential operator {lean}`P` of order $`m \ge 0` has compact
resolvent, for instance if {lean}`P` is formally self-adjoint and elliptic of positive order
({name}`TauCeti.IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization`), then for any
smooth functions $`u_k` orthonormal in $`L^2(M, \mu)` with $`P u_k = \lambda_k u_k`, only finitely
many of the $`\lambda_k` lie in any bounded set. -/
theorem northcott_norm_of_orthonormal_toLp (hm : 0 ≤ m)
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (h : (chartSobolevRealization hμ hc ψ hψ P hm).HasCompactResolvent) {κ : Type*}
    {u : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hu : Orthonormal ℂ fun k ↦ ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass (u k))) {lam : κ →
        ℂ}
    (hPu : ∀ k, P (u k) = lam k • u k) :
    Northcott fun k ↦ ‖lam k‖ :=
  h.northcott_norm_of_orthonormal hu fun k ↦
    ⟨toLp_mem_domain_chartSobolevRealization hμ hc ψ hψ P hm (u k),
      chartSobolevRealization_toLp_of_eq_smul hμ hc ψ hψ P hm hP (hPu k)⟩

include hμ in
/-- A chart partition of {lean}`M` in which the realization of a formally self-adjoint elliptic
operator of positive order is self-adjoint with compact resolvent. -/
private theorem IsClassicalElliptic.exists_chartSobolevRealization [NeZero n] {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 < m)
    (hPP : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (P v x) ∂μ) :
    ∃ (N : ℕ) (c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n))
      (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
      (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1),
      IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm.le) ∧
        (chartSobolevRealization hμ hc ψ hψ P hm.le).HasCompactResolvent := by
  obtain ⟨N, x, ρ, hρ⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one
    (E := CoordinateSpace n) (M := M)
  have hx (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (x i)
  have hρ' (y : M) := hρ y (mem_univ y)
  exact ⟨N, _, hx, ρ, hρ', hPe.isSelfAdjoint_chartSobolevRealization hμ hx ρ hρ' hm.le hPP,
    hPe.hasCompactResolvent_chartSobolevRealization hμ hx ρ hρ' hm hPP⟩

include hμ in
/-- *The eigenfunction basis of a self-adjoint elliptic operator.* On a compact manifold modelled on
$`\mathbb{R}^n` with $`n \ne 0`, with a finite measure {lean}`μ` that has a smooth positive density,
let {lean}`P` be a formally self-adjoint elliptic classical pseudodifferential operator of order
$`m > 0`. Then $`L^2(M, \mu)` has a Hilbert basis consisting of the classes of smooth functions
$`u_k` with $`P u_k = \lambda_k u_k` for real numbers $`\lambda_k`, and only finitely many of the
$`\lambda_k` lie in any bounded set. -/
theorem IsClassicalElliptic.exists_hilbertBasis_toLp_eq [NeZero n] {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 < m)
    (hPP : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (P v x) ∂μ) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ (Lp ℂ 2 μ))
      (u : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (lam : κ → ℝ),
      (∀ k, b k = ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass (u k)) ∧ P (u k) = (lam k : ℂ) •
          u k) ∧
        Northcott fun k ↦ |lam k| := by
  -- A chart partition of `M`, defining the realization of `P` in `L²(M, μ)`.
  obtain ⟨N, c, hc, ψ, hψ, hA, hK⟩ := hPe.exists_chartSobolevRealization hμ hm hPP
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  -- Its eigenbasis consists of smooth eigenfunctions.
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hK
  choose hbk hbP using hb
  choose u hPu hu using fun k ↦
    hPe.exists_toLp_eq_of_chartSobolevRealization_eq_smul hμ hc ψ hψ hm (f := ⟨b k, hbk k⟩)
      (hbP k)
  have hub : (fun k ↦ ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass (u k))) = b := funext hu
  refine ⟨κ, b, u, lam, fun k ↦ ⟨(hu k).symm, hPu k⟩, ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    northcott_norm_of_orthonormal_toLp hμ hc ψ hψ P hm.le hP hK (hub ▸ b.orthonormal) hPu

include hμ in
/-- *The eigenvalues of a self-adjoint elliptic operator are discrete.* On a compact manifold
modelled on $`\mathbb{R}^n` with $`n \ne 0`, with a finite measure {lean}`μ` that has a smooth
positive density, let {lean}`P` be a formally self-adjoint elliptic classical pseudodifferential
operator of order $`m > 0`. Then a bounded set $`s \subseteq \mathbb{C}` contains only finitely many
eigenvalues of {lean}`P`, the $`z` with $`P u = z u` for some nonzero smooth function $`u`. -/
theorem IsClassicalElliptic.finite_inter_setOf_exists_ne_zero_eq_smul [NeZero n] {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 < m)
    (hPP : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (P v x) ∂μ) {s : Set ℂ}
    (hs : Bornology.IsBounded s) :
    (s ∩ {z | ∃ u, u ≠ 0 ∧ P u = z • u}).Finite := by
  -- A chart partition of `M`, defining the realization of `P` in `L²(M, μ)`.
  obtain ⟨N, c, hc, ψ, hψ, hA, -⟩ := hPe.exists_chartSobolevRealization hμ hm hPP
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- Its spectrum is discrete, and contains every eigenvalue of `P`.
  refine (finite_inter_spectrum_chartSobolevRealization hμ hc ψ hψ P hm
    ⟨_, hA.I_mem_continuousResolventSet⟩ hs).subset ?_
  rintro z ⟨hzs, u, hu, hPu⟩
  refine ⟨hzs, (LinearPMap.mem_spectrum_iff _ z).2 fun hz ↦ hu (ContMDiffMap.toL2_injective μ ?_)⟩
  have h := LinearPMap.eq_zero_of_apply_eq_smul hz
    ⟨_, toLp_mem_domain_chartSobolevRealization hμ hc ψ hψ P hm.le u⟩
    (chartSobolevRealization_toLp_of_eq_smul hμ hc ψ hψ P hm.le hP hPu)
  rw [map_zero, ContMDiffMap.toL2_apply]
  simpa using congrArg Subtype.val h

end TauCeti
