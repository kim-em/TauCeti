/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain
public import TauCeti.LinearAlgebra.LinearPMap.Shift
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import scripts.DocRoles

set_option doc.verso true

/-!
# Discreteness of the spectrum over a compactly embedded common domain

Let $`\iota : D \to L H` be a compact operator from a Banach space $`D` to a normed space $`H` and
$`A : D \to L H` a bounded operator, and suppose that one shift $`c_0 \cdot \iota - A` is
invertible. In the analysis of Floer trajectories $`\iota` is the compact inclusion $`H^1 \to L^2`
of a common domain and $`A` the asymptotic operator $`J_0 \partial_t + S`. This file shows that the
scalars $`c` at which the shift $`c \cdot \iota - A` fails to be invertible form a discrete set,
consisting of eigenvalues of the pencil.

Write $`K = (c_0 \cdot \iota - A)^{-1} \circ \iota`, a compact operator on $`D`. For $`c \ne c_0`, a
vector $`x` solves $`A x = c \cdot \iota x` exactly when $`K x = (c_0 - c)^{-1} \cdot x`, and
$`c \cdot \iota - A` is $`c_0 \cdot \iota - A` composed with
$`(c_0 - c) \cdot ((c_0 - c)^{-1} - K)`. So the Fredholm alternative for $`K` and the finiteness of
its eigenvalues away from $`0` transfer to the shifts:

* $`c \cdot \iota - A` is invertible exactly when it is injective
  ({forward}`ContinuousLinearMap.isInvertible_smul_sub_iff_injective`), and so is $`A` itself, the
  shift at $`0`
  ({forward}`ContinuousLinearMap.isInvertible_iff_injective_of_isInvertible_smul_sub`);
* only finitely many shifts in a bounded set fail to be invertible
  ({forward}`ContinuousLinearMap.finite_inter_setOf_not_isInvertible_smul_sub`), so near every
  scalar all other shifts are invertible
  ({forward}`ContinuousLinearMap.eventually_isInvertible_smul_sub`);
* the kernel of every shift, the eigenspace of the pencil, is finite dimensional
  ({forward}`ContinuousLinearMap.finiteDimensional_ker_smul_sub`).

Neither injectivity of $`\iota` nor completeness of $`H` is assumed. When $`\iota` is injective and
$`H` is complete these are statements about the partial operator {name}`LinearMap.domainOperator`
applied to ι, A and hι with domain $`\operatorname{range}(\iota)`: its spectrum meets every bounded
set in finitely many points ({forward}`ContinuousLinearMap.finite_inter_spectrum_domainOperator`),
and it consists of eigenvalues ({forward}`ContinuousLinearMap.mem_spectrum_domainOperator_iff`). An
injective shift makes $`\iota` injective on the kernel of $`A`, where the shift agrees with
$`c \cdot \iota` ({forward}`ContinuousLinearMap.injective_comp_subtype_ker_of_injective_smul_sub`).

Over $`\mathbb{R}` or $`\mathbb{C}`, the admissible real shifts, the real $`c` at which
$`(c : \mathbb{k}) \cdot \iota - A` is invertible, are dense
({forward}`ContinuousLinearMap.eventually_isInvertible_ofReal_smul_sub`,
{forward}`ContinuousLinearMap.exists_mem_Ioo_isInvertible_ofReal_smul_sub`). For a continuous family
$`A(t)`, an admissible shift at one time stays admissible nearby
({forward}`ContinuousLinearMap.exists_mem_Ioo_eventually_isInvertible_ofReal_smul_sub`), and over a
compact set $`s` of times, given a nonempty open interval, there is a radius $`\delta > 0` such that
every $`\delta`-ball of times in $`s` carries a common admissible shift from that interval
({forward}`ContinuousLinearMap.exists_pos_forall_exists_mem_Ioo_isInvertible_ofReal_smul_sub`; over
$`\mathbb{R}`, with the shift chosen for every time and written $`A - c \cdot \iota`,
{forward}`ContinuousLinearMap.exists_pos_exists_forall_mem_Ioo_isInvertible_sub_smul`). These are
the local choices from which constructions along a path of unbounded self-adjoint operators, such as
the spectral flow of the bounded transforms $`c A (c \iota - A)^{-1}`, are glued.

Over $`\mathbb{R}`, the eigenvalues of the pencil $`B x = c \iota x`, the $`c` at which
$`B - c \iota` has a nonzero kernel, are finitely many in a bounded set
({forward}`ContinuousLinearMap.finite_inter_support_finrank_ker_sub_smul`), so the number of
eigenvalues in a bounded open interval, counted with multiplicity, is a finite sum. It vanishes on
an interval without eigenvalues
({forward}`ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero`, and in either order
between two points joined by invertible shifts,
{forward}`ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero_and_eq_zero`), is the
multiplicity of the only eigenvalue on an interval with one
({forward}`ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_finrank`), and is additive at
a point that is not an eigenvalue
({forward}`ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_add`), and so is the signed
count from one point to another
({forward}`ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_sub_finsum_eq_add`).

## Main results

* {forward}`ContinuousLinearMap.isInvertible_smul_sub_iff_injective`: a shift is invertible exactly
  when it is injective.
* {forward}`ContinuousLinearMap.isInvertible_iff_injective_of_isInvertible_smul_sub`: $`A` is
  invertible exactly when it is injective.
* {forward}`ContinuousLinearMap.finite_inter_setOf_not_isInvertible_smul_sub`: the non-invertible
  shifts in a bounded set are finitely many.
* {forward}`ContinuousLinearMap.eventually_isInvertible_smul_sub`: the non-invertible shifts are
  isolated.
* {forward}`ContinuousLinearMap.finiteDimensional_ker_smul_sub`: the kernels of the shifts are
  finite dimensional.
* {forward}`ContinuousLinearMap.finite_inter_spectrum_domainOperator`: the spectrum of the partial
  operator meets every bounded set in a finite set.
* {forward}`ContinuousLinearMap.mem_spectrum_domainOperator_iff`: its spectrum consists of its
  eigenvalues.
* {forward}`ContinuousLinearMap.exists_mem_Ioo_isInvertible_ofReal_smul_sub`: every open interval
  contains an admissible real shift.
* {forward}`ContinuousLinearMap.exists_pos_forall_exists_mem_Ioo_isInvertible_ofReal_smul_sub`:
  uniformly local admissible real shifts along a compact family.
* {forward}`ContinuousLinearMap.exists_pos_exists_forall_mem_Ioo_isInvertible_sub_smul`: the same
  over $`\mathbb{R}`, as a choice of shift at every time.
* {forward}`ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_add`: the number of
  eigenvalues of a real pencil in an open interval is additive.

## References

* T. Kato, _Perturbation Theory for Linear Operators_, Theorem III.6.29 (operators with compact
  resolvent have discrete spectrum).
* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1–33, Section 4 (paths of self-adjoint operators on a compactly embedded common
  domain).
-/

public section

open Filter Function Metric Set Topology

namespace ContinuousLinearMap

section Field

variable {𝕜 D H : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {ι A : D →L[𝕜] H} {c₀ c : 𝕜}

/-- A shift $`c \cdot \iota - A` differs from the shift $`c_0 \cdot \iota - A` by
$`(c_0 - c) \cdot \iota`. -/
private theorem smul_sub_eq_smul_sub_sub (c₀ c : 𝕜) (ι A : D →L[𝕜] H) :
    c • ι - A = (c₀ • ι - A) - (c₀ - c) • ι := by
  rw [sub_smul]
  abel

/-- Away from an invertible shift $`c_0 \cdot \iota - A`, a vector is killed by the shift
$`c \cdot \iota - A` exactly when it is an eigenvector of $`(c_0 \cdot \iota - A)^{-1} \circ \iota`
with eigenvalue $`(c_0 - c)^{-1}`. -/
private theorem smul_sub_apply_eq_zero_iff (h₀ : (c₀ • ι - A).IsInvertible) (hc : c ≠ c₀)
    (x : D) :
    (c • ι - A) x = 0 ↔ ((c₀ • ι - A).inverse ∘L ι) x = (c₀ - c)⁻¹ • x := by
  have hc' : c₀ - c ≠ 0 := sub_ne_zero.2 hc.symm
  calc (c • ι - A) x = 0 ↔ (c₀ • ι - A) x = (c₀ - c) • ι x := by
        rw [smul_sub_eq_smul_sub_sub c₀, sub_apply, sub_eq_zero, smul_apply]
    _ ↔ (c₀ • ι - A).inverse ((c₀ - c) • ι x) = x := eq_comm.trans h₀.inverse_apply_eq.symm
    _ ↔ _ := by simp [eq_inv_smul_iff₀ hc']

/-- *Fredholm alternative for shifts.* If {lean}`ι` is compact and one shift $`c_0 \cdot \iota - A`
is invertible, a shift $`c \cdot \iota - A` is invertible exactly when it is injective. -/
theorem isInvertible_smul_sub_iff_injective [CompleteSpace D] (hcpt : IsCompactOperator ι)
    (h₀ : (c₀ • ι - A).IsInvertible) :
    (c • ι - A).IsInvertible ↔ Injective (c • ι - A) := by
  refine ⟨fun h ↦ h.bijective.1, fun hinj ↦ ?_⟩
  rcases eq_or_ne c c₀ with rfl | hc
  · exact h₀
  set K : D →L[𝕜] D := (c₀ • ι - A).inverse ∘L ι
  have hK : IsCompactOperator K := hcpt.clm_comp _
  have hc' : c₀ - c ≠ 0 := sub_ne_zero.2 hc.symm
  -- `(c₀ - c)⁻¹` is not an eigenvalue of the compact operator `K`, so it is a resolvent point.
  have hnot : ¬Module.End.HasEigenvalue (K : Module.End 𝕜 D) (c₀ - c)⁻¹ := fun he ↦ by
    obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    refine hx.2 (hinj ?_)
    rw [map_zero, smul_sub_apply_eq_zero_iff h₀ hc]
    exact Module.End.mem_eigenspace_iff.1 hx.1
  have hres := (hK.hasEigenvalue_or_mem_resolventSet (inv_ne_zero hc')).resolve_left hnot
  rw [spectrum.mem_resolventSet_iff] at hres
  -- `c • ι - A = (c₀ • ι - A) ∘ ((c₀ - c) • ((c₀ - c)⁻¹ - K))`, a composition of invertible maps.
  have hfac : c • ι - A = (c₀ • ι - A) ∘L (algebraMap 𝕜 (D →L[𝕜] D) (c₀ - c) *
      (algebraMap 𝕜 (D →L[𝕜] D) (c₀ - c)⁻¹ - K)) := by
    ext x
    have hKx : (c₀ • ι - A) (K x) = ι x := h₀.self_apply_inverse (ι x)
    have hu : (algebraMap 𝕜 (D →L[𝕜] D) (c₀ - c) *
        (algebraMap 𝕜 (D →L[𝕜] D) (c₀ - c)⁻¹ - K)) x = x - (c₀ - c) • K x := by
      simp [smul_sub, smul_smul, hc', -map_sub]
    rw [comp_apply, hu]
    simp only [map_sub, map_smul, hKx, sub_apply, smul_apply, sub_smul]
    abel
  rw [hfac]
  exact h₀.comp (isInvertible_iff_isUnit.2 ((isUnit_iff_ne_zero.2 hc').map _ |>.mul hres))

/-- *Fredholm alternative over a compactly embedded domain.* If {lean}`ι` is compact and one shift
$`c_0 \cdot \iota - A` is invertible, {lean}`A` itself is invertible exactly when it is injective.
-/
theorem isInvertible_iff_injective_of_isInvertible_smul_sub [CompleteSpace D]
    (hcpt : IsCompactOperator ι) (h₀ : (c₀ • ι - A).IsInvertible) :
    A.IsInvertible ↔ Injective A := by
  refine ⟨fun h ↦ h.bijective.1, fun hinj ↦ ?_⟩
  have h := (isInvertible_smul_sub_iff_injective (c := 0) hcpt h₀).2 fun x y hxy ↦
    hinj (by simpa using hxy)
  rwa [zero_smul, zero_sub, isInvertible_neg_iff] at h

/-- If a shift $`c \cdot \iota - A` is injective, {lean}`ι` is injective on the kernel of {lean}`A`:
a vector killed by both {lean}`A` and {lean}`ι` is killed by $`c \cdot \iota - A`. -/
theorem injective_comp_subtype_ker_of_injective_smul_sub (h : Injective (c • ι - A)) :
    Injective ((ι : D →ₗ[𝕜] H) ∘ₗ A.ker.subtype) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  rintro ⟨x, hx⟩ hιx
  have hAx : A x = 0 := hx
  rw [LinearMap.mem_ker] at hιx
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, coe_coe] at hιx
  simpa using h (a₁ := x) (a₂ := 0) (by simp [hAx, hιx])

/-- *Discreteness of the spectrum over a compactly embedded domain.* If {lean}`ι` is compact and one
shift $`c_0 \cdot \iota - A` is invertible, only finitely many shifts $`c \cdot \iota - A` with $`c`
in a bounded set fail to be invertible. -/
theorem finite_inter_setOf_not_isInvertible_smul_sub [CompleteSpace D]
    (hcpt : IsCompactOperator ι) (h₀ : (c₀ • ι - A).IsInvertible) {s : Set 𝕜}
    (hs : Bornology.IsBounded s) :
    (s ∩ {c | ¬(c • ι - A).IsInvertible}).Finite := by
  obtain ⟨r, hr⟩ := hs.subset_closedBall c₀
  set K : D →L[𝕜] D := (c₀ • ι - A).inverse ∘L ι
  have hK : IsCompactOperator K := hcpt.clm_comp _
  have hR : 0 < max r 1 := lt_max_of_lt_right one_pos
  -- The shifts `c` correspond injectively to eigenvalues `(c₀ - c)⁻¹` of `K` of norm at least
  -- `(max r 1)⁻¹`, which are finitely many.
  have hinj : Injective fun c : 𝕜 ↦ (c₀ - c)⁻¹ :=
    inv_injective.comp fun _ _ h ↦ sub_right_injective h
  refine (hK.finite_eigenvalues_norm_ge (inv_pos.2 hR)).preimage hinj.injOn |>.subset ?_
  rintro c ⟨hcs, hcA⟩
  have hc : c ≠ c₀ := by rintro rfl; exact hcA h₀
  have hc' : 0 < ‖c₀ - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hc.symm)
  obtain ⟨x, hx, hx0⟩ : ∃ x, (c • ι - A) x = 0 ∧ x ≠ 0 := by
    by_contra! h
    exact hcA ((isInvertible_smul_sub_iff_injective hcpt h₀).2
      ((injective_iff_map_eq_zero _).2 h))
  refine ⟨Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 ((smul_sub_apply_eq_zero_iff h₀ hc x).1 hx), hx0⟩, ?_⟩
  rw [norm_inv]
  refine inv_anti₀ hc' ?_
  rw [norm_sub_rev, ← dist_eq_norm]
  exact (mem_closedBall.1 (hr hcs)).trans (le_max_left _ _)

/-- *Isolation of the non-invertible shifts.* If {lean}`ι` is compact and one shift
$`c_0 \cdot \iota - A` is invertible, then near every scalar {lean}`c₁`, every other shift
$`c \cdot \iota - A` is invertible. -/
theorem eventually_isInvertible_smul_sub [CompleteSpace D] (hcpt : IsCompactOperator ι)
    (h₀ : (c₀ • ι - A).IsInvertible) (c₁ : 𝕜) :
    ∀ᶠ c in 𝓝[≠] c₁, (c • ι - A).IsInvertible := by
  have hF := finite_inter_setOf_not_isInvertible_smul_sub hcpt h₀ (isBounded_closedBall (x := c₁)
    (r := 1))
  have hnhds : ((closedBall c₁ 1 ∩ {c | ¬(c • ι - A).IsInvertible}) \ {c₁})ᶜ ∈ 𝓝 c₁ :=
    hF.sdiff.isClosed.compl_mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds hnhds, nhdsWithin_le_nhds (closedBall_mem_nhds c₁ one_pos),
    self_mem_nhdsWithin] with c hc hball hne
  by_contra h
  exact hc ⟨⟨hball, h⟩, hne⟩

/-- *Finite multiplicity.* If {lean}`ι` is compact and one shift $`c_0 \cdot \iota - A` is
invertible, the kernel of every shift $`c \cdot \iota - A`, the space of solutions of
$`A x = c \cdot \iota x`, is finite dimensional: on it, $`x` is
$`(c_0 - c) \cdot (c_0 \cdot \iota - A)^{-1} (\iota x)`, an eigenvector of a compact operator. -/
theorem finiteDimensional_ker_smul_sub [CompleteSpace 𝕜] (hcpt : IsCompactOperator ι)
    (h₀ : (c₀ • ι - A).IsInvertible) (c : 𝕜) : FiniteDimensional 𝕜 (c • ι - A).ker := by
  rcases eq_or_ne c c₀ with rfl | hc
  · rw [LinearMap.ker_eq_bot.2 h₀.bijective.1]
    infer_instance
  have hK : IsCompactOperator ((c₀ • ι - A).inverse ∘L ι) := hcpt.clm_comp _
  have := hK.finiteDimensional_eigenspace (inv_ne_zero (sub_ne_zero.2 hc.symm))
  refine Submodule.finiteDimensional_of_le
    (S₂ := Module.End.eigenspace ((c₀ • ι - A).inverse ∘L ι).toLinearMap (c₀ - c)⁻¹)
    fun x hx ↦ ?_
  exact Module.End.mem_eigenspace_iff.2 ((smul_sub_apply_eq_zero_iff h₀ hc x).1 hx)

/-- *Discreteness of the spectrum of an operator on a compactly embedded domain.* If {lean}`ι` is
compact and injective and $`\operatorname{domainOperator}(\iota, A, h_\iota)` has a resolvent point,
its spectrum meets every bounded set in finitely many points. -/
theorem finite_inter_spectrum_domainOperator [CompleteSpace D] [CompleteSpace H]
    (hcpt : IsCompactOperator ι) {hι : Injective ι}
    (h₀ : (ι.toLinearMap.domainOperator A.toLinearMap hι).continuousResolventSet.Nonempty)
    {s : Set 𝕜} (hs : Bornology.IsBounded s) :
    (s ∩ (ι.toLinearMap.domainOperator A.toLinearMap hι).spectrum).Finite := by
  obtain ⟨c₀, hc₀⟩ := h₀
  refine (finite_inter_setOf_not_isInvertible_smul_sub hcpt
    (mem_continuousResolventSet_domainOperator_iff.1 hc₀) hs).subset
      fun c ⟨hcs, hc⟩ ↦ ⟨hcs, fun h ↦ ?_⟩
  exact (LinearPMap.mem_spectrum_iff _ c).1 hc (mem_continuousResolventSet_domainOperator_iff.2 h)

/-- *The spectrum of an operator on a compactly embedded domain consists of eigenvalues.* If
{lean}`ι` is compact and injective and $`\operatorname{domainOperator}(\iota, A, h_\iota)` has a
resolvent point, then {lean}`c` lies in its spectrum exactly when it is an eigenvalue: the kernel of
the shift by {lean}`c` is nonzero. -/
theorem mem_spectrum_domainOperator_iff [CompleteSpace D] [CompleteSpace H]
    (hcpt : IsCompactOperator ι) {hι : Injective ι}
    (h₀ : (ι.toLinearMap.domainOperator A.toLinearMap hι).continuousResolventSet.Nonempty) :
    c ∈ (ι.toLinearMap.domainOperator A.toLinearMap hι).spectrum ↔
      ((ι.toLinearMap.domainOperator A.toLinearMap hι).subScalar c).ker ≠ ⊥ := by
  obtain ⟨c₀, hc₀⟩ := h₀
  rw [LinearPMap.mem_spectrum_iff, mem_continuousResolventSet_domainOperator_iff,
    isInvertible_smul_sub_iff_injective hcpt (mem_continuousResolventSet_domainOperator_iff.1 hc₀)]
  refine not_congr ⟨fun hinj ↦ (Submodule.eq_bot_iff _).2 fun y hy ↦ ?_, fun hker ↦ ?_⟩
  · -- An eigenvector `ι x` gives `(c • ι - A) x = 0`, so `x = 0`.
    obtain ⟨hy, hAy⟩ := LinearPMap.mem_ker_subScalar_iff.1 hy
    obtain ⟨x, rfl⟩ := (LinearMap.mem_domain_domainOperator_iff _ _ hι).1 hy
    rw [LinearMap.domainOperator_apply_mk] at hAy
    have hAx : A x = c • ι x := by simpa using hAy
    have hx : x = 0 := hinj (by rw [map_zero, sub_apply, smul_apply, hAx, sub_self])
    simp [hx]
  · -- If `(c • ι - A) x = 0`, then `ι x` is an eigenvector, hence `0`.
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ hι ?_
    have hmem : ι x ∈ ((ι.toLinearMap.domainOperator A.toLinearMap hι).subScalar c).ker :=
      LinearPMap.mem_ker_subScalar_iff.2 ⟨LinearMap.apply_mem_domain_domainOperator _ _ hι x,
        (LinearMap.domainOperator_apply_mk _ _ hι x _).trans
          (by simpa using (sub_eq_zero.1 hx).symm)⟩
    rw [hker, Submodule.mem_bot] at hmem
    rw [hmem, map_zero]

end Field

section RCLike

variable {𝕜 D H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D] [CompleteSpace D] [NormedAddCommGroup H]
  [NormedSpace 𝕜 H] {ι A : D →L[𝕜] H} {c₀ : 𝕜}

/-- *Density of the admissible real shifts.* If {lean}`ι` is compact and one shift
$`c_0 \cdot \iota - A` is invertible, then near every real {lean}`c₁`, every other real shift
$`(c : \mathbb{k}) \cdot \iota - A` is invertible. -/
theorem eventually_isInvertible_ofReal_smul_sub (hcpt : IsCompactOperator ι)
    (h₀ : (c₀ • ι - A).IsInvertible) (c₁ : ℝ) :
    ∀ᶠ c : ℝ in 𝓝[≠] c₁, ((c : 𝕜) • ι - A).IsInvertible :=
  (RCLike.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ hc ↦
    (RCLike.ofReal_injective (K := 𝕜)).ne hc).eventually
    (eventually_isInvertible_smul_sub hcpt h₀ (c₁ : 𝕜))

/-- If {lean}`ι` is compact and one shift $`c_0 \cdot \iota - A` is invertible, every nonempty open
interval contains a real $`c` at which the shift $`(c : \mathbb{k}) \cdot \iota - A` is invertible.
-/
theorem exists_mem_Ioo_isInvertible_ofReal_smul_sub (hcpt : IsCompactOperator ι)
    (h₀ : (c₀ • ι - A).IsInvertible) {p q : ℝ} (hpq : p < q) :
    ∃ c ∈ Ioo p q, ((c : 𝕜) • ι - A).IsInvertible := by
  have hmem : Ioo p q ∈ 𝓝[≠] ((p + q) / 2) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨c, hc, hcq⟩ := ((eventually_isInvertible_ofReal_smul_sub hcpt h₀ ((p + q) / 2)).and
    hmem).exists
  exact ⟨c, hcq, hc⟩

/-- *Locally admissible real shifts.* Let {lean}`ι` be compact and {lean}`A` a family of operators
continuous within {lean}`s` at {lean}`t`, such that some shift {lean}`c₀ • ι - A t` is invertible.
Every nonempty open interval contains a real $`c` such that $`(c : \mathbb{k}) \cdot \iota - A u` is
invertible for all $`u` in {lean}`s` near {lean}`t`. -/
theorem exists_mem_Ioo_eventually_isInvertible_ofReal_smul_sub {X : Type*} [TopologicalSpace X]
    (hcpt : IsCompactOperator ι) {A : X → D →L[𝕜] H} {s : Set X} {t : X}
    (hA : ContinuousWithinAt A s t) (h₀ : (c₀ • ι - A t).IsInvertible) {p q : ℝ} (hpq : p < q) :
    ∃ c ∈ Ioo p q, ∀ᶠ u in 𝓝[s] t, ((c : 𝕜) • ι - A u).IsInvertible := by
  obtain ⟨c, hc, hinv⟩ := exists_mem_Ioo_isInvertible_ofReal_smul_sub hcpt h₀ hpq
  exact ⟨c, hc, (continuousWithinAt_const.sub hA).eventually hinv.eventually_nhds⟩

/-- *Uniformly local admissible real shifts.* Let {lean}`ι` be compact and {lean}`A` a family of
operators continuous on a compact set {lean}`s`, such that every $`A(t)` with $`t \in s` has some
invertible shift $`c_0 \cdot \iota - A t`. Given a nonempty open interval, there is a radius
$`\delta > 0` such that for every $`t \in s` some real $`c` in the interval makes
$`(c : \mathbb{k}) \cdot \iota - A u` invertible for all $`u \in s` within $`\delta` of $`t`. -/
theorem exists_pos_forall_exists_mem_Ioo_isInvertible_ofReal_smul_sub {X : Type*}
    [PseudoMetricSpace X] (hcpt : IsCompactOperator ι) {A : X → D →L[𝕜] H} {s : Set X}
    (hs : IsCompact s) (hA : ContinuousOn A s)
    (h₀ : ∀ t ∈ s, ∃ c₀ : 𝕜, (c₀ • ι - A t).IsInvertible) {p q : ℝ} (hpq : p < q) :
    ∃ δ > 0, ∀ t ∈ s, ∃ c ∈ Ioo p q, ∀ u ∈ s, dist u t < δ →
      ((c : 𝕜) • ι - A u).IsInvertible := by
  -- Each time `t` has an admissible shift `c t` on `V t ∩ s` for an open neighbourhood `V t`.
  have key : ∀ t : s, ∃ c ∈ Ioo p q, ∃ V : Set X, IsOpen V ∧ (t : X) ∈ V ∧
      ∀ u ∈ V ∩ s, ((c : 𝕜) • ι - A u).IsInvertible := fun t ↦ by
    obtain ⟨c₀, hc₀⟩ := h₀ t t.property
    obtain ⟨c, hc, hev⟩ :=
      exists_mem_Ioo_eventually_isInvertible_ofReal_smul_sub hcpt (hA t t.property) hc₀ hpq
    obtain ⟨V, hVo, htV, hV⟩ := mem_nhdsWithin.1 hev
    exact ⟨c, hc, V, hVo, htV, hV⟩
  choose c hc V hVo htV hV using key
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hs hVo
    fun t ht ↦ mem_iUnion.2 ⟨⟨t, ht⟩, htV _⟩
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  obtain ⟨i, hi⟩ := hball t ht
  exact ⟨c i, hc i, fun u hu hut ↦ hV i u ⟨hi (mem_ball.2 hut), hu⟩⟩

end RCLike

section Real

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : D →L[ℝ] H}

/-- *Uniformly local admissible shifts, chosen.* Let {lean}`ι` be compact and {lean}`A` a family of
real operators continuous on a compact set {lean}`s`, such that every $`A(t)` with $`t \in s` has
some invertible shift $`c_0 \cdot \iota - A t`. Given a nonempty open interval $`(p, q)`, there are
a radius $`\delta > 0` and a choice $`c t \in (p, q)` for every $`t \in s` such that
$`A u - c t \cdot \iota` is invertible for all $`u \in s` within $`\delta` of $`t`. -/
theorem exists_pos_exists_forall_mem_Ioo_isInvertible_sub_smul {X : Type*} [PseudoMetricSpace X]
    (hcpt : IsCompactOperator ι) {A : X → D →L[ℝ] H} {s : Set X} (hs : IsCompact s)
    (hA : ContinuousOn A s) (h₀ : ∀ t ∈ s, ∃ c₀ : ℝ, (c₀ • ι - A t).IsInvertible) {p q : ℝ}
    (hpq : p < q) :
    ∃ δ > 0, ∃ c : X → ℝ, (∀ t ∈ s, c t ∈ Ioo p q) ∧
      ∀ t ∈ s, ∀ u ∈ s, dist u t < δ → (A u - c t • ι).IsInvertible := by
  obtain ⟨δ, hδ, hloc⟩ :=
    exists_pos_forall_exists_mem_Ioo_isInvertible_ofReal_smul_sub hcpt hs hA h₀ hpq
  choose! c hc hinv using hloc
  exact ⟨δ, hδ, c, hc, fun t ht u hu hut ↦
    isInvertible_sub_comm.1 (by simpa using hinv t ht u hu hut)⟩

end Real

section Count

/-! ### Counting the eigenvalues of a real pencil -/

open Module

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {ι B : D →L[ℝ] H} {c₀ : ℝ}

/-- {lean}`c` contributes nothing to the eigenvalue count when $`B - c \iota` has trivial kernel. -/
private theorem finrank_ker_sub_smul_eq_zero {c : ℝ} (h : (B - c • ι).ker = ⊥) :
    (finrank ℝ (B - c • ι).ker : ℤ) = 0 := by
  rw [h, finrank_bot, Nat.cast_zero]

/-- There are no eigenvalues of the pencil $`B x = c \iota x` in $`(x, y)` if every shift
$`B - c \iota` with $`c` in $`(x, y)` has trivial kernel. -/
theorem finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero {x y : ℝ}
    (h : ∀ c ∈ Ioo x y, (B - c • ι).ker = ⊥) :
    ∑ᶠ c ∈ Ioo x y, (finrank ℝ (B - c • ι).ker : ℤ) = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun c hc ↦ finrank_ker_sub_smul_eq_zero (h c hc)

/-- There are no eigenvalues of the pencil $`B x = c \iota x` strictly between {lean}`x` and
{lean}`y`, in either order, if every shift $`B - c \iota` with $`c` between {lean}`x` and {lean}`y`
is invertible. -/
theorem finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero_and_eq_zero {x y : ℝ}
    (h : ∀ c ∈ uIcc x y, (B - c • ι).IsInvertible) :
    ∑ᶠ c ∈ Ioo x y, (finrank ℝ (B - c • ι).ker : ℤ) = 0 ∧
      ∑ᶠ c ∈ Ioo y x, (finrank ℝ (B - c • ι).ker : ℤ) = 0 :=
  ⟨finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero fun c hc ↦
      LinearMap.ker_eq_bot.2 (h c (Ioo_subset_Icc_self.trans Icc_subset_uIcc hc)).injective,
    finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero fun c hc ↦
      LinearMap.ker_eq_bot.2 (h c (Ioo_subset_Icc_self.trans Icc_subset_uIcc' hc)).injective⟩

/-- *A single eigenvalue in an interval.* If $`c \in (x, y)` is the only possible eigenvalue of the
pencil $`B x = c \iota x` in $`(x, y)`, the number of eigenvalues in $`(x, y)`, counted with
multiplicity, is the multiplicity of {lean}`c`. -/
theorem finsum_mem_Ioo_finrank_ker_sub_smul_eq_finrank {x y c : ℝ} (hc : c ∈ Ioo x y)
    (h : ∀ c' ∈ Ioo x y, c' ≠ c → (B - c' • ι).ker = ⊥) :
    ∑ᶠ c' ∈ Ioo x y, (finrank ℝ (B - c' • ι).ker : ℤ) = finrank ℝ (B - c • ι).ker := by
  rw [finsum_mem_inter_support_eq' _ _ {c} fun c' hc' ↦ ⟨fun hc'I ↦ ?_, fun h' ↦ ?_⟩,
    finsum_mem_singleton]
  · by_contra hne
    exact hc' (finrank_ker_sub_smul_eq_zero (h c' hc'I fun hcc ↦ hne (mem_singleton_iff.2 hcc)))
  · rwa [mem_singleton_iff.1 h']

variable [CompleteSpace D]

/-- The eigenvalues of the pencil $`B x = c \iota x`, the $`c` at which $`B - c \iota` has a nonzero
kernel, are finitely many in a bounded set. -/
theorem finite_inter_support_finrank_ker_sub_smul (hι : IsCompactOperator ι)
    (h₀ : (B - c₀ • ι).IsInvertible) {s : Set ℝ} (hs : Bornology.IsBounded s) :
    (s ∩ support fun c ↦ (finrank ℝ (B - c • ι).ker : ℤ)).Finite :=
  (finite_inter_setOf_not_isInvertible_smul_sub hι (isInvertible_sub_comm.1 h₀) hs).subset
    (inter_subset_inter_right _ fun _ hc hinv ↦
      hc (finrank_ker_sub_smul_eq_zero (LinearMap.ker_eq_bot.2
        (isInvertible_sub_comm.1 hinv).injective)))

/-- *The eigenvalue count is additive.* For $`x \le y \le z` with {lean}`y` not an eigenvalue of the
pencil $`B x = c \iota x`, the number of eigenvalues in $`(x, z)`, counted with multiplicity, is the
number in $`(x, y)` plus the number in $`(y, z)`. -/
theorem finsum_mem_Ioo_finrank_ker_sub_smul_eq_add (hι : IsCompactOperator ι)
    (h₀ : (B - c₀ • ι).IsInvertible) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hy : (B - y • ι).ker = ⊥) :
    ∑ᶠ c ∈ Ioo x z, (finrank ℝ (B - c • ι).ker : ℤ) =
      ∑ᶠ c ∈ Ioo x y, (finrank ℝ (B - c • ι).ker : ℤ) +
        ∑ᶠ c ∈ Ioo y z, (finrank ℝ (B - c • ι).ker : ℤ) := by
  set f : ℝ → ℤ := fun c ↦ finrank ℝ (B - c • ι).ker
  have hfin (s : Set ℝ) (hs : Bornology.IsBounded s) : (s ∩ support f).Finite :=
    finite_inter_support_finrank_ker_sub_smul hι h₀ hs
  -- The point `y` contributes nothing, and `(x, z)` minus `y` is `(x, y) ∪ (y, z)`.
  have hsplit : Ioo x z ∩ support f = (Ioo x y ∩ support f) ∪ (Ioo y z ∩ support f) := by
    ext c
    simp only [mem_inter_iff, mem_union, mem_Ioo]
    refine ⟨fun ⟨⟨hxc, hcz⟩, hc⟩ ↦ ?_, ?_⟩
    · have hcy : c ≠ y := by
        rintro rfl
        exact hc (finrank_ker_sub_smul_eq_zero hy)
      rcases hcy.lt_or_gt with h | h
      exacts [Or.inl ⟨⟨hxc, h⟩, hc⟩, Or.inr ⟨⟨h, hcz⟩, hc⟩]
    · rintro (⟨⟨hxc, hcy⟩, hc⟩ | ⟨⟨hyc, hcz⟩, hc⟩)
      exacts [⟨⟨hxc, hcy.trans_le hyz⟩, hc⟩, ⟨⟨hxy.trans_lt hyc, hcz⟩, hc⟩]
  rw [← finsum_mem_inter_support f (Ioo x z), hsplit,
    finsum_mem_union (disjoint_left.2 fun c (h₁ : c ∈ Ioo x y ∩ support f)
      (h₂ : c ∈ Ioo y z ∩ support f) ↦ lt_asymm h₁.1.2 h₂.1.1)
      (hfin _ (isBounded_Ioo _ _)) (hfin _ (isBounded_Ioo _ _)),
    finsum_mem_inter_support, finsum_mem_inter_support]

/-- *The signed eigenvalue count is additive.* Writing $`N(x, y)` for the number of eigenvalues of
the pencil $`B x = c \iota x` in $`(x, y)`, counted with multiplicity, the signed count
$`N(y, x) - N(x, y)` from {lean}`x` to {lean}`y` is additive over {lean}`x`, {lean}`y`, {lean}`z`
when none of them is an eigenvalue. -/
theorem finsum_mem_Ioo_finrank_ker_sub_smul_sub_finsum_eq_add (hι : IsCompactOperator ι)
    (h₀ : (B - c₀ • ι).IsInvertible) {x y z : ℝ} (hx : (B - x • ι).ker = ⊥)
    (hy : (B - y • ι).ker = ⊥) (hz : (B - z • ι).ker = ⊥) :
    ∑ᶠ c ∈ Ioo z x, (finrank ℝ (B - c • ι).ker : ℤ) -
        ∑ᶠ c ∈ Ioo x z, (finrank ℝ (B - c • ι).ker : ℤ) =
      (∑ᶠ c ∈ Ioo y x, (finrank ℝ (B - c • ι).ker : ℤ) -
          ∑ᶠ c ∈ Ioo x y, (finrank ℝ (B - c • ι).ker : ℤ)) +
        (∑ᶠ c ∈ Ioo z y, (finrank ℝ (B - c • ι).ker : ℤ) -
          ∑ᶠ c ∈ Ioo y z, (finrank ℝ (B - c • ι).ker : ℤ)) := by
  have e (u v : ℝ) (h : v ≤ u) : ∑ᶠ c ∈ Ioo u v, (finrank ℝ (B - c • ι).ker : ℤ) = 0 := by
    rw [Ioo_eq_empty_of_le h, finsum_mem_empty]
  have a {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) (hv : (B - v • ι).ker = ⊥) :=
    finsum_mem_Ioo_finrank_ker_sub_smul_eq_add hι h₀ huv hvw hv
  -- In each order of `x`, `y`, `z`, split the interval between the outer two at the middle one.
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;>
    rcases le_total x z with hxz | hzx
  · linarith [a hxy hyz hy, e y x hxy, e z x hxz, e z y hyz]
  · linarith [a hxy hyz hy, e y x hxy, e z x (hxy.trans hyz), e z y hyz]
  · linarith [a hxz hzy hz, e z x hxz, e y x hxy, e y z hzy]
  · linarith [a hzx hxy hx, e x z hzx, e y x hxy, e y z hzy]
  · linarith [a hyx hxz hx, e x y hyx, e z x hxz, e z y hyz]
  · linarith [a hyz hzx hz, e x z hzx, e x y hyx, e z y hyz]
  · linarith [a hzy hyx hy, e x z (hzy.trans hyx), e x y hyx, e y z hzy]
  · linarith [a hzy hyx hy, e x z hzx, e x y hyx, e y z hzy]

end Count

end ContinuousLinearMap
