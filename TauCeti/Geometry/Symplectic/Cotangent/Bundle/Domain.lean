/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Codisc
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.EulerField
public import TauCeti.Geometry.Symplectic.Liouville.LinearAtInfinity
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.FiberBundle.Separation
import scripts.DocRoles

set_option doc.verso true

/-!
# The unit codisc bundle is a Liouville domain

Let $`M` be a compact smooth Riemannian manifold without boundary, with cotangent bundle
$`T\cdot M`, that is {name}`TauCeti.CotangentBundle` applied to $`I` and $`M`, Liouville form
$`\lambda = p\,dq` and canonical symplectic form $`\omega = -d\lambda`, which is nondegenerate
({name}`TauCeti.CotangentBundle.isSymplectic_symplecticForm`). The radial field
$`Z = p\,\partial_p`, the Euler vector field of the bundle, is the Liouville field of the primitive
$`-\lambda` of $`\omega`
({name}`TauCeti.CotangentBundle.symplecticForm_interior_vectorBundleEulerField`).

The unit codisc bundle $`D\cdot M = \{\|p\| \le 1\}` is compact, and it is the sublevel set of the
norm of covectors, which is continuous on $`T\cdot M` and smooth off the zero section. Along the
fibre ray $`t \mapsto t \cdot z` the norm is $`t \mapsto |t|\,\|z_2\|`, so the differential of the
norm sends $`Z` to $`\|z_2\|`
({name}`TauCeti.CotangentBundle.mfderiv_norm_snd_vectorBundleEulerField`), which is $`1 > 0` on the
unit cosphere bundle $`S\cdot M = \{\|p\| = 1\}`. Hence $`(D\cdot M, -\lambda)` is a Liouville
domain in $`(T\cdot M, \omega)` with Liouville field $`p\,\partial_p`
({forward}`TauCeti.CotangentBundle.isLiouvilleDomain_codiscBundle`). It is the Liouville domain on
which the symplectic homology and the capacities of cotangent bundles are computed; its boundary is
$`S\cdot M` ({forward}`TauCeti.CotangentBundle.frontier_codiscBundle`), of restricted contact type
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.ContactType")}`TauCeti.CotangentBundle.isRestrictedContactType_cosphereBundle`).
The flow of $`p\,\partial_p` multiplies the norm of covectors by $`e^t`
({forward}`TauCeti.CotangentBundle.norm_snd_flowOf_vectorBundleEulerField`), so the codisc bundle
$`\{\|p\| \le c\}` of any radius $`c > 0` is a Liouville domain too.

The flow of $`p\,\partial_p` is the fibre dilation $`p \mapsto e^t p`, defined for all time, and it
shrinks every covector into $`D\cdot M`. So $`T\cdot M` is the completion of $`D\cdot M`
({forward}`TauCeti.CotangentBundle.isLiouvilleCompletion_codiscBundle`): every covector outside
$`D\cdot M` is $`e^t p` for exactly one unit covector $`p` and one time $`t > 0`, and the radial
coordinate $`e^t` of the cylindrical end is the norm of the covector
({forward}`TauCeti.CotangentBundle.liouvilleRadialCoordinate_codiscBundle`).

Nearby choices of primitive, base or subset do not give Liouville domains:

* the primitive $`\lambda` itself has differential $`-\omega`, so no set is a Liouville domain for
  $`\omega` with the primitive $`\lambda`
  ({forward}`TauCeti.CotangentBundle.not_isLiouvilleDomain_liouvilleForm`);
* since $`D\cdot M` is compact exactly when $`M` is, the codisc bundle of a noncompact manifold,
  such as $`\mathbb{R}`, is not a Liouville domain
  ({forward}`TauCeti.CotangentBundle.not_isLiouvilleDomain_codiscBundle`);
* the backward flow $`p \mapsto e^{-t} p` of $`p\,\partial_p` preserves every Liouville domain $`W`
  for $`-\lambda`, so $`W` is star-shaped in the fibres and contains the zero covector below each of
  its points ({forward}`TauCeti.CotangentBundle.mk_smul_mem_of_isLiouvilleDomain`). Hence no
  nonempty set of nonzero covectors is such a Liouville domain
  ({forward}`TauCeti.CotangentBundle.not_isLiouvilleDomain_of_forall_snd_ne_zero`): not a shell
  $`\{a \le \|p\| \le b\}`, $`0 < a \le b`
  ({forward}`TauCeti.CotangentBundle.not_isLiouvilleDomain_shell`), nor a finite union of shells.
  For $`a < b`, $`p\,\partial_p` is transverse to the boundary of the shell, but along its inner
  boundary sphere $`\|p\| = a` it points into the shell.

## Main results

* {forward}`TauCeti.CotangentBundle.isLiouvilleDomain_codiscBundle`: $`D\cdot M` is a Liouville
  domain for the canonical symplectic form, with primitive $`-\lambda`.
* {forward}`TauCeti.CotangentBundle.frontier_codiscBundle`: the boundary of $`D\cdot M` is
  $`S\cdot M`.
* {forward}`TauCeti.CotangentBundle.isLiouvilleDomain_setOf_norm_snd_le`,
  {forward}`TauCeti.CotangentBundle.frontier_setOf_norm_snd_le`: the same for the codisc bundle
  $`\{\|p\| \le c\}` of any radius $`c > 0`, with boundary $`\{\|p\| = c\}`.
* {forward}`TauCeti.CotangentBundle.isLiouvilleCompletion_codiscBundle`: $`T\cdot M` is its
  completion.
* {forward}`TauCeti.CotangentBundle.liouvilleRadialCoordinate_codiscBundle`: the radial coordinate
  of the completion is the norm of covectors outside $`D\cdot M`.
* {forward}`TauCeti.CotangentBundle.not_isLiouvilleDomain_liouvilleForm`: $`\lambda` is the
  primitive of no Liouville domain for $`\omega`.
* {forward}`TauCeti.CotangentBundle.not_isLiouvilleDomain_codiscBundle`: the codisc bundle of a
  noncompact manifold is not a Liouville domain.
* {forward}`TauCeti.CotangentBundle.mk_smul_mem_of_isLiouvilleDomain`: a Liouville domain for
  $`-\lambda` is star-shaped in the fibres.
* {forward}`TauCeti.CotangentBundle.not_isLiouvilleDomain_of_forall_snd_ne_zero`,
  {forward}`TauCeti.CotangentBundle.not_isLiouvilleDomain_shell`: sets of nonzero covectors, such as
  shells, are not Liouville domains for $`-\lambda`.

## References

* K. Cieliebak, Y. Eliashberg, _From Stein to Weinstein and Back_, AMS Colloquium Publications 59,
  2012, Section 11.1 (the unit codisc bundle as a Liouville domain).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.2.
-/

public section

open Bundle
open scoped Manifold Topology

namespace TauCeti

namespace CotangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

section Codisc

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] in
/-- *The radial field crosses the unit cosphere bundle outwards.* Along $`S\cdot M`, the
differential of the norm of covectors sends the radial field $`p\,\partial_p` to $`\|p\| = 1 > 0`.
-/
theorem mvfderiv_norm_snd_vectorBundleEulerField_pos {z : CotangentBundle I M}
    (hz : z ∈ cosphereBundle I M) :
    0 < mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun z : CotangentBundle I M ↦ ‖z.snd‖) z
      (vectorBundleEulerField I z) := by
  -- `mvfderiv` is `mfderiv` read in `ℝ`, and the norm of covectors sends `p ∂_p` to `‖p‖`.
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    mfderiv_norm_snd_vectorBundleEulerField (snd_ne_zero_of_mem_cosphereBundle hz)]
  exact (mem_cosphereBundle.1 hz).symm ▸ one_pos

/-- *The unit codisc bundle is a Liouville domain.* For a compact smooth Riemannian manifold
{lean}`M` without boundary, the unit codisc bundle $`D\cdot M` is a Liouville domain in $`T\cdot M`
for the canonical symplectic form $`\omega = -d\lambda`, with primitive $`-\lambda`: its Liouville
field, the radial field $`p\,\partial_p`, points strictly outwards along the unit cosphere bundle,
the level $`\|p\| = 1` of the norm of covectors. -/
theorem isLiouvilleDomain_codiscBundle [CompactSpace M] :
    IsLiouvilleDomain (symplecticForm I M) (-liouvilleForm I M) (codiscBundle I M) where
  isNondegenerate := isSymplectic_symplecticForm.isNondegenerate
  mextDeriv_eq := mextDeriv_neg_liouvilleForm
  isCompact := isCompact_codiscBundle
  subset_interior := by simp [ModelWithCorners.interior_eq_univ]
  exists_liouville_outward :=
    ⟨vectorBundleEulerField I, contMDiff_vectorBundleEulerField,
      symplecticForm_interior_vectorBundleEulerField_eq_coe_neg, fun z ↦ ‖z.snd‖, 1,
      continuous_norm_snd, Set.ext fun _ ↦ mem_codiscBundle, fun z hz ↦
        ⟨contMDiffAt_norm_snd_of_mem_cosphereBundle z hz,
          mvfderiv_norm_snd_vectorBundleEulerField_pos hz⟩⟩

/-- *The boundary of the codisc bundle of radius $`c > 0` is the cosphere bundle of radius
{lean}`c`*: the radial field $`p\,\partial_p` crosses the level $`\|p\| = c` of the norm of
covectors outwards, since the norm of covectors differentiates it to $`\|p\|`. -/
theorem frontier_setOf_norm_snd_le {c : ℝ} (hc : 0 < c) :
    frontier {z : CotangentBundle I M | ‖z.snd‖ ≤ c} = {z | ‖z.snd‖ = c} :=
  frontier_setOf_le_eq_of_mvfderiv_pos (Z := vectorBundleEulerField I) continuous_norm_snd
    fun z hz ↦ by
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
        mfderiv_norm_snd_vectorBundleEulerField ((norm_pos_iff (a := z.snd)).1 (hz ▸ hc)), hz]
      exact hc

/-- *The boundary of the unit codisc bundle is the unit cosphere bundle*: the radial field
$`p\,\partial_p` crosses the level $`\|p\| = 1` of the norm of covectors outwards. -/
theorem frontier_codiscBundle : frontier (codiscBundle I M) = cosphereBundle I M := by
  rw [show codiscBundle I M = {z | ‖z.snd‖ ≤ 1} from Set.ext fun _ ↦ mem_codiscBundle]
  exact frontier_setOf_norm_snd_le one_pos

/-- A unit covector lies on the boundary of the unit codisc bundle. -/
theorem coe_mem_frontier_codiscBundle (s : cosphereBundle I M) :
    (s : CotangentBundle I M) ∈ frontier (codiscBundle I M) := by
  rw [frontier_codiscBundle]
  exact s.property

/-- *The cotangent bundle is the completion of the unit codisc bundle.* For a compact smooth
Riemannian manifold {lean}`M` without boundary, $`T\cdot M` is a completion of the Liouville domain
$`D\cdot M`: the flow $`p \mapsto e^t p` of its Liouville field $`p\,\partial_p` is defined for all
time, and carries every covector into $`D\cdot M`. -/
theorem isLiouvilleCompletion_codiscBundle [CompactSpace M] [T2Space M] :
    IsLiouvilleCompletion (symplecticForm I M) (-liouvilleForm I M) (codiscBundle I M) where
  toIsLiouvilleDomain := isLiouvilleDomain_codiscBundle
  exists_isCompleteVectorField := by
    have hc := isCompleteVectorField_vectorBundleEulerField (I := I)
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (F := E →L[ℝ] ℝ)
    refine ⟨vectorBundleEulerField I, symplecticForm_interior_vectorBundleEulerField_eq_coe_neg, hc,
      fun z ↦ ⟨-‖z.snd‖, ?_⟩⟩
    -- The flow line of `z` is the fibre ray `t ↦ e^t z`.
    rw [flowOf_vectorBundleEulerField, mem_codiscBundle, norm_smul_snd,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp ‖z.snd‖]

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)] in
/-- *The radial flow scales the norm of covectors*: the flow $`p \mapsto e^t p` of the radial field
$`p\,\partial_p` multiplies the norm of covectors by $`e^t`. -/
theorem norm_snd_flowOf_vectorBundleEulerField [T2Space M] (t : ℝ) (z : CotangentBundle I M) :
    ‖(flowOf (vectorBundleEulerField I) t z).snd‖ = Real.exp t * ‖z.snd‖ := by
  rw [flowOf_vectorBundleEulerField, norm_smul_snd, Real.norm_of_nonneg (Real.exp_pos t).le]

/-- *The codisc bundle of radius $`c > 0` is a Liouville domain.* For a compact smooth Riemannian
manifold {lean}`M` without boundary, the closed codisc bundle $`\{\|p\| \le c\}` is a Liouville
domain for the canonical form and the primitive $`-\lambda`: it is the preimage of the unit codisc
bundle under the radial flow at time $`-\log c`. -/
theorem isLiouvilleDomain_setOf_norm_snd_le [CompactSpace M] [T2Space M] {c : ℝ} (hc : 0 < c) :
    IsLiouvilleDomain (symplecticForm I M) (-liouvilleForm I M)
      {z : CotangentBundle I M | ‖z.snd‖ ≤ c} := by
  have h := (isLiouvilleDomain_codiscBundle (I := I) (M := M)).preimage_flowOf
    symplecticForm_interior_vectorBundleEulerField_eq_coe_neg
    isCompleteVectorField_vectorBundleEulerField (-Real.log c)
  convert h using 1
  ext z
  rw [Set.mem_preimage, mem_codiscBundle, norm_snd_flowOf_vectorBundleEulerField, Real.exp_neg,
    Real.exp_log hc, inv_mul_le_one₀ hc, Set.mem_ofPred_eq]

/-- *The radial coordinate of the cotangent bundle is the norm of covectors.* In the completion
$`T\cdot M` of the unit codisc bundle, the radial coordinate $`r` of the cylindrical end
({name}`TauCeti.liouvilleRadialCoordinate`) is $`\|p\|` outside $`D\cdot M`, and $`1` on
$`D\cdot M`. -/
theorem liouvilleRadialCoordinate_codiscBundle [CompactSpace M] [T2Space M]
    (z : CotangentBundle I M) :
    liouvilleRadialCoordinate (vectorBundleEulerField I) (codiscBundle I M) z = max 1 ‖z.snd‖ := by
  have h := isLiouvilleCompletion_codiscBundle (I := I) (M := M)
  rcases le_or_gt ‖z.snd‖ 1 with hz | hz
  · rw [max_eq_left hz]
    exact (h.liouvilleRadialCoordinate_eq_one_iff
      symplecticForm_interior_vectorBundleEulerField_eq_coe_neg).2 (mem_codiscBundle.2 hz)
  have hzpos : 0 < ‖z.snd‖ := zero_lt_one.trans hz
  have hs : normalize z ∈ frontier (codiscBundle I M) :=
    coe_mem_frontier_codiscBundle
      ⟨_, normalize_mem_cosphereBundle ((norm_pos_iff (a := z.snd)).1 hzpos)⟩
  -- `z` is the time-`log ‖z‖` image of the unit covector `z / ‖z‖` under the flow `p ↦ e^t p`.
  have hr := h.liouvilleRadialCoordinate_flowOf
    symplecticForm_interior_vectorBundleEulerField_eq_coe_neg hs (Real.log_nonneg hz.le)
  rw [flowOf_vectorBundleEulerField, Real.exp_log hzpos, mk_norm_smul_normalize] at hr
  rw [hr, max_eq_right hz.le]

end Codisc

/-! ### Sets that are not Liouville domains -/

/-- *The unit codisc bundle of a noncompact manifold is not a Liouville domain*, for any form and
primitive, since $`D\cdot M` is compact exactly when {lean}`M` is
({name}`isCompact_codiscBundle_iff`). This applies for instance to $`M = \mathbb{R}`. -/
theorem not_isLiouvilleDomain_codiscBundle [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] [NoncompactSpace M]
    (ω : SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M))
    (α : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ℝ 1) :
    ¬ IsLiouvilleDomain ω α (codiscBundle I M) := fun h ↦
  not_compactSpace_iff.2 ‹_› (isCompact_codiscBundle_iff.1 h.isCompact)

/-- *The Liouville form itself is not the primitive of a Liouville domain.* For a nonempty manifold
of positive dimension, no set is a Liouville domain for the canonical form $`\omega = -d\lambda`
with the primitive $`\lambda`: its differential is $`-\omega`. The vector field $`Z` with
$`\iota_Z \omega = \lambda` is $`-p\,\partial_p`, which points into the unit codisc bundle. -/
theorem not_isLiouvilleDomain_liouvilleForm [Nonempty M] [Nontrivial E]
    (W : Set (CotangentBundle I M)) :
    ¬ IsLiouvilleDomain (symplecticForm I M) (liouvilleForm I M) W := by
  have : Nonempty (CotangentBundle I M) := ⟨⟨Classical.arbitrary M, 0⟩⟩
  have := not_isLiouvilleDomain_neg_of_mextDeriv_eq (α := -liouvilleForm I M)
    (ω := symplecticForm I M)
    mextDeriv_neg_liouvilleForm W
  rwa [neg_neg] at this

variable [I.Boundaryless] [T2Space M]

/-- *A Liouville domain for $`-\lambda` is star-shaped in the fibres.* If $`W \subseteq T\cdot M` is
a Liouville domain for the canonical form $`\omega = -d\lambda` with the primitive $`-\lambda`, then
with every covector {lean}`z` it contains $`s \cdot z` for $`0 \le s \le 1`, in particular the zero
covector over the same point. The Liouville field is $`p\,\partial_p`, whose flow $`p \mapsto e^t p`
is complete, and the backward flow preserves a Liouville domain. -/
theorem mk_smul_mem_of_isLiouvilleDomain {W : Set (CotangentBundle I M)}
    (h : IsLiouvilleDomain (symplecticForm I M) (-liouvilleForm I M) W)
    {z : CotangentBundle I M} (hz : z ∈ W) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    (⟨z.proj, s • z.snd⟩ : CotangentBundle I M) ∈ W := by
  have hc := isCompleteVectorField_vectorBundleEulerField (I := I)
    (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (F := E →L[ℝ] ℝ)
  -- For `s > 0`, the covector `s • z` is `z` flowed backwards for the time `-log s ≥ 0`.
  have hpos : ∀ s : ℝ, 0 < s → s ≤ 1 → (⟨z.proj, s • z.snd⟩ : CotangentBundle I M) ∈ W :=
    fun s hs hs₁ ↦ by
      have := h.flowOf_neg_mem symplecticForm_interior_vectorBundleEulerField_eq_coe_neg hc hz
        (t := -Real.log s) (neg_nonneg.2 (Real.log_nonpos hs.le hs₁))
      rwa [neg_neg, flowOf_vectorBundleEulerField, Real.exp_log hs] at this
  rcases hs₀.lt_or_eq with hs | rfl
  · exact hpos s hs hs₁
  -- For `s = 0`, the zero covector is the limit of the covectors `s • z` as `s → 0⁺`.
  have hcont : Continuous fun s : ℝ ↦ (⟨z.proj, s • z.snd⟩ : CotangentBundle I M) :=
    (FiberBundle.continuous_totalSpaceMk _ _ z.proj).comp (continuous_id.smul continuous_const)
  refine h.isClosed.mem_of_tendsto
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Filter.Tendsto _ (𝓝[>] (0 : ℝ)) _) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs using hpos s hs.1 hs.2.le

/-- *A Liouville domain for $`-\lambda` meets the zero section*: a nonempty set of nonzero covectors
is not a Liouville domain for the canonical form with the primitive $`-\lambda`. This applies to
every shell $`\{a \le \|p\| \le b\}` with $`0 < a \le b`, and to every finite union of such shells.
For $`a < b`, the Liouville field $`p\,\partial_p` points into the shell along its inner boundary
$`\|p\| = a`. -/
theorem not_isLiouvilleDomain_of_forall_snd_ne_zero {W : Set (CotangentBundle I M)}
    (hW : W.Nonempty) (h₀ : ∀ z ∈ W, z.snd ≠ 0) :
    ¬ IsLiouvilleDomain (symplecticForm I M) (-liouvilleForm I M) W := fun h ↦ by
  obtain ⟨z, hz⟩ := hW
  simpa using h₀ _ (mk_smul_mem_of_isLiouvilleDomain h hz le_rfl zero_le_one)

/-- *A shell of covectors is not a Liouville domain.* For a nonempty manifold of positive dimension
and $`0 < a \le b`, the shell $`\{a \le \|p\| \le b\}` in $`T\cdot M` is not a Liouville domain for
the canonical form with the primitive $`-\lambda`. For $`a < b`, the Liouville field
$`p\,\partial_p` is transverse to both of its boundary components, but it points into the shell
along the inner one $`\|p\| = a`. -/
theorem not_isLiouvilleDomain_shell [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [Nonempty M] [Nontrivial E] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ¬ IsLiouvilleDomain (symplecticForm I M) (-liouvilleForm I M)
      {z : CotangentBundle I M | a ≤ ‖z.snd‖ ∧ ‖z.snd‖ ≤ b} := by
  refine not_isLiouvilleDomain_of_forall_snd_ne_zero ?_ fun z hz h0 ↦ ?_
  · obtain ⟨z, hz⟩ := exists_norm_snd_eq (I := I) (M := M) ha.le
    exact ⟨z, hz.ge, hz ▸ hab⟩
  · rw [Set.mem_ofPred_eq, h0, (ContinuousLinearMap.opNorm_zero_iff _).2 rfl] at hz
    exact ha.not_ge hz.1

end CotangentBundle

end TauCeti
