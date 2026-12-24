/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Capacity.HoferZehnder
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Codisc
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Fiberwise
import TauCeti.Geometry.Symplectic.Capacity.Retract
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Thom
import TauCeti.Topology.Homeomorph.SetCongr
import scripts.DocRoles

set_option doc.verso true

/-!
# Capacities of unit codisc bundles under fibre dilation and change of metric

Let $`M` be a manifold with cotangent bundle $`T\cdot M`, canonical symplectic form $`\omega`, and a
continuous Riemannian metric, with unit codisc bundle $`D\cdot M = \{\|p\| \le 1\}`. This file
compares the $`\pi_1`-sensitive Hofer–Zehnder capacities $`c^{\circ}_{\mathrm{HZ}}(U; W)` of subsets
of $`T\cdot M` ({name}`TauCeti.SmoothTwoForm.contractibleHZCapacity`) through two facts.

* *Fibre dilation.* For $`c > 0`, the fibre dilation $`\delta_c : p \mapsto c \cdot p`
  ({name}`TauCeti.CotangentBundle.fiberDilation`) pulls $`\omega` back to $`c \cdot \omega`
  ({name}`TauCeti.CotangentBundle.mpullback_vectorBundleScalarDiffeomorph_symplecticForm`), so by
  the invariance and conformality of the capacity it multiplies every capacity by $`c`:
  $`c^{\circ}_{\mathrm{HZ}}(\delta_c U; \delta_c W) = c \cdot c^{\circ}_{\mathrm{HZ}}(U; W)`
  ({forward}`TauCeti.CotangentBundle.contractibleHZCapacity_image_fiberDilation`). This uses no
  metric.
* *Contractibility in $`T\cdot M`.* The radial retraction $`p \mapsto p / \max 1 \|p\|` of
  $`T\cdot M` onto $`D\cdot M` ({name}`TauCeti.gaugeDiscBundleHomotopyEquiv` for the fibre gauge
  $`p \mapsto \|p\|`) carries a null-homotopy in $`T\cdot M` of a loop of $`D\cdot M` to one in
  $`D\cdot M`. So testing contractibility of fast periodic orbits in $`D\cdot M` or in $`T\cdot M`
  gives the same capacity,
  $`c^{\circ}_{\mathrm{HZ}}(D\cdot M) = c^{\circ}_{\mathrm{HZ}}(D\cdot M; T\cdot M)`
  ({forward}`TauCeti.CotangentBundle.contractibleHZCapacity_univ_codiscBundle`).

Together: a set $`K` of covectors of norm at most $`c`, $`c > 0`, lies in $`\delta_c(D\cdot M)`, so
$`c^{\circ}_{\mathrm{HZ}}(K; T\cdot M) \le c \cdot c^{\circ}_{\mathrm{HZ}}(D\cdot M)`
({forward}`TauCeti.CotangentBundle.contractibleHZCapacity_univ_le_ofReal_mul_of_forall_norm_le`). On
a compact manifold, every compact subset of $`T\cdot M` has bounded norm, and $`D\cdot M` is
compact, so $`c^{\circ}_{\mathrm{HZ}}(D\cdot M) < \infty` exactly when every compact
$`K \subseteq T\cdot M` has $`c^{\circ}_{\mathrm{HZ}}(K; T\cdot M) < \infty`
({forward}`TauCeti.CotangentBundle.contractibleHZCapacity_codiscBundle_lt_top_iff`). The right-hand
side does not mention the metric: whether the unit codisc bundle of a compact manifold has finite
capacity is the same for all continuous Riemannian metrics
({forward}`TauCeti.CotangentBundle.contractibleHZCapacity_codiscBundle_lt_top_of_lt_top`). This is
how a finiteness theorem proved for one metric, such as the criteria of Barraud, Damian, Humilière
and Oancea for manifolds abundant with two-spheres, holds for every metric. Quantitatively, if the
dual norms of two metrics satisfy $`\|p\|_1 \le c \|p\|_2`, then
$`D\cdot_2 M \subseteq \delta_c(D\cdot_1 M)` and
$`c^{\circ}_{\mathrm{HZ}}(D\cdot_2 M) \le c \cdot c^{\circ}_{\mathrm{HZ}}(D\cdot_1 M)`.

## Main results

* {forward}`TauCeti.CotangentBundle.contractibleHZCapacity_image_fiberDilation`: fibre dilation by
  $`c > 0` multiplies capacities by $`c`.
* {forward}`TauCeti.CotangentBundle.contractibleHZCapacity_univ_codiscBundle`:
  $`c^{\circ}_{\mathrm{HZ}}(D\cdot M; T\cdot M) = c^{\circ}_{\mathrm{HZ}}(D\cdot M)`.
* {forward}`TauCeti.CotangentBundle.contractibleHZCapacity_univ_le_ofReal_mul_of_forall_norm_le`: a
  set of covectors of norm at most $`c` has capacity at most
  $`c \cdot c^{\circ}_{\mathrm{HZ}}(D\cdot M)` in $`T\cdot M`.
* {forward}`TauCeti.CotangentBundle.contractibleHZCapacity_codiscBundle_lt_top_iff`: on a compact
  manifold, $`c^{\circ}_{\mathrm{HZ}}(D\cdot M) < \infty` exactly when every compact subset of
  $`T\cdot M` has finite capacity in $`T\cdot M`.
* {forward}`TauCeti.CotangentBundle.contractibleHZCapacity_codiscBundle_lt_top_of_lt_top`: on a
  compact manifold, finiteness of $`c^{\circ}_{\mathrm{HZ}}(D\cdot M)` for one continuous Riemannian
  metric gives it for every other.

## References

* H. Hofer, E. Zehnder, _Symplectic Invariants and Hamiltonian Dynamics_, Birkhäuser, 1994,
  Chapter 3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

universe u

namespace TauCeti

namespace CotangentBundle

section Dilation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- *Fibre dilation multiplies capacities.* The fibre dilation $`p \mapsto c \cdot p` of the
cotangent bundle by $`c > 0` pulls the canonical symplectic form back to $`c \cdot \omega`, so it
multiplies the $`\pi_1`-sensitive Hofer–Zehnder capacity of every set, in every ambient set, by
{lean}`c`. -/
theorem contractibleHZCapacity_image_fiberDilation {c : ℝ} (hc : 0 < c)
    (W U : Set (CotangentBundle I M)) :
    (symplecticForm I M).contractibleHZCapacity (fiberDilation I M hc.ne' '' W)
        (fiberDilation I M hc.ne' '' U) =
      ENNReal.ofReal c * (symplecticForm I M).contractibleHZCapacity W U := by
  have hω := isSymplectic_symplecticForm (I := I) (M := M) |>.isNondegenerate
  rw [fiberDilation_def, hω.contractibleHZCapacity_image _
      (mpullback_vectorBundleScalarDiffeomorph_symplecticForm hc.ne'),
    hω.contractibleHZCapacity_smul hc]

end Dilation

section Riemannian

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type u}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Metric

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]

/-- *The capacity of the unit codisc bundle in the cotangent bundle.* Testing contractibility of
fast periodic orbits in $`T\cdot M` instead of in $`D\cdot M` does not change the capacity of
$`D\cdot M`, since $`D\cdot M` is a retract of $`T\cdot M`, through the radial retraction
$`p \mapsto p / \max 1 \|p\|`. -/
theorem contractibleHZCapacity_univ_codiscBundle :
    (symplecticForm I M).contractibleHZCapacity univ (codiscBundle I M) =
      (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) (codiscBundle I M) := by
  -- `D*M` is the disc bundle of the fibre gauge `z ↦ ‖z.2‖`, whose radial retraction is the
  -- homotopy inverse of the inclusion `D*M → T*M`.
  refine isSymplectic_symplecticForm.isNondegenerate.contractibleHZCapacity_univ_eq_of_retraction
    ((Homeomorph.setCongr (codiscBundle_eq_gaugeDiscBundle I M).symm).toContinuousMap.comp
      (gaugeDiscBundleHomotopyEquiv isFiberGauge_norm_snd).symm.toFun) (fun z ↦ ?_) subset_rfl
  ext1
  simp [max_eq_left (mem_codiscBundle.1 z.property)]

/-- *A bound by the capacity of the unit codisc bundle.* A set {lean}`K` of covectors of norm at
most {lean}`c`, $`c > 0`, has capacity at most $`c \cdot c^{\circ}_{\mathrm{HZ}}(D\cdot M)` in
$`T\cdot M`: it lies in the fibre dilate of $`D\cdot M` by {lean}`c`. Taking for {lean}`K` the unit
codisc bundle of a second metric, on whose covectors the dual norm of the first metric is at most
{lean}`c` times that of the second, this compares the capacities of the two unit codisc bundles. -/
theorem contractibleHZCapacity_univ_le_ofReal_mul_of_forall_norm_le {c : ℝ} (hc : 0 < c)
    {K : Set (CotangentBundle I M)} (hK : ∀ z ∈ K, ‖z.snd‖ ≤ c) :
    (symplecticForm I M).contractibleHZCapacity univ K ≤
      ENNReal.ofReal c *
        (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) (codiscBundle I M) := by
  set δ := fiberDilation I M hc.ne'
  -- `K` lies in `δ(D*M)`: a covector `z` of norm at most `c` is `δ(z / c)`.
  have hKδ : K ⊆ δ '' codiscBundle I M := fun z hz ↦ by
    refine ⟨δ.symm z, ?_, δ.apply_symm_apply z⟩
    simpa [δ, norm_smul_snd, abs_of_pos hc, inv_mul_le_one₀ hc] using hK z hz
  calc (symplecticForm I M).contractibleHZCapacity univ K
      ≤ (symplecticForm I M).contractibleHZCapacity univ (δ '' codiscBundle I M) :=
        SmoothTwoForm.contractibleHZCapacity_mono subset_rfl hKδ
    _ = (symplecticForm I M).contractibleHZCapacity (δ '' univ) (δ '' codiscBundle I M) := by
        rw [image_univ_of_surjective (f := δ) δ.surjective]
    _ = _ := by
        rw [contractibleHZCapacity_image_fiberDilation hc,
          contractibleHZCapacity_univ_codiscBundle]

/-- *Every compact set of covectors has finite capacity if $`D\cdot M` has.* If
$`c^{\circ}_{\mathrm{HZ}}(D\cdot M) < \infty`, then every compact subset of $`T\cdot M` has finite
capacity in $`T\cdot M`: its covectors have bounded norm. -/
theorem contractibleHZCapacity_univ_lt_top_of_isCompact {K : Set (CotangentBundle I M)}
    (hK : IsCompact K)
    (h : (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) (codiscBundle I M) < ⊤) :
    (symplecticForm I M).contractibleHZCapacity univ K < ⊤ := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image continuous_norm_snd.continuousOn
  have hc : 0 < max C 1 := one_pos.trans_le (le_max_right _ _)
  exact (contractibleHZCapacity_univ_le_ofReal_mul_of_forall_norm_le hc
    fun z hz ↦ (hC ⟨z, hz, rfl⟩).trans (le_max_left _ _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

/-- *Finiteness of the capacity of $`D\cdot M` does not depend on the metric.* On a compact manifold
with a continuous Riemannian metric, the unit codisc bundle has finite $`\pi_1`-sensitive
Hofer–Zehnder capacity exactly when every compact subset of the cotangent bundle has finite capacity
in $`T\cdot M`. The right-hand side does not involve the metric, so
$`c^{\circ}_{\mathrm{HZ}}(D\cdot M) < \infty` for one continuous Riemannian metric on {lean}`M`
exactly when it holds for every one. -/
theorem contractibleHZCapacity_codiscBundle_lt_top_iff [CompactSpace M] :
    (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) (codiscBundle I M) < ⊤ ↔
      ∀ K : Set (CotangentBundle I M), IsCompact K →
        (symplecticForm I M).contractibleHZCapacity univ K < ⊤ := by
  refine ⟨fun h K hK ↦ contractibleHZCapacity_univ_lt_top_of_isCompact hK h, fun h ↦ ?_⟩
  rw [← contractibleHZCapacity_univ_codiscBundle]
  exact h _ isCompact_codiscBundle

end Metric

variable [CompactSpace M]

/-- *Finiteness of $`c^{\circ}_{\mathrm{HZ}}(D\cdot M)` for one metric gives it for every metric.*
On a compact manifold with two continuous Riemannian metrics {lean}`g₁` and {lean}`g₂`, if the unit
codisc bundle of {lean}`g₁` has finite $`\pi_1`-sensitive Hofer–Zehnder capacity, so has the unit
codisc bundle of {lean}`g₂`. -/
theorem contractibleHZCapacity_codiscBundle_lt_top_of_lt_top
    (g₁ g₂ : RiemannianBundle fun x : M ↦ TangentSpace I x)
    (hg₁ : letI := g₁; IsContMDiffRiemannianBundle I 0 E fun x : M ↦ TangentSpace I x)
    (hg₂ : letI := g₂; IsContMDiffRiemannianBundle I 0 E fun x : M ↦ TangentSpace I x)
    (h : letI := g₁
      (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) (codiscBundle I M) < ⊤) :
    letI := g₂
    (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) (codiscBundle I M) < ⊤ := by
  have hK : ∀ K : Set (CotangentBundle I M), IsCompact K →
      (symplecticForm I M).contractibleHZCapacity univ K < ⊤ := by
    let := g₁
    exact contractibleHZCapacity_codiscBundle_lt_top_iff.1 h
  let := g₂
  exact contractibleHZCapacity_codiscBundle_lt_top_iff.2 hK

end Riemannian

end CotangentBundle

end TauCeti
