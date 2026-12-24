/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Reflection
public import TauCeti.Geometry.Manifold.Instances.Stiefel.Fiber
public import TauCeti.Geometry.Manifold.Instances.Stiefel.Homogeneous
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import scripts.DocRoles

set_option doc.verso true

/-!
# Local triviality of the projection of a Stiefel manifold to the first vector

Let $`E` be a real inner product space with unit sphere $`S^n`. An orthonormal $`(k + 1)`-frame
$`(p, u_1, \ldots, u_k)` of $`E` is a point $`p` of the sphere together with an orthonormal
$`k`-frame of the tangent space $`p^{\perp}`, so the projection $`\pi : V_{k+1}(E) \to S^n` to the
first vector ({name}`TauCeti.stiefelProj` applied to $`E`, $`k + 1` and $`0`) has fibre
$`V_k(p^{\perp})` over $`p` ({name}`TauCeti.range_stiefelFrameIncl`). This file shows that $`\pi` is
locally trivial, with fibre the Stiefel manifold $`V_k(F)` of any real inner product space $`F` of
dimension $`n` ({forward}`TauCeti.exists_trivialization_stiefelProj_zero_of_finrank_add_one_eq`), by
explicit charts. This refines
{name (scope := "TauCeti.Geometry.Manifold.Instances.Stiefel.Projection")}`TauCeti.exists_trivialization_stiefelProj_zero`,
with fibre $`V_k(\mathbb{R}^n)`, from which $`\pi` is a Serre fibration and a Hurewicz fibration
({name (scope := "TauCeti.Geometry.Manifold.Instances.Stiefel.Projection")}`TauCeti.TopCat.mem_serreFibrations_stiefelProj_zero`,
{name (scope := "TauCeti.Geometry.Manifold.Instances.Stiefel.Projection")}`TauCeti.isHurewiczFibration_stiefelProj_zero`).
For $`k = 1` this is the unit tangent bundle of the sphere. For $`k = 2` it is the space of
orthonormal triples $`(p, u, v)` parametrizing the round two-spheres of $`S^n` through $`p` tangent
to $`u` and $`v`
({name (scope := "TauCeti.AlgebraicTopology.Sphere.Stiefel.SphereFamily")}`TauCeti.stiefelSphereFamily`),
and this fibration over $`S^n` is the parameter space of the fibered family of two-spheres of the
sphere of Barraud–Damian–Humilière–Oancea (Definition 6.14 and Example 6.16).

The chart around a point $`p_0` ({forward}`TauCeti.stiefelProjTrivialization`) is defined over the
complement of the antipode $`-p_0`. For $`p \ne -p_0`, the rotation $`R_p`, given by
{name}`TauCeti.pairRotation` at $`p_0` and $`p`, in the plane of $`p_0` and $`p`, the product of the
reflections in the hyperplanes orthogonal to $`p_0` and to $`p_0 + p`, is a linear isometry of $`E`
carrying $`p_0` to $`p`, and it depends continuously on $`p`. So $`R_p` carries the frames of
$`p_0^{\perp}` to the frames of $`p^{\perp}`, and a linear isometry
$`\varphi : F \simeq p_0^{\perp}` reads the frames of $`p_0^{\perp}` as frames of $`F`. The chart
sends a frame $`(p, u_1, \ldots, u_k)` with $`p \ne -p_0` to
$`(p, (\varphi^{-1} (R_p^{-1} u_i))_i)`, and its inverse sends $`(p, w)` to
$`(p, (R_p (\varphi w_i))_i)`. At $`p_0` itself $`R_{p_0}` is the identity, so for
$`F = p_0^{\perp}` and $`\varphi` the identity the inverse chart restricts over $`p_0` to the
inclusion of the fibre ({forward}`TauCeti.stiefelProjTrivialization_symm_apply_self`).

## Main declarations

* {forward}`TauCeti.stiefelProjTrivialization`: the chart of the projection to the first vector over
  the complement of the antipode of a point, with fibre $`V_k(F)`.
* {forward}`TauCeti.exists_trivialization_stiefelProj_zero_of_finrank_add_one_eq`: the projection to
  the first vector is locally trivial, with fibre the Stiefel manifold of any space of one dimension
  less.

## References

* N. Steenrod, _The Topology of Fibre Bundles_, Princeton University Press, 1951, §7 (Stiefel
  manifolds as bundles over spheres).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4.2, Definition 6.14 and
  Example 6.16.
-/

public section

noncomputable section

open Bundle Metric Module Set Topology
open scoped RealInnerProductSpace

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {k : ℕ}

/-- The rotation carrying {lean}`p₀` to a point {lean}`p` of the unit sphere carries {lean}`p₀` to
{lean}`p`. -/
private theorem pairRotation_apply_sphere (p₀ p : sphere (0 : E) 1) :
    pairRotation (p₀ : E) p p₀ = p :=
  pairRotation_apply_self (by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere])

omit [InnerProductSpace ℝ E] in
/-- A point of the unit sphere other than the antipode of {lean}`p₀` does not cancel {lean}`p₀`, so
the rotation carrying {lean}`p₀` to it depends continuously on it. -/
private theorem add_ne_zero_of_ne_neg_sphere {p₀ p : sphere (0 : E) 1} (h : p ≠ -p₀) :
    (p₀ : E) + p ≠ 0 :=
  fun h' => h (Subtype.ext (by simpa using eq_neg_of_add_eq_zero_right h'))

/-- The vectors after the first of an orthonormal frame $`(p, u_1, \ldots, u_k)`, rotated back from
$`p` to {lean}`p₀`, lie in $`p_0^{\perp}`. -/
private theorem pairRotation_symm_apply_mem (p₀ : sphere (0 : E) 1) (v : stiefel E (k + 1))
    (i : Fin k) :
    (pairRotation (p₀ : E) (stiefelProj E (k + 1) 0 v)).symm (v.val i.succ) ∈
      (ℝ ∙ (p₀ : E))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
    ← LinearIsometryEquiv.inner_map_eq_flip, pairRotation_apply_sphere, coe_stiefelProj]
  exact (mem_stiefel_iff.1 v.property).inner_eq_zero (Fin.succ_ne_zero i).symm

/-- The fibre coordinate of the chart {forward}`TauCeti.stiefelProjTrivialization`: the vectors
after the first of an orthonormal frame $`(p, u_1, \ldots, u_k)`, rotated back from $`p` to
{lean}`p₀` and read in {lean}`F` through {lean}`φ`. -/
private def fiberFrame (p₀ : sphere (0 : E) 1) (φ : F ≃ₗᵢ[ℝ] (ℝ ∙ (p₀ : E))ᗮ)
    (v : stiefel E (k + 1)) : stiefel F k :=
  ⟨fun i => φ.symm ⟨_, pairRotation_symm_apply_mem p₀ v i⟩,
    mem_stiefel_iff.2 <|
      ((((mem_stiefel_iff.1 v.property).comp _ (Fin.succ_injective k)).comp_linearIsometryEquiv
        (pairRotation (p₀ : E) (stiefelProj E (k + 1) 0 v)).symm).codRestrict _
          (pairRotation_symm_apply_mem p₀ v)).comp_linearIsometryEquiv φ.symm⟩

/-- The inverse of the chart {forward}`TauCeti.stiefelProjTrivialization`: a point $`p` of the
sphere and a frame $`w` of {lean}`F`, read in $`p_0^{\perp}` through {lean}`φ` and rotated from
{lean}`p₀` to $`p`, give the orthonormal frame $`(p, R_p(\varphi(w_1)), \ldots, R_p(\varphi(w_k)))`.
-/
private def baseFrame (p₀ : sphere (0 : E) 1) (φ : F ≃ₗᵢ[ℝ] (ℝ ∙ (p₀ : E))ᗮ)
    (q : sphere (0 : E) 1 × stiefel F k) : stiefel E (k + 1) :=
  pairRotation (p₀ : E) q.1 • stiefelFrameIncl p₀ k
    ⟨fun i => φ (q.2.val i),
      mem_stiefel_iff.2 ((mem_stiefel_iff.1 q.2.property).comp_linearIsometryEquiv φ)⟩

private theorem coe_baseFrame (p₀ : sphere (0 : E) 1) (φ : F ≃ₗᵢ[ℝ] (ℝ ∙ (p₀ : E))ᗮ)
    (q : sphere (0 : E) 1 × stiefel F k) :
    (baseFrame p₀ φ q : Fin (k + 1) → E) =
      Matrix.vecCons (q.1 : E) fun i => pairRotation (p₀ : E) q.1 (φ (q.2.val i)) := by
  refine funext (Fin.cases ?_ fun i => ?_)
  · simp [baseFrame, pairRotation_apply_sphere]
  · simp [baseFrame]

private theorem stiefelProj_baseFrame (p₀ : sphere (0 : E) 1) (φ : F ≃ₗᵢ[ℝ] (ℝ ∙ (p₀ : E))ᗮ)
    (q : sphere (0 : E) 1 × stiefel F k) :
    stiefelProj E (k + 1) 0 (baseFrame p₀ φ q) = q.1 := by
  rw [baseFrame, stiefelProj_smul, stiefelProj_zero_stiefelFrameIncl]
  exact Subtype.ext ((LinearIsometryEquiv.coe_smul_unitSphere _ _).trans
    (pairRotation_apply_sphere p₀ q.1))

private theorem baseFrame_fiberFrame (p₀ : sphere (0 : E) 1) (φ : F ≃ₗᵢ[ℝ] (ℝ ∙ (p₀ : E))ᗮ)
    (v : stiefel E (k + 1)) :
    baseFrame p₀ φ (stiefelProj E (k + 1) 0 v, fiberFrame p₀ φ v) = v := by
  refine Subtype.ext (funext (Fin.cases ?_ fun i => ?_))
  · simp [coe_baseFrame]
  · simp [coe_baseFrame, fiberFrame]

private theorem fiberFrame_baseFrame (p₀ : sphere (0 : E) 1) (φ : F ≃ₗᵢ[ℝ] (ℝ ∙ (p₀ : E))ᗮ)
    (q : sphere (0 : E) 1 × stiefel F k) : fiberFrame p₀ φ (baseFrame p₀ φ q) = q.2 := by
  refine Subtype.ext (funext fun i => ?_)
  simp [fiberFrame, stiefelProj_baseFrame, coe_baseFrame]

/-- *The chart of the projection of the Stiefel manifold to the first vector* over the complement of
the antipode of a point {lean}`p₀` of the unit sphere, with fibre the Stiefel manifold $`V_k(F)` of
a space {lean}`F` identified with $`p_0^{\perp}` by a linear isometry {lean}`φ`. It sends a frame
$`(p, u_1, \ldots, u_k)` with $`p \ne -p_0` to $`p` and the frame $`(\varphi^{-1} (R_p^{-1} u_i))_i`
of {lean}`F`, where $`R_p`, given by {name}`TauCeti.pairRotation` at $`p_0` and $`p`, is the
rotation carrying {lean}`p₀` to $`p`; its inverse sends $`(p, w)` to the frame
$`(p, R_p(\varphi(w_1)), \ldots, R_p(\varphi(w_k)))`. -/
def stiefelProjTrivialization (p₀ : sphere (0 : E) 1) (φ : F ≃ₗᵢ[ℝ] (ℝ ∙ (p₀ : E))ᗮ) (k : ℕ) :
    Trivialization (stiefel F k) (stiefelProj E (k + 1) 0) where
  toFun v := (stiefelProj E (k + 1) 0 v, fiberFrame p₀ φ v)
  invFun q := baseFrame p₀ φ q
  source := stiefelProj E (k + 1) 0 ⁻¹' {-p₀}ᶜ
  target := {-p₀}ᶜ ×ˢ univ
  map_source' _ hv := ⟨hv, mem_univ _⟩
  map_target' q hq := by
    rw [mem_preimage, stiefelProj_baseFrame]
    exact hq.1
  left_inv' v _ := baseFrame_fiberFrame p₀ φ v
  right_inv' q _ := Prod.ext (stiefelProj_baseFrame p₀ φ q) (fiberFrame_baseFrame p₀ φ q)
  open_source := isOpen_compl_singleton.preimage (continuous_stiefelProj 0)
  open_target := isOpen_compl_singleton.prod isOpen_univ
  continuousOn_toFun := by
    refine (continuous_stiefelProj 0).continuousOn.prodMk ?_
    refine IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_pi.2 fun i => ?_)
    refine φ.symm.continuous.comp_continuousOn
      (IsInducing.subtypeVal.continuousOn_iff.2 ?_)
    exact ContinuousOn.pairRotation_symm_apply
      (continuous_subtypeVal.comp (continuous_stiefelProj 0)).continuousOn
      ((continuous_apply i.succ).comp continuous_subtypeVal).continuousOn
      fun _ hv => add_ne_zero_of_ne_neg_sphere hv
  continuousOn_invFun := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    simp only [Function.comp_def, coe_baseFrame]
    refine (continuous_subtypeVal.comp continuous_fst).continuousOn.matrixVecCons
      (continuousOn_pi.2 fun i => ?_)
    exact ContinuousOn.pairRotation_apply (continuous_subtypeVal.comp continuous_fst).continuousOn
      ((continuous_subtypeVal.comp φ.continuous).comp
        ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd))).continuousOn
      fun _ hq => add_ne_zero_of_ne_neg_sphere hq.1
  baseSet := {-p₀}ᶜ
  open_baseSet := isOpen_compl_singleton
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

variable (p₀ : sphere (0 : E) 1) (φ : F ≃ₗᵢ[ℝ] (ℝ ∙ (p₀ : E))ᗮ)

@[simp]
theorem stiefelProjTrivialization_baseSet :
    (stiefelProjTrivialization p₀ φ k).baseSet = {-p₀}ᶜ :=
  (rfl)

/-- The base point lies in the base of its chart. -/
theorem mem_stiefelProjTrivialization_baseSet :
    p₀ ∈ (stiefelProjTrivialization p₀ φ k).baseSet :=
  ne_neg_of_mem_unit_sphere ℝ p₀

/-- The fibre coordinate of the chart {name}`TauCeti.stiefelProjTrivialization`: the {lean}`i`th
vector of the frame of {lean}`F` attached to a frame $`(p, u_1, \ldots, u_k)` is
$`\varphi^{-1}(R_p^{-1}(u_{i+1}))`. -/
theorem coe_stiefelProjTrivialization_snd_apply (v : stiefel E (k + 1)) (i : Fin k) :
    ((φ (((stiefelProjTrivialization p₀ φ k v).2 : Fin k → F) i) : (ℝ ∙ (p₀ : E))ᗮ) : E) =
      (pairRotation (p₀ : E) (v.val 0)).symm (v.val i.succ) := by
  simp [stiefelProjTrivialization, fiberFrame]

/-- The inverse of the chart {name}`TauCeti.stiefelProjTrivialization` sends a point $`p` and a
frame $`w` of {lean}`F` to the frame $`(p, R_p(\varphi(w_1)), \ldots, R_p(\varphi(w_k)))`. -/
@[simp]
theorem coe_stiefelProjTrivialization_symm_apply (q : sphere (0 : E) 1 × stiefel F k) :
    ((stiefelProjTrivialization p₀ φ k).toOpenPartialHomeomorph.symm q : Fin (k + 1) → E) =
      Matrix.vecCons (q.1 : E) fun i => pairRotation (p₀ : E) q.1 (φ (q.2.val i)) :=
  coe_baseFrame p₀ φ q

/-- *The inverse chart over the base point is the inclusion of the fibre.* With fibre $`p_0^{\perp}`
itself, the inverse of the chart around {lean}`p₀` sends $`(p_0, w)` to the frame $`(p_0, w)`
({name}`TauCeti.stiefelFrameIncl`). -/
theorem stiefelProjTrivialization_symm_apply_self (w : stiefel (ℝ ∙ (p₀ : E))ᗮ k) :
    (stiefelProjTrivialization p₀ (LinearIsometryEquiv.refl ℝ _) k).toOpenPartialHomeomorph.symm
      (p₀, w) = stiefelFrameIncl p₀ k w :=
  Subtype.ext (by simp)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- *The projection of a Stiefel manifold to the first vector is locally trivial.* For a real inner
product space {lean}`F` of dimension one less than {lean}`E`, every point of the unit sphere of
{lean}`E` lies in the base of a chart of the projection $`V_{k+1}(E) \to S^n` with fibre $`V_k(F)`.
-/
theorem exists_trivialization_stiefelProj_zero_of_finrank_add_one_eq
    (hF : finrank ℝ F + 1 = finrank ℝ E) :
    ∃ e : Trivialization (stiefel F k) (stiefelProj E (k + 1) 0), p₀ ∈ e.baseSet := by
  have h : finrank ℝ F = finrank ℝ (ℝ ∙ (p₀ : E))ᗮ := by
    have h₁ := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (p₀ : E))
    rw [finrank_span_singleton (ne_zero_of_mem_unit_sphere p₀)] at h₁
    omega
  exact ⟨stiefelProjTrivialization p₀ ((stdOrthonormalBasis ℝ F).equiv
    (stdOrthonormalBasis ℝ (ℝ ∙ (p₀ : E))ᗮ) (finCongr h)) k,
    mem_stiefelProjTrivialization_baseSet _ _⟩

end TauCeti
