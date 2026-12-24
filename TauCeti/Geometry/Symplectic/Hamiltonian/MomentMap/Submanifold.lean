/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Level.Open
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Level

import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel
import scripts.DocRoles

set_option doc.verso true

/-!
# Regular levels of moment maps as embedded submanifolds

Let $`\mu : M \to \mathfrak{g}^*` be a moment map of an infinitesimal action $`Z \mapsto Z_M` of a
finite-dimensional real Lie algebra $`\mathfrak{g}` on a boundaryless manifold $`M` with a two-form
$`\sigma` ({name}`TauCeti.SmoothTwoForm.IsMomentMap`), and let $`c \in \mathfrak{g}^*` be a *regular
value* of $`\mu`: the differential $`d\mu_x`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.differential`) is surjective at every point of the level
$`\mu^{-1}(c)`. For a symplectic form this holds when the action is locally free along the level
({name}`TauCeti.SmoothTwoForm.IsMomentMap.differential_surjective_iff`), in particular when a Lie
group acts freely
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic")}`TauCeti.SmoothTwoForm.IsMomentMap.differential_surjective_of_stabilizer_eq_bot`).

This file makes the actual level $`\{x \in M \mid \mu(x) = c\}`, with its subspace topology, into an
embedded submanifold of $`M` of dimension $`\dim M - \dim \mathfrak{g}`, and identifies its tangent
spaces and the null directions of the restricted form. This is the manifold $`Z` of
Marsden–Weinstein–Meyer reduction, on which the stabilizer of $`c` acts and whose quotient carries
the reduced form.

* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.levelChartedSpace`: the atlas of the level, modelled
  on {forward_lean}`Fin n → ℝ` for $`n = \dim M - \dim \mathfrak{g}`. The dual space
  $`\mathfrak{g}^*` carries no norm, so the atlas is the atlas
  {name}`TauCeti.regularLevelOnChartedSpace` of the coordinates $`x \mapsto (\mu(x)(b_i))_i` of
  $`\mu` in the basis {name}`Module.finBasis` of $`\mathfrak{g}` over $`\mathbb{R}`,
  on all of $`M`, transported to $`\mu^{-1}(c)` along the
  identity of points.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.isManifold_level` and
  {forward}`TauCeti.SmoothTwoForm.IsMomentMap.isSmoothEmbedding_coe_level`: the level is a smooth
  manifold and its inclusion $`i` is a smooth embedding.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.range_mfderiv_coe_level`: *$`T_x Z = \ker d\mu_x`*,
  and {forward}`TauCeti.SmoothTwoForm.IsMomentMap.range_mfderiv_coe_level_eq_orthogonal`: this is
  the $`\sigma_x`-orthogonal $`(\mathfrak{g} \cdot x)^{\sigma}` of the orbit tangent space.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.ker_bilinFormAt_mpullback_coe_level`: where $`\sigma`
  is nondegenerate and the cocycle of $`\mu` vanishes, *the kernel of $`i^* \sigma` at $`z` consists
  of the tangent vectors that $`di_z` sends into $`\mathfrak{g}_c \cdot z`*, the orbit directions of
  the stabilizer $`\mathfrak{g}_c` of $`c`. This is the kernel condition for $`i^* \sigma` to
  descend to the quotient of the level by the stabilizer
  ({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Descent")}`TauCeti.SmoothTwoForm.existsUnique_isSymplectic_mpullback_eq`).

For a coadjoint-equivariant moment map of a Lie group action, regularity of $`c` propagates to every
point over the coadjoint orbit of $`c`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.differential_surjective_of_apply_eq`),
so the regular-value hypothesis here holds at every value in that orbit.

## References

* J. Marsden, A. Weinstein, _Reduction of symplectic manifolds with symmetry_, Reports on
  Mathematical Physics 5 (1974), 121–130.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (the level $`\mu^{-1}(c)` in the proof of the Marsden–Weinstein–Meyer
  theorem).
* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer, 2013, Corollary 5.14 and
  Proposition 5.38 (regular level sets and their tangent spaces).
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤}
  {c : Module.Dual ℝ 𝔤} {n : ℕ}

/-! ### The atlas of a regular level -/

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A functional is determined by its coordinates in a basis. -/
private theorem eq_iff_forall_finBasis {x : M} :
    μ x = c ↔ x ∈ (⊤ : TopologicalSpace.Opens M) ∧
      (fun i ↦ μ x (Module.finBasis ℝ 𝔤 i)) = fun i ↦ c (Module.finBasis ℝ 𝔤 i) :=
  ⟨fun h ↦ ⟨trivial, by rw [h]⟩, fun h ↦ (Module.finBasis ℝ 𝔤).ext (congrFun h.2)⟩

private theorem isRegularPoint_components_finBasis (h : σ.IsMomentMap a μ)
    (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x)) (x : M) (hx : μ x = c) :
    IsRegularPoint I 𝓘(ℝ, Fin (finrank ℝ 𝔤) → ℝ) (fun y i ↦ μ y (Module.finBasis ℝ 𝔤 i)) x :=
  (h.isRegularPoint_components_iff _).2 (hreg x hx)

omit [FiniteDimensional ℝ 𝔤] in
private theorem finrank_sub_finrank_components (hn : finrank ℝ E - finrank ℝ 𝔤 = n) :
    finrank ℝ E - finrank ℝ (Fin (finrank ℝ 𝔤) → ℝ) = n := by
  rwa [finrank_fin_fun]

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The *atlas of a regular level* $`\mu^{-1}(c)` of a moment map, modelled on {lean}`Fin n → ℝ` for
$`n = \dim M - \dim \mathfrak{g}`: the atlas {name}`TauCeti.regularLevelOnChartedSpace` of the level
of the coordinates of {lean}`μ` in the basis {lean}`Module.finBasis ℝ 𝔤`, on all of {lean}`M`. -/
@[instance_reducible]
def levelChartedSpace (h : σ.IsMomentMap a μ)
    (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
    (hn : finrank ℝ E - finrank ℝ 𝔤 = n) :
    ChartedSpace (Fin n → ℝ) {x : M // μ x = c} :=
  regularLevelOnChartedSpace (fun x _ ↦ (h.contMDiff_components _ x).of_le (by simp))
    (fun _ ↦ eq_iff_forall_finBasis) (h.isRegularPoint_components_finBasis hreg)
    (finrank_sub_finrank_components hn)

variable (h : σ.IsMomentMap a μ) (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  (hn : finrank ℝ E - finrank ℝ 𝔤 = n)

/-- *A regular level of a moment map is a smooth manifold* of dimension
$`\dim M - \dim \mathfrak{g}`, for the atlas
{name}`TauCeti.SmoothTwoForm.IsMomentMap.levelChartedSpace`. -/
theorem isManifold_level :
    letI := h.levelChartedSpace hreg hn
    IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ {x : M // μ x = c} :=
  isManifold_regularLevelOn (by simp) (fun x _ ↦ h.contMDiff_components _ x)
    (fun _ ↦ eq_iff_forall_finBasis) (h.isRegularPoint_components_finBasis hreg)
    (finrank_sub_finrank_components hn)

/-- *A regular level of a moment map is an embedded submanifold*: for the atlas
{name}`TauCeti.SmoothTwoForm.IsMomentMap.levelChartedSpace`, the inclusion $`\mu^{-1}(c) \to M` is a
smooth embedding. -/
theorem isSmoothEmbedding_coe_level :
    letI := h.levelChartedSpace hreg hn
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) I ∞ (Subtype.val : {x : M // μ x = c} → M) :=
  isSmoothEmbedding_coe_regularLevelOn (by simp) (fun x _ ↦ h.contMDiff_components _ x)
    (fun _ ↦ eq_iff_forall_finBasis) (h.isRegularPoint_components_finBasis hreg)
    (finrank_sub_finrank_components hn)

/-- The inclusion of a regular level of a moment map is smooth. -/
theorem contMDiff_coe_level :
    letI := h.levelChartedSpace hreg hn
    ContMDiff 𝓘(ℝ, Fin n → ℝ) I ∞ (Subtype.val : {x : M // μ x = c} → M) :=
  letI := h.levelChartedSpace hreg hn
  (h.isSmoothEmbedding_coe_level hreg hn).contMDiff

/-- *The tangent space of a regular level of a moment map is the kernel of $`d\mu`.* At a point
{lean}`z` of a regular level $`\mu^{-1}(c)`, the differential of the inclusion has range
$`\ker d\mu_z`.
-/
theorem range_mfderiv_coe_level (z : {x : M // μ x = c}) :
    letI := h.levelChartedSpace hreg hn
    LinearMap.range
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I (Subtype.val : {x : M // μ x = c} → M) z).toLinearMap =
      LinearMap.ker (h.differential z) :=
  (range_mfderiv_coe_regularLevelOn (fun x _ ↦ (h.contMDiff_components _ x).of_le (by simp))
    (fun _ ↦ eq_iff_forall_finBasis) (h.isRegularPoint_components_finBasis hreg)
    (finrank_sub_finrank_components hn) z).trans
    (h.ker_mfderiv_components_eq_ker_differential _ z)

/-- *The tangent space of a regular level is the symplectic complement of the orbit.* At a point
{lean}`z` of a regular level $`\mu^{-1}(c)`, the differential of the inclusion has range the
$`\sigma_z`-orthogonal $`(\mathfrak{g} \cdot z)^{\sigma}` of the orbit tangent space. -/
theorem range_mfderiv_coe_level_eq_orthogonal (z : {x : M // μ x = c}) :
    letI := h.levelChartedSpace hreg hn
    LinearMap.range
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I (Subtype.val : {x : M // μ x = c} → M) z).toLinearMap =
      (σ.bilinFormAt z).orthogonal (a.orbitTangent z) := by
  rw [h.range_mfderiv_coe_level hreg hn, h.ker_differential]

/-- *The null directions of the form restricted to a regular level.* At a point {lean}`z` of a
regular level $`\mu^{-1}(c)` where {lean}`σ` is nondegenerate and the cocycle of {lean}`μ` vanishes,
the kernel of the pulled-back form $`i^* \sigma` consists of the tangent vectors that the
differential of the inclusion $`i` sends into the orbit tangent space $`\mathfrak{g}_c \cdot z` of
the stabilizer $`\mathfrak{g}_c` of {lean}`c`. -/
theorem ker_bilinFormAt_mpullback_coe_level (z : {x : M // μ x = c})
    (hσz : (σ.bilinFormAt z).Nondegenerate) (hcz : σ.momentCocycle a μ z = 0) :
    letI := h.levelChartedSpace hreg hn
    letI := h.isManifold_level hreg hn
    LinearMap.ker ((SmoothForm.mpullback Subtype.val (h.contMDiff_coe_level hreg hn) σ).bilinFormAt
        z) =
      ((lieAnnihilator ℝ 𝔤 c).toSubmodule.map (a.eval z)).comap
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I (Subtype.val : {x : M // μ x = c} → M) z).toLinearMap := by
  let := h.levelChartedSpace hreg hn
  have := h.isManifold_level hreg hn
  rw [h.ker_bilinFormAt_mpullback (h.contMDiff_coe_level hreg hn) hσz hcz
    (h.range_mfderiv_coe_level hreg hn z), z.property]

end IsMomentMap

end SmoothTwoForm

end TauCeti
