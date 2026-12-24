/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.Projectivization.Atlas
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Topology.Algebra.Projectivization.Veronese
public import TauCeti.Topology.Algebra.Projectivization.ZeroLocus

import Mathlib.Algebra.MvPolynomial.Funext
import scripts.DocRoles

set_option doc.verso true

/-!
# The Veronese map is a closed analytic embedding

The Veronese map $`\operatorname{veronese}(\Bbbk, d)` sends $`[v]` to the point of
$`\mathbb{P}(\operatorname{Fin}(\operatorname{veroneseDim}(m + 1, d)) \to \Bbbk)` whose homogeneous
coordinates are the monomials of degree $`d` in $`v`. The manifold structure of projective space is
defined on $`\mathbb{P}(\operatorname{Fin}(n + 1) \to \Bbbk)`, so the Veronese map is read through
an injective linear map $`f` from its space of homogeneous coordinates to
{forward_lean}`Fin (n + 1) → 𝕜`, such as a reindexing of the monomials by a linear equivalence when
{forward_lean (ns := TauCeti)}`veroneseDim (m + 1) d = n + 1`, or its composite with a linear
inclusion into a larger projective space. The resulting map
$`\operatorname{map}(f, hf) \circ \operatorname{veronese}(\Bbbk, d)` is given in homogeneous
coordinates by the polynomial map $`f \circ \operatorname{veroneseMonomials}(d)`, so it is analytic
({forward}`Projectivization.contMDiff_map_comp_veronese`); over $`\mathbb{C}` it is holomorphic.

The target $`\mathbb{P}(\operatorname{Fin}(\operatorname{veroneseDim}(m + 1, d)) \to \Bbbk)` can
also carry its own atlas {name}`Projectivization.finChartedSpace`, the standard atlas pulled back
along the canonical reindexing of the homogeneous coordinates by
{forward_lean (ns := TauCeti)}`Fin (veroneseDim (m + 1) d - 1 + 1)`. For it, the Veronese map itself
is analytic ({forward}`Projectivization.contMDiff_veronese`).

For positive degree $`e + 1` it is moreover an immersion. On the affine open where the $`i`-th
homogeneous coordinate is nonzero, the coordinates $`y_{e e_i + e_j}` of the image of $`[v]` are the
coordinates of $`v i^e \cdot v` ({name}`TauCeti.veroneseLocalInverse_veroneseMonomials`). Composed
with a linear left inverse $`g` of $`f`, they induce the map
$`\operatorname{linearProjection}(\operatorname{veroneseLocalInverse}(\Bbbk, e, i) \circ g)`,
analytic on an open neighbourhood of the image
({name}`Projectivization.contMDiffOn_linearProjection`), which is a left inverse of the Veronese map
near $`[v]` ({name}`Projectivization.leftInvOn_linearProjection_veroneseLocalInverse`), so its
differential is injective ({forward}`Projectivization.isImmersion_map_comp_veronese`). Since
projective space is compact and the Veronese map of positive degree is injective, it is a closed
embedding ({name}`Projectivization.isClosedEmbedding_map_comp_veronese`), and hence a closed
analytic embedding ({forward}`Projectivization.isSmoothEmbedding_map_comp_veronese`).

## Main results

* {forward}`TauCeti.contDiff_veroneseMonomials`: the vector of monomials of degree $`d` is a $`C^r`
  function of the vector, for every $`r`.
* {forward}`Projectivization.contMDiff_map_comp_veronese`: the Veronese map, read through an
  injective linear map, is $`C^r` for every $`r`, including the analytic order $`\omega`.
* {forward}`Projectivization.contMDiff_veronese`: the Veronese map is $`C^r` for every $`r`, for the
  atlas {name}`Projectivization.finChartedSpace` on its target.
* {forward}`Projectivization.isImmersion_map_comp_veronese`: for positive degree it is an immersion.
* {forward}`Projectivization.isSmoothEmbedding_map_comp_veronese`: for positive degree it is a
  $`C^r` embedding over $`\mathbb{R}` or $`\mathbb{C}`, with closed image by
  {name}`Projectivization.isClosedEmbedding_map_comp_veronese`.
* {forward}`TauCeti.exists_map_veronese_mem_affineOpen_iff`: a hypersurface $`\{g = 0\}` of degree
  $`e` is the preimage of a hyperplane under the Veronese map of degree $`e`, read through a
  suitable linear isomorphism.

## References

* J. Harris, _Algebraic Geometry: A First Course_, Graduate Texts in Mathematics 133, Springer,
  1992, Lecture 2, Example 2.4.
* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Chapter 0, §1.
-/

public section

open Set Function Topology Manifold
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {N : ℕ}

/-- The vector of monomials of degree {lean}`d` of $`v` is a $`C^r` function of $`v`, for every
{lean}`r`. -/
@[fun_prop]
theorem contDiff_veroneseMonomials (d : ℕ) {r : ℕ∞ω} :
    ContDiff 𝕜 r (veroneseMonomials (N := N) (K := 𝕜) d) :=
  contDiff_pi.2 fun k ↦ by
    simp only [veroneseMonomials_apply]
    exact contDiff_prod fun i _ ↦ (contDiff_pi.1 contDiff_id i).pow _

end TauCeti

namespace Projectivization

open TauCeti

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m n d : ℕ}

/-- The Veronese map, read through an injective linear map {lean}`f` from its space of homogeneous
coordinates to {lean}`Fin (n + 1) → 𝕜`, is $`C^r` for every {lean}`r`; for $`r = \omega` it is
analytic. Over $`\mathbb{C}` it is holomorphic. -/
theorem contMDiff_map_comp_veronese
    (f : (Fin (veroneseDim (m + 1) d) → 𝕜) →ₗ[𝕜] Fin (n + 1) → 𝕜) (hf : Injective f)
    (r : ℕ∞ω) : ContMDiff 𝓘(𝕜, Fin m → 𝕜) 𝓘(𝕜, Fin n → 𝕜) r (map f hf ∘ veronese 𝕜 d) :=
  contMDiff_of_contDiffOn (F := f ∘ veroneseMonomials d)
    ((⟨f, LinearMap.continuous_on_pi f⟩ : (Fin (veroneseDim (m + 1) d) → 𝕜) →L[𝕜]
      Fin (n + 1) → 𝕜).contDiff.comp (contDiff_veroneseMonomials d)).contDiffOn
    (fun _ hv ↦ (map_ne_zero_iff f hf).2 (veroneseMonomials_ne_zero d hv))
    fun _ _ ↦ by simp [map_mk]

/-- The Veronese map of degree {lean}`d` is $`C^r` for every {lean}`r`, from
{lean}`ℙ 𝕜 (Fin (m + 1) → 𝕜)` with its standard atlas to
{lean}`ℙ 𝕜 (Fin (veroneseDim (m + 1) d) → 𝕜)` with the atlas {name}`finChartedSpace`. For
$`r = \omega` it is analytic; over $`\mathbb{C}` it is holomorphic. -/
theorem contMDiff_veronese (d : ℕ) (r : ℕ∞ω) :
    letI := finChartedSpace 𝕜 (veroneseDim (m + 1) d)
    ContMDiff 𝓘(𝕜, Fin m → 𝕜) 𝓘(𝕜, Fin (veroneseDim (m + 1) d - 1) → 𝕜) r
      (veronese (N := m + 1) 𝕜 d) :=
  -- After reindexing, the Veronese map is read through the reindexing linear equivalence.
  contMDiff_finChartedSpace_iff.2 ⟨continuous_veronese d, by
    rw [coe_finSubOneAddOneHomeomorph]
    exact contMDiff_map_comp_veronese _ (LinearEquiv.injective _) r⟩

end NontriviallyNormedField

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {m n d : ℕ}

/-- *The Veronese map is an immersion.* For positive degree, the Veronese map read through an
injective linear map {lean}`f` is a $`C^r` immersion for every $`r \ge 1`. Near a point where the
$`i`-th homogeneous coordinate is nonzero, it has the analytic left inverse
$`[w] \mapsto [\operatorname{veroneseLocalInverse}(\Bbbk, d - 1, i, g(w))]` for a linear left
inverse $`g` of {lean}`f`. -/
theorem isImmersion_map_comp_veronese (hd : d ≠ 0)
    (f : (Fin (veroneseDim (m + 1) d) → 𝕜) →ₗ[𝕜] Fin (n + 1) → 𝕜) (hf : Injective f)
    {r : ℕ∞ω} (hr : 1 ≤ r) :
    IsImmersion 𝓘(𝕜, Fin m → 𝕜) 𝓘(𝕜, Fin n → 𝕜) r (map f hf ∘ veronese 𝕜 d) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  rw [isImmersion_iff_forall_isImmersionAt]
  intro x
  obtain ⟨i, hi⟩ := exists_mem_affineOpen x
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  have hx := mapsTo_map_comp_veronese_linearProjectionDomain hf hg i hi
  have hs := isOpen_linearProjectionDomain
    (LinearMap.continuous_on_pi (veroneseLocalInverse 𝕜 e i ∘ₗ g))
  exact ((contMDiff_map_comp_veronese f hf r).contMDiffOn (s := univ))
    |>.isImmersionAt_of_comp_eventuallyEq_id isOpen_univ (mem_univ x) hr
    (((contMDiffOn_linearProjection (veroneseLocalInverse 𝕜 e i ∘ₗ g) r _ hx).contMDiffAt
      (hs.mem_nhds hx)).mdifferentiableAt hr0)
    (Filter.eventuallyEq_of_mem ((isOpen_affineOpen i).mem_nhds hi)
      (leftInvOn_linearProjection_veroneseLocalInverse hf hg i))

/-- *The Veronese map is a closed analytic embedding.* For positive degree, the Veronese map read
through an injective linear map is a $`C^r` embedding for every $`r \ge 1`, including the analytic
order $`\omega`; its image is closed by
{name}`Projectivization.isClosedEmbedding_map_comp_veronese`. Over $`\mathbb{C}` it is a holomorphic
embedding. -/
theorem isSmoothEmbedding_map_comp_veronese (hd : d ≠ 0)
    (f : (Fin (veroneseDim (m + 1) d) → 𝕜) →ₗ[𝕜] Fin (n + 1) → 𝕜) (hf : Injective f)
    {r : ℕ∞ω} (hr : 1 ≤ r) :
    IsSmoothEmbedding 𝓘(𝕜, Fin m → 𝕜) 𝓘(𝕜, Fin n → 𝕜) r (map f hf ∘ veronese 𝕜 d) :=
  ⟨isImmersion_map_comp_veronese hd f hf hr,
    (isClosedEmbedding_map_comp_veronese hd f hf).isEmbedding⟩

end RCLike

end Projectivization

/-! ### Hypersurfaces as hyperplane sections -/

namespace TauCeti

open MvPolynomial
open scoped Matrix

/-- *A hypersurface is a hyperplane section through the Veronese map.* For a nonzero homogeneous
polynomial {lean}`g` of degree {lean}`e`, the Veronese map of degree {lean}`e`, read through a
suitable linear isomorphism $`f` of its space of homogeneous coordinates, sends a point of
$`\mathbb{CP}^n` into the standard affine open $`U_i` exactly when it lies off the hypersurface
$`\{g = 0\}`. So the hypersurface $`\{g = 0\}` is the preimage of the hyperplane $`\{x_i = 0\}`
under this map. -/
theorem exists_map_veronese_mem_affineOpen_iff {n e : ℕ} {g : MvPolynomial (Fin (n + 1)) ℂ}
    (hg : g.IsHomogeneous e) (hg0 : g ≠ 0) :
    ∃ (i : Fin (veroneseDim (n + 1) e - 1 + 1))
      (f : (Fin (veroneseDim (n + 1) e) → ℂ) →ₗ[ℂ] Fin (veroneseDim (n + 1) e - 1 + 1) → ℂ)
      (hf : Injective f), ∀ x : ℙ ℂ (Fin (n + 1) → ℂ),
        Projectivization.map f hf (Projectivization.veronese ℂ e x) ∈
            Projectivization.affineOpen i ↔
          x ∉ complexProjectiveZeroLocus fun _ : Unit ↦ g := by
  set K := veroneseDim (n + 1) e
  -- The coefficient vector `ℓ` of the linear form `veroneseLinearForm e g`, and its reindexing
  -- `r ℓ` by `Fin (K - 1 + 1)`.
  let ℓ : Fin K → ℂ := fun k ↦ (veroneseLinearForm e g).coeff (Finsupp.single k 1)
  let r := Projectivization.finSubOneAddOneLinearEquiv ℂ K
  have hℓ (w : Fin K → ℂ) : r ℓ ⬝ᵥ r w = eval w (veroneseLinearForm e g) := by
    rw [eval_veroneseLinearForm, dotProduct]
    exact (Fintype.sum_equiv (finCongr (Nat.sub_one_add_one (NeZero.ne K)))
      (fun k ↦ r ℓ k * r w k) (fun k ↦ ℓ k * w k) fun _ ↦ by simp [r]).trans
      (Finset.sum_congr rfl fun k _ ↦ congrArg (· * w k) (coeff_single_veroneseLinearForm e g k))
  have hℓ0 : r ℓ ≠ 0 := by
    obtain ⟨v, hv⟩ : ∃ v, eval v g ≠ 0 := by
      by_contra! h
      exact hg0 (MvPolynomial.funext fun v ↦ by simp [h v])
    intro h0
    exact hv (by rw [← eval_veroneseMonomials_veroneseLinearForm hg, ← hℓ, h0, zero_dotProduct])
  obtain ⟨i, φ, hφ⟩ := exists_mapProjectivization_notMem_affineOpen_iff hℓ0
  refine ⟨i, (φ : (Fin (K - 1 + 1) → ℂ) →ₗ[ℂ] Fin (K - 1 + 1) → ℂ) ∘ₗ r.toLinearMap,
    φ.injective.comp r.injective, fun x ↦ ?_⟩
  -- The hypersurface `{g = 0}` is the Veronese pull-back of the hyperplane
  -- `{veroneseLinearForm e g = 0}`, so it suffices to compare at the image point `[w]`.
  rw [← Projectivization.preimage_veronese_complexProjectiveZeroLocus_veroneseLinearForm
    (p := fun _ : Unit ↦ g) fun _ ↦ hg, Set.mem_preimage]
  generalize Projectivization.veronese ℂ e x = y
  induction y using Projectivization.ind with | h w hw => ?_
  have hrw : r w ≠ 0 := (LinearEquiv.map_ne_zero_iff r).2 hw
  -- The image of `[w]` is `φ [r w]`.
  have hmk (h) : Projectivization.mk ℂ
      (((φ : (Fin (K - 1 + 1) → ℂ) →ₗ[ℂ] Fin (K - 1 + 1) → ℂ) ∘ₗ r.toLinearMap) w) h =
        φ.mapProjectivization (Projectivization.mk ℂ _ hrw) := by
    rw [ContinuousLinearEquiv.mapProjectivization_mk]
    simp
  rw [Projectivization.map_mk, hmk, ← not_iff_not, not_not, hφ,
    complexProjectiveZeroLocus_mk_iff fun _ ↦ Matrix.toMvPolynomial_isHomogeneous _ _,
    complexProjectiveZeroLocus_mk_iff fun _ ↦ isHomogeneous_veroneseLinearForm e g]
  simp [Matrix.toMvPolynomial_eval_eq_apply, Matrix.replicateRow_mulVec_eq_const, hℓ,
    -eval_veroneseLinearForm]

end TauCeti
