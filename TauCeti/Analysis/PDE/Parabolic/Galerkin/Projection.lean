/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pivot projections for Galerkin approximation

{forward}`TauCeti.PDE.IsPivotProjection` characterizes orthogonal projection onto the image of a
trial subspace. Using Mathlib's {name}`Submodule.starProjection`,
{forward}`TauCeti.PDE.existsUnique_isPivotProjection` gives existence and uniqueness when the pivot
map is injective on the trial subspace and its image admits orthogonal projection (in particular for
finite-dimensional trial subspaces). {forward}`TauCeti.PDE.norm_le_of_isPivotProjection` bounds the
projected norm by the norm of the data.
-/

public section

namespace TauCeti.PDE

variable {𝕜 V H : Type*} [RCLike 𝕜] [AddCommMonoid V] [Module 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A pivot projection {lean}`p` of {lean}`g` belongs to the trial subspace {lean}`S` and matches
the inner products of {lean}`g` against all test vectors in $`\iota(S)`. This is the $`L^2`
projection of Thomée, _Galerkin Finite Element Methods for Parabolic Problems_, p. 40, in the case
of the inclusion into $`L^2`. -/
structure IsPivotProjection (ι : V →ₗ[𝕜] H) (S : Submodule 𝕜 V) (g : H) (p : V) : Prop where
  /-- The projected point belongs to the trial subspace. -/
  mem : p ∈ S
  /-- The residual is orthogonal to the image of every test vector. -/
  inner_eq {χ : V} (hχ : χ ∈ S) : inner 𝕜 (ι p) (ι χ) = inner 𝕜 g (ι χ)

/-- A pivot projection is exactly a point of {lean}`S` whose image is the orthogonal projection
of the data onto the image of {lean}`S`. -/
theorem isPivotProjection_iff {ι : V →ₗ[𝕜] H} {S : Submodule 𝕜 V} {g : H} {p : V}
    [(S.map ι).HasOrthogonalProjection] :
    IsPivotProjection ι S g p ↔ p ∈ S ∧ ι p = (S.map ι).starProjection g := by
  constructor
  · intro hp
    refine ⟨hp.mem, ((S.map ι).eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.mem_map_of_mem hp.mem) ?_).symm⟩
    rintro _ ⟨χ, hχ, rfl⟩
    rw [inner_sub_left, sub_eq_zero]
    exact (hp.inner_eq hχ).symm
  · rintro ⟨hp, hproj⟩
    refine ⟨hp, ?_⟩
    intro χ hχ
    have hzero : inner 𝕜 (g - (S.map ι).starProjection g) (ι χ) = 0 :=
      (S.map ι).starProjection_inner_eq_zero g (ι χ) (Submodule.mem_map_of_mem hχ)
    rw [inner_sub_left, sub_eq_zero] at hzero
    rw [hproj]
    exact hzero.symm

/-- If {lean}`ι` is injective on {lean}`S` and {lean}`S.map ι` admits orthogonal projection, then
every {lean}`g` has a unique pivot projection onto {lean}`S`. -/
theorem existsUnique_isPivotProjection {ι : V →ₗ[𝕜] H} {S : Submodule 𝕜 V}
    [(S.map ι).HasOrthogonalProjection] (hι : Set.InjOn ι S) (g : H) :
    ∃! p, IsPivotProjection ι S g p := by
  obtain ⟨p, hp, hproj⟩ := Submodule.mem_map.mp ((S.map ι).starProjection_apply_mem g)
  have hpivot : IsPivotProjection ι S g p :=
    isPivotProjection_iff.mpr ⟨hp, hproj⟩
  refine ⟨p, hpivot, fun q hq ↦ hι hq.mem hp ?_⟩
  exact (isPivotProjection_iff.mp hq).2.trans hproj.symm

/-- A pivot projection {lean}`p` of {lean}`g` has {lean}`‖ι p‖ ≤ ‖g‖`, without any injectivity or
finite-dimensionality assumption. -/
theorem norm_le_of_isPivotProjection {ι : V →ₗ[𝕜] H} {S : Submodule 𝕜 V} {g : H} {p : V}
    (hp : IsPivotProjection ι S g p) : ‖ι p‖ ≤ ‖g‖ := by
  have hzero : inner 𝕜 (g - ι p) (ι p) = 0 := by
    rw [inner_sub_left, sub_eq_zero]
    exact (hp.inner_eq hp.mem).symm
  have hsq : ‖g‖ * ‖g‖ = ‖g - ι p‖ * ‖g - ι p‖ + ‖ι p‖ * ‖ι p‖ := by
    simpa only [sub_add_cancel] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (g - ι p) (ι p) hzero
  apply (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr
  rw [hsq]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

end TauCeti.PDE
