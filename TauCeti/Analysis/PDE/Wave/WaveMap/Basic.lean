/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.Wave.Operator
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.TangentCone.LevelSet
import scripts.DocRoles

set_option doc.verso true

/-!
# Wave maps

A wave map on $`I \times E` into a set $`N \subseteq \mathbb{R}^m` is a smooth map
$`u : I \times E \to N` whose wave operator $`Pu = \partial_t^2 u - \Delta u` is orthogonal to the
tangent cone of $`N` at every point. This file defines wave maps and writes the equation for a
hypersurface $`N = \{g = 0\}` explicitly.

## Main definitions

* {forward}`TauCeti.IsWaveMapOn` $`N`, $`I`, $`u`: $`u` is a wave map on $`I \times E` into $`N`.

## Main statements

* {forward}`TauCeti.isWaveMapOn_iff`, {forward}`TauCeti.IsWaveMapOn.of_inner_waveOp_eq_zero`,
  {forward}`TauCeti.IsWaveMapOn.contDiffOn`, {forward}`TauCeti.IsWaveMapOn.mem`,
  {forward}`TauCeti.IsWaveMapOn.inner_waveOp_eq_zero`: the characterization of wave maps, the
  introduction rule and the projections.
* {forward}`TauCeti.fderiv_apply_waveOp_of_comp_eq`: if $`g \circ u` is constant, then
  $`Dg(u)(Pu) = -\left(D^2 g(u)(\partial_t u, \partial_t u) - \sum_i D^2 g(u)(\partial_i u, \partial_i u)\right)`.
* {forward}`TauCeti.isWaveMapOn_setOf_eq_zero_iff`: for $`N = \{g = 0\}` with $`g` of class $`C^2`
  and $`\nabla g \ne 0` at the points of $`N`, a smooth map into $`N` is a wave map exactly when
  $`Pu = -|\nabla g(u)|^{-2} \left(D^2 g(u)(\partial_t u, \partial_t u) - \sum_i D^2 g(u)(\partial_i u, \partial_i u)\right) \nabla g(u)`.

## Implementation notes

The tangent cone of the level set $`\{g = 0\}` at a regular point is the hyperplane
$`\nabla g(u)^{\perp}`, by
{name}`HasStrictFDerivAt.tangentConeAt_preimage_singleton_of_gradient_ne_zero`. Differentiating
$`g(u) = 0` twice in time and along an orthonormal basis of $`E` gives the formula for $`Dg(u)(Pu)`,
and a vector orthogonal to $`\nabla g(u)^{\perp}` is a multiple of $`\nabla g(u)`.

## References

* D. Tataru, _The wave maps equation_, Bull. Amer. Math. Soc. 41 (2004), 185–204, (3), p. 186.
* J. Shatah, M. Struwe, _Geometric Wave Equations_, Courant Lecture Notes 2 (1998), p. 4.
-/

public section

noncomputable section

open Filter Topology Set InnerProductSpace
open scoped RealInnerProductSpace ContDiff Laplacian Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ}

/-- A wave map on $`I \times E` into $`N \subseteq \mathbb{R}^m`: {lean}`u` is smooth on
$`I \times E`, takes values in {lean}`N`, and $`Pu(t, x)` is orthogonal to the tangent cone of
{lean}`N` at $`u(t, x)`. Time derivatives are two-sided, so {lean}`I` should be open. -/
def IsWaveMapOn (N : Set (EuclideanSpace ℝ (Fin m))) (I : Set ℝ)
    (u : ℝ → E → EuclideanSpace ℝ (Fin m)) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry u) (I ×ˢ univ) ∧ ∀ t ∈ I, ∀ x, u t x ∈ N ∧
    ∀ v ∈ tangentConeAt ℝ N (u t x), ⟪waveOp u t x, v⟫_ℝ = 0

section API

variable {N : Set (EuclideanSpace ℝ (Fin m))} {I : Set ℝ} {u : ℝ → E → EuclideanSpace ℝ (Fin m)}

/-- A map is a wave map on $`I \times E` into {lean}`N` exactly when it is smooth on $`I \times E`
and, at every $`(t, x) \in I \times E`, it takes a value in {lean}`N` and $`Pu(t, x)` is orthogonal
to the tangent cone of {lean}`N` there. -/
theorem isWaveMapOn_iff : IsWaveMapOn N I u ↔
    ContDiffOn ℝ ∞ (Function.uncurry u) (I ×ˢ univ) ∧ ∀ t ∈ I, ∀ x, u t x ∈ N ∧
      ∀ v ∈ tangentConeAt ℝ N (u t x), ⟪waveOp u t x, v⟫ = 0 :=
  (Iff.rfl)

/-- A smooth map into {lean}`N` with $`Pu` orthogonal to the tangent cones of {lean}`N` is a wave
map. -/
theorem IsWaveMapOn.of_inner_waveOp_eq_zero
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (I ×ˢ univ)) (hN : ∀ t ∈ I, ∀ x, u t x ∈ N)
    (h : ∀ t ∈ I, ∀ x, ∀ v ∈ tangentConeAt ℝ N (u t x), ⟪waveOp u t x, v⟫ = 0) :
    IsWaveMapOn N I u :=
  isWaveMapOn_iff.2 ⟨hu, fun t ht x ↦ ⟨hN t ht x, h t ht x⟩⟩

/-- A wave map on $`I \times E` is smooth there. -/
theorem IsWaveMapOn.contDiffOn (h : IsWaveMapOn N I u) :
    ContDiffOn ℝ ∞ (Function.uncurry u) (I ×ˢ univ) :=
  (isWaveMapOn_iff.1 h).1

/-- A wave map into {lean}`N` takes its values in {lean}`N`. -/
theorem IsWaveMapOn.mem (h : IsWaveMapOn N I u) {t : ℝ} (ht : t ∈ I) (x : E) : u t x ∈ N :=
  ((isWaveMapOn_iff.1 h).2 t ht x).1

/-- The wave operator of a wave map into {lean}`N` is orthogonal to the tangent cones of {lean}`N`.
-/
theorem IsWaveMapOn.inner_waveOp_eq_zero (h : IsWaveMapOn N I u) {t : ℝ} (ht : t ∈ I) {x : E}
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ tangentConeAt ℝ N (u t x)) :
    ⟪waveOp u t x, v⟫ = 0 :=
  ((isWaveMapOn_iff.1 h).2 t ht x).2 v hv

end API

/-- If $`g \circ u` is constant on $`I \times E` for a map {lean}`g` of class $`C^2` at $`u(t, x)`,
then
$`Dg(u)(Pu) = -\left(D^2 g(u)(\partial_t u, \partial_t u) - \sum_i D^2 g(u)(\partial_i u, \partial_i u)\right)`.
-/
theorem fderiv_apply_waveOp_of_comp_eq {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {c : G} {I : Set ℝ} (hI : IsOpen I)
    {u : ℝ → E → F} (hu : ContDiffOn ℝ 2 (Function.uncurry u) (I ×ˢ univ))
    (hc : ∀ t ∈ I, ∀ x, g (u t x) = c) {t : ℝ} (ht : t ∈ I) (x : E)
    (hg : ContDiffAt ℝ 2 g (u t x)) :
    fderiv ℝ g (u t x) (waveOp u t x) =
      -(fderiv ℝ (fderiv ℝ g) (u t x) (timeDeriv u t x) (timeDeriv u t x) -
        ∑ i, fderiv ℝ (fderiv ℝ g) (u t x) (fderiv ℝ (u t) x (stdOrthonormalBasis ℝ E i))
          (fderiv ℝ (u t) x (stdOrthonormalBasis ℝ E i))) := by
  have hC : ContDiffAt ℝ 2 (Function.uncurry u) (t, x) :=
    hu.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
  -- the time section
  have hγ : ContDiffAt ℝ 2 (fun s ↦ u s x) t :=
    hC.comp t (contDiffAt_id.prodMk contDiffAt_const)
  have hT := fderiv_apply_fderiv_fderiv_of_eventually_comp_eq (φ := fun s ↦ u s x) hg hγ
    (eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ hc s hs x) 1 1
  -- the space section
  have hf : ContDiffAt ℝ 2 (u t) x := hC.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hS (v : E) := fderiv_apply_fderiv_fderiv_of_eventually_comp_eq hg hf
    (Eventually.of_forall (hc t ht)) v v
  rw [waveOp_def, map_sub, ← fderiv_fderiv_apply_one_one, hT,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, map_sum]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hS,
    timeDeriv_def, Finset.sum_neg_distrib, fderiv_apply_one_eq_deriv]
  abel

/-- *Wave maps into a hypersurface.* Let $`N = \{g = 0\}` with {lean}`g` of class $`C^2` at every
point of $`N` and $`\nabla g \ne 0` on $`N`. A smooth map {lean}`u` into $`N` is a wave map exactly
when
$`Pu = -|\nabla g(u)|^{-2} \left(\nabla^2 g(u)(\partial_t u, \partial_t u) - \sum_i \nabla^2 g(u)(\partial_i u, \partial_i u)\right) \nabla g(u)`.
-/
theorem isWaveMapOn_setOf_eq_zero_iff {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ∀ z, g z = 0 → ContDiffAt ℝ 2 g z) (hg0 : ∀ z, g z = 0 → ∇ g z ≠ 0)
    {I : Set ℝ} (hI : IsOpen I)
    {u : ℝ → E → EuclideanSpace ℝ (Fin m)} (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (I ×ˢ univ))
    (h0 : ∀ t ∈ I, ∀ x, g (u t x) = 0) :
    IsWaveMapOn {z | g z = 0} I u ↔ ∀ t ∈ I, ∀ x, waveOp u t x =
      -((‖∇ g (u t x)‖ ^ 2)⁻¹ *
        (fderiv ℝ (fderiv ℝ g) (u t x) (timeDeriv u t x) (timeDeriv u t x) -
          ∑ i, fderiv ℝ (fderiv ℝ g) (u t x) (fderiv ℝ (u t) x (stdOrthonormalBasis ℝ E i))
            (fderiv ℝ (u t) x (stdOrthonormalBasis ℝ E i)))) • ∇ g (u t x) := by
  have hgu (t : ℝ) (ht : t ∈ I) (x : E) := hg _ (h0 t ht x)
  -- the tangent cone of `N` at `u t x` is the hyperplane `∇g(u)ᗮ`
  have hcone (t : ℝ) (ht : t ∈ I) (x : E) :
      tangentConeAt ℝ {z | g z = 0} (u t x) = ((ℝ ∙ ∇ g (u t x))ᗮ : Submodule ℝ _) := by
    simpa only [h0 t ht x, preimage, mem_singleton_iff] using
      ((hgu t ht x).hasStrictFDerivAt_fderiv
        (by norm_num)).tangentConeAt_preimage_singleton_of_gradient_ne_zero (hg0 _ (h0 t ht x))
  have hP (t : ℝ) (ht : t ∈ I) (x : E) := fderiv_apply_waveOp_of_comp_eq hI
    (hu.of_le (by norm_num)) h0 ht x (hgu t ht x)
  refine ⟨fun h t ht x ↦ ?_, fun h ↦ .of_inner_waveOp_eq_zero hu h0 fun t ht x v hv ↦ ?_⟩
  · -- `Pu` is orthogonal to `∇g(u)ᗮ`, so it is its own projection onto the line of `∇g(u)`
    have hmem : waveOp u t x ∈ ℝ ∙ ∇ g (u t x) := by
      rw [← Submodule.orthogonal_orthogonal (ℝ ∙ ∇ g (u t x)), Submodule.mem_orthogonal']
      exact fun v hv ↦ h.inner_waveOp_eq_zero ht (by rwa [hcone t ht x])
    rw [← Submodule.starProjection_eq_self_iff.2 hmem, Submodule.starProjection_singleton,
      inner_gradient_left, hP t ht x]
    congr 1
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  · rw [hcone t ht x, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right] at hv
    rw [h t ht x, real_inner_smul_left, hv, mul_zero]

end TauCeti
