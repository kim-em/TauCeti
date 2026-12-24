/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.MinimalCoupling.Bundle
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.HaarAverage
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LinearBundleAction.Connector
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariance of the minimal coupling form

Let $`V \to M` be a smooth real vector bundle of finite rank, with a smooth field $`\Omega` of
bilinear forms on its fibres and a smooth two-form $`\sigma` on $`M`, and let a group $`G` act on
$`M`, and on $`V` by fibrewise linear isomorphisms $`\Phi g y : V (g^{-1} \cdot y) \simeq L V y`
covering this action ({name}`TauCeti.LinearBundleAction`), smoothly on the total space. The element
$`g^{-1}` acts on the total space by $`a_g : v \mapsto (\Phi g (\pi v))^{-1} v`. For a smooth
connection $`\nabla` on $`V`, Sternberg's minimal coupling form is
$`\omega_\nabla = \pi^* \sigma + d\lambda_\nabla`, with primitive
$`\lambda_w(\xi) = \Omega(w, K \xi) / 2` for the connector $`K` of $`\nabla`
({name}`CovariantDerivative.minimalCouplingForm`).

This file shows that the construction is equivariant. If $`\nabla` is invariant under $`g` and the
fibre maps $`\Phi g y` preserve $`\Omega`, then the connector intertwines the action
({name}`TauCeti.LinearBundleAction.connector_mfderiv_inv_smul`), so

* $`a_g` preserves the primitive: $`a_g^* \lambda_\nabla = \lambda_\nabla`
  ({forward}`CovariantDerivative.mpullback_minimalCouplingPrimitive_inv_smul`), since
  $`\lambda_{a_g w}(d(a_g) \xi) = \Omega((\Phi g y)^{-1} w, (\Phi g y)^{-1} (K \xi)) / 2 = \Omega(w, K \xi) / 2`;
* if moreover $`g` preserves $`\sigma`, then $`a_g` preserves the minimal coupling form:
  $`a_g^* \omega_\nabla = \omega_\nabla`
  ({forward}`CovariantDerivative.mpullback_minimalCouplingForm_inv_smul`), because the exterior
  derivative commutes with pullback and $`\pi \circ a_g = (g^{-1} \cdot) \circ \pi`.

For a smooth action of a compact Lie group preserving $`\Omega`, the Haar average of any smooth
connection is a smooth invariant connection
({name}`TauCeti.LinearBundleAction.exists_contMDiffCovariantDerivative_smul_section`). Its minimal
coupling form is therefore invariant under every element preserving $`\sigma`
({forward}`CovariantDerivative.exists_contMDiffCovariantDerivative_mpullback_minimalCouplingForm_inv_smul`).
For a symplectic submanifold of fixed points of a compact symmetry group, the symplectic normal
bundle $`(V, \Omega)` carries the isotropy representation, which is linear on the fibres and
preserves $`\Omega`. The minimal coupling form of an invariant connection is then an invariant model
form near the zero section, the form against which the minimal coupling normal form
({name (scope := "TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.NormalForm")}`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_minimalCouplingForm`)
compares the ambient symplectic form. No compatibility $`\nabla\Omega = 0` and no nondegeneracy of
$`\Omega` or $`\sigma` is needed.

## Main results

* {forward}`CovariantDerivative.mpullback_minimalCouplingPrimitive_inv_smul`: an invariant
  connection and an invariant $`\Omega` give an invariant minimal coupling primitive.
* {forward}`CovariantDerivative.mpullback_minimalCouplingForm_inv_smul`: if $`\sigma` is invariant
  as well, the minimal coupling form is invariant.
* {forward}`CovariantDerivative.exists_contMDiffCovariantDerivative_mpullback_minimalCouplingForm_inv_smul`:
  a smooth action of a compact Lie group preserving $`\Omega` admits a smooth invariant connection
  whose minimal coupling form is invariant under every element preserving $`\sigma`.

## References

* S. Sternberg, *Minimal coupling and the symplectic mechanics of a classical particle in the
  presence of a Yang–Mills field*, Proc. Nat. Acad. Sci. U.S.A. 74 (1977), 5253–5254.
* V. Guillemin, E. Lerman and S. Sternberg, _Symplectic fibrations and multiplicity diagrams_,
  Cambridge University Press, 1996, Section 1.4 (minimal coupling).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace CovariantDerivative

open TauCeti

section Invariant

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  {Ω : Π x : M, V x →L[ℝ] V x →L[ℝ] ℝ}
  (hΩ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) x (Ω x)))
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M]
  (Φ : LinearBundleAction ℝ F V G)
  (hΦ : ∀ g : G, ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
    fun v : TotalSpace F V ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd))

include hΦ in
/-- *The minimal coupling primitive of an invariant connection is invariant.* Let every element
{lean}`g` of {lean}`G` act smoothly on the total space through
$`a_g : v \mapsto (\Phi g (\pi v))^{-1} v`, let $`\nabla` be invariant under one such {lean}`g`,
$`\nabla (g \cdot s) y = \Phi g y \circ \nabla s (g^{-1} \cdot y) \circ d(g^{-1} \cdot)_y` for
sections $`s` differentiable at $`g^{-1} \cdot y`, and let the fibre maps $`\Phi g y` preserve
{lean}`Ω`. Then $`a_g` pulls the minimal coupling primitive back to itself. -/
theorem mpullback_minimalCouplingPrimitive_inv_smul (g : G)
    (hinv : ∀ {s : Π x : M, V x} {y : M}, MDiffAt (T% s) (g⁻¹ • y) →
      cov (fun z ↦ Φ g z (s (g⁻¹ • z))) y =
        (Φ g y : V (g⁻¹ • y) →L[ℝ] V y) ∘L cov s (g⁻¹ • y) ∘L
          mfderiv I I (fun z : M ↦ g⁻¹ • z) y)
    (hΩinv : ∀ (y : M) (u v : V (g⁻¹ • y)), Ω y (Φ g y u) (Φ g y v) = Ω (g⁻¹ • y) u v) :
    SmoothForm.mpullback _ (hΦ g) (cov.minimalCouplingPrimitive Ω hΩ) =
      cov.minimalCouplingPrimitive Ω hΩ := by
  ext w v
  have hK := Φ.connector_mfderiv_inv_smul (fun k ↦ (hΦ k).mdifferentiable (by simp))
    (cov.isCovariantDerivativeOn (s := univ)) g hinv (mem_univ _) (mem_univ _) (v 0)
  rw [SmoothForm.mpullback_apply, minimalCouplingPrimitive_apply, minimalCouplingPrimitive_apply]
  dsimp only
  rw [hK, ← hΩinv, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

include hΦ in
/-- *The minimal coupling form of an invariant connection is invariant.* Let every element {lean}`g`
of {lean}`G` act smoothly on the total space through $`a_g : v \mapsto (\Phi g (\pi v))^{-1} v`, let
$`\nabla` be invariant under one such {lean}`g`, let the fibre maps $`\Phi g y` preserve {lean}`Ω`,
and let $`g^{-1} \cdot` pull {lean}`σ` back to itself. Then $`a_g` pulls the minimal coupling form
$`\pi^* \sigma + d\lambda_\nabla` back to itself. -/
theorem mpullback_minimalCouplingForm_inv_smul (g : G)
    (hinv : ∀ {s : Π x : M, V x} {y : M}, MDiffAt (T% s) (g⁻¹ • y) →
      cov (fun z ↦ Φ g z (s (g⁻¹ • z))) y =
        (Φ g y : V (g⁻¹ • y) →L[ℝ] V y) ∘L cov s (g⁻¹ • y) ∘L
          mfderiv I I (fun z : M ↦ g⁻¹ • z) y)
    (hΩinv : ∀ (y : M) (u v : V (g⁻¹ • y)), Ω y (Φ g y u) (Φ g y v) = Ω (g⁻¹ • y) u v)
    {σ : SmoothTwoForm I M} (hg : ContMDiff I I ∞ fun y : M ↦ g⁻¹ • y)
    (hσ : SmoothForm.mpullback _ hg σ = σ) :
    SmoothForm.mpullback _ (hΦ g) (cov.minimalCouplingForm Ω hΩ σ) =
      cov.minimalCouplingForm Ω hΩ σ := by
  rw [minimalCouplingForm_def, map_add, ← SmoothForm.mextDerivₗ_mpullback,
    cov.mpullback_minimalCouplingPrimitive_inv_smul hΩ Φ hΦ g hinv hΩinv,
    SmoothForm.mpullback_mpullback,
    -- The projection of `a_g v` is `g⁻¹ • π v`.
    SmoothForm.mpullback_congr ((contMDiff_proj V).comp (hΦ g)) (hg.comp (contMDiff_proj V)) rfl,
    ← SmoothForm.mpullback_mpullback TotalSpace.proj _ (contMDiff_proj V) hg, hσ]

end Invariant

section Existence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {Ω : Π x : M, V x →L[ℝ] V x →L[ℝ] ℝ}
  (hΩ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) x (Ω x)))
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [CompactSpace G] [T2Space G] [MulAction G M] (Φ : LinearBundleAction ℝ F V G)

/-- *Invariant minimal coupling forms exist.* Let a compact Lie group {lean}`G` act smoothly on a
smooth real vector bundle {lean}`V` of finite rank, over a σ-compact Hausdorff manifold, by
fibrewise linear isomorphisms $`\Phi g y` preserving the field {lean}`Ω` of bilinear forms on the
fibres. Then some smooth connection $`\nabla` on {lean}`V` is invariant under the action: for every
$`g` and every section $`s` differentiable at $`g^{-1} \cdot y`,
$`\nabla (g \cdot s) y = \Phi g y \circ \nabla s (g^{-1} \cdot y) \circ d(g^{-1} \cdot)_y`.
Moreover, for every two-form $`\sigma` on the base, its minimal coupling form
$`\pi^* \sigma + d\lambda_\nabla` is pulled back to itself by the action
$`a_g : v \mapsto (\Phi g (\pi v))^{-1} v` of every $`g^{-1}` whose action on the base preserves
$`\sigma`. -/
theorem exists_contMDiffCovariantDerivative_mpullback_minimalCouplingForm_inv_smul
    (hΦ : ContMDiff (IG.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) ∞
      fun q : G × TotalSpace F V ↦
        TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd))
    (hΩinv : ∀ (g : G) (y : M) (u v : V (g⁻¹ • y)),
      Ω y (Φ g y u) (Φ g y v) = Ω (g⁻¹ • y) u v) :
    ∃ (cov : CovariantDerivative I F V) (_ : ContMDiffCovariantDerivative cov ∞),
      (∀ (g : G) {s : Π x, V x} {y : M}, MDiffAt (T% s) (g⁻¹ • y) →
        cov (fun z ↦ Φ g z (s (g⁻¹ • z))) y =
          (Φ g y : V (g⁻¹ • y) →L[ℝ] V y) ∘L cov s (g⁻¹ • y) ∘L
            mfderiv I I (fun z : M ↦ g⁻¹ • z) y) ∧
      ∀ (g : G) (σ : SmoothTwoForm I M) (hg : ContMDiff I I ∞ fun y : M ↦ g⁻¹ • y)
        (ha : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
          fun v : TotalSpace F V ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd)),
        SmoothForm.mpullback _ hg σ = σ →
          SmoothForm.mpullback _ ha (cov.minimalCouplingForm Ω hΩ σ) =
            cov.minimalCouplingForm Ω hΩ σ := by
  obtain ⟨cov, hcov, hinv⟩ := Φ.exists_contMDiffCovariantDerivative_smul_section hΦ
  exact ⟨cov, hcov, hinv, fun g σ hg _ hσ ↦ cov.mpullback_minimalCouplingForm_inv_smul hΩ Φ
    (fun _ ↦ hΦ.comp (contMDiff_const.prodMk contMDiff_id)) g (hinv g) (hΩinv g) hg hσ⟩

end Existence

end CovariantDerivative
