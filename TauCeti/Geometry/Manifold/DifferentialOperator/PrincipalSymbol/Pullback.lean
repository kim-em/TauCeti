/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic

import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the principal symbol under pullback of sections

Let $`V` and $`W` be smooth real vector bundles over a finite-dimensional Hausdorff manifold $`M`,
with $`V` of finite rank, and let $`P : \Gamma(V) \to \Gamma(W)` be a differential operator of order
at most $`m`. Let $`g : N \to M` be a smooth map, and let
$`P' : \Gamma(g\cdot V) \to \Gamma(g\cdot W)` be a differential operator of order at most $`m`
between the sections of the pullback bundles which is intertwined with $`P` by the pullback of
sections:

$`P' (s \circ g) = (P s) \circ g` for every smooth section $`s` of $`V`.

Since $`(f s) \circ g = (f \circ g) (s \circ g)`, the iterated commutators of $`P'` with the pulled
back functions $`f \circ g` are the pullbacks of the iterated commutators of $`P` with the functions
$`f` ({name}`TauCeti.commutatorSymbol_apply_of_intertwining`). As
$`d(f \circ g)_y = df_{g y} \circ dg_y`, this says that at an interior point $`y` of $`N` whose
image $`g(y)` is interior, the commutator symbols satisfy

$`\sigma(P')_y(\eta_1 \circ dg_y, \ldots, \eta_m \circ dg_y) = \sigma(P)_{g y}(\eta_1, \ldots, \eta_m) : V_{g y} \to W_{g y}`

for all covectors $`\eta_i` at $`g(y)`, the fibres of $`g\cdot V` and $`g\cdot W` at $`y` being
those of $`V` and $`W` at $`g(y)`
({forward}`TauCeti.sectionCommutatorSymbol_comp_mfderiv_of_intertwining`), and likewise for the
principal symbols ({forward}`TauCeti.sectionPrincipalSymbol_comp_mfderiv_of_intertwining`). No
condition on $`g` is needed. When $`g` is a local diffeomorphism at $`y`, for instance a
diffeomorphism or the inclusion of an open subset, every covector at $`y` is of the form
$`\eta \circ dg_y`, so the principal symbol of $`P'` at $`y` is determined:

$`\sigma(P')_y(\xi) = \sigma(P)_{g y}(\xi \circ (dg_y)^{-1})`

({forward}`TauCeti.sectionPrincipalSymbol_eq_comp_symm_of_intertwining`). In particular, provided
$`y` and $`g(y)` are both interior or both boundary points, $`P'` is elliptic at $`y` exactly when
$`P` is elliptic at $`g(y)` ({forward}`TauCeti.isSectionEllipticAt_iff_of_intertwining`).

Typical instances of $`P'` are the transport $`s' \mapsto (P (s' \circ g^{-1})) \circ g` of $`P`
along a diffeomorphism $`g`, the restriction of $`P` to an open subset, and the lift of $`P` along a
smooth covering map that is a local diffeomorphism. The intertwining relation is all that the
statements use. The scalar analogue for functions, with conjugation by a diffeomorphism, is
{name}`TauCeti.smoothPrincipalSymbol_conjDifferentialOperators`.

## Main results

* {forward}`TauCeti.sectionCommutatorSymbol_comp_mfderiv_of_intertwining`,
  {forward}`TauCeti.sectionPrincipalSymbol_comp_mfderiv_of_intertwining`: naturality of the
  commutator and principal symbols under pullback along a smooth map.
* {forward}`TauCeti.sectionPrincipalSymbol_eq_comp_symm_of_intertwining`: for a local
  diffeomorphism, the principal symbol of the pulled back operator at every covector.
* {forward}`TauCeti.isSectionEllipticAt_iff_of_intertwining`: ellipticity is preserved and reflected
  by pullback along a local diffeomorphism.

## References

* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer,
  1993, §19 (linear differential operators between vector bundles and their symbols).
* R. O. Wells, _Differential Analysis on Complex Manifolds_, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §2 (the symbol of a differential operator).
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]

variable (g : C^∞⟮J, N; I, M⟯) {m : ℕ}
  {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m}
  {P' : differentialOperators ℝ C^∞⟮J, N; ℝ⟯ Cₛ^∞⟮J; F, (ContinuousMap.ofClass g) *ᵖ V⟯
    Cₛ^∞⟮J; F', (ContinuousMap.ofClass g) *ᵖ W⟯ m}

/-- *Naturality of the commutator symbol under pullback.* Let $`g : N \to M` be a smooth map and let
{lean}`P'` be an operator between the sections of the pullback bundles with
$`P' (s \circ g) = (P s) \circ g` for every smooth section $`s`. At an interior point {lean}`y` with
{lean}`g y` interior, the commutator symbol of {lean}`P'` on the pullbacks $`\eta_i \circ dg_y` of
covectors at {lean}`g y` is the commutator symbol of {lean}`P` on the covectors $`\eta_i`. -/
theorem sectionCommutatorSymbol_comp_mfderiv_of_intertwining {y : N} (hy : J.IsInteriorPoint y)
    (hx : I.IsInteriorPoint (g y))
    (h : ∀ s, (P' : Cₛ^∞⟮J; F, (ContinuousMap.ofClass g) *ᵖ V⟯ →ₗ[ℝ] _) (s.pullback g) =
      ((P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) s).pullback g)
    (η : Fin m → TangentSpace I (g y) →L[ℝ] ℝ) :
    sectionCommutatorSymbol J hy P' (fun i ↦ (η i).comp (mfderiv J I g y)) =
      sectionCommutatorSymbol I hx P η := by
  ext v
  choose f _ hf using fun i ↦ exists_contMDiffMap_mvfderiv_eq (I := I) (g y) (0 : ℝ) (η i)
  obtain rfl : (fun i ↦ mvfderiv I (f i) (g y)) = η := funext hf
  obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := F) ∞ (g y) v
  have hd (i : Fin m) : (mvfderiv I (f i) (g y)).comp (mfderiv J I g y) =
      mvfderiv J (ContMDiffMap.compRightAlgHom ℝ ℝ g (f i)) y := by
    rw [ContMDiffMap.compRightAlgHom_apply]
    exact (mvfderiv_comp y ((f i).contMDiff.mdifferentiable (by simp) _)
      (g.contMDiff.mdifferentiable (by simp) y)).symm
  have key := commutatorSymbol_apply_of_intertwining
    (ContMDiffSection.pullbackSemilinearMap I F ∞ V g)
    (ContMDiffSection.pullbackSemilinearMap I F' ∞ W g) (D := P) (D' := P')
    (fun s ↦ by
      simpa only [ContinuousMap.coe_ofClass, ContMDiffSection.pullbackSemilinearMap_apply]
        using h s) f s
  simp only [ContinuousMap.coe_ofClass, ContMDiffSection.pullbackSemilinearMap_apply] at key
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at key
  have h1 := sectionCommutatorSymbol_mvfderiv hy P'
    (fun i ↦ ContMDiffMap.compRightAlgHom ℝ ℝ g (f i)) (s.pullback g)
  simp only [ContinuousMap.coe_ofClass] at h1
  rw [key, ContMDiffSection.pullback_apply, ContMDiffSection.pullback_apply] at h1
  simp only [hd]
  rw [ContMDiffSection.evalLinearMap_apply]
  exact h1.trans (sectionCommutatorSymbol_mvfderiv hx P f s).symm

/-- *Naturality of the principal symbol under pullback.* If $`P' (s \circ g) = (P s) \circ g` for
every smooth section $`s`, then $`\sigma(P')_y(\eta \circ dg_y) = \sigma(P)_{g y}(\eta)` for every
covector {lean}`η` at {lean}`g y`, at an interior point {lean}`y` with {lean}`g y` interior. -/
theorem sectionPrincipalSymbol_comp_mfderiv_of_intertwining {y : N} (hy : J.IsInteriorPoint y)
    (hx : I.IsInteriorPoint (g y))
    (h : ∀ s, (P' : Cₛ^∞⟮J; F, (ContinuousMap.ofClass g) *ᵖ V⟯ →ₗ[ℝ] _) (s.pullback g) =
      ((P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) s).pullback g)
    (η : TangentSpace I (g y) →L[ℝ] ℝ) :
    sectionPrincipalSymbol J hy P' (η.comp (mfderiv J I g y)) =
      sectionPrincipalSymbol I hx P η := by
  rw [sectionPrincipalSymbol_def, sectionPrincipalSymbol_def,
    sectionCommutatorSymbol_comp_mfderiv_of_intertwining g hy hx h fun _ ↦ η]
  -- The two sides agree up to the instances on the fibres of the pullback bundles.
  rfl

/-- *The principal symbol of a pullback along a local diffeomorphism.* If {lean}`g` is a local
diffeomorphism at {lean}`y` and $`P' (s \circ g) = (P s) \circ g` for every smooth section $`s`,
then $`\sigma(P')_y(\xi) = \sigma(P)_{g y}(\xi \circ (dg_y)^{-1})` for every covector {lean}`ξ` at
{lean}`y`. -/
theorem sectionPrincipalSymbol_eq_comp_symm_of_intertwining {y : N}
    (hg : IsLocalDiffeomorphAt J I ∞ g y) (hy : J.IsInteriorPoint y)
    (hx : I.IsInteriorPoint (g y))
    (h : ∀ s, (P' : Cₛ^∞⟮J; F, (ContinuousMap.ofClass g) *ᵖ V⟯ →ₗ[ℝ] _) (s.pullback g) =
      ((P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) s).pullback g)
    (ξ : TangentSpace J y →L[ℝ] ℝ) :
    sectionPrincipalSymbol J hy P' ξ =
      sectionPrincipalSymbol I hx P
        (ξ.comp (hg.mfderivToContinuousLinearEquiv (by simp)).symm.toContinuousLinearMap) := by
  rw [← sectionPrincipalSymbol_comp_mfderiv_of_intertwining g hy hx h]
  congr 1
  ext v
  simp [← hg.mfderivToContinuousLinearEquiv_coe (by simp),
    -IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe]

/-- *Ellipticity under pullback along a local diffeomorphism.* If {lean}`g` is a local
diffeomorphism at {lean}`y` and $`P' (s \circ g) = (P s) \circ g` for every smooth section $`s`,
then {lean}`P'` is elliptic at {lean}`y` exactly when {lean}`P` is elliptic at {lean}`g y`, provided
{lean}`y` and {lean}`g y` are both interior or both boundary points. -/
theorem isSectionEllipticAt_iff_of_intertwining {y : N} (hg : IsLocalDiffeomorphAt J I ∞ g y)
    (hint : J.IsInteriorPoint y ↔ I.IsInteriorPoint (g y))
    (h : ∀ s, (P' : Cₛ^∞⟮J; F, (ContinuousMap.ofClass g) *ᵖ V⟯ →ₗ[ℝ] _) (s.pullback g) =
      ((P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) s).pullback g) :
    IsSectionEllipticAt P' y ↔ IsSectionEllipticAt P (g y) := by
  have he : (hg.mfderivToContinuousLinearEquiv (by simp) :
      TangentSpace J y →L[ℝ] TangentSpace I (g y)) = mfderiv J I g y :=
    hg.mfderivToContinuousLinearEquiv_coe (by simp)
  rw [isSectionEllipticAt_iff, isSectionEllipticAt_iff]
  constructor
  · intro hP hx η hη
    have hy := hint.2 hx
    rw [← sectionPrincipalSymbol_comp_mfderiv_of_intertwining g hy hx h]
    refine hP hy _ fun h0 ↦ hη ?_
    ext v
    simpa [← he, -IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe] using
      congr($h0 ((hg.mfderivToContinuousLinearEquiv (by simp)).symm v))
  · intro hP hy ξ hξ
    have hx := hint.1 hy
    rw [sectionPrincipalSymbol_eq_comp_symm_of_intertwining g hg hy hx h]
    refine hP hx _ fun h0 ↦ hξ ?_
    ext v
    simpa using congr($h0 (hg.mfderivToContinuousLinearEquiv (by simp) v))

end TauCeti
