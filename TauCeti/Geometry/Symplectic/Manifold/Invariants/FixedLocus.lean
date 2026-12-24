/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Subtype
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.Submanifold
public import TauCeti.Geometry.Symplectic.Manifold.Invariants
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Basic
public import TauCeti.Geometry.Symplectic.Restrict
public import TauCeti.Geometry.Symplectic.ExistsCompatible
import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.Components
import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# The fixed locus of a group of symplectic isometries

Let a group $`K` act on a Riemannian manifold $`M` by smooth isometries preserving a nondegenerate
two-form $`\sigma`, for instance a symplectic form. No topology or Lie group structure on $`K` is
required. At a point $`p` of $`M`, the tangent vectors fixed by the differentials of all elements of
the stabilizer of $`p` ({name}`TauCeti.fixedTangentSubspace` applied to $`I`, $`K` and $`p`), which
at a point of the fixed set $`M^K` are the vectors fixed by all of $`K`, are the invariant vectors
of the tangent representation, so they form a symplectic subspace of $`(T_p M, \sigma_p)`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_fixedTangentSubspace`): the
differentials are orthogonal symplectic maps, so they commute with the polar complex structure of
$`\sigma_p`, which therefore preserves their fixed vectors. In particular this subspace has even
dimension ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.even_finrank_fixedTangentSubspace`).

The fixed set is an embedded submanifold, possibly with components of different dimensions: the
points $`M^K_d` of $`M^K` at which the fixed tangent subspace has dimension $`d`
({name}`TauCeti.fixedPointsOfFinrank` applied to $`I`, $`K`, $`M` and $`d`) form a smooth embedded
submanifold whose tangent spaces are the fixed tangent subspaces, and every connected subset of
$`M^K` lies in one of them ({name}`TauCeti.exists_isSmoothEmbedding_fixedPointsOfFinrank`,
{name}`TauCeti.subset_fixedPointsOfFinrank_of_isPreconnected`). Since these tangent spaces are
symplectic, the inclusion of $`M^K_d` is a symplectic submanifold embedding
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_fixedPointsOfFinrank)}`IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_fixedPointsOfFinrank`):
$`\sigma` restricts to a nondegenerate form on $`M^K_d`, which is symplectic when $`\sigma` is
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsSymplecticSubmanifoldEmbedding.isSymplectic_mpullback)}`IsNondegenerate.IsSymplecticSubmanifoldEmbedding.isSymplectic_mpullback`).
Hence each connected component of the fixed set of a group of symplectic isometries is an embedded
symplectic submanifold of even dimension
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_connectedComponentIn_fixedPoints)}`IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_connectedComponentIn_fixedPoints`),
as is every subset of $`M^K_d` open in $`M^K`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_of_subset_fixedPointsOfFinrank)}`IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_of_subset_fixedPointsOfFinrank`).

These data are natural. Let $`\psi : M \to M_2` be a diffeomorphism pulling a nondegenerate two-form
$`\tau` back to $`\sigma` and commuting near $`p` with the action of every element of $`K`. Its
differential at $`p` carries the fixed tangent subspace at $`p` onto the one at $`\psi p`
({name}`Diffeomorph.map_fixedTangentSubspace`), and it is a linear symplectomorphism between them
for the restrictions of $`\sigma_p` and $`\tau_{\psi p}`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectomorphism_fixedTangentSubspaceEquiv`); it
also carries the symplectic normal space, the $`\sigma_p`-complement of the fixed tangent subspace,
onto the $`\tau_{\psi p}`-complement at $`\psi p`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.map_orthogonal_fixedTangentSubspace`). A globally
equivariant $`\psi` carries the fixed set, its parts $`M^K_d` and its connected components onto
those of $`M_2`
({name (scope := "TauCeti.GroupTheory.GroupAction.Hom")}`TauCeti.MulAction.image_fixedPoints_of_bijective`,
{name}`Diffeomorph.image_fixedPointsOfFinrank`,
{name (scope := "TauCeti.Topology.Algebra.GroupAction.FixedPoints")}`Homeomorph.image_connectedComponentIn_fixedPoints`).
For any manifold structures on $`M^K_d` and $`{M_2}^K_d` whose inclusions are smooth embeddings,
such as those of the symplectic submanifold theorem below, an equivariant $`\psi` restricts to a
diffeomorphism $`M^K_d \to {M_2}^K_d` ({name}`Diffeomorph.subtypeOfIsSmoothEmbedding`, using
{name}`Diffeomorph.apply_mem_fixedPointsOfFinrank_iff`) which pulls the restriction of $`\tau` back
to the restriction of $`\sigma`
({forward}`Diffeomorph.mpullback_subtypeOfIsSmoothEmbedding_fixedPointsOfFinrank`).

Neither completeness of the metric nor compactness of $`M` or $`K` is used. A compact Lie group
acting smoothly preserves the metric obtained by averaging a smooth metric
({name (scope := "TauCeti.Geometry.Manifold.Riemannian.Invariant")}`TauCeti.exists_contMDiffRiemannianMetric_inner_mfderiv`),
so the results apply to the fixed sets of smooth symplectic actions of compact Lie groups, such as
torus actions.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_fixedTangentSubspace`: the fixed
  tangent subspace at a fixed point is symplectic.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.even_finrank_fixedTangentSubspace`: it has even
  dimension.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_fixedPointsOfFinrank)}`IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_fixedPointsOfFinrank`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_connectedComponentIn_fixedPoints)}`IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_connectedComponentIn_fixedPoints`:
  each $`M^K_d` and each connected component of $`M^K` is an embedded symplectic submanifold with
  tangent spaces the fixed tangent subspaces.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_of_subset_fixedPointsOfFinrank)}`IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_of_subset_fixedPointsOfFinrank`:
  the same for every subset of $`M^K_d` open in $`M^K`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt_fixedTangentSubspaceEquiv_apply`:
  the restricted differential of an equivariant symplectomorphism preserves the symplectic forms.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectomorphism_fixedTangentSubspaceEquiv`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.nondegenerate_restrict_fixedTangentSubspace_of_mpullback_eq)}`IsNondegenerate.nondegenerate_restrict_fixedTangentSubspace_of_mpullback_eq`:
  an equivariant symplectomorphism restricts to a linear symplectomorphism of the fixed tangent
  subspaces with their restricted forms, and carries a nondegenerate restricted form at $`p` to a
  nondegenerate restricted form at $`\psi p`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.map_orthogonal_fixedTangentSubspace`: it carries
  the symplectic normal spaces of the fixed locus onto each other.
* {forward}`Diffeomorph.mpullback_subtypeOfIsSmoothEmbedding_fixedPointsOfFinrank`: an equivariant
  diffeomorphism pulling $`\tau` back to $`\sigma` restricts to diffeomorphisms between the parts of
  the fixed sets of each dimension, transporting the restricted forms.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Homework 21, exercise 2 (fixed points of a group of symplectic isometries).
* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15.
-/

public section

open Bundle Manifold MulAction
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

section FixedTangentSubspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {K : Type*} [Group K] [MulAction K M] [ContMDiffConstSMul I ∞ K M]
  {σ : SmoothTwoForm I M}
  (hK : ∀ (k : K) (x : M) (u w : TangentSpace I x),
    inner ℝ (mfderiv I I (k • ·) x u) (mfderiv I I (k • ·) x w) = inner ℝ u w)
  (hσK : ∀ k : K, SmoothForm.mpullback (fun y : M ↦ k • y) (contMDiff_const_smul k) σ = σ)

include hK hσK

/-- *The fixed tangent subspace is symplectic.* For a group acting by isometries preserving a
nondegenerate two-form {lean}`σ`, the tangent vectors at {lean}`p` fixed by the differentials of all
elements of the stabilizer of {lean}`p` form a symplectic subspace of $`(T_p M, \sigma_p)`. At a
point of the fixed set these are the tangent vectors fixed by the differentials of all group
elements. -/
theorem IsNondegenerate.isSymplectic_fixedTangentSubspace (hσ : σ.IsNondegenerate) (p : M) :
    (hσ.symplecticFormAt p).IsSymplectic (fixedTangentSubspace I K p) := by
  have hd (g : K) (_ : g ∈ stabilizer K p) :
      MDifferentiableAt I I (fun y : M ↦ g • y) p :=
    (contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiableAt (by simp)
  have h := hσ.isSymplectic_invariants_tangentRepresentation_of_inner
    (fun g _ u w ↦ hK g p u w) (fun g _ ↦ hσK g) hd
  rwa [invariants_tangentRepresentation_eq_fixedTangentSubspace hd] at h

/-- *The fixed tangent subspace has even dimension.* For a group acting by isometries preserving a
nondegenerate two-form, the tangent vectors at {lean}`p` fixed by the differentials of all elements
of the stabilizer of {lean}`p` form a space of even dimension. -/
theorem IsNondegenerate.even_finrank_fixedTangentSubspace (hσ : σ.IsNondegenerate) (p : M) :
    Even (Module.finrank ℝ (fixedTangentSubspace I K p)) :=
  ((hσ.symplecticFormAt p).restrict _
    (hσ.isSymplectic_fixedTangentSubspace hK hσK p).nondegenerate_restrict).even_finrank

end FixedTangentSubspace

section FixedLocus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {K : Type*} [Group K] [MulAction K M] [ContMDiffConstSMul I ∞ K M]
  {σ : SmoothTwoForm I M}
  (hK : ∀ (k : K) (x : M) (u w : TangentSpace I x),
    inner ℝ (mfderiv I I (k • ·) x u) (mfderiv I I (k • ·) x w) = inner ℝ u w)
  (hσK : ∀ k : K, SmoothForm.mpullback (fun y : M ↦ k • y) (contMDiff_const_smul k) σ = σ)

include hK hσK

/-- *Open parts of the fixed locus of a single dimension are symplectic submanifolds.* For a group
acting by isometries preserving a nondegenerate two-form {lean}`σ`, let {lean}`s` be a subset of the
fixed set, open in it, at whose points the fixed tangent subspace has dimension {lean}`d`. For a
subspace {lean}`L` of the model of dimension {lean}`d`, {lean}`s` is a smooth manifold modelled on
{lean}`L` whose inclusion into {lean}`M` is a symplectic submanifold embedding, with tangent image
the fixed tangent subspace at every point. -/
theorem IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_of_subset_fixedPointsOfFinrank
    (hσ : σ.IsNondegenerate) {s : Set M} {d : ℕ} {L : Submodule ℝ E}
    (hL : Module.finrank ℝ L = d) (hsd : s ⊆ fixedPointsOfFinrank I K M d)
    (hs : IsOpen ((↑) ⁻¹' s : Set (MulAction.fixedPoints K M))) :
    ∃ C : ChartedSpace L s, letI := C
      IsManifold 𝓘(ℝ, L) ∞ s ∧ hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, L) (Subtype.val : s → M) ∧
      ∀ y : s, LinearMap.range (mfderiv 𝓘(ℝ, L) I Subtype.val y).toLinearMap =
        fixedTangentSubspace I K (y : M) := by
  obtain ⟨C, hman, hemb, hrange⟩ :=
    exists_isSmoothEmbedding_of_subset_fixedPointsOfFinrank hK hL hsd hs
  let := C
  refine ⟨C, hman, (isSymplecticSubmanifoldEmbedding_iff_of_isSmoothEmbedding hemb).2
    (hasSymplecticTangentImages_iff_forall.2 fun y ↦ ?_), hrange⟩
  rw [hrange y]
  exact hσ.isSymplectic_fixedTangentSubspace hK hσK _

/-- *The fixed locus of a group of symplectic isometries is a symplectic submanifold.* For a group
acting by isometries preserving a nondegenerate two-form {lean}`σ` and a subspace {lean}`L` of the
model of dimension {lean}`d`, the points of the fixed set at which the fixed tangent subspace has
dimension {lean}`d` form a smooth manifold modelled on {lean}`L` whose inclusion into {lean}`M` is a
symplectic submanifold embedding, with tangent image the fixed tangent subspace at every point. -/
theorem IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_fixedPointsOfFinrank
    (hσ : σ.IsNondegenerate) {d : ℕ} {L : Submodule ℝ E} (hL : Module.finrank ℝ L = d) :
    ∃ C : ChartedSpace L (fixedPointsOfFinrank I K M d), letI := C
      IsManifold 𝓘(ℝ, L) ∞ (fixedPointsOfFinrank I K M d) ∧
      hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, L)
        (Subtype.val : fixedPointsOfFinrank I K M d → M) ∧
      ∀ y : fixedPointsOfFinrank I K M d,
        LinearMap.range (mfderiv 𝓘(ℝ, L) I Subtype.val y).toLinearMap =
          fixedTangentSubspace I K (y : M) :=
  hσ.exists_isSymplecticSubmanifoldEmbedding_of_subset_fixedPointsOfFinrank hK hσK hL subset_rfl
    (isOpen_preimage_val_fixedPointsOfFinrank hK d)

/-- *The connected components of the fixed locus of a group of symplectic isometries are symplectic
submanifolds.* For a group acting by isometries preserving a nondegenerate two-form {lean}`σ`, a
fixed point {lean}`p` and a subspace {lean}`L` of the model of the dimension of the fixed tangent
subspace at {lean}`p`, the connected component of {lean}`p` in the fixed set is a smooth manifold
modelled on {lean}`L` whose inclusion into {lean}`M` is a symplectic submanifold embedding, with
tangent image the fixed tangent subspace at every point. -/
theorem IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_connectedComponentIn_fixedPoints
    (hσ : σ.IsNondegenerate) {p : M} (hp : p ∈ MulAction.fixedPoints K M) {L : Submodule ℝ E}
    (hL : Module.finrank ℝ L = Module.finrank ℝ (fixedTangentSubspace I K p)) :
    ∃ C : ChartedSpace L (connectedComponentIn (MulAction.fixedPoints K M) p), letI := C
      IsManifold 𝓘(ℝ, L) ∞ (connectedComponentIn (MulAction.fixedPoints K M) p) ∧
      hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, L)
        (Subtype.val : connectedComponentIn (MulAction.fixedPoints K M) p → M) ∧
      ∀ y : connectedComponentIn (MulAction.fixedPoints K M) p,
        LinearMap.range (mfderiv 𝓘(ℝ, L) I Subtype.val y).toLinearMap =
          fixedTangentSubspace I K (y : M) :=
  hσ.exists_isSymplecticSubmanifoldEmbedding_of_subset_fixedPointsOfFinrank hK hσK hL
    (subset_fixedPointsOfFinrank_of_isPreconnected hK isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hp))
    (isOpen_preimage_val_connectedComponentIn_fixedPoints hK hp)

end FixedLocus

/-! ### Naturality under equivariant symplectomorphisms -/

section Naturality

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂]
  {K : Type*} [Group K] [MulAction K M] [MulAction K M₂]
  {σ : SmoothTwoForm I M} {τ : SmoothTwoForm I₂ M₂} (hσ : σ.IsNondegenerate)
  {hτ : τ.IsNondegenerate} (ψ : M ≃ₘ⟮I, I₂⟯ M₂)
  (hψ : SmoothForm.mpullback ψ ψ.contMDiff τ = σ) {p : M}
  (hK : ∀ k : K, ψ ∘ (k • ·) =ᶠ[𝓝 p] (k • ·) ∘ ψ)

include hψ hK

/-- The differential at {lean}`p` of a diffeomorphism pulling {lean}`τ` back to {lean}`σ` and
commuting near {lean}`p` with the action of every element of {lean}`K`, restricted to the fixed
tangent subspaces, preserves the symplectic forms at {lean}`p` and at {lean}`ψ p`. -/
theorem IsNondegenerate.symplecticFormAt_fixedTangentSubspaceEquiv_apply
    (v w : fixedTangentSubspace I K p) :
    hτ.symplecticFormAt (ψ p) (ψ.fixedTangentSubspaceEquiv (by simp) hK v)
        (ψ.fixedTangentSubspaceEquiv (by simp) hK w) =
      hσ.symplecticFormAt p v w := by
  simpa using
    (hσ.isSymplectomorphism_mfderivToContinuousLinearEquiv (hσ₂ := hτ) ψ hψ p).apply
    (v : TangentSpace I p) w

/-- The restriction of $`\tau_{\psi p}` to the fixed tangent subspace at {lean}`ψ p` is
nondegenerate when the restriction of $`\sigma_p` to the fixed tangent subspace at {lean}`p` is, for
a diffeomorphism {lean}`ψ` pulling {lean}`τ` back to {lean}`σ` and commuting near {lean}`p` with the
action of every element of {lean}`K`. -/
theorem IsNondegenerate.nondegenerate_restrict_fixedTangentSubspace_of_mpullback_eq
    (h₁ : ((hσ.symplecticFormAt p).toBilinForm.restrict
      (fixedTangentSubspace I K p)).Nondegenerate) :
    ((hτ.symplecticFormAt (ψ p)).toBilinForm.restrict
      (fixedTangentSubspace I₂ K (ψ p))).Nondegenerate := by
  rw [← SymplecticForm.isSymplectic_iff_nondegenerate_restrict,
    ← hσ.symplecticFormAt_transport ψ hψ, ← ψ.map_fixedTangentSubspace (by simp) hK,
    SymplecticForm.isSymplectic_map_transport_iff]
  exact SymplecticForm.isSymplectic_iff_nondegenerate_restrict.2 h₁

/-- *Equivariant symplectomorphisms transport the restricted forms of the fixed locus.* The
differential at {lean}`p` of a diffeomorphism pulling {lean}`τ` back to {lean}`σ` and commuting near
{lean}`p` with the action of every element of {lean}`K` restricts to a linear symplectomorphism from
the fixed tangent subspace at {lean}`p`, with the restriction of $`\sigma_p`, to the fixed tangent
subspace at {lean}`ψ p`, with the restriction of $`\tau_{\psi p}`. -/
theorem IsNondegenerate.isSymplectomorphism_fixedTangentSubspaceEquiv
    (h₁ : ((hσ.symplecticFormAt p).toBilinForm.restrict
      (fixedTangentSubspace I K p)).Nondegenerate) :
    SymplecticForm.IsSymplectomorphism ((hσ.symplecticFormAt p).restrict _ h₁)
      ((hτ.symplecticFormAt (ψ p)).restrict _
        (hσ.nondegenerate_restrict_fixedTangentSubspace_of_mpullback_eq ψ hψ hK h₁))
      (ψ.fixedTangentSubspaceEquiv (by simp) hK) :=
  SymplecticForm.isSymplectomorphism_iff.2 fun v w ↦ by
    rw [SymplecticForm.restrict_apply, SymplecticForm.restrict_apply]
    exact hσ.symplecticFormAt_fixedTangentSubspaceEquiv_apply ψ hψ hK v w

/-- *Equivariant symplectomorphisms transport the symplectic normal spaces of the fixed locus.* The
differential at {lean}`p` of a diffeomorphism pulling {lean}`τ` back to {lean}`σ` and commuting near
{lean}`p` with the action of every element of {lean}`K` carries the symplectic complement of the
fixed tangent subspace at {lean}`p` onto the symplectic complement of the fixed tangent subspace at
{lean}`ψ p`. -/
theorem IsNondegenerate.map_orthogonal_fixedTangentSubspace :
    ((hσ.symplecticFormAt p).orthogonal (fixedTangentSubspace I K p)).map
        (ψ.mfderivToContinuousLinearEquiv (by simp) p).toLinearEquiv.toLinearMap =
      (hτ.symplecticFormAt (ψ p)).orthogonal (fixedTangentSubspace I₂ K (ψ p)) := by
  rw [(hσ.isSymplectomorphism_mfderivToContinuousLinearEquiv (hσ₂ := hτ) ψ hψ p).map_orthogonal,
    ψ.map_fixedTangentSubspace _ hK]

end Naturality

end TauCeti.SmoothTwoForm

namespace Diffeomorph

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {σ : SmoothTwoForm I M} {τ : SmoothTwoForm I' N}
  {K : Type*} [Group K] [MulAction K M] [MulAction K N]

/-- *Equivariant symplectic diffeomorphisms transport the parts $`M^K_d` of the fixed locus with
their restricted forms.* Let {lean}`F` be an equivariant diffeomorphism pulling {lean}`τ` back to
{lean}`σ`, and give the parts $`M^K_d` and $`N^K_d` of the fixed sets any manifold structures whose
inclusions are smooth embeddings. Then {lean}`F` restricts to a diffeomorphism $`M^K_d \to N^K_d`,
and this restriction pulls the restriction of {lean}`τ` to $`N^K_d` back to the restriction of
{lean}`σ` to $`M^K_d`. -/
theorem mpullback_subtypeOfIsSmoothEmbedding_fixedPointsOfFinrank (F : M ≃ₘ⟮I, I'⟯ N)
    (hFσ : SmoothForm.mpullback F F.contMDiff τ = σ)
    (hF : ∀ (k : K) (x : M), F (k • x) = k • F x) {d : ℕ}
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F₀ G}
    {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F₁ G'}
    [ChartedSpace G (fixedPointsOfFinrank I K M d)] [IsManifold J ∞ (fixedPointsOfFinrank I K M d)]
    [ChartedSpace G' (fixedPointsOfFinrank I' K N d)]
    [IsManifold J' ∞ (fixedPointsOfFinrank I' K N d)]
    (hs : IsSmoothEmbedding J I ∞ (Subtype.val : fixedPointsOfFinrank I K M d → M))
    (ht : IsSmoothEmbedding J' I' ∞ (Subtype.val : fixedPointsOfFinrank I' K N d → N)) :
    SmoothForm.mpullback
        (F.subtypeOfIsSmoothEmbedding hs ht
          fun _ ↦ (F.apply_mem_fixedPointsOfFinrank_iff (by simp)
            fun k ↦ .of_forall (hF k)).symm)
        (F.subtypeOfIsSmoothEmbedding hs ht
          fun _ ↦ (F.apply_mem_fixedPointsOfFinrank_iff (by simp)
            fun k ↦ .of_forall (hF k)).symm).contMDiff
        (SmoothForm.mpullback Subtype.val ht.contMDiff τ) =
      SmoothForm.mpullback Subtype.val hs.contMDiff σ :=
  F.mpullback_subtypeOfIsSmoothEmbedding_mpullback_subtype_val hs ht _ hFσ

end Diffeomorph
