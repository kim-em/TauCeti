/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabilizing sphere components by a transverse target cut

A component of a genus-zero curve with fewer than three special points is not a stable pointed
curve: the Möbius transformations fixing its special points form a positive-dimensional group. In
the virtual constructions of moduli spaces of pseudoholomorphic curves (Pardon) such a component is
stabilized by a _target cut_: a real codimension-two submanifold $`D` of the target which the map
$`u` of the component meets transversally. The _full_ preimage $`u^{-1}(D)` is then a finite set,
and it is added to the domain as an _unordered_ set of further marked points. The group theory of
this stabilization, for a sphere $`K \cup \{\infty\}` with a special point at $`\infty`, is in
{module -checked}`TauCeti.LinearAlgebra.AffineSpace.MarkingStabilizer`: when the other special
points $`P \subseteq K` together with the cut points contain two distinct points, the stabilized
domain has finitely many automorphisms
({name (scope := "TauCeti.LinearAlgebra.AffineSpace.MarkingStabilizer")}`TauCeti.card_markingStabilizer_dvd_factorial`),
and forgetting the cut points does not change the isotropy of $`u`
({name (scope := "TauCeti.LinearAlgebra.AffineSpace.MarkingStabilizer")}`TauCeti.markedIsotropy_le_markingStabilizer`),
which is therefore finite of order dividing $`|u^{-1}(D)|!`
({name (scope := "TauCeti.LinearAlgebra.AffineSpace.MarkingStabilizer")}`TauCeti.card_markedIsotropy_dvd_factorial`)
as soon as $`u^{-1}(D)` is finite and $`P \cup u^{-1}(D)` contains two distinct points. This file
proves that finiteness for $`K = \mathbb{C}`.

* *Finiteness of transverse preimages.* The predicate {forward}`TauCeti.IsTransverseCutAt` of $`u`,
  $`D` and $`z` asks that near $`u(z)` the set $`D` be the zero set of a function
  $`g : X \to \mathbb{C}` such that $`g \circ u` has an invertible real derivative at $`z`; no
  regularity of $`g` is required ({forward}`TauCeti.isTransverseCutAt_iff`,
  {forward}`TauCeti.IsTransverseCutAt.of_isInvertible_fderiv`). It holds when a smooth map $`u` to a
  manifold is transverse at $`z` to a codimension-two submanifold $`D` with local defining function
  $`g`, that is, when $`dg \circ du` is injective
  ({forward}`TauCeti.exists_hasFDerivAt_comp_of_hasMFDerivAt`,
  {forward}`TauCeti.isTransverseCutAt_of_hasMFDerivAt`); in general it is weaker than
  transversality, and it is exactly what the isolation argument needs. Intersection points at which
  it holds are isolated ({forward}`TauCeti.IsTransverseCutAt.eventually_notMem`). Hence if $`u` is
  continuous, $`D` is closed, $`u` does not meet $`D` near $`\infty` (for instance because it has a
  limit $`y \notin D` there) and the predicate holds at every point of $`u^{-1}(D)`, the preimage
  $`u^{-1}(D)` is finite ({forward}`TauCeti.finite_preimage_of_isTransverseCutAt`). The predicate is
  invariant under reparametrization by maps with invertible derivative
  ({forward}`TauCeti.IsTransverseCutAt.comp`), in particular under the automorphisms of the sphere
  fixing $`\infty`, which have invertible real derivatives
  ({name}`AffineEquiv.hasFDerivAt_restrictScalars`,
  {forward}`TauCeti.isTransverseCutAt_comp_affineEquiv_iff`), so it is a property of the
  unparametrized map.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Section 9.2, on stabilization by the full
  preimage of a codimension-two submanifold transverse to the map.
* K. Cieliebak and K. Mohnke, *Symplectic hypersurfaces and transversality in Gromov–Witten
  theory*, J. Symplectic Geom. 5 (2007), 281–356, on stabilizing domains by the intersection
  points with a hypersurface.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 5.1,
  on stable maps and their automorphisms.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Manifold

namespace TauCeti

/-! ### Transverse target cuts -/

section Transverse

variable {X : Type*} [TopologicalSpace X] {u : ℂ → X} {D : Set X} {z : ℂ}

/-- The transversality condition on the target cut {lean}`D` used to stabilize {lean}`u` at
{lean}`z`: near {lean}`u z` the set {lean}`D` is the zero set of a function $`g : X \to \mathbb{C}`
such that $`g \circ u` has an invertible real derivative at {lean}`z`. The predicate is used at the
points {lean}`z` of $`u^{-1}(D)`. No regularity of $`g` is required, so in general it is weaker than
transversality; it holds when a smooth map {lean}`u` to a manifold is transverse at {lean}`z` to a
codimension-two submanifold {lean}`D` with local defining function $`g`
({forward}`TauCeti.isTransverseCutAt_of_hasMFDerivAt`), and it is what makes the points of
$`u^{-1}(D)` isolated ({forward}`TauCeti.IsTransverseCutAt.eventually_notMem`). -/
def IsTransverseCutAt (u : ℂ → X) (D : Set X) (z : ℂ) : Prop :=
  ∃ (g : X → ℂ) (L : ℂ ≃L[ℝ] ℂ), (∀ᶠ x in 𝓝 (u z), x ∈ D ↔ g x = 0) ∧
    HasFDerivAt (g ∘ u) (L : ℂ →L[ℝ] ℂ) z

/-- Unfold {lean}`IsTransverseCutAt u D z` into a local defining function $`g` of {lean}`D` near
{lean}`u z` and the invertible real derivative of $`g \circ u` at {lean}`z`. -/
theorem isTransverseCutAt_iff :
    IsTransverseCutAt u D z ↔ ∃ (g : X → ℂ) (L : ℂ ≃L[ℝ] ℂ),
      (∀ᶠ x in 𝓝 (u z), x ∈ D ↔ g x = 0) ∧ HasFDerivAt (g ∘ u) (L : ℂ →L[ℝ] ℂ) z :=
  Iff.rfl

/-- Build {lean}`IsTransverseCutAt u D z` from a local defining function {lean}`g` of {lean}`D` near
{lean}`u z` such that $`g \circ u` has an invertible real derivative at {lean}`z`. -/
theorem IsTransverseCutAt.intro {g : X → ℂ} {L : ℂ ≃L[ℝ] ℂ}
    (hD : ∀ᶠ x in 𝓝 (u z), x ∈ D ↔ g x = 0) (hg : HasFDerivAt (g ∘ u) (L : ℂ →L[ℝ] ℂ) z) :
    IsTransverseCutAt u D z :=
  ⟨g, L, hD, hg⟩

/-- Build {lean}`IsTransverseCutAt u D z` from a local defining function {lean}`g` of {lean}`D` near
{lean}`u z` such that $`g \circ u` is differentiable at {lean}`z` with invertible derivative. -/
theorem IsTransverseCutAt.of_isInvertible_fderiv {g : X → ℂ}
    (hD : ∀ᶠ x in 𝓝 (u z), x ∈ D ↔ g x = 0) (hg : DifferentiableAt ℝ (g ∘ u) z)
    (hL : (fderiv ℝ (g ∘ u) z).IsInvertible) : IsTransverseCutAt u D z := by
  obtain ⟨L, hL⟩ := hL
  exact ⟨g, L, hD, hL ▸ hg.hasFDerivAt⟩

/-- A transverse intersection point of {lean}`u` with {lean}`D` is isolated: nearby points are not
mapped into {lean}`D`. -/
theorem IsTransverseCutAt.eventually_notMem (h : IsTransverseCutAt u D z)
    (hu : ContinuousAt u z) : ∀ᶠ w in 𝓝[≠] z, u w ∉ D := by
  obtain ⟨g, L, hD, hg⟩ := h
  filter_upwards [hg.eventually_ne (c := 0) ⟨_, L.antilipschitzWith⟩,
    nhdsWithin_le_nhds (hu.eventually hD)] with w hw hwD
  exact fun hmem ↦ hw (hwD.1 hmem)

/-- *Finiteness of the full preimage of a transverse cut.* If the sphere component {lean}`u` does
not meet the closed set {lean}`D` near $`\infty`, for instance because it has a limit $`y \notin D`
there, and meets {lean}`D` transversally at every point of $`u^{-1}(D)`, then $`u^{-1}(D)` is
finite. -/
theorem finite_preimage_of_isTransverseCutAt (hu : Continuous u) (hD : IsClosed D)
    (hinf : ∀ᶠ z in cocompact ℂ, u z ∉ D)
    (h : ∀ z ∈ u ⁻¹' D, IsTransverseCutAt u D z) : (u ⁻¹' D).Finite := by
  obtain ⟨K, hK, hKD⟩ := mem_cocompact.1 hinf
  refine (hK.of_isClosed_subset (hD.preimage hu) fun z hz ↦ ?_).finite
    (isDiscrete_iff_nhdsNE.2 fun z hz ↦
      inf_principal_eq_bot.2 ((h z hz).eventually_notMem hu.continuousAt))
  by_contra hzK
  exact hKD hzK hz

/-- The predicate is invariant under reparametrization by a map with invertible derivative. -/
theorem IsTransverseCutAt.comp {ρ : ℂ → ℂ} (h : IsTransverseCutAt u D (ρ z)) {E : ℂ ≃L[ℝ] ℂ}
    (hρ : HasFDerivAt ρ (E : ℂ →L[ℝ] ℂ) z) : IsTransverseCutAt (u ∘ ρ) D z := by
  obtain ⟨g, L, hD, hg⟩ := h
  refine ⟨g, E.trans L, hD, ?_⟩
  rw [← ContinuousLinearEquiv.comp_coe]
  exact hg.comp z hρ

/-- {name}`IsTransverseCutAt` is invariant under the automorphisms of the sphere fixing $`\infty`,
so it is a property of the unparametrized map. -/
theorem isTransverseCutAt_comp_affineEquiv_iff (f : ℂ ≃ᵃ[ℂ] ℂ) :
    IsTransverseCutAt (u ∘ f) D z ↔ IsTransverseCutAt u D (f z) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (f.hasFDerivAt_restrictScalars ℝ z)⟩
  have h' : IsTransverseCutAt (u ∘ f) D (f.symm (f z)) := by simpa using h
  have hu : (u ∘ f) ∘ f.symm = u := by
    funext w
    simp
  simpa [hu] using h'.comp (f.symm.hasFDerivAt_restrictScalars ℝ (f z))

/-- If $`d(g \circ u) = dg \circ du` is injective at {lean}`z`, for a map {lean}`u` from
$`\mathbb{C}` to a manifold and {lean}`g` from the manifold to $`\mathbb{C}`, then $`g \circ u` has
an invertible real derivative at {lean}`z`. -/
theorem exists_hasFDerivAt_comp_of_hasMFDerivAt {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {u : ℂ → M} {g : M → ℂ}
    {dg : TangentSpace I (u z) →L[ℝ] ℂ} {du : ℂ →L[ℝ] TangentSpace I (u z)}
    (hg : HasMFDerivAt I 𝓘(ℝ, ℂ) g (u z) dg) (hu : HasMFDerivAt 𝓘(ℝ, ℂ) I u z du)
    (hinj : Function.Injective (dg.comp du)) :
    ∃ L : ℂ ≃L[ℝ] ℂ, HasFDerivAt (g ∘ u) (L : ℂ →L[ℝ] ℂ) z := by
  refine ⟨(LinearEquiv.ofInjectiveEndo (dg.comp du : ℂ →ₗ[ℝ] ℂ) hinj).toContinuousLinearEquiv, ?_⟩
  have he : ((LinearEquiv.ofInjectiveEndo (dg.comp du : ℂ →ₗ[ℝ] ℂ) hinj).toContinuousLinearEquiv :
      ℂ →L[ℝ] ℂ) = dg.comp du := by
    ext w
    simp
  rw [he]
  exact hasMFDerivAt_iff_hasFDerivAt.1 (hg.comp z hu)

/-- Transversality of a smooth map {lean}`u` from $`\mathbb{C}` to a manifold to a set {lean}`D`
with a local defining function {lean}`g` at {lean}`u z`: if $`d(g \circ u) = dg \circ du` is
injective at {lean}`z`, then {lean}`u` meets the target cut {lean}`D` transversally at {lean}`z`. -/
theorem isTransverseCutAt_of_hasMFDerivAt {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {u : ℂ → M} {D : Set M} {g : M → ℂ}
    {dg : TangentSpace I (u z) →L[ℝ] ℂ} {du : ℂ →L[ℝ] TangentSpace I (u z)}
    (hD : ∀ᶠ x in 𝓝 (u z), x ∈ D ↔ g x = 0) (hg : HasMFDerivAt I 𝓘(ℝ, ℂ) g (u z) dg)
    (hu : HasMFDerivAt 𝓘(ℝ, ℂ) I u z du) (hinj : Function.Injective (dg.comp du)) :
    IsTransverseCutAt u D z :=
  let ⟨L, hL⟩ := exists_hasFDerivAt_comp_of_hasMFDerivAt hg hu hinj
  ⟨g, L, hD, hL⟩

end Transverse

end TauCeti
