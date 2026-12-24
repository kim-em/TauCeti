/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Cylinder
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Arnold
import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Neighborhood
import TauCeti.Topology.Algebra.Module.CompactQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Regular components are cylinders, and compact ones are Liouville tori

Let $`\sigma` be a symplectic form on a $`2n`-dimensional boundaryless manifold $`M` and let
$`F : M \to (\iota \to \mathbb{R})` be $`n` smooth, pairwise Poisson-commuting functions whose
Hamiltonian vector fields are complete, with the conventions $`\iota_{X_f} \sigma = df` and
$`\{f, g\} = \sigma(X_f, X_g) = df(X_g)`.

The Hamiltonian flow action identifies a regular connected component $`L` of a common level with the
quotient of $`\iota \to \mathbb{R}` by its discrete stabilizer $`\Lambda`
({name}`TauCeti.SmoothTwoForm.IsSymplectic.quotientHamiltonianFlowStabilizerHomeomorph`). Without
any compactness, $`\Lambda` is a free abelian group of some rank $`r \le n`, and $`L` is
homeomorphic to the cylinder $`(\mathbb{R} / \mathbb{Z})^r \times \mathbb{R}^{n-r}`. If $`L` is
compact, the quotient is compact, so $`\Lambda` spans $`\iota \to \mathbb{R}` and is a full lattice.
A lattice basis then identifies $`L` with the torus $`(\mathbb{R} / \mathbb{Z})^n`.

For a compact regular component no completeness is needed: the Hamiltonian vector fields are
complete on an open neighbourhood of $`L` whose levels are compact
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_opens_isCompleteVectorField_hamiltonianVectorField`),
and $`L` is the torus already as a component of a level of the restriction of $`F` to that
neighbourhood.

Other components of the level need not be regular. The smooth identification and action-angle
coordinates near $`L` are not treated here.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.nonempty_homeomorph_unitAddTorus_prod`: a regular
  component of a level whose stabilizer has rank $`r` is homeomorphic to
  $`(\mathbb{R} / \mathbb{Z})^r \times \mathbb{R}^{n-r}`.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.span_hamiltonianFlowStabilizer_eq_top`: the
  stabilizer of a point of a compact regular component spans $`\iota \to \mathbb{R}`.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.nonempty_homeomorph_unitAddTorus`: a compact regular
  component of a level is homeomorphic to $`(\mathbb{R} / \mathbb{Z})^n`, with no completeness
  hypothesis.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 49 (the Liouville–Arnold theorem).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 18.4.
-/

public section

open Function Set Filter Module
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

namespace IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]
  {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
  {ι : Type*} [Fintype ι] {F : M → ι → ℝ} (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F)
  (hcomm : ∀ i j x, σ.poissonBracket (F · i) (F · j) x = 0)
  (hc : ∀ i, IsCompleteVectorField (σ.hamiltonianVectorField (F · i)))
  {x : M}

/-- *Regular components are cylinders.* Let {lean}`F` be a family of $`n` Poisson-commuting
functions with complete Hamiltonian vector fields on a $`2n`-dimensional symplectic manifold. If the
connected component of {lean}`x` in its common level $`F^{-1}(F x)` consists of regular points of
{lean}`F`, and the stabilizer of {lean}`x` in the Hamiltonian flow action has rank $`r`, then this
component is homeomorphic to $`(\mathbb{R} / \mathbb{Z})^r \times \mathbb{R}^{n-r}`. No compactness
is assumed. -/
theorem nonempty_homeomorph_unitAddTorus_prod
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (hdim : 2 * Fintype.card ι = finrank ℝ E) :
    Nonempty (connectedComponentIn (F ⁻¹' {F x}) x ≃ₜ
      UnitAddTorus (Fin (finrank ℤ (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule)) ×
        (Fin (Fintype.card ι -
          finrank ℤ (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule) → ℝ)) := by
  have : DiscreteTopology (hσ.hamiltonianFlowStabilizer hF hcomm hc x) :=
    hσ.discreteTopology_hamiltonianFlowStabilizer hF hcomm hc
      (hreg x (mem_connectedComponentIn (by simp)))
  obtain ⟨e⟩ := AddSubgroup.nonempty_quotient_continuousAddEquiv_unitAddTorus_prod
    (hσ.hamiltonianFlowStabilizer hF hcomm hc x)
  rw [finrank_fintype_fun_eq_card] at e
  exact ⟨(hσ.quotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim hreg).symm.trans
    e.toHomeomorph⟩

/-- *The period lattice of a compact regular component has full rank.* If the connected component of
{lean}`x` in its common level is compact and consists of regular points, then the stabilizer of
{lean}`x` spans $`\iota \to \mathbb{R}`. Since it is also discrete
({name}`TauCeti.SmoothTwoForm.IsSymplectic.discreteTopology_hamiltonianFlowStabilizer`), it is a
full lattice. -/
theorem span_hamiltonianFlowStabilizer_eq_top
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hK : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x)) :
    Submodule.span ℝ (hσ.hamiltonianFlowStabilizer hF hcomm hc x : Set (ι → ℝ)) = ⊤ := by
  have := hσ.compactSpace_quotient_hamiltonianFlowStabilizer hF hcomm hc hdim hreg hK
  exact AddSubgroup.span_eq_top_of_compactSpace_quotient _

include hσ hF hcomm in
/-- *Compact regular components are tori* (the topological part of the Liouville–Arnold theorem).
Let {lean}`F` be a family of $`n` Poisson-commuting functions on a $`2n`-dimensional symplectic
manifold. If the connected component of {lean}`x` in its common level $`F^{-1}(F x)` is compact and
consists of regular points of {lean}`F`, then it is homeomorphic to the torus
$`(\mathbb{R} / \mathbb{Z})^n`. The Hamiltonian vector fields of the $`F_i` need not be complete. -/
theorem nonempty_homeomorph_unitAddTorus
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hK : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x)) :
    Nonempty (connectedComponentIn (F ⁻¹' {F x}) x ≃ₜ UnitAddTorus ι) := by
  -- The Hamiltonian flows are complete on an open neighbourhood `W` of the component, which is
  -- also the component of `x` in its level in `W`.
  obtain ⟨W, hxW, himage, hKW, hregW, hcommW, hcW⟩ :=
    hσ.isNondegenerate.exists_opens_isCompact_connectedComponentIn_isCompleteVectorField
      (hF.of_le (by simp)) hcomm hreg hK
  set y : W := ⟨x, hxW⟩
  have hσW := hσ.mpullback_subtype_val W
  have hFW : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ fun z : W ↦ F z := hF.comp contMDiff_subtypeVal
  -- On `W` the component is `(ι → ℝ) / Λ` for the full lattice `Λ` of periods of `x`.
  set Λ := hσW.hamiltonianFlowStabilizer hFW hcommW hcW y
  have : DiscreteTopology Λ := hσW.discreteTopology_hamiltonianFlowStabilizer hFW hcommW hcW
    (hregW y (mem_connectedComponentIn rfl))
  have : IsZLattice ℝ Λ.toIntSubmodule :=
    ⟨hσW.span_hamiltonianFlowStabilizer_eq_top hFW hcommW hcW hregW hdim hKW⟩
  exact ⟨((Homeomorph.setCongr himage).symm.trans
    (Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm).trans
    ((hσW.quotientHamiltonianFlowStabilizerHomeomorph hFW hcommW hcW hdim hregW).symm.trans
      (IsZLattice.basis Λ.toIntSubmodule).quotientLatticeEquiv.toHomeomorph)⟩

end IsSymplectic

end SmoothTwoForm

end TauCeti
