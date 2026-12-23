/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.Geometry.Manifold.Instances.MappingTorus
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
public import TauCeti.Topology.MappingTorus.Basic
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Covering
import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.Topology.MappingTorus.Covering
import scripts.DocRoles

set_option doc.verso true

/-!
# Aspherical mapping tori

Let $`\varphi` be a self-homeomorphism of a space $`F`. Its mapping torus
$`\operatorname{MappingTorus}(\varphi)` is covered by the cylinder $`F \times \mathbb{R}`
({name}`TauCeti.MappingTorus.isAddQuotientCoveringMap_coverMap`), and the zero section
$`x \mapsto (x, 0)` of the cylinder is a homotopy equivalence
({name}`ContinuousMap.HomotopyEquiv.prodZeroSection`). A covering map is bijective on the homotopy
groups of dimension at least two, so the inclusion $`x \mapsto [x, 0]` of the fibre is too
({forward}`TauCeti.MappingTorus.bijective_homotopyGroupMap_incl`). Hence the mapping torus is
aspherical exactly when it is path connected and every homotopy group of $`F` of dimension at least
two vanishes, at every base point of $`F` ({forward}`TauCeti.MappingTorus.isAspherical_iff`). The
base points of all path components of $`F` enter because the mapping torus can be path connected
when $`F` is not: the swap of two points has the circle as its mapping torus. In particular the
mapping torus of a self-homeomorphism of an aspherical space is aspherical
({forward}`TauCeti.IsAspherical.mappingTorus`), and so is the smooth mapping torus of a
diffeomorphism of an aspherical manifold ({forward}`TauCeti.IsAspherical.smoothMappingTorus`), which
is homeomorphic to a topological one.

## Main results

* {forward}`TauCeti.MappingTorus.bijective_homotopyGroupMap_incl`: the inclusion of the fibre of a
  mapping torus is bijective on $`\pi_{n + 2}`.
* {forward}`TauCeti.MappingTorus.isAspherical_iff`: asphericity of a mapping torus.
* {forward}`TauCeti.IsAspherical.mappingTorus`, {forward}`TauCeti.IsAspherical.smoothMappingTorus`:
  the mapping torus of a self-homeomorphism, and the smooth mapping torus of a diffeomorphism, of an
  aspherical space are aspherical.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Proposition 4.1 (covering
  spaces and higher homotopy groups) and Section 1.B ($`K(G, 1)` spaces).
-/

public section

noncomputable section

open scoped ContDiff Manifold Topology Topology.Homotopy

namespace TauCeti

namespace MappingTorus

variable {F : Type*} [TopologicalSpace F] (φ : F ≃ₜ F)

/-- *The fibre of a mapping torus carries its higher homotopy groups.* The inclusion
$`x \mapsto [x, 0]` of {lean}`F` into the mapping torus of {lean}`φ` induces a bijection
$`\pi_{n + 2}(F, x) \to \pi_{n + 2}(\operatorname{MappingTorus}(\varphi), [x, 0])`. -/
theorem bijective_homotopyGroupMap_incl (x : F) (n : ℕ) :
    Function.Bijective (HomotopyGroup.map (N := Fin (n + 2)) (incl φ)
      (rfl : incl φ x = incl φ x)) := by
  -- The inclusion is the zero section `x ↦ (x, 0)` of the cylinder `F × ℝ`, a homotopy
  -- equivalence, followed by the covering map of the cylinder onto the mapping torus.
  let := action φ
  let s := ContinuousMap.HomotopyEquiv.prodZeroSection F ℝ
  exact (isAddQuotientCoveringMap_coverMap φ).isCoveringMap.bijective_homotopyGroupMap_comp
    s.isWeakHomotopyEquivalence (fun _ ↦ by simp [s]) x

/-- *Asphericity of a mapping torus.* The mapping torus of a self-homeomorphism {lean}`φ` of
{lean}`F` is aspherical exactly when it is path connected and every homotopy group of {lean}`F` of
dimension at least two is trivial, at every base point of {lean}`F`. -/
theorem isAspherical_iff (z : MappingTorus φ) :
    IsAspherical (MappingTorus φ) z ↔
      PathConnectedSpace (MappingTorus φ) ∧ ∀ (x : F) (n : ℕ), Subsingleton (π_ (n + 2) F x) := by
  have h x :=
    isAspherical_iff_of_bijective_homotopyGroupMap (bijective_homotopyGroupMap_incl φ x) z
  refine ⟨fun hz ↦ ⟨hz.pathConnectedSpace, fun x ↦ ((h x).1 hz).2⟩, fun ⟨hX, hF⟩ ↦ ?_⟩
  obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z
  exact (h x).2 ⟨hX, hF x⟩

end MappingTorus

namespace IsAspherical

/-- *The mapping torus of a self-homeomorphism of an aspherical space is aspherical*, at every
base point. -/
theorem mappingTorus {F : Type*} [TopologicalSpace F] {x : F} (h : IsAspherical F x)
    (φ : F ≃ₜ F) (z : MappingTorus φ) : IsAspherical (MappingTorus φ) z := by
  have := h.pathConnectedSpace
  exact (MappingTorus.isAspherical_iff φ z).2
    ⟨inferInstance, fun x' n ↦ (h.of_basepoint x').subsingleton_homotopyGroup n⟩

/-- *The smooth mapping torus of a diffeomorphism of an aspherical manifold is aspherical*, at
every base point: it is homeomorphic to the topological mapping torus of the inverse
diffeomorphism. -/
theorem smoothMappingTorus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {x : M} (h : IsAspherical M x)
    (φ : M ≃ₘ^n⟮I, I⟯ M) (z : SmoothMappingTorus φ) : IsAspherical (SmoothMappingTorus φ) z :=
  let e := SmoothMappingTorus.homeomorphMappingTorus φ
  (h.mappingTorus φ.toHomeomorph.symm (e z)).of_homotopyEquiv e.symm.toHomotopyEquiv z

end IsAspherical

end TauCeti
