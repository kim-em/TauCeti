/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Polynomial
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import TauCeti.Topology.Algebra.Projectivization

import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Complex.Compact
import TauCeti.Topology.Algebra.Projectivization.ZeroLocus
import TauCeti.Topology.Compactness.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Hyperplane sections meet every connected component

Let $`X \subseteq \mathbb{CP}^n` be closed and let $`H = \{x_i = 0\}` be a coordinate hyperplane.
Its complement is the standard affine chart $`U_i` = {name}`Projectivization.affineOpen` $`i`
$`\cong \mathbb{C}^n`. Suppose that the image $`Z \subseteq \mathbb{C}^n` of $`X \setminus H` in
this chart is a complex manifold of positive dimension whose inclusion into $`\mathbb{C}^n` is
holomorphic; nothing is assumed about $`X` near $`H`, where it may be singular. Then $`X \cap H`
meets every connected component of $`X`
({forward}`TauCeti.exists_mem_connectedComponentIn_notMem_affineOpen`). Indeed a component of $`X`
missing $`H` would be compact, and open in the manifold $`X \setminus H \cong Z`, so a nonempty
compact open subset of a positive-dimensional complex submanifold of $`\mathbb{C}^n`, which does not
exist by the maximum modulus principle
({name}`MDifferentiableOn.eq_empty_of_injOn_of_isCompact_of_isOpen`). Equivalently, the inclusion
$`X \cap H \to X` is surjective on connected components: this is the connected-component case of the
Lefschetz hyperplane theorem.

For the zero locus {forward_lean (ns := TauCeti)}`X = complexProjectiveZeroLocus p` of a finite
family $`p` of homogeneous polynomials, the affine part $`X \setminus H = X \cap U_i` is cut out by
the dehomogenized equations $`\operatorname{dehomogenize}(i, p(k))`, and the affine chart restricts
to a homeomorphism from $`X \cap U_i` onto the closed affine algebraic set
$`\operatorname{affineZeroLocus}(\operatorname{dehomogenize}(i) \circ p) \subseteq \mathbb{C}^n`
({name}`TauCeti.complexProjectiveZeroLocusAffineOpenHomeomorph`). If the dehomogenized equations
have surjective Jacobian at each of their common zeros, this is a smooth affine complete
intersection of dimension $`n - |\iota|`, and the theorem applies when there are fewer than $`n`
equations
({forward}`TauCeti.exists_mem_connectedComponentIn_complexProjectiveZeroLocus_notMem_affineOpen`).
The dimension hypothesis is necessary: the point $`[1 : 0 : \cdots : 0]`, cut out by the $`n` linear
equations $`x_j = 0` for $`j \ne 0`, does not meet $`\{x_0 = 0\}`.

Every hyperplane becomes a coordinate hyperplane after a linear change of coordinates, under which
zero loci transform by {name}`TauCeti.preimage_map_complexProjectiveZeroLocus`.

## Main declarations

* {forward}`TauCeti.exists_mem_connectedComponentIn_notMem_affineOpen`: if
  $`X \subseteq \mathbb{CP}^n` is closed and $`X \setminus H` is a complex submanifold of positive
  dimension of the affine chart, every connected component of $`X` meets $`H`.
* {forward}`TauCeti.exists_mem_connectedComponentIn_complexProjectiveZeroLocus_notMem_affineOpen`:
  the same conclusion for a projective zero locus whose affine part is a smooth complete
  intersection of positive dimension.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 7.
-/

public section

open MvPolynomial Set
open scoped LinearAlgebra.Projectivization Manifold

namespace TauCeti

variable {n : ℕ}

/-- *A hyperplane section meets every connected component.* Let {name}`X` be a closed subset of
$`\mathbb{CP}^n` and $`H = \{x_i = 0\}` a coordinate hyperplane. Suppose that the image
$`Z \subseteq \mathbb{C}^n` of $`X \setminus H` in the standard affine chart is a complex manifold
without isolated points, for instance one of positive dimension ({name}`ChartedSpace.perfectSpace`),
whose inclusion into $`\mathbb{C}^n` is holomorphic. Then every connected component of {name}`X`
contains a point of $`H`. Nothing is assumed about {name}`X` near $`H`. -/
theorem exists_mem_connectedComponentIn_notMem_affineOpen {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace G] {I : ModelWithCorners ℂ E G} [I.Boundaryless]
    {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hX : IsClosed X) (i : Fin (n + 1)) {Z : Set (Fin n → ℂ)}
    (hZ : Projectivization.affineChart i '' (X ∩ Projectivization.affineOpen i) = Z)
    [ChartedSpace G Z] [IsManifold I 1 Z] [PerfectSpace Z]
    (hZval : MDifferentiable I 𝓘(ℂ, Fin n → ℂ) (Subtype.val : Z → Fin n → ℂ))
    {L : ℙ ℂ (Fin (n + 1) → ℂ)} (hL : L ∈ X) :
    ∃ L' ∈ connectedComponentIn X L, L' ∉ Projectivization.affineOpen i := by
  set Y := X ∩ Projectivization.affineOpen i
  by_contra! hsub
  have hLY : L ∈ Y := ⟨hL, hsub L (mem_connectedComponentIn hL)⟩
  -- The component of `L` in `X` lies in `Y`, so it is also the component of `L` in `Y`.
  have hC : connectedComponentIn Y L = connectedComponentIn X L :=
    (connectedComponentIn_mono L inter_subset_left).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hL) fun x hx ↦ ⟨connectedComponentIn_subset X L hx, hsub x hx⟩)
  -- It is compact, being a connected component of the compact space `X`.
  have hCc : IsCompact (connectedComponentIn X L) := hX.isCompact.connectedComponentIn L
  -- Transport the component of `⟨L, hLY⟩` in `Y` to `Z` through the affine chart.
  let e : Y ≃ₜ Z := Projectivization.interAffineOpenHomeomorph hZ
  have : LocallyConnectedSpace G := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace Z := ChartedSpace.locallyConnectedSpace G Z
  have : LocallyConnectedSpace Y := e.locallyConnectedSpace
  have hKc : IsCompact (connectedComponent (⟨L, hLY⟩ : Y)) := by
    rw [Subtype.isCompact_iff, ← connectedComponentIn_eq_image hLY, hC]
    exact hCc
  -- Its image is a nonempty compact open subset of `Z`, which cannot exist.
  have hempty := hZval.mdifferentiableOn.eq_empty_of_injOn_of_isCompact_of_isOpen
    Subtype.val_injective.injOn (hKc.image e.continuous) (e.isOpenMap _ isOpen_connectedComponent)
  exact (image_nonempty.2 ⟨_, mem_connectedComponent⟩).ne_empty hempty

section ZeroLocus

variable {ι : Type*} {p : ι → MvPolynomial (Fin (n + 1)) ℂ} {d : ι → ℕ}

/-- *A hyperplane section of a projective zero locus meets every connected component.* Let {name}`X`
be the zero locus in $`\mathbb{CP}^n` of a finite family of homogeneous polynomials, and suppose
that the part of {name}`X` outside the hyperplane $`H = \{x_i = 0\}` is a smooth affine complete
intersection of positive dimension $`n - |\iota|`: the dehomogenized equations have surjective
Jacobian at each of their common zeros, and there are fewer than {lean}`n` of them. Then every
connected component of {name}`X` contains a point of $`H`. No smoothness is assumed at the points of
$`X \cap H`. -/
theorem exists_mem_connectedComponentIn_complexProjectiveZeroLocus_notMem_affineOpen
    [Fintype ι] (hp : ∀ k, (p k).IsHomogeneous (d k)) (i : Fin (n + 1))
    (hrank : ∀ z ∈ affineZeroLocus fun k ↦ dehomogenize i (p k),
      Function.Surjective (jacobiMatrixAt (fun k ↦ dehomogenize i (p k)) z).mulVec)
    (hcard : Fintype.card ι < n) {L : ℙ ℂ (Fin (n + 1) → ℂ)}
    (hL : L ∈ complexProjectiveZeroLocus p) :
    ∃ L' ∈ connectedComponentIn (complexProjectiveZeroLocus p) L,
      L' ∉ Projectivization.affineOpen i := by
  let _ := affineZeroLocusChartedSpace hrank
  have := isManifold_affineZeroLocus hrank 1
  -- The model `Fin (n - |ι|) → ℂ` of the smooth affine part is nontrivial.
  have : Nonempty (Fin (Fintype.card (Fin n) - Fintype.card ι)) :=
    ⟨⟨0, by rw [Fintype.card_fin]; omega⟩⟩
  have := ChartedSpace.perfectSpace (H := Fin (Fintype.card (Fin n) - Fintype.card ι) → ℂ)
    (X := affineZeroLocus fun k ↦ dehomogenize i (p k))
  exact exists_mem_connectedComponentIn_notMem_affineOpen (isClosed_complexProjectiveZeroLocus p)
    i (image_affineChart_complexProjectiveZeroLocus_inter_affineOpen hp i)
    ((contMDiff_coe_affineZeroLocus hrank 1).mdifferentiable one_ne_zero) hL

end ZeroLocus

end TauCeti
