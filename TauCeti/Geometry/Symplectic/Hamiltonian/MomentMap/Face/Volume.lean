/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Face.Action
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Toric
public import TauCeti.Geometry.Toric.Delzant.Face.Quotient
public import TauCeti.Topology.Algebra.GroupAction.Effective
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Quotient
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.AffineSpan
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
import TauCeti.Geometry.Toric.Delzant.Face.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The preimage of a face of a moment polytope as a symplectic toric manifold

Let a compact connected commutative Lie group $`G`, a torus, act smoothly on a compact connected
symplectic manifold $`(M, \sigma)` without boundary, with Hamiltonian torus data and moment map
$`\mu : M \to \mathfrak{g}^*` ({name}`TauCeti.SmoothTwoForm.HamiltonianTorusData`), and suppose that
the moment polytope $`\Delta = \operatorname{conv} \mu(M)` is the Delzant polytope of a facet
presentation $`c(j) \le \langle y, i(u(j)) \rangle` in an integral lattice $`i`, an additive group
homomorphism from $`N` to $`\mathfrak{g}`. For a set $`s` of facets let $`F_s` be the face of
$`\Delta` cut out by them and $`Z_s = \mu^{-1}(F_s)` its preimage. When $`M` is a symplectic toric
manifold, $`\dim M = 2 \dim G`, the set $`Z_s` is a symplectic submanifold of dimension
$`2 (\dim G - \#s)` on which $`G` acts with Hamiltonian torus data and with kernel the subtorus
$`T_s` of the face
({name}`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_hamiltonianTorusData_preimage_facetFace`,
{name}`TauCeti.SmoothTwoForm.HamiltonianTorusData.coe_ker_toPermHom_preimage_facetFace`).

This file proves the remaining facts that make $`Z_s` a symplectic toric manifold for the
effective quotient $`G / T_s`, connectedness and dimension, and computes its symplectic volume. All
theorem names below are in the namespace {name}`TauCeti.SmoothTwoForm`.

* *Connectedness.* $`Z_s` is connected
  ({forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isConnected_preimage_facetFace)}`IsMomentMap.isConnected_preimage_facetFace`):
  the face is convex, and the moment map of a compact torus action has connected fibres, so it pulls
  back connected subsets of its image to connected sets.
* *Dimension.* The moment image $`\mu(Z_s) = F_s` has dimension $`\dim G - \#s`
  ({forward (full := TauCeti.SmoothTwoForm.IsMomentMap.finrank_vectorSpan_range_comp_val_preimage_facetFace_add_ncard)}`IsMomentMap.finrank_vectorSpan_range_comp_val_preimage_facetFace_add_ncard`).
  This is the dimension of the effective quotient of any Hamiltonian torus action on $`Z_s` with
  moment map $`\mu|_{Z_s}`
  ({name (full := TauCeti.SmoothTwoForm.IsMomentMap.finrank_quotientModelSpace_ker_toPermHom)}`IsMomentMap.finrank_quotientModelSpace_ker_toPermHom`),
  and half the dimension of $`Z_s`, so the effective quotient acts on $`Z_s` as on a symplectic
  toric manifold.
* *Volume.* Hence the symplectic volume of $`Z_s` is $`(2\pi)^{\dim G - \#s}` times the volume of
  the moment polytope of the effective quotient $`G / K`, for the Lebesgue measure normalized by its
  period lattice
  ({forward (full := TauCeti.SmoothTwoForm.IsMomentMap.liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure)}`IsMomentMap.liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure`).
  For the action of $`G` restricted to $`Z_s` the kernel $`K` is $`T_s`. For an edge,
  $`\#s = \dim G - 1`, this says that the area of the preimage is $`2\pi` times the length of the
  moment segment of the circle $`G / T_s`, measured with its period lattice.
* *The face in its own lattice.* When the facet presentation of $`\Delta` is in the period lattice
  $`\Lambda_G` of $`G` and the moment map $`\nu` of $`G / K` is normalized at a point $`x_0` of
  $`Z_s`, the same volume is $`(2\pi)^n`, $`n = \dim G - \#s`, times the volume, in the period
  lattice of $`G / K`, of the polytope with normals $`d\pi(u(m))` and support constants
  $`c m - \langle\mu x_0, u m\rangle`, for the facets $`m \notin s` meeting $`F_s`
  ({forward (full := TauCeti.SmoothTwoForm.IsMomentMap.liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure_facetPolyhedron)}`IsMomentMap.liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure_facetPolyhedron`).
  The map $`y \mapsto \mu(x_0) + y \circ d\pi` carries this polytope onto $`F_s`, so it presents
  $`F_s` in that lattice. In the proof, the normals $`u(j)`, $`j \in s`, lie in the Lie algebra of
  $`K`, since $`\mu` is constant along them on $`Z_s`, so $`d\pi` kills them, and the generic image
  lemma {name}`TauCeti.Toric.range_eq_facetPolyhedron_of_add_comp_eq` shows that the moment image of
  $`\nu` is this polytope.

The moment map $`\nu` of $`G / T_s` on $`Z_s` is determined up to a constant by
$`\nu(x) \circ d\pi = \mu(x) - \mu(x_0)`, where $`d\pi` is the differential of the projection
$`G \to G / T_s`
({name (full := TauCeti.SmoothTwoForm.HamiltonianTorusData.existsUnique_quotientKerToPermHom)}`HamiltonianTorusData.existsUnique_quotientKerToPermHom`).
The theorem
{forward (full := TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure)}`HamiltonianTorusData.exists_liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure`
assembles the submanifold structure of $`Z_s`, this moment map and the volume formula; together with
connectedness, the dimension count and the kernel $`T_s` above, these are the properties of a
symplectic toric manifold for $`G / T_s`.

## Main results

All in the namespace {name}`TauCeti.SmoothTwoForm`:

* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isConnected_preimage_facetFace)}`IsMomentMap.isConnected_preimage_facetFace`:
  the preimage of a nonempty face is connected.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.finrank_vectorSpan_range_comp_val_preimage_facetFace_add_ncard)}`IsMomentMap.finrank_vectorSpan_range_comp_val_preimage_facetFace_add_ncard`:
  its moment image has dimension $`\dim G - \#s`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure)}`IsMomentMap.liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure`:
  the symplectic volume of the preimage of a face, for every symplectic form on it carrying
  Hamiltonian torus data with moment map $`\mu|_{Z_s}`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure_facetPolyhedron)}`IsMomentMap.liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure_facetPolyhedron`:
  the same volume, with the face presented in the period lattice of $`G / K`.
* {forward (full := TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure)}`HamiltonianTorusData.exists_liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure`:
  the preimage of a face of a symplectic toric manifold, with its restricted form, carries
  Hamiltonian torus data for $`G` and, through the descended moment map, for $`G / K`, with this
  volume.

## References

* T. Delzant, _Hamiltoniens périodiques et images convexes de l'application moment_, Bull. Soc.
  Math. France 116 (1988), 315–339.
* V. Guillemin, _Moment Maps and Combinatorial Invariants of Hamiltonian $`T^n`-spaces_,
  Birkhäuser, 1994, Chapters 1 and 2.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 27–30.
-/

public section

open Function MeasureTheory Module Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ι N : Type*} [AddCommGroup N] {i : N →+ E} {u : ι → N} {c : ι → ℝ} {s : Set ι}

namespace IsMomentMap

omit [I.Boundaryless] [T2Space M] [PreconnectedSpace M] [T2Space G] [IsTopologicalGroup G]
  [CompactSpace G] in
/-- *The preimage of a face of the moment polytope is compact.* The moment map of a smooth
action on a compact manifold is continuous, and a face is closed. -/
theorem isCompact_preimage_facetFace
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ) :
    IsCompact ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace i u c s) :=
  ((Toric.isClosed_facetFace s).preimage h.contMDiff_toContinuousLinearMap.continuous).isCompact

omit [T2Space G] [IsTopologicalGroup G] in
/-- *The preimage of a face of the moment polytope is connected.* Let a compact commutative Lie
group {lean}`G` act smoothly on a compact connected symplectic manifold $`(M, \sigma)` without
boundary, preserving {lean}`σ`, with moment map {lean}`μ`, and suppose that the moment polytope is
cut out by the inequalities $`c(j) \le \langle y, i(u(j)) \rangle`. Then the preimage of every
nonempty face $`F_s` is connected. -/
theorem isConnected_preimage_facetFace
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (hs : (Toric.facetFace i u c s).Nonempty) :
    IsConnected ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace i u c s) := by
  refine h.isConnected_preimage hσ hG ((Toric.convex_facetFace s).isConnected hs) ?_
  rw [← h.image_preimage_facetFace hσ hG hΔ s]
  exact image_subset_range _ _

omit [T2Space G] [IsTopologicalGroup G] in
/-- *The moment image of the preimage of a face has the dimension of the face.* Let a compact
commutative Lie group {lean}`G` act smoothly on a compact connected symplectic manifold
$`(M, \sigma)` without boundary, preserving {lean}`σ`, with moment map {lean}`μ`, and suppose that
the moment polytope is the Delzant polytope of a facet presentation
$`c(j) \le \langle y, i(u(j)) \rangle` in an integral lattice. Then on the preimage $`Z_s` of a
nonempty face $`F_s`, the restricted moment map has image of dimension $`\dim G - \#s`. -/
theorem finrank_vectorSpan_range_comp_val_preimage_facetFace_add_ncard [Finite ι]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hi : Toric.IsIntegralLattice i) (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (hs : (Toric.facetFace i u c s).Nonempty) :
    finrank ℝ (vectorSpan ℝ (range (μ ∘ (Subtype.val :
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
          Toric.facetFace i u c s → M)))) + s.ncard = finrank ℝ E := by
  let e : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap
  -- Read in the continuous dual, the image of `μ|_{Z_s}` is the face `F_s`.
  have himage : e '' range (μ ∘ (Subtype.val : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
      StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s → M)) = Toric.facetFace i u c s := by
    refine Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact z.property
    · rw [← h.image_preimage_facetFace hσ hG hΔ s] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨μ x, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  -- The linear equivalence `e` between the algebraic and continuous duals preserves dimensions.
  have hmap := AffineMap.map_vectorSpan (f := e.toLinearMap.toAffineMap) (s := range (μ ∘
    (Subtype.val : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace i u c s → M)))
  rw [LinearMap.coe_toAffineMap, LinearEquiv.coe_toLinearMap, himage,
    LinearMap.toAffineMap_linear] at hmap
  rw [← hD.finrank_vectorSpan_facetFace_add_ncard hi hs, ← hmap]
  exact congrArg (· + s.ncard) (LinearEquiv.finrank_map_eq e _).symm

omit [T2Space G] in
/-- *The symplectic volume of the preimage of a face.* Let a torus {lean}`G` act smoothly on a
compact connected symplectic manifold $`(M, \sigma)` without boundary, preserving {lean}`σ`, with
moment map {lean}`μ`, and suppose that the moment polytope is the Delzant polytope of a facet
presentation $`c(j) \le \langle y, i(u(j)) \rangle` in an integral lattice. Let
$`Z_s = \mu^{-1}(F_s)` be the preimage of a nonempty face, with a manifold structure of dimension
$`2n`, $`n = \dim G - \#s`, a smooth action of {lean}`G` and a symplectic form {lean}`τ` carrying
Hamiltonian torus data with moment map $`\mu|_{Z_s}`, as the restriction of {lean}`σ` does when
{lean}`M` is a symplectic toric manifold
({name}`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_hamiltonianTorusData_preimage_facetFace`).
Then for every moment map {lean}`ν` of the effective quotient $`G / K` of the action on $`Z_s`,
built from a proof {lean}`hK` that the kernel $`K` is closed (as it is for a continuous action,
{name}`TauCeti.isClosed_ker_toPermHom`), the symplectic volume of $`Z_s` is $`(2\pi)^n` times the
volume of $`\operatorname{conv} \nu(Z_s)`, for the Lebesgue measure normalized by the period lattice
of $`G / K`. -/
theorem liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure [ConnectedSpace G]
    [Finite ι]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hi : Toric.IsIntegralLattice i) (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (hs : (Toric.facetFace i u c s).Nonempty)
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [ChartedSpace L ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace i u c s)]
    [IsManifold 𝓘(ℝ, L) ∞ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace i u c s)]
    [MulAction G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace i u c s)]
    [ContMDiffSMul I 𝓘(ℝ, L) ∞ G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
      StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s)]
    {τ : SmoothTwoForm 𝓘(ℝ, L) ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
      StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s)} (hτ : τ.IsSymplectic)
    (hτμ : τ.HamiltonianTorusData (μ ∘ Subtype.val)) {n : ℕ} [Fact (finrank ℝ L = 2 * n)]
    (hn : n + s.ncard = finrank ℝ E)
    [MeasurableSpace ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace i u c s)]
    [BorelSpace ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace i u c s)]
    (hK : IsClosed ((MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
      StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s)).ker : Set G))
    [MeasurableSpace (StrongDual ℝ (Subgroup.QuotientModelSpace I (MulAction.toPermHom G
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
        Toric.facetFace i u c s)).ker))]
    [BorelSpace (StrongDual ℝ (Subgroup.QuotientModelSpace I (MulAction.toPermHom G
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
        Toric.facetFace i u c s)).ker))] :
    haveI : CompactSpace ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
        Toric.facetFace i u c s) :=
      isCompact_iff_compactSpace.1 h.isCompact_preimage_facetFace
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
    haveI : IsClosed ((MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
      StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s)).ker : Set G) := hK
    ∀ {ν : ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
        Toric.facetFace i u c s) → Module.Dual ℝ (GroupLieAlgebra
          𝓘(ℝ, Subgroup.QuotientModelSpace I (MulAction.toPermHom G
            ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
              Toric.facetFace i u c s)).ker)
          (G ⧸ (MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
            StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s)).ker))},
      haveI := TauCeti.contMDiffSMul_quotientKerToPermHom (I := I) (I' := 𝓘(ℝ, L)) hK
      τ.HamiltonianTorusData ν →
      τ.liouvilleMeasure n univ = ENNReal.ofReal (2 * Real.pi) ^ n *
        (isIntegralLattice_periodLatticeMap
          𝓘(ℝ, Subgroup.QuotientModelSpace I (MulAction.toPermHom G
            ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
              Toric.facetFace i u c s)).ker)
          (G ⧸ (MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
            StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s)).ker)).dualMeasure
          (convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (ν x) :
            StrongDual ℝ (Subgroup.QuotientModelSpace I (MulAction.toPermHom G
              ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
                Toric.facetFace i u c s)).ker)))) := by
  -- `Z_s` is compact and connected, and its moment image has dimension `n`.
  have := isConnected_iff_connectedSpace.1 (h.isConnected_preimage_facetFace hσ hG hΔ hs)
  have := isCompact_iff_compactSpace.1 (h.isCompact_preimage_facetFace (i := i) (u := u) (c := c)
    (s := s))
  have hdim :=
    h.finrank_vectorSpan_range_comp_val_preimage_facetFace_add_ncard hσ hG hi hD hΔ hs
  intro ν hν
  exact hτμ.liouvilleMeasure_univ_eq_mul_dualMeasure_quotientKerToPermHom (n := n) hτ (by omega) hK
    hν

/-- *The symplectic volume of the preimage of a face, in the quotient lattice.* In the setting of
{name}`TauCeti.SmoothTwoForm.IsMomentMap.liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure`,
suppose that the moment polytope is the Delzant polytope of a facet presentation in the period
lattice $`\Lambda_G` of {lean}`G`, and let {lean}`ν` be the moment map of the effective quotient
$`G / K` normalized at a point {lean}`x₀` of $`Z_s`, so $`\nu(x) \circ d\pi = \mu(x) - \mu(x_0)`.
Then the symplectic volume of $`Z_s` is $`(2\pi)^n` times the volume, normalized by the period
lattice of $`G / K`, of the polytope with normals $`d\pi(u(m))` and support constants
$`c m - \langle\mu x_0, u m\rangle`, for the facets $`m \notin s` meeting $`F_s`, where $`d\pi` maps
$`\Lambda_G` to the period lattice of $`G / K` ({name}`ContinuousMonoidHom.periodLatticeHom`). When
$`d\pi` maps $`\Lambda_G` onto the period lattice of $`G / K` with kernel spanned by the normals
$`u(j)`, $`j \in s`, this polytope is Delzant in the quotient lattice
({name}`TauCeti.Toric.IsDelzant.isDelzant_face`). -/
theorem liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure_facetPolyhedron
    [ConnectedSpace G] [Finite ι] {u : ι → periodLattice I G}
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hD : Toric.IsDelzant (periodLatticeMap I G) u c)
    (hΔ : Toric.facetPolyhedron (periodLatticeMap I G) u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (hs : (Toric.facetFace (periodLatticeMap I G) u c s).Nonempty)
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [ChartedSpace L ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace (periodLatticeMap I G) u c s)]
    [IsManifold 𝓘(ℝ, L) ∞ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace (periodLatticeMap I G) u c s)]
    [MulAction G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace (periodLatticeMap I G) u c s)]
    [ContMDiffSMul I 𝓘(ℝ, L) ∞ G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
      StrongDual ℝ E)) ⁻¹' Toric.facetFace (periodLatticeMap I G) u c s)]
    {τ : SmoothTwoForm 𝓘(ℝ, L) ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
      StrongDual ℝ E)) ⁻¹' Toric.facetFace (periodLatticeMap I G) u c s)} (hτ : τ.IsSymplectic)
    (hτμ : τ.HamiltonianTorusData (μ ∘ Subtype.val)) {n : ℕ} [Fact (finrank ℝ L = 2 * n)]
    (hn : n + s.ncard = finrank ℝ E)
    [MeasurableSpace ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace (periodLatticeMap I G) u c s)]
    [BorelSpace ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace (periodLatticeMap I G) u c s)]
    (hK : IsClosed ((MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
      StrongDual ℝ E)) ⁻¹' Toric.facetFace (periodLatticeMap I G) u c s)).ker : Set G))
    [MeasurableSpace (StrongDual ℝ (Subgroup.QuotientModelSpace I (MulAction.toPermHom G
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
        Toric.facetFace (periodLatticeMap I G) u c s)).ker))]
    [BorelSpace (StrongDual ℝ (Subgroup.QuotientModelSpace I (MulAction.toPermHom G
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
        Toric.facetFace (periodLatticeMap I G) u c s)).ker))]
    (x₀ : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace (periodLatticeMap I G) u c s) :
    haveI : CompactSpace ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
        Toric.facetFace (periodLatticeMap I G) u c s) :=
      isCompact_iff_compactSpace.1 h.isCompact_preimage_facetFace
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
    haveI : IsClosed ((MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
      StrongDual ℝ E)) ⁻¹' Toric.facetFace (periodLatticeMap I G) u c s)).ker : Set G) := hK
    ∀ {ν : ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
        Toric.facetFace (periodLatticeMap I G) u c s) → Module.Dual ℝ (GroupLieAlgebra
          𝓘(ℝ, Subgroup.QuotientModelSpace I (MulAction.toPermHom G
            ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
              Toric.facetFace (periodLatticeMap I G) u c s)).ker)
          (G ⧸ (MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
            StrongDual ℝ E)) ⁻¹' Toric.facetFace (periodLatticeMap I G) u c s)).ker))},
      haveI := TauCeti.contMDiffSMul_quotientKerToPermHom (I := I) (I' := 𝓘(ℝ, L)) hK
      τ.HamiltonianTorusData ν →
      (∀ x, (ν x).comp ((QuotientGroup.mk' (MulAction.toPermHom G
          ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
            Toric.facetFace (periodLatticeMap I G) u c s)).ker)
        |>.groupLieAlgebraMap I 𝓘(ℝ, Subgroup.QuotientModelSpace I (MulAction.toPermHom G
          ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
            Toric.facetFace (periodLatticeMap I G) u c s)).ker)
        |>.toLinearMap) = μ x - μ x₀) →
      τ.liouvilleMeasure n univ = ENNReal.ofReal (2 * Real.pi) ^ n *
        (isIntegralLattice_periodLatticeMap
          𝓘(ℝ, Subgroup.QuotientModelSpace I (MulAction.toPermHom G
            ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
              Toric.facetFace (periodLatticeMap I G) u c s)).ker)
          (G ⧸ (MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
            StrongDual ℝ E)) ⁻¹' Toric.facetFace (periodLatticeMap I G) u c s)).ker)).dualMeasure
          (Toric.facetPolyhedron (periodLatticeMap
              𝓘(ℝ, Subgroup.QuotientModelSpace I (MulAction.toPermHom G
                ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
                  Toric.facetFace (periodLatticeMap I G) u c s)).ker)
              (G ⧸ (MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
                StrongDual ℝ E)) ⁻¹' Toric.facetFace (periodLatticeMap I G) u c s)).ker))
            (fun m : Toric.faceFacets (periodLatticeMap I G) u c s ↦
              (Subgroup.quotientMkContinuousMonoidHom (MulAction.toPermHom G
                ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
                  Toric.facetFace (periodLatticeMap I G) u c s)).ker).periodLatticeHom
                (I := I) (u m))
            fun m ↦ c m - μ x₀ (periodLatticeMap I G (u m))) := by
  intro ν hν hνμ
  let Z : Set M := (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
    Toric.facetFace (periodLatticeMap I G) u c s
  let K := (MulAction.toPermHom G Z).ker
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
  have := isConnected_iff_connectedSpace.1 (h.isConnected_preimage_facetFace hσ hG hΔ hs)
  -- The differential `dπ` of the projection, and the descended moment map as continuous covectors.
  let g : E →L[ℝ] Subgroup.QuotientModelSpace I K :=
    (QuotientGroup.mk' K).groupLieAlgebraMap I 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
  have hgs : Surjective g := Subgroup.surjective_groupLieAlgebraMap_mk' hK
  let i' := periodLatticeMap 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (G ⧸ K)
  let f := (Subgroup.quotientMkContinuousMonoidHom K).periodLatticeHom (I := I)
    (I' := 𝓘(ℝ, Subgroup.QuotientModelSpace I K))
  have hfg (m : periodLattice I G) : g (periodLatticeMap I G m) = i' (f m) := by
    have := (ContinuousMonoidHom.periodLatticeMap_periodLatticeHom (I := I)
      (I' := 𝓘(ℝ, Subgroup.QuotientModelSpace I K)) (Subgroup.quotientMkContinuousMonoidHom K)
      m).symm
    rwa [Subgroup.coe_quotientMkContinuousMonoidHom] at this
  let ν' : Z → StrongDual ℝ (Subgroup.QuotientModelSpace I K) :=
    fun x ↦ LinearMap.toContinuousLinearMap (ν x)
  let x₀' : StrongDual ℝ E := LinearMap.toContinuousLinearMap (μ x₀)
  have hνμ' (x : Z) : x₀' + (ν' x).comp g = LinearMap.toContinuousLinearMap (μ x) :=
    ContinuousLinearMap.ext fun v ↦ by
      have hv : ν x (g v) = μ x v - μ x₀ v := LinearMap.congr_fun (hνμ x) v
      -- `μ x` is a linear map on `E` only via the synonym `GroupLieAlgebra I G`, opaque to `simp`.
      change μ x₀ v + ν x (g v) = μ x v
      rw [hv]; ring
  -- Every point of `Z` lies on the facets in `s`.
  have hμs (x : Z) {j : ι} (hj : j ∈ s) : μ x (periodLatticeMap I G (u j)) = c j :=
    (Toric.mem_facetFace.1 x.property).2 j hj
  -- The components of `μ` along the normals in `s` are constant on `Z`, so these normals lie in
  -- the Lie algebra of `K`, and `dπ` kills them.
  have hf : ∀ j ∈ s, f (u j) = 0 := fun j hj ↦ Subtype.ext <| by
    rw [ContinuousMonoidHom.coe_periodLatticeHom_apply,
      Subgroup.lieMap_quotientMkContinuousMonoidHom hK, ZeroMemClass.coe_zero,
      Subgroup.lieMap_quotientMkSmoothHom_eq_zero_iff hK,
      hτμ.toIsMomentMap.mem_lieSubalgebraOfSubgroup_ker_iff_forall_apply_eq hτ.isNondegenerate]
    intro a b
    rw [← periodLatticeMap_apply]
    exact (hμs a hj).trans (hμs b hj).symm
  -- So the image of `ν` is the face polytope of the quotient lattice.
  have hrange := Toric.range_eq_facetPolyhedron_of_add_comp_eq
    (μ := fun z : Z ↦ (LinearMap.toContinuousLinearMap (μ z) : StrongDual ℝ E)) hgs hfg hf hs
    (fun j hj ↦ hμs x₀ hj) ((image_eq_range _ _).symm.trans (h.image_preimage_facetFace hσ hG hΔ s))
    hνμ'
  rw [h.liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure hσ hG
    (isIntegralLattice_periodLatticeMap I G) hD hΔ hs hτ hτμ hn hK hν]
  exact congrArg (_ * ·) (congrArg _
    ((congrArg (convexHull ℝ) hrange).trans Toric.convex_facetPolyhedron.convexHull_eq))

end IsMomentMap

namespace HamiltonianTorusData

/-- *Hamiltonian torus data and volume of the preimage of a face.* Let a torus {lean}`G` act
smoothly and effectively on a compact connected symplectic manifold $`(M, \sigma)` without boundary,
with Hamiltonian torus data and moment map {lean}`μ`, and with $`\dim M = 2 \dim G`. Suppose that
the moment polytope is the Delzant polytope of a facet presentation
$`c(j) \le \langle y, i(u(j)) \rangle` in an integral lattice, and let $`n = \dim G - \#s` for a
nonempty face $`F_s`. Then the preimage $`Z_s = \mu^{-1}(F_s)` is a smooth manifold, modelled on any
subspace {lean}`L` of dimension $`2n` of the model of {lean}`M`, whose inclusion is a symplectic
submanifold embedding and on which {lean}`G` acts smoothly with Hamiltonian torus data for the
restricted form $`\sigma|_{Z_s}` and moment map $`\mu|_{Z_s}`. Its effective quotient $`G / K`,
whose kernel $`K` is the subtorus $`T_s` of the face
({name}`TauCeti.SmoothTwoForm.HamiltonianTorusData.coe_ker_toPermHom_preimage_facetFace`) and is
closed as the action is continuous ({name}`TauCeti.isClosed_ker_toPermHom`), acts with Hamiltonian
torus data whose moment map $`\nu` satisfies $`\nu(x) \circ d\pi = \mu(x) - \mu(x_0)` for a base
point $`x_0`, and the symplectic volume of $`Z_s` is $`(2\pi)^n` times the volume of
$`\operatorname{conv} \nu(Z_s)`, for the Lebesgue measure normalized by the period lattice of
$`G / K`.

The remaining properties of a symplectic toric manifold for $`G / K` are separate results, in the
namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`: $`Z_s` is connected
({name (full := TauCeti.SmoothTwoForm.IsMomentMap.isConnected_preimage_facetFace)}`isConnected_preimage_facetFace`),
and $`G / K` has dimension {lean}`n`
({name (full := TauCeti.SmoothTwoForm.IsMomentMap.finrank_quotientModelSpace_ker_toPermHom)}`finrank_quotientModelSpace_ker_toPermHom`
with
{name (full := TauCeti.SmoothTwoForm.IsMomentMap.finrank_vectorSpan_range_comp_val_preimage_facetFace_add_ncard)}`finrank_vectorSpan_range_comp_val_preimage_facetFace_add_ncard`).
-/
theorem exists_liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure [ConnectedSpace G]
    [Finite ι]
    [FaithfulSMul G M] (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (hs : (Toric.facetFace i u c s).Nonempty) {L : Submodule ℝ E'} {n : ℕ}
    (hL : finrank ℝ L = 2 * n) (hn : n + s.ncard = finrank ℝ E) :
    ∃ C : ChartedSpace L ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
        Toric.facetFace i u c s), letI := C
      letI := h.preimageMulAction (Toric.facetFace i u c s)
      ∃ (_ : IsManifold 𝓘(ℝ, L) ∞ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
          StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s))
        (hZ : hσ.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, L)
          (Subtype.val : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
            Toric.facetFace i u c s → M))
        (_ : ContMDiffSMul I 𝓘(ℝ, L) ∞ G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
          StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s)),
        SmoothTwoForm.IsSymplectic
          (SmoothForm.mpullback Subtype.val hZ.isSmoothEmbedding.contMDiff σ) ∧
        HamiltonianTorusData (SmoothForm.mpullback Subtype.val hZ.isSmoothEmbedding.contMDiff σ)
          (μ ∘ Subtype.val) ∧
        have hK : IsClosed ((MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap
            (μ y) : StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s)).ker : Set G) :=
          TauCeti.isClosed_ker_toPermHom G _ fun x ↦
            (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := 𝓘(ℝ, L)) (n := ∞) x).continuous
        ∀ x₀ : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
            Toric.facetFace i u c s,
          letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
          haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
          haveI : IsClosed ((MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap
            (μ y) : StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s)).ker : Set G) := hK
          haveI := TauCeti.contMDiffSMul_quotientKerToPermHom (I := I) (I' := 𝓘(ℝ, L)) hK
          ∃ ν : ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
              Toric.facetFace i u c s) → Module.Dual ℝ (GroupLieAlgebra
                𝓘(ℝ, Subgroup.QuotientModelSpace I (MulAction.toPermHom G
                  ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
                    Toric.facetFace i u c s)).ker)
                (G ⧸ (MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
                  StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s)).ker)),
            HamiltonianTorusData
              (SmoothForm.mpullback Subtype.val hZ.isSmoothEmbedding.contMDiff σ) ν ∧
            (∀ x, (ν x).comp ((QuotientGroup.mk' (MulAction.toPermHom G
                ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
                  Toric.facetFace i u c s)).ker)
              |>.groupLieAlgebraMap I 𝓘(ℝ, Subgroup.QuotientModelSpace I (MulAction.toPermHom G
                ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
                  Toric.facetFace i u c s)).ker)
              |>.toLinearMap) = μ x - μ x₀) ∧
            letI : MeasurableSpace ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
              StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s) := borel _
            haveI : BorelSpace ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
              StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s) := ⟨rfl⟩
            letI : MeasurableSpace (StrongDual ℝ (Subgroup.QuotientModelSpace I
              (MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
                StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s)).ker)) := borel _
            haveI : BorelSpace (StrongDual ℝ (Subgroup.QuotientModelSpace I
              (MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
                StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s)).ker)) := ⟨rfl⟩
            haveI : Fact (finrank ℝ L = 2 * n) := ⟨hL⟩
            haveI : CompactSpace ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
                StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s) :=
              isCompact_iff_compactSpace.1 h.toIsMomentMap.isCompact_preimage_facetFace
            SmoothTwoForm.liouvilleMeasure n
                (SmoothForm.mpullback Subtype.val hZ.isSmoothEmbedding.contMDiff σ) univ =
              ENNReal.ofReal (2 * Real.pi) ^ n *
              (isIntegralLattice_periodLatticeMap
                𝓘(ℝ, Subgroup.QuotientModelSpace I (MulAction.toPermHom G
                  ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
                    Toric.facetFace i u c s)).ker)
                (G ⧸ (MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
                  StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s)).ker)).dualMeasure
                (convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (ν x) :
                  StrongDual ℝ (Subgroup.QuotientModelSpace I (MulAction.toPermHom G
                    ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
                      Toric.facetFace i u c s)).ker)))) := by
  obtain ⟨C, hman, hZ, hsmul, -, hsymp, hT⟩ :=
    h.exists_hamiltonianTorusData_preimage_facetFace hσ hdim hi hD hΔ hs (L := L) (by omega)
  let := C
  let := h.preimageMulAction (Toric.facetFace i u c s)
  refine ⟨C, hman, hZ, hsmul, hsymp, hT, ?_⟩
  intro hK x₀
  have := isConnected_iff_connectedSpace.1
    (h.toIsMomentMap.isConnected_preimage_facetFace hσ h.mpullback_smul hΔ hs)
  -- The descended moment map of the effective quotient, and the volume formula for it.
  obtain ⟨ν, ⟨hν, hνμ⟩, -⟩ := hT.existsUnique_quotientKerToPermHom hK x₀
  let Z : Set M := (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
    Toric.facetFace i u c s
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  let _ : MeasurableSpace
      (StrongDual ℝ (Subgroup.QuotientModelSpace I (MulAction.toPermHom G Z).ker)) := borel _
  have : BorelSpace
      (StrongDual ℝ (Subgroup.QuotientModelSpace I (MulAction.toPermHom G Z).ker)) := ⟨rfl⟩
  have : Fact (finrank ℝ L = 2 * n) := ⟨hL⟩
  exact ⟨ν, hν, hνμ, h.toIsMomentMap.liouvilleMeasure_univ_preimage_facetFace_eq_mul_dualMeasure
    hσ h.mpullback_smul hi hD hΔ hs hsymp hT hn hK hν⟩

end HamiltonianTorusData

end TauCeti.SmoothTwoForm
