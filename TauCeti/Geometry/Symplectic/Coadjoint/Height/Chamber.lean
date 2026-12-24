/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Height.Poincare
public import TauCeti.Geometry.Lie.Subgroup.Weyl.OrbitSpace
public import TauCeti.Geometry.Convex.Cone.ClosedChamber
public import TauCeti.Geometry.Lie.Adjoint.Compact
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Field.ULift
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed Weyl chambers parametrize coadjoint orbits

Let $`T` be a maximal torus of a compact connected Lie group $`G`, with Lie algebra $`\mathfrak{t}`
and Weyl group $`W = N(T) / T`, let $`B` be an {name}`TauCeti.Lie.Ad`-invariant form with trivial
left radical on $`\mathfrak{g}`, and let $`\mathfrak{g} = t + \Sigma F_i` be a root-plane
decomposition over the image $`t` of $`\mathfrak{t}`, with planes of dimension two and roots
$`\alpha_i : t \to \mathbb{R}`. For an element $`X \in t` at which no root vanishes, the *closed
Weyl chamber* of $`X` is the closed convex cone

$`C_X = \{p \in t \mid \alpha_i(p) \alpha_i(X) \ge 0 \text{ for every } i\}`

({name}`TauCeti.closedChamber` α X) of the points at which no root has the sign opposite to its sign
at $`X`. Taking as positive the roots that are positive at $`X`, it is the dominant chamber
$`\{p \mid \alpha(p) \ge 0 \text{ for every positive root } \alpha\}`; it contains every point at
which all roots vanish, such as the centre of $`\mathfrak{g}` read in $`t`.

This file proves that $`C_X` is a strict fundamental domain for the Weyl group. Unqualified names
below are in the namespace {name}`TauCeti.IsRootPlaneDecomposition`.

* *Every Weyl orbit meets the closed chamber exactly once.* For $`\mu \in \mathfrak{t}`, exactly one
  point of the Weyl orbit $`W \mu`, read in $`t`, lies in $`C_X`
  ({forward (full := TauCeti.IsRootPlaneDecomposition.existsUnique_mem_range_weylOrbitPoint_and_mem_closedChamber)}`existsUnique_mem_range_weylOrbitPoint_and_mem_closedChamber`).

The proof is Bott's: the height $`f_{-X}` is a perfect Morse function on the coadjoint orbit
$`O_{\mu}` of $`B(e(\mu))`, and its critical points of index zero are the points $`p \in W \mu` at
which no root has the sign it has at $`-X`
({name (full := TauCeti.IsRootPlaneDecomposition.bettiNumber_quotient_stabilizer_coadjointRepresentation_two_mul_eq_ncard)}`bettiNumber_quotient_stabilizer_coadjointRepresentation_two_mul_eq_ncard`).
Their number is the Betti number $`b_0(O_{\mu})`, which is $`1` because $`O_{\mu}` is a quotient of
the connected group $`G`. Connectedness of $`G` is needed: for the disconnected group $`O(2)`, with
maximal torus $`\operatorname{SO}(2)`, there are no roots, so the closed chamber is all of
$`\mathfrak{t} = \mathbb{R}`, while the Weyl group $`O(2) / \operatorname{SO}(2)` acts on
$`\mathfrak{t}` by $`-1`. So the Weyl orbit $`\{\mu, -\mu\}` of $`\mu \ne 0` meets the chamber
twice, and the coadjoint orbit $`O(2) / \operatorname{SO}(2)` of a nonzero covector has two points.

Since two elements of $`t` lie in one coadjoint orbit exactly when they are related by the Weyl
group ({name}`TauCeti.Lie.orbitRel_coadjointRepresentation_iff_mem_range_weylOrbitPoint`), and every
coadjoint orbit meets $`t`
({name}`TauCeti.Lie.IsMaximalTorus.exists_coadjointRepresentation_apply_eq`), this gives:

* *Every coadjoint orbit meets the closed chamber exactly once.* For every $`\nu \in \mathfrak{g}^*`
  there is exactly one $`p \in C_X` with $`B(p)` in the coadjoint orbit of $`\nu`
  ({forward (full := TauCeti.IsRootPlaneDecomposition.existsUnique_mem_closedChamber_and_orbitRel_coadjointRepresentation)}`existsUnique_mem_closedChamber_and_orbitRel_coadjointRepresentation`).
* *The chamber quotient homeomorphism.* $`p \mapsto G \cdot B p` is a homeomorphism from $`C_X` onto
  the coadjoint orbit space $`\mathfrak{g}^* / \operatorname{Ad}^* G`
  ({forward (full := TauCeti.IsRootPlaneDecomposition.chamberCoadjointOrbitHomeomorph)}`chamberCoadjointOrbitHomeomorph`).
  It is a continuous bijection, and it is proper: $`p \mapsto B p` is an injective linear map out of
  the finite-dimensional space $`t`, hence a closed embedding
  ({name}`LinearMap.SeparatingLeft.isClosedEmbedding`), and the orbit map of the compact group $`G`
  is proper ({name}`Representation.isProperMap_orbitRel_mk`).

*The centre splits off.* The roots vanish on the centre $`\mathfrak{z}` of $`\mathfrak{g}`, which
lies in $`t`, and $`t = \mathfrak{z} \oplus t_{ss}` for the semisimple part
$`t_{ss} = t \cap [\mathfrak{g}, \mathfrak{g}]`
({name (full := TauCeti.IsRootPlaneDecomposition.isCompl_comap_center_comap_derivedSeries_of_compactSpace)}`isCompl_comap_center_comap_derivedSeries_of_compactSpace`,
in {module}`TauCeti.Geometry.Lie.Adjoint.Compact`). So the closed chamber is $`\mathfrak{z}` times
the closed chamber $`t_{ss,+}` of the roots restricted to $`t_{ss}`, and this product is
homeomorphic to the coadjoint orbit space:

$`\mathfrak{z} \times t_{ss,+} \simeq_t \mathfrak{g}^* / \operatorname{Ad}^* G`

({forward (full := TauCeti.IsRootPlaneDecomposition.centerProdChamberCoadjointOrbitHomeomorph)}`centerProdChamberCoadjointOrbitHomeomorph`),
sending $`(z, s)` to the coadjoint orbit of $`B(z + s)`. For the unitary group $`U(n)`, with $`t`
the diagonal matrices, $`\mathfrak{z} = i\mathbb{R} \cdot 1` and $`t_{ss}` consists of the traceless
diagonal matrices: the orbit of $`i A`, for $`A` Hermitian, is recorded by the trace of $`A` and the
ordered eigenvalues of $`A - (tr A / n) \cdot 1`.

The chamber depends on $`X` only through the signs of the roots at $`X`, that is, through the open
chamber containing $`X`. Every invariant inner product on $`\mathfrak{g}` admits a root-plane
decomposition over the Lie algebra of a maximal torus together with a regular element
({name (scope := "TauCeti.Geometry.Lie.Subgroup.Torus.Root.Plane")}`TauCeti.Lie.IsMaximalTorus.exists_isRootPlaneDecomposition`),
so these statements apply to every compact connected Lie group.

## Main results

All in the namespace {name}`TauCeti.IsRootPlaneDecomposition`:

* {forward (full := TauCeti.IsRootPlaneDecomposition.existsUnique_mem_range_weylOrbitPoint_and_mem_closedChamber)}`existsUnique_mem_range_weylOrbitPoint_and_mem_closedChamber`:
  every Weyl orbit in $`t` meets the closed chamber of a regular element in exactly one point.
* {forward (full := TauCeti.IsRootPlaneDecomposition.existsUnique_mem_closedChamber_and_orbitRel_coadjointRepresentation)}`existsUnique_mem_closedChamber_and_orbitRel_coadjointRepresentation`:
  every coadjoint orbit contains the covector $`B(p)` of exactly one point $`p` of the closed
  chamber.
* {forward (full := TauCeti.IsRootPlaneDecomposition.eq_of_mem_closedChamber_of_orbitRel_coadjointRepresentation)}`eq_of_mem_closedChamber_of_orbitRel_coadjointRepresentation`:
  two points of the closed chamber in one coadjoint orbit are equal.
* {forward (full := TauCeti.IsRootPlaneDecomposition.chamberCoadjointOrbitHomeomorph)}`chamberCoadjointOrbitHomeomorph`:
  the homeomorphism $`C_X \simeq_t \mathfrak{g}^* / \operatorname{Ad}^* G`, with inverse described
  by
  {forward (full := TauCeti.IsRootPlaneDecomposition.chamberCoadjointOrbitHomeomorph_symm_mk)}`chamberCoadjointOrbitHomeomorph_symm_mk`
  and
  {forward (full := TauCeti.IsRootPlaneDecomposition.orbitRel_chamberCoadjointOrbitHomeomorph_symm_mk)}`orbitRel_chamberCoadjointOrbitHomeomorph_symm_mk`.
* {forward (full := TauCeti.IsRootPlaneDecomposition.centerProdChamberCoadjointOrbitHomeomorph)}`centerProdChamberCoadjointOrbitHomeomorph`:
  the homeomorphism $`\mathfrak{z} \times t_{ss,+} \simeq_t \mathfrak{g}^* / \operatorname{Ad}^* G`,
  with inverse described by
  {forward (full := TauCeti.IsRootPlaneDecomposition.centerProdChamberCoadjointOrbitHomeomorph_symm_mk)}`centerProdChamberCoadjointOrbitHomeomorph_symm_mk`
  and
  {forward (full := TauCeti.IsRootPlaneDecomposition.orbitRel_centerProdChamberCoadjointOrbitHomeomorph_symm_mk)}`orbitRel_centerProdChamberCoadjointOrbitHomeomorph_symm_mk`.

## References

* R. Bott, _An application of the Morse theory to the topology of Lie-groups_, Bull. Soc. Math.
  France 84 (1956), 251–281.
* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Springer GTM 98 (1985),
  Chapter V, §2 (Weyl chambers as fundamental domains).
* M. M. Alexandrino and R. G. Bettiol, _Lie Groups and Geometric Aspects of Isometric Actions_,
  Springer, 2015, Theorem 4.31.
-/

public section

noncomputable section

open Function Module Manifold Topology TauCeti TauCeti.Lie
open scoped Manifold ContDiff Finset

universe u

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  isClosed_stabilizer_coadjointRepresentation

namespace TauCeti.IsRootPlaneDecomposition

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] [ConnectedSpace G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {ι : Type*} [Finite ι] {t : Submodule ℝ (GroupLieAlgebra I G)} {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → End ℝ (F i)}

/-- Evaluation at the identity, the Lie algebra isomorphism from left-invariant derivations to the
tangent Lie algebra `𝔤` on which the coadjoint representation is defined. -/
local notation "evalOne" => leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
  (BoundarylessManifold.isInteriorPoint (x := (1 : G)))

/-- *Every Weyl orbit meets a closed Weyl chamber exactly once.* In a root-plane decomposition
$`\mathfrak{g} = t + \Sigma F_i` with planes of dimension two over the image {lean}`t` of the Lie
algebra of a maximal torus {lean}`T` of a compact connected Lie group, for an invariant form
{lean}`B` with trivial left radical and $`X \in t` at which no root vanishes, the Weyl orbit of
every $`\mu \in \mathfrak{t}`, read in {lean}`t`, contains exactly one point $`p` of the closed
chamber of {lean}`X`: $`\alpha_i(p) \alpha_i(X) \ge 0` for every root $`\alpha_i`. -/
theorem existsUnique_mem_range_weylOrbitPoint_and_mem_closedChamber
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (evalOne).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) {X : t} (hX : ∀ i, α i X ≠ 0) :
    ∃! p : t, p ∈ Set.range (weylOrbitPoint ht μ) ∧ p ∈ closedChamber α X := by
  have := Fintype.ofFinite ι
  -- The coadjoint orbit `O_μ` is a connected manifold, so it is path connected and `b₀(O_μ) = 1`.
  set O := G ⧸ (coadjointRepresentation ℝ I G).stabilizer
    (B (evalOne (μ : LeftInvariantDerivation I G)))
  have : LocallyPathConnectedSpace O := ChartedSpace.locallyPathConnectedSpace
    (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
      (B (evalOne (μ : LeftInvariantDerivation I G))))) _
  have : PathConnectedSpace O := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  -- The perfect Morse height `f_{-X}` has as many minima as the orbit has path components, one,
  -- and its minima are the points of the Weyl orbit at which no root has the sign it has at `-X`.
  have hb := hD.bettiNumber_quotient_stabilizer_coadjointRepresentation_two_mul_eq_ncard
    (ULift.{u} ℚ) hT.isTorus hB hsep hF ht μ (X := -X) (fun i ↦ by simpa using hX i) 0
  rw [mul_zero, bettiNumber_zero, Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩,
    eq_comm, Set.ncard_eq_one] at hb
  obtain ⟨p, hp⟩ := hb
  have hiff (q : t) : #{i | 0 < α i q * α i (-X)} = 0 ↔ q ∈ closedChamber α X := by
    simp [Finset.filter_eq_empty_iff]
  refine ⟨p, ?_, fun q hq ↦ ?_⟩
  · have hpmem := Set.mem_singleton p
    rw [← hp] at hpmem
    exact ⟨hpmem.1, (hiff p).mp hpmem.2⟩
  · have hqmem : q ∈ ({q : t | q ∈ Set.range (weylOrbitPoint ht μ) ∧
        #{i | 0 < α i q * α i (-X)} = 0}) := ⟨hq.1, (hiff q).mpr hq.2⟩
    rwa [hp] at hqmem

/-- *Every coadjoint orbit meets a closed Weyl chamber exactly once.* In a root-plane decomposition
$`\mathfrak{g} = t + \Sigma F_i` with planes of dimension two over the image {lean}`t` of the Lie
algebra of a maximal torus of a compact connected Lie group, for an invariant form {lean}`B` with
trivial left radical and $`X \in t` at which no root vanishes, every covector
$`\nu \in \mathfrak{g}^*` lies in the coadjoint orbit of $`B(p)` for exactly one point $`p` of the
closed chamber of {lean}`X`. -/
theorem existsUnique_mem_closedChamber_and_orbitRel_coadjointRepresentation
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (evalOne).toLinearEquiv.toLinearMap)
    {X : t} (hX : ∀ i, α i X ≠ 0) (ν : Dual ℝ (GroupLieAlgebra I G)) :
    ∃! p : t, p ∈ closedChamber α X ∧ (coadjointRepresentation ℝ I G).orbitRel ν (B p) := by
  -- `ν` lies in the coadjoint orbit of `B (e Y)` for some `Y ∈ 𝔱`, and the points of `t` whose
  -- covectors lie in that orbit are the Weyl orbit points of `Y`.
  obtain ⟨g, Y, hY, hgν⟩ := hT.exists_coadjointRepresentation_apply_eq hB hsep ν
  have hν : (coadjointRepresentation ℝ I G).orbitRel ν (B (evalOne Y)) :=
    (Representation.orbitRel_apply _).mpr ⟨g⁻¹, by rw [← hgν, Representation.inv_self_apply]⟩
  have hiff (q : t) : (coadjointRepresentation ℝ I G).orbitRel ν (B q) ↔
      q ∈ Set.range (weylOrbitPoint ht ⟨Y, hY⟩) :=
    have hW := orbitRel_coadjointRepresentation_iff_mem_range_weylOrbitPoint hT hB hsep ht
      ⟨Y, hY⟩ q
    ⟨fun hq ↦ hW.mp ((coadjointRepresentation ℝ I G).orbitRel.trans
        ((coadjointRepresentation ℝ I G).orbitRel.symm hν) hq),
      fun hq ↦ (coadjointRepresentation ℝ I G).orbitRel.trans hν (hW.mpr hq)⟩
  obtain ⟨p, ⟨hpW, hpX⟩, huniq⟩ :=
    hD.existsUnique_mem_range_weylOrbitPoint_and_mem_closedChamber hT hB hsep hF ht ⟨Y, hY⟩ hX
  exact ⟨p, ⟨hpX, (hiff p).mpr hpW⟩, fun q ⟨hqX, hq⟩ ↦ huniq q ⟨(hiff q).mp hq, hqX⟩⟩

/-- *Two points of a closed Weyl chamber in one coadjoint orbit are equal.* In a root-plane
decomposition $`\mathfrak{g} = t + \Sigma F_i` with planes of dimension two over the image {lean}`t`
of the Lie algebra of a maximal torus of a compact connected Lie group, for an invariant form
{lean}`B` with trivial left radical and $`X \in t` at which no root vanishes, two points {lean}`p`
and {lean}`q` of the closed chamber of {lean}`X` whose covectors {lean}`B p` and {lean}`B q` lie in
one coadjoint orbit are equal. -/
theorem eq_of_mem_closedChamber_of_orbitRel_coadjointRepresentation
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (evalOne).toLinearEquiv.toLinearMap)
    {X : t} (hX : ∀ i, α i X ≠ 0) {p q : t} (hp : p ∈ closedChamber α X)
    (hq : q ∈ closedChamber α X) (hpq : (coadjointRepresentation ℝ I G).orbitRel (B p) (B q)) :
    p = q := by
  obtain ⟨r, -, hr⟩ :=
    hD.existsUnique_mem_closedChamber_and_orbitRel_coadjointRepresentation hT hB hsep hF ht hX
      (B p)
  exact (hr p ⟨hp, (coadjointRepresentation ℝ I G).orbitRel.refl _⟩).trans (hr q ⟨hq, hpq⟩).symm

variable [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))]

/-- *The chamber quotient homeomorphism.* In a root-plane decomposition
$`\mathfrak{g} = t + \Sigma F_i` with planes of dimension two over the image {lean}`t` of the Lie
algebra of a maximal torus of a compact connected Lie group, for an invariant form {lean}`B` with
trivial left radical and $`X \in t` at which no root vanishes, $`p \mapsto G \cdot B p` is a
homeomorphism from the closed chamber of {lean}`X` onto the coadjoint orbit space
$`\mathfrak{g}^* / \operatorname{Ad}^* G`, for the module topology on $`\mathfrak{g}^*`. -/
def chamberCoadjointOrbitHomeomorph
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (evalOne).toLinearEquiv.toLinearMap)
    {X : t} (hX : ∀ i, α i X ≠ 0) :
    closedChamber α X ≃ₜ Quotient (coadjointRepresentation ℝ I G).orbitRel :=
  have hp : IsProperMap fun p : closedChamber α X ↦
      Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (B p) :=
    (((Representation.isProperMap_orbitRel_mk _ continuous_coadjointRepresentation_apply).comp
      hsep.isClosedEmbedding.isProperMap).comp
        t.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isProperMap).comp
          (isClosed_closedChamber α X).isClosedEmbedding_subtypeVal.isProperMap
  have hbij : Bijective fun p : closedChamber α X ↦
      Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (B p) := by
    refine ⟨fun p q hpq ↦ Subtype.ext ?_, fun y ↦ ?_⟩
    · exact hD.eq_of_mem_closedChamber_of_orbitRel_coadjointRepresentation hT hB hsep hF ht hX
        p.property q.property (Quotient.exact hpq)
    · induction y using Quotient.inductionOn with | h ν => ?_
      obtain ⟨p, ⟨hpX, hpν⟩, -⟩ :=
        hD.existsUnique_mem_closedChamber_and_orbitRel_coadjointRepresentation hT hB hsep hF ht hX ν
      exact ⟨⟨p, hpX⟩, (Quotient.sound' hpν).symm⟩
  (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed hp.continuous hp.isClosedMap

/-- The homeomorphism {name}`chamberCoadjointOrbitHomeomorph` sends a point {lean}`p` of the closed
chamber to the coadjoint orbit of {lean}`B p`. -/
@[simp]
theorem chamberCoadjointOrbitHomeomorph_apply
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (evalOne).toLinearEquiv.toLinearMap)
    {X : t} (hX : ∀ i, α i X ≠ 0) (p : closedChamber α X) :
    hD.chamberCoadjointOrbitHomeomorph hT hB hsep hF ht hX p =
      Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (B p) :=
  (rfl)

/-- The inverse of {name}`chamberCoadjointOrbitHomeomorph` sends the coadjoint orbit of {lean}`B p`,
for a point {lean}`p` of the closed chamber, back to {lean}`p`. -/
@[simp]
theorem chamberCoadjointOrbitHomeomorph_symm_mk
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (evalOne).toLinearEquiv.toLinearMap)
    {X : t} (hX : ∀ i, α i X ≠ 0) {p : t} (hp : p ∈ closedChamber α X) :
    (hD.chamberCoadjointOrbitHomeomorph hT hB hsep hF ht hX).symm
        (Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (B p)) = ⟨p, hp⟩ := by
  rw [Homeomorph.symm_apply_eq, chamberCoadjointOrbitHomeomorph_apply]

/-- The inverse of {name}`chamberCoadjointOrbitHomeomorph` sends the coadjoint orbit of a covector
{lean}`ν` to the point $`p` of the closed chamber with $`B(p)` in the coadjoint orbit of {lean}`ν`.
-/
theorem orbitRel_chamberCoadjointOrbitHomeomorph_symm_mk
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (evalOne).toLinearEquiv.toLinearMap)
    {X : t} (hX : ∀ i, α i X ≠ 0) (ν : Dual ℝ (GroupLieAlgebra I G)) :
    (coadjointRepresentation ℝ I G).orbitRel ν
      (B ((hD.chamberCoadjointOrbitHomeomorph hT hB hsep hF ht hX).symm
        (Quotient.mk (coadjointRepresentation ℝ I G).orbitRel ν) : t)) :=
  Quotient.exact <| (Homeomorph.apply_symm_apply _ _).symm.trans
    (chamberCoadjointOrbitHomeomorph_apply hD hT hB hsep hF ht hX _)


/-! ### The centre and the semisimple part of the chamber -/

/-- *The chamber quotient splits off the centre.* In a root-plane decomposition
$`\mathfrak{g} = t + \Sigma F_i` with planes of dimension two over the image {lean}`t` of the Lie
algebra of a maximal torus of a compact connected Lie group, for an invariant form {lean}`B` with
trivial left radical, let $`\mathfrak{z}` be the centre of $`\mathfrak{g}`, which lies in {lean}`t`,
and $`t_{ss} = t \cap [\mathfrak{g}, \mathfrak{g}]` the semisimple part of {lean}`t`. For
$`X \in t_{ss}` at which no root vanishes, $`\mathfrak{z}` times the closed chamber of {lean}`X` for
the roots restricted to $`t_{ss}` is homeomorphic to the coadjoint orbit space, by the map sending
$`(z, s)` to the coadjoint orbit of $`B(z + s)`
({forward}`centerProdChamberCoadjointOrbitHomeomorph_apply`). Requiring $`X \in t_{ss}` loses
nothing: the roots vanish on $`\mathfrak{z}`, so the projection of a regular element of {lean}`t` to
$`t_{ss}` along $`\mathfrak{z}` is regular, with the same root values. -/
noncomputable def centerProdChamberCoadjointOrbitHomeomorph
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (evalOne).toLinearEquiv.toLinearMap)
    {X : (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule.comap t.subtype}
    (hX : ∀ i, α i X ≠ 0) :
    (LieAlgebra.center ℝ (GroupLieAlgebra I G)).toSubmodule.comap t.subtype ×
        closedChamber (fun i ↦ (α i).domRestrict
          ((LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule.comap t.subtype)) X ≃ₜ
      Quotient (coadjointRepresentation ℝ I G).orbitRel :=
  have hα (i : ι) : α i ≠ 0 := fun h0 ↦ hX i (by rw [h0, LinearMap.zero_apply])
  have hc := hD.isCompl_comap_center_comap_derivedSeries_of_compactSpace hα
  have hZ (i : ι) (z : t)
      (hz : z ∈ (LieAlgebra.center ℝ (GroupLieAlgebra I G)).toSubmodule.comap t.subtype) :
      α i z = 0 :=
    (hD.mem_center_iff (fun j h0 ↦ by have h := hF j; rw [h0, finrank_bot] at h; omega) z).mp
      hz i
  Homeomorph.symm <| (hD.chamberCoadjointOrbitHomeomorph hT hB hsep hF ht hX).symm.trans <|
    (closedChamberProdHomeomorph hZ
      ((Submodule.IsCompl.isTopCompl_iff_projectionOnto hc).mpr
        (LinearMap.continuous_of_finiteDimensional _))
      (X : t)).trans <|
    (Homeomorph.refl _).prodCongr <| (Homeomorph.refl _).subtype fun _ ↦ by
      rw [Submodule.projectionOnto_apply_left, Homeomorph.refl_apply, id]

/-- The homeomorphism {name}`centerProdChamberCoadjointOrbitHomeomorph` sends a central $`z` and a
point $`s` of the closed chamber of the semisimple part to the coadjoint orbit of $`B(z + s)`. -/
@[simp]
theorem centerProdChamberCoadjointOrbitHomeomorph_apply
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (evalOne).toLinearEquiv.toLinearMap)
    {X : (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule.comap t.subtype}
    (hX : ∀ i, α i X ≠ 0)
    (q : (LieAlgebra.center ℝ (GroupLieAlgebra I G)).toSubmodule.comap t.subtype ×
      closedChamber (fun i ↦ (α i).domRestrict
        ((LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule.comap t.subtype)) X) :
    hD.centerProdChamberCoadjointOrbitHomeomorph hT hB hsep hF ht hX q =
      Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (B ((q.1 : t) + (q.2.val : t))) := by
  simp [centerProdChamberCoadjointOrbitHomeomorph]

/-- The inverse of {name}`centerProdChamberCoadjointOrbitHomeomorph` sends the coadjoint orbit of
{lean}`B z + B s = B (z + s)`, for a central {lean}`z` and a point {lean}`s` of the closed chamber
of the semisimple part, back to $`(z, s)`. -/
@[simp]
theorem centerProdChamberCoadjointOrbitHomeomorph_symm_mk
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (evalOne).toLinearEquiv.toLinearMap)
    {X : (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule.comap t.subtype}
    (hX : ∀ i, α i X ≠ 0)
    (z : (LieAlgebra.center ℝ (GroupLieAlgebra I G)).toSubmodule.comap t.subtype)
    {s : (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule.comap t.subtype}
    (hs : s ∈ closedChamber (fun i ↦ (α i).domRestrict
      ((LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule.comap t.subtype)) X) :
    (hD.centerProdChamberCoadjointOrbitHomeomorph hT hB hsep hF ht hX).symm
        (Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (B (z : t) + B (s : t))) =
      (z, ⟨s, hs⟩) := by
  rw [Homeomorph.symm_apply_eq, centerProdChamberCoadjointOrbitHomeomorph_apply, map_add]

/-- *The centre and chamber components of a coadjoint orbit.* For every covector {lean}`ν`, with
$`(z, s)` the image of its coadjoint orbit under the inverse of
{name}`centerProdChamberCoadjointOrbitHomeomorph`, the covector $`B(z + s)` lies in the coadjoint
orbit of {lean}`ν`. -/
theorem orbitRel_centerProdChamberCoadjointOrbitHomeomorph_symm_mk
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (evalOne).toLinearEquiv.toLinearMap)
    {X : (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule.comap t.subtype}
    (hX : ∀ i, α i X ≠ 0) (ν : Dual ℝ (GroupLieAlgebra I G)) :
    (coadjointRepresentation ℝ I G).orbitRel ν
      (B ((((hD.centerProdChamberCoadjointOrbitHomeomorph hT hB hsep hF ht hX).symm
          (Quotient.mk _ ν)).1 : t) +
        (((hD.centerProdChamberCoadjointOrbitHomeomorph hT hB hsep hF ht hX).symm
          (Quotient.mk _ ν)).2.val : t))) :=
  Quotient.exact <| (Homeomorph.apply_symm_apply _ _).symm.trans
    (centerProdChamberCoadjointOrbitHomeomorph_apply hD hT hB hsep hF ht hX _)

end TauCeti.IsRootPlaneDecomposition
