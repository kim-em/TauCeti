/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
public import TauCeti.Geometry.Lie.Subgroup.Commutative
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.SpecialFunctions.Complex.UnitaryAddChar
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The period lattice and the real weights of circle characters

Let $`G` be a commutative finite-dimensional real Lie group with Lie algebra $`\mathfrak{g}` and
exponential $`\exp : \mathfrak{g} \to G`. With the circle period $`2\pi` of {name}`Circle.exp`,
$`t \mapsto e^{it}`, the *period lattice* of $`G` is

$`\Lambda_{\mathbb{Z}} = (2\pi)^{-1} \ker(\exp) = \{X \in \mathfrak{g} \mid \exp(2\pi X) = 1\}`

({forward}`TauCeti.periodLattice`). It is a discrete subgroup of $`\mathfrak{g}`, and for compact
$`G` it is a full lattice, which exhibits $`\mathfrak{g}` as the real scalar extension of
$`\Lambda_{\mathbb{Z}}` ({forward}`TauCeti.isIntegralLattice_periodLattice`).

A continuous character $`\chi : G \to \operatorname{Circle}` has a *real weight*
$`\alpha_{\chi} = \frac{1}{i}\, d\chi` ({forward}`ContinuousMonoidHom.lieWeight`), the real-linear
functional on $`\mathfrak{g}` obtained from the Lie map of $`\chi` through the identification of the
Lie algebra of the circle with $`\mathbb{R}` under which the abstract exponential of the circle is
{name}`Circle.exp`. It is characterized by

$`\chi(\exp X) = \operatorname{Circle.exp}(\alpha_{\chi}(X))`

({forward}`ContinuousMonoidHom.apply_lieExp_eq_circleExp_lieWeight`,
{forward}`ContinuousMonoidHom.eq_lieWeight`). The weight of a product of characters is the sum of
the weights, and the weight of $`\chi \circ f` is $`\alpha_{\chi} \circ df`. Even for noncommutative
$`G`, weights vanish on Lie brackets and are invariant under the group adjoint action. On the period
lattice weights take integer values: for $`\lambda \in \ker(\exp)` the number
$`\alpha_{\chi}(\lambda) / (2\pi)` is an integer.

For connected $`G` these weights are exactly the integral functionals: a character is determined by
its weight, and every real-linear functional taking integer values on $`\Lambda_{\mathbb{Z}}` is the
weight of a character ({forward}`ContinuousMonoidHom.range_lieWeight`). So the character group of a
torus is the lattice dual to $`\Lambda_{\mathbb{Z}}`. For the circle itself $`\Lambda_{\mathbb{Z}}`
corresponds to $`\mathbb{Z} \subseteq \mathbb{R}` and the identity character has weight one, which
fixes the normalization. More generally the character $`z \mapsto z^n` of the circle has weight $`n`
at the generator of {name}`Circle.exp`
({forward}`ContinuousMonoidHom.lieWeight_circleExpGenerator_eq_intCast_iff`).

This is the normalization of weights of torus actions: a commutative group acting on $`\mathbb{C}`
through a character $`\chi` acts by $`\exp(\xi) \cdot z = e^{i \alpha_{\chi}(\xi)} z`.

## Main definitions

* {forward}`TauCeti.periodLattice` $`I` $`G`: the period lattice
  $`\Lambda_{\mathbb{Z}} = (2\pi)^{-1} \ker(\exp)`.
* {forward}`TauCeti.periodLatticeMap` $`I` $`G`: the period lattice, read in the Lie algebra $`T_1G`
  of tangent vectors at the identity, where
  {name (scope := "TauCeti.Geometry.Lie.Exponential.Smoothness")}`TauCeti.mulInvariantExp` is the
  exponential.
* {forward}`ContinuousMonoidHom.lieWeight` χ: the real weight $`\alpha_{\chi}` of a circle
  character.

## Main results

* {forward}`TauCeti.mem_periodLattice`:
  $`X \in \Lambda_{\mathbb{Z}} \leftrightarrow \exp(2\pi X) = 1`.
* {forward}`TauCeti.isZLattice_periodLattice`, {forward}`TauCeti.isIntegralLattice_periodLattice`:
  for compact $`G`, the period lattice is a full lattice, and $`\mathfrak{g}` is its real scalar
  extension.
* {forward}`TauCeti.mulInvariantExp_two_pi_smul_eq_one_iff`,
  {forward}`TauCeti.isIntegralLattice_periodLatticeMap`: the same description and integrality of the
  period lattice in $`T_1G`.
* {forward}`ContinuousMonoidHom.lieMap_mem_periodLattice`: continuous homomorphisms preserve period
  lattices.
* {forward}`ContinuousMonoidHom.periodLatticeHom`,
  {forward}`ContinuousMonoidHom.periodLatticeMap_periodLatticeHom`: the induced map of period
  lattices, which in the model vector spaces is the differential at the identity.
* {forward}`ContinuousMonoidHom.apply_lieExp_eq_circleExp_lieWeight`,
  {forward}`ContinuousMonoidHom.eq_lieWeight`: the defining identity
  $`\chi(\exp X) = \operatorname{Circle.exp}(\alpha_{\chi}(X))`,
  and uniqueness of a functional satisfying it.
* {forward}`ContinuousMonoidHom.apply_mulInvariantExp_eq_circleExp_lieWeight`,
  {forward}`ContinuousMonoidHom.exists_apply_mulInvariantExp_eq_circleExp`: the same identity for
  the exponential of $`T_1G`, with the weight read in the model space.
* {forward}`ContinuousMonoidHom.lieWeight_mul`, {forward}`ContinuousMonoidHom.lieWeight_comp`:
  weights are additive in the character and natural in the group.
* {forward}`ContinuousMonoidHom.exists_linearMap_apply_mulInvariantExp_eq`: real weights of
  characters of a subgroup $`K`, on a linear subspace of $`\mathfrak{g}` that $`\exp` maps into
  $`K`.
* {forward}`ContinuousMonoidHom.lieWeight_lie`, {forward}`ContinuousMonoidHom.lieWeight_Ad`: weights
  vanish on brackets and are adjoint-invariant, including for noncommutative groups.
* {forward}`ContinuousMonoidHom.exists_lieWeight_apply_eq_intCast_mul_of_mem_ker`,
  {forward}`ContinuousMonoidHom.exists_lieWeight_apply_eq_intCast_of_mem_periodLattice`: integrality
  of weights on the kernel of the exponential and on the period lattice.
* {forward}`ContinuousMonoidHom.lieWeight_injective`,
  {forward}`ContinuousMonoidHom.range_lieWeight`: for connected $`G`, characters correspond exactly
  to functionals taking integer values on $`\Lambda_{\mathbb{Z}}`.
* {forward}`TauCeti.mem_periodLattice_circle`,
  {forward}`TauCeti.circleExpGenerator_mem_periodLattice`,
  {forward}`ContinuousMonoidHom.lieWeight_id_circle`,
  {forward}`ContinuousMonoidHom.lieWeight_circleExpGenerator_eq_intCast_iff`: the circle case; a
  continuous endomorphism of the circle is the power $`z \mapsto z^n` exactly when its weight is
  $`n`.

## References

* D. Bump, _Lie Groups_, 2nd ed., Springer GTM 225 (2013), Chapter 15 (Tori).
* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Springer GTM 98 (1985),
  Chapter I, § 3 (The Exponential Map).
-/

public section

noncomputable section

open Real
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  [IsMulCommutative G]

/-! ### The period lattice -/

variable (I G) in
/-- The *period lattice* $`\Lambda_{\mathbb{Z}} = (2\pi)^{-1} \ker(\exp)` of a commutative Lie
group: the elements $`X` of the Lie algebra with $`\exp(2\pi X) = 1`. -/
def periodLattice : AddSubgroup (LeftInvariantDerivation I G) :=
  (lieExpAddMonoidHom (I := I) (G := G)).ker.comap
    (DistribSMul.toAddMonoidHom (LeftInvariantDerivation I G) (2 * π))

/-- Membership in the period lattice: $`X \in \Lambda_{\mathbb{Z}}` exactly when
$`\exp(2\pi X) = 1`. -/
@[simp]
theorem mem_periodLattice {X : LeftInvariantDerivation I G} :
    X ∈ periodLattice I G ↔ lieExp ((2 * π) • X) = 1 := by
  rw [periodLattice, AddSubgroup.mem_comap, DistribSMul.toAddMonoidHom_apply,
    mem_ker_lieExpAddMonoidHom]

/-- An element of the kernel of the exponential is $`2\pi` times an element of the period lattice.
-/
theorem inv_two_pi_smul_mem_periodLattice_iff {X : LeftInvariantDerivation I G} :
    (2 * π)⁻¹ • X ∈ periodLattice I G ↔ X ∈ (lieExpAddMonoidHom (I := I) (G := G)).ker := by
  rw [mem_periodLattice, smul_inv_smul₀ two_pi_pos.ne', mem_ker_lieExpAddMonoidHom]

/-- The period lattice is the kernel of the exponential scaled by $`(2\pi)^{-1}`. -/
theorem periodLattice_eq_map :
    periodLattice I G = (lieExpAddMonoidHom (I := I) (G := G)).ker.map
      (DistribSMul.toAddMonoidHom (LeftInvariantDerivation I G) (2 * π)⁻¹) := by
  ext X
  rw [AddSubgroup.mem_map]
  refine ⟨fun hX ↦ ⟨(2 * π) • X, mem_ker_lieExpAddMonoidHom.2 (mem_periodLattice.1 hX), ?_⟩, ?_⟩
  · rw [DistribSMul.toAddMonoidHom_apply, inv_smul_smul₀ two_pi_pos.ne']
  · rintro ⟨Y, hY, rfl⟩
    exact inv_two_pi_smul_mem_periodLattice_iff.2 hY

/-- *The period lattice is discrete.* -/
instance discreteTopology_periodLattice : DiscreteTopology (periodLattice I G) :=
  DiscreteTopology.of_continuous_injective
    (f := fun X : periodLattice I G ↦
      (⟨(2 * π) • (X : LeftInvariantDerivation I G),
        mem_ker_lieExpAddMonoidHom.2 (mem_periodLattice.1 X.property)⟩ :
        (lieExpAddMonoidHom (I := I) (G := G)).ker))
    (by fun_prop)
    (fun X Y h ↦ Subtype.ext (smul_right_injective _ two_pi_pos.ne' (congrArg Subtype.val h)))

/-! ### The period lattice in the Lie algebra -/

variable (I G) in
/-- The period lattice $`\Lambda_{\mathbb{Z}} = \{X \mid \exp(2\pi X) = 1\}`
({name}`TauCeti.periodLattice`), a lattice of left-invariant derivations, mapped into the Lie
algebra $`\mathfrak{g} = T_1G` of tangent vectors at $`1`. -/
noncomputable def periodLatticeMap : periodLattice I G →+ E :=
  ((leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint).toLinearMap.toAddMonoidHom.comp
      (periodLattice I G).subtype : periodLattice I G →+ GroupLieAlgebra I G)

variable (I G) in
@[simp]
theorem periodLatticeMap_apply (X : periodLattice I G) :
    periodLatticeMap I G X = leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint X :=
  (rfl)

variable (I G) in
/-- $`\exp(2\pi \xi) = 1` exactly when {lean}`ξ` lies in the period lattice. -/
theorem mulInvariantExp_two_pi_smul_eq_one_iff (ξ : E) :
    mulInvariantExp (I := I) (G := G) ((2 * π) • ξ) = 1 ↔ ξ ∈ Set.range (periodLatticeMap I G) := by
  let ε := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  -- `exp (2π ε X) = lieExp (2π X)`, where the scalar multiplications of `E` and `𝔤` agree.
  have hexp (X : LeftInvariantDerivation I G) :
      mulInvariantExp (I := I) (G := G) ((2 * π) • (ε X : E)) = lieExp ((2 * π) • X) := by
    rw [lieExp_eq_mulInvariantExp, map_smul]
  refine ⟨fun hξ ↦ ?_, ?_⟩
  · obtain ⟨X, rfl⟩ := ε.surjective ξ
    exact ⟨⟨X, mem_periodLattice.2 ((hexp X).symm.trans hξ)⟩, rfl⟩
  · rintro ⟨X, rfl⟩
    exact (hexp X).trans (mem_periodLattice.1 X.property)

section Compact

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The Lie algebra is finite-dimensional; a local instance for this section. -/
local instance : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))

/-- *The period lattice of a compact commutative Lie group spans the Lie algebra.* -/
theorem span_periodLattice_eq_top :
    Submodule.span ℝ (periodLattice I G : Set (LeftInvariantDerivation I G)) = ⊤ := by
  rw [eq_top_iff, ← span_ker_lieExpAddMonoidHom_eq_top (I := I) (G := G), Submodule.span_le]
  intro X hX
  rw [← smul_inv_smul₀ two_pi_pos.ne' X]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span (inv_two_pi_smul_mem_periodLattice_iff.2 hX))

/-- *The period lattice of a compact commutative Lie group is a full lattice.* -/
instance isZLattice_periodLattice : IsZLattice ℝ (periodLattice I G).toIntSubmodule where
  span_top := by
    rw [AddSubgroup.coe_toIntSubmodule]
    exact span_periodLattice_eq_top

/-- *The Lie algebra of a compact commutative Lie group is the real scalar extension of its
period lattice.* -/
theorem isIntegralLattice_periodLattice :
    Toric.IsIntegralLattice (periodLattice I G).subtype :=
  Toric.isIntegralLattice_subtype_of_isZLattice (periodLattice I G).toIntSubmodule

variable (I G) in
/-- The period lattice of a compact commutative Lie group, read in $`\mathfrak{g}`, is an integral
lattice. -/
theorem isIntegralLattice_periodLatticeMap : Toric.IsIntegralLattice (periodLatticeMap I G) :=
  (Toric.isIntegralLattice_congr (AddEquiv.refl _)
    (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint) fun _ ↦ rfl).1 isIntegralLattice_periodLattice

end Compact

/-- *The period lattice of the circle* corresponds to $`\mathbb{Z} \subseteq \mathbb{R}` under the
identification of the Lie algebra of the circle with $`\mathbb{R}` normalized by {name}`Circle.exp`.
-/
theorem mem_periodLattice_circle {X : LeftInvariantDerivation (𝓡 1) Circle} :
    X ∈ periodLattice (𝓡 1) Circle ↔ ∃ n : ℤ, circleLieAlgebraEquiv X = n := by
  rw [mem_periodLattice, ← circleLieAlgebraEquiv.symm_apply_apply X, ← map_smul, lieExp_circle,
    LinearEquiv.apply_symm_apply, smul_eq_mul, Circle.exp_eq_one]
  refine exists_congr fun n ↦ ?_
  constructor <;> intro h <;> nlinarith [two_pi_pos]

/-- The generator of {name}`Circle.exp` lies in the period lattice of the circle. -/
theorem circleExpGenerator_mem_periodLattice : circleExpGenerator ∈ periodLattice (𝓡 1) Circle :=
  mem_periodLattice_circle.2 ⟨1, by rw [circleLieAlgebraEquiv_apply_generator, Int.cast_one]⟩

end TauCeti

namespace ContinuousMonoidHom

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]

/-! ### Period lattices under homomorphisms -/

/-- *Continuous homomorphisms preserve period lattices.* -/
theorem lieMap_mem_periodLattice
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
    [FiniteDimensional ℝ E'] [LieGroup I' ∞ G'] [T2Space G'] [BoundarylessManifold I' G']
    [T2Space G] [BoundarylessManifold I G]
    [IsMulCommutative G] [IsMulCommutative G'] (f : G →ₜ* G') {X : LeftInvariantDerivation I G}
    (hX : X ∈ periodLattice I G) :
    lieMap (I := I) (I' := I') f X ∈ periodLattice I' G' := by
  rw [mem_periodLattice] at hX ⊢
  rw [← map_smul, ← map_lieExp, hX, map_one]

section PeriodLatticeHom

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [FiniteDimensional ℝ E'] [LieGroup I' ∞ G'] [T2Space G'] [BoundarylessManifold I' G']
  [T2Space G] [BoundarylessManifold I G] [IsMulCommutative G] [IsMulCommutative G']

/-- The map of period lattices $`\Lambda_{\mathbb{Z}}(G) \to \Lambda_{\mathbb{Z}}(G')` induced by a
continuous homomorphism $`f : G \to G'` of commutative Lie groups: the restriction of its Lie map
$`df` ({name}`ContinuousMonoidHom.lieMap_mem_periodLattice`). -/
noncomputable def periodLatticeHom (f : G →ₜ* G') : periodLattice I G →+ periodLattice I' G' :=
  ((lieMap (I := I) (I' := I') f).toLinearMap.toAddMonoidHom.comp
    (periodLattice I G).subtype).codRestrict _ fun X ↦ lieMap_mem_periodLattice f X.property

@[simp]
theorem coe_periodLatticeHom_apply (f : G →ₜ* G') (X : periodLattice I G) :
    (periodLatticeHom (I := I) (I' := I') f X : LeftInvariantDerivation I' G') =
      lieMap (I := I) (I' := I') f X :=
  (rfl)

/-- Read in the model vector spaces by {name}`TauCeti.periodLatticeMap`, the map of period lattices
induced by {lean}`f` is the differential $`df` of {lean}`f` at the identity. -/
theorem periodLatticeMap_periodLatticeHom (f : G →ₜ* G') (X : periodLattice I G) :
    periodLatticeMap I' G' (periodLatticeHom (I := I) (I' := I') f X) =
      (f : G →* G').groupLieAlgebraMap I I' (periodLatticeMap I G X) := by
  have h := leftInvariantDerivationLieEquivGroupLieAlgebra_symm_groupLieAlgebraMap
    (f.toContMDiffMonoidMorphism I I') (X : LeftInvariantDerivation I G)
  have hf : (f.toContMDiffMonoidMorphism I I').toMonoidHom = (f : G →* G') :=
    MonoidHom.ext fun x ↦ by simp
  rw [hf, LieEquiv.symm_apply_eq, leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
    leftInvariantDerivationLieEquivGroupLieAlgebra_apply] at h
  rw [periodLatticeMap_apply, periodLatticeMap_apply, coe_periodLatticeHom_apply, lieMap_def]
  exact h.symm

end PeriodLatticeHom

/-! ### The real weight of a circle character -/

/-- The *real weight* $`\alpha_{\chi} = \frac{1}{i}\, d\chi` of a continuous character
{lean}`χ : G → Circle`: the Lie map of {lean}`χ` followed by the identification of the Lie algebra
of the circle with $`\mathbb{R}` under which the abstract exponential of the circle is
{name}`Circle.exp`. It is characterized by
$`\chi(\exp X) = \operatorname{Circle.exp}(\alpha_{\chi}(X))`
({forward}`ContinuousMonoidHom.apply_lieExp_eq_circleExp_lieWeight`). -/
def lieWeight (χ : G →ₜ* Circle) : Module.Dual ℝ (LeftInvariantDerivation I G) :=
  circleLieAlgebraEquiv.toLinearMap ∘ₗ (lieMap (I := I) (I' := 𝓡 1) χ).toLinearMap

theorem lieWeight_apply (χ : G →ₜ* Circle) (X : LeftInvariantDerivation I G) :
    lieWeight χ X = circleLieAlgebraEquiv (lieMap (I := I) (I' := 𝓡 1) χ X) :=
  (rfl)

/-- The weight of a circle character vanishes on Lie brackets. -/
@[simp]
theorem lieWeight_lie (χ : G →ₜ* Circle) (X Y : LeftInvariantDerivation I G) :
    lieWeight χ ⁅X, Y⁆ = 0 := by
  rw [lieWeight_apply, LieHom.map_lie, LieModule.IsTrivial.trivial, map_zero]

/-- *Naturality of weights.* The weight of $`\chi \circ f` is the weight of {lean}`χ` composed with
the Lie map of {lean}`f`. -/
theorem lieWeight_comp
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
    [FiniteDimensional ℝ E'] [LieGroup I' ∞ G'] (χ : G' →ₜ* Circle) (f : G →ₜ* G') :
    lieWeight (I := I) (χ.comp f) =
      lieWeight (I := I') (G := G') χ ∘ₗ (lieMap (I := I) (I' := I') f).toLinearMap := by
  ext X
  rw [lieWeight_apply (I := I), lieMap_comp (I := I) (I' := I') (I'' := 𝓡 1),
    LinearMap.comp_apply, LieHom.coe_toLinearMap, lieWeight_apply (I := I'), LieHom.comp_apply]

/-- *Characters are determined by their weights* on a connected Lie group. -/
theorem lieWeight_injective [PreconnectedSpace G] :
    Function.Injective (lieWeight (I := I) : (G →ₜ* Circle) → _) := by
  intro χ ψ h
  apply lieMap_injective (I := I) (I' := 𝓡 1)
  refine LieHom.coe_injective (funext fun X ↦ circleLieAlgebraEquiv.injective ?_)
  exact LinearMap.congr_fun h X

variable [T2Space G] [BoundarylessManifold I G]

/-- *The defining identity of the real weight*:
$`\chi(\exp X) = \operatorname{Circle.exp}(\alpha_{\chi}(X))`. -/
@[simp]
theorem apply_lieExp_eq_circleExp_lieWeight (χ : G →ₜ* Circle)
    (X : LeftInvariantDerivation I G) :
    χ (lieExp X) = Circle.exp (lieWeight χ X) := by
  rw [map_lieExp (I' := 𝓡 1), lieWeight_apply, ← lieExp_circle,
    LinearEquiv.symm_apply_apply]

/-- *Uniqueness of the real weight.* A real-linear functional {lean}`α` with
$`\chi(\exp X) = \operatorname{Circle.exp}(\alpha(X))` for every $`X` is the weight of {lean}`χ`. -/
theorem eq_lieWeight {χ : G →ₜ* Circle} {α : Module.Dual ℝ (LeftInvariantDerivation I G)}
    (h : ∀ X, χ (lieExp X) = Circle.exp (α X)) : α = lieWeight χ := by
  ext X
  by_contra hne
  have hc : α X - lieWeight χ X ≠ 0 := sub_ne_zero.2 hne
  -- At `(π / c) • X`, where `c = α X - α_χ X`, the two exponentials differ by `Circle.exp π`.
  have hX := h ((π / (α X - lieWeight χ X)) • X)
  rw [apply_lieExp_eq_circleExp_lieWeight, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul,
    smul_eq_mul] at hX
  have hπ : Circle.exp π = 1 := by
    rw [show π = π / (α X - lieWeight χ X) * α X - π / (α X - lieWeight χ X) * lieWeight χ X by
      field_simp, Circle.exp_sub, ← hX, div_self']
  exact Circle.exp_pi_ne_one hπ

/-- *The defining identity of the real weight on the tangent-space Lie algebra.* Read on
$`\mathfrak{g} = T_1 G` through the identification of left-invariant derivations with $`T_1 G`, the
real weight of a continuous character $`\chi : G \to S^1` satisfies
$`\chi(\exp \xi) = \operatorname{Circle.exp}(\alpha_{\chi}(\xi))` for the exponential
{name (scope := "TauCeti.Geometry.Lie.Exponential.Smoothness")}`TauCeti.mulInvariantExp`. -/
theorem apply_mulInvariantExp_eq_circleExp_lieWeight (χ : G →ₜ* Circle)
    (ξ : GroupLieAlgebra I G) :
    χ (mulInvariantExp (I := I) ξ) = Circle.exp (lieWeight χ
      ((leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).symm ξ)) := by
  rw [← apply_lieExp_eq_circleExp_lieWeight, lieExp_eq_mulInvariantExp,
    LinearEquiv.apply_symm_apply]

/-- *The real weight on the tangent-space Lie algebra.* A continuous character $`\chi : G \to S^1`
has a real weight on $`\mathfrak{g} = T_1 G`, read in the model space {lean}`E`: some
$`\alpha \in E^*` has $`\chi(\exp \xi) = \operatorname{Circle.exp}(\alpha(\xi))` for the exponential
{name (scope := "TauCeti.Geometry.Lie.Exponential.Smoothness")}`TauCeti.mulInvariantExp`
({name}`ContinuousMonoidHom.apply_mulInvariantExp_eq_circleExp_lieWeight` gives it explicitly). -/
theorem exists_apply_mulInvariantExp_eq_circleExp (χ : G →ₜ* Circle) :
    ∃ α : StrongDual ℝ E, ∀ ξ : GroupLieAlgebra I G,
      χ (mulInvariantExp (I := I) ξ) = Circle.exp (α ξ) :=
  ⟨LinearMap.toContinuousLinearMap (lieWeight χ ∘ₗ (leftInvariantDerivationEquivGroupLieAlgebra
    (I := I) (G := G) BoundarylessManifold.isInteriorPoint).symm.toLinearMap),
    apply_mulInvariantExp_eq_circleExp_lieWeight χ⟩

omit [T2Space G] [BoundarylessManifold I G] in
/-- The weight of a circle character is invariant under the group adjoint action. -/
@[simp]
theorem lieWeight_Ad (χ : G →ₜ* Circle) (g : G) (X : LeftInvariantDerivation I G) :
    lieWeight χ (Lie.Ad (I := I) g X) = lieWeight χ X := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  have h := eq_lieWeight (I := I) (χ := χ)
    (α := (lieWeight χ).comp (Lie.Ad (I := I) g).toLinearEquiv.toLinearMap) (fun Y ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv]
      rw [← apply_lieExp_eq_circleExp_lieWeight, ← Lie.conj_lieExp (I := I) g Y]
      simp only [map_mul, map_inv]
      rw [mul_comm (χ g), mul_inv_cancel_right])
  exact LinearMap.congr_fun h X

/-- The trivial character has weight zero. -/
@[simp]
theorem lieWeight_one : lieWeight (I := I) (1 : G →ₜ* Circle) = 0 :=
  (eq_lieWeight fun X ↦ by rw [LinearMap.zero_apply, Circle.exp_zero]; rfl).symm

/-- *Weights are additive*: the weight of a product of characters is the sum of the weights. -/
@[simp]
theorem lieWeight_mul (χ ψ : G →ₜ* Circle) :
    lieWeight (I := I) (χ * ψ) = lieWeight χ + lieWeight ψ :=
  (eq_lieWeight fun X ↦ by
    rw [mul_apply, apply_lieExp_eq_circleExp_lieWeight, apply_lieExp_eq_circleExp_lieWeight,
      LinearMap.add_apply, Circle.exp_add]).symm

/-- The weight of the inverse character is the negative weight. -/
@[simp]
theorem lieWeight_inv (χ : G →ₜ* Circle) : lieWeight (I := I) χ⁻¹ = -lieWeight χ := by
  rw [eq_neg_iff_add_eq_zero, ← lieWeight_mul, inv_mul_cancel, lieWeight_one]

/-- The weight of a power of a character is the corresponding multiple of its weight. -/
@[simp]
theorem lieWeight_pow (χ : G →ₜ* Circle) (n : ℕ) :
    lieWeight (I := I) (χ ^ n) = n • lieWeight χ := by
  induction n with
  | zero => rw [pow_zero, lieWeight_one, zero_smul]
  | succ n ih => rw [pow_succ, lieWeight_mul, ih, succ_nsmul]

/-- The weight of an integer power of a character is the corresponding multiple of its weight. -/
@[simp]
theorem lieWeight_zpow (χ : G →ₜ* Circle) (n : ℤ) :
    lieWeight (I := I) (χ ^ n) = n • lieWeight χ := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, lieWeight_pow, natCast_zsmul]
  | negSucc n => rw [zpow_negSucc, lieWeight_inv, lieWeight_pow, negSucc_zsmul]

/-- The identity character of the circle has weight one: its weight is the identification of the
Lie algebra of the circle with $`\mathbb{R}`. -/
@[simp]
theorem lieWeight_id_circle :
    lieWeight (I := 𝓡 1) (ContinuousMonoidHom.id Circle) = circleLieAlgebraEquiv.toLinearMap :=
  (eq_lieWeight fun X ↦ by
    rw [coe_id, id_eq, LinearEquiv.coe_toLinearMap, ← lieExp_circle,
        LinearEquiv.symm_apply_apply]).symm

/-- *The degree of a circle endomorphism is its weight at the generator*: a continuous
endomorphism {lean}`f` of the circle is $`z \mapsto z^n` exactly when its weight at the generator of
{name}`Circle.exp` is {lean}`n`. -/
theorem lieWeight_circleExpGenerator_eq_intCast_iff (f : Circle →ₜ* Circle) (n : ℤ) :
    lieWeight (I := 𝓡 1) f circleExpGenerator = n ↔ ∀ z, f z = z ^ n := by
  constructor
  · intro hf z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    -- The circle Lie algebra is spanned by the generator, so `α_f(X) = c(X) α_f(∂_θ)`.
    have hX : lieWeight (I := 𝓡 1) f (circleLieAlgebraEquiv.symm t) = t * n := by
      conv_lhs => rw [← circleLieAlgebraEquiv_smul_circleExpGenerator
        (circleLieAlgebraEquiv.symm t)]
      rw [map_smul, smul_eq_mul, hf, LinearEquiv.apply_symm_apply]
    rw [← lieExp_circle, apply_lieExp_eq_circleExp_lieWeight, hX, lieExp_circle,
      ← Circle.exp_zsmul, zsmul_eq_mul, mul_comm]
  · intro hf
    have h : f = ContinuousMonoidHom.id Circle ^ n := ext fun z ↦ by
      rw [hf, ContinuousMonoidHom.zpow_apply, coe_id, id_eq]
    rw [h, lieWeight_zpow, lieWeight_id_circle, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
      circleLieAlgebraEquiv_apply_generator, zsmul_one]

/-! ### Real weights of characters of subgroups -/

section Subgroup

variable [IsMulCommutative G]

/-- *Real weights of characters of a subgroup.* Let {lean}`S` be a linear subspace of the Lie
algebra $`\mathfrak{g}` of a commutative Lie group whose exponentials lie in a subgroup {lean}`K`.
Every continuous character {lean}`χ` of {lean}`K` is $`e^{i \mathcal{l}}` on $`\exp(S)`, for a
real-linear functional $`\mathcal{l}` on {lean}`S`: {name}`exp` is a continuous homomorphism on the
commutative group {lean}`G`, so $`\xi \mapsto \chi(\exp(\xi))` is a continuous unitary character of
{lean}`S`. -/
theorem exists_linearMap_apply_mulInvariantExp_eq {K : Subgroup G} (χ : K →ₜ* Circle)
    {S : Submodule ℝ E}
    (hS : ∀ ξ ∈ S, mulInvariantExp (I := I) (G := G) (ξ : GroupLieAlgebra I G) ∈ K) :
    ∃ ℓ : S →ₗ[ℝ] ℝ, ∀ ξ : S, χ ⟨_, hS ξ ξ.property⟩ = Circle.exp (ℓ ξ) := by
  -- `ξ ↦ exp ξ` is a continuous homomorphism from `S` to `K`.
  let e : S → K := fun ξ ↦ ⟨_, hS ξ ξ.property⟩
  have he (ξ η : S) : e (ξ + η) = e ξ * e η := Subtype.ext <| by
    have h := congrArg Additive.toMul (map_add (mulInvariantExpAddMonoidHom I G) (ξ : E) η)
    simp only [mulInvariantExpAddMonoidHom_apply, toMul_ofMul, toMul_add] at h
    -- The coercions of `S` and of `K` commute with `+` and `*` by definition.
    exact h
  have hcont : Continuous e := Continuous.subtype_mk
    ((contMDiff_mulInvariantExp (I := I) (G := G)).continuous.comp continuous_subtypeVal) _
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let ψ : AddChar S ℂ :=
    { toFun := fun ξ ↦ (χ (e ξ) : ℂ)
      map_zero_eq_one' := by
        rw [show e 0 = 1 from Subtype.ext (mulInvariantExp_zero (I := I) (G := G)), map_one,
          Circle.coe_one]
      map_add_eq_mul' := fun ξ η ↦ by rw [he, map_mul, Circle.coe_mul] }
  obtain ⟨ℓ, hℓ⟩ := AddChar.exists_eq_exp_mul_I ψ
    (continuous_subtypeVal.comp ((map_continuous χ).comp hcont)) fun ξ ↦ Circle.norm_coe _
  exact ⟨ℓ.toLinearMap, fun ξ ↦ Circle.ext ((hℓ ξ).trans (Circle.coe_exp _).symm)⟩

end Subgroup

/-! ### Integrality of weights -/

section Integral

variable [IsMulCommutative G]

/-- *Weights are integral on the kernel of the exponential*: for $`\exp(\lambda) = 1`, the number
$`\alpha_{\chi}(\lambda) / (2\pi)` is an integer. -/
theorem exists_lieWeight_apply_eq_intCast_mul_of_mem_ker (χ : G →ₜ* Circle)
    {X : LeftInvariantDerivation I G} (hX : X ∈ (lieExpAddMonoidHom (I := I) (G := G)).ker) :
    ∃ n : ℤ, lieWeight χ X = n * (2 * π) := by
  rw [← Circle.exp_eq_one, ← apply_lieExp_eq_circleExp_lieWeight,
    (mem_ker_lieExpAddMonoidHom (I := I)).1 hX, map_one]

/-- *Weights take integer values on the period lattice.* -/
theorem exists_lieWeight_apply_eq_intCast_of_mem_periodLattice (χ : G →ₜ* Circle)
    {X : LeftInvariantDerivation I G} (hX : X ∈ periodLattice I G) :
    ∃ n : ℤ, lieWeight χ X = n := by
  obtain ⟨n, hn⟩ := exists_lieWeight_apply_eq_intCast_mul_of_mem_ker χ
    ((mem_ker_lieExpAddMonoidHom (I := I)).2 (mem_periodLattice.1 hX))
  refine ⟨n, mul_right_cancel₀ two_pi_pos.ne' ?_⟩
  rw [← hn, map_smul, smul_eq_mul, mul_comm]

variable [IsTopologicalGroup G] [PreconnectedSpace G]

/-- The Lie algebra is finite-dimensional; a local instance for this section. -/
local instance : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))

/-- *Every integral functional is a weight.* On a connected commutative Lie group, a real-linear
functional taking integer values on the period lattice is the weight of a continuous character. -/
theorem exists_lieWeight_eq {α : Module.Dual ℝ (LeftInvariantDerivation I G)}
    (hα : ∀ X ∈ periodLattice I G, ∃ n : ℤ, α X = n) :
    ∃ χ : G →ₜ* Circle, lieWeight χ = α := by
  -- `X ↦ Circle.exp (α X)` kills the kernel of the exponential, so it factors through
  -- `𝔤 ⧸ ker(exp) ≃ G`.
  let φ : LeftInvariantDerivation I G →+ Additive Circle :=
    Real.probChar.toAddMonoidHom.comp α.toAddMonoidHom
  have hN : (lieExpAddMonoidHom (I := I) (G := G)).ker ≤ φ.ker := by
    intro X hX
    obtain ⟨n, hn⟩ := hα _ (inv_two_pi_smul_mem_periodLattice_iff.2 hX)
    rw [map_smul, smul_eq_mul] at hn
    have hαX : α X = n * (2 * π) := by
      field_simp at hn
      linarith
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hαX]
    exact Circle.exp_int_mul_two_pi n
  have hφ : Continuous φ :=
    continuous_ofMul.comp (Circle.exp.continuous.comp α.continuous_of_finiteDimensional)
  refine ⟨lieExpLift φ hφ hN, (eq_lieWeight fun X ↦ ?_).symm⟩
  simp [φ, Real.probChar_apply']

/-- *The character lattice is dual to the period lattice.* On a connected commutative Lie group,
the weights of continuous characters are exactly the real-linear functionals taking integer values
on the period lattice. -/
theorem range_lieWeight :
    Set.range (lieWeight (I := I) : (G →ₜ* Circle) → _) =
      {α : Module.Dual ℝ (LeftInvariantDerivation I G) |
        ∀ X ∈ periodLattice I G, ∃ n : ℤ, α X = n} := by
  ext α
  exact ⟨by rintro ⟨χ, rfl⟩ X hX; exact exists_lieWeight_apply_eq_intCast_of_mem_periodLattice χ hX,
    exists_lieWeight_eq⟩

end Integral

end ContinuousMonoidHom
