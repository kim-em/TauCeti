/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Action
public import TauCeti.Topology.Algebra.Group.Quotient.LocalSection
public import TauCeti.Topology.Algebra.OrthogonalGroup
public import TauCeti.Topology.Grassmannian.FrameQuotient
public import TauCeti.Topology.Grassmannian.SphereBundle.SpecialUnitary
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
import scripts.DocRoles

set_option doc.verso true

/-!
# The sphere bundle $`\operatorname{SO}(n) \to \operatorname{SO}(1 + n) \to S^n`

Evaluating a special orthogonal matrix on the first coordinate vector $`e_0` gives the map
$`\operatorname{SO}(1 + n) \to S^n`, $`A \mapsto A e_0`
({forward}`TauCeti.specialOrthogonalSphereMap`), to the unit sphere of $`\mathbb{R}^{1 + n}`. Its
fibre over $`e_0` is the block subgroup $`\operatorname{diag}(1, \operatorname{SO}(n))`, the image
of {name}`Matrix.SpecialOrthogonalGroup.fromBlocksOne`. For $`n \ge 1` this map is surjective and a
locally trivial bundle with fibre $`\operatorname{SO}(n)`, and hence a Serre fibration. For $`n = 0`
it is not surjective: $`\operatorname{SO}(1)` is trivial while $`S^0` has two points.

Since {name}`Matrix.specialOrthogonalGroup` is {name}`Matrix.specialUnitaryGroup` for the trivial
star of $`\mathbb{R}`, this map is the special unitary evaluation map
{name}`TauCeti.specialUnitarySphereMap` over $`\mathbb{R}`
({module}`TauCeti.Topology.Grassmannian.SphereBundle.SpecialUnitary`), and its continuity, fibre,
surjectivity and Serre fibration property are specializations of those statements. What is special
to $`\mathbb{R}` is a chart over the whole complement of a point.

These charts come from explicit local sections. For unit vectors $`b` and $`y` with $`y \ne -b`, the
reflection in $`b` followed by the reflection in $`b + y` is a rotation taking $`b` to $`y`
({name}`TauCeti.sphereRotation`), and it depends continuously on $`y`. Composing it with a fixed
rotation taking $`e_0` to $`b` gives a continuous section of $`A \mapsto A e_0` over the complement
of $`-b`. Through the identification of the sphere with the orthonormal one-frames
({name}`TauCeti.finiteOrthonormalFrame.sphereHomeomorph`) and the homogeneous-space description
$`\operatorname{SO}(1 + n) / \operatorname{Stab}(e_0) \simeq_t V_1(\mathbb{R}^{1 + n})`, such a
section is a local section of a subgroup quotient, which yields the chart
({name}`Subgroup.localSectionTrivialization`).

The coordinates are indexed by {forward_lean}`Fin (1 + n)`, so that the block subgroup
$`\operatorname{diag}(1, \operatorname{SO}(n))` is the image of
$`\operatorname{fromBlocksOne}(\mathbb{R}, 1, n)` without reindexing.

## Main definitions

* {forward}`TauCeti.specialOrthogonalSphereMap`: the evaluation map
  $`\operatorname{SO}(1 + n) \to S^n`, $`A \mapsto A e_0`.
* {forward}`TauCeti.specialOrthogonalSphereFiberHomeomorph`: $`\operatorname{SO}(n)` is homeomorphic
  to the fibre of $`A \mapsto A e_0` over $`e_0`, through $`B \mapsto \operatorname{diag}(1, B)`.

## Main results

* {forward}`TauCeti.specialOrthogonalSphereMap_eq_specialOrthogonalSphereMap_one_iff`: the fibre
  over $`e_0` is the image of $`\operatorname{SO}(n)`.
* {forward}`TauCeti.exists_trivialization_specialOrthogonalSphereMap`: a chart with fibre
  $`\operatorname{SO}(n)` over the complement of each point.
* {forward}`TauCeti.specialOrthogonalSphereMap_mem_serreFibrations`:
  $`\operatorname{SO}(1 + n) \to S^n` is a Serre fibration.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, §4.2 (fiber bundles of
  orthogonal groups over spheres).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 6.34, where this fibration
  produces the classes of $`\operatorname{SO}(n + 1)` covering odd spheres.
-/

public section

open Matrix Metric Set Topology

noncomputable section

namespace TauCeti

/-! ### The evaluation map $`\operatorname{SO}(1 + n) \to S^n` -/

variable (n : ℕ)

/-- The evaluation map $`\operatorname{SO}(1 + n) \to S^n`, $`A \mapsto A e_0`, on the first
coordinate vector $`e_0`: the special unitary evaluation map over $`\mathbb{R}`. -/
def specialOrthogonalSphereMap (A : specialOrthogonalGroup (Fin (1 + n)) ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1 :=
  specialUnitarySphereMap n A

variable {n}

/-- In coordinates, {lean}`specialOrthogonalSphereMap n A` is the first column $`A e_0` of
{lean}`A`. -/
@[simp]
theorem coe_specialOrthogonalSphereMap (A : specialOrthogonalGroup (Fin (1 + n)) ℝ) :
    (specialOrthogonalSphereMap n A : EuclideanSpace ℝ (Fin (1 + n))) =
      WithLp.toLp 2 ((A : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ).col 0) :=
  coe_specialUnitarySphereMap A

variable (n) in
/-- The evaluation map $`\operatorname{SO}(1 + n) \to S^n` is continuous. -/
theorem continuous_specialOrthogonalSphereMap : Continuous (specialOrthogonalSphereMap n) :=
  continuous_specialUnitarySphereMap ℝ n

/-- The evaluation map is equivariant: $`(A B) e_0 = A (B e_0)`. -/
theorem ofLp_specialOrthogonalSphereMap_mul (A B : specialOrthogonalGroup (Fin (1 + n)) ℝ) :
    WithLp.ofLp (specialOrthogonalSphereMap n (A * B) : EuclideanSpace ℝ (Fin (1 + n))) =
      (A : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) *ᵥ
        WithLp.ofLp (specialOrthogonalSphereMap n B : EuclideanSpace ℝ (Fin (1 + n))) :=
  ofLp_specialUnitarySphereMap_mul A B

/-- The fibre of $`A \mapsto A e_0` over $`e_0` is the block subgroup
$`\operatorname{diag}(1, \operatorname{SO}(n))`. -/
theorem specialOrthogonalSphereMap_eq_specialOrthogonalSphereMap_one_iff
    {A : specialOrthogonalGroup (Fin (1 + n)) ℝ} :
    specialOrthogonalSphereMap n A = specialOrthogonalSphereMap n 1 ↔
      A ∈ (SpecialOrthogonalGroup.fromBlocksOne ℝ 1 n).range := by
  rw [SpecialOrthogonalGroup.fromBlocksOne_eq_specialUnitaryGroup_fromBlocksOne]
  exact specialUnitarySphereMap_eq_specialUnitarySphereMap_one_iff

/-- For $`n \ge 1`, every unit vector of $`\mathbb{R}^{1 + n}` is $`A e_0` for some
$`A \in \operatorname{SO}(1 + n)`. -/
theorem surjective_specialOrthogonalSphereMap [NeZero n] :
    Function.Surjective (specialOrthogonalSphereMap n) :=
  surjective_specialUnitarySphereMap

/-! ### The fibre over $`e_0` -/

variable (n) in
/-- The fibre of $`A \mapsto A e_0` over $`e_0` is $`\operatorname{SO}(n)`: the block embedding
$`B \mapsto \operatorname{diag}(1, B)` is a homeomorphism of $`\operatorname{SO}(n)` onto the
special orthogonal matrices fixing $`e_0`. -/
def specialOrthogonalSphereFiberHomeomorph :
    specialOrthogonalGroup (Fin n) ℝ ≃ₜ
      specialOrthogonalSphereMap n ⁻¹' {specialOrthogonalSphereMap n 1} :=
  specialUnitarySphereFiberHomeomorph ℝ n

@[simp]
theorem coe_specialOrthogonalSphereFiberHomeomorph_apply (B : specialOrthogonalGroup (Fin n) ℝ) :
    (specialOrthogonalSphereFiberHomeomorph n B : specialOrthogonalGroup (Fin (1 + n)) ℝ) =
      SpecialOrthogonalGroup.fromBlocksOne ℝ 1 n B := by
  rw [SpecialOrthogonalGroup.fromBlocksOne_eq_specialUnitaryGroup_fromBlocksOne]
  exact coe_specialUnitarySphereFiberHomeomorph_apply B

/-- A special orthogonal matrix fixing $`e_0` is the block matrix $`\operatorname{diag}(1, B)` of
its image $`B` in $`\operatorname{SO}(n)`. -/
@[simp]
theorem fromBlocksOne_specialOrthogonalSphereFiberHomeomorph_symm_apply
    (A : specialOrthogonalSphereMap n ⁻¹' {specialOrthogonalSphereMap n 1}) :
    SpecialOrthogonalGroup.fromBlocksOne ℝ 1 n ((specialOrthogonalSphereFiberHomeomorph n).symm A) =
      A := by
  rw [SpecialOrthogonalGroup.fromBlocksOne_eq_specialUnitaryGroup_fromBlocksOne]
  exact fromBlocksOne_specialUnitarySphereFiberHomeomorph_symm_apply A

/-- The identity of $`\operatorname{SO}(n)` corresponds to the identity of
$`\operatorname{SO}(1 + n)` in the fibre. -/
@[simp]
theorem specialOrthogonalSphereFiberHomeomorph_one :
    specialOrthogonalSphereFiberHomeomorph n 1 = ⟨1, rfl⟩ :=
  specialUnitarySphereFiberHomeomorph_one

/-! ### Local triviality -/

/-- For $`n \ge 1` and each unit vector {lean}`b`, the evaluation map
$`\operatorname{SO}(1 + n) \to S^n` has a chart with fibre $`\operatorname{SO}(n)` over the
complement of $`-b`. -/
theorem exists_trivialization_specialOrthogonalSphereMap [NeZero n]
    (b : sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1) :
    ∃ e : Bundle.Trivialization (specialOrthogonalGroup (Fin n) ℝ) (specialOrthogonalSphereMap n),
      e.baseSet = {-b}ᶜ := by
  have hn : 1 < 1 + n := Nat.lt_add_of_pos_right (Nat.pos_of_neZero n)
  let H := finiteOrthonormalFrame.specialOrthogonalStabilizer (r := 1) hn.le
  -- The sphere is the homogeneous space `SO(1 + n) ⧸ H`.
  let φ : specialOrthogonalGroup (Fin (1 + n)) ℝ ⧸ H ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1 :=
    (finiteOrthonormalFrame.specialOrthogonalQuotientHomeomorph hn).trans
      (finiteOrthonormalFrame.sphereHomeomorph ℝ (1 + n))
  have hφ (A : specialOrthogonalGroup (Fin (1 + n)) ℝ) :
      φ (QuotientGroup.mk A) = specialOrthogonalSphereMap n A := by
    rw [specialOrthogonalSphereMap, specialUnitarySphereMap_eq_sphereHomeomorph,
      specialUnitaryFrameMap_eq_smul_standard, finiteOrthonormalFrame.specialUnitary_smul_def]
    exact congrArg (finiteOrthonormalFrame.sphereHomeomorph ℝ (1 + n))
      (finiteOrthonormalFrame.specialOrthogonalQuotientHomeomorph_mk hn A)
  -- A rotation `g` taking `e₀` to `b`, followed by rotations taking `b` to nearby points.
  obtain ⟨g, hg⟩ := surjective_specialOrthogonalSphereMap (n := n) b
  let U : Set (specialOrthogonalGroup (Fin (1 + n)) ℝ ⧸ H) :=
    φ ⁻¹' {-b}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton.preimage φ.continuous
  let s : specialOrthogonalGroup (Fin (1 + n)) ℝ ⧸ H → specialOrthogonalGroup (Fin (1 + n)) ℝ :=
    fun q ↦ sphereRotation b (φ q) * g
  have hs : ContinuousOn s U :=
    ((continuousOn_sphereRotation b).comp φ.continuous.continuousOn fun _ hq ↦ hq).mul
      continuousOn_const
  have hsec : ∀ q ∈ U, (s q : specialOrthogonalGroup (Fin (1 + n)) ℝ ⧸ H) = q := by
    intro q hq
    apply φ.injective
    rw [hφ]
    apply Subtype.ext
    apply WithLp.ofLp_injective
    rw [ofLp_specialOrthogonalSphereMap_mul, hg]
    exact sphereRotation_mulVec hq
  let e := Subgroup.localSectionTrivialization H U hU s hs hsec
  let e' := (e.homeomorphComp φ).transFiberHomeomorph
    (finiteOrthonormalFrame.specialOrthogonalStabilizerHomeomorph 1 n).symm
  have hproj : φ ∘ (QuotientGroup.mk : specialOrthogonalGroup (Fin (1 + n)) ℝ → _) =
      specialOrthogonalSphereMap n := funext hφ
  rw [← hproj]
  refine ⟨e', ?_⟩
  simp only [e', Bundle.Trivialization.transFiberHomeomorph, Bundle.Trivialization.homeomorphComp,
    e, Subgroup.localSectionTrivialization_baseSet, U]
  ext y
  simp only [Set.mem_preimage, Homeomorph.apply_symm_apply]

/-- For $`n \ge 1`, the evaluation map $`\operatorname{SO}(1 + n) \to S^n`, $`A \mapsto A e_0`, is a
Serre fibration: it is locally trivial with fibre $`\operatorname{SO}(n)`. -/
theorem specialOrthogonalSphereMap_mem_serreFibrations [NeZero n] :
    TopCat.serreFibrations
      (_root_.TopCat.ofHom ⟨specialOrthogonalSphereMap n,
          continuous_specialOrthogonalSphereMap n⟩ :
        _root_.TopCat.of (specialOrthogonalGroup (Fin (1 + n)) ℝ) ⟶
          _root_.TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1)) :=
  specialUnitarySphereMap_mem_serreFibrations

end TauCeti
