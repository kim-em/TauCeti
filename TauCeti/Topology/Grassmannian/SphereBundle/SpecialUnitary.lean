/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.StiefelFibration.SpecialUnitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The sphere bundle $`\operatorname{SU}(n) \to \operatorname{SU}(1 + n) \to S^{2n+1}`

For $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` (any {forward_lean}`RCLike 𝕜`), evaluating a special
unitary matrix on the first coordinate vector $`e_0` gives the map
$`\operatorname{SU}(1 + n) \to S`, $`A \mapsto A e_0` ({forward}`TauCeti.specialUnitarySphereMap`),
to the unit sphere $`S` of {forward_lean}`EuclideanSpace 𝕜 (Fin (1 + n))`. Over $`\mathbb{C}` this
sphere is $`S^{2n+1}`. The fibre of the map over $`e_0` is the block subgroup
$`\operatorname{diag}(1, \operatorname{SU}(n))`, the image of
{name}`Matrix.specialUnitaryGroup.fromBlocksOne` at $`\mathbb{k}`, $`1` and $`n`. For $`n \ge 1`
the map is surjective and a locally trivial bundle with fibre $`\operatorname{SU}(n)`, and hence a
Serre fibration. Its nonempty fibres
(the fibre through each point of $`\operatorname{SU}(1 + n)`) are path connected whenever
$`\operatorname{SU}(n)` is, as over $`\mathbb{C}` and over $`\mathbb{R}`. For $`n = 2` and
$`\mathbb{k} = \mathbb{C}` this is the bundle
$`\operatorname{SU}(2) \to \operatorname{SU}(3) \to S^5`, with the block inclusion
$`B \mapsto \operatorname{diag}(1, B)` and the projection to the first column. Over $`\mathbb{R}` it
is the bundle $`\operatorname{SO}(n) \to \operatorname{SO}(1 + n) \to S^n` of
{module -checked}`TauCeti.Topology.Grassmannian.SphereBundle.Basic`.

A unit vector is an orthonormal one-frame ({name}`TauCeti.finiteOrthonormalFrame.sphereHomeomorph`),
and under this identification $`A \mapsto A e_0` is the special unitary Stiefel map
{name}`TauCeti.specialUnitaryFrameMap` applied to $`1` and $`n`. So every statement is read off from
{module}`TauCeti.Topology.Grassmannian.StiefelFibration.SpecialUnitary`, whose charts transfer to
the sphere along the homeomorphism ({name}`Bundle.Trivialization.homeomorphComp`). For $`n = 0` the
map is not surjective: $`\operatorname{SU}(1)` is trivial, while the unit sphere of $`\mathbb{k}` is
not a point.

## Main definitions

* {forward}`TauCeti.specialUnitarySphereMap`: the evaluation map $`\operatorname{SU}(1 + n) \to S`,
  $`A \mapsto A e_0`.
* {forward}`TauCeti.specialUnitarySphereFiberHomeomorph`: $`\operatorname{SU}(n)` is homeomorphic to
  the fibre of $`A \mapsto A e_0` over $`e_0`, through $`B \mapsto \operatorname{diag}(1, B)`.

## Main results

* {forward}`TauCeti.specialUnitarySphereMap_eq_specialUnitarySphereMap_iff`: the fibres are the left
  cosets of the stabilizer of $`e_0`.
* {forward}`TauCeti.specialUnitarySphereMap_eq_specialUnitarySphereMap_one_iff`: the fibre over
  $`e_0` is the image of $`\operatorname{SU}(n)`.
* {forward}`TauCeti.exists_trivialization_specialUnitarySphereMap`: a chart with fibre
  $`\operatorname{SU}(n)` around each point of the sphere.
* {forward}`TauCeti.specialUnitarySphereMap_mem_serreFibrations`: $`\operatorname{SU}(1 + n) \to S`
  is a Serre fibration.
* {forward}`TauCeti.isPathConnected_specialUnitarySphereMap_preimage_singleton`: the fibre through
  each point of $`\operatorname{SU}(1 + n)` is path connected whenever $`\operatorname{SU}(n)` is.
* {forward}`TauCeti.isPathConnected_specialUnitarySphereMap_preimage_singleton'`: for $`n \ge 1`,
  the fibre over each point of the sphere is path connected whenever $`\operatorname{SU}(n)` is.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, §4.2 (the fibre bundles
  $`\operatorname{SU}(n) \to \operatorname{SU}(n + 1) \to S^{2n+1}`).
* N. Steenrod, _The Topology of Fibre Bundles_, Princeton University Press, 1951, §7.
-/

public section

open Matrix Metric Set Topology

noncomputable section

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### The evaluation map $`\operatorname{SU}(1 + n) \to S^{2n+1}` -/

variable (n : ℕ)

/-- The evaluation map $`\operatorname{SU}(1 + n) \to S`, $`A \mapsto A e_0`, on the first
coordinate vector $`e_0`, to the unit sphere $`S` of {lean}`EuclideanSpace 𝕜 (Fin (1 + n))`. -/
def specialUnitarySphereMap (A : specialUnitaryGroup (Fin (1 + n)) 𝕜) :
    sphere (0 : EuclideanSpace 𝕜 (Fin (1 + n))) 1 :=
  finiteOrthonormalFrame.sphereHomeomorph 𝕜 (1 + n) (specialUnitaryFrameMap 1 n A)

variable {n}

/-- The evaluation map is the frame map $`\operatorname{SU}(1 + n) \to V_1(\mathbb{k}^{1 + n})`
followed by the identification of orthonormal one-frames with unit vectors. -/
theorem specialUnitarySphereMap_eq_sphereHomeomorph (A : specialUnitaryGroup (Fin (1 + n)) 𝕜) :
    specialUnitarySphereMap n A =
      finiteOrthonormalFrame.sphereHomeomorph 𝕜 (1 + n) (specialUnitaryFrameMap 1 n A) :=
  (rfl)

/-- In coordinates, {lean}`specialUnitarySphereMap n A` is the first column $`A e_0` of {lean}`A`.
-/
@[simp]
theorem coe_specialUnitarySphereMap (A : specialUnitaryGroup (Fin (1 + n)) 𝕜) :
    (specialUnitarySphereMap n A : EuclideanSpace 𝕜 (Fin (1 + n))) =
      WithLp.toLp 2 ((A : Matrix (Fin (1 + n)) (Fin (1 + n)) 𝕜).col 0) := by
  -- `Fin.castAdd n (0 : Fin 1)` is not syntactically `0 : Fin (1 + n)`, and `Fin.castLE_zero`
  -- needs the target written as `Fin (m + 1)`, so the cast of `0` is normalized by hand.
  simp [specialUnitarySphereMap, show Fin.castAdd n (0 : Fin 1) = 0 from Fin.ext (by simp)]

variable (𝕜 n) in
/-- The evaluation map $`\operatorname{SU}(1 + n) \to S` is continuous. -/
theorem continuous_specialUnitarySphereMap :
    Continuous (specialUnitarySphereMap (𝕜 := 𝕜) n) :=
  (finiteOrthonormalFrame.sphereHomeomorph 𝕜 (1 + n)).continuous.comp
    (continuous_specialUnitaryFrameMap 𝕜 1 n)

/-- The evaluation map is equivariant: $`(A B) e_0 = A (B e_0)`. -/
theorem ofLp_specialUnitarySphereMap_mul (A B : specialUnitaryGroup (Fin (1 + n)) 𝕜) :
    WithLp.ofLp (specialUnitarySphereMap n (A * B) : EuclideanSpace 𝕜 (Fin (1 + n))) =
      (A : Matrix (Fin (1 + n)) (Fin (1 + n)) 𝕜) *ᵥ
        WithLp.ofLp (specialUnitarySphereMap n B : EuclideanSpace 𝕜 (Fin (1 + n))) := by
  rw [coe_specialUnitarySphereMap, coe_specialUnitarySphereMap, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, ← mulVec_single_one, ← mulVec_single_one, Submonoid.coe_mul,
    mulVec_mulVec]

/-- The fibres of $`A \mapsto A e_0` are the left cosets of the stabilizer of $`e_0`. -/
theorem specialUnitarySphereMap_eq_specialUnitarySphereMap_iff
    {A B : specialUnitaryGroup (Fin (1 + n)) 𝕜} :
    specialUnitarySphereMap n A = specialUnitarySphereMap n B ↔
      A⁻¹ * B ∈ finiteOrthonormalFrame.specialUnitaryStabilizer 𝕜 (Nat.le_add_right 1 n) := by
  rw [specialUnitarySphereMap, specialUnitarySphereMap,
    (finiteOrthonormalFrame.sphereHomeomorph 𝕜 (1 + n)).injective.eq_iff,
    specialUnitaryFrameMap_eq_specialUnitaryFrameMap_iff]

/-- The fibre of $`A \mapsto A e_0` over $`e_0` is the block subgroup
$`\operatorname{diag}(1, \operatorname{SU}(n))`. -/
theorem specialUnitarySphereMap_eq_specialUnitarySphereMap_one_iff
    {A : specialUnitaryGroup (Fin (1 + n)) 𝕜} :
    specialUnitarySphereMap n A = specialUnitarySphereMap n 1 ↔
      A ∈ (specialUnitaryGroup.fromBlocksOne 𝕜 1 n).range := by
  rw [specialUnitarySphereMap, specialUnitarySphereMap,
    (finiteOrthonormalFrame.sphereHomeomorph 𝕜 (1 + n)).injective.eq_iff,
    specialUnitaryFrameMap_eq_specialUnitaryFrameMap_one_iff]

/-- For $`n \ge 1`, every unit vector of $`\mathbb{k}^{1 + n}` is $`A e_0` for some
$`A \in \operatorname{SU}(1 + n)`. -/
theorem surjective_specialUnitarySphereMap [NeZero n] :
    Function.Surjective (specialUnitarySphereMap (𝕜 := 𝕜) n) :=
  (finiteOrthonormalFrame.sphereHomeomorph 𝕜 (1 + n)).surjective.comp
    surjective_specialUnitaryFrameMap

/-! ### The fibre over $`e_0` -/

variable (𝕜 n) in
/-- The fibre of $`A \mapsto A e_0` over $`e_0` is $`\operatorname{SU}(n)`: the block embedding
$`B \mapsto \operatorname{diag}(1, B)` is a homeomorphism of $`\operatorname{SU}(n)` onto the
special unitary matrices fixing $`e_0`. -/
def specialUnitarySphereFiberHomeomorph :
    specialUnitaryGroup (Fin n) 𝕜 ≃ₜ
      specialUnitarySphereMap (𝕜 := 𝕜) n ⁻¹' {specialUnitarySphereMap n 1} :=
  (finiteOrthonormalFrame.specialUnitaryStabilizerHomeomorph 𝕜 1 n).trans
    (Homeomorph.setCongr <| by
      ext A
      rw [← finiteOrthonormalFrame.range_fromBlocksOne_eq_specialUnitaryStabilizer,
        SetLike.mem_coe, mem_preimage, mem_singleton_iff,
        specialUnitarySphereMap_eq_specialUnitarySphereMap_one_iff])

@[simp]
theorem coe_specialUnitarySphereFiberHomeomorph_apply (B : specialUnitaryGroup (Fin n) 𝕜) :
    (specialUnitarySphereFiberHomeomorph 𝕜 n B : specialUnitaryGroup (Fin (1 + n)) 𝕜) =
      specialUnitaryGroup.fromBlocksOne 𝕜 1 n B :=
  finiteOrthonormalFrame.coe_specialUnitaryStabilizerHomeomorph_apply n B

/-- A special unitary matrix fixing $`e_0` is the block matrix $`\operatorname{diag}(1, B)` of its
image $`B` in $`\operatorname{SU}(n)`. -/
@[simp]
theorem fromBlocksOne_specialUnitarySphereFiberHomeomorph_symm_apply
    (A : specialUnitarySphereMap (𝕜 := 𝕜) n ⁻¹' {specialUnitarySphereMap n 1}) :
    specialUnitaryGroup.fromBlocksOne 𝕜 1 n ((specialUnitarySphereFiberHomeomorph 𝕜 n).symm A) =
      A := by
  rw [← coe_specialUnitarySphereFiberHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- The identity of $`\operatorname{SU}(n)` corresponds to the identity of
$`\operatorname{SU}(1 + n)` in the fibre. -/
@[simp]
theorem specialUnitarySphereFiberHomeomorph_one :
    specialUnitarySphereFiberHomeomorph 𝕜 n 1 = ⟨1, rfl⟩ :=
  Subtype.ext (by simp)

/-- Every nonempty fibre of $`A \mapsto A e_0` is path connected whenever $`\operatorname{SU}(n)`
is, for instance over $`\mathbb{C}`: the fibre through {lean}`A` is the left translate by {lean}`A`
of the fibre over $`e_0`, which is a copy of $`\operatorname{SU}(n)`. -/
theorem isPathConnected_specialUnitarySphereMap_preimage_singleton
    [PathConnectedSpace (specialUnitaryGroup (Fin n) 𝕜)]
    (A : specialUnitaryGroup (Fin (1 + n)) 𝕜) :
    IsPathConnected (specialUnitarySphereMap n ⁻¹' {specialUnitarySphereMap n A}) := by
  have h₁ : IsPathConnected (specialUnitarySphereMap (𝕜 := 𝕜) n ⁻¹'
      {specialUnitarySphereMap n 1}) :=
    isPathConnected_iff_pathConnectedSpace.2 <|
      (specialUnitarySphereFiberHomeomorph 𝕜 n).surjective.pathConnectedSpace
        (specialUnitarySphereFiberHomeomorph 𝕜 n).continuous
  convert h₁.image (continuous_const_mul A) using 1
  ext B
  simp only [mem_preimage, mem_singleton_iff, mem_image]
  constructor
  · intro hB
    refine ⟨A⁻¹ * B, ?_, mul_inv_cancel_left A B⟩
    rw [eq_comm, specialUnitarySphereMap_eq_specialUnitarySphereMap_iff, inv_one, one_mul]
    exact specialUnitarySphereMap_eq_specialUnitarySphereMap_iff.1 hB.symm
  · rintro ⟨C, hC, rfl⟩
    rw [eq_comm, specialUnitarySphereMap_eq_specialUnitarySphereMap_iff, inv_mul_cancel_left]
    simpa using specialUnitarySphereMap_eq_specialUnitarySphereMap_iff.1 hC.symm

/-- For $`n \ge 1`, the fibre of $`A \mapsto A e_0` over every unit vector {lean}`p` is path
connected whenever $`\operatorname{SU}(n)` is, for instance over $`\mathbb{C}`: it is the fibre
through any preimage of {lean}`p`. -/
theorem isPathConnected_specialUnitarySphereMap_preimage_singleton' [NeZero n]
    [PathConnectedSpace (specialUnitaryGroup (Fin n) 𝕜)]
    (p : sphere (0 : EuclideanSpace 𝕜 (Fin (1 + n))) 1) :
    IsPathConnected (specialUnitarySphereMap n ⁻¹' {p}) := by
  obtain ⟨A, rfl⟩ := surjective_specialUnitarySphereMap (𝕜 := 𝕜) p
  exact isPathConnected_specialUnitarySphereMap_preimage_singleton A

/-! ### Local triviality -/

/-- For $`n \ge 1`, the evaluation map $`\operatorname{SU}(1 + n) \to S` has a chart with fibre
$`\operatorname{SU}(n)` around each point of the sphere. -/
theorem exists_trivialization_specialUnitarySphereMap [NeZero n]
    (b : sphere (0 : EuclideanSpace 𝕜 (Fin (1 + n))) 1) :
    ∃ e : Bundle.Trivialization (specialUnitaryGroup (Fin n) 𝕜) (specialUnitarySphereMap n),
      b ∈ e.baseSet := by
  obtain ⟨e, he⟩ := exists_trivialization_specialUnitaryFrameMap
    ((finiteOrthonormalFrame.sphereHomeomorph 𝕜 (1 + n)).symm b)
  exact ⟨e.homeomorphComp (finiteOrthonormalFrame.sphereHomeomorph 𝕜 (1 + n)), he⟩

/-- For $`n \ge 1`, the evaluation map $`\operatorname{SU}(1 + n) \to S`, $`A \mapsto A e_0`, is a
Serre fibration: it is locally trivial with fibre $`\operatorname{SU}(n)`. For $`n = 2` and
$`\mathbb{k} = \mathbb{C}` this is $`\operatorname{SU}(2) \to \operatorname{SU}(3) \to S^5`. -/
theorem specialUnitarySphereMap_mem_serreFibrations [NeZero n] :
    TopCat.serreFibrations
      (_root_.TopCat.ofHom ⟨specialUnitarySphereMap n, continuous_specialUnitarySphereMap 𝕜 n⟩ :
        _root_.TopCat.of (specialUnitaryGroup (Fin (1 + n)) 𝕜) ⟶
          _root_.TopCat.of (sphere (0 : EuclideanSpace 𝕜 (Fin (1 + n))) 1)) :=
  TopCat.mem_serreFibrations_of_exists_trivialization
    (F := specialUnitaryGroup (Fin n) 𝕜) exists_trivialization_specialUnitarySphereMap

end TauCeti
