/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpecialOrthogonal
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Reduction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthonormal frames adapted to a unit section

Let $`E \to B` be a vector bundle with fibre inner products and $`\sigma` a section of $`E`. For a
vector $`v_0` of the model space $`V`, an orthonormal frame $`\varphi`, a real linear isometric
equivalence from $`V` to $`E(b)`, is _adapted to $`\sigma`_ when it sends $`v_0` to $`\sigma b`. The
adapted frames form the set
{forward}`TauCeti.OrthonormalFrameBundle.sectionFrames` of $`F`, $`\sigma` and $`v_0`. An
orthogonal transformation $`g` of $`V` keeps an adapted frame adapted exactly when it fixes $`v_0`
({forward}`TauCeti.OrthonormalFrameBundle.smul_mem_sectionFrames_iff`), so the stabilizer of $`v_0`
in the orthogonal group acts on the adapted frames on the right, freely and transitively on fibres
({name}`TauCeti.OrthonormalFrameBundle.SMulMemIff`).

For $`V = \mathbb{R}^N`, a unit vector $`v_0` and a continuous section $`\sigma` of unit vectors of
a bundle of rank $`N` with continuous fibre norms, the adapted frames are locally trivial with fibre
the stabilizer $`O(N - 1)` of $`v_0`, equivariantly for its action
({forward}`TauCeti.OrthonormalFrameBundle.exists_trivialization_sectionFrames`). Over the base set
of a local Gram–Schmidt frame $`\tau`, the section read in that frame is a continuous unit vector
$`u(y) = \tau_y^{-1}(\sigma(y))`, and composing $`\tau_y` with a rotation taking $`v_0` to $`u(y)`
adapts it. The rotation $`\operatorname{sphereRotation}(v_0, u(y))` depends continuously on $`u(y)`
away from $`-v_0`; near a point where $`u = -v_0`, compose instead the rotation taking $`-v_0` to
$`u(y)` with $`-1`.

This is the reduction of the structure group used to restrict structures along a boundary: for
$`E = W \oplus \mathbb{R}` with the unit section of the trivial summand, and $`v_0` the last basis
vector of $`\mathbb{R}^N`, the adapted frames are the frames of $`W \oplus \mathbb{R}` coming from
frames of $`W`.

## Main definitions

* {forward}`TauCeti.OrthonormalFrameBundle.sectionFrames` of $`F`, $`\sigma` and $`v_0`: the
  orthonormal frames sending $`v_0` to the section $`\sigma`.
* The instance of {name}`TauCeti.OrthonormalFrameBundle.SMulMemIff` for the stabilizer of $`v_0`
  (via {name}`MulAction.stabilizer`) acting on
  {forward}`TauCeti.OrthonormalFrameBundle.sectionFrames` of $`F`, $`\sigma` and $`v_0`.

## Main results

* {forward}`TauCeti.OrthonormalFrameBundle.smul_mem_sectionFrames_iff`: an orthogonal transformation
  keeps an adapted frame adapted exactly when it fixes $`v_0`.
* {forward}`TauCeti.OrthonormalFrameBundle.exists_trivialization_sectionFrames`: for a continuous
  unit section, the adapted frames are locally trivial with fibre the stabilizer of $`v_0`.

## References

* S. Kobayashi, K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter I, §5 (reduction of the structure group).
* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Chapter II,
  §2 (restriction of Spin structures to hypersurfaces).
-/

public section

noncomputable section

open Bundle Set MulOpposite Module Metric
open scoped Topology

namespace TauCeti.OrthonormalFrameBundle

section Action

variable {B : Type*} (F : Type*) {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (σ : ∀ b, E b) (v₀ : V)

/-- The orthonormal frames adapted to the section {lean}`σ`: those sending {lean}`v₀` to the value
of {lean}`σ` at their base point. -/
def sectionFrames : Set (OrthonormalFrameBundle ℝ F E V) :=
  {p | p.frame v₀ = σ p.proj}

variable {F σ v₀}

@[simp]
theorem mem_sectionFrames_iff {p : OrthonormalFrameBundle ℝ F E V} :
    p ∈ sectionFrames F σ v₀ ↔ p.frame v₀ = σ p.proj :=
  Iff.rfl

/-- The frame {lean}`φ` over {lean}`y` is adapted to {lean}`σ` when it sends {lean}`v₀` to
{lean}`σ y`. -/
theorem mk_mem_sectionFrames_iff {y : B} {φ : V ≃ₗᵢ[ℝ] E y} :
    (⟨y, φ⟩ : OrthonormalFrameBundle ℝ F E V) ∈ sectionFrames F σ v₀ ↔ φ v₀ = σ y :=
  Iff.rfl

variable [CompleteSpace V]

/-- An orthogonal transformation keeps a frame adapted to {lean}`σ` adapted exactly when it fixes
{lean}`v₀`. -/
theorem smul_mem_sectionFrames_iff {p : OrthonormalFrameBundle ℝ F E V}
    (hp : p ∈ sectionFrames F σ v₀) {g : unitary (V →L[ℝ] V)} :
    op g • p ∈ sectionFrames F σ v₀ ↔ g ∈ MulAction.stabilizer (unitary (V →L[ℝ] V)) v₀ := by
  simp only [mem_sectionFrames_iff, frame_smul_apply, proj_smul, unop_op]
  rw [← hp, p.frame.injective.eq_iff, MulAction.mem_stabilizer_iff, Submonoid.smul_def,
    ContinuousLinearMap.smul_def]

/-- The orthogonal transformations carrying a frame adapted to {lean}`σ` to an adapted frame are
those fixing {lean}`v₀`, which therefore act on the adapted frames on the right, freely and
transitively on fibres. -/
instance : SMulMemIff (MulAction.stabilizer (unitary (V →L[ℝ] V)) v₀) (sectionFrames F σ v₀) :=
  ⟨smul_mem_sectionFrames_iff⟩

end Action

/-! ### Local triviality -/

section Trivialization

variable {N : ℕ}

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {σ : ∀ b, E b} {v₀ : EuclideanSpace ℝ (Fin N)}

/-- Over an open set on which a continuous correction {lean}`c` sends {lean}`v₀` to the section read
in the local Gram–Schmidt frame of {lean}`e`, the adapted frames are trivial. -/
private theorem exists_trivialization_of_correction (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (cF : Module.Basis (Fin N) ℝ F) {U : Set B} (hUe : U ⊆ e.baseSet) (hU : IsOpen U)
    {c : B → unitary (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))}
    (hc : ContinuousOn c U)
    (hcv : ∀ y ∈ U, (c y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) v₀ =
      (e.orthonormalFrameAt cF (EuclideanSpace.basisFun (Fin N) ℝ) y).symm (σ y))
    {x : B} (hx : x ∈ U) :
    ∃ t : Trivialization (MulAction.stabilizer
          (unitary (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))) v₀)
        (fun p : sectionFrames F σ v₀ ↦
          (p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin N))).proj),
      x ∈ t.baseSet ∧ ∀ g (p : sectionFrames F σ v₀),
        (p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin N))).proj ∈ t.baseSet →
          t (op g • p) = ((t p).1, (t p).2 * g) := by
  obtain ⟨t, ht, hteq⟩ := exists_trivialization_of_continuousOn_smul_mem
    (T := e.orthonormalFrameBundle cF (EuclideanSpace.basisFun (Fin N) ℝ))
    (H := MulAction.stabilizer _ v₀) (S := sectionFrames F σ v₀)
    (fun _ hy ↦ (e.baseSet_orthonormalFrameBundle cF
      (EuclideanSpace.basisFun (Fin N) ℝ)).symm ▸ hUe hy) (fun y hy ↦ by
      simp only [e.orthonormalFrameBundle_symm_apply' cF, op_one, one_smul, mem_sectionFrames_iff,
        frame_smul_apply, proj_smul, unop_op, hcv y hy, LinearIsometryEquiv.apply_symm_apply])
    hU hc hx
  exact ⟨t, ht ▸ hx, fun g p hp ↦
    SMulMemIff.apply_smul_eq_of_apply_mk_eq fun hgp ↦ hteq g p hgp (ht ▸ hp)⟩

/-- *The frames adapted to a continuous unit section are locally trivial.* For a bundle of rank
{lean}`N` with continuous fibre norms, a continuous section {lean}`σ` of unit vectors and a unit
vector {lean}`v₀` of $`\mathbb{R}^N`, the orthonormal frames sending {lean}`v₀` to {lean}`σ` are
locally trivial with fibre the stabilizer $`O(N - 1)` of {lean}`v₀`, by trivializations equivariant
for its right action. -/
theorem exists_trivialization_sectionFrames
    (hσ : Continuous fun y ↦ (⟨y, σ y⟩ : TotalSpace F E)) (hσ₁ : ∀ y, ‖σ y‖ = 1)
    (hv₀ : ‖v₀‖ = 1) (hF : finrank ℝ F = N) (x : B) :
    ∃ t : Trivialization (MulAction.stabilizer
          (unitary (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))) v₀)
        (fun p : sectionFrames F σ v₀ ↦
          (p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin N))).proj),
      x ∈ t.baseSet ∧ ∀ g (p : sectionFrames F σ v₀),
        (p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin N))).proj ∈ t.baseSet →
          t (op g • p) = ((t p).1, (t p).2 * g) := by
  have hN : 0 < N := by
    by_contra h0
    obtain rfl : N = 0 := by omega
    rw [Subsingleton.elim v₀ 0, norm_zero] at hv₀
    exact zero_ne_one hv₀
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (hF ▸ hN)
  let e := trivializationAt F E x
  let cF := Module.finBasisOfFinrankEq ℝ F hF
  let τ := e.orthonormalFrameAt cF (EuclideanSpace.basisFun (Fin N) ℝ)
  -- The section read in the local frame, as a point of the unit sphere.
  let u : B → sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := fun y ↦
    ⟨(τ y).symm (σ y), by rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hσ₁]⟩
  have hu : ContinuousOn u e.baseSet :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.2
      ((e.continuousOn_orthonormalFrameAt_symm cF (EuclideanSpace.basisFun (Fin N) ℝ)).comp
        hσ.continuousOn fun _ hy ↦ hy)
  let b : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := ⟨v₀, by rwa [mem_sphere_zero_iff_norm]⟩
  have hx := mem_baseSet_trivializationAt F E x
  by_cases hux : u x = -b
  · -- Near `x`, compose the rotation taking `-v₀` to `u` with `-1`.
    have hb : -b ≠ b := (ne_neg_of_mem_unit_sphere ℝ b).symm
    refine exists_trivialization_of_correction e cF (U := e.baseSet ∩ u ⁻¹' {-(-b)}ᶜ)
      inter_subset_left (hu.isOpen_inter_preimage e.open_baseSet isOpen_compl_singleton)
      (c := fun y ↦ sphereRotationUnitary (-b) (u y) * -1)
      (((continuousOn_sphereRotationUnitary (-b)).comp (hu.mono inter_subset_left)
        fun _ hy ↦ hy.2).mul continuousOn_const)
      (fun y hy ↦ ?_) ⟨hx, by simpa [hux] using hb⟩
    have := sphereRotationUnitary_apply_of_ne hy.2
    simp only [coe_neg_sphere] at this
    simpa [u, b, Unitary.coe_neg] using this
  · -- Near `x`, the rotation taking `v₀` to `u` adapts the local frame.
    refine exists_trivialization_of_correction e cF (U := e.baseSet ∩ u ⁻¹' {-b}ᶜ)
      inter_subset_left (hu.isOpen_inter_preimage e.open_baseSet isOpen_compl_singleton)
      (c := fun y ↦ sphereRotationUnitary b (u y))
      ((continuousOn_sphereRotationUnitary b).comp (hu.mono inter_subset_left) fun _ hy ↦ hy.2)
      (fun y hy ↦ ?_) ⟨hx, hux⟩
    simpa [u, b] using sphereRotationUnitary_apply_of_ne hy.2

end Trivialization

end TauCeti.OrthonormalFrameBundle
