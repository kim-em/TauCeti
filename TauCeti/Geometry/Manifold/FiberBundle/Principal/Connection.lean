/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.PartitionOfUnity
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.FundamentalVectorField
import TauCeti.Geometry.Manifold.PartitionOfUnity.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Principal connections

Let $`P` be a smooth principal $`G`-bundle over a manifold $`B`, with charted total space
{forward_lean}`TauCeti.ManifoldTotalSpace G P`, on which $`G` acts on the right,
$`x \mapsto x \cdot g`. Every element $`\xi` of the Lie algebra $`\mathfrak{g} = T_1G` generates the
fundamental vector field $`\xi^\sharp` ({name}`TauCeti.rightFundamentalVectorField`). A *connection
form* on $`P` ({forward}`TauCeti.PrincipalBundle.IsConnectionForm`) is a smooth one-form $`A` on the
total space with values in $`\mathfrak{g}` which

* reproduces the generators of the fundamental vector fields, $`A(\xi^\sharp) = \xi`, and
* is equivariant, $`R_g^* A = \operatorname{Ad}(g^{-1}) \circ A`.

This file proves that *every smooth principal bundle over a Hausdorff σ-compact finite-dimensional
base has a connection form* ({forward}`TauCeti.PrincipalBundle.exists_isConnectionForm`). Over the
base set of a trivialization $`e` of the atlas, write $`x = e^{-1}(\pi x, g_e(x))`. The fibre
coordinate $`g_e` ({name}`TauCeti.ManifoldTotalSpace.fiberCoord`) satisfies
$`g_e(x \cdot g) = g_e(x) g`, so the pullback $`g_e^* \theta` of the left Maurer–Cartan form of $`G`
({name}`TauCeti.leftMaurerCartanForm`) is a connection form over that base set: it takes the value
$`\xi` on $`\xi^\sharp`, because $`\xi^\sharp` is carried to the left-invariant vector field of
$`\xi` ({name}`TauCeti.PrincipalBundle.mfderiv_fiberCoord_rightFundamentalVectorField`), and it
transforms by $`\operatorname{Ad}(g^{-1})` because $`\theta` does under right translations
({name}`TauCeti.leftMaurerCartanForm_apply_mfderiv_mul_right`). A smooth partition of unity
$`\rho_e` on the base subordinate to the base sets glues these local forms to

$`A = \sum_e (\rho_e \circ \pi)\, g_e^* \theta`.

The weights are invariant under the action, so both laws survive the gluing: equivariance
because each term is equivariant, reproduction because the weights add up to $`1`. This holds for
any local forms glued in this way
({forward}`TauCeti.PrincipalBundle.isConnectionForm_of_apply_eq_sum_finsupport_smul`). Smoothness of
the glued form is {name}`TauCeti.isSmoothForm_sum_finsupport_smul_mpullback`.

A connection form splits every tangent vector $`v` of the total space into the vertical vector
$`A(v)^\sharp` and the horizontal vector $`v - A(v)^\sharp`, on which $`A` vanishes
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.apply_sub_rightFundamentalVectorField_eq_zero`),
and the only vertical vector on which $`A` vanishes is zero
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.apply_rightFundamentalVectorField_eq_zero_iff`).
Two connection forms agree on vertical vectors
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.sub_apply_rightFundamentalVectorField_eq_zero`),
and their affine combinations are connection forms
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.smul_add_smul`).

The Lie algebra {name}`GroupLieAlgebra` of $`IG` and $`G` is the model space $`EG` of $`G`, which
carries the norm, so connection forms take values in $`EG`, as the Maurer–Cartan form does.

## Main definitions

* {forward}`TauCeti.PrincipalBundle.IsConnectionForm` $`A`: the one-form $`A` is a connection form.

## Main results

* {forward}`TauCeti.PrincipalBundle.exists_isConnectionForm`: existence of connection forms.
* {forward}`TauCeti.PrincipalBundle.isConnectionForm_of_apply_eq_sum_finsupport_smul`: local forms
  which reproduce generators and are equivariant, glued by a partition of unity on the base, give a
  connection form.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_op_smul`: equivariance as the
  pullback identity $`R_g^* A = \operatorname{Ad}(g^{-1}) \circ A`.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.apply_sub_rightFundamentalVectorField_eq_zero`:
  the horizontal part $`v - A(v)^\sharp` of a tangent vector.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.smul_add_smul`: affine combinations of
  connection forms.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, §1 (connection forms) and Theorem II.2.1 (existence of connections).
* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer, 1993,
  §11.1 and Lemma 11.3 (principal connections and their existence).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj proj_homeomorph proj_smul)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-- A *connection form* on a smooth principal bundle, or more generally on a smooth fibre bundle
with model fibre {lean}`G` whose fibres carry right actions of {lean}`G`: a smooth one-form
{lean}`A` on the total space, with values in the Lie algebra {lean}`GroupLieAlgebra IG G` (the model
space {lean}`EG`), which takes the value $`\xi` on the fundamental vector field $`\xi^\sharp` of
every $`\xi`, and which is equivariant,
$`A_{x \cdot g}(d(R_g)_x v) = \operatorname{Ad}(g^{-1})(A_x v)`, that is
$`R_g^* A = \operatorname{Ad}(g^{-1}) \circ A`. -/
structure IsConnectionForm (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) : Prop where
  /-- A connection form takes the value {lean}`ξ` on the fundamental vector field of {lean}`ξ`. -/
  apply_rightFundamentalVectorField (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    A.val x ![rightFundamentalVectorField (IB.prod IG) ξ x] = ξ
  /-- A connection form is equivariant: right translation by {lean}`g` transforms it by
  $`\operatorname{Ad}(g^{-1})`.
-/
  apply_mfderiv_op_smul (g : G) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    A.val (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (A.val x ![v])

namespace IsConnectionForm

variable {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- A connection form vanishes on the fundamental vector field of {lean}`ξ` only for $`\xi = 0`. -/
theorem apply_rightFundamentalVectorField_eq_zero_iff (hA : IsConnectionForm A)
    (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    A.val x ![rightFundamentalVectorField (IB.prod IG) ξ x] = 0 ↔ ξ = 0 := by
  rw [hA.apply_rightFundamentalVectorField]
  -- The two zeros are those of the model space and of the Lie algebra, which is that space.
  exact Iff.rfl

/-- *The horizontal part of a tangent vector.* Subtracting from {lean}`v` the fundamental vector
field of $`A(v)`, its vertical part, leaves a horizontal vector, one on which the connection form
vanishes. -/
theorem apply_sub_rightFundamentalVectorField_eq_zero (hA : IsConnectionForm A)
    (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    A.val x ![v - rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) (A.val x ![v]) x] =
      0 := by
  rw [ContinuousAlternatingMap.map_vecCons_sub, sub_eq_zero]
  exact (hA.apply_rightFundamentalVectorField x _).symm

/-- Two connection forms agree on vertical vectors: their difference vanishes on every fundamental
vector field. -/
theorem sub_apply_rightFundamentalVectorField_eq_zero (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    (A - A').val x ![rightFundamentalVectorField (IB.prod IG) ξ x] = 0 := by
  rw [Submodule.coe_sub, Pi.sub_apply, _root_.sub_apply,
    hA.apply_rightFundamentalVectorField, hA'.apply_rightFundamentalVectorField]
  exact sub_self _

/-- *Equivariance of a connection form as a pullback identity*: right translation by {lean}`g` pulls
a connection form back to its image under $`\operatorname{Ad}(g^{-1})`,
$`R_g^* A = \operatorname{Ad}(g^{-1}) \circ A`. -/
theorem mpullback_op_smul [PrincipalBundle G P] (hA : IsConnectionForm A) (g : G) :
    SmoothForm.mpullback (fun x : ManifoldTotalSpace G P ↦ op g • x) (contMDiff_const_smul (op g))
        A =
      SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹) A := by
  refine SmoothBundleForm.ext_eval₁ fun x w ↦ ?_
  rw [SmoothForm.mpullback_apply_one, hA.apply_mfderiv_op_smul,
    SmoothForm.coe_mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹)]
  exact (RoughForm.mapCoeff_apply (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹)
    A.val x ![w]).symm

/-- *Affine combinations of connection forms.* A combination $`c \cdot A + c' \cdot A'` of
connection forms with $`c + c' = 1` is a connection form. -/
theorem smul_add_smul (hA : IsConnectionForm A) (hA' : IsConnectionForm A') {c c' : ℝ}
    (hc : c + c' = 1) : IsConnectionForm (c • A + c' • A') where
  apply_rightFundamentalVectorField x ξ := by
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
      _root_.add_apply, _root_.smul_apply,
      hA.apply_rightFundamentalVectorField, hA'.apply_rightFundamentalVectorField]
    -- The value `ξ` is read in the model space, where the weights add up to `1`.
    have key (y : EG) : c • y + c' • y = y := by rw [← add_smul, hc, one_smul]
    exact key ξ
  apply_mfderiv_op_smul g x v := by
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
      _root_.add_apply, _root_.smul_apply,
      hA.apply_mfderiv_op_smul, hA'.apply_mfderiv_op_smul]
    -- The adjoint action is read as a linear map of the model space.
    have key (L : EG →L[ℝ] EG) (y y' : EG) : c • L y + c' • L y' = L (c • y + c' • y') := by
      rw [map_add, map_smul, map_smul]
    exact key (Lie.adjointContinuousLinearMap (I := IG) g⁻¹) _ _

end IsConnectionForm

/-! ### Existence -/

variable [PrincipalBundle G P]

omit [PrincipalBundle G P] in
/-- *Gluing connection forms with a partition of unity.* Let {lean}`ρ` be a smooth partition of
unity on the base and $`\psi k` one-forms on the total space which reproduce the generators of
fundamental vector fields and are equivariant over the support of $`\rho k`. A form {lean}`A` given
at each point by the weighted sum $`\sum_k \rho_k(\pi(x)) \bullet \psi(k)(x)` is a connection form:
the weights are invariant under the action, so equivariance survives, and they add up to $`1`, so
reproduction does.
-/
theorem isConnectionForm_of_apply_eq_sum_finsupport_smul {ι : Type*}
    {ρ : SmoothPartitionOfUnity ι IB B univ}
    {ψ : ι → RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : ∀ x, A.val x = ∑ k ∈ ρ.finsupport (proj G P x), ρ k (proj G P x) • ψ k x)
    (hrep : ∀ k x, proj G P x ∈ tsupport (ρ k) →
      ∀ ξ : GroupLieAlgebra IG G, ψ k x ![rightFundamentalVectorField (IB.prod IG) ξ x] = ξ)
    (heqv : ∀ k x, proj G P x ∈ tsupport (ρ k) →
      ∀ (g : G) (v : TangentSpace (IB.prod IG) x),
        ψ k (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
          Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (ψ k x ![v])) :
    IsConnectionForm A := by
  -- The indices whose weight does not vanish at a point have that point in their support, as `ρ`
  -- is subordinate to its own supports.
  have hmem {x : ManifoldTotalSpace G P} {k : ι} (hk : k ∈ ρ.finsupport (proj G P x)) :
      proj G P x ∈ tsupport (ρ k) :=
    SmoothPartitionOfUnity.IsSubordinate.mem_of_mem_finsupport (U := fun k ↦ tsupport (ρ k))
      (fun _ ↦ subset_rfl) hk
  refine ⟨fun x ξ ↦ ?_, fun g x v ↦ ?_⟩
  · rw [hA, _root_.sum_apply]
    simp only [_root_.smul_apply]
    exact ρ.sum_finsupport_smul_eq_of_forall_eq (mem_univ _) fun k hk ↦ hrep k x (hmem hk) ξ
  · rw [hA, hA, proj_smul, _root_.sum_apply,
      _root_.sum_apply]
    -- The adjoint action is read as a linear map of the model space, where the sum lives.
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
      (map_sum (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG) _ _).symm
    rw [_root_.smul_apply, _root_.smul_apply,
      heqv k x (hmem hk)]
    exact ((Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG).map_smul _ _).symm

open TauCeti.ManifoldTotalSpace (fiberCoord contMDiffAt_fiberCoord) in
/-- *Existence of connection forms.* A smooth principal bundle over a Hausdorff σ-compact
finite-dimensional manifold has a connection form. -/
theorem exists_isConnectionForm [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] :
    ∃ A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1, IsConnectionForm A := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IB isClosed_univ
    (fun b ↦ (trivializationAt G P b).baseSet) (fun b ↦ (trivializationAt G P b).open_baseSet)
    fun b _ ↦ mem_iUnion.2 ⟨b, mem_baseSet_trivializationAt G P b⟩
  have hsmooth := isSmoothForm_sum_finsupport_smul_mpullback (F := EG) hρ
    (fun b ↦ (trivializationAt G P b).open_baseSet) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
    (g := fiberCoord G P) (fun _ _ hx ↦ contMDiffAt_fiberCoord hx) (leftMaurerCartanForm IG G)
  refine ⟨⟨_, hsmooth.mem_smoothBundleForms⟩,
    isConnectionForm_of_apply_eq_sum_finsupport_smul (fun _ ↦ rfl) (fun b x hx ξ ↦ ?_)
      fun b x hx g v ↦ ?_⟩
  · rw [mpullback_apply_one, mfderiv_fiberCoord_rightFundamentalVectorField (hρ b hx),
      leftMaurerCartanForm_apply_mulInvariantVectorField]
  · rw [mpullback_apply_one, mpullback_apply_one, mfderiv_fiberCoord_mfderiv_op_smul (hρ b hx),
      fiberCoord_op_smul (hρ b hx), leftMaurerCartanForm_apply_mfderiv_mul_right]

end TauCeti.PrincipalBundle
