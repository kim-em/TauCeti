/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction
public import TauCeti.Geometry.Toric.Delzant.Quotient.Symplectic
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# The Delzant quotient is a Hamiltonian torus manifold

Let $`i : N \to V` (an additive group homomorphism) be an integral lattice and $`(u, c)` the facet
presentation of a Delzant polytope $`\Delta`, with Delzant quotient $`M_{\Delta} = Z / N_{\Delta}`
({name}`TauCeti.Toric.DelzantQuotient` applied to $`i`, $`u`, $`c`), its smooth structure, its
symplectic form $`\omega_{\Delta}` ({name}`TauCeti.Toric.IsDelzant.delzantQuotientSymplecticForm`)
and its reduced moment map $`\mu_{\Delta} : M_{\Delta} \to V^*`
({name}`TauCeti.Toric.DelzantQuotient.reducedMomentMap`). The torus
$`T = (\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` acts on $`M_{\Delta}` through the residual torus
$`T / N_{\Delta}`. This file shows that this action is a Hamiltonian torus action with moment map
$`\beta_{\mathbb{R}}^* \mu_{\Delta}`, where $`\beta_{\mathbb{R}} : \mathbb{R}^{\iota} \to V`,
$`t \mapsto \Sigma_j t_j i(u_j)`, is the derivative of $`T \to V / 2\pi i(N)`
({forward}`TauCeti.Toric.IsDelzant.hamiltonianTorusData_delzantQuotientSymplecticForm`):

* *Smoothness.* The torus acts smoothly on the level $`Z`, by restricting the rotations
  $`z_j \mapsto \exp(-i \theta_j) z_j` of $`\mathbb{C}^{\iota}`
  ({name}`TauCeti.Toric.IsDelzant.contMDiffVAdd_delzantLevel`), and hence on $`M_{\Delta}`
  ({name}`TauCeti.Toric.IsDelzant.contMDiffVAdd_delzantQuotient`), since the projection
  $`\pi : Z \to M_{\Delta}` is a surjective submersion intertwining the two actions.
* *Symplectomorphisms.* Every $`\theta \in T` preserves $`\omega_{\Delta}`
  ({forward}`TauCeti.Toric.IsDelzant.mpullback_vadd_delzantQuotientSymplecticForm`). The rotation by
  $`\theta` preserves the standard form $`\omega` of $`\mathbb{C}^{\iota}`, hence its restriction
  $`i^* \omega` to $`Z` ({name}`TauCeti.Toric.IsDelzant.mpullback_vadd_mpullback_coe_delzantLevel`),
  and $`\omega_{\Delta}` is the unique form pulling back to $`i^* \omega` along $`\pi`.
* *The moment map.* Write $`\xi_M` for the fundamental vector field of
  $`\xi \in \mathbb{R}^{\iota}`, the Lie algebra of $`T`. It is the image under $`d\pi` of the
  generator of the rotations on $`Z`, which $`\mathbb{C}^{\iota}` sees as the Hamiltonian vector
  field of $`\langle\mu, \xi\rangle`, for the moment map
  $`\langle\mu(z), \xi\rangle = \Sigma_j \xi_j (\tfrac{1}{2} |z_j|^2 + c_j)` of the torus on
  $`\mathbb{C}^{\iota}` ({name}`TauCeti.Toric.hamiltonianVectorField_delzantMomentMap`). Since
  $`\pi^* \omega_{\Delta} = i^* \omega` and $`\mu(z) = \beta_{\mathbb{R}}^* \mu_{\Delta} [z]` on
  $`Z` ({name}`TauCeti.Toric.DelzantQuotient.delzantMomentMap_eq_comp_reducedMomentMap`), this gives
  $`\omega_{\Delta}(\xi_M, d\pi(w)) = d\langle\mu_{\Delta}, \beta_{\mathbb{R}} \xi\rangle(d\pi(w))`
  for every tangent vector $`w` of $`Z`
  ({name}`TauCeti.SmoothTwoForm.eval₂_mfderiv_eq_mvfderiv_of_mpullback_eq`), and these $`d\pi(w)`
  exhaust the tangent spaces of $`M_{\Delta}`
  ({forward}`TauCeti.Toric.IsDelzant.isMomentMap_delzantQuotientSymplecticForm`).
* *Invariance.* $`\mu_{\Delta}` is invariant under the torus, which acts through the residual torus
  ({name}`TauCeti.Toric.DelzantQuotient.reducedMomentMap_vadd'`).

The torus $`T` is taken in its multiplicative copy, the convention of Lie group actions. Its action
on $`M_{\Delta}` factors through the residual torus $`T / N_{\Delta}`, which for a Delzant polytope
is the torus $`V / 2\pi i(N)` and acts effectively
({name}`TauCeti.Toric.IsDelzant.faithfulVAdd_delzantQuotient`); the image of $`\mu_{\Delta}` is
$`\Delta` ({name}`TauCeti.Toric.DelzantQuotient.range_reducedMomentMap`).

## Main results

* {forward}`TauCeti.Toric.IsDelzant.mpullback_vadd_delzantQuotientSymplecticForm`: the torus
  preserves $`\omega_{\Delta}`.
* {forward}`TauCeti.Toric.IsDelzant.isMomentMap_delzantQuotientSymplecticForm`:
  $`\beta_{\mathbb{R}}^* \mu_{\Delta}` is a moment map of its fundamental vector fields.
* {forward}`TauCeti.Toric.IsDelzant.hamiltonianTorusData_delzantQuotientSymplecticForm`: the action
  of $`T` on $`(M_{\Delta}, \omega_{\Delta})` is a Hamiltonian torus action with moment map
  $`\beta_{\mathbb{R}}^* \mu_{\Delta}`.

## References

* T. Delzant, _Hamiltoniens périodiques et images convexes de l'application moment_,
  Bull. Soc. Math. France 116 (1988), 315–339.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 23 and 29.
-/

public section

noncomputable section

open Module Set Real
open scoped Manifold ContDiff

namespace TauCeti.Toric

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {i : N →+ V} {u : ι → N} {c : ι → ℝ}

namespace IsDelzant

variable (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
include hΔ hi

/-! ### The torus acts by symplectomorphisms -/

/-- *The torus acts on the Delzant quotient by symplectomorphisms*: every element of the torus
preserves the symplectic form $`\omega_{\Delta}` of the Delzant quotient. Since $`\omega_{\Delta}`
is the unique form pulling back along the projection $`\pi : Z \to M_{\Delta}` to the restriction
$`i^* \omega` of the standard form, this follows from the invariance of $`i^* \omega`, as $`\pi`
intertwines the actions. -/
theorem mpullback_vadd_delzantQuotientSymplecticForm (θ : ι → AddCircle (2 * π)) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    haveI := hΔ.contMDiffVAdd_delzantQuotient hi
    SmoothForm.mpullback (fun q : DelzantQuotient i u c ↦ θ +ᵥ q)
        (ContMDiffVAdd.contMDiff_const_vadd (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) θ)
        (hΔ.delzantQuotientSymplecticForm hi) =
      hΔ.delzantQuotientSymplecticForm hi := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.isManifold_delzantQuotient hi
  have := hΔ.contMDiffVAdd_delzantLevel hi
  have := hΔ.contMDiffVAdd_delzantQuotient hi
  refine (hΔ.eq_delzantQuotientSymplecticForm_iff hi).2 ?_
  rw [SmoothForm.mpullback_mpullback_of_comp_eq _ _
    (ContMDiffVAdd.contMDiff_const_vadd (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) θ)
    (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff
    (funext fun z ↦ DelzantQuotient.vadd_mk θ z),
    hΔ.mpullback_delzantQuotientMk_delzantQuotientSymplecticForm hi,
    hΔ.mpullback_vadd_mpullback_coe_delzantLevel hi θ]

/-! ### The moment map

The Lie algebra of the torus is its tangent space $`\mathbb{R}^{\iota}` at the identity, so its
elements are read as angle velocities $`\xi : \iota \to \mathbb{R}`. -/

/-- *The fundamental vector fields on the level are rotation generators.* For the torus acting on
the level, the inclusion into $`\mathbb{C}^{\iota}` sends the fundamental vector field $`\xi_Z(z)`
of $`\xi \in \mathbb{R}^{\iota}` to the generator {lean}`weightGenerator (-ξ) z` of the rotations,
which is the Hamiltonian vector field of $`\langle\mu, \xi\rangle`
({name}`TauCeti.Toric.hamiltonianVectorField_delzantMomentMap`). -/
theorem mvfderiv_coe_fundamentalVectorField_delzantLevel (z : delzantLevel i u c) (ξ : ι → ℝ) :
    letI := hΔ.delzantLevelChartedSpace hi
    haveI := hΔ.contMDiffVAdd_delzantLevel hi
    mvfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
        ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) z
        (fundamentalVectorField 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
          (G := Multiplicative (ι → AddCircle (2 * π))) ξ z) =
      weightGenerator (-ξ) z := by
  let _ := hΔ.delzantLevelChartedSpace hi
  have := hΔ.contMDiffVAdd_delzantLevel hi
  have hcoe := (hΔ.contMDiff_coe_delzantLevel hi (m := ∞)).mdifferentiableAt (x := z) (by simp)
  have horbit : MDifferentiableAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
      (fun g : Multiplicative (ι → AddCircle (2 * π)) ↦ g • z) 1 :=
    ((contMDiff_id.smul contMDiff_const : ContMDiff _ _ ∞ _) 1).mdifferentiableAt (by simp)
  have hrot : MDifferentiableAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      (fun θ : ι → AddCircle (2 * π) ↦ torusRotation θ z) 0 :=
    ((contMDiff_torusRotation.comp (contMDiff_id.prodMk contMDiff_const) : ContMDiff _ _ ∞ _)
      0).mdifferentiableAt (by simp)
  have htoAdd : MDifferentiableAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (Multiplicative.toAdd : Multiplicative (ι → AddCircle (2 * π)) → ι → AddCircle (2 * π)) 1 :=
    ((Multiplicative.contMDiff_toAdd : ContMDiff _ _ ∞ _) 1).mdifferentiableAt (by simp)
  -- The multiplicative copy of the torus carries the charts of the torus, so forgetting the type
  -- tag, which is the identity on the underlying torus, has the identity as derivative.
  have hdtoAdd : mfderiv (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (Multiplicative.toAdd : Multiplicative (ι → AddCircle (2 * π)) → ι → AddCircle (2 * π)) 1
        ξ = ξ :=
    congrArg (· ξ) (mfderiv_id (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (M := Multiplicative (ι → AddCircle (2 * π))) (x := 1))
  -- The composite of the orbit map with the inclusion is the rotation orbit map after `toAdd`.
  have hcomp : ((↑) ∘ fun g : Multiplicative (ι → AddCircle (2 * π)) ↦ g • z) =
      (fun θ ↦ torusRotation θ z) ∘ Multiplicative.toAdd :=
    funext fun g ↦ by
      rw [Function.comp_apply, Function.comp_apply, ← toAdd_vadd, coe_vadd_delzantLevel]
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, fundamentalVectorField_apply
      (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (G := Multiplicative (ι → AddCircle (2 * π))) ξ z,
    ← mfderiv_comp_apply_of_eq 1 hcoe horbit (one_smul _ z) ξ, hcomp,
    mfderiv_comp_apply_of_eq 1 hrot htoAdd toAdd_one ξ, hdtoAdd, mfderiv_torusRotation_zero]
  exact NormedSpace.fromTangentSpace_apply _ _

/-- *The fundamental vector fields on the Delzant quotient* are the images under the projection
$`\pi : Z \to M_{\Delta}` of those on the level: $`\xi_M([z]) = d\pi(\xi_Z(z))`, since $`\pi` is
equivariant. -/
theorem fundamentalVectorField_delzantQuotientMk (z : delzantLevel i u c) (ξ : ι → ℝ) :
    letI := hΔ.delzantLevelChartedSpace hi
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.contMDiffVAdd_delzantLevel hi
    fundamentalVectorField 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        (G := Multiplicative (ι → AddCircle (2 * π))) ξ (DelzantQuotient.mk z) =
      mfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
        𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
          (Fin (Fintype.card ι + finrank ℝ V) → ℝ))
        DelzantQuotient.mk z (fundamentalVectorField
          𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
          (G := Multiplicative (ι → AddCircle (2 * π))) ξ z) := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.contMDiffVAdd_delzantLevel hi
  refine (mfderiv_fundamentalVectorField_of_map_smul
    ((hΔ.isSubmersion_delzantQuotientMk hi).contMDiff.mdifferentiableAt (by simp))
    (((contMDiff_id.smul contMDiff_const : ContMDiff _ _ ∞ _) 1).mdifferentiableAt (by simp))
    (fun g ↦ ?_) ξ).symm
  rw [← toAdd_vadd, ← toAdd_vadd, DelzantQuotient.vadd_mk]

/-- The moment map equation
$`\omega_{\Delta}(\xi_M, \cdot) = d\langle\mu_{\Delta}, \beta_{\mathbb{R}} \xi\rangle` on the
Delzant quotient. -/
private theorem eval₂_delzantQuotientSymplecticForm_fundamentalVectorField
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j))) (ξ : ι → ℝ)
    (q : DelzantQuotient i u c) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    haveI := hΔ.contMDiffVAdd_delzantQuotient hi
    ∀ v, SmoothBundleForm.eval₂ (hΔ.delzantQuotientSymplecticForm hi) q
        (fundamentalVectorField 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
          (Fin (Fintype.card ι + finrank ℝ V) → ℝ))
          (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
          (G := Multiplicative (ι → AddCircle (2 * π))) ξ q) v =
      mvfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
          (Fin (Fintype.card ι + finrank ℝ V) → ℝ))
        (fun q ↦ DelzantQuotient.reducedMomentMap hβ q
          (Fintype.linearCombination ℝ (fun j ↦ i (u j)) ξ)) q v := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := hΔ.delzantQuotientChartedSpace hi
  intro v
  obtain ⟨z, rfl⟩ := DelzantQuotient.mk_surjective q
  obtain ⟨w, rfl⟩ := (hΔ.isSubmersion_delzantQuotientMk hi).surjective_mfderiv (x := z) (by simp) v
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.isManifold_delzantQuotient hi
  -- In `ℂ^ι`, the generator of `ξ` is the Hamiltonian vector field of `⟨μ, ξ⟩`.
  have hX : stdSymplecticForm.constSmooth.IsHamiltonianVectorField
      (fun y ↦ delzantMomentMap c y ξ) (weightGenerator (-ξ)) := by
    have h := (SymplecticForm.isNondegenerate_constSmooth stdSymplecticForm
      ).isHamiltonianVectorField_hamiltonianVectorField fun y ↦ delzantMomentMap c y ξ
    rwa [SymplecticForm.hamiltonianVectorField_constSmooth,
      funext (hamiltonianVectorField_delzantMomentMap (c := c) ξ)] at h
  -- On representatives, `⟨μ_Δ, β_ℝ ξ⟩` is `⟨μ, ξ⟩`, since `μ(z) = β_ℝ^* μ_Δ [z]`.
  have hfF : (fun y ↦ delzantMomentMap c y ξ) ∘
      ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) =
      (fun q ↦ DelzantQuotient.reducedMomentMap hβ q
        (Fintype.linearCombination ℝ (fun j ↦ i (u j)) ξ)) ∘ DelzantQuotient.mk :=
    funext fun x ↦ by
      rw [Function.comp_apply, Function.comp_apply,
        DelzantQuotient.delzantMomentMap_eq_comp_reducedMomentMap hβ x,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  rw [hΔ.fundamentalVectorField_delzantQuotientMk hi z ξ]
  exact SmoothTwoForm.eval₂_mfderiv_eq_mvfderiv_of_mpullback_eq (hΔ.contMDiff_coe_delzantLevel hi)
    (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff
    (hΔ.mpullback_delzantQuotientMk_delzantQuotientSymplecticForm hi) hX hfF
    (((contDiff_delzantMomentMap c (n := ∞)).clm_apply contDiff_const).contMDiff.mdifferentiableAt
      (by simp))
    (((hΔ.contMDiff_reducedMomentMap hi hβ).clm_apply contMDiff_const).mdifferentiableAt (by simp))
    (((mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply
      (F := EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) _ _ _).trans
        (NormedSpace.fromTangentSpace_symm_apply _ _)).trans
          (hΔ.mvfderiv_coe_fundamentalVectorField_delzantLevel hi z ξ)) w

/-- *The moment map of the torus action on the Delzant quotient.* For the action of the torus
$`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` on $`(M_{\Delta}, \omega_{\Delta})`, the reduced moment map
composed with $`\beta_{\mathbb{R}} : \mathbb{R}^{\iota} \to V`,
$`\xi \mapsto \langle\mu_{\Delta}, \beta_{\mathbb{R}} \xi\rangle`, is a moment map of the
fundamental vector fields:
$`\omega_{\Delta}(\xi_M, \cdot) = d\langle\mu_{\Delta}, \beta_{\mathbb{R}} \xi\rangle`. -/
theorem isMomentMap_delzantQuotientSymplecticForm
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j))) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    haveI := hΔ.contMDiffVAdd_delzantQuotient hi
    (hΔ.delzantQuotientSymplecticForm hi).IsMomentMap
      (InfinitesimalAction.fundamental (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        (Multiplicative (ι → AddCircle (2 * π)))
        𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
          (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c))
      fun q ↦ (DelzantQuotient.reducedMomentMap hβ q).toLinearMap ∘ₗ
        Fintype.linearCombination ℝ fun j ↦ i (u j) := by
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.isManifold_delzantQuotient hi
  have := hΔ.contMDiffVAdd_delzantQuotient hi
  refine ⟨fun ξ ↦ (hΔ.contMDiff_reducedMomentMap hi hβ).clm_apply contMDiff_const,
    fun ξ ↦ SmoothTwoForm.isHamiltonianVectorField_iff.2 fun q v ↦ ?_⟩
  rw [InfinitesimalAction.fundamental_apply]
  exact hΔ.eval₂_delzantQuotientSymplecticForm_fundamentalVectorField hi hβ ξ q v

/-- *The Delzant quotient is a Hamiltonian torus manifold.* The torus
$`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` acts smoothly on the Delzant quotient
$`(M_{\Delta}, \omega_{\Delta})` by symplectomorphisms, and
$`\xi \mapsto \langle\mu_{\Delta}, \beta_{\mathbb{R}} \xi\rangle` is an invariant moment map of the
action. The action factors through the residual torus. -/
theorem hamiltonianTorusData_delzantQuotientSymplecticForm
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j))) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    haveI := hΔ.contMDiffVAdd_delzantQuotient hi
    (hΔ.delzantQuotientSymplecticForm hi).HamiltonianTorusData
      (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (G := Multiplicative (ι → AddCircle (2 * π)))
      fun q ↦ (DelzantQuotient.reducedMomentMap hβ q).toLinearMap ∘ₗ
        Fintype.linearCombination ℝ fun j ↦ i (u j) := by
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.isManifold_delzantQuotient hi
  have := hΔ.contMDiffVAdd_delzantQuotient hi
  refine SmoothTwoForm.hamiltonianTorusData_iff.2
    ⟨fun g ↦ ?_, hΔ.isMomentMap_delzantQuotientSymplecticForm hi hβ, fun g q ↦ ?_⟩
  · simp only [← toAdd_vadd]
    exact hΔ.mpullback_vadd_delzantQuotientSymplecticForm hi g.toAdd
  · rw [← toAdd_vadd, DelzantQuotient.reducedMomentMap_vadd']

end IsDelzant

end TauCeti.Toric
