/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Fibration
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.Geometry.Symplectic.Hamiltonian.LiouvilleArnold.Torus
import scripts.DocRoles

set_option doc.verso true

/-!
# The period lattice of a regular Lagrangian torus fibration

Let $`\sigma` be a symplectic form on a boundaryless manifold $`M` and let $`\pi : M \to B` be a
regular Lagrangian torus fibration
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`) onto a Hausdorff manifold
$`B` of dimension $`n`. This file constructs the action of the cotangent space $`T^*_b B` on the
fibre $`\pi^{-1}(b)` and its stabilizer, the *period lattice* $`\Lambda_b \subseteq T^*_b B`.

Covectors at $`b` are the continuous $`\mathbb{R}`-linear maps $`F \to \mathbb{R}`, the dual of
the model space $`F = T_b B`. A
covector $`\alpha \in T^*_b B` acts on the fibre over $`b` by the time-one map of the Hamiltonian
flow of $`g \circ \pi`, for any $`C^2` function $`g` on $`B` with $`dg_b = \alpha`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.fiberAction)}`IsLagrangianTorusFibration.fiberAction`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.coe_fiberAction_eq_flowOf)}`IsLagrangianTorusFibration.coe_fiberAction_eq_flowOf`).
This does not depend on the choice of $`g`: the Hamiltonian vector field of $`g \circ \pi` is
vertical, and along the fibre over $`b` it is determined by $`d(g \circ \pi) = dg_b \circ d\pi`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.flowOf_hamiltonianVectorField_comp_eq)}`IsLagrangianFibration.flowOf_hamiltonianVectorField_comp_eq`).
The flows of pulled-back functions commute, since the fibres are Lagrangian, so this is an action of
the vector group $`T^*_b B`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.fiberAction_add)}`IsLagrangianTorusFibration.fiberAction_add`),
and it is transitive
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_fiberAction_eq)}`IsLagrangianTorusFibration.exists_fiberAction_eq`).
It is packaged as an additive action
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.fiberAddAction)}`IsLagrangianTorusFibration.fiberAddAction`),
so that Mathlib's orbit and stabilizer API applies. More generally $`t \cdot dg_b` acts by the
time-$`t` map of the same flow
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.coe_fiberAction_smul_eq_flowOf)}`IsLagrangianTorusFibration.coe_fiberAction_smul_eq_flowOf`).
The orbit maps $`\alpha \mapsto \alpha \cdot x` are smooth immersions of $`T^*_b B` into $`M`, whose
derivative sends $`dg_b` to the Hamiltonian vector of $`g \circ \pi`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.mfderiv_fiberAction_apply)}`IsLagrangianTorusFibration.mfderiv_fiberAction_apply`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.injective_mfderiv_fiberAction_apply)}`IsLagrangianTorusFibration.injective_mfderiv_fiberAction_apply`).

The period lattice $`\Lambda_b`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice)}`IsLagrangianTorusFibration.periodLattice`)
is the subgroup of the covectors acting trivially on the fibre. Since the action is transitive and
commutative, a covector lies in $`\Lambda_b` as soon as it fixes one point of the fibre
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.mem_periodLattice_iff_fiberAction_eq)}`IsLagrangianTorusFibration.mem_periodLattice_iff_fiberAction_eq`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice_eq_stabilizer)}`IsLagrangianTorusFibration.periodLattice_eq_stabilizer`),
and two covectors act alike on a point exactly when they differ by an element of $`\Lambda_b`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.fiberAction_eq_fiberAction_iff)}`IsLagrangianTorusFibration.fiberAction_eq_fiberAction_iff`).
The period lattice is a discrete subgroup
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.discreteTopology_periodLattice)}`IsLagrangianTorusFibration.discreteTopology_periodLattice`)
spanning $`T^*_b B`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.isZLattice_periodLattice)}`IsLagrangianTorusFibration.isZLattice_periodLattice`),
hence a full lattice of rank $`n`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.finrank_periodLattice)}`IsLagrangianTorusFibration.finrank_periodLattice`),
and the orbit map through any point of the fibre descends to a homeomorphism
$`T^*_b B / \Lambda_b \simeq_t \pi^{-1}(b)`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.quotientPeriodLatticeHomeomorph)}`IsLagrangianTorusFibration.quotientPeriodLatticeHomeomorph`).

The proofs transport the corresponding facts for the Hamiltonian flow action of coordinates
$`\kappa \circ \pi` near the fibre
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_coordinates)}`IsLagrangianTorusFibration.exists_coordinates`),
in which the vector $`v` acts by the time-one flow of $`v \cdot (\kappa \circ \pi)`
({name}`TauCeti.SmoothTwoForm.IsSymplectic.flowOf_hamiltonianVectorField_dotProduct`), that is, as
the covector $`d(v \cdot \kappa)_b`.

These fibrewise lattices are the fibres of the period lattice $`\Lambda \subseteq T\cdot B` of the
fibration, whose quotient $`T\cdot B / \Lambda` is the torus bundle associated with the fibration.
The period lattice is locally spanned by closed one-forms
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Quotient")}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.isClosedLatticeFamily_periodLatticeFamily`),
and its torus bundle is
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Quotient")}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodTorusBundle`,
in {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Quotient`.

## Main definitions

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.hamiltonianFlowActionComp)}`IsLagrangianTorusFibration.hamiltonianFlowActionComp`:
  the Hamiltonian flow action of $`\mathbb{R}^{\iota}` generated by the components of
  $`\kappa \circ \pi`, for a smooth map $`\kappa : B \to \mathbb{R}^{\iota}`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.fiberAction)}`IsLagrangianTorusFibration.fiberAction`:
  the action of $`T^*_b B` on the fibre over $`b`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.fiberAddAction)}`IsLagrangianTorusFibration.fiberAddAction`:
  the same action, as an {name}`AddAction`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice)}`IsLagrangianTorusFibration.periodLattice`:
  the period lattice $`\Lambda_b \subseteq T^*_b B`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.quotientPeriodLatticeHomeomorph)}`IsLagrangianTorusFibration.quotientPeriodLatticeHomeomorph`:
  the homeomorphism $`T^*_b B / \Lambda_b \simeq_t \pi^{-1}(b)` given by the orbit map through a
  point of the fibre.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.coe_fiberAction_eq_flowOf)}`IsLagrangianTorusFibration.coe_fiberAction_eq_flowOf`:
  a covector $`dg_b` acts by the time-one map of the Hamiltonian flow of $`g \circ \pi`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.fiberAction_add)}`IsLagrangianTorusFibration.fiberAction_add`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_fiberAction_eq)}`IsLagrangianTorusFibration.exists_fiberAction_eq`:
  the action is an action of the additive group $`T^*_b B`, and it is transitive.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.contMDiff_fiberAction_apply)}`IsLagrangianTorusFibration.contMDiff_fiberAction_apply`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.injective_mfderiv_fiberAction_apply)}`IsLagrangianTorusFibration.injective_mfderiv_fiberAction_apply`:
  the orbit maps are smooth immersions.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.mem_periodLattice_iff_fiberAction_eq)}`IsLagrangianTorusFibration.mem_periodLattice_iff_fiberAction_eq`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.mem_periodLattice_iff_flowOf_eq)}`IsLagrangianTorusFibration.mem_periodLattice_iff_flowOf_eq`:
  the period lattice is the stabilizer of any point of the fibre.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.mem_periodLattice_iff_mem_hamiltonianFlowStabilizer)}`IsLagrangianTorusFibration.mem_periodLattice_iff_mem_hamiltonianFlowStabilizer`:
  for any smooth coordinates $`\kappa` on $`B`, the period lattice is the stabilizer of the
  Hamiltonian flow action of $`\kappa \circ \pi`, read through the covectors $`d(v \cdot \kappa)_b`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.discreteTopology_periodLattice)}`IsLagrangianTorusFibration.discreteTopology_periodLattice`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.isZLattice_periodLattice)}`IsLagrangianTorusFibration.isZLattice_periodLattice`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.finrank_periodLattice)}`IsLagrangianTorusFibration.finrank_periodLattice`:
  the period lattice is a full lattice in $`T^*_b B`, of rank $`\dim B`. The first two are
  instances.

All in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 1 (the action of $`T\cdot B` on the fibres and the period lattice).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 18.
-/

public section

noncomputable section

open Function Set Module
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}

/-! ### The Hamiltonian flow action of functions on the base -/

section FlowAction

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [IsManifold J 1 B]
  {ι : Type*} [Fintype ι] {κ : B → ι → ℝ}

/-- The components of $`\kappa \circ \pi` have complete Hamiltonian vector fields, for a $`C^2` map
$`\kappa : B \to \mathbb{R}^{\iota}`: their integral curves stay in the compact fibres of {lean}`π`.
-/
theorem isCompleteVectorField_hamiltonianVectorField_comp_apply
    (h : hσ.IsLagrangianTorusFibration J π) (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) 2 κ) (i : ι) :
    IsCompleteVectorField (σ.hamiltonianVectorField ((κ ∘ π) · i)) :=
  h.isCompleteVectorField_hamiltonianVectorField_comp (g := fun b ↦ κ b i) h.isProperMap
    (contMDiff_pi_module_iff.1 hκ i)

variable [I.Boundaryless] (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-- *The Hamiltonian flow action of functions on the base.* For a smooth map
$`\kappa : B \to \mathbb{R}^{\iota}`, the vector $`v \in \mathbb{R}^{\iota}` acts on {lean}`M` by
the time-one map of the Hamiltonian flow of $`v \cdot (\kappa \circ \pi)`
({forward}`hamiltonianFlowActionComp_apply`). The components of $`\kappa \circ \pi` Poisson-commute
and have complete Hamiltonian vector fields, so this is
{name}`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAction` for them. -/
def hamiltonianFlowActionComp (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ) (v : ι → ℝ) : M → M :=
  ((⟨hσc, hσ⟩ : σ.IsSymplectic).hamiltonianFlowAction (hκ.comp h.contMDiff)
    (h.poissonBracket_comp_apply_eq_zero_of_mdifferentiable (hκ.mdifferentiable (by simp)))
    (h.isCompleteVectorField_hamiltonianVectorField_comp_apply (hκ.of_le (by simp))) v).toMul

/-- The vector {lean}`v` acts by the time-one map of the Hamiltonian flow of
$`v \cdot (\kappa \circ \pi)`. -/
theorem hamiltonianFlowActionComp_apply (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ) (v : ι → ℝ) (x : M) :
    h.hamiltonianFlowActionComp hσc hκ v x =
      flowOf (σ.hamiltonianVectorField fun y ↦ v ⬝ᵥ (κ ∘ π) y) 1 x := by
  rw [(⟨hσc, hσ⟩ : σ.IsSymplectic).flowOf_hamiltonianVectorField_dotProduct, one_smul,
    hamiltonianFlowActionComp]

/-- The zero vector acts as the identity. -/
@[simp]
theorem hamiltonianFlowActionComp_zero (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ) (x : M) :
    h.hamiltonianFlowActionComp hσc hκ 0 x = x :=
  (⟨hσc, hσ⟩ : σ.IsSymplectic).hamiltonianFlowAction_zero_apply _ _ _ x

/-- The action of $`v + w` is the action of {lean}`v` after that of {lean}`w`. -/
theorem hamiltonianFlowActionComp_add (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ) (v w : ι → ℝ) (x : M) :
    h.hamiltonianFlowActionComp hσc hκ (v + w) x =
      h.hamiltonianFlowActionComp hσc hκ v (h.hamiltonianFlowActionComp hσc hκ w x) :=
  (⟨hσc, hσ⟩ : σ.IsSymplectic).hamiltonianFlowAction_add_apply _ _ _ v w x

/-- Two vectors act alike on {lean}`x` exactly when their difference fixes {lean}`x`. -/
theorem hamiltonianFlowActionComp_apply_eq_iff (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ)
    {v w : ι → ℝ} {x : M} :
    h.hamiltonianFlowActionComp hσc hκ v x = h.hamiltonianFlowActionComp hσc hκ w x ↔
      h.hamiltonianFlowActionComp hσc hκ (-v + w) x = x :=
  ((⟨hσc, hσ⟩ : σ.IsSymplectic).hamiltonianFlowAction_apply_eq_iff _ _ _).trans
    (IsSymplectic.mem_hamiltonianFlowStabilizer _ _ _ _)

/-- The Hamiltonian flow action of $`\kappa \circ \pi` is smooth jointly in the vector and the
point. -/
theorem contMDiff_hamiltonianFlowActionComp_uncurry (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ) :
    ContMDiff (𝓘(ℝ, ι → ℝ).prod I) I ∞
      fun p : (ι → ℝ) × M ↦ h.hamiltonianFlowActionComp hσc hκ p.1 p.2 :=
  (⟨hσc, hσ⟩ : σ.IsSymplectic).contMDiff_hamiltonianFlowAction_uncurry _ _ _

/-- *Moving a map by the Hamiltonian flow action of $`\kappa \circ \pi`.* For maps
$`f : N \to \mathbb{R}^{\iota}` and $`g : N \to M`, differentiable at {lean}`n`, the map
$`n \mapsto f n \cdot g n` pulls {lean}`σ` back to
$`g^* \sigma + \sum_i df_i \wedge d(\kappa_i \circ \pi \circ g)` at {lean}`n`. This is
{name}`TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_hamiltonianFlowAction_comp` for the
components of $`\kappa \circ \pi`. -/
theorem eval₂_mfderiv_hamiltonianFlowActionComp_comp {E'' H'' N : Type*}
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {I' : ModelWithCorners ℝ E'' H''} [TopologicalSpace N] [ChartedSpace H'' N]
    (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ) {f : N → ι → ℝ} {g : N → M} {n : N}
    (hf : MDifferentiableAt I' 𝓘(ℝ, ι → ℝ) f n) (hg : MDifferentiableAt I' I g n)
    (ξ ξ' : TangentSpace I' n) :
    SmoothBundleForm.eval₂ σ (h.hamiltonianFlowActionComp hσc hκ (f n) (g n))
        (mfderiv I' I (fun n ↦ h.hamiltonianFlowActionComp hσc hκ (f n) (g n)) n ξ)
        (mfderiv I' I (fun n ↦ h.hamiltonianFlowActionComp hσc hκ (f n) (g n)) n ξ') =
      SmoothBundleForm.eval₂ σ (g n) (mfderiv I' I g n ξ) (mfderiv I' I g n ξ') +
        (mfderiv I' 𝓘(ℝ, ι → ℝ) f n ξ ⬝ᵥ mfderiv I' 𝓘(ℝ, ι → ℝ) ((κ ∘ π) ∘ g) n ξ' -
          mfderiv I' 𝓘(ℝ, ι → ℝ) f n ξ' ⬝ᵥ mfderiv I' 𝓘(ℝ, ι → ℝ) ((κ ∘ π) ∘ g) n ξ) :=
  (⟨hσc, hσ⟩ : σ.IsSymplectic).eval₂_mfderiv_hamiltonianFlowAction_comp _ _ _ hf hg ξ ξ'

end FlowAction

/-! ### Coordinates around a fibre and their Hamiltonian flow action -/

/-- The number of coordinates is half the dimension of {lean}`M`. -/
private theorem two_mul_card_eq [FiniteDimensional ℝ E] (h : hσ.IsLagrangianTorusFibration J π)
    (x : M) : 2 * Fintype.card (Fin (finrank ℝ F)) = finrank ℝ E :=
  have : Nonempty M := ⟨x⟩
  h.two_mul_card_fin_finrank

section Coordinates

variable [FiniteDimensional ℝ F] [IsManifold J ∞ B] [T2Space B]
  (h : hσ.IsLagrangianTorusFibration J π) (b : B)

/-- The coordinates around the fibre over {lean}`b` chosen by {name}`exists_coordinates`. -/
private def coord : B → Fin (finrank ℝ F) → ℝ :=
  (h.exists_coordinates b).choose

/-- The differential at {lean}`b` of the coordinates {name}`coord`. -/
private def coordEquiv : F ≃L[ℝ] (Fin (finrank ℝ F) → ℝ) :=
  (h.exists_coordinates b).choose_spec.choose

private theorem coord_spec :
    ContMDiff J 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) ∞ (h.coord b) ∧
      mfderiv J 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) (h.coord b) b =
        (h.coordEquiv b : F →L[ℝ] Fin (finrank ℝ F) → ℝ) ∧
      (∀ y ∈ π ⁻¹' {b}, IsRegularPoint I 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) (h.coord b ∘ π) y) ∧
      ∀ x ∈ π ⁻¹' {b},
        connectedComponentIn ((h.coord b ∘ π) ⁻¹' {h.coord b (π x)}) x = π ⁻¹' {b} :=
  (h.exists_coordinates b).choose_spec.choose_spec

/-- The fibre over {lean}`b` is the connected component of each of its points in its level of the
coordinates {lean}`h.coord b ∘ π`. -/
private theorem connectedComponentIn_coord_comp (x : π ⁻¹' {b}) :
    connectedComponentIn ((h.coord b ∘ π) ⁻¹' {(h.coord b ∘ π) x}) x = π ⁻¹' {b} :=
  (h.coord_spec b).2.2.2 x x.property

/-- The coordinates $`\operatorname{coord} \circ \pi` are regular along the fibre over {lean}`b`. -/
private theorem isRegularPoint_coord_comp {y : M} (hy : y ∈ π ⁻¹' {b}) :
    IsRegularPoint I 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) (h.coord b ∘ π) y :=
  (h.coord_spec b).2.2.1 y hy

/-- The coordinates $`\operatorname{coord} \circ \pi` are regular on the connected component of a
point of the fibre in its level. -/
private theorem isRegularPoint_coord_comp_of_mem_connectedComponentIn (x : π ⁻¹' {b}) :
    ∀ y ∈ connectedComponentIn ((h.coord b ∘ π) ⁻¹' {(h.coord b ∘ π) x}) x,
      IsRegularPoint I 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) (h.coord b ∘ π) y := fun _ hy ↦
  h.isRegularPoint_coord_comp b ((h.connectedComponentIn_coord_comp b x).subset hy)

private theorem contMDiff_coord_comp :
    ContMDiff I 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) ∞ (h.coord b ∘ π) :=
  (h.coord_spec b).1.comp h.contMDiff

/-- The coordinates of a covector at {lean}`b` in the basis dual to the coordinates {name}`coord`.
-/
private def dualCoord : (F →L[ℝ] ℝ) ≃L[ℝ] (Fin (finrank ℝ F) → ℝ) :=
  (((h.coordEquiv b).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toLinearEquiv.trans
    (LinearMap.toContinuousLinearMap.symm.trans
      (dotProductEquiv ℝ (Fin (finrank ℝ F))).symm)).toContinuousLinearEquiv

private theorem dualCoord_apply (α : F →L[ℝ] ℝ) (i : Fin (finrank ℝ F)) :
    h.dualCoord b α i = α ((h.coordEquiv b).symm (Pi.single i 1)) := by
  simp [dualCoord, dotProductEquiv]

/-- A covector {lean}`α` at {lean}`b` is the differential at {lean}`b` of the function
$`v \cdot \operatorname{coord}`, where $`v` are the dual coordinates of {lean}`α`. -/
private theorem mvfderiv_dualCoord_dotProduct_coord (α : F →L[ℝ] ℝ) :
    mvfderiv J (fun c ↦ h.dualCoord b α ⬝ᵥ h.coord b c) b = α := by
  let φ : (Fin (finrank ℝ F) → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (dotProductEquiv ℝ (Fin (finrank ℝ F)) (h.dualCoord b α))
  have h2 : φ.comp (h.coordEquiv b : F →L[ℝ] Fin (finrank ℝ F) → ℝ) = α :=
    (h.dualCoord b).injective (funext fun i ↦ by simp [φ, dualCoord_apply])
  -- The chain rule for the linear map `φ`, with `d(coord)_b = coordEquiv`.
  refine ContinuousLinearMap.ext fun w ↦
    (φ.mvfderiv_comp_apply (((h.coord_spec b).1 b).mdifferentiableAt (by simp)) w).trans ?_
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    (h.coord_spec b).2.1]
  exact (φ.comp_apply _ w).symm.trans (DFunLike.congr_fun h2 w)

variable [FiniteDimensional ℝ E]

private theorem poissonBracket_coord_comp (i j : Fin (finrank ℝ F)) (y : M) :
    σ.poissonBracket ((h.coord b ∘ π) · i) ((h.coord b ∘ π) · j) y = 0 :=
  h.poissonBracket_comp_apply_eq_zero_of_mdifferentiable
    ((h.coord_spec b).1.mdifferentiable (by simp)) i j y

variable [T2Space M] [BoundarylessManifold I M]

private theorem isCompleteVectorField_coord_comp (i : Fin (finrank ℝ F)) :
    IsCompleteVectorField (σ.hamiltonianVectorField ((h.coord b ∘ π) · i)) :=
  h.isCompleteVectorField_hamiltonianVectorField_comp_apply ((h.coord_spec b).1.of_le (by simp)) i

end Coordinates

section FiberAction

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]
  [FiniteDimensional ℝ F] [IsManifold J ∞ B] [T2Space B]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed) (b : B)

/-- The stabilizer of {lean}`x` for the Hamiltonian flow action of the coordinates
{lean}`h.coord b ∘ π`. -/
private abbrev coordStabilizer (x : M) : AddSubgroup (Fin (finrank ℝ F) → ℝ) :=
  (⟨hσc, hσ⟩ : σ.IsSymplectic).hamiltonianFlowStabilizer (h.contMDiff_coord_comp b)
    (h.poissonBracket_coord_comp b)
    (h.isCompleteVectorField_coord_comp b)
    x

/-! ### The action of the cotangent space on a fibre -/

/-- *The action of $`T^*_b B` on the fibre over {lean}`b`.* A covector {lean}`α` acts on the fibre
$`\pi^{-1}(b)` by the time-one map of the Hamiltonian flow of $`g \circ \pi`, for any $`C^2`
function $`g` on {lean}`B` with $`dg_b = \alpha` ({forward}`coe_fiberAction_eq_flowOf`). -/
def fiberAction (α : F →L[ℝ] ℝ) (x : π ⁻¹' {b}) : π ⁻¹' {b} :=
  ⟨h.hamiltonianFlowActionComp hσc (h.coord_spec b).1 (h.dualCoord b α) x,
    (h.connectedComponentIn_coord_comp b x).subset <|
    (⟨hσc, hσ⟩ : σ.IsSymplectic).hamiltonianFlowAction_apply_mem_connectedComponentIn _ _ _ x _⟩

private theorem coe_fiberAction (α : F →L[ℝ] ℝ) (x : π ⁻¹' {b}) :
    (h.fiberAction hσc b α x : M) =
      h.hamiltonianFlowActionComp hσc (h.coord_spec b).1 (h.dualCoord b α) x :=
  rfl

/-- *A line of covectors through $`dg_b` acts by the Hamiltonian flow of $`g \circ \pi`.* For every
$`C^2` function {lean}`g` on {lean}`B` with differential {lean}`α` at {lean}`b`, the action of
$`t \cdot \alpha` moves each point {lean}`x` of the fibre over {lean}`b` to the time-{lean}`t` image
of {lean}`x` under the flow of the Hamiltonian vector field of $`g \circ \pi`. -/
theorem coe_fiberAction_smul_eq_flowOf {α : F →L[ℝ] ℝ} {g : B → ℝ}
    (hg : ContMDiff J 𝓘(ℝ) 2 g) (hgα : mvfderiv J g b = α) (t : ℝ) (x : π ⁻¹' {b}) :
    (h.fiberAction hσc b (t • α) x : M) = flowOf (σ.hamiltonianVectorField (g ∘ π)) t x := by
  have hφ : ContMDiff J 𝓘(ℝ) 2 fun c ↦ h.dualCoord b α ⬝ᵥ h.coord b c :=
    contMDiff_const.dotProduct ((h.coord_spec b).1.of_le (by simp))
  have hx : π x = b := x.property
  rw [coe_fiberAction, map_smul, hamiltonianFlowActionComp,
    ← IsSymplectic.flowOf_hamiltonianVectorField_dotProduct]
  exact h.flowOf_hamiltonianVectorField_comp_eq h.isProperMap hφ hg
    (by rw [hx, h.mvfderiv_dualCoord_dotProduct_coord b α, hgα]) t

/-- *A covector $`dg_b` acts by the time-one map of the Hamiltonian flow of $`g \circ \pi`.* For
every $`C^2` function {lean}`g` on {lean}`B` with differential {lean}`α` at {lean}`b`, the action of
{lean}`α` moves each point {lean}`x` of the fibre over {lean}`b` to the time-one image of {lean}`x`
under the flow of the Hamiltonian vector field of $`g \circ \pi`. -/
theorem coe_fiberAction_eq_flowOf {α : F →L[ℝ] ℝ} {g : B → ℝ}
    (hg : ContMDiff J 𝓘(ℝ) 2 g) (hgα : mvfderiv J g b = α) (x : π ⁻¹' {b}) :
    (h.fiberAction hσc b α x : M) = flowOf (σ.hamiltonianVectorField (g ∘ π)) 1 x := by
  simpa using h.coe_fiberAction_smul_eq_flowOf hσc b hg hgα 1 x

/-- The zero covector acts as the identity on the fibre. -/
@[simp]
theorem fiberAction_zero (x : π ⁻¹' {b}) : h.fiberAction hσc b 0 x = x :=
  Subtype.ext <| by
    rw [coe_fiberAction, map_zero, hamiltonianFlowActionComp_zero]

/-- *The action of $`T^*_b B` on the fibre is additive*: $`\alpha + \beta` acts as {lean}`α` after
{lean}`β`. -/
theorem fiberAction_add (α β : F →L[ℝ] ℝ) (x : π ⁻¹' {b}) :
    h.fiberAction hσc b (α + β) x = h.fiberAction hσc b α (h.fiberAction hσc b β x) :=
  Subtype.ext <| by
    rw [coe_fiberAction, coe_fiberAction, coe_fiberAction, map_add, hamiltonianFlowActionComp_add]

/-- The actions of two covectors on the fibre commute. -/
theorem fiberAction_comm (α β : F →L[ℝ] ℝ) (x : π ⁻¹' {b}) :
    h.fiberAction hσc b α (h.fiberAction hσc b β x) =
      h.fiberAction hσc b β (h.fiberAction hσc b α x) := by
  rw [← fiberAction_add, add_comm, fiberAction_add]

/-- *The action of $`T^*_b B` on the fibre over {lean}`b` is transitive.* -/
theorem exists_fiberAction_eq (x y : π ⁻¹' {b}) : ∃ α, h.fiberAction hσc b α x = y := by
  obtain ⟨v, hv⟩ := (⟨hσc, hσ⟩ : σ.IsSymplectic).exists_hamiltonianFlowAction_apply_eq
    (h.contMDiff_coord_comp b)
    (h.poissonBracket_coord_comp b)
    (h.isCompleteVectorField_coord_comp b)
    (h.two_mul_card_eq x)
    (h.isRegularPoint_coord_comp_of_mem_connectedComponentIn b x)
    ((h.connectedComponentIn_coord_comp b x).symm.subset y.property)
  refine ⟨(h.dualCoord b).symm v, Subtype.ext ?_⟩
  rw [coe_fiberAction, ContinuousLinearEquiv.apply_symm_apply]
  exact hv

/-- *The action of $`T^*_b B` on the fibre over {lean}`b` as an additive action.* The covector
$`\alpha` acts on $`x` by $`\alpha +_v x = \operatorname{fiberAction}(\alpha, x)`. It depends on the
hypotheses on {lean}`σ` and {lean}`π`, so it is not an instance; it makes Mathlib's orbit and
stabilizer API available for this action. -/
abbrev fiberAddAction : AddAction (F →L[ℝ] ℝ) (π ⁻¹' {b}) where
  vadd := h.fiberAction hσc b
  zero_vadd := h.fiberAction_zero hσc b
  add_vadd := h.fiberAction_add hσc b

/-- The covector {lean}`α` acts on {lean}`x` for {name}`fiberAddAction` by
{lean}`h.fiberAction hσc b α x`. -/
@[simp]
theorem fiberAddAction_vadd (α : F →L[ℝ] ℝ) (x : π ⁻¹' {b}) :
    (letI := h.fiberAddAction hσc b; α +ᵥ x) = h.fiberAction hσc b α x :=
  rfl

/-- The additive action of $`T^*_b B` on the fibre over {lean}`b` is transitive. -/
theorem isPretransitive_fiberAddAction :
    letI := h.fiberAddAction hσc b
    AddAction.IsPretransitive (F →L[ℝ] ℝ) (π ⁻¹' {b}) :=
  letI := h.fiberAddAction hσc b
  ⟨h.exists_fiberAction_eq hσc b⟩

/-! ### The orbit maps of the action -/

/-- The orbit map of a point of the fibre is the orbit map of the coordinate flow action, composed
with the dual coordinates. -/
private theorem fiberAction_apply_eq_comp (x : π ⁻¹' {b}) :
    (fun α ↦ (h.fiberAction hσc b α x : M)) =
      (fun v ↦ h.hamiltonianFlowActionComp hσc (h.coord_spec b).1 v x) ∘ h.dualCoord b :=
  rfl

/-- The orbit map of a point of the fibre is the orbit map of the coordinate flow action, read in
dual coordinates. -/
private theorem hasMFDerivAt_fiberAction_apply (x : π ⁻¹' {b}) (α : F →L[ℝ] ℝ) :
    HasMFDerivAt 𝓘(ℝ, F →L[ℝ] ℝ) I (fun α ↦ (h.fiberAction hσc b α x : M)) α
      ((mfderiv 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) I
          (fun v ↦ h.hamiltonianFlowActionComp hσc (h.coord_spec b).1 v x)
          (h.dualCoord b α)).comp (h.dualCoord b : (F →L[ℝ] ℝ) →L[ℝ] Fin (finrank ℝ F) → ℝ)) := by
  rw [h.fiberAction_apply_eq_comp hσc b x]
  exact (((⟨hσc, hσ⟩ : σ.IsSymplectic).contMDiff_hamiltonianFlowAction_apply _ _ _
    x).mdifferentiableAt (by simp)).hasMFDerivAt.comp α
    (h.dualCoord b : (F →L[ℝ] ℝ) →L[ℝ] Fin (finrank ℝ F) → ℝ).hasMFDerivAt

/-- *The orbit maps of the action of $`T^*_b B` are smooth.* -/
theorem contMDiff_fiberAction_apply (x : π ⁻¹' {b}) :
    ContMDiff 𝓘(ℝ, F →L[ℝ] ℝ) I ∞ fun α ↦ (h.fiberAction hσc b α x : M) := by
  rw [h.fiberAction_apply_eq_comp hσc b x]
  exact ((⟨hσc, hσ⟩ : σ.IsSymplectic).contMDiff_hamiltonianFlowAction_apply _ _ _ x).comp
    (h.dualCoord b : (F →L[ℝ] ℝ) →L[ℝ] Fin (finrank ℝ F) → ℝ).contMDiff

/-- The orbit maps of the action of $`T^*_b B` are continuous. -/
theorem continuous_fiberAction_apply (x : π ⁻¹' {b}) :
    Continuous fun α ↦ h.fiberAction hσc b α x :=
  (h.contMDiff_fiberAction_apply hσc b x).continuous.subtype_mk _

/-- *The derivative of an orbit map of the action of $`T^*_b B`.* For any $`g : B \to \mathbb{R}`
with $`dg_b = \beta`, the derivative at {lean}`α` of the orbit map
{lean}`fun α ↦ h.fiberAction hσc b α x` sends {lean}`β` to the Hamiltonian vector of $`g \circ \pi`
at {lean}`h.fiberAction hσc b α x`. -/
theorem mfderiv_fiberAction_apply (x : π ⁻¹' {b}) (α : F →L[ℝ] ℝ) {β : F →L[ℝ] ℝ} {g : B → ℝ}
    (hgβ : mvfderiv J g b = β) :
    mfderiv 𝓘(ℝ, F →L[ℝ] ℝ) I (fun α ↦ (h.fiberAction hσc b α x : M)) α β =
      σ.hamiltonianVectorField (g ∘ π) (h.fiberAction hσc b α x) := by
  have hy : π (h.fiberAction hσc b α x) = b := (h.fiberAction hσc b α x).property
  by_cases hg : MDifferentiableAt J 𝓘(ℝ) g b
  · set w := h.dualCoord b β
    have hd : MDifferentiableAt J 𝓘(ℝ) (fun c ↦ w ⬝ᵥ h.coord b c) b :=
      (contMDiffAt_const.dotProduct ((h.coord_spec b).1 b)).mdifferentiableAt (by simp)
    rw [(h.hasMFDerivAt_fiberAction_apply hσc b x α).mfderiv]
    -- The velocity is the Hamiltonian vector of `w ⬝ᵥ (coord ∘ π)`, and `d(w ⬝ᵥ coord)_b = β`.
    refine ((⟨hσc, hσ⟩ : σ.IsSymplectic).mfderiv_hamiltonianFlowAction_apply _ _ _ x _ w).trans <|
      (hamiltonianVectorField_dotProduct (fun i ↦ (contMDiff_pi_module_iff.1
        (h.contMDiff_coord_comp b) i).mdifferentiableAt (by simp)) w).symm.trans ?_
    exact hamiltonianVectorField_comp_eq_of_mvfderiv_eq (g := fun c ↦ w ⬝ᵥ h.coord b c)
      (x := (h.fiberAction hσc b α x : M))
      (h.mdifferentiableAt _) (by rw [hy]; exact hd) (by rw [hy]; exact hg)
      (by rw [hy, h.mvfderiv_dualCoord_dotProduct_coord b β, hgβ])
  · -- If `g` is not differentiable at `b`, neither is `g ∘ π` at `fiberAction α x`, so both
    -- sides vanish.
    have hβ : β = 0 := by
      rw [← hgβ, mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hg]
      -- `TangentSpace J b` is a type synonym of `F`.
      rfl
    have hgπ : ¬ MDifferentiableAt I 𝓘(ℝ) (g ∘ π) (h.fiberAction hσc b α x) :=
      ((h.isSubmersion.isSubmersionAt _).mdifferentiableAt_comp_iff (by simp)).not.mpr
        (by rwa [hy])
    rw [hβ, σ.hamiltonianVectorField_eq_zero_of_not_mdifferentiableAt hgπ]
    exact map_zero _

/-- *The orbit maps of the action of $`T^*_b B` are immersions.* -/
theorem injective_mfderiv_fiberAction_apply (x : π ⁻¹' {b}) (α : F →L[ℝ] ℝ) :
    Injective (mfderiv 𝓘(ℝ, F →L[ℝ] ℝ) I (fun α ↦ (h.fiberAction hσc b α x : M)) α) := by
  rw [(h.hasMFDerivAt_fiberAction_apply hσc b x α).mfderiv]
  exact ((⟨hσc, hσ⟩ : σ.IsSymplectic).injective_mfderiv_hamiltonianFlowAction_apply _ _ _
    (h.isRegularPoint_coord_comp b (h.fiberAction hσc b α x).property)).comp
    (h.dualCoord b).injective

/-! ### The period lattice -/

/-- *The period lattice* $`\Lambda_b \subseteq T^*_b B` of the fibration at {lean}`b`: the subgroup
of the covectors acting trivially on the fibre over {lean}`b`, that is, the intersection of the
stabilizers of the points of the fibre. It is the stabilizer of any single point of the fibre
({forward}`periodLattice_eq_stabilizer`), and it is a full lattice in $`T^*_b B`
({forward}`isZLattice_periodLattice`). -/
def periodLattice : AddSubgroup (F →L[ℝ] ℝ) :=
  letI := h.fiberAddAction hσc b
  ⨅ x : π ⁻¹' {b}, AddAction.stabilizer (F →L[ℝ] ℝ) x

/-- A covector lies in the period lattice exactly when it fixes every point of the fibre. -/
@[simp]
theorem mem_periodLattice {α : F →L[ℝ] ℝ} :
    α ∈ h.periodLattice hσc b ↔ ∀ x, h.fiberAction hσc b α x = x :=
  letI := h.fiberAddAction hσc b
  AddSubgroup.mem_iInf.trans (forall_congr' fun _ ↦ AddAction.mem_stabilizer_iff)

/-- *The period lattice is the stabilizer of any point of the fibre.* A covector acts trivially
on the fibre as soon as it fixes one of its points, since the action is transitive and
commutative. -/
theorem mem_periodLattice_iff_fiberAction_eq {α : F →L[ℝ] ℝ} (x : π ⁻¹' {b}) :
    α ∈ h.periodLattice hσc b ↔ h.fiberAction hσc b α x = x := by
  refine (h.mem_periodLattice hσc b).trans ⟨fun hα ↦ hα x, fun hα y ↦ ?_⟩
  obtain ⟨β, rfl⟩ := h.exists_fiberAction_eq hσc b x y
  rw [fiberAction_comm, hα]

/-- *The period lattice is the stabilizer of any point of the fibre*, for the additive action
{name}`fiberAddAction`. -/
theorem periodLattice_eq_stabilizer (x : π ⁻¹' {b}) :
    h.periodLattice hσc b = (letI := h.fiberAddAction hσc b; AddAction.stabilizer _ x) :=
  letI := h.fiberAddAction hσc b
  AddSubgroup.ext fun α ↦ (h.mem_periodLattice_iff_fiberAction_eq hσc b x).trans
    ((AddAction.mem_stabilizer_iff (a := x) (g := α)).trans (by rw [fiberAddAction_vadd])).symm

/-- *The period lattice in terms of Hamiltonian flows.* The differential {lean}`α` at {lean}`b` of a
$`C^2` function {lean}`g` on {lean}`B` lies in the period lattice exactly when the time-one map of
the Hamiltonian flow of $`g \circ \pi` fixes some, equivalently every, point of the fibre over
{lean}`b`. -/
theorem mem_periodLattice_iff_flowOf_eq {α : F →L[ℝ] ℝ} {g : B → ℝ} (hg : ContMDiff J 𝓘(ℝ) 2 g)
    (hgα : mvfderiv J g b = α) (x : π ⁻¹' {b}) :
    α ∈ h.periodLattice hσc b ↔ flowOf (σ.hamiltonianVectorField (g ∘ π)) 1 x = x := by
  rw [h.mem_periodLattice_iff_fiberAction_eq hσc b x, Subtype.ext_iff,
    h.coe_fiberAction_eq_flowOf hσc b hg hgα]

/-- *The period lattice in terms of the Hamiltonian flow action of coordinates.* Let
$`\kappa : B \to \mathbb{R}^{\iota}` be smooth, so that the components of $`\kappa \circ \pi` are
Poisson-commuting functions with complete Hamiltonian vector fields, and let {lean}`x` be a point of
the fibre over {lean}`b`. Then the covector $`\alpha = d(v \cdot \kappa)_b` lies in the period
lattice at {lean}`b` exactly when {lean}`v` lies in the stabilizer of {lean}`x` for the Hamiltonian
flow action of $`\kappa \circ \pi`. -/
theorem mem_periodLattice_iff_mem_hamiltonianFlowStabilizer {ι : Type*} [Fintype ι]
    {κ : B → ι → ℝ} (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ)
    (x : π ⁻¹' {b}) (v : ι → ℝ) {α : F →L[ℝ] ℝ} (hα : mvfderiv J (fun c ↦ v ⬝ᵥ κ c) b = α) :
    α ∈ h.periodLattice hσc b ↔
      v ∈ (⟨hσc, hσ⟩ : σ.IsSymplectic).hamiltonianFlowStabilizer (hκ.comp h.contMDiff)
        (h.poissonBracket_comp_apply_eq_zero_of_mdifferentiable (hκ.mdifferentiable (by simp)))
        (h.isCompleteVectorField_hamiltonianVectorField_comp_apply (hκ.of_le (by simp))) x := by
  rw [h.mem_periodLattice_iff_flowOf_eq hσc b (contMDiff_const.dotProduct (hκ.of_le (by simp)))
    hα x, IsSymplectic.mem_hamiltonianFlowStabilizer]
  exact iff_of_eq (congrArg (· = (x : M)) (h.hamiltonianFlowActionComp_apply hσc hκ v x).symm)

/-- The period lattice is the stabilizer of the coordinate flow action, read in dual coordinates. -/
private theorem mem_periodLattice_iff_mem_coordStabilizer {α : F →L[ℝ] ℝ} (x : π ⁻¹' {b}) :
    α ∈ h.periodLattice hσc b ↔ h.dualCoord b α ∈ h.coordStabilizer hσc b x :=
  h.mem_periodLattice_iff_mem_hamiltonianFlowStabilizer hσc b (h.coord_spec b).1 x _
    (h.mvfderiv_dualCoord_dotProduct_coord b α)

/-- Two covectors act alike on a point of the fibre exactly when they differ by an element of the
period lattice. -/
theorem fiberAction_eq_fiberAction_iff {α β : F →L[ℝ] ℝ} (x : π ⁻¹' {b}) :
    h.fiberAction hσc b α x = h.fiberAction hσc b β x ↔ -α + β ∈ h.periodLattice hσc b := by
  let _ := h.fiberAddAction hσc b
  rw [h.periodLattice_eq_stabilizer hσc b x, AddAction.mem_stabilizer_iff, add_vadd,
    neg_vadd_eq_iff, eq_comm, fiberAddAction_vadd, fiberAddAction_vadd]

/-- The dual coordinates map the period lattice onto the stabilizer of a point of the fibre for the
coordinate flow action. -/
private theorem map_dualCoord_periodLattice (x : π ⁻¹' {b}) :
    (h.periodLattice hσc b).map (h.dualCoord b).toContinuousAddEquiv.toAddEquiv.toAddMonoidHom =
      h.coordStabilizer hσc b x := by
  ext v
  rw [AddSubgroup.mem_map_equiv, h.mem_periodLattice_iff_mem_coordStabilizer hσc b x]
  exact iff_of_eq (congrArg (· ∈ _) ((h.dualCoord b).apply_symm_apply v))

/-- The stabilizer of a point of the fibre for the coordinate flow action is discrete. -/
private theorem discreteTopology_coordStabilizer (x : π ⁻¹' {b}) :
    DiscreteTopology (h.coordStabilizer hσc b x) :=
  (⟨hσc, hσ⟩ : σ.IsSymplectic).discreteTopology_hamiltonianFlowStabilizer
    (h.contMDiff_coord_comp b)
    (h.poissonBracket_coord_comp b)
    (h.isCompleteVectorField_coord_comp b)
    (h.isRegularPoint_coord_comp b x.property)

/-- *The period lattice is discrete.* -/
instance discreteTopology_periodLattice : DiscreteTopology (h.periodLattice hσc b) := by
  obtain ⟨x⟩ := (h.isConnected_preimage_singleton b).nonempty.to_subtype
  have := h.discreteTopology_coordStabilizer hσc b x
  -- The dual coordinates embed the period lattice into the discrete stabilizer of `x`.
  exact DiscreteTopology.of_continuous_injective
    (f := fun α : h.periodLattice hσc b ↦ (⟨h.dualCoord b α,
      (h.mem_periodLattice_iff_mem_coordStabilizer hσc b x).1 α.property⟩ : h.coordStabilizer hσc b
          x))
    (((h.dualCoord b).continuous.comp continuous_subtypeVal).subtype_mk _)
    fun _ _ hαβ ↦ Subtype.ext ((h.dualCoord b).injective (congrArg Subtype.val hαβ))

/-- *The period lattice is a full lattice.* The period lattice spans $`T^*_b B`, so with its
discreteness ({name}`discreteTopology_periodLattice`) it is a $`\mathbb{Z}`-lattice in $`T^*_b B`.
Hence the fibre over {lean}`b`, which is homeomorphic to $`T^*_b B / \Lambda_b`
({forward}`quotientPeriodLatticeHomeomorph`), is a torus of dimension $`\dim B`. -/
instance isZLattice_periodLattice : IsZLattice ℝ (h.periodLattice hσc b).toIntSubmodule := by
  obtain ⟨x⟩ := (h.isConnected_preimage_singleton b).nonempty.to_subtype
  have := h.discreteTopology_coordStabilizer hσc b x
  have : IsZLattice ℝ (h.coordStabilizer hσc b x).toIntSubmodule :=
    (⟨hσc, hσ⟩ : σ.IsSymplectic).isZLattice_hamiltonianFlowStabilizer
      (h.contMDiff_coord_comp b)
      (h.poissonBracket_coord_comp b)
      (h.isCompleteVectorField_coord_comp b)
      (h.two_mul_card_eq x)
      (h.isRegularPoint_coord_comp_of_mem_connectedComponentIn b x)
      (by rw [h.connectedComponentIn_coord_comp b x]; exact h.isCompact_preimage_singleton b)
  -- The period lattice is the preimage of the stabilizer of `x` under the dual coordinates.
  have hcomap : (h.periodLattice hσc b).toIntSubmodule =
      ZLattice.comap ℝ (h.coordStabilizer hσc b x).toIntSubmodule (h.dualCoord b).toLinearMap :=
    Submodule.ext fun _ ↦ h.mem_periodLattice_iff_mem_coordStabilizer hσc b x
  refine ⟨?_⟩
  rw [hcomap]
  exact IsZLattice.span_top

/-- *The period lattice has rank $`\dim B`.* -/
theorem finrank_periodLattice :
    finrank ℤ (h.periodLattice hσc b).toIntSubmodule = finrank ℝ F := by
  rw [ZLattice.rank ℝ, (h.dualCoord b).toLinearEquiv.finrank_eq, finrank_fin_fun]

/-! ### The fibre as the torus $`T^*_b B / \Lambda_b` -/

/-- *The fibre over {lean}`b` is the torus $`T^*_b B / \Lambda_b`.* For a point {lean}`x` of the
fibre, the orbit map {lean}`fun α ↦ h.fiberAction hσc b α x` of the action of $`T^*_b B` descends to
a homeomorphism from the quotient of $`T^*_b B` by the period lattice onto the fibre over {lean}`b`.
It is the quotient of the dual coordinates, followed by the identification of the quotient of
$`\mathbb{R}^n` by the stabilizer of {lean}`x` for the coordinate flow action with the connected
component of {lean}`x` in its level, which is the fibre. -/
def quotientPeriodLatticeHomeomorph (x : π ⁻¹' {b}) :
    (F →L[ℝ] ℝ) ⧸ h.periodLattice hσc b ≃ₜ π ⁻¹' {b} :=
  (Homeomorph.ofClass ((h.dualCoord b).toContinuousAddEquiv.quotientCongr _ _
      (h.map_dualCoord_periodLattice hσc b x))).trans <|
    ((⟨hσc, hσ⟩ : σ.IsSymplectic).quotientHamiltonianFlowStabilizerHomeomorph
      (h.contMDiff_coord_comp b)
      (h.poissonBracket_coord_comp b)
      (h.isCompleteVectorField_coord_comp b)
      (h.two_mul_card_eq x)
      (h.isRegularPoint_coord_comp_of_mem_connectedComponentIn b x)).trans <|
    Homeomorph.setCongr (h.connectedComponentIn_coord_comp b x)

/-- The homeomorphism $`T^*_b B / \Lambda_b \simeq_t \pi^{-1}(b)` sends the class of {lean}`α` to
{lean}`h.fiberAction hσc b α x`. -/
@[simp]
theorem quotientPeriodLatticeHomeomorph_mk (x : π ⁻¹' {b}) (α : F →L[ℝ] ℝ) :
    h.quotientPeriodLatticeHomeomorph hσc b x α = h.fiberAction hσc b α x :=
  Subtype.ext <| by
    rw [quotientPeriodLatticeHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply,
      Homeomorph.coe_ofClass, ContinuousAddEquiv.quotientCongr_mk,
      ContinuousLinearEquiv.toContinuousAddEquiv_coe, coe_fiberAction, hamiltonianFlowActionComp]
    -- `Homeomorph.setCongr` does not change the underlying point.
    exact IsSymplectic.coe_quotientHamiltonianFlowStabilizerHomeomorph_mk _ _ _ _ _ _ _

end FiberAction

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
