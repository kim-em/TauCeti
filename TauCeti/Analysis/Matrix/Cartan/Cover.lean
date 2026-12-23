/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Basic
public import TauCeti.Topology.Algebra.Group.CartanLift
public import TauCeti.Topology.Algebra.Star.SelfAdjoint.SimplyConnected
public import TauCeti.Topology.Instances.Matrix.LocallyConvex
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Topology.Algebra.Group.Covering
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan decomposition and Cartan involution of a covering group of
$`\operatorname{GL}(n, \mathbb{k})`

Let $`\pi : G \to \operatorname{GL}(n, \mathbb{k})` be a covering homomorphism of topological
groups, for $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`. The Cartan decomposition homeomorphism
$`U(n) \times \operatorname{Herm}(n) \to \operatorname{GL}(n, \mathbb{k})`,
$`(k, X) \mapsto k \cdot \exp X` ({name}`Matrix.GeneralLinearGroup.unitaryCartanHomeomorph`), lifts
to $`G`: the exponential of Hermitian matrices lifts through $`\pi` to a continuous
$`X \mapsto \widetilde{\exp} X` with $`\widetilde{\exp} 0 = 1`, since the Hermitian matrices form a
real vector space, and $`(k, X) \mapsto k \cdot \widetilde{\exp} X` is a homeomorphism from
$`\pi^{-1}(U(n)) \times \operatorname{Herm}(n)` onto $`G`
({forward}`Matrix.GeneralLinearGroup.coverCartanHomeomorph`).

The Cartan involution $`g \mapsto (g^{\mathsf{H}})^{-1}` of $`\operatorname{GL}(n, \mathbb{k})`
({name}`TauCeti.starInv`) lifts to the continuous involutive automorphism
$`k \cdot \widetilde{\exp} X \mapsto k \cdot (\widetilde{\exp} X)^{-1}` of $`G`, which fixes the
whole preimage $`\pi^{-1}(U(n))` pointwise, kernel included, and has exactly that preimage as its
fixed points ({forward}`Matrix.GeneralLinearGroup.coverCartanInvolution`). It is the only continuous
map $`G \to G` lifting $`g \mapsto (g^{\mathsf{H}})^{-1}` that fixes $`\pi^{-1}(U(n))` pointwise.
When $`\pi` is surjective and $`\pi^{-1}(U(n))` is compact, for instance for a finite cover,
$`\pi^{-1}(U(n))` is a maximal compact subgroup of $`G`, by
{name (scope := "TauCeti.Topology.Algebra.Group.Subgroup")}`Subgroup.maximal_isCompact_comap`
applied to
{name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MaximalCompact")}`Matrix.GeneralLinearGroup.maximal_isCompact_unitarySubgroup`.

These are the global Cartan decomposition and Cartan involution of a finite central cover of a
matrix group, with $`H = \operatorname{GL}(n, \mathbb{k})`; the general mechanism is
{name}`TauCeti.cartanLiftHomeomorph` and {name}`TauCeti.cartanLiftInvolution`.

## Main definitions and results

* {forward}`Matrix.GeneralLinearGroup.coverExp`: the lift of $`X \mapsto \exp X` along a covering
  homomorphism, an instance of {name}`IsCoveringMap.cartanLift`, with
  {forward (full := Matrix.GeneralLinearGroup.map_coverExp)}`map_coverExp`,
  {forward (full := Matrix.GeneralLinearGroup.coverExp_zero)}`coverExp_zero` and the uniqueness
  {forward (full := Matrix.GeneralLinearGroup.eq_coverExp)}`eq_coverExp`.
* {forward}`Matrix.GeneralLinearGroup.coverCartanHomeomorph`: the lifted Cartan decomposition.
* {forward}`Matrix.GeneralLinearGroup.coverCartanInvolution`: the lifted Cartan involution, with the
  formulas
  {forward (full := Matrix.GeneralLinearGroup.coverCartanInvolution_mul_coverExp)}`coverCartanInvolution_mul_coverExp`
  and
  {forward (full := Matrix.GeneralLinearGroup.coverCartanInvolution_coverExp)}`coverCartanInvolution_coverExp`,
  {forward (full := Matrix.GeneralLinearGroup.coverCartanInvolution_symm)}`coverCartanInvolution_symm`,
  {forward (full := Matrix.GeneralLinearGroup.map_coverCartanInvolution)}`map_coverCartanInvolution`,
  {forward (full := Matrix.GeneralLinearGroup.coverCartanInvolution_of_mem_comap)}`coverCartanInvolution_of_mem_comap`,
  {forward (full := Matrix.GeneralLinearGroup.coverCartanInvolution_coverCartanInvolution)}`coverCartanInvolution_coverCartanInvolution`,
  {forward (full := Matrix.GeneralLinearGroup.continuous_coverCartanInvolution)}`continuous_coverCartanInvolution`,
  {forward (full := Matrix.GeneralLinearGroup.coverCartanInvolution_eq_self_iff)}`coverCartanInvolution_eq_self_iff`
  and the uniqueness
  {forward (full := Matrix.GeneralLinearGroup.eq_coverCartanInvolution)}`eq_coverCartanInvolution`.

## References

* Anthony W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 2 (Theorem 6.31, the Cartan decomposition on the
  group level).
-/

public section

noncomputable section

namespace Matrix.GeneralLinearGroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-! ### Lifting along a covering homomorphism -/

section Cover

variable {G : Type*} [Group G] [TopologicalSpace G] {π : G →* GL n 𝕜}

/-- The lift $`\widetilde{\exp}` of the exponential $`X \mapsto \exp X` of Hermitian matrices along
a covering homomorphism {lean}`π : G →* GL n 𝕜`, normalized by $`\widetilde{\exp} 0 = 1`. -/
def coverExp (hcov : IsCoveringMap π) : selfAdjoint (Matrix n n 𝕜) → G :=
  hcov.cartanLift (unitaryCartanHomeomorph n 𝕜) (x₀ := 0) <| Units.ext <| by
    simp [val_unitaryCartanHomeomorph_apply]

variable (hcov : IsCoveringMap π)

/-- The lifted exponential is continuous. -/
theorem continuous_coverExp : Continuous (coverExp hcov) :=
  hcov.continuous_cartanLift _

/-- The lifted exponential sends $`0` to $`1`. -/
@[simp]
theorem coverExp_zero : coverExp hcov 0 = 1 :=
  hcov.cartanLift_eq_one _

/-- The lifted exponential lies over $`\exp X`. -/
@[simp]
theorem map_coverExp (X : selfAdjoint (Matrix n n 𝕜)) :
    π (coverExp hcov X) = unitaryCartanHomeomorph n 𝕜 (1, X) :=
  hcov.map_cartanLift _ X

/-- The lifted exponential lies over $`\exp X`, as matrices. -/
theorem val_map_coverExp (X : selfAdjoint (Matrix n n 𝕜)) :
    (π (coverExp hcov X) : Matrix n n 𝕜) = NormedSpace.exp (X : Matrix n n 𝕜) := by
  simp [val_unitaryCartanHomeomorph_apply]

/-- *Uniqueness of the lifted exponential.* A continuous lift {lean}`ε` of $`X \mapsto \exp X` along
{lean}`π` with {lean}`ε 0 = 1` is {name}`coverExp`. -/
theorem eq_coverExp {ε : selfAdjoint (Matrix n n 𝕜) → G} (hεc : Continuous ε) (hε₀ : ε 0 = 1)
    (hε : ∀ X, (π (ε X) : Matrix n n 𝕜) = NormedSpace.exp (X : Matrix n n 𝕜)) :
    ε = coverExp hcov :=
  hcov.eq_cartanLift _ hεc hε₀ fun X ↦ Units.ext <| by simp [hε]

variable [IsTopologicalGroup G]

/-- *The Cartan decomposition of a covering group of {lean}`GL n 𝕜`.* For a covering homomorphism
{lean}`π : G →* GL n 𝕜`, the map $`(k, X) \mapsto k \cdot \widetilde{\exp} X` is a homeomorphism
from the product of $`\pi^{-1}(U(n))` and the Hermitian matrices onto {lean}`G`. -/
def coverCartanHomeomorph :
    (unitarySubgroup (GL n 𝕜)).comap π × selfAdjoint (Matrix n n 𝕜) ≃ₜ G :=
  TauCeti.cartanLiftHomeomorph π (unitaryCartanHomeomorph n 𝕜) (coverExp hcov)
    unitaryCartanHomeomorph_apply_eq_mul (map_coverExp hcov) hcov.continuous
    (continuous_coverExp hcov)

/-- The lifted Cartan decomposition sends $`(k, X)` to $`k \cdot \widetilde{\exp} X`. -/
@[simp]
theorem coverCartanHomeomorph_apply
    (p : (unitarySubgroup (GL n 𝕜)).comap π × selfAdjoint (Matrix n n 𝕜)) :
    coverCartanHomeomorph hcov p = p.1 * coverExp hcov p.2 :=
  TauCeti.cartanLiftHomeomorph_apply _ _ _ _ p

/-- The Hermitian coordinate of {lean}`g` in the lifted Cartan decomposition is that of {lean}`π g`.
-/
@[simp]
theorem coverCartanHomeomorph_symm_apply_snd (g : G) :
    ((coverCartanHomeomorph hcov).symm g).2 = ((unitaryCartanHomeomorph n 𝕜).symm (π g)).2 :=
  TauCeti.cartanLiftHomeomorph_symm_apply_snd _ _ _ _ g

/-- The $`\pi^{-1}(U(n))`-coordinate of {lean}`g` in the lifted Cartan decomposition is
$`g \cdot (\widetilde{\exp} X)^{-1}`, for $`X` the Hermitian coordinate of {lean}`π g`. -/
@[simp]
theorem coe_coverCartanHomeomorph_symm_apply_fst (g : G) :
    (((coverCartanHomeomorph hcov).symm g).1 : G) =
      g * (coverExp hcov ((unitaryCartanHomeomorph n 𝕜).symm (π g)).2)⁻¹ :=
  TauCeti.coe_cartanLiftHomeomorph_symm_apply_fst _ _ _ _ g

/-- *The Cartan involution of a covering group of {lean}`GL n 𝕜`*: the continuous involutive
automorphism $`k \cdot \widetilde{\exp} X \mapsto k \cdot (\widetilde{\exp} X)^{-1}`, lifting
$`g \mapsto (g^{\mathsf{H}})^{-1}` and fixing $`\pi^{-1}(U(n))` pointwise. -/
def coverCartanInvolution : G ≃* G :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution π (unitaryCartanHomeomorph n 𝕜) (coverExp hcov)
    unitaryCartanHomeomorph_apply_eq_mul (map_coverExp hcov) hcov.continuous
    (continuous_coverExp hcov) (coverExp_zero hcov) (TauCeti.starInv (GL n 𝕜)).toMonoidHom
    starInv_mul_unitaryCartanHomeomorph

/-- The lifted Cartan involution sends $`k \cdot \widetilde{\exp} X` to
$`k \cdot (\widetilde{\exp} X)^{-1}`, for {lean}`k` over $`U(n)`.
-/
@[simp]
theorem coverCartanInvolution_mul_coverExp (k : (unitarySubgroup (GL n 𝕜)).comap π)
    (X : selfAdjoint (Matrix n n 𝕜)) :
    coverCartanInvolution hcov (k * coverExp hcov X) = k * (coverExp hcov X)⁻¹ :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_mul_cartanLift _ _ _ _ _ _ _ k X

/-- The lifted Cartan involution sends $`\widetilde{\exp} X` to $`(\widetilde{\exp} X)^{-1}`. -/
@[simp]
theorem coverCartanInvolution_coverExp (X : selfAdjoint (Matrix n n 𝕜)) :
    coverCartanInvolution hcov (coverExp hcov X) = (coverExp hcov X)⁻¹ :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_cartanLift _ _ _ _ _ _ _ X

/-- The lifted Cartan involution is its own inverse. -/
@[simp]
theorem coverCartanInvolution_symm :
    (coverCartanInvolution hcov).symm = coverCartanInvolution hcov :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_symm _ _ _ _ _ _ _

/-- The lifted Cartan involution lifts $`g \mapsto (g^{\mathsf{H}})^{-1}`. -/
@[simp]
theorem map_coverCartanInvolution (g : G) :
    π (coverCartanInvolution hcov g) = (star (π g))⁻¹ :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  (TauCeti.map_cartanLiftInvolution _ _ _ _ _ _ _ g).trans (TauCeti.starInv_apply _)

/-- The lifted Cartan involution fixes $`\pi^{-1}(U(n))` pointwise, including the kernel of
{lean}`π`. -/
theorem coverCartanInvolution_of_mem_comap {k : G} (hk : k ∈ (unitarySubgroup (GL n 𝕜)).comap π) :
    coverCartanInvolution hcov k = k :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_of_mem_comap _ _ _ _ _ _ _ hk

/-- The lifted Cartan involution is continuous. -/
theorem continuous_coverCartanInvolution : Continuous (coverCartanInvolution hcov) :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.continuous_cartanLiftInvolution _ _ _ _ _ _ _

/-- The lifted Cartan involution is involutive. -/
@[simp]
theorem coverCartanInvolution_coverCartanInvolution (g : G) :
    coverCartanInvolution hcov (coverCartanInvolution hcov g) = g :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_cartanLiftInvolution _ _ _ _ _ _ _ g

/-- The fixed points of the lifted Cartan involution are exactly $`\pi^{-1}(U(n))`. -/
theorem coverCartanInvolution_eq_self_iff (g : G) :
    coverCartanInvolution hcov g = g ↔ g ∈ (unitarySubgroup (GL n 𝕜)).comap π :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_eq_self_iff _ _ _ _ _ _ _
    (fun h hh ↦ (TauCeti.mem_unitarySubgroup_iff_starInv_eq h).2 hh) g

/-- *Uniqueness of the lifted Cartan involution.* A continuous map $`G \to G` lifting
$`g \mapsto (g^{\mathsf{H}})^{-1}` that fixes $`\pi^{-1}(U(n))` pointwise is
{name}`coverCartanInvolution`. -/
theorem eq_coverCartanInvolution {θ : G → G} (hθc : Continuous θ)
    (hθπ : ∀ g, π (θ g) = (star (π g))⁻¹)
    (hθK : ∀ k ∈ (unitarySubgroup (GL n 𝕜)).comap π, θ k = k) :
    θ = coverCartanInvolution hcov :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.eq_cartanLiftInvolution _ _ _ _ _ _ _ hθc
    (fun g ↦ (hθπ g).trans (TauCeti.starInv_apply _).symm) hθK

end Cover

end Matrix.GeneralLinearGroup
