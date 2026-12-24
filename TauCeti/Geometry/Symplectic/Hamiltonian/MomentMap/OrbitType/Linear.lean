/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
import TauCeti.GroupTheory.GroupAction.Stabilizer.DistribMulAction
import TauCeti.GroupTheory.GroupAction.Stabilizer.GroupWithZero
import scripts.DocRoles

set_option doc.verso true

/-!
# The frontier condition at the fixed piece of a linear symplectic representation

Let a group $`K` act smoothly and linearly on a finite-dimensional real symplectic vector space
$`(V, \omega)` by linear symplectomorphisms, with quadratic momentum map
$`\mu(v)(\xi) = \tfrac{1}{2} \omega(\xi_V v, v)`
({name}`TauCeti.SymplecticForm.linearActionMomentMap`). This is the local model of singular
reduction: for a proper Hamiltonian action of $`G` and a point $`p` with stabilizer $`K = G_p`, a
neighbourhood of the image of $`p` in the reduced space is isomorphic to a neighbourhood of the
image of $`0` in the reduction at zero, $`\mu^{-1}(0) / K`, of the symplectic slice $`V` at $`p` by
the linear action of $`K`. The strata there come from the orbit-type pieces
$`\{v \mid \mu(v) = 0 \land K_v = L\}` of the zero level.

This file proves the frontier condition at the most singular of these pieces. The points of the zero
level with stabilizer all of $`K` are exactly the fixed vectors $`V^K`
({forward (full := TauCeti.SymplecticForm.setOf_linearActionMomentMap_eq_zero_and_stabilizer_eq_top)}`setOf_linearActionMomentMap_eq_zero_and_stabilizer_eq_top`),
and $`V^K` lies in the closure of every orbit-type piece of the zero level:

$`V^K \subseteq \overline{\{w \mid \mu(w) = 0 \land K_w = K_v\}}` for every $`v` with $`\mu(v) = 0`

({forward (full := TauCeti.SymplecticForm.fixedPoints_subset_closure_setOf_linearActionMomentMap_eq_zero_and_stabilizer_eq)}`fixedPoints_subset_closure_setOf_linearActionMomentMap_eq_zero_and_stabilizer_eq`).

The pieces are cones over the fixed vectors. For a fixed vector $`u` and a real $`t \ne 0`,

* $`\mu(u + t v) = t^2 \mu(v)`
  ({name (full := TauCeti.SymplecticForm.linearActionMomentMap_add_smul_of_mem_fixedPoints)}`linearActionMomentMap_add_smul_of_mem_fixedPoints`),
  because $`\mu` is homogeneous of degree two and does not change when a vector killed by every
  $`\xi_V` is added;
* $`K_{u + t v} = K_v`, because $`K_{u + w} = K_w`
  ({name}`MulAction.stabilizer_add_eq_right_of_mem_fixedPoints`) and $`K_{t v} = K_v`
  ({name}`MulAction.stabilizer_smul_eq_right₀`),

so $`v \mapsto u + t v` preserves each orbit-type piece of the zero level
({forward (full := TauCeti.SymplecticForm.linearActionMomentMap_add_smul_eq_zero_and_stabilizer_eq_iff)}`linearActionMomentMap_add_smul_eq_zero_and_stabilizer_eq_iff`),
and as $`t` tends to zero it moves each point of a piece to $`u` within that piece.

Unless stated otherwise, the names above are in the namespace {name}`TauCeti.SymplecticForm`.

## Main results

* {forward (full := TauCeti.SymplecticForm.setOf_linearActionMomentMap_eq_zero_and_stabilizer_eq_top)}`setOf_linearActionMomentMap_eq_zero_and_stabilizer_eq_top`:
  the piece of the zero level with stabilizer $`K` is $`V^K`.
* {forward (full := TauCeti.SymplecticForm.linearActionMomentMap_add_smul_eq_zero_and_stabilizer_eq_iff)}`linearActionMomentMap_add_smul_eq_zero_and_stabilizer_eq_iff`:
  the orbit-type pieces of the zero level are invariant under $`v \mapsto u + t v` for $`u \in V^K`
  and $`t \ne 0`.
* {forward (full := TauCeti.SymplecticForm.fixedPoints_subset_closure_setOf_linearActionMomentMap_eq_zero_and_stabilizer_eq)}`fixedPoints_subset_closure_setOf_linearActionMomentMap_eq_zero_and_stabilizer_eq`:
  the frontier condition at the fixed piece.

## References

* L. Bates and E. Lerman, _Proper group actions and symplectic stratified spaces_, Pacific J.
  Math. 181 (1997), 201–229, Proposition 13 and Theorem 15 (near a point, the reduced space is
  locally the reduction at zero of the symplectic slice by the stabilizer) and the proof of
  Corollary 14 (the piece of the most singular orbit type is modelled on the fixed vectors of the
  slice).
* R. Sjamaar and E. Lerman, _Stratified symplectic spaces and reduction_, Ann. of Math. (2) 134
  (1991), 375–422 (the stratification of the reduced space by orbit type).
-/

public section

open MulAction Filter Topology
open scoped Manifold

namespace TauCeti.SymplecticForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) 1 K V]
  (ω : SymplecticForm V)

/-- *The orbit-type pieces of the zero level are cones over the fixed vectors.* For a vector
{lean}`u` fixed by {lean}`K` and $`t \ne 0`, the map $`v \mapsto u + t v` preserves the piece
$`\{v \mid \mu(v) = 0 \land K_v = L\}` of the zero level, for every subgroup {lean}`L`. -/
theorem linearActionMomentMap_add_smul_eq_zero_and_stabilizer_eq_iff
    (hω : ∀ (g : K) (u w : V), ω (g • u) (g • w) = ω u w) {u : V} (hu : u ∈ fixedPoints K V)
    {t : ℝ} (ht : t ≠ 0) (v : V) (L : Subgroup K) :
    (linearActionMomentMap I K ω (u + t • v) = 0 ∧ stabilizer K (u + t • v) = L) ↔
      (linearActionMomentMap I K ω v = 0 ∧ stabilizer K v = L) := by
  rw [ω.linearActionMomentMap_add_smul_of_mem_fixedPoints hω hu,
    smul_eq_zero_iff_right (pow_ne_zero 2 ht), stabilizer_add_eq_right_of_mem_fixedPoints hu,
    stabilizer_smul_eq_right₀ ht]

omit [FiniteDimensional ℝ V] in
/-- *The fixed piece of the zero level.* The points of the zero level of the quadratic momentum
map whose stabilizer is all of {lean}`K` are the vectors fixed by {lean}`K`. -/
theorem setOf_linearActionMomentMap_eq_zero_and_stabilizer_eq_top :
    {v | linearActionMomentMap I K ω v = 0 ∧ stabilizer K v = ⊤} = fixedPoints K V := by
  ext v
  constructor
  · rintro ⟨-, hv⟩
    exact mem_fixedPoints.2 fun g ↦ mem_stabilizer_iff.1 ((Subgroup.eq_top_iff' _).1 hv g)
  · intro hv
    exact ⟨ω.linearActionMomentMap_eq_zero_of_mem_fixedPoints hv,
      (Subgroup.eq_top_iff' _).2 fun g ↦ mem_stabilizer_iff.2 (mem_fixedPoints.1 hv g)⟩

/-- *The frontier condition at the fixed piece.* Every vector fixed by {lean}`K` lies in the closure
of each orbit-type piece of the zero level of the quadratic momentum map: if $`\mu(v) = 0`, then
$`V^K \subseteq \overline{\{w \mid \mu(w) = 0 \land K_w = K_v\}}`. -/
theorem fixedPoints_subset_closure_setOf_linearActionMomentMap_eq_zero_and_stabilizer_eq
    (hω : ∀ (g : K) (u w : V), ω (g • u) (g • w) = ω u w) {v : V}
    (hv : linearActionMomentMap I K ω v = 0) :
    fixedPoints K V ⊆
      closure {w | linearActionMomentMap I K ω w = 0 ∧ stabilizer K w = stabilizer K v} := by
  intro u hu
  have hlim : Tendsto (fun t : ℝ ↦ u + t • v) (𝓝[≠] 0) (𝓝 u) := by
    have hc : Continuous fun t : ℝ ↦ u + t • v := by fun_prop
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa using hc.tendsto 0
  exact mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦
    (ω.linearActionMomentMap_add_smul_eq_zero_and_stabilizer_eq_iff hω hu ht v _).2 ⟨hv, rfl⟩)

end TauCeti.SymplecticForm
