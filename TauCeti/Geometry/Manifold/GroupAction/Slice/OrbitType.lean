/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.OrbitType
public import TauCeti.Geometry.Manifold.GroupAction.Slice.Prescribed

import TauCeti.Geometry.Lie.Subgroup.Conjugate
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
import TauCeti.Topology.Algebra.GroupAction.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Orbit types of proper actions

Let a finite-dimensional real Lie group $`G` act smoothly and properly on a finite-dimensional
manifold $`M` without boundary. This file proves the local facts about stabilizers on which the
decomposition of $`M` by orbit types rests, and describes the orbit-type pieces of the orbit space.

* *Nearby stabilizers are subconjugate.* Every point $`x` has an open $`G`-invariant neighbourhood
  $`U` such that the stabilizer of every point of $`U` is conjugate to a subgroup of the stabilizer
  $`G_x`: each orbit through $`U` meets the set of points $`y` with $`G_y \le G_x`
  ({forward}`ProperSMul.exists_isOpen_forall_exists_stabilizer_smul_le`). The conjugating element
  can be chosen to move the point into any prescribed neighbourhood $`N` of $`x`, at the price of
  shrinking $`U` ({forward}`ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le`).
* *Points of a given stabilizer are open in its fixed set.* If $`G_x = K`, then every point $`y`
  near $`x` fixed by $`K` has stabilizer exactly $`K`
  ({forward}`ProperSMul.eventually_stabilizer_eq_of_le`). So the set $`M_K = \{y \mid G_y = K\}` is
  open in the fixed-point set $`M^K` of $`K`
  ({forward}`ProperSMul.isOpen_preimage_setOf_stabilizer_eq`).
* *The orbit-type pieces of the orbit space.* For a $`G`-invariant subset $`S` of $`M`, such as a
  level set of a moment map over a coadjoint orbit, let $`S_K = \{y \in S \mid G_y = K\}`, on which
  the normalizer $`N(K)` of $`K` acts. The map $`S_K / N(K) \to M / G` is a topological embedding
  ({forward}`SubMulAction.isEmbedding_orbitRelQuotientMap_stabilizerEq`), whose image is the piece
  of orbit type $`(K)` of $`S / G`, the orbits of the points of $`S` with stabilizer conjugate to
  $`K`. It is injective because an element of $`G` carrying a point of $`S_K` into $`S_K` normalizes
  $`K` ({module}`TauCeti.Algebra.GroupAction.OrbitRelQuotient.OrbitType`). It is an embedding
  because a point of $`S` near a point $`x \in S_K` whose stabilizer is conjugate to $`K` has a
  translate near $`x` with stabilizer contained in $`K`, hence equal to $`K`: a compact subgroup of
  a Lie group is not conjugate to a proper subgroup of itself. For a moment-map level
  $`S = \mu^{-1}(O)` this identifies the orbit-type pieces of the singular reduced space
  $`\mu^{-1}(O) / G` with the orbit spaces $`S_K / N(K)`, on which the Weyl group $`N(K) / K` acts
  freely ({name}`SubMulAction.stabilizer_stabilizerEq`).

The sets $`M_K`, and the orbit-type sets $`M_K = G \cdot M_K` of the points whose stabilizer is
conjugate to $`K`, are the pieces of the orbit-type decomposition of $`M` and of the stratification
of the orbit space $`M / G`; for a Hamiltonian action the strata of the singular reduced spaces are
built from their intersections with the levels of the moment map.

*Proof of the first fact.* Let $`K = G_x`, compact by properness and a Lie group by the
closed-subgroup theorem. Take a complement $`V` of the orbit tangent space $`\mathfrak{g} \cdot x`
in $`T_x M` invariant under the tangent representation $`k \mapsto dk_x` of $`K`, on which this
representation of the Lie group $`K` is smooth
({name}`TauCeti.exists_contMDiffSMul_isCompl_orbitTangent_of_isCompact_stabilizer`). So the slice
theorem with prescribed linear slice
({name}`TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq`) gives a
smooth $`K`-equivariant $`\iota : V \to M` with $`\iota 0 = x` and a $`K`-invariant open
neighbourhood $`W` of $`0` such that $`[g, v] \mapsto g \cdot \iota v` is a diffeomorphism from
$`G \times_K W` onto the open $`G`-invariant set $`U = G \cdot \iota(W)`. If
$`h \cdot \iota v = \iota v` with $`v \in W`, then $`[h, v]` and $`[1, v]` have the same image, so
they are equal in $`G \times_K W`, which forces $`h \in K`. Hence $`G_{\iota v} \le K`
({name}`TauCeti.BalancedProduct.stabilizer_eq_map_subtype_stabilizer`), and every $`y \in U` is a
translate $`g \cdot \iota v`.

For the second statement, let $`y` be near $`x` with $`K \le G_y`, where $`K = G_x`. By the first,
some $`g` has $`g G_y g^{-1} = G_{g \cdot y} \le K`, so $`g K g^{-1} \le K`. A compact subgroup of a
Lie group containing a conjugate of itself equals that conjugate
({name}`TauCeti.Lie.map_conj_eq_of_map_conj_le`), so $`g K g^{-1} = K`, and then
$`g G_y g^{-1} \le g K g^{-1}` gives $`G_y \le K`.

## Main results

* {forward}`ProperSMul.exists_isOpen_forall_exists_stabilizer_smul_le`: an open invariant
  neighbourhood of $`x` on which every stabilizer is conjugate to a subgroup of $`G_x`.
* {forward}`ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le`: the same, with the
  conjugating element moving the point into a prescribed neighbourhood of $`x`.
* {forward}`ProperSMul.eventually_exists_stabilizer_smul_le`: the same as an eventual statement at
  $`x`.
* {forward}`ProperSMul.eventually_stabilizer_eq_of_le`: near $`x`, a point fixed by $`G_x` has
  stabilizer $`G_x`.
* {forward}`ProperSMul.isOpen_preimage_setOf_stabilizer_eq`: the points with stabilizer $`K` form an
  open subset of the fixed-point set of $`K`.
* {forward}`SubMulAction.isEmbedding_orbitRelQuotientMap_stabilizerEq`: for a $`G`-invariant subset
  $`S`, the map $`S_K / N(K) \to M / G` is a topological embedding onto the piece of orbit type
  $`(K)` of $`S / G`.

## References

* G. E. Bredon, _Introduction to Compact Transformation Groups_, Academic Press, 1972, Chapter II
  (tubes and slices, and the isotropy groups of points near an orbit).
* J. J. Duistermaat and J. A. C. Kolk, _Lie Groups_, Universitext, Springer, 2000, Chapter 2
  (proper actions, slices and orbit types).
* L. Bates and E. Lerman, _Proper group actions and symplectic stratified spaces_, Pacific J. Math.
  181 (1997), 201–229, Section 2.
* E. Lerman and R. Sjamaar, _Stratified symplectic spaces and reduction_, Ann. of Math. (2) 134
  (1991), 375–422, Section 2 (the pieces $`(\mu^{-1}(0) \cap M_K) / N(K)` of a singular reduced
  space).
-/

public section

open Function Set Filter Manifold MulAction Module
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section Tube

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G}
  {Z : Type*} [MulAction K Z] [TopologicalSpace Z] [ContinuousConstSMul K Z]
  {M : Type*} [TopologicalSpace M] [MulAction G M]

/-- *Small tubes inside a tube.* Let {lean}`e` be an open partial homeomorphism from $`G \times_K Z`
into {lean}`M` acting as $`[g, z] \mapsto g \cdot \iota z` on its source $`G \times_K W`, for an
open set {lean}`W`, as on the tube of the slice theorem. For $`z_0 \in W` and a neighbourhood
{lean}`N` of {lean}`ι z₀`, the point {lean}`ι z₀` has an open {lean}`G`-invariant neighbourhood
$`U`, the image of a smaller tube, every point of which has a translate in {lean}`N` with stabilizer
contained in {lean}`K`. -/
private theorem exists_isOpen_forall_exists_smul_mem_stabilizer_le_of_tube
    (ι : Z →ₑ[((↑) : K → G)] M) (hι : Continuous ι) {W : Set Z} (hW : IsOpen W)
    (e : OpenPartialHomeomorph (BalancedProduct K K.RightTranslation Z) M)
    (he : ⇑e = BalancedProduct.liftRightTranslation ι)
    (hsource : e.source = {y | ∃ g, ∃ z ∈ W, y = BalancedProduct.mk K (K.toRightTranslation g) z})
    {z₀ : Z} (hz₀ : z₀ ∈ W) {N : Set M} (hN : N ∈ 𝓝 (ι z₀)) :
    ∃ U : Set M, IsOpen U ∧ ι z₀ ∈ U ∧ (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧
      ∀ y ∈ U, ∃ g : G, g • y ∈ N ∧ stabilizer G (g • y) ≤ K := by
  have hinj : InjOn (BalancedProduct.liftRightTranslation ι)
      {y | ∃ g, ∃ z ∈ W, y = BalancedProduct.mk K (K.toRightTranslation g) z} :=
    he ▸ hsource ▸ e.injOn
  -- Shrink the slice to the points `z` with `ι z` in the interior of `N`.
  set W' := W ∩ ι ⁻¹' interior N
  have hW' : IsOpen W' := hW.inter (isOpen_interior.preimage hι)
  -- The tube `G • ι(W')` is the image under `e` of the open set `G ×_K W'` of its source.
  set B := {y | ∃ g, ∃ z ∈ W', y = BalancedProduct.mk K (K.toRightTranslation g) z}
  have hBs : B ⊆ e.source := by
    rw [hsource]
    rintro _ ⟨g, z, hz, rfl⟩
    exact ⟨g, z, hz.1, rfl⟩
  refine ⟨e '' B, e.isOpen_image_of_subset_source
    (BalancedProduct.isOpen_setOf_exists_mk_toRightTranslation hW') hBs, ?_, ?_, ?_⟩
  · refine ⟨_, ⟨1, z₀, ⟨hz₀, mem_interior_iff_mem_nhds.mpr hN⟩, rfl⟩, ?_⟩
    rw [he, BalancedProduct.liftRightTranslation_mk, one_smul]
  · rintro g' _ ⟨_, ⟨g, z, hz, rfl⟩, rfl⟩
    refine ⟨_, ⟨g' * g, z, hz, rfl⟩, ?_⟩
    rw [he, BalancedProduct.liftRightTranslation_mk, BalancedProduct.liftRightTranslation_mk,
      mul_smul]
  · -- A point `g • ι z` of the tube is carried by `g⁻¹` to `ι z ∈ N`, whose stabilizer lies in
    -- `K`.
    rintro _ ⟨_, ⟨g, z, hz, rfl⟩, rfl⟩
    refine ⟨g⁻¹, ?_, ?_⟩ <;>
      rw [he, BalancedProduct.liftRightTranslation_mk, inv_smul_smul]
    · exact interior_subset hz.2
    · rw [BalancedProduct.stabilizer_eq_map_subtype_stabilizer ι hinj hz.1]
      exact Subgroup.map_subtype_le _

end Tube

section Proper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]

variable (I I')

include I I' in
/-- *Stabilizers of a proper action near a point are subconjugate to its stabilizer, through nearby
points.* Let {lean}`N` be a neighbourhood of a point {lean}`x` of a proper smooth action of a
finite-dimensional real Lie group. Then {lean}`x` has an open {lean}`G`-invariant neighbourhood $`U`
such that every orbit through $`U` contains a point of {lean}`N` whose stabilizer is contained in
$`G_x`: the stabilizer of every point of $`U` is conjugate to a subgroup of $`G_x` by an element
moving that point into {lean}`N`. -/
theorem _root_.ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le (x : M)
    {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧
      ∀ y ∈ U, ∃ g : G, g • y ∈ N ∧ stabilizer G (g • y) ≤ stabilizer G x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  set K := stabilizer G x
  have hKc : IsCompact (K : Set G) := ProperSMul.isCompact_stabilizer x
  have : IsClosed (K : Set G) := hKc.isClosed
  -- The stabilizer is a compact Lie group, with the structure of the closed-subgroup theorem.
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hKc.isClosed
  let _ := d.chartedSpace
  have := d.lieGroup
  have : ContMDiffSMul 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I ∞ K G :=
    d.contMDiffSMul
  -- A complement `V` of the orbit tangent space, on which `K` acts smoothly and linearly by the
  -- restricted tangent representation.
  obtain ⟨V, _, _, hVc, hVK⟩ :=
    exists_contMDiffSMul_isCompl_orbitTangent_of_isCompact_stabilizer (I' := I') I hKc
      (F := (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)
  have : ContinuousSMul K V :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule))
      (I' := 𝓘(ℝ, V)) ∞
  -- The slice theorem for the linear slice `V ⊆ T_x M`.
  let _ := BalancedProduct.rightTranslationChartedSpace K V I 𝓘(ℝ, V)
    (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  obtain ⟨ι, W, Φ, hι, hι0, -, hW, h0W, -, hΦ, hsource, -, -, -⟩ :=
    BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq (I := I)
      (K := K) (F := (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) (p := x) rfl
      V.subtypeL Subtype.val_injective hVc hVK
  obtain ⟨U, hU, hxU, hUG, hstab⟩ := exists_isOpen_forall_exists_smul_mem_stabilizer_le_of_tube ι
    hι.continuous hW Φ.toOpenPartialHomeomorph hΦ hsource h0W (hι0.symm ▸ hN)
  exact ⟨U, hU, hι0 ▸ hxU, hUG, hstab⟩

include I I' in
/-- *Stabilizers of a proper action near a point are subconjugate to its stabilizer.* Every
point {lean}`x` of a proper smooth action of a finite-dimensional real Lie group has an open
{lean}`G`-invariant neighbourhood $`U` such that every orbit through $`U` contains a point whose
stabilizer is contained in $`G_x`: the stabilizer of every point of $`U` is conjugate to a subgroup
of $`G_x`. -/
theorem _root_.ProperSMul.exists_isOpen_forall_exists_stabilizer_smul_le (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧
      ∀ y ∈ U, ∃ g : G, stabilizer G (g • y) ≤ stabilizer G x := by
  obtain ⟨U, hU, hxU, hUG, hstab⟩ :=
    ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le I I' (G := G) x
      univ_mem
  exact ⟨U, hU, hxU, hUG, fun y hy ↦ (hstab y hy).imp fun _ hg ↦ hg.2⟩

include I I' in
/-- *Stabilizers of a proper action near a point are subconjugate to its stabilizer.* Near
every point {lean}`x` of a proper smooth action of a finite-dimensional real Lie group, the orbit of
every point contains a point whose stabilizer is contained in $`G_x`. -/
theorem _root_.ProperSMul.eventually_exists_stabilizer_smul_le (x : M) :
    ∀ᶠ y in 𝓝 x, ∃ g : G, stabilizer G (g • y) ≤ stabilizer G x := by
  obtain ⟨U, hU, hxU, -, hstab⟩ :=
    ProperSMul.exists_isOpen_forall_exists_stabilizer_smul_le I I' (G := G) x
  exact eventually_of_mem (hU.mem_nhds hxU) hstab

include I I' in
/-- *Near a point, the points fixed by its stabilizer have the same stabilizer.* For a proper
smooth action of a finite-dimensional real Lie group, every point $`y` near {lean}`x` with
$`G_x \le G_y` has $`G_y = G_x`. -/
theorem _root_.ProperSMul.eventually_stabilizer_eq_of_le (x : M) :
    ∀ᶠ y in 𝓝 x, stabilizer G x ≤ stabilizer G y → stabilizer G y = stabilizer G x := by
  filter_upwards [ProperSMul.eventually_exists_stabilizer_smul_le I I' (G := G) x]
    with y ⟨g, hg⟩ hle
  rw [stabilizer_smul_eq_stabilizer_map_conj] at hg
  -- `g G_x g⁻¹ ≤ g G_y g⁻¹ ≤ G_x`, so `g G_x g⁻¹ = G_x`.
  have hconj := Lie.map_conj_eq_of_map_conj_le (I := I)
    (ProperSMul.isCompact_stabilizer (G := G) x) g ((Subgroup.map_mono hle).trans hg)
  refine le_antisymm ?_ hle
  rw [← Subgroup.map_le_map_iff_of_injective (f := (MulAut.conj g).toMonoidHom)
    (MulAut.conj g).injective, hconj]
  exact hg

include I I' in
/-- *The points with a given stabilizer are open in its fixed set.* For a proper smooth action of a
finite-dimensional real Lie group and a subgroup {lean}`K`, the points whose stabilizer is exactly
{lean}`K` form an open subset of the set of points fixed by {lean}`K`. -/
theorem _root_.ProperSMul.isOpen_preimage_setOf_stabilizer_eq (K : Subgroup G) :
    IsOpen ((↑) ⁻¹' {y : M | stabilizer G y = K} : Set (fixedPoints K M)) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨y, hy⟩ (hyK : stabilizer G y = K)
  -- A point fixed by `K` has stabilizer containing `K`.
  have hfix (z : fixedPoints K M) : K ≤ stabilizer G (z : M) := fun k hk ↦
    mem_stabilizer_iff.mpr (z.property ⟨k, hk⟩)
  have h := (continuous_subtypeVal.tendsto (⟨y, hy⟩ : fixedPoints K M)).eventually
    (ProperSMul.eventually_stabilizer_eq_of_le I I' (G := G) y)
  filter_upwards [h] with z hz
  rw [mem_preimage, mem_ofPred_eq, hz (hyK ▸ hfix z), hyK]

include I I' in
/-- *The orbit-type pieces of the orbit space of a proper action.* Let {lean}`S` be a
{lean}`G`-invariant subset of {lean}`M` and {lean}`K` a subgroup of {lean}`G`, and let $`S_K` be the
points of {lean}`S` whose stabilizer is exactly {lean}`K`, on which the normalizer $`N(K)` of
{lean}`K` acts. Then the map $`S_K / N(K) \to M / G`, sending the $`N(K)`-orbit of a point to its
{lean}`G`-orbit, is a topological embedding. Its image consists of the orbits of the points of
{lean}`S` whose stabilizer is conjugate to {lean}`K`
({name}`SubMulAction.preimage_range_orbitRelQuotientMap_stabilizerEq`), so the piece of orbit type
$`(K)` of $`S / G`, with the topology of $`M / G`, is homeomorphic to $`S_K / N(K)`. -/
theorem _root_.SubMulAction.isEmbedding_orbitRelQuotientMap_stabilizerEq (S : SubMulAction G M)
    (K : Subgroup G) : Topology.IsEmbedding (S.stabilizerEq K).orbitRelQuotientMap := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  refine (S.stabilizerEq K).isEmbedding_orbitRelQuotientMap
    (fun _ _ hy hgy ↦ SubMulAction.mem_normalizer_of_smul_mem_stabilizerEq hy hgy)
    fun s hs O hO ↦ ?_
  replace hs := SubMulAction.mem_stabilizerEq.mp hs
  have hKc : IsCompact (K : Set G) := hs.2 ▸ ProperSMul.isCompact_stabilizer s
  -- Near `s`, every orbit meets `O` in a point whose stabilizer is contained in `G_s = K`.
  obtain ⟨U, hU, hsU, -, hstab⟩ :=
    ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le I I' (G := G) s hO
  filter_upwards [hU.mem_nhds hsU] with y hy ⟨g₀, hg₀⟩
  obtain ⟨hg₀S, hg₀K⟩ := SubMulAction.mem_stabilizerEq.mp hg₀
  obtain ⟨g, hgO, hg⟩ := hstab y hy
  -- `g • y` is a translate of `g₀ • y ∈ S_K`, so its stabilizer is a conjugate of `K` contained in
  -- `K`, hence equal to `K` since `K` is compact.
  have hgy : g • y = (g * g₀⁻¹) • g₀ • y := by rw [smul_smul, inv_mul_cancel_right]
  rw [hgy, stabilizer_smul_eq_stabilizer_map_conj, hg₀K, hs.2] at hg
  refine ⟨g, SubMulAction.mem_stabilizerEq.mpr ⟨hgy ▸ S.smul_mem _ hg₀S, ?_⟩, hgO⟩
  rw [hgy, stabilizer_smul_eq_stabilizer_map_conj, hg₀K]
  exact Lie.map_conj_eq_of_map_conj_le (I := I) hKc _ hg

end Proper

end TauCeti
