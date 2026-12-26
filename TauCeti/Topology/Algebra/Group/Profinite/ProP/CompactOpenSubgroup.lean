/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Uniform
import scripts.DocRoles

set_option doc.verso true

/-!
# Lower $`p`-series levels of a compact open subgroup

Let $`G` be a totally disconnected topological group, such as the $`p`-adic points of a reductive
group, and $`U` a compact open subgroup of $`G` which is topologically finitely generated. For a
prime $`p`, every term $`\lambda_k(U)` of the lower $`p`-series of $`U` is open in $`U`, so it is
again a compact open subgroup of $`G`: this is
{forward}`TauCeti.CompactOpenSubgroup.pLowerCentralSeries`. These levels descend, start at $`U`, and
are normalized by everything that normalizes $`U`, because every $`\lambda_k(U)` is topologically
characteristic in $`U`. When $`U` is pro-$`p` they form a neighbourhood basis of the identity of
$`G`, so the opposite of the family is final in the refinement index of compact open subgroups, and
a colimit over levels may be computed along it.

When $`U` is uniform of dimension $`d` the levels are the power subgroups $`U^{p^k}`, each of them
is uniform, and $`[U : U^{p^k}] = p^{d \cdot k}`; uniformity includes the fourth-power commutator
condition at $`p = 2`.

## Main definitions

* {forward}`TauCeti.CompactOpenSubgroup.pLowerCentralSeries`: the term $`\lambda_k(U)` of the lower
  $`p`-series of a topologically finitely generated compact open subgroup $`U`, as a compact open
  subgroup of $`G`.

## Main results

* {forward}`TauCeti.CompactOpenSubgroup.normalizer_le_normalizer_pLowerCentralSeries`: whatever
  normalizes $`U` normalizes every level $`\lambda_k(U)`.
* {forward}`TauCeti.CompactOpenSubgroup.hasAntitoneBasis_nhds_one_pLowerCentralSeries`: for pro-$`p`
  $`U`, the levels form a descending neighbourhood basis of the identity of $`G`, and
  {forward}`TauCeti.CompactOpenSubgroup.initial_functor_pLowerCentralSeries` is the resulting
  finality in the refinement index.
* {forward}`TauCeti.CompactOpenSubgroup.relIndex_pLowerCentralSeries`: for uniform $`U` of dimension
  $`d`, $`[U : \lambda_k(U)] = p^{d k}`;
  {forward}`TauCeti.CompactOpenSubgroup.isUniform_pLowerCentralSeries` and
  {forward}`TauCeti.CompactOpenSubgroup.toSubgroup_pLowerCentralSeries_eq_map_closedPowerSubgroup`
  say that $`\lambda_k(U) = U^{p^k}` is uniform.

## References

* M. Emerton, *On the interpolation of systems of eigenvalues attached to automorphic Hecke
  eigenforms*, author draft of 2 January 2006, §2.1 opening, p. 20: the tower of levels over a
  normal basis of a compact open subgroup.
* J. D. Dixon, M. P. F. du Sautoy, A. Mann and D. Segal, _Analytic pro-$`p` groups_, second
  edition, Chapter 4: uniform groups, their power subgroups $`G^{p^k}` and the indices
  $`[G : G^{p^k}] = p^{d \cdot k}`.
-/

public section

open CategoryTheory Filter Topology

namespace TauCeti

namespace CompactOpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TotallyDisconnectedSpace G]

/-! ### The levels of the lower $`p`-series -/

/-- The term $`\lambda_k(U)` of the lower {lean}`p`-series of a topologically finitely generated
compact open subgroup {lean}`U`, as a compact open subgroup of the ambient group. It is open in
{lean}`U`, hence open and, being closed in the compact group {lean}`U`, compact in {lean}`G`. -/
def pLowerCentralSeries (U : CompactOpenSubgroup G)
    (hU : IsTopologicallyFinitelyGenerated U.toSubgroup) (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    CompactOpenSubgroup G :=
  U.mapOpenSubgroup ⟨TauCeti.pLowerCentralSeries p U.toSubgroup k,
    hU.isOpen_pLowerCentralSeries hp.out k⟩

variable (U : CompactOpenSubgroup G) (hU : IsTopologicallyFinitelyGenerated U.toSubgroup)
  (p : ℕ) [hp : Fact p.Prime]

/-- The underlying subgroup of the level $`\lambda_k(U)` is the image in {lean}`G` of the term of
the lower {lean}`p`-series of {lean}`U`. -/
@[simp]
theorem toSubgroup_pLowerCentralSeries (k : ℕ) :
    (U.pLowerCentralSeries hU p k).toSubgroup =
      (TauCeti.pLowerCentralSeries p U.toSubgroup k).map U.toSubgroup.subtype :=
  toSubgroup_mapOpenSubgroup _ _

/-- The level $`\lambda_k(U)` is the image in {lean}`G` of the term $`\lambda_k` of the lower
{lean}`p`-series of {lean}`U`. -/
@[simp, norm_cast]
theorem coe_pLowerCentralSeries (k : ℕ) :
    (U.pLowerCentralSeries hU p k : Set G) =
      Subtype.val '' (TauCeti.pLowerCentralSeries p U.toSubgroup k : Set U.toSubgroup) :=
  coe_mapOpenSubgroup _ _

/-- An element of {lean}`G` lies in the level $`\lambda_k(U)` exactly when it lies in {lean}`U` and,
as an element of {lean}`U`, in the term $`\lambda_k` of its lower {lean}`p`-series. -/
theorem mem_pLowerCentralSeries_iff {k : ℕ} {x : G} :
    x ∈ U.pLowerCentralSeries hU p k ↔
      ∃ hx : x ∈ U, (⟨x, hx⟩ : U.toSubgroup) ∈ TauCeti.pLowerCentralSeries p U.toSubgroup k :=
  U.mem_mapOpenSubgroup_iff

/-- An element of {lean}`U` lies in the level $`\lambda_k(U)` exactly when it lies in the term
$`\lambda_k` of the lower {lean}`p`-series of {lean}`U`. -/
@[simp]
theorem coe_mem_pLowerCentralSeries_iff {k : ℕ} {x : U.toSubgroup} :
    (x : G) ∈ U.pLowerCentralSeries hU p k ↔ x ∈ TauCeti.pLowerCentralSeries p U.toSubgroup k :=
  U.coe_mem_mapOpenSubgroup_iff

/-- The level $`\lambda_0(U)` is {lean}`U` itself. -/
@[simp]
theorem pLowerCentralSeries_zero : U.pLowerCentralSeries hU p 0 = U := by
  ext x
  rw [mem_pLowerCentralSeries_iff]
  simp

/-- Every level $`\lambda_k(U)` is contained in {lean}`U`. -/
theorem pLowerCentralSeries_le (k : ℕ) : U.pLowerCentralSeries hU p k ≤ U :=
  mapOpenSubgroup_le _ _

/-- The levels $`\lambda_k(U)` descend. -/
theorem pLowerCentralSeries_antitone : Antitone (U.pLowerCentralSeries hU p) :=
  fun _ _ hkl ↦ (toSubgroup_le _ _).1 <| by
    simpa only [toSubgroup_pLowerCentralSeries] using
      Subgroup.map_mono (TauCeti.pLowerCentralSeries_antitone hkl)

/-! ### Normality -/

/-- Conjugation by an element normalizing {lean}`U` maps each level $`\lambda_k(U)` into itself: it
restricts to a continuous endomorphism of {lean}`U`, which preserves the lower {lean}`p`-series. -/
private theorem conj_mem_pLowerCentralSeries {g : G}
    (hg : g ∈ Subgroup.normalizer (U.toSubgroup : Set G)) {k : ℕ} {x : G}
    (hx : x ∈ U.pLowerCentralSeries hU p k) : g * x * g⁻¹ ∈ U.pLowerCentralSeries hU p k := by
  let f : U.toSubgroup →* U.toSubgroup :=
    ((MulAut.conj g).toMonoidHom.comp U.toSubgroup.subtype).codRestrict U.toSubgroup
      fun y ↦ (Subgroup.mem_normalizer_iff.mp hg y).mp y.property
  have hf : Continuous f := continuous_induced_rng.mpr <|
    (continuous_subtypeVal.const_mul g).mul_const g⁻¹
  obtain ⟨hxU, hx⟩ := (U.mem_pLowerCentralSeries_iff hU p).mp hx
  have hfx : (f ⟨x, hxU⟩ : G) = g * x * g⁻¹ := by simp [f]
  have := f.map_pLowerCentralSeries_le hf k (Subgroup.mem_map_of_mem f hx)
  rwa [← coe_mem_pLowerCentralSeries_iff, hfx] at this

/-- *The levels are normalized by the normalizer of {lean}`U`*: every element normalizing {lean}`U`
normalizes each level $`\lambda_k(U)`, since $`\lambda_k(U)` is topologically characteristic in
{lean}`U`. -/
theorem normalizer_le_normalizer_pLowerCentralSeries (k : ℕ) :
    Subgroup.normalizer (U.toSubgroup : Set G) ≤
      Subgroup.normalizer ((U.pLowerCentralSeries hU p k).toSubgroup : Set G) := by
  intro g hg
  refine Subgroup.mem_normalizer_iff.mpr fun x ↦ ⟨U.conj_mem_pLowerCentralSeries hU p hg, ?_⟩
  intro hx
  refine (mem_toSubgroup _).2 ?_
  simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using
    U.conj_mem_pLowerCentralSeries hU p (inv_mem hg) hx

/-! ### Pro-$`p` levels form a neighbourhood basis -/

/-- *The levels form a basis at the identity*: for a pro-{lean}`p` topologically finitely generated
compact open subgroup {lean}`U`, the levels $`\lambda_k(U)` form a descending neighbourhood basis of
the identity of {lean}`G`. -/
theorem hasAntitoneBasis_nhds_one_pLowerCentralSeries (hP : IsProP p U.toSubgroup) :
    (𝓝 (1 : G)).HasAntitoneBasis fun k ↦ (U.pLowerCentralSeries hU p k : Set G) := by
  have h := (hP.hasAntitoneBasis_nhds_one_pLowerCentralSeries hU hp.out).map Subtype.val
  -- The inclusion of the open subgroup `U` carries its neighbourhoods of `1` to those in `G`.
  -- `U.isOpen` is stated for the set coercion of `U`, which is that of `U.toSubgroup`.
  have h1 : map ((↑) : U.toSubgroup → G) (𝓝 1) = 𝓝 1 :=
    (show IsOpen (U.toSubgroup : Set G) from U.isOpen).isOpenEmbedding_subtypeVal.map_nhds_eq 1
  rw [h1] at h
  simpa only [coe_pLowerCentralSeries] using h

/-- *Finality of the levels*: for a pro-{lean}`p` topologically finitely generated compact open
subgroup {lean}`U`, the descending levels $`\lambda_k(U)`, indexed by $`\mathbb{N}^{od}`, form an
initial functor into the compact open subgroups of {lean}`G`. Its opposite is final, so a colimit
over all levels is computed along the levels $`\lambda_k(U)`. -/
theorem initial_functor_pLowerCentralSeries (hP : IsProP p U.toSubgroup) :
    (U.pLowerCentralSeries_antitone hU p).dual_left.functor.Initial :=
  initial_functor_of_forall_mem_nhds _ fun _ hs ↦
    -- The family is indexed by `ℕᵒᵈ`, so the witness level is moved there explicitly.
    let ⟨k, hk⟩ := (U.hasAntitoneBasis_nhds_one_pLowerCentralSeries hU p hP).mem_iff.mp hs
    ⟨OrderDual.toDual k, hk⟩

/-! ### Uniform levels -/

section Uniform

variable {U}

/-- *The levels of a uniform group are its power subgroups*: for a uniform compact open subgroup
{lean}`U`, the level $`\lambda_k(U)` is the image of the closed power subgroup $`U^{p^k}`. -/
theorem toSubgroup_pLowerCentralSeries_eq_map_closedPowerSubgroup
    (hUu : IsUniform p U.toSubgroup) (k : ℕ) : (U.pLowerCentralSeries hU p k).toSubgroup =
      (closedPowerSubgroup (p ^ k) U.toSubgroup).map U.toSubgroup.subtype := by
  rw [toSubgroup_pLowerCentralSeries, hUu.isPowerful.pLowerCentralSeries_eq_closedPowerSubgroup
    hp.out hUu.isProP hU]

/-- *The levels of a uniform group are uniform.* -/
theorem isUniform_pLowerCentralSeries (hUu : IsUniform p U.toSubgroup) (k : ℕ) :
    IsUniform p (U.pLowerCentralSeries hU p k).toSubgroup := by
  rw [toSubgroup_pLowerCentralSeries, isUniform_map_subtype_iff]
  exact hUu.to_pLowerCentralSeries k

/-- *The index of a uniform level*: for a uniform compact open subgroup {lean}`U` of dimension $`d`,
$`[U : \lambda_k(U)] = p^{d k}`. -/
theorem relIndex_pLowerCentralSeries (hUu : IsUniform p U.toSubgroup) (k : ℕ) :
    (U.pLowerCentralSeries hU p k).toSubgroup.relIndex U.toSubgroup =
      p ^ (topologicalGeneratorRankNat U.toSubgroup hU * k) := by
  rw [Subgroup.relIndex, toSubgroup_pLowerCentralSeries, Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective U.toSubgroup.subtype_injective]
  exact hUu.index_pLowerCentralSeries k

end Uniform

end CompactOpenSubgroup

end TauCeti
