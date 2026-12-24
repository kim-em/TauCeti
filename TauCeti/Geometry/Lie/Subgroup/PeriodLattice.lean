/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
public import TauCeti.Geometry.Lie.Subgroup.Comap
public import Mathlib.GroupTheory.Index
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Subgroup.Commutative
import scripts.DocRoles

set_option doc.verso true

/-!
# Period lattices of commutative subgroups and their index under isogenies

Let $`K` be a commutative subgroup of a finite-dimensional real Lie group $`G`, such as a maximal
torus, with Lie algebra $`\mathfrak{k} \subseteq \mathfrak{g}`
({name}`TauCeti.Lie.lieSubalgebraOfSubgroup`). Elements of $`\mathfrak{k}` bracket to zero, so the
exponential of $`G` is additive on $`\mathfrak{k}`
({forward}`TauCeti.Lie.lieExpAddMonoidHomOfSubgroup`), and the *period lattice* of $`K`,

$`\Lambda_{\mathbb{Z}}(K) = \{X \in \mathfrak{k} \mid \exp(2\pi X) = 1\} = (2\pi)^{-1} (\ker(\exp) \cap \mathfrak{k})`

({forward}`TauCeti.Lie.periodLatticeOfSubgroup`), is an additive subgroup of $`\mathfrak{k}`. This
is the lattice of integral cocharacters with which coroots and weights of a torus of a nonabelian
group are compared, read inside the Lie algebra of the ambient group. When $`G` itself is
commutative it is the part of the period lattice {name}`TauCeti.periodLattice` of $`G` lying in
$`\mathfrak{k}` ({forward}`TauCeti.Lie.map_subtype_periodLatticeOfSubgroup`).

Now let $`f : G \to G'` be a smooth homomorphism whose Lie map $`df` is bijective, for instance the
quotient map of a compact connected group by a finite central subgroup, such as
$`\operatorname{SU}(2) \to \operatorname{SO}(3)` or $`U(n) \to U(n) / \mu_k`. Let $`T' \le G'` be a
closed subgroup and $`T = f^{-1}(T')` its preimage, both commutative. The Lie map restricts to a
linear isomorphism $`e : \mathfrak{t} \simeq \mathfrak{t}'`
({name}`TauCeti.Lie.lieSubalgebraOfSubgroupComapEquiv`), with $`\exp(e(X)) = f(\exp(X))`, so $`e`
carries $`\Lambda_{\mathbb{Z}}(T)` into $`\Lambda_{\mathbb{Z}}(T')`
({forward}`TauCeti.Lie.map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_le`). When $`T`
is connected the image has index the order of the kernel of $`f`:

$`[\Lambda_{\mathbb{Z}}(T') : e(\Lambda_{\mathbb{Z}}(T))] = |\ker f|`

({forward}`TauCeti.Lie.relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup`).
Indeed $`Y \mapsto \exp(2\pi e^{-1} Y)` is a homomorphism $`\Lambda_{\mathbb{Z}}(T') \to \ker f`,
since $`f(\exp(2\pi e^{-1} Y)) = \exp(2\pi Y) = 1`; its kernel is $`e(\Lambda_{\mathbb{Z}}(T))` by
definition; and it is onto, because $`\ker f \subseteq T` and every element of the closed connected
commutative group $`T` is $`\exp X` for some $`X \in \mathfrak{t}`
({name}`TauCeti.Lie.image_lieExp_lieSubalgebraOfSubgroup_of_isPreconnected`), so that
$`\exp X \in \ker f` is the image of $`(2\pi)^{-1} e X \in \Lambda_{\mathbb{Z}}(T')`. In particular
$`e` maps $`\Lambda_{\mathbb{Z}}(T)` onto $`\Lambda_{\mathbb{Z}}(T')` exactly when $`f` is injective
({forward}`TauCeti.Lie.map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_eq_iff`).

For $`\operatorname{SU}(2) \to \operatorname{SO}(3)`, the diagonal torus $`T` of
$`\operatorname{SU}(2)`, with Lie algebra spanned by $`H = \operatorname{diag}(i, -i)`, and its
image $`T'` in $`\operatorname{SO}(3)`, the lattice $`\Lambda_{\mathbb{Z}}(T)` is $`\mathbb{Z} H`,
while $`\exp(2\pi \cdot H / 2) = -1` maps to $`1`, so
$`\Lambda_{\mathbb{Z}}(T') = \mathbb{Z} e(H / 2)`, of index $`2 = |\{\pm 1\}|`. Connectedness of
$`T` cannot be dropped: for the projection $`\mathbb{R} \times \mathbb{Z}/2 \to \mathbb{R}` and
$`T' = \mathbb{R}`, both period lattices are zero while the kernel has order two. This is the
comparison of the integral cocharacter lattices of a torus and of its image under a central isogeny,
the commutative-group form of which is
{name (scope := "TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Isogeny")}`ContinuousMonoidHom.relIndex_map_lieMap_periodLattice`.

## Main definitions

* {forward}`TauCeti.Lie.lieExpAddMonoidHomOfSubgroup` $`K`: the exponential on the Lie algebra of a
  commutative subgroup $`K`, as a homomorphism to $`G` written additively.
* {forward}`TauCeti.Lie.periodLatticeOfSubgroup` $`K`: the period lattice
  $`(2\pi)^{-1} (\ker(\exp) \cap \mathfrak{k})` of $`K`.

## Main results

* {forward}`TauCeti.Lie.mem_periodLatticeOfSubgroup`:
  $`X \in \Lambda_{\mathbb{Z}}(K) \leftrightarrow \exp(2\pi X) = 1`.
* {forward}`TauCeti.Lie.map_subtype_periodLatticeOfSubgroup`: for commutative $`G`,
  $`\Lambda_{\mathbb{Z}}(K) = \Lambda_{\mathbb{Z}}(G) \cap \mathfrak{k}`.
* {forward}`TauCeti.Lie.relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup`: for
  a homomorphism with bijective Lie map and a connected preimage $`T = f^{-1}(T')`,
  $`[\Lambda_{\mathbb{Z}}(T') : e(\Lambda_{\mathbb{Z}}(T))] = |\ker f|`.
* {forward}`TauCeti.Lie.map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_eq_iff`:
  $`e(\Lambda_{\mathbb{Z}}(T)) = \Lambda_{\mathbb{Z}}(T')` exactly when $`f` is injective.

## References

* B. Conrad and C. Landesman, _Compact Lie Groups_, Appendix Q (central isogenies) and
  Appendix R, §§ R.1–R.2 (integral lattices of tori, roots and coroots).
* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter I, § 3, and Chapter V, § 7.
-/

public section

noncomputable section

open Real
open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### The period lattice of a commutative subgroup -/

section Lattice

variable (K : Subgroup G) [IsMulCommutative K]

/-- The exponential of {lean}`G` on the Lie algebra $`\mathfrak{k}` of a commutative subgroup
{lean}`K`, as a homomorphism from the additive group of $`\mathfrak{k}` to {lean}`G` written
additively: elements of $`\mathfrak{k}` bracket to zero, so $`\exp(X + Y) = \exp X \cdot \exp Y`. -/
def lieExpAddMonoidHomOfSubgroup :
    (lieSubalgebraOfSubgroup (I := I) K).toSubmodule →+ Additive G where
  toFun X := Additive.ofMul (lieExp (I := I) (X : LeftInvariantDerivation I G))
  map_zero' := by rw [Submodule.coe_zero, lieExp_zero, ofMul_one]
  map_add' X Y := by
    rw [Submodule.coe_add, lieExp_add_of_lie_eq_zero
      (lie_eq_zero_of_mem_lieSubalgebraOfSubgroup X.property Y.property), ofMul_mul]

@[simp]
theorem lieExpAddMonoidHomOfSubgroup_apply (X : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) :
    lieExpAddMonoidHomOfSubgroup K X =
      Additive.ofMul (lieExp (I := I) (X : LeftInvariantDerivation I G)) :=
  (rfl)

/-- The *period lattice* $`\Lambda_{\mathbb{Z}}(K) = (2\pi)^{-1} (\ker(\exp) \cap \mathfrak{k})` of
a commutative subgroup {lean}`K`: the elements $`X` of its Lie algebra $`\mathfrak{k}` with
$`\exp(2\pi X) = 1`. -/
def periodLatticeOfSubgroup : AddSubgroup (lieSubalgebraOfSubgroup (I := I) K).toSubmodule :=
  (lieExpAddMonoidHomOfSubgroup K).ker.comap
    (DistribSMul.toAddMonoidHom (lieSubalgebraOfSubgroup (I := I) K).toSubmodule (2 * π))

variable {K} in
/-- Membership in the period lattice of a commutative subgroup: $`X \in \Lambda_{\mathbb{Z}}(K)`
exactly when $`\exp(2\pi X) = 1`. -/
@[simp]
theorem mem_periodLatticeOfSubgroup {X : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule} :
    X ∈ periodLatticeOfSubgroup K ↔
      lieExp (I := I) ((2 * π) • (X : LeftInvariantDerivation I G)) = 1 := by
  rw [periodLatticeOfSubgroup, AddSubgroup.mem_comap, AddMonoidHom.mem_ker,
    DistribSMul.toAddMonoidHom_apply, lieExpAddMonoidHomOfSubgroup_apply, Submodule.coe_smul,
    ofMul_eq_zero]

end Lattice

/-- *The period lattice of a subgroup of a commutative Lie group* is the part of the period lattice
of the group lying in the Lie algebra of the subgroup:
$`\Lambda_{\mathbb{Z}}(K) = \Lambda_{\mathbb{Z}}(G) \cap \mathfrak{k}`. -/
theorem map_subtype_periodLatticeOfSubgroup [IsMulCommutative G] (K : Subgroup G) :
    (periodLatticeOfSubgroup (I := I) K).map
        (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.subtype.toAddMonoidHom =
      periodLattice I G ⊓ (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.toAddSubgroup := by
  ext X
  simp only [AddSubgroup.mem_map, mem_periodLatticeOfSubgroup, LinearMap.toAddMonoidHom_coe,
    Submodule.subtype_apply, AddSubgroup.mem_inf, mem_periodLattice, Submodule.mem_toAddSubgroup]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨hX, X.property⟩
  · rintro ⟨hX, hXK⟩
    exact ⟨⟨X, hXK⟩, hX, rfl⟩

/-! ### The index of the period lattice under a homomorphism with bijective Lie map -/

section Comap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [FiniteDimensional ℝ E'] [LieGroup I' ∞ G'] [T2Space G']
  (f : ContMDiffMonoidMorphism I I' ∞ G G') (hf : Function.Bijective (lieMap f))
  {T' : Subgroup G'} (hT' : IsClosed (T' : Set G'))
  [IsMulCommutative T'] [IsMulCommutative (T'.comap f.toMonoidHom)]

omit [IsMulCommutative (T'.comap f.toMonoidHom)] in
/-- The restriction $`e : \mathfrak{t} \simeq \mathfrak{t}'` of the Lie map of {lean}`f` sends
{lean}`X` into the period lattice of {lean}`T'` exactly when $`f(\exp(2\pi X)) = 1`. -/
theorem lieSubalgebraOfSubgroupComapEquiv_mem_periodLatticeOfSubgroup_iff
    (X : (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule) :
    lieSubalgebraOfSubgroupComapEquiv f hf hT' X ∈ periodLatticeOfSubgroup T' ↔
      f (lieExp (I := I) ((2 * π) • (X : LeftInvariantDerivation I G))) = 1 := by
  rw [mem_periodLatticeOfSubgroup, ← Submodule.coe_smul, ← map_smul,
    lieExp_lieSubalgebraOfSubgroupComapEquiv, Submodule.coe_smul]

/-- The restriction $`e : \mathfrak{t} \simeq \mathfrak{t}'` of the Lie map of {lean}`f` carries the
period lattice of $`T = f^{-1}(T')` into that of {lean}`T'`. -/
theorem map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_le :
    (periodLatticeOfSubgroup (I := I) (T'.comap f.toMonoidHom)).map
        (lieSubalgebraOfSubgroupComapEquiv f hf hT').toLinearMap.toAddMonoidHom ≤
      periodLatticeOfSubgroup T' := by
  rintro _ ⟨X, hX, rfl⟩
  rw [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap,
    lieSubalgebraOfSubgroupComapEquiv_mem_periodLatticeOfSubgroup_iff,
    mem_periodLatticeOfSubgroup.1 hX, map_one]

/-- The homomorphism $`Y \mapsto \exp(2\pi e^{-1} Y)` from the Lie algebra of {lean}`T'` to
{lean}`G`, written additively, whose kernel is the image of the period lattice of $`T = f^{-1}(T')`
and which maps the period lattice of {lean}`T'` onto the kernel of {lean}`f`. -/
private def periodKernelMap :
    (lieSubalgebraOfSubgroup (I := I') T').toSubmodule →+ Additive G :=
  (lieExpAddMonoidHomOfSubgroup (T'.comap f.toMonoidHom)).comp
    ((lieSubalgebraOfSubgroupComapEquiv f hf hT').symm.toLinearMap.comp
      ((2 * π) • LinearMap.id)).toAddMonoidHom

omit [IsMulCommutative T'] in
private theorem periodKernelMap_apply (Y : (lieSubalgebraOfSubgroup (I := I') T').toSubmodule) :
    periodKernelMap f hf hT' Y = Additive.ofMul (lieExp (I := I)
      ((2 * π) • ((lieSubalgebraOfSubgroupComapEquiv f hf hT').symm Y :
        LeftInvariantDerivation I G))) := by
  simp [periodKernelMap]

omit [IsMulCommutative T'] in
/-- The kernel of $`Y \mapsto \exp(2\pi e^{-1} Y)` is the image $`e(\Lambda_{\mathbb{Z}}(T))` of the
period lattice of $`T`. -/
private theorem ker_periodKernelMap :
    (periodKernelMap f hf hT').ker =
      (periodLatticeOfSubgroup (I := I) (T'.comap f.toMonoidHom)).map
        (lieSubalgebraOfSubgroupComapEquiv f hf hT').toLinearMap.toAddMonoidHom := by
  ext Y
  rw [AddMonoidHom.mem_ker, periodKernelMap_apply, ofMul_eq_zero,
    ← (lieSubalgebraOfSubgroupComapEquiv f hf hT').apply_symm_apply Y]
  simp only [LinearEquiv.symm_apply_apply, AddSubgroup.mem_map, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_toLinearMap, EmbeddingLike.apply_eq_iff_eq, exists_eq_right,
    mem_periodLatticeOfSubgroup]

/-- If $`T = f^{-1}(T')` is connected, $`Y \mapsto \exp(2\pi e^{-1} Y)` maps the period lattice of
{lean}`T'` onto the kernel of {lean}`f`. -/
private theorem map_periodKernelMap_periodLatticeOfSubgroup
    (hconn : IsPreconnected ((T'.comap f.toMonoidHom : Subgroup G) : Set G)) :
    (periodLatticeOfSubgroup T').map (periodKernelMap f hf hT') =
      f.toMonoidHom.ker.toAddSubgroup := by
  ext g
  rw [AddSubgroup.mem_map, Additive.mem_toAddSubgroup, MonoidHom.mem_ker,
    ContMDiffMonoidMorphism.coe_toMonoidHom]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rw [← (lieSubalgebraOfSubgroupComapEquiv f hf hT').apply_symm_apply Y,
      lieSubalgebraOfSubgroupComapEquiv_mem_periodLatticeOfSubgroup_iff] at hY
    rwa [periodKernelMap_apply, toMul_ofMul]
  · intro hg
    -- The kernel of `f` lies in the closed connected commutative group `T`, whose elements are
    -- exponentials of its Lie algebra.
    have hT : g.toMul ∈ (T'.comap f.toMonoidHom : Set G) := by
      rw [SetLike.mem_coe, Subgroup.mem_comap, ContMDiffMonoidMorphism.coe_toMonoidHom, hg]
      exact T'.one_mem
    rw [← image_lieExp_lieSubalgebraOfSubgroup_of_isPreconnected (I := I)
      (hT'.preimage f.contMDiff_toFun.continuous) hconn] at hT
    obtain ⟨X, hX, hXg⟩ := hT
    refine ⟨(2 * π)⁻¹ • lieSubalgebraOfSubgroupComapEquiv f hf hT' ⟨X, hX⟩, ?_, ?_⟩
    · rw [← map_smul, lieSubalgebraOfSubgroupComapEquiv_mem_periodLatticeOfSubgroup_iff,
        Submodule.coe_smul, smul_inv_smul₀ two_pi_pos.ne', hXg, hg]
    · rw [periodKernelMap_apply, map_smul, LinearEquiv.symm_apply_apply, Submodule.coe_smul,
        smul_inv_smul₀ two_pi_pos.ne', hXg, ofMul_toMul]

/-- *The index of the period lattice under an isogeny.* Let $`f : G \to G'` be a smooth homomorphism
with bijective Lie map, $`T' \le G'` a closed subgroup, and $`T = f^{-1}(T')`, with $`T` and
{lean}`T'` commutative and $`T` connected. Then the restriction
$`e : \mathfrak{t} \simeq \mathfrak{t}'` of the Lie map carries the period lattice of $`T` onto a
subgroup of index $`|\ker f|` of the period lattice of {lean}`T'`. In particular the index is finite
exactly when the kernel of {lean}`f` is finite. -/
theorem relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup
    (hconn : IsPreconnected ((T'.comap f.toMonoidHom : Subgroup G) : Set G)) :
    ((periodLatticeOfSubgroup (I := I) (T'.comap f.toMonoidHom)).map
        (lieSubalgebraOfSubgroupComapEquiv f hf hT').toLinearMap.toAddMonoidHom).relIndex
        (periodLatticeOfSubgroup T') =
      Nat.card f.toMonoidHom.ker := by
  rw [← ker_periodKernelMap, AddSubgroup.relIndex_ker,
    map_periodKernelMap_periodLatticeOfSubgroup f hf hT' hconn]
  exact Nat.card_congr (Additive.toMul.subtypeEquiv fun g ↦ Additive.mem_toAddSubgroup _ g)

/-- The restriction $`e : \mathfrak{t} \simeq \mathfrak{t}'` of the Lie map of {lean}`f` maps the
period lattice of the connected group $`T = f^{-1}(T')` onto the period lattice of {lean}`T'`
exactly when {lean}`f` is injective. -/
theorem map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_eq_iff
    (hconn : IsPreconnected ((T'.comap f.toMonoidHom : Subgroup G) : Set G)) :
    (periodLatticeOfSubgroup (I := I) (T'.comap f.toMonoidHom)).map
        (lieSubalgebraOfSubgroupComapEquiv f hf hT').toLinearMap.toAddMonoidHom =
      periodLatticeOfSubgroup T' ↔ Function.Injective f := by
  rw [← f.coe_toMonoidHom, ← MonoidHom.ker_eq_bot_iff, ← Subgroup.card_eq_one,
    ← relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup f hf hT' hconn,
    AddSubgroup.relIndex_eq_one]
  exact ⟨fun h ↦ h.ge, fun h ↦
    (map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_le f hf hT').antisymm h⟩

end Comap

end TauCeti.Lie
