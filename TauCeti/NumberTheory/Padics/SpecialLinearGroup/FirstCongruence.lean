/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.Topology.Algebra.Group.Subgroup
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift
import scripts.DocRoles

set_option doc.verso true

/-!
# The first congruence subgroup of $`\operatorname{SL}_n(\mathbb{Z}_p)`

The *first congruence subgroup*
$`G_1 = \ker(\operatorname{SL}_n(\mathbb{Z}_p) \to \operatorname{SL}_n(\mathbb{F}_p))` is the kernel
of reduction modulo $`p`, equivalently the subgroup
$`\operatorname{SL}_n(\mathbb{Z}_p) \cap (1 + p M_n(\mathbb{Z}_p))` of matrices congruent to the
identity modulo $`p`. For $`n = 2` and $`p` odd it is the group whose Iwasawa algebra
$`\mathbb{Z}_p[[G_1]]` and its microlocalisation appear in Ardakov–Wadsley's semisimplicity theorem
for finite-dimensional Iwasawa modules and in Fu's injectivity theorem for central specialisations;
there the group $`G = G_1^m` is the product of $`m` copies of it.

This file sets up these groups as compact open normal subgroups of
$`\operatorname{SL}_n(\mathbb{Z}_p)` and, for finite $`\iota`, of
$`\operatorname{SL}_n(\mathbb{Z}_p)^{\iota}`, and computes their indices: reduction modulo $`p` is
surjective on $`\operatorname{SL}_n`, since $`\mathbb{Z}_p` is local, so
$`[\operatorname{SL}_n(\mathbb{Z}_p) : G_1] = |\operatorname{SL}_n(\mathbb{F}_p)|`, which is
$`p(p^2 - 1)` for $`n = 2`. As compact topological groups, $`G_1` and $`G_1^{\iota}` are the groups
whose completed group algebras $`\operatorname{completedGroupAlgebra}(\mathbb{Z}_p, G_1)` are the
Iwasawa algebras above.

## Main definitions

* {forward}`TauCeti.firstCongruenceSubgroup` of $`n` and $`p`: the kernel $`G_1` of reduction modulo
  $`p` on $`\operatorname{SL} n \mathbb{Z}_p`.
* {forward}`TauCeti.congruenceSubgroup` of $`n`, $`p` and $`k`: the kernel $`G_k` of reduction
  modulo $`p^k` on $`\operatorname{SL} n \mathbb{Z}_p`.
* {forward}`TauCeti.firstCongruenceProduct` of $`n`, $`p` and $`\iota`: the product
  $`G_1^{\iota} \le \operatorname{SL}_n(\mathbb{Z}_p)^{\iota}`, as {name}`Subgroup.pi`.
* {forward}`TauCeti.firstCongruenceProduct.continuousMulEquivPi`: $`G_1^{\iota}`, with its topology
  as a subgroup of the product $`\operatorname{SL}_n(\mathbb{Z}_p)^{\iota}`, is the product of
  copies of $`G_1`.

## Main results

* {forward}`TauCeti.ker_specialLinearGroupMap_toZMod`,
  {forward}`TauCeti.mem_firstCongruenceSubgroup_iff_map_eq_one`: $`G_1` is the kernel of reduction
  modulo $`p`.
* {forward}`TauCeti.mem_firstCongruenceSubgroup_iff`: $`g \in G_1` exactly when $`p` divides every
  entry of $`g - 1`; {forward}`TauCeti.transvection_mem_firstCongruenceSubgroup_iff`: an elementary
  transvection is in $`G_1` exactly when its off-diagonal coefficient is divisible by $`p`.
* {forward}`TauCeti.isOpen_firstCongruenceSubgroup`,
  {forward}`TauCeti.isClosed_firstCongruenceSubgroup` and the {name}`CompactSpace` and
  {name}`Subgroup.Normal` instances for {forward}`TauCeti.firstCongruenceSubgroup`: $`G_1` is a
  compact open normal subgroup.
* {forward}`TauCeti.exists_setOf_pow_dvd_sub_one_subset`: every neighbourhood of $`1` in
  $`\operatorname{SL}_n(\mathbb{Z}_p)`, for instance an open subgroup, contains all matrices
  congruent to the identity modulo some power of $`p`.
* {forward}`TauCeti.ker_specialLinearGroupMap_toZModPow`,
  {forward}`TauCeti.mem_congruenceSubgroup_iff_map_eq_one`: $`G_k` is the kernel of reduction modulo
  $`p^k`.
* {forward}`TauCeti.mem_congruenceSubgroup_iff`, {forward}`TauCeti.congruenceSubgroup_zero`,
  {forward}`TauCeti.congruenceSubgroup_one`, {forward}`TauCeti.congruenceSubgroup_antitone`,
  {forward}`TauCeti.isOpen_congruenceSubgroup`, {forward}`TauCeti.isClosed_congruenceSubgroup`,
  {forward}`TauCeti.hasBasis_nhds_one_congruenceSubgroup` and
  {forward}`TauCeti.iInf_congruenceSubgroup`: the congruence filtration $`G_k` consists of the
  matrices congruent to the identity modulo $`p^k`, starts at the whole group $`G_0` and at $`G_1`,
  decreases, and is a basis of neighbourhoods of $`1` by open and closed subgroups with trivial
  intersection.
* {forward}`TauCeti.firstCongruenceSubgroupQuotientEquiv`: reduction gives
  $`\operatorname{SL}_n(\mathbb{Z}_p) / G_1 \simeq_{*} \operatorname{SL}_n(\mathbb{F}_p)`.
* {forward}`TauCeti.index_firstCongruenceSubgroup`:
  $`[\operatorname{SL}_n(\mathbb{Z}_p) : G_1] = |\operatorname{SL}_n(\mathbb{F}_p)|`;
  {forward}`TauCeti.index_firstCongruenceSubgroup_fin_two`:
  $`[\operatorname{SL}_2(\mathbb{Z}_p) : G_1] = p(p^2 - 1)`.
* {forward}`TauCeti.ker_compLeft_specialLinearGroupMap_toZMod`: $`G_1^{\iota}` is the kernel of
  reduction modulo $`p` on $`\operatorname{SL}_n(\mathbb{Z}_p)^{\iota}`;
  {forward}`TauCeti.isOpen_firstCongruenceProduct` (for finite $`\iota`),
  {forward}`TauCeti.isClosed_firstCongruenceProduct`,
  {forward}`TauCeti.index_firstCongruenceProduct` and the compactness and normality instances.
* {forward}`TauCeti.neg_one_mem_firstCongruenceSubgroup_iff`:
  $`-1 \in G_1 \le \operatorname{SL}_2(\mathbb{Z}_p)` exactly when $`p = 2`; so for $`p = 2` the
  group $`G_1` has an element of order two.

## References

* K. Ardakov and S. Wadsley, *On irreducible representations of compact $`p`-adic analytic
  groups*, Ann. of Math. (2) 178 (2013), 453–557, §10 (microlocalisation) and §11.1,
  Theorem (a) (semisimplicity).
* W. Fu, _Sharp bounds for multiplicities of Bianchi modular forms_, Ann. of Math. (2) 200
  (2024), 123–152, §1 (before Theorem 1.4) and §5 (before Lemma 5.6).
-/

public section

open Matrix PadicInt

namespace TauCeti

variable (n : Type*) [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]

/-! ### The first congruence subgroup -/

/-- The *first congruence subgroup* $`G_1` of $`\operatorname{SL}_n(\mathbb{Z}_p)`: the kernel of
reduction modulo {lean}`p`,
$`\operatorname{SL}_n(\mathbb{Z}_p) \to \operatorname{SL}_n(\mathbb{F}_p)`, that is the
determinant-one matrices congruent to the identity modulo {lean}`p`
({forward}`mem_firstCongruenceSubgroup_iff`). For {forward_lean}`n = Fin 2` this is the group $`G_1`
of Ardakov–Wadsley and Fu. -/
noncomputable def firstCongruenceSubgroup : Subgroup (SpecialLinearGroup n ℤ_[p]) :=
  (SpecialLinearGroup.map (toZMod (p := p))).ker

/-- The first congruence subgroup is the kernel of reduction modulo {lean}`p`. -/
theorem ker_specialLinearGroupMap_toZMod :
    (SpecialLinearGroup.map (n := n) (toZMod (p := p))).ker = firstCongruenceSubgroup n p :=
  (rfl)

variable {n p}

/-- A determinant-one matrix lies in the first congruence subgroup exactly when it reduces to the
identity modulo {lean}`p`. -/
theorem mem_firstCongruenceSubgroup_iff_map_eq_one {g : SpecialLinearGroup n ℤ_[p]} :
    g ∈ firstCongruenceSubgroup n p ↔ SpecialLinearGroup.map toZMod g = 1 := by
  rw [← ker_specialLinearGroupMap_toZMod, MonoidHom.mem_ker]

/-- A determinant-one matrix {lean}`g` lies in the first congruence subgroup exactly when {lean}`p`
divides every entry of $`g - 1`. -/
theorem mem_firstCongruenceSubgroup_iff {g : SpecialLinearGroup n ℤ_[p]} :
    g ∈ firstCongruenceSubgroup n p ↔
      ∀ i j, (p : ℤ_[p]) ∣ ((g : Matrix n n ℤ_[p]) - 1) i j := by
  rw [mem_firstCongruenceSubgroup_iff_map_eq_one, SpecialLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rcases eq_or_ne i j with rfl | hij <;> simp [← toZMod_eq_zero_iff_dvd, sub_eq_zero, *]

/-- An elementary transvection is in the first congruence subgroup exactly when its
off-diagonal coefficient is divisible by {lean}`p`. -/
@[simp]
theorem transvection_mem_firstCongruenceSubgroup_iff {i j : n} (hij : i ≠ j) (a : ℤ_[p]) :
    SpecialLinearGroup.transvection hij a ∈ firstCongruenceSubgroup n p ↔ (p : ℤ_[p]) ∣ a := by
  rw [mem_firstCongruenceSubgroup_iff, SpecialLinearGroup.transvection_coe, add_sub_cancel_left]
  refine ⟨fun h ↦ by simpa using h i j, fun h k l ↦ ?_⟩
  by_cases hkl : i = k ∧ j = l <;> simp [hkl, h]

variable (n p)

instance : (firstCongruenceSubgroup n p).Normal :=
  ker_specialLinearGroupMap_toZMod n p ▸ MonoidHom.normal_ker _

/-- The first congruence subgroup is open: it is the preimage of $`1` under the continuous
reduction to the discrete group $`\operatorname{SL}_n(\mathbb{F}_p)`. -/
theorem isOpen_firstCongruenceSubgroup :
    IsOpen (firstCongruenceSubgroup n p : Set (SpecialLinearGroup n ℤ_[p])) := by
  rw [← ker_specialLinearGroupMap_toZMod, MonoidHom.coe_ker]
  exact (isOpen_discrete {1}).preimage continuous_toZMod.specialLinearGroup_map

/-- The first congruence subgroup is closed. -/
instance isClosed_firstCongruenceSubgroup :
    IsClosed (firstCongruenceSubgroup n p : Set (SpecialLinearGroup n ℤ_[p])) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_firstCongruenceSubgroup n p)

open Filter Topology in
variable {n p} in
/-- Every neighbourhood of $`1` in $`\operatorname{SL}_n(\mathbb{Z}_p)`, for instance an open
subgroup, contains every matrix congruent to the identity modulo a suitable power of {lean}`p`. -/
theorem exists_setOf_pow_dvd_sub_one_subset {s : Set (SpecialLinearGroup n ℤ_[p])}
    (hs : s ∈ 𝓝 1) :
    ∃ m : ℕ, {g : SpecialLinearGroup n ℤ_[p] |
      ∀ i j, (p : ℤ_[p]) ^ m ∣ ((g : Matrix n n ℤ_[p]) - 1) i j} ⊆ s := by
  by_contra! h
  choose g hg hgs using fun m ↦ Set.not_subset.mp (h m)
  have hlim : Tendsto g atTop (𝓝 1) := by
    rw [SpecialLinearGroup.tendsto_iff_tendsto_apply]
    intro i j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hp : ‖(p : ℤ_[p])‖ < 1 := by
      rw [norm_p]
      exact inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp)
    obtain ⟨c, hc⟩ := hg m i j
    rw [SpecialLinearGroup.coe_one, ← Matrix.sub_apply, hc, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (norm_le_one c)
  obtain ⟨m, hm⟩ := (hlim.eventually hs).exists
  exact hgs m hm

/-! ### The congruence filtration -/

/-- The *congruence subgroup of level $`p^k`* of $`\operatorname{SL}_n(\mathbb{Z}_p)`: the kernel
$`G_k = \ker(\operatorname{SL}_n(\mathbb{Z}_p) \to \operatorname{SL}_n(\mathbb{Z}/p^k))` of
reduction modulo $`p^k`, that is the determinant-one matrices congruent to the identity modulo
$`p^k` ({forward}`mem_congruenceSubgroup_iff`). The first congruence subgroup is $`G_1`
({forward}`congruenceSubgroup_one`), and the $`G_k` decrease
({forward}`congruenceSubgroup_antitone`) to the trivial subgroup
({forward}`iInf_congruenceSubgroup`). -/
noncomputable def congruenceSubgroup (k : ℕ) : Subgroup (SpecialLinearGroup n ℤ_[p]) :=
  (SpecialLinearGroup.map (toZModPow (p := p) k)).ker

/-- The congruence subgroup of level $`p^k` is the kernel of reduction modulo $`p^k`. -/
theorem ker_specialLinearGroupMap_toZModPow (k : ℕ) :
    (SpecialLinearGroup.map (n := n) (toZModPow (p := p) k)).ker = congruenceSubgroup n p k :=
  (rfl)

instance (k : ℕ) : (congruenceSubgroup n p k).Normal :=
  ker_specialLinearGroupMap_toZModPow n p k ▸ MonoidHom.normal_ker _

variable {n p}

/-- A determinant-one matrix lies in the congruence subgroup of level $`p^k` exactly when it
reduces to the identity modulo $`p^k`. -/
theorem mem_congruenceSubgroup_iff_map_eq_one {k : ℕ} {g : SpecialLinearGroup n ℤ_[p]} :
    g ∈ congruenceSubgroup n p k ↔ SpecialLinearGroup.map (toZModPow k) g = 1 := by
  rw [← ker_specialLinearGroupMap_toZModPow, MonoidHom.mem_ker]

/-- A determinant-one matrix {lean}`g` lies in the congruence subgroup of level $`p^k` exactly when
$`p^k` divides every entry of $`g - 1`. -/
@[simp]
theorem mem_congruenceSubgroup_iff {k : ℕ} {g : SpecialLinearGroup n ℤ_[p]} :
    g ∈ congruenceSubgroup n p k ↔
      ∀ i j, (p : ℤ_[p]) ^ k ∣ ((g : Matrix n n ℤ_[p]) - 1) i j := by
  rw [mem_congruenceSubgroup_iff_map_eq_one, SpecialLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rcases eq_or_ne i j with rfl | hij <;> simp [← toZModPow_eq_zero_iff_dvd, sub_eq_zero, *]

/-- A determinant-one matrix lies in the congruence subgroup of level $`p^k` exactly when it is
$`1 + p^k A` for some matrix $`A`. -/
theorem mem_congruenceSubgroup_iff_exists {k : ℕ} {g : SpecialLinearGroup n ℤ_[p]} :
    g ∈ congruenceSubgroup n p k ↔
      ∃ A : Matrix n n ℤ_[p], (g : Matrix n n ℤ_[p]) = 1 + (p : ℤ_[p]) ^ k • A := by
  rw [mem_congruenceSubgroup_iff]
  refine ⟨fun h ↦ ?_, fun ⟨A, hA⟩ i j ↦ ⟨A i j, by simp [hA]⟩⟩
  choose A hA using h
  exact ⟨Matrix.of A, by ext i j; simp [← hA]⟩

variable (n p)

/-- The congruence subgroup of level $`1 = p^0` is the whole group. -/
@[simp]
theorem congruenceSubgroup_zero : congruenceSubgroup n p 0 = ⊤ := by
  ext
  simp

/-- The congruence subgroup of level {lean}`p` is the first congruence subgroup. -/
theorem congruenceSubgroup_one : congruenceSubgroup n p 1 = firstCongruenceSubgroup n p := by
  ext g
  rw [mem_congruenceSubgroup_iff, mem_firstCongruenceSubgroup_iff, pow_one]

/-- The congruence subgroups decrease with the level. -/
theorem congruenceSubgroup_antitone : Antitone (congruenceSubgroup n p) := fun _ _ hkl _ hg ↦
  mem_congruenceSubgroup_iff.mpr fun i j ↦ (pow_dvd_pow _ hkl).trans
    (mem_congruenceSubgroup_iff.mp hg i j)

/-- The congruence subgroups are open: each is the preimage of $`1` under the continuous reduction
to the discrete group $`\operatorname{SL}_n(\mathbb{Z}/p^k)`. -/
theorem isOpen_congruenceSubgroup (k : ℕ) :
    IsOpen (congruenceSubgroup n p k : Set (SpecialLinearGroup n ℤ_[p])) := by
  rw [← ker_specialLinearGroupMap_toZModPow, MonoidHom.coe_ker]
  exact (isOpen_discrete {1}).preimage (continuous_toZModPow k).specialLinearGroup_map

/-- The congruence subgroups are closed. -/
instance isClosed_congruenceSubgroup (k : ℕ) :
    IsClosed (congruenceSubgroup n p k : Set (SpecialLinearGroup n ℤ_[p])) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_congruenceSubgroup n p k)

open Filter Topology in
/-- The congruence subgroups form a basis of neighbourhoods of $`1` in
$`\operatorname{SL}_n(\mathbb{Z}_p)`. -/
theorem hasBasis_nhds_one_congruenceSubgroup :
    (𝓝 (1 : SpecialLinearGroup n ℤ_[p])).HasBasis (fun _ ↦ True)
      (fun k ↦ (congruenceSubgroup n p k : Set (SpecialLinearGroup n ℤ_[p]))) :=
  ⟨fun _ ↦ ⟨fun hs ↦ (exists_setOf_pow_dvd_sub_one_subset hs).imp fun _ hk ↦
      ⟨trivial, fun _ hg ↦ hk (mem_congruenceSubgroup_iff.mp hg)⟩,
    fun ⟨k, _, hk⟩ ↦ mem_of_superset ((isOpen_congruenceSubgroup n p k).mem_nhds (one_mem _)) hk⟩⟩

/-- The congruence subgroups intersect in the trivial subgroup: a matrix congruent to the identity
modulo every power of {lean}`p` is the identity. -/
theorem iInf_congruenceSubgroup : ⨅ k, congruenceSubgroup n p k = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr <| by_contra fun hne ↦ ?_
  obtain ⟨m, hm⟩ := exists_setOf_pow_dvd_sub_one_subset
    (isOpen_compl_singleton.mem_nhds (Ne.symm hne))
  exact hm (mem_congruenceSubgroup_iff.mp (Subgroup.mem_iInf.mp hg m)) rfl

/-- Reduction modulo {lean}`p` identifies the quotient by the first congruence subgroup with
$`\operatorname{SL}_n(\mathbb{F}_p)`. -/
noncomputable def firstCongruenceSubgroupQuotientEquiv :
    (SpecialLinearGroup n ℤ_[p] ⧸ firstCongruenceSubgroup n p) ≃*
      SpecialLinearGroup n (ZMod p) :=
  QuotientGroup.quotientKerEquivOfSurjective _
    (SpecialLinearGroup.map_surjective _ (ZMod.ringHom_surjective _))

/-- The quotient equivalence sends the class of a matrix to its reduction modulo {lean}`p`. -/
@[simp]
theorem firstCongruenceSubgroupQuotientEquiv_mk (g : SpecialLinearGroup n ℤ_[p]) :
    firstCongruenceSubgroupQuotientEquiv n p (QuotientGroup.mk g) =
      SpecialLinearGroup.map toZMod g := by
  rfl

/-- The index of the first congruence subgroup of $`\operatorname{SL}_n(\mathbb{Z}_p)` is the order
of $`\operatorname{SL}_n(\mathbb{F}_p)`: reduction modulo {lean}`p` maps
$`\operatorname{SL}_n(\mathbb{Z}_p)` onto $`\operatorname{SL}_n(\mathbb{F}_p)`, since
$`\mathbb{Z}_p` is local. -/
theorem index_firstCongruenceSubgroup :
    (firstCongruenceSubgroup n p).index = Nat.card (SpecialLinearGroup n (ZMod p)) := by
  rw [Subgroup.index_eq_card, Nat.card_congr (firstCongruenceSubgroupQuotientEquiv n p).toEquiv]

/-- The first congruence subgroup of $`\operatorname{SL}_2(\mathbb{Z}_p)` has index
$`|\operatorname{SL}_2(\mathbb{F}_p)| = p(p^2 - 1)`. -/
theorem index_firstCongruenceSubgroup_fin_two :
    (firstCongruenceSubgroup (Fin 2) p).index = p * (p ^ 2 - 1) := by
  rw [index_firstCongruenceSubgroup, natCard_SL_fin_two_zmod]

/-! ### Products of first congruence subgroups -/

variable (ι : Type*)

/-- The product $`G_1^{\iota}` of copies of the first congruence subgroup, as the subgroup of
$`\iota \to \operatorname{SL}_n(\mathbb{Z}_p)` whose every coordinate lies in $`G_1`. For
{forward_lean}`ι = Fin m` and {forward_lean}`n = Fin 2` this is the group $`G = G_1^m` of Fu. -/
noncomputable def firstCongruenceProduct : Subgroup (ι → SpecialLinearGroup n ℤ_[p]) :=
  Subgroup.pi Set.univ fun _ ↦ firstCongruenceSubgroup n p

/-- The product of first congruence subgroups is {name}`Subgroup.pi` of copies of $`G_1`. -/
theorem firstCongruenceProduct_def :
    firstCongruenceProduct n p ι = Subgroup.pi Set.univ fun _ ↦ firstCongruenceSubgroup n p :=
  (rfl)

variable {n p ι} in
/-- A family of determinant-one matrices lies in $`G_1^{\iota}` exactly when each of them lies in
$`G_1`. -/
@[simp]
theorem mem_firstCongruenceProduct_iff {g : ι → SpecialLinearGroup n ℤ_[p]} :
    g ∈ firstCongruenceProduct n p ι ↔ ∀ i, g i ∈ firstCongruenceSubgroup n p := by
  simp [firstCongruenceProduct_def, Subgroup.mem_pi]

/-- The product $`G_1^{\iota}` is the kernel of reduction modulo {lean}`p`, coordinatewise, from
$`\operatorname{SL}_n(\mathbb{Z}_p)^{\iota}` to $`\operatorname{SL}_n(\mathbb{F}_p)^{\iota}`. -/
theorem ker_compLeft_specialLinearGroupMap_toZMod :
    (MonoidHom.compLeft (SpecialLinearGroup.map (n := n) (toZMod (p := p))) ι).ker =
      firstCongruenceProduct n p ι := by
  ext g
  simp [funext_iff, mem_firstCongruenceSubgroup_iff_map_eq_one]

instance : (firstCongruenceProduct n p ι).Normal :=
  ker_compLeft_specialLinearGroupMap_toZMod n p ι ▸ MonoidHom.normal_ker _

/-- A product of finitely many copies of the first congruence subgroup is open. -/
theorem isOpen_firstCongruenceProduct [Finite ι] :
    IsOpen (firstCongruenceProduct n p ι : Set (ι → SpecialLinearGroup n ℤ_[p])) := by
  rw [firstCongruenceProduct_def, Subgroup.coe_pi]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_firstCongruenceSubgroup n p

/-- A product of copies of the first congruence subgroup is closed. -/
instance isClosed_firstCongruenceProduct :
    IsClosed (firstCongruenceProduct n p ι : Set (ι → SpecialLinearGroup n ℤ_[p])) := by
  rw [firstCongruenceProduct_def, Subgroup.coe_pi]
  exact isClosed_set_pi fun _ _ ↦ isClosed_firstCongruenceSubgroup n p

/-- The index of $`G_1^{\iota}` in $`\operatorname{SL}_n(\mathbb{Z}_p)^{\iota}` is
$`|\operatorname{SL}_n(\mathbb{F}_p)|^{|\iota|}`. -/
theorem index_firstCongruenceProduct [Fintype ι] :
    (firstCongruenceProduct n p ι).index =
      Nat.card (SpecialLinearGroup n (ZMod p)) ^ Fintype.card ι := by
  rw [firstCongruenceProduct_def, Subgroup.index_pi, index_firstCongruenceSubgroup,
    Finset.prod_const, Finset.card_univ]

/-- The index of $`G_1^{\iota}` in $`\operatorname{SL}_2(\mathbb{Z}_p)^{\iota}` is
$`(p(p^2 - 1))^{|\iota|}`. -/
theorem index_firstCongruenceProduct_fin_two [Fintype ι] :
    (firstCongruenceProduct (Fin 2) p ι).index = (p * (p ^ 2 - 1)) ^ Fintype.card ι := by
  rw [index_firstCongruenceProduct, ← index_firstCongruenceSubgroup,
    index_firstCongruenceSubgroup_fin_two]

/-- The product $`G_1^{\iota}`, with its topology as a subgroup of
$`\operatorname{SL}_n(\mathbb{Z}_p)^{\iota}`, is isomorphic as a topological group to the product of
copies of $`G_1`, each with its topology as a subgroup of $`\operatorname{SL}_n(\mathbb{Z}_p)`. -/
noncomputable def firstCongruenceProduct.continuousMulEquivPi :
    firstCongruenceProduct n p ι ≃ₜ* (ι → firstCongruenceSubgroup n p) :=
  -- `firstCongruenceProduct n p ι` is by definition this `Subgroup.pi`, as
  -- `firstCongruenceProduct_def` records
  Subgroup.piContinuousMulEquiv fun _ ↦ firstCongruenceSubgroup n p

/-- The {lean}`i`-th coordinate of the image of $`g \in G_1^{\iota}` in $`\iota \to G_1` is the
{lean}`i`-th coordinate of {lean}`g`. -/
@[simp]
theorem firstCongruenceProduct.coe_continuousMulEquivPi_apply (g : firstCongruenceProduct n p ι)
    (i : ι) :
    (continuousMulEquivPi n p ι g i : SpecialLinearGroup n ℤ_[p]) =
      (g : ι → SpecialLinearGroup n ℤ_[p]) i :=
  Subgroup.coe_piContinuousMulEquiv_apply _ g i

/-- The inverse of {name}`firstCongruenceProduct.continuousMulEquivPi` assembles the coordinates
into an element of $`G_1^{\iota}`. -/
@[simp]
theorem firstCongruenceProduct.coe_continuousMulEquivPi_symm_apply
    (g : ι → firstCongruenceSubgroup n p) :
    ((continuousMulEquivPi n p ι).symm g : ι → SpecialLinearGroup n ℤ_[p]) =
      fun i ↦ (g i : SpecialLinearGroup n ℤ_[p]) :=
  Subgroup.coe_piContinuousMulEquiv_symm_apply _ g

/-! ### Degenerate products and particular elements -/

/-- An empty product of first congruence subgroups is the whole of the trivial group
$`\operatorname{SL}_n(\mathbb{Z}_p)^{\iota}`. -/
theorem firstCongruenceProduct_eq_top_of_isEmpty [IsEmpty ι] : firstCongruenceProduct n p ι = ⊤ :=
  Subsingleton.elim _ _

variable {p}

/-- The unipotent matrix {lean}`!![1, a; 0, 1]` lies in the first congruence subgroup of
$`\operatorname{SL}_2(\mathbb{Z}_p)` exactly when $`p \mid a`. So
$`\begin{pmatrix} 1 & p \\ 0 & 1 \end{pmatrix} \in G_1` while
$`\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \notin G_1`: membership constrains all entries of
$`g - 1`, not only the determinant. -/
theorem mk_upperRight_mem_firstCongruenceSubgroup_iff (a : ℤ_[p]) :
    SpecialLinearGroup.mk !![1, a; 0, 1] (by simp) ∈ firstCongruenceSubgroup (Fin 2) p ↔
      (p : ℤ_[p]) ∣ a := by
  simp [mem_firstCongruenceSubgroup_iff, Fin.forall_fin_two, one_fin_two]

/-- The matrix $`-1` lies in the first congruence subgroup of $`\operatorname{SL}_2(\mathbb{Z}_p)`
exactly when $`p = 2`. So for odd {lean}`p` the group $`G_1` does not contain $`-1`, while
$`G_1 \le \operatorname{SL}_2(\mathbb{Z}_2)` has an element of order two. -/
theorem neg_one_mem_firstCongruenceSubgroup_iff :
    (-1 : SpecialLinearGroup (Fin 2) ℤ_[p]) ∈ firstCongruenceSubgroup (Fin 2) p ↔ p = 2 := by
  have h2 : (p : ℤ_[p]) ∣ 2 ↔ p = 2 := by
    rw [← toZMod_eq_zero_iff_dvd, map_ofNat, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff,
      Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two]
  have hneg : (-1 - 1 : ℤ_[p]) = -2 := by norm_num
  simp [mem_firstCongruenceSubgroup_iff, Fin.forall_fin_two, one_fin_two, hneg, ← h2]

end TauCeti
