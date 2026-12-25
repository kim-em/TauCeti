/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Monster.ShortElements.Basic
import TauCeti.GroupTheory.Automorphism.Outer.Basic
import TauCeti.GroupTheory.IsPerfect
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.NormalClosure
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Order
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.ParkerLoop
import TauCeti.RepresentationTheory.ToMultiplicative
import scripts.DocRoles

set_option doc.verso true

/-!
# The automorphisms of Conway's group $`Q_x` above $`\mathrm{Co}_1`

Conway's group $`Q_x`, the diagonal extension of the Parker loop, is an extraspecial group of order
$`2^{25}` whose quotient by its centre is the Leech lattice modulo two, $`\Lambda / 2\Lambda`
({name}`TauCeti.BinaryGolay.leechModTwoHom`). Every automorphism of $`Q_x` preserves the centre, so
it induces an automorphism of $`\Lambda / 2\Lambda` ({name}`TauCeti.BinaryGolay.leechModTwoAutHom`),
and the automorphisms inducing the identity are exactly the inner ones
({name}`TauCeti.BinaryGolay.ker_leechModTwoAutHom`), because $`Q_x` is finite and extraspecial.

The first Conway group $`\mathrm{Co}_1` acts faithfully on $`\Lambda / 2\Lambda`. The automorphisms
of $`Q_x` that induce on $`\Lambda / 2\Lambda` the action of an element of $`\mathrm{Co}_1` form the
subgroup {forward}`TauCeti.BinaryGolay.conwayAut`. The element of $`\mathrm{Co}_1` is unique, which
gives a homomorphism {forward}`TauCeti.BinaryGolay.conwayAutHom` to $`\mathrm{Co}_1`. It is onto,
because every element of $`\mathrm{Co}_1` lifts to an automorphism of $`Q_x`, and its kernel
consists of the inner automorphisms, a copy of $`Q_x` modulo its centre. Hence the group is an
extension of $`\mathrm{Co}_1` by an elementary abelian group of order $`2^{24}`, of order
$`2^{24} \cdot |\mathrm{Co}_1|`.

An automorphism above an element $`g` of $`\mathrm{Co}_1` sends an element $`x` of $`Q_x` to one of
the two elements above $`g \cdot [x]`, where $`[x]` is the image of $`x` in $`\Lambda / 2\Lambda`. A
noncentral element of $`Q_x` is conjugate to the other element with the same image in
$`\Lambda / 2\Lambda`, so for noncentral $`x` both occur: either element above $`g \cdot [x]` is the
value at $`x` of an automorphism above $`g`
({forward}`TauCeti.BinaryGolay.exists_conwayAutHom_eq_and_apply_eq`). A central element is fixed by
every automorphism. Hence the stabilizer of an element $`x` maps onto the stabilizer in
$`\mathrm{Co}_1` of the image of $`x` ({forward}`TauCeti.BinaryGolay.map_conwayAutHom_stabilizer`),
and the automorphisms in it above the identity are the conjugations by the centralizer of $`x`
({forward}`TauCeti.BinaryGolay.ker_conwayAutHom_inf_stabilizer`).

The group preserves the short elements of $`Q_x`, the elements above the classes of the minimal
vectors of the Leech lattice, so it acts on the module $`98280_x`
({name}`TauCeti.BinaryGolay.shortRep`). It is transitive on the $`196560` short elements, and the
stabilizer of a short element has order $`2^{23} \cdot |\mathrm{Co}_2|`
({forward}`TauCeti.BinaryGolay.natCard_stabilizer_conwayAut_of_mem_shortElements`): it is an
extension of the stabilizer in $`\mathrm{Co}_1` of the class of a minimal vector, of the order of
the second Conway group, by a group of order $`2^{23}`. The group also contains the automorphisms of
$`Q_x` given by the standard automorphisms of the Parker loop.

In Conway's construction of the Monster, the involution centralizer $`2^{1+24}.\mathrm{Co}_1` acts
on its normal subgroup $`Q_x` by conjugation, and the automorphisms it induces are those above
$`\mathrm{Co}_1`; the stabilizer of a short element then corresponds to the centralizer of a short
involution, of shape $`2^{1+23}.\mathrm{Co}_2`. That construction is not carried out in this file.

## Main definitions

* {forward}`TauCeti.BinaryGolay.conwayAut`: the group of the automorphisms of $`Q_x` above
  $`\mathrm{Co}_1`.
* {forward}`TauCeti.BinaryGolay.conwayAutHom`: the homomorphism from that group onto
  $`\mathrm{Co}_1`.

## Main results

* {forward}`TauCeti.BinaryGolay.mem_conwayAut_iff`: an automorphism of $`Q_x` is above
  $`\mathrm{Co}_1` exactly when some element of $`\mathrm{Co}_1` induces the same map of
  $`\Lambda / 2\Lambda`.
* {forward}`TauCeti.BinaryGolay.leechModTwoAutHom_conwayAut_apply`,
  {forward}`TauCeti.BinaryGolay.leechModTwoHom_conwayAut_apply`: an automorphism above
  $`\mathrm{Co}_1` induces on $`\Lambda / 2\Lambda` the action of the element of $`\mathrm{Co}_1`
  below it, so the homomorphism from $`Q_x` onto $`\Lambda / 2\Lambda` is equivariant.
* {forward}`TauCeti.BinaryGolay.conwayAutHom_surjective`,
  {forward}`TauCeti.BinaryGolay.ker_conwayAutHom`: the homomorphism to $`\mathrm{Co}_1` is onto,
  with kernel the inner automorphisms ({forward}`TauCeti.BinaryGolay.range_conj_le_conwayAut`,
  {forward}`TauCeti.BinaryGolay.conwayAutHom_eq_one_iff`).
* {forward}`TauCeti.BinaryGolay.natCard_conwayAut`: the group has order
  $`2^{24} \cdot |\mathrm{Co}_1|`.
* {forward}`TauCeti.BinaryGolay.conwayAut_le_commutator_sup_range_conj`: the group is generated by
  its commutators and the inner automorphisms of $`Q_x`, because $`\mathrm{Co}_1` is perfect.
* {forward}`TauCeti.BinaryGolay.toMulAut_mem_conwayAut`,
  {forward}`TauCeti.BinaryGolay.conwayAutHom_toMulAut`: the standard automorphisms of the loop are
  above $`\mathrm{Co}_1`, over the coordinate permutations.
* {forward}`TauCeti.BinaryGolay.exists_conwayAutHom_eq_and_apply_eq`: for a noncentral element $`x`
  and $`g` in $`\mathrm{Co}_1`, either element above $`g \cdot [x]` is the value at $`x` of an
  automorphism above $`g`.
* {forward}`TauCeti.BinaryGolay.map_conwayAutHom_stabilizer`,
  {forward}`TauCeti.BinaryGolay.ker_conwayAutHom_inf_stabilizer`: the stabilizer of an element maps
  onto the stabilizer of its image in $`\mathrm{Co}_1`, and its automorphisms above the identity are
  the conjugations by the centralizer of the element.
* {forward}`TauCeti.BinaryGolay.conwayAut_le_shortAut`: the automorphisms above $`\mathrm{Co}_1`
  preserve the short elements.
* {forward}`TauCeti.BinaryGolay.exists_conwayAut_apply_eq_of_mem_shortElements`,
  {forward}`TauCeti.BinaryGolay.orbit_conwayAut_of_mem_shortElements`: they are transitive on the
  short elements.
* {forward}`TauCeti.BinaryGolay.natCard_stabilizer_conwayAut_of_mem_shortElements`: the stabilizer
  of a short element has order $`2^{23} \cdot |\mathrm{Co}_2|`.

## References

* J. H. Conway, _A simple construction for the Fischer–Griess monster group_, Invent. Math.
  *79* (1985), 513–540.
* G. Höhn and M. Seysen, _The order of the Monster finite simple group_, arXiv:2508.01037,
  §2.1.
-/

public section

noncomputable section

namespace TauCeti.BinaryGolay

open BinaryCode CodeLoop Sporadic

variable (θ : LoopFactorSet code)

/-! ### The automorphisms above $`\mathrm{Co}_1` -/

variable {θ} in
/-- The automorphism of $`\Lambda / 2\Lambda` induced by an automorphism {lean}`α` of $`Q_x` is the
action of the element {lean}`g` of $`\mathrm{Co}_1` exactly when the image of $`\alpha x` is
{lean}`g` applied to the image of $`x`, for every $`x`. -/
private theorem leechModTwoAutHom_eq_toMulAut_reductionHom_iff
    {α : MulAut (DiagonalExtension θ)} {g : Co1} :
    leechModTwoAutHom θ α = Representation.toMulAut Co1.reductionHom g ↔
      ∀ x, leechModTwoHom θ (α x) = .ofAdd (g • (leechModTwoHom θ x).toAdd) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ MulEquiv.ext fun v ↦ ?_⟩
  · rw [← leechModTwoAutHom_apply_leechModTwoHom, h, Representation.toMulAut_apply,
      Co1.smul_modTwo_def]
  · obtain ⟨x, rfl⟩ := leechModTwoHom_surjective θ v
    rw [leechModTwoAutHom_apply_leechModTwoHom, h, Representation.toMulAut_apply,
      Co1.smul_modTwo_def]

/-- *The group of the automorphisms of Conway's group $`Q_x` above $`\mathrm{Co}_1`*: the
automorphisms of $`Q_x` that induce on its quotient by the centre, the Leech lattice modulo two, the
action of an element of the first Conway group. -/
def conwayAut : Subgroup (MulAut (DiagonalExtension θ)) :=
  (Representation.toMulAut Co1.reductionHom).range.comap (leechModTwoAutHom θ)

variable {θ}

/-- An automorphism of $`Q_x` is above $`\mathrm{Co}_1` exactly when the automorphism it induces on
the Leech lattice modulo two is the action of an element of $`\mathrm{Co}_1`. -/
private theorem mem_conwayAut_iff_mem_range {α : MulAut (DiagonalExtension θ)} :
    α ∈ conwayAut θ ↔
      leechModTwoAutHom θ α ∈ (Representation.toMulAut Co1.reductionHom).range :=
  Iff.rfl

/-- An automorphism {lean}`α` of $`Q_x` is above $`\mathrm{Co}_1` exactly when some element $`g` of
$`\mathrm{Co}_1` induces the same map of the Leech lattice modulo two: the image of $`\alpha x` is
$`g` applied to the image of $`x`. -/
theorem mem_conwayAut_iff {α : MulAut (DiagonalExtension θ)} :
    α ∈ conwayAut θ ↔ ∃ g : Co1, ∀ x,
      leechModTwoHom θ (α x) = .ofAdd (g • (leechModTwoHom θ x).toAdd) := by
  rw [mem_conwayAut_iff_mem_range, MonoidHom.mem_range]
  exact exists_congr fun g ↦ eq_comm.trans leechModTwoAutHom_eq_toMulAut_reductionHom_iff

variable (θ) in
/-- *The homomorphism to $`\mathrm{Co}_1` from the group of the automorphisms of $`Q_x` above
$`\mathrm{Co}_1`*, sending an automorphism to the element of the first Conway group that induces the
same map of the Leech lattice modulo two. That element is unique, because $`\mathrm{Co}_1` acts
faithfully. -/
def conwayAutHom : conwayAut θ →* Co1 :=
  (MonoidHom.ofInjective
      (Representation.toMulAut_injective Co1.reductionHom_injective)).symm.toMonoidHom.comp
    ((leechModTwoAutHom θ).subgroupComap (Representation.toMulAut Co1.reductionHom).range)

/-- The element of $`\mathrm{Co}_1` below an automorphism of $`Q_x` acts on the Leech lattice modulo
two as the automorphism induced by it. -/
private theorem toMulAut_reductionHom_conwayAutHom (α : conwayAut θ) :
    Representation.toMulAut Co1.reductionHom (conwayAutHom θ α) = leechModTwoAutHom θ α := by
  -- By definition, `conwayAutHom θ α` is the preimage of the induced automorphism under the
  -- isomorphism from `Co₁` onto the range of its action.
  rw [← MonoidHom.ofInjective_apply (Representation.toMulAut_injective Co1.reductionHom_injective)]
  exact congrArg Subtype.val (MulEquiv.apply_symm_apply _
    ((leechModTwoAutHom θ).subgroupComap _ α))

/-- *An automorphism of $`Q_x` above $`\mathrm{Co}_1` induces on the Leech lattice modulo two the
action of the element of $`\mathrm{Co}_1` below it*, the element
{name}`TauCeti.BinaryGolay.conwayAutHom`. -/
@[simp]
theorem leechModTwoAutHom_conwayAut_apply (α : conwayAut θ)
    (v : Multiplicative (QuotSMulTop (2 : ℤ) leechLattice)) :
    leechModTwoAutHom θ α v = .ofAdd (conwayAutHom θ α • v.toAdd) := by
  rw [← toMulAut_reductionHom_conwayAutHom, Representation.toMulAut_apply, Co1.smul_modTwo_def]

/-- The element of $`\mathrm{Co}_1` below an automorphism {lean}`α` of $`Q_x` is {lean}`g` exactly
when {lean}`g` induces the same map of the Leech lattice modulo two as {lean}`α`. -/
theorem conwayAutHom_eq_iff {α : conwayAut θ} {g : Co1} :
    conwayAutHom θ α = g ↔ ∀ x, leechModTwoHom θ ((α : MulAut (DiagonalExtension θ)) x) =
      .ofAdd (g • (leechModTwoHom θ x).toAdd) := by
  rw [← leechModTwoAutHom_eq_toMulAut_reductionHom_iff, ← toMulAut_reductionHom_conwayAutHom,
    (Representation.toMulAut_injective Co1.reductionHom_injective).eq_iff]

/-- *The homomorphism from $`Q_x` onto the Leech lattice modulo two is equivariant for the
automorphisms above $`\mathrm{Co}_1`*: the image of $`\alpha x` is the element
{name}`TauCeti.BinaryGolay.conwayAutHom` of $`\mathrm{Co}_1` below {lean}`α` applied to the image of
{lean}`x`.
-/
@[simp]
theorem leechModTwoHom_conwayAut_apply (α : conwayAut θ) (x : DiagonalExtension θ) :
    leechModTwoHom θ ((α : MulAut (DiagonalExtension θ)) x) =
      .ofAdd (conwayAutHom θ α • (leechModTwoHom θ x).toAdd) :=
  conwayAutHom_eq_iff.mp rfl x

variable (θ) in
/-- *Every element of $`\mathrm{Co}_1` is below an automorphism of $`Q_x`*: the homomorphism
{name}`TauCeti.BinaryGolay.conwayAutHom` is onto the first Conway group. -/
theorem conwayAutHom_surjective : Function.Surjective (conwayAutHom θ) := fun g ↦
  let ⟨α, hα⟩ := Co1.exists_mulAut_leechModTwoHom_eq θ g
  ⟨⟨α, mem_conwayAut_iff.mpr ⟨g, hα⟩⟩, conwayAutHom_eq_iff.mpr hα⟩

/-! ### The inner automorphisms -/

variable (θ) in
/-- *The inner automorphisms of $`Q_x` are above $`\mathrm{Co}_1`*: they induce the identity of the
Leech lattice modulo two. -/
theorem range_conj_le_conwayAut :
    (MulAut.conj : DiagonalExtension θ →* _).range ≤ conwayAut θ := by
  rw [← ker_leechModTwoAutHom, conwayAut]
  exact MonoidHom.ker_le_comap _ _

variable (θ) in
/-- Conjugation by an element of $`Q_x` is an automorphism above $`\mathrm{Co}_1`. -/
theorem conj_mem_conwayAut (y : DiagonalExtension θ) : MulAut.conj y ∈ conwayAut θ :=
  range_conj_le_conwayAut θ ⟨y, rfl⟩

/-- An automorphism of $`Q_x` above $`\mathrm{Co}_1` is above the identity exactly when it is inner.
-/
theorem conwayAutHom_eq_one_iff {α : conwayAut θ} :
    conwayAutHom θ α = 1 ↔ ∃ y, MulAut.conj y = (α : MulAut (DiagonalExtension θ)) := by
  -- Both sides say that `α` induces the identity of the Leech lattice modulo two.
  rw [← MonoidHom.mem_range, ← ker_leechModTwoAutHom, MonoidHom.mem_ker,
    ← toMulAut_reductionHom_conwayAutHom,
    map_eq_one_iff _ (Representation.toMulAut_injective Co1.reductionHom_injective)]

/-- The inner automorphisms of $`Q_x` are above the identity of $`\mathrm{Co}_1`. -/
@[simp]
theorem conwayAutHom_conj (y : DiagonalExtension θ) :
    conwayAutHom θ ⟨MulAut.conj y, conj_mem_conwayAut θ y⟩ = 1 :=
  conwayAutHom_eq_one_iff.mpr ⟨y, rfl⟩

variable (θ) in
/-- *The kernel of the homomorphism to $`\mathrm{Co}_1` consists of the inner automorphisms of
$`Q_x`.* -/
theorem ker_conwayAutHom :
    (conwayAutHom θ).ker =
      (MulAut.conj : DiagonalExtension θ →* _).range.subgroupOf (conwayAut θ) := by
  ext α
  rw [MonoidHom.mem_ker, conwayAutHom_eq_one_iff, Subgroup.mem_subgroupOf, MonoidHom.mem_range]

variable (θ) in
/-- *The group of the automorphisms of $`Q_x` above $`\mathrm{Co}_1` has order
$`2^{24} \cdot |\mathrm{Co}_1|`*, the order of a group of shape $`2^{24}.\mathrm{Co}_1`: it maps
onto $`\mathrm{Co}_1`, and the kernel is the group of inner automorphisms of $`Q_x`, a copy of the
Leech lattice modulo two. -/
theorem natCard_conwayAut : Nat.card (conwayAut θ) = 69755919563168164085760000 := by
  -- The kernel is the group of inner automorphisms, a copy of `Q_x` modulo its centre, which is
  -- the Leech lattice modulo two.
  have hker : Nat.card (conwayAutHom θ).ker = 2 ^ 24 := by
    rw [ker_conwayAutHom,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (range_conj_le_conwayAut θ)).toEquiv,
      ← Nat.card_congr (MulAut.quotientCenterEquivRangeConj (DiagonalExtension θ)).toEquiv,
      Nat.card_congr (centerQuotientEquivLeechModTwo θ).toEquiv,
      Nat.card_congr Multiplicative.toAdd, natCard_quotSMulTop_two_leechLattice]
  rw [← Subgroup.card_ker_mul_card_of_surjective (conwayAutHom_surjective θ), hker, card_Co1]
  norm_num

variable (θ) in
/-- *The group of the automorphisms of $`Q_x` above $`\mathrm{Co}_1` is generated by its commutators
and the inner automorphisms of $`Q_x`*: it maps onto the perfect group $`\mathrm{Co}_1`, with kernel
the inner automorphisms. -/
theorem conwayAut_le_commutator_sup_range_conj :
    conwayAut θ ≤
      ⁅conwayAut θ, conwayAut θ⁆ ⊔ (MulAut.conj : DiagonalExtension θ →* _).range := by
  -- Among the subgroups of `conwayAut θ`, the commutator subgroup and the kernel of the map onto
  -- the perfect group `Co₁` generate everything, and both lie in the subgroup on the right.
  have h := Group.IsPerfect.commutator_sup_ker_eq_top (conwayAutHom_surjective θ)
  refine Subgroup.subgroupOf_eq_top.mp (top_le_iff.mp (h.ge.trans (sup_le ?_ ?_)))
  · simp [← Subgroup.map_subtype_le_map_subtype, Subgroup.map_subtype_commutator,
      Subgroup.commutator_le_self]
  · rw [ker_conwayAutHom]
    exact Subgroup.subgroupOf_mono _ le_sup_right

/-! ### Standard automorphisms -/

/-- *The standard automorphisms of the loop are above $`\mathrm{Co}_1`*: a standard automorphism
above the coordinate permutation $`\sigma` acts on $`Q_x`, and induces on the Leech lattice modulo
two the action of the coordinate permutation $`\pi_{\sigma}` in $`\mathrm{Co}_1`. -/
theorem toMulAut_mem_conwayAut (p : standardAut θ) :
    MulDistribMulAction.toMulAut (standardAut θ) (DiagonalExtension θ) p ∈ conwayAut θ :=
  mem_conwayAut_iff.mpr ⟨_, leechModTwoHom_smul θ p⟩

/-- The element of $`\mathrm{Co}_1` below the automorphism of $`Q_x` given by a standard
automorphism of the loop above the coordinate permutation $`\sigma` is the coordinate permutation
$`\pi_{\sigma}`. -/
theorem conwayAutHom_toMulAut (p : standardAut θ) :
    conwayAutHom θ ⟨_, toMulAut_mem_conwayAut p⟩ =
      (Co0.coordPermHom ((AdditiveCode.permutationAutToAddSubgroupMulEquiv
        BinaryGolay.code).symm p.val.2) : Co1) :=
  conwayAutHom_eq_iff.mpr (leechModTwoHom_smul θ p)

/-! ### The values of the automorphisms above an element of $`\mathrm{Co}_1`, and stabilizers -/

/-- *An automorphism above a given element of $`\mathrm{Co}_1` with either of the two possible
values*: if {lean}`x` is a noncentral element of $`Q_x` and the image of {lean}`y` in the Leech
lattice modulo two is {lean}`g` applied to the image of {lean}`x`, for {lean}`g` in
$`\mathrm{Co}_1`, then some automorphism of $`Q_x` above {lean}`g` sends {lean}`x` to {lean}`y`. Any
automorphism above {lean}`g` sends {lean}`x` to {lean}`y` or to the other element with the same
image as {lean}`y`, and the two are conjugate in $`Q_x`, because $`Q_x` is extraspecial. -/
theorem exists_conwayAutHom_eq_and_apply_eq {x y : DiagonalExtension θ}
    (hx : x ∉ Subgroup.center (DiagonalExtension θ)) {g : Co1}
    (h : leechModTwoHom θ y = .ofAdd (g • (leechModTwoHom θ x).toAdd)) :
    ∃ α : conwayAut θ, conwayAutHom θ α = g ∧ (α : MulAut (DiagonalExtension θ)) x = y := by
  obtain ⟨α, rfl⟩ := conwayAutHom_surjective θ g
  -- The elements `α x` and `y` have the same image, and `α x` is not central, so they are
  -- conjugate.
  have hαx : (α : MulAut (DiagonalExtension θ)) x ∉ Subgroup.center (DiagonalExtension θ) :=
    fun hc ↦ hx (Subgroup.comap_center_le_center (MulEquiv.injective _) (Subgroup.mem_comap.mpr hc))
  have hy : y * ((α : MulAut (DiagonalExtension θ)) x)⁻¹ ∈
      Subgroup.center (DiagonalExtension θ) := by
    rw [← ker_leechModTwoHom, MonoidHom.mem_ker, map_mul, map_inv, h,
      ← leechModTwoHom_conwayAut_apply, mul_inv_cancel]
  obtain ⟨c, hc⟩ := isConj_iff.mp
    (((isExtraspecial_diagonalExtension_codeLoop θ).isConj_iff_mul_inv_mem_center hαx).mpr hy)
  exact ⟨⟨MulAut.conj c, conj_mem_conwayAut θ c⟩ * α,
    by rw [map_mul, conwayAutHom_conj, one_mul], by simpa using hc⟩

/-- *The stabilizer of an element of $`Q_x` among the automorphisms above $`\mathrm{Co}_1` maps onto
the stabilizer in $`\mathrm{Co}_1` of its image* in the Leech lattice modulo two. For a noncentral
element this holds because an automorphism above a given element of $`\mathrm{Co}_1` can be composed
with a conjugation, and a central element is fixed by every automorphism of $`Q_x`. -/
theorem map_conwayAutHom_stabilizer (x : DiagonalExtension θ) :
    (MulAction.stabilizer (conwayAut θ) x).map (conwayAutHom θ) =
      MulAction.stabilizer Co1 (leechModTwoHom θ x).toAdd := by
  ext g
  simp only [Subgroup.mem_map, MulAction.mem_stabilizer_iff, Subgroup.smul_def, MulAut.smul_def]
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨α, hα, rfl⟩
    have h := leechModTwoHom_conwayAut_apply α x
    rw [hα] at h
    exact Multiplicative.ofAdd.injective (h.symm.trans (ofAdd_toAdd _).symm)
  · by_cases hx : x ∈ Subgroup.center (DiagonalExtension θ)
    · -- A central element is the identity or `x_{-1}`, and every automorphism fixes both.
      obtain ⟨α, rfl⟩ := conwayAutHom_surjective θ g
      refine ⟨α, ?_, rfl⟩
      rcases DiagonalExtension.mem_center_iff_eq_one_or.mp hx with rfl | rfl
      · exact map_one _
      · exact DiagonalExtension.map_ofLoop_neg_one _
    · obtain ⟨α, rfl, hα⟩ := exists_conwayAutHom_eq_and_apply_eq hx (y := x) (g := g)
        (by rw [hg, ofAdd_toAdd])
      exact ⟨α, hα, rfl⟩

/-- *The automorphisms above the identity of $`\mathrm{Co}_1` that fix an element {lean}`x` of
$`Q_x` are the conjugations by the elements commuting with {lean}`x`.* Together with
{name}`TauCeti.BinaryGolay.map_conwayAutHom_stabilizer` this describes the stabilizer of {lean}`x`
as an extension of the stabilizer of its image in $`\mathrm{Co}_1` by the centralizer of {lean}`x`
in $`Q_x` modulo the centre. -/
theorem ker_conwayAutHom_inf_stabilizer (x : DiagonalExtension θ) :
    (conwayAutHom θ).ker ⊓ MulAction.stabilizer (conwayAut θ) x =
      ((Subgroup.centralizer {x}).map MulAut.conj).subgroupOf (conwayAut θ) := by
  rw [ker_conwayAutHom, ← MulAction.stabilizer_comap_conj_eq_centralizer_singleton,
    Subgroup.map_comap_eq, ← MulAction.stabilizer_subgroupOf]
  simp only [Subgroup.subgroupOf, Subgroup.comap_inf]

/-! ### The action on the short elements -/

variable (θ) in
/-- *The automorphisms of $`Q_x` above $`\mathrm{Co}_1` preserve the short elements*, because
$`\mathrm{Co}_1` preserves the classes of the minimal vectors in the Leech lattice modulo two. Hence
the group {name}`TauCeti.BinaryGolay.conwayAut` acts on the module $`98280_x` through
{name}`TauCeti.BinaryGolay.shortRep`. -/
theorem conwayAut_le_shortAut : conwayAut θ ≤ shortAut θ := fun α hα ↦ by
  obtain ⟨g, hg⟩ := mem_conwayAut_iff.mp hα
  refine mem_shortAut_iff.mpr fun x ↦ ?_
  rw [mem_shortElements_iff, hg, toAdd_ofAdd, Co1.smul_mem_normClassesModTwo_four_iff,
    mem_shortElements_iff]

/-- *The automorphisms of $`Q_x` above $`\mathrm{Co}_1` are transitive on the short elements*:
$`\mathrm{Co}_1` is transitive on the classes of the minimal vectors in the Leech lattice modulo
two, and the two short elements above a class are conjugate in $`Q_x`. -/
theorem exists_conwayAut_apply_eq_of_mem_shortElements {x y : DiagonalExtension θ}
    (hx : x ∈ shortElements θ) (hy : y ∈ shortElements θ) :
    ∃ α : conwayAut θ, (α : MulAut (DiagonalExtension θ)) x = y := by
  obtain ⟨g, hg⟩ := Co1.exists_smul_eq_of_mem_normClassesModTwo_four
    (mem_shortElements_iff.mp hx) (mem_shortElements_iff.mp hy)
  obtain ⟨α, -, hα⟩ := exists_conwayAutHom_eq_and_apply_eq (notMem_center_of_mem_shortElements hx)
    (y := y) (g := g) (by rw [hg, ofAdd_toAdd])
  exact ⟨α, hα⟩

/-- *The short elements of $`Q_x` form one orbit of the automorphisms above $`\mathrm{Co}_1`.* -/
theorem orbit_conwayAut_of_mem_shortElements {x : DiagonalExtension θ}
    (hx : x ∈ shortElements θ) : MulAction.orbit (conwayAut θ) x = shortElements θ := by
  ext y
  simp only [MulAction.mem_orbit_iff, Subgroup.smul_def, MulAut.smul_def]
  refine ⟨?_, exists_conwayAut_apply_eq_of_mem_shortElements hx⟩
  rintro ⟨α, rfl⟩
  exact (mem_shortAut_iff.mp (conwayAut_le_shortAut θ α.property) x).mpr hx

/-- *The stabilizer of a short element of $`Q_x` among the automorphisms above $`\mathrm{Co}_1` has
order $`2^{23} \cdot |\mathrm{Co}_2|`*, which is $`354883595661213696000`: the group has order
$`2^{24} \cdot |\mathrm{Co}_1|` and is transitive on the $`196560` short elements. The stabilizer is
an extension of the stabilizer in $`\mathrm{Co}_1` of a class of a minimal vector, of the order of
the second Conway group, by a group of order $`2^{23}`. -/
theorem natCard_stabilizer_conwayAut_of_mem_shortElements {x : DiagonalExtension θ}
    (hx : x ∈ shortElements θ) :
    Nat.card (MulAction.stabilizer (conwayAut θ) x) = 354883595661213696000 := by
  have h := (MulAction.stabilizer (conwayAut θ) x).index_mul_card
  rw [MulAction.index_stabilizer, orbit_conwayAut_of_mem_shortElements hx, ncard_shortElements,
    natCard_conwayAut] at h
  omega

end TauCeti.BinaryGolay
