/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating the decomposition of a group into cosets and a subgroup

For a subgroup $`s` of a group $`\alpha`, Mathlib's {name}`Subgroup.groupEquivQuotientProdSubgroup`
identifies $`\alpha` with $`(\alpha / s) \times s`, using the chosen representatives
{name}`Quotient.out` of the left cosets. It is built as a composite of equivalences through a
{name}`Sigma` type, one step of which is a cast along the equality of a coset with the fibre of the
quotient map, so its values are not available by unfolding. This file records them:

* {forward}`Subgroup.groupEquivQuotientProdSubgroup_symm_apply`: the pair $`(q, x)` goes to
  $`\operatorname{out}(q) \cdot x`;
* {forward}`Subgroup.groupEquivQuotientProdSubgroup_apply`: an element $`g` goes to its coset
  {forward_lean}`⟦g⟧` and the element $`\operatorname{out}([g])^{-1} \cdot g` of $`s`, with the
  projections
  {forward (full := Subgroup.groupEquivQuotientProdSubgroup_apply_fst)}`groupEquivQuotientProdSubgroup_apply_fst`
  and
  {forward (full := Subgroup.groupEquivQuotientProdSubgroup_apply_snd_coe)}`groupEquivQuotientProdSubgroup_apply_snd_coe`.

For an injective homomorphism $`p` from $`M` to $`N`, {forward}`MonoidHom.quotientRangeProdEquiv`
inverts this decomposition for {name}`MonoidHom.range` of $`p`, followed by inversion: the pair of a
left coset $`q` and $`m : M` is the element $`p(m) \cdot \operatorname{out}(q)^{-1}`
({forward}`MonoidHom.quotientRangeProdEquiv_apply`, and {forward}`MonoidHom.bijective_mul_out_inv`
for the same map on a sigma type).

The additive versions are generated for {name}`AddSubgroup.addGroupEquivQuotientProdAddSubgroup`.

{forward}`Subgroup.finite_leftRel` shows that every left-coset equivalence class of a finite
subgroup is finite.

The file also records how the chosen representatives behave along a tower of subgroups, along an
isomorphism of groups, and under translation:

* {forward}`Subgroup.mk_out_mul_out_bijective`: for $`K \le H`, the products
  $`\operatorname{out}(p) \cdot \operatorname{out}(k)` of chosen representatives of $`G / H` and of
  {lean}`fun {G : Type} [Group G] (H K : Subgroup G) => H ⧸ K.subgroupOf H` form a transversal of
  $`K` in $`G`;
* {forward}`Subgroup.mk_out_mul_map_out_bijective`: for an injective homomorphism $`c` from $`G` to
  $`G'`, the products $`\operatorname{out}(r) \cdot c(\operatorname{out}(s))` of chosen
  representatives of {lean}`fun {G G' : Type} [Group G] [Group G'] (c : G →* G') => G' ⧸ c.range`
  and of $`G / H` form a transversal of
  {lean}`fun {G G' : Type} [Group G] [Group G'] (c : G →* G') (H : Subgroup G) => H.map c`;
* {forward}`Subgroup.mk_mulEquiv_out_bijective`: an isomorphism $`e : G \simeq_{*} G'` carrying $`H`
  onto $`H'` carries the chosen representatives of $`G / H` to a transversal of $`H'` in $`G'`;
* {forward}`QuotientGroup.apply_out_mk`: a function invariant under right multiplication by $`H`
  takes the same value at $`g` and at the chosen representative of $`g H` (and
  {forward}`QuotientGroup.apply_out_mk_rightRel` is the analogue for right cosets $`H g`), and
  {forward}`QuotientGroup.apply_out_smul`: such a function takes the same value at
  $`a \cdot \operatorname{out}(q)` and at the chosen representative of $`a \cdot q`. Consequently
  {forward}`QuotientGroup.finite_support_comp_inv_mul` shows that a left translate
  $`g \mapsto f(x^{-1} \cdot g)` of a right $`H`-invariant $`f` supported on finitely many cosets is
  again supported on finitely many cosets, and {forward}`QuotientGroup.finsum_mulLeft_eq` that, for
  every right $`H`-invariant $`F`, with no assumption on its support, the {name}`finsum` of
  $`F(a \cdot \operatorname{out}(q))` over $`q \in G / H` equals that of
  $`F(\operatorname{out}(q))`. {forward}`QuotientGroup.sum_ite_out_inv_mul_mem` writes a function
  vanishing off finitely many cosets as the sum of its restrictions to them.
* {forward}`QuotientGroup.mul_mk_eq_mk_out_mul`: in a quotient group, $`q \cdot a` is the class of
  $`\operatorname{out}(q) \cdot a`.
* {forward}`Subgroup.out_mul_mul_out_inv_mem_iff`: conjugating $`g` by the chosen representative of
  a right coset $`q` lands in $`H` iff right multiplication by $`g` fixes $`q`.
* {forward}`QuotientGroup.mk_out_smul` and {forward}`QuotientGroup.mk_mul_out_smul`: the
  representative of a translated coset $`g \cdot q` lies in the coset of
  $`g \cdot \operatorname{out}(q)`, and {forward}`QuotientGroup.inv_smul_of_mk_eq` and
  {forward}`QuotientGroup.out_inv_smul`: the inverse of a representative of $`q`, for instance
  $`\operatorname{out}(q)^{-1}`, translates $`q` to the base point;
  {forward}`QuotientGroup.smul_mk_one_eq_mk`: the orbit map of the base point is the projection
  $`G \to G / H`.
* {forward}`QuotientGroup.outCocycle`: the element
  $`\operatorname{out}(g \cdot q)^{-1} \cdot g \cdot \operatorname{out}(q)` of $`H` relating the
  two, with the cocycle identity {forward}`QuotientGroup.outCocycle_mul`.
* {forward}`QuotientGroup.sectionOffset`: for any section $`s` of $`G \to G / H`, the element
  $`(s(g H))^{-1} \cdot g` of $`H`, which is right $`H`-equivariant
  ({forward}`QuotientGroup.sectionOffset_mul`).
* {forward}`QuotientGroup.iUnion_out_smul_eq` and
  {forward}`QuotientGroup.pairwise_disjoint_out_smul`: for an action on a type $`\alpha` and a set
  $`V \subseteq \alpha` mapped onto itself by $`H`, the translates $`\operatorname{out}(q) \cdot V`
  cover $`\bigcup g, g \cdot V`, and they are pairwise disjoint when every $`g \notin H` moves $`V`
  off itself. In particular, for $`K \le H`, {forward}`QuotientGroup.iUnion_out_smul_subgroupOf_eq`
  and {forward}`QuotientGroup.pairwise_disjoint_out_smul_subgroupOf` cut $`H` into the disjoint left
  cosets $`\operatorname{out}(q) \cdot K`, $`q \in H / (H \cap K)`.
* {forward}`QuotientGroup.map'_rightRel_bijective`: a homomorphism $`f` from $`G'` to $`G` with
  $`f^{-1}(H) \le H'`, carrying $`H'` into $`H` and inducing a surjection $`G' \to G / H`, induces a
  bijection of the right cosets of $`H'` onto those of $`H`.
* {forward}`QuotientGroup.quotientRightRelEquivQuotientLeftRel_mk` and
  {forward}`QuotientGroup.quotientRightRelEquivQuotientLeftRel_symm_mk`: the right-to-left-coset
  equivalence sends the right coset of $`x` to the left coset of $`x^{-1}`, and back;
  {forward}`QuotientGroup.mk_inv_out_quotientRightRelEquivQuotientLeftRel_symm`: the inverse of the
  chosen representative of the right coset matching $`q` lies in $`q`; and
  {forward}`QuotientGroup.quotientRightRelEquivQuotientLeftRel_symm_smul`: translating $`q` by
  $`g^{-1}` moves the matching right coset to that of the representative times $`g`.

All of these have additive versions. The tower-coordinate reconstruction rules retain the inverse
laws after the coordinate maps themselves have been evaluated on quotients. Finally,
{forward}`Subgroup.sum_out_smul_eq_relIndex_nsmul` sums an orbit map along a tower: for $`K \le H`
and an element $`m` of an additive commutative monoid on which $`G` acts, fixed by $`H`, the sum of
$`\operatorname{out}(q) \cdot m` over the cosets of $`K` is $`[H : K]` times the sum over the cosets
of $`H`. {forward}`Subgroup.smul_sum_out_smul` shows that, for a distributive action, the sum of
$`\operatorname{out}(q) \cdot m` over the cosets of $`H` is fixed by $`G`.
{forward}`Subgroup.finite_image_mk_of_inv_mul_mem` passes finiteness of the image of a set in
$`G / K` to $`G / L` when congruence modulo $`K` on the set implies congruence modulo $`L`.
{forward}`Subgroup.quotientMapOfLE_surjective` says that $`G / H \to G / K` is onto;
{forward}`Subgroup.quotientSubgroupOfEmbeddingOfLE_surjective_of_subset_mul` says that for
$`V \le U` with $`U \subseteq V H` every coset of $`U \cap H` in $`U` meets $`V`;
{forward}`Subgroup.quotientSubgroupOfEmbeddingOfLE_comp_quotientSubgroupOfMapOfLE_bijective` says
that for $`V \le U`, $`H' \le H`, $`V \cap H \le H'` and $`U \subseteq V H` the cosets of
$`V \cap H'` in $`V` map bijectively onto those of $`U \cap H` in $`U`, the coset count behind the
Mackey formula for one double coset; and {forward}`Subgroup.apply_eq_apply_quotientMapOfLE` that a
function on $`G / H` agreeing with a function on $`G / K` on the classes of $`G` factors through it;
for normal subgroups it is multiplicative ({forward}`Subgroup.quotientMapOfLE_mul`), invariant under
the left multiplications by $`K` ({forward}`Subgroup.quotientMapOfLE_mk_mul_of_mem`), and the right
multiplications by $`K` act transitively on its fibres
({forward}`Subgroup.exists_mul_eq_of_quotientMapOfLE_eq`); when $`H` is the kernel of a sign
character from $`K` to {lean}`ZMod 2`, the fibre through $`x` lies in $`\{x, x + \omega_0\}` for any
$`\omega_0` with character value $`1` ({forward}`AddSubgroup.eq_or_eq_add_of_quotientMapOfLE_eq`);
and when $`K` is generated by $`H` and a vector $`v` of finite order modulo $`H`, the fibres are the
orbits of the class of $`v` ({forward}`AddSubgroup.exists_nsmul_add_eq_of_quotientMapOfLE_eq`).
{forward}`Subgroup.card_fiber_quotientMapOfLE` counts every fibre of $`G / H \to G / K` as
$`[K : H]`, and {forward}`Subgroup.sum_comp_quotientMapOfLE` sums a function on $`G / K` along that
map. {forward}`Subgroup.index_eq_of_equiv`, {forward}`Subgroup.ne_zero_of_equiv`,
{forward}`Subgroup.finiteIndex_of_equiv`,
{forward}`Subgroup.card_eq_relIndex_of_bijective_quotient`, and
{forward}`Subgroup.mem_iff_eq_of_injective_quotient` read the index, relative index, coset-zero
membership, nonemptiness of {forward_lean}`Fin n`, and {name}`Subgroup.FiniteIndex` off a coset
bijection or injection; {forward}`Subgroup.finiteIndex_of_surjective` and
{forward}`Subgroup.index_le_of_surjective` deduce {name}`Subgroup.FiniteIndex` and an index bound
from a surjection from a finite type; {forward}`Subgroup.quotientEquivFin` constructs a coset
bijection {lean}`fun {G : Type} [Group G] (H : Subgroup G) (n : ℕ) => G ⧸ H ≃ Fin n` from
{lean}`fun {G : Type} [Group G] (H : Subgroup G) (n : ℕ) => H.index = n` when $`n \ne 0`; and
{forward}`Subgroup.sum_twisted_eq_card_nsmul` reindexes a sum of
$`g \mapsto f(\sigma(g)^{-1} \cdot g)` over the right cosets of a subgroup fixed pointwise by
$`\sigma`. For coset representatives, {forward}`QuotientGroup.eq_of_out_inv_mul_out_mem`,
{forward}`QuotientGroup.exists_out_inv_mul_mem`, and
{forward}`QuotientGroup.apply_eq_apply_of_inv_mul_mem` (all with additive versions) record coset
equality in {lean}`fun {G : Type} [Group G] (U K : Subgroup G) => U ⧸ K.subgroupOf U`, membership in
$`U \cdot K`, and equality of values of a right-$`K`-invariant function on a left coset of $`K`.
Last, {forward}`Subgroup.map_mem_iff_of_inv_mem_doubleCoset` shows that any map $`\tau : G \to G`
sending every $`g^{-1}` into $`K \cdot g \cdot K` satisfies $`\tau g \in K \leftrightarrow g \in K`
for every $`g`, and {forward}`Subgroup.map_eq_self_of_inv_mem_doubleCoset` upgrades this to
{lean}`fun {G : Type} [Group G] (K : Subgroup G) (τ : G →* G) => K.map τ = K` when $`\tau` is a
surjective group endomorphism.
-/

public section

namespace QuotientGroup

/-- A function invariant under right multiplication by {lean}`H` takes the same value at {lean}`g`
and at the chosen representative of the coset $`g H`. -/
@[to_additive /-- A function invariant under right addition of {lean}`H` takes the same value at
{lean}`g` and at the chosen representative of the coset $`g + H`. -/]
theorem apply_out_mk {G : Type*} [Group G] {H : Subgroup G} {X : Type*} {f : G → X}
    (hf : ∀ g, ∀ h ∈ H, f (g * h) = f g) (g : G) : f (g : G ⧸ H).out = f g := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
  rw [hh, hf g h h.property]

/-- In a quotient group, $`q \cdot a` is the class of {lean}`q.out * a`, {lean}`q.out` the chosen
representative of {lean}`q`. -/
@[to_additive /-- In a quotient group, $`q + a` is the class of {lean}`q.out + a`, {lean}`q.out` the
chosen representative of {lean}`q`. -/]
theorem mul_mk_eq_mk_out_mul {G : Type*} [Group G] {H : Subgroup G} [H.Normal] (q : G ⧸ H)
    (a : G) : q * (a : G ⧸ H) = ((q.out * a : G) : G ⧸ H) := by
  rw [mk_mul, out_eq']

end QuotientGroup

namespace Subgroup

/-- Every left-coset equivalence class of a finite subgroup is finite. -/
theorem finite_leftRel {G : Type*} [Group G] (K : Subgroup G) [Finite K] (x : G) :
    {y | QuotientGroup.leftRel K y x}.Finite := by
  let : Finite K.op := Finite.of_equiv K K.equivOp
  simpa only [QuotientGroup.leftRel, MulAction.orbitRel_apply, Set.ofPred_mem_eq] using
    (Finite.finite_mulAction_orbit (M := K.op) x)

/-- An equivalence obtained by casting the identity of a subtype along an equality of subtypes of
the same type does not move underlying elements. -/
private theorem coe_cast_refl_symm_apply {α : Type*} {p r : α → Prop} (hpr : p = r)
    (H : ({x // p x} ≃ {x // p x}) = ({x // p x} ≃ {x // r x})) (y : {x // r x}) :
    (((cast H (Equiv.refl _)).symm y : {x // p x}) : α) = y := by
  subst hpr
  rw [cast_eq]
  rfl

variable {α : Type*} [Group α] {s : Subgroup α}

/-- *The decomposition of a group into cosets and a subgroup, read backwards:* the pair of a
left coset {lean}`q` and an element {lean}`x` of the subgroup is the element {lean}`q.out * x`. -/
@[to_additive (attr := simp)]
theorem groupEquivQuotientProdSubgroup_symm_apply (q : α ⧸ s) (x : s) :
    groupEquivQuotientProdSubgroup.symm (q, x) = q.out * x := by
  simp only [groupEquivQuotientProdSubgroup, Equiv.trans_def, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.sigmaFiberEquiv_apply, Equiv.sigmaEquivProd_symm_apply,
    Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply, eq_mpr_eq_cast, id_eq, cast_cast]
  -- The middle step is the identity of the fibre over `q`, cast to the coset `q.out • s`.
  refine (coe_cast_refl_symm_apply (funext fun y ↦ ?_) _ _).trans (rfl)
  rw [← QuotientGroup.eq_class_eq_leftCoset, Set.mem_ofPred_eq, QuotientGroup.out_eq']

/-- *The decomposition of a group into cosets and a subgroup:* an element {lean}`g` goes to its left
coset {lean}`⟦g⟧` and the element {lean}`⟦g⟧.out⁻¹ * g` of the subgroup. -/
@[to_additive]
theorem groupEquivQuotientProdSubgroup_apply (g : α) :
    groupEquivQuotientProdSubgroup g =
      ((g : α ⧸ s), ⟨(g : α ⧸ s).out⁻¹ * g, QuotientGroup.leftRel_apply.1
        (Quotient.exact' (QuotientGroup.out_eq' (g : α ⧸ s)))⟩) := by
  refine groupEquivQuotientProdSubgroup.symm.injective ?_
  rw [Equiv.symm_apply_apply, groupEquivQuotientProdSubgroup_symm_apply, mul_inv_cancel_left]

/-- The coset component of the decomposition of {lean}`g` is the coset of {lean}`g`. -/
@[to_additive (attr := simp)]
theorem groupEquivQuotientProdSubgroup_apply_fst (g : α) :
    (groupEquivQuotientProdSubgroup (s := s) g).1 = (g : α ⧸ s) := by
  rw [groupEquivQuotientProdSubgroup_apply]

/-- The subgroup component of the decomposition of {lean}`g` is {lean}`⟦g⟧.out⁻¹ * g`. -/
@[to_additive (attr := simp)]
theorem groupEquivQuotientProdSubgroup_apply_snd_coe (g : α) :
    ((groupEquivQuotientProdSubgroup (s := s) g).2 : α) = (g : α ⧸ s).out⁻¹ * g := by
  rw [groupEquivQuotientProdSubgroup_apply]

/-- *Inverses of coset representatives are a transversal of the image.* For an injective
{lean}`p : M →* N`, every element of {lean}`N` is uniquely $`p(m) \cdot \operatorname{out}(q)^{-1}`,
for $`q` a left coset of {lean}`p.range` and $`m : M`: invert the decomposition
{name}`groupEquivQuotientProdSubgroup` of {lean}`N` into left cosets of {lean}`p.range`, which is
isomorphic to {lean}`M`, and elements of it, and then invert the element. -/
@[to_additive /-- *Negatives of coset representatives are a transversal of the image.* For an
injective {lean}`p : M →+ N`, every element of {lean}`N` is uniquely
{lean}`fun (q : N ⧸ p.range) (m : M) => p m + -q.out`, for $`q` a coset of {lean}`p.range` and
$`m : M`. -/]
noncomputable def _root_.MonoidHom.quotientRangeProdEquiv {M N : Type*} [Group M] [Group N]
    (p : M →* N) (hp : Function.Injective p) : (N ⧸ p.range) × M ≃ N :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.inv M).trans (MonoidHom.ofInjective hp).toEquiv)).trans
    (groupEquivQuotientProdSubgroup.symm.trans (Equiv.inv N))

/-- The pair of a coset {lean}`q` and {lean}`m` is the element {lean}`p m * q.out⁻¹`. -/
@[to_additive (attr := simp) /-- The pair of a coset {lean}`q` and {lean}`m` is the element
{lean}`p m + -q.out`. -/]
theorem _root_.MonoidHom.quotientRangeProdEquiv_apply {M N : Type*} [Group M] [Group N]
    (p : M →* N) (hp : Function.Injective p) (q : N ⧸ p.range) (m : M) :
    p.quotientRangeProdEquiv hp (q, m) = p m * q.out⁻¹ := by
  simp [MonoidHom.quotientRangeProdEquiv, MonoidHom.ofInjective_apply]

/-- For an injective {lean}`p : M →* N`, the map
{lean}`fun ((q, m) : (N ⧸ p.range) × M) => p m * q.out⁻¹` from pairs of a left coset of
{lean}`p.range` and an element of {lean}`M` is a bijection onto {lean}`N`, as a function on a sigma
type. -/
@[to_additive /-- For an injective {lean}`p : M →+ N`, the map
{lean}`fun ((q, m) : (N ⧸ p.range) × M) => p m + -q.out` from pairs of a coset of {lean}`p.range`
and an element of {lean}`M` is a bijection onto {lean}`N`, as a function on a sigma type. -/]
theorem _root_.MonoidHom.bijective_mul_out_inv {M N : Type*} [Group M] [Group N] (p : M →* N)
    (hp : Function.Injective p) :
    Function.Bijective fun qm : Σ _ : N ⧸ p.range, M ↦ p qm.2 * qm.1.out⁻¹ := by
  convert ((Equiv.sigmaEquivProd _ _).trans (p.quotientRangeProdEquiv hp)).bijective with ⟨q, m⟩
  simp

section QuotientTower

variable {G : Type*} [Group G] {U V : Subgroup G} (hVU : V ≤ U)
  (f : G ⧸ U → G) (hf : Function.RightInverse f QuotientGroup.mk)

/-- Reassemble the two tower coordinates after evaluating the inverse quotient map.

The before-simp rule preserves the coordinate inverse law before the coordinates themselves
expand to quotient maps. -/
@[simp↓] theorem quotientEquivProdOfLE'_reconstruct (q : G ⧸ V) :
    Quotient.map' (fun b : U ↦ f (quotientEquivProdOfLE' hVU f hf q).1 * b)
      (fun b c h ↦ by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left])
      (quotientEquivProdOfLE' hVU f hf q).2 = q := by
  simpa only [quotientEquivProdOfLE'_symm_apply] using
    (quotientEquivProdOfLE' hVU f hf).symm_apply_apply q

/-- The evaluated first coordinate of the inverse tower map is its outer coset. -/
@[simp↓] theorem quotientEquivProdOfLE'_map_fst_symm (a : G ⧸ U) (b : U ⧸ V.subgroupOf U) :
    Quotient.map' id (fun _ _ h ↦ QuotientGroup.leftRel_apply.mpr
        (hVU (QuotientGroup.leftRel_apply.mp h)))
      ((quotientEquivProdOfLE' hVU f hf).symm (a, b)) = a := by
  simpa only [quotientEquivProdOfLE'_apply] using
    congrArg Prod.fst ((quotientEquivProdOfLE' hVU f hf).apply_symm_apply (a, b))

/-- The evaluated second coordinate of the inverse tower map is its inner coset. -/
@[simp↓] theorem quotientEquivProdOfLE'_map_snd_symm (a : G ⧸ U) (b : U ⧸ V.subgroupOf U) :
    Quotient.map' (fun g : G ↦
      (⟨(f (Quotient.mk'' g))⁻¹ * g,
        QuotientGroup.leftRel_apply.mp (Quotient.exact' (hf g))⟩ : U))
      (fun b c h ↦ by
        rw [QuotientGroup.leftRel_apply]
        -- Compare the subgroup-of relation in the ambient group before using `hVU`.
        change ((f b)⁻¹ * b)⁻¹ * ((f c)⁻¹ * c) ∈ V
        have key : f b = f c :=
          congrArg f (Quotient.sound'
            (QuotientGroup.leftRel_apply.mpr (hVU (QuotientGroup.leftRel_apply.mp h))))
        rwa [key, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
          ← QuotientGroup.leftRel_apply])
      ((quotientEquivProdOfLE' hVU f hf).symm (a, b)) = b := by
  simpa only [quotientEquivProdOfLE'_apply] using
    congrArg Prod.snd ((quotientEquivProdOfLE' hVU f hf).apply_symm_apply (a, b))

end QuotientTower

/-- For $`H \le K`, the map $`G / H \to G / K` is surjective: every coset of {lean}`K` is the image
of a coset of {lean}`H`. -/
@[to_additive /-- For $`H \le K`, the map $`G / H \to G / K` is surjective. -/]
theorem quotientMapOfLE_surjective {G : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K) :
    Function.Surjective (quotientMapOfLE hHK) := fun q ↦
  QuotientGroup.induction_on q fun g ↦ ⟨g, rfl⟩

open scoped Pointwise in
/-- Let $`V \le U` with $`U \subseteq V H`. Then the inclusion $`V \le U` maps the cosets of
$`V \cap H` in {lean}`V` onto those of $`U \cap H` in {lean}`U`: every $`u \in U` is $`v \cdot h`
with $`v \in V` and $`h \in H`, and then $`u` and $`v` lie in the same coset of $`U \cap H`. -/
@[to_additive /-- Let $`V \le U` with $`U \subseteq V + H`. Then the inclusion $`V \le U` maps the
cosets of $`V \cap H` in {lean}`V` onto those of $`U \cap H` in {lean}`U`. -/]
theorem quotientSubgroupOfEmbeddingOfLE_surjective_of_subset_mul {G : Type*} [Group G]
    (H : Subgroup G) {V U : Subgroup G} (hVU : V ≤ U) (hcover : (U : Set G) ⊆ V * H) :
    Function.Surjective (quotientSubgroupOfEmbeddingOfLE H hVU) := fun c ↦ by
  induction c using QuotientGroup.induction_on with | H u => ?_
  obtain ⟨v, hv, k, hk, hvk⟩ := hcover u.property
  refine ⟨QuotientGroup.mk ⟨v, hv⟩, ?_⟩
  rw [quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq, mem_subgroupOf]
  simpa [← hvk] using hk

open scoped Pointwise in
/-- *The cosets of a single double coset $`V \backslash U / H`.* Let $`V \le U` and $`H' \le H` with
$`V \cap H \le H'` and $`U \subseteq V H`. Then the inclusion $`V \le U` maps the cosets of
$`V \cap H'` in {lean}`V` bijectively onto those of $`U \cap H` in {lean}`U`. -/
@[to_additive /-- Let $`V \le U` and $`H' \le H` with $`V \cap H \le H'` and $`U \subseteq V + H`.
Then the inclusion $`V \le U` maps the cosets of $`V \cap H'` in {lean}`V` bijectively onto those of
$`U \cap H` in {lean}`U`. -/]
theorem quotientSubgroupOfEmbeddingOfLE_comp_quotientSubgroupOfMapOfLE_bijective {G : Type*}
    [Group G] {H H' V U : Subgroup G} (hH' : H' ≤ H) (hVU : V ≤ U) (hinf : V ⊓ H ≤ H')
    (hcover : (U : Set G) ⊆ V * H) :
    Function.Bijective
      (quotientSubgroupOfEmbeddingOfLE H hVU ∘ quotientSubgroupOfMapOfLE V hH') := by
  refine ⟨fun c d hcd ↦ ?_, fun c ↦ ?_⟩
  · induction c using QuotientGroup.induction_on with | H a => ?_
    induction d using QuotientGroup.induction_on with | H b => ?_
    rw [Function.comp_apply, Function.comp_apply, quotientSubgroupOfMapOfLE_apply_mk,
      quotientSubgroupOfMapOfLE_apply_mk, quotientSubgroupOfEmbeddingOfLE_apply_mk,
      quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq, mem_subgroupOf] at hcd
    rw [QuotientGroup.eq, mem_subgroupOf]
    exact hinf ⟨by simp [mul_mem], by simpa using hcd⟩
  · obtain ⟨b, rfl⟩ := quotientSubgroupOfEmbeddingOfLE_surjective_of_subset_mul H hVU hcover c
    induction b using QuotientGroup.induction_on with | H v => ?_
    exact ⟨QuotientGroup.mk v, rfl⟩

/-- For $`H \le K`, a function on $`G / H` that agrees on the class of every $`g : G` with a
function on $`G / K` is its composite with the map $`G / H \to G / K`. -/
@[to_additive /-- For $`H \le K`, a function on $`G / H` that agrees on the class of every $`g : G`
with a function on $`G / K` is its composite with the map $`G / H \to G / K`. -/]
theorem apply_eq_apply_quotientMapOfLE {G β : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K)
    {f' : G ⧸ H → β} {f : G ⧸ K → β} (hf : ∀ g : G, f' g = f g) (x : G ⧸ H) :
    f' x = f (quotientMapOfLE hHK x) := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  rw [quotientMapOfLE_apply_mk]
  exact hf g

/-- For normal subgroups $`H \le K`, the map $`G / H \to G / K` is multiplicative. -/
@[to_additive /-- For normal additive subgroups $`H \le K`, the map $`G / H \to G / K` is
additive. -/]
theorem quotientMapOfLE_mul {G : Type*} [Group G] {H K : Subgroup G} [H.Normal] [K.Normal]
    (hHK : H ≤ K) (a b : G ⧸ H) :
    quotientMapOfLE hHK (a * b) = quotientMapOfLE hHK a * quotientMapOfLE hHK b := by
  induction a using QuotientGroup.induction_on
  induction b using QuotientGroup.induction_on
  simp only [← QuotientGroup.mk_mul, quotientMapOfLE_apply_mk]

/-- For normal subgroups $`H \le K`, the map $`G / H \to G / K` is invariant under left
multiplication by the class of an element of {lean}`K`. -/
@[to_additive /-- For normal additive subgroups $`H \le K`, the map $`G / H \to G / K` is invariant
under addition of the class of an element of {lean}`K`. -/]
theorem quotientMapOfLE_mk_mul_of_mem {G : Type*} [Group G] {H K : Subgroup G} [H.Normal]
    [K.Normal] (hHK : H ≤ K) {k : G} (hk : k ∈ K) (x : G ⧸ H) :
    quotientMapOfLE hHK ((k : G ⧸ H) * x) = quotientMapOfLE hHK x := by
  rw [quotientMapOfLE_mul, quotientMapOfLE_apply_mk, (QuotientGroup.eq_one_iff k).2 hk, one_mul]

/-- For a normal subgroup $`H \le K`, the right multiplications by the elements of {lean}`K` act
transitively on each fibre of the map $`G / H \to G / K`. -/
@[to_additive /-- For a normal additive subgroup $`H \le K`, the right additions of the elements of
{lean}`K` act transitively on each fibre of the map $`G / H \to G / K`. -/]
theorem exists_mul_eq_of_quotientMapOfLE_eq {G : Type*} [Group G] {H K : Subgroup G} [H.Normal]
    (hHK : H ≤ K) {x y : G ⧸ H} (hxy : quotientMapOfLE hHK x = quotientMapOfLE hHK y) :
    ∃ k : K, x * ((k : G) : G ⧸ H) = y := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  induction y using QuotientGroup.induction_on with | H g' => ?_
  rw [quotientMapOfLE_apply_mk, quotientMapOfLE_apply_mk] at hxy
  refine ⟨⟨g⁻¹ * g', QuotientGroup.eq.1 hxy⟩, ?_⟩
  rw [← QuotientGroup.mk_mul, mul_inv_cancel_left]

/-- *The fibres of a double cover.* Let {lean}`ι` be a sign character of an additive subgroup
{lean}`K`, a homomorphism {lean}`K →+ ZMod 2`, and {lean}`H` the image in {lean}`G` of its kernel.
If {lean}`ι ω₀ = 1`, then the fibre of the map $`G / H \to G / K` through {lean}`x` lies in
$`\{x, x + \omega_0\}`: every {lean}`x'` with the same image as {lean}`x` is {lean}`x` or
$`x + \omega_0`. -/
theorem _root_.AddSubgroup.eq_or_eq_add_of_quotientMapOfLE_eq {G : Type*} [AddGroup G]
    {H K : AddSubgroup G} [H.Normal] (hHK : H ≤ K) {ι : K →+ ZMod 2}
    (hH : H = ι.ker.map K.subtype) {ω₀ : K} (hω₀ : ι ω₀ = 1) {x x' : G ⧸ H}
    (h : AddSubgroup.quotientMapOfLE hHK x = AddSubgroup.quotientMapOfLE hHK x') :
    x' = x ∨ x' = x + ((ω₀ : G) : G ⧸ H) := by
  -- `x'` is `x` translated by a vector `g` of `K`, which lies in `H` or differs from `ω₀` by an
  -- element of `H`.
  obtain ⟨g, rfl⟩ := AddSubgroup.exists_add_eq_of_quotientMapOfLE_eq hHK h
  have hmem {k : K} (hk : ι k = 0) : (k : G) ∈ H := hH ▸ AddSubgroup.mem_map.2 ⟨k, hk, rfl⟩
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  refine (h01 (ι g)).imp (fun hg ↦ ?_) fun hg ↦ ?_
  · rw [(QuotientAddGroup.eq_zero_iff _).2 (hmem hg), add_zero]
  · rw [QuotientAddGroup.eq.2 (hmem (k := -g + ω₀) (by rw [map_add, map_neg, hg, hω₀,
      neg_add_cancel]))]

/-- *The fibres of a cyclic cover.* If {lean}`K` is generated by $`H \le K` and {lean}`v`, with
$`N \cdot v \in H` for some $`N \ne 0`, the fibres of the map $`G / H \to G / K` are the orbits of
the addition of the class of {lean}`v`: every {lean}`x'` with the same image as {lean}`x` is
$`k \cdot [v] + x` for some $`k : \mathbb{N}`. -/
theorem _root_.AddSubgroup.exists_nsmul_add_eq_of_quotientMapOfLE_eq {G : Type*}
    [AddCommGroup G] {H K : AddSubgroup G} (hHK : H ≤ K) {v : G}
    (hgen : ∀ g ∈ K, ∃ j : ℤ, g - j • v ∈ H) {N : ℕ} (hN : N ≠ 0) (hNv : N • v ∈ H)
    {x x' : G ⧸ H} (h : AddSubgroup.quotientMapOfLE hHK x = AddSubgroup.quotientMapOfLE hHK x') :
    ∃ k : ℕ, k • (v : G ⧸ H) + x = x' := by
  obtain ⟨g, rfl⟩ := AddSubgroup.exists_add_eq_of_quotientMapOfLE_eq hHK h
  obtain ⟨j, hj⟩ := hgen g g.property
  -- The class of `g` is `j • [v]`, and `[v]` has finite order, so it is a natural multiple.
  have hg : ((g : G) : G ⧸ H) = j • (v : G ⧸ H) := by
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_iff_sub_mem]
    exact hj
  have hfin : IsOfFinAddOrder (v : G ⧸ H) := isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨N, Nat.pos_of_ne_zero hN, by rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]⟩
  obtain ⟨k, hk⟩ := hfin.mem_multiples_iff_mem_zmultiples.2 ⟨j, hg.symm⟩
  exact ⟨k, by rw [add_comm, ← hk]⟩

/-- Each fibre of the map $`G / H \to G / K`, for $`H \le K`, has cardinality $`[K : H]`.
No finiteness or normality assumption on either subgroup is needed. -/
@[to_additive /-- Each fibre of the map $`G / H \to G / K`, for $`H \le K`, has cardinality
$`[K : H]`. No finiteness assumption on either additive subgroup is needed. -/]
theorem card_fiber_quotientMapOfLE {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H ≤ K) (q : G ⧸ K) :
    Nat.card {p : G ⧸ H // quotientMapOfLE hHK p = q} = H.relIndex K := by
  let e := (quotientEquivProdOfLE hHK).subtypeEquiv
    (p := fun p ↦ quotientMapOfLE hHK p = q) (q := fun p ↦ p.1 = q)
    -- The first coordinate of the tower equivalence is the quotient map itself.
    (fun p ↦ Iff.rfl)
  rw [Nat.card_congr e,
    Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
      (β := K ⧸ H.subgroupOf K) (p := fun a ↦ a = q)),
    Nat.card_prod, Nat.card_unique, one_mul]
  -- Relative index is the cardinality of the quotient by the subgroup inside `K`.
  rfl

/-- *Summing along the quotient map of a tower.* For $`H \le K`, a function on $`G / K` summed
along $`G / H \to G / K` is $`[K : H]` times its sum over $`G / K`, since each fibre has $`[K : H]`
points ({name}`card_fiber_quotientMapOfLE`). -/
theorem sum_comp_quotientMapOfLE {G : Type*} [Group G] {H K : Subgroup G} [Fintype (G ⧸ H)]
    [Fintype (G ⧸ K)] (hHK : H ≤ K) {M : Type*} [AddCommMonoid M] (F : G ⧸ K → M) :
    ∑ q : G ⧸ H, F (quotientMapOfLE hHK q) = H.relIndex K • ∑ q : G ⧸ K, F q := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (quotientMapOfLE hHK), ← Finset.sum_nsmul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2], Finset.sum_const,
    ← card_fiber_quotientMapOfLE hHK q, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- *Transversals multiply along a tower.* For subgroups $`K \le H` of {lean}`G`, the products
$`\operatorname{out}(p) \cdot \operatorname{out}(k)` of the chosen representatives of the cosets
$`p \in G / H` and $`k` in {lean}`H ⧸ K.subgroupOf H` represent each coset of {lean}`K` in {lean}`G`
exactly once. -/
@[to_additive]
theorem mk_out_mul_out_bijective {G : Type*} [Group G] {H K : Subgroup G} (hKH : K ≤ H) :
    Function.Bijective
      fun i : (G ⧸ H) × (H ⧸ K.subgroupOf H) ↦ ((i.1.out * (i.2.out : G) : G) : G ⧸ K) := by
  convert (quotientEquivProdOfLE hKH).symm.bijective with ⟨p, k⟩
  -- The inverse of `quotientEquivProdOfLE` sends `(p, ⟦k.out⟧)` to `⟦p.out * k.out⟧`.
  conv_rhs => rw [quotientEquivProdOfLE_symm_apply, ← QuotientGroup.out_eq' k, Quotient.map'_mk'']

/-- *Summing an {lean}`H`-invariant orbit map along a tower.* For subgroups $`K \le H` of {lean}`G`
with finitely many cosets and an element {lean}`m` of an additive commutative monoid on which
{lean}`G` acts that is fixed by {lean}`H`, the sum of $`\operatorname{out}(q) \cdot m` over the
cosets of {lean}`K` is $`[H : K]` times the sum over the cosets of {lean}`H`: each coset of
{lean}`H` is the union of $`[H : K]` cosets of {lean}`K`, and $`\operatorname{out}(q) \cdot m`
depends only on the coset of {lean}`H` containing {name}`Quotient.out` of $`q`. The action need only
respect multiplication in {lean}`G`; it need not preserve addition or zero in the monoid. -/
theorem sum_out_smul_eq_relIndex_nsmul {G : Type*} [Group G] {H K : Subgroup G}
    [Fintype (G ⧸ K)] [Fintype (G ⧸ H)] (hKH : K ≤ H) {M : Type*} [AddCommMonoid M]
    [SemigroupAction G M] {m : M} (hm : ∀ h ∈ H, h • m = m) :
    ∑ q : G ⧸ K, q.out • m = K.relIndex H • ∑ q : G ⧸ H, q.out • m := by
  rw [← sum_comp_quotientMapOfLE hKH fun p : G ⧸ H ↦ p.out • m]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  -- The image of `q` in `G ⧸ H` is the coset of `q.out`, and `g ↦ g • m` is right `H`-invariant.
  conv_rhs => rw [← QuotientGroup.out_eq' q, quotientMapOfLE_apply_mk]
  exact (QuotientGroup.apply_out_mk (f := fun g : G ↦ g • m)
    (fun g h hh ↦ by rw [mul_smul, hm h hh]) q.out).symm

/-- *Reindexing a {lean}`σ`-twisted sum over right cosets.* For a group endomorphism
{lean}`σ : G →* G` and a subgroup $`H \le G` fixed pointwise by {lean}`σ`, the function
$`g \mapsto f(\sigma(g)^{-1} \cdot g)` is constant on right cosets of {lean}`H`, so summing over
{lean}`G` gives {lean}`Nat.card H` copies of the sum over $`G / H` evaluated at the right-coset
representatives $`\operatorname{out}(q)^{-1}`. -/
theorem sum_twisted_eq_card_nsmul {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    [Fintype (G ⧸ H)] (σ : G →* G) (hH : ∀ h ∈ H, σ h = h) {M : Type*} [AddCommMonoid M]
    (f : G → M) :
    ∑ g : G, f ((σ g)⁻¹ * g) =
      Nat.card H • ∑ q : G ⧸ H, f ((σ q.out⁻¹)⁻¹ * q.out⁻¹) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let eCoset : (G ⧸ H) × H ≃ G :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.inv H)).trans
      (groupEquivQuotientProdSubgroup.symm.trans (Equiv.inv G))
  have hinv (q : G ⧸ H) (z : H) :
      (σ (eCoset (q, z)))⁻¹ * eCoset (q, z) = (σ q.out⁻¹)⁻¹ * q.out⁻¹ := by
    have he : eCoset (q, z) = (z : G) * q.out⁻¹ := by
      simp [eCoset, groupEquivQuotientProdSubgroup_symm_apply]
    rw [he, map_mul, hH _ z.property, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [← eCoset.sum_comp, Fintype.sum_prod_type_right]
  simp only [hinv, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]

/-- *An isomorphism carries a transversal to a transversal.* If {lean}`e : G ≃* G'` carries
{lean}`H` onto {lean}`H'`, then the images under {lean}`e` of the chosen representatives of the
cosets of {lean}`H` represent each coset of {lean}`H'` exactly once. Neither subgroup need be
normal. -/
@[to_additive]
theorem mk_mulEquiv_out_bijective {G G' : Type*} [Group G] [Group G'] {H : Subgroup G}
    {H' : Subgroup G'} (e : G ≃* G') (he : ∀ g, e g ∈ H' ↔ g ∈ H) :
    Function.Bijective fun q : G ⧸ H ↦ ((e q.out : G') : G' ⧸ H') := by
  -- `e` carries "same left coset of `H`" to "same left coset of `H'`".
  have hmk : ∀ a b : G, ((e a : G') : G' ⧸ H') = e b ↔ (a : G ⧸ H) = b := by
    simp [QuotientGroup.eq, ← he]
  exact ⟨fun q q' h ↦ by simpa using (hmk _ _).1 h,
    fun q' ↦ ⟨e.symm q'.out, by simpa using (hmk _ (e.symm q'.out)).2 (QuotientGroup.out_eq' _)⟩⟩

/-- *Transversals multiply along an injective homomorphism.* For an injective homomorphism
{lean}`c : G →* G'` and a subgroup $`H \le G`, the products
$`\operatorname{out}(r) \cdot c(\operatorname{out}(s))` of the chosen representatives of the cosets
$`r` in {lean}`G' ⧸ c.range` and the images of those of $`s \in G / H` represent each coset of
{lean}`H.map c` in {lean}`G'` exactly once. -/
@[to_additive]
theorem mk_out_mul_map_out_bijective {G G' : Type*} [Group G] [Group G'] {c : G →* G'}
    (hc : Function.Injective c) (H : Subgroup G) :
    Function.Bijective
      fun i : (G' ⧸ c.range) × (G ⧸ H) ↦ ((i.1.out * c i.2.out : G') : G' ⧸ H.map c) := by
  refine ⟨fun ⟨r, s⟩ ⟨r', s'⟩ h ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨z, hz, hcz⟩ := Subgroup.mem_map.1 (QuotientGroup.eq.1 h)
    -- The two products lie in the same coset of `c.range`, so `r = r'`.
    obtain rfl : r = r' := by
      rw [← QuotientGroup.out_eq' r, ← QuotientGroup.out_eq' r', QuotientGroup.eq]
      exact ⟨s.out * z * s'.out⁻¹, by simp [hcz, mul_assoc]⟩
    -- Cancelling `r.out`, the element `z ∈ H` is `s.out⁻¹ * s'.out`, so `s = s'`.
    obtain rfl : z = s.out⁻¹ * s'.out := hc (by simp [hcz, mul_assoc])
    rw [← QuotientGroup.out_eq' s, ← QuotientGroup.out_eq' s']
    exact Prod.ext rfl (QuotientGroup.eq.2 hz)
  · obtain ⟨y, hy⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' (q.out : G' ⧸ c.range))
    refine ⟨((q.out : G' ⧸ c.range), (y : G ⧸ H)), ?_⟩
    rw [← QuotientGroup.out_eq' q, QuotientGroup.eq]
    exact ⟨_, QuotientGroup.eq.1 (QuotientGroup.out_eq' (y : G ⧸ H)),
      by simp [hy, mul_assoc]⟩

section FiniteImage

variable {G : Type*} [Group G]

/-- Finiteness of a coset image passes to another quotient if congruence on the set modulo the first
subgroup implies congruence modulo the second: for a set {lean}`s` with finite image in $`G / K`, if
any two elements of {lean}`s` congruent modulo {lean}`K` are congruent modulo {lean}`L`, then
{lean}`s` has finite image in $`G / L`. No normality and no containment between {lean}`K` and
{lean}`L` is needed. -/
theorem finite_image_mk_of_inv_mul_mem {K L : Subgroup G} {s : Set G}
    (hfin : (((↑) : G → G ⧸ K) '' s).Finite)
    (hcong : ∀ x ∈ s, ∀ y ∈ s, x⁻¹ * y ∈ K → x⁻¹ * y ∈ L) :
    (((↑) : G → G ⧸ L) '' s).Finite := by
  classical
  -- Send a coarse class to the fine class of a chosen representative from `s`.
  let f : G ⧸ K → G ⧸ L := fun q ↦
    if h : ∃ x ∈ s, (x : G ⧸ K) = q then ((h.choose : G) : G ⧸ L) else ((1 : G) : G ⧸ L)
  refine (hfin.image f).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(x : G ⧸ K), ⟨x, hx, rfl⟩, ?_⟩
  have h : ∃ y ∈ s, (y : G ⧸ K) = x := ⟨x, hx, rfl⟩
  obtain ⟨hy, hyx⟩ := h.choose_spec
  have hf : f (x : G ⧸ K) = ((h.choose : G) : G ⧸ L) := by simp only [f, h, ↓reduceDIte]
  rw [hf]
  exact QuotientGroup.eq.mpr (hcong _ hy x hx (QuotientGroup.eq.mp hyx))

end FiniteImage

/-- An equivalence {lean}`G ⧸ H ≃ Fin n` witnesses that {lean}`H` has index {lean}`n`. -/
@[to_additive /-- An equivalence {lean}`G ⧸ H ≃ Fin n` witnesses that {lean}`H` has index {lean}`n`.
-/]
theorem index_eq_of_equiv {G : Type*} [Group G] (H : Subgroup G) {n : ℕ}
    (e : G ⧸ H ≃ Fin n) : H.index = n := by
  rw [index_eq_card, Nat.card_congr e, Nat.card_fin]

/-- A finite system of representatives $`y : \iota \to L` of {lean}`L ⧸ K.subgroupOf L` has
cardinality {lean}`K.relIndex L`. -/
@[to_additive /-- A finite system of representatives $`y : \iota \to L` of
{lean}`L ⧸ K.addSubgroupOf L` has cardinality {lean}`K.relIndex L`. -/]
theorem card_eq_relIndex_of_bijective_quotient {G ι : Type*} [Group G] [Fintype ι]
    {K L : Subgroup G} {y : ι → L}
    (hy : Function.Bijective (QuotientGroup.mk (s := K.subgroupOf L) ∘ y)) :
    Fintype.card ι = K.relIndex L := by
  rw [← Nat.card_eq_fintype_card, Nat.card_eq_of_bijective _ hy, ← Subgroup.index_eq_card,
    ← Subgroup.relIndex]

/-- In a family $`y : \iota \to L` whose classes in {lean}`L ⧸ K.subgroupOf L` are distinct and
where {lean}`y i₀` represents the trivial coset {lean}`(QuotientGroup.mk 1 : L ⧸ K.subgroupOf L)`,
{lean}`(y i : G) ∈ K` if and only if $`i = i_0`. -/
@[to_additive /-- In a family $`y : \iota \to L` whose classes in {lean}`L ⧸ K.addSubgroupOf L` are
distinct and where {lean}`y i₀` represents the zero coset
{lean}`(QuotientAddGroup.mk 0 : L ⧸ K.addSubgroupOf L)`, {lean}`(y i : G) ∈ K` if and only if
$`i = i_0`. -/]
theorem mem_iff_eq_of_injective_quotient {G ι : Type*} [Group G] {K L : Subgroup G} {y : ι → L}
    (hy : Function.Injective (QuotientGroup.mk (s := K.subgroupOf L) ∘ y))
    {i₀ : ι} (hi₀ : QuotientGroup.mk (s := K.subgroupOf L) (y i₀) = QuotientGroup.mk 1) (i : ι) :
    (y i : G) ∈ K ↔ i = i₀ := by
  have h1 : (y i : G) ∈ K ↔ QuotientGroup.mk (s := K.subgroupOf L) (y i) = QuotientGroup.mk 1 :=
    (QuotientGroup.mk_eq_one_iff (s := K.subgroupOf L) (a := y i)).symm
  rw [h1, ← hi₀]
  exact hy.eq_iff

/-- Because $`G / H` contains the identity coset, any equivalence {lean}`G ⧸ H ≃ Fin n` forces
$`n \ne 0`. -/
@[to_additive /-- Because $`G / H` contains the zero coset, any equivalence {lean}`G ⧸ H ≃ Fin n`
forces $`n \ne 0`. -/]
theorem ne_zero_of_equiv {G : Type*} [Group G] (H : Subgroup G) {n : ℕ}
    (e : G ⧸ H ≃ Fin n) : n ≠ 0 :=
  (e ((1 : G) : G ⧸ H)).pos.ne'

/-- A subgroup whose coset space is equivalent to a finite type has finite index. -/
@[to_additive /-- An additive subgroup whose coset space is equivalent to a finite type has finite
index. -/]
theorem finiteIndex_of_equiv {G β : Type*} [Group G] [Finite β] (H : Subgroup G)
    (e : G ⧸ H ≃ β) : H.FiniteIndex :=
  have : Finite (G ⧸ H) := Finite.of_equiv β e.symm
  H.finiteIndex_of_finite_quotient

/-- A subgroup whose coset space admits a surjection from a finite type has finite index. -/
@[to_additive /-- An additive subgroup whose coset space admits a surjection from a finite type
has finite index. -/]
theorem finiteIndex_of_surjective {G β : Type*} [Group G] [Finite β] (H : Subgroup G)
    {f : β → G ⧸ H} (hf : Function.Surjective f) : H.FiniteIndex :=
  have : Finite (G ⧸ H) := Finite.of_surjective f hf
  H.finiteIndex_of_finite_quotient

/-- A surjection from a finite type onto $`G / H` bounds {lean}`H.index` by {lean}`Nat.card β`. -/
@[to_additive /-- A surjection from a finite type onto $`G / H` bounds {lean}`H.index` by
{lean}`Nat.card β`. -/]
theorem index_le_of_surjective {G β : Type*} [Group G] [Finite β] (H : Subgroup G)
    {f : β → G ⧸ H} (hf : Function.Surjective f) : H.index ≤ Nat.card β := by
  rw [index_eq_card]
  exact Nat.card_le_card_of_surjective f hf

/-- An enumeration of the left cosets of a subgroup {lean}`H` of finite index $`n \ne 0`. -/
@[to_additive /-- An enumeration of the left cosets of an additive subgroup {lean}`H` of finite
index $`n \ne 0`. -/]
noncomputable def quotientEquivFin {G : Type*} [Group G] (H : Subgroup G) {n : ℕ} [NeZero n]
    (hH : H.index = n) : G ⧸ H ≃ Fin n :=
  have hcard : Nat.card (G ⧸ H) = n := H.index_eq_card.symm.trans hH
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (hcard ▸ NeZero.ne n)
  Finite.equivFinOfCardEq hcard

end Subgroup

namespace QuotientGroup

variable {G : Type*} [Group G] {H : Subgroup G}

/-- The right-to-left-coset equivalence sends the right coset of {lean}`x` to the left coset of
$`x^{-1}`. -/
@[to_additive (attr := simp) /-- The right-to-left-coset equivalence sends the right coset of
{lean}`x` to the left coset of $`-x`. -/]
theorem quotientRightRelEquivQuotientLeftRel_mk (x : G) :
    quotientRightRelEquivQuotientLeftRel H (Quotient.mk'' x) = (x⁻¹ : G) :=
  rfl

/-- The right-to-left-coset equivalence sends a right coset to the left coset of the inverse
of its chosen representative. -/
@[to_additive /-- The right-to-left-coset equivalence sends a right coset to the left coset of
the negative of its chosen representative. -/]
theorem quotientRightRelEquivQuotientLeftRel_apply (q : Quotient (rightRel H)) :
    quotientRightRelEquivQuotientLeftRel H q = (q.out⁻¹ : G) := by
  rw [← quotientRightRelEquivQuotientLeftRel_mk, Quotient.out_eq']

/-- The inverse of the right-to-left-coset equivalence sends the left coset of {lean}`x` to the
right coset of $`x^{-1}`. -/
@[to_additive (attr := simp) /-- The inverse of the right-to-left-coset equivalence sends the left
coset of {lean}`x` to the right coset of $`-x`. -/]
theorem quotientRightRelEquivQuotientLeftRel_symm_mk (x : G) :
    (quotientRightRelEquivQuotientLeftRel H).symm (x : G ⧸ H) = Quotient.mk'' x⁻¹ :=
  rfl

/-- The inverse of the chosen representative of the right coset matching the left coset {lean}`q`
under the right-to-left-coset equivalence lies in {lean}`q`. -/
@[to_additive (attr := simp) /-- The negative of the chosen representative of the right coset
matching the left coset {lean}`q` under the right-to-left-coset equivalence lies in {lean}`q`. -/]
theorem mk_inv_out_quotientRightRelEquivQuotientLeftRel_symm (q : G ⧸ H) :
    ((((quotientRightRelEquivQuotientLeftRel H).symm q).out⁻¹ : G) : G ⧸ H) = q := by
  rw [← quotientRightRelEquivQuotientLeftRel_apply, Equiv.apply_symm_apply]

/-- *Equivariance of the right-to-left-coset equivalence.* The right coset matching the left coset
$`g^{-1} \cdot q` is the right coset of $`t \cdot g`, for $`t` the chosen representative of the
right coset matching {lean}`q`. -/
@[to_additive /-- *Equivariance of the right-to-left-coset equivalence.* The right coset
matching the left coset {lean}`-g +ᵥ q` is the right coset of $`t + g`, for $`t` the chosen
representative of the right coset matching {lean}`q`. -/]
theorem quotientRightRelEquivQuotientLeftRel_symm_smul (g : G) (q : G ⧸ H) :
    (quotientRightRelEquivQuotientLeftRel H).symm (g⁻¹ • q) =
      Quotient.mk'' (((quotientRightRelEquivQuotientLeftRel H).symm q).out * g) := by
  rw [Equiv.symm_apply_eq, quotientRightRelEquivQuotientLeftRel_mk, mul_inv_rev, ← smul_eq_mul,
    ← MulAction.Quotient.smul_coe, mk_inv_out_quotientRightRelEquivQuotientLeftRel_symm]

/-- A function invariant under right multiplication by {lean}`H` takes the same value at
{lean}`a * q.out` and at the chosen representative of the translated coset $`a \cdot q`. -/
@[to_additive /-- A function invariant under right addition of {lean}`H` takes the same value at
{lean}`a + q.out` and at the chosen representative of the translated coset {lean}`a +ᵥ q`. -/]
theorem apply_out_smul {X : Type*} {f : G → X} (hf : ∀ g, ∀ h ∈ H, f (g * h) = f g) (a : G)
    (q : G ⧸ H) : f (a • q).out = f (a * q.out) := by
  rw [← MulAction.Quotient.mk_smul_out, smul_eq_mul, apply_out_mk hf]

/-- A function invariant under left multiplication by {lean}`H` takes the same value at {lean}`x`
and at the chosen representative of the right coset $`H x`. -/
@[to_additive /-- A function invariant under left addition of {lean}`H` takes the same value at
{lean}`x` and at the chosen representative of the right coset $`H + x`. -/]
theorem apply_out_mk_rightRel {X : Type*} {f : G → X} (hf : ∀ h ∈ H, ∀ x, f (h * x) = f x)
    (x : G) : f (Quotient.mk'' x : Quotient (rightRel H)).out = f x := by
  have hxy : rightRel H x (Quotient.mk'' x : Quotient _).out :=
    Quotient.exact' (Quotient.out_eq' _).symm
  rw [rightRel_apply] at hxy
  rw [← hf _ hxy x, inv_mul_cancel_right]

/-- A homomorphism {lean}`f : G' →* G` carrying {lean}`H'` into {lean}`H`, with $`f^{-1}(H) \le H'`,
that induces a surjection $`G' \to G / H` induces a bijection of the right cosets of {lean}`H'` onto
those of {lean}`H`. -/
@[to_additive /-- A homomorphism {lean}`f : G' →+ G` carrying {lean}`H'` into {lean}`H`, with
$`f^{-1}(H) \le H'`, that induces a surjection $`G' \to G / H` induces a bijection of the right
cosets of {lean}`H'` onto those of {lean}`H`. -/]
theorem map'_rightRel_bijective {G' : Type*} [Group G'] {H' : Subgroup G'} {f : G' →* G}
    (hmap : ∀ a b, rightRel H' a b → rightRel H (f a) (f b)) (hH : H.comap f ≤ H')
    (hsurj : Function.Surjective fun x : G' ↦ (f x : G ⧸ H)) :
    Function.Bijective (Quotient.map' f hmap : Quotient (rightRel H') → Quotient (rightRel H)) := by
  refine ⟨fun q₁ q₂ h ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Quotient.mk''_surjective q₁
    obtain ⟨b, rfl⟩ := Quotient.mk''_surjective q₂
    rw [Quotient.map'_mk'', Quotient.map'_mk''] at h
    refine Quotient.sound' ?_
    have h' := Quotient.exact' h
    rw [rightRel_apply] at h' ⊢
    refine hH ?_
    rw [Subgroup.mem_comap, map_mul, map_inv]
    exact h'
  · obtain ⟨g, rfl⟩ := Quotient.mk''_surjective q
    obtain ⟨x, hx⟩ := hsurj ((g⁻¹ : G) : G ⧸ H)
    refine ⟨Quotient.mk'' x⁻¹, ?_⟩
    rw [Quotient.map'_mk'']
    refine Quotient.sound' ?_
    rw [rightRel_apply, map_inv, inv_inv]
    simpa [mul_inv_rev] using inv_mem (QuotientGroup.eq.1 hx)

/-- Conjugating {lean}`g` by the chosen representative of a right coset lands in the subgroup
exactly when right multiplication by {lean}`g` fixes that coset. -/
theorem _root_.Subgroup.out_mul_mul_out_inv_mem_iff (H : Subgroup G) (g : G)
    (q : Quotient (rightRel H)) :
    q.out * g * q.out⁻¹ ∈ H ↔ Quotient.mk'' (q.out * g) = q := by
  rw [← Quotient.out_eq' q, Quotient.eq'', rightRel_apply]
  simp only [Quotient.out_eq', mul_inv_rev, ← mul_assoc]
  rw [← H.inv_mem_iff]
  simp [mul_assoc]

/-- A right-{lean}`H`-invariant function takes equal values at elements in the same left coset of
{lean}`H`. -/
@[to_additive /-- A right-{lean}`H`-invariant function takes equal values at elements in the same
left coset of {lean}`H`. -/]
theorem apply_eq_apply_of_inv_mul_mem {X : Type*} {f : G → X}
    (hf : ∀ g, ∀ h ∈ H, f (g * h) = f g) {y z : G} (hyz : y⁻¹ * z ∈ H) : f z = f y := by
  simpa [mul_inv_cancel_left] using hf y _ hyz

/-- Two cosets in $`U / (H \cap U)` whose chosen representatives lie in the same left coset of
{lean}`H` in {lean}`G` are equal. -/
@[to_additive /-- Two cosets in $`U / (H \cap U)` whose chosen representatives lie in the same left
coset of {lean}`H` in {lean}`G` are equal. -/]
theorem eq_of_out_inv_mul_out_mem {U : Subgroup G} {w₁ w₂ : U ⧸ H.subgroupOf U}
    (h : (w₁.out : G)⁻¹ * (w₂.out : G) ∈ H) : w₁ = w₂ := by
  rwa [← w₁.out_eq', ← w₂.out_eq', QuotientGroup.eq, Subgroup.mem_subgroupOf]

open scoped Pointwise in
/-- If $`y \in U \cdot H`, then {lean}`y` lies in $`\operatorname{out}(w) \cdot H` for some coset
$`w : U / (H \cap U)`.
-/
@[to_additive /-- If $`y \in U + H`, then {lean}`y` lies in $`\operatorname{out}(w) + H` for some
coset $`w : U / (H \cap U)`. -/]
theorem exists_out_inv_mul_mem {U : Subgroup G} {y : G} (hy : y ∈ (U : Set G) * H) :
    ∃ w : U ⧸ H.subgroupOf U, (w.out : G)⁻¹ * y ∈ H := by
  obtain ⟨u, hu, k, hk, rfl⟩ := Set.mem_mul.mp hy
  obtain ⟨⟨c, hc⟩, hout⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf U) ⟨u, hu⟩
  refine ⟨(⟨u, hu⟩ : U), ?_⟩
  have hval : (((⟨u, hu⟩ : U) : U ⧸ H.subgroupOf U).out : G) = u * c :=
    congrArg Subtype.val hout
  rw [hval, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact H.mul_mem (H.inv_mem hc) hk

/-- A left translate $`g \mapsto f(x^{-1} g)` of a right {lean}`K`-invariant {lean}`f` supported on
finitely many cosets is again supported on finitely many cosets. -/
@[to_additive /-- A left translate $`g \mapsto f (-x + g)` of a right {lean}`K`-invariant {lean}`f`
supported on finitely many cosets is again supported on finitely many cosets. -/]
theorem finite_support_comp_inv_mul {A : Type*} [Zero A] {K : Subgroup G} {f : G → A}
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hf_fin : (Function.support fun q : G ⧸ K ↦ f q.out).Finite) (x : G) :
    (Function.support fun q : G ⧸ K ↦ f (x⁻¹ * q.out)).Finite := by
  refine (hf_fin.preimage (MulAction.injective x⁻¹).injOn).subset fun q hq ↦ ?_
  simpa [apply_out_smul hf] using hq

open scoped Classical in
/-- If {lean}`f` vanishes off the cosets in a finite set {lean}`T`, then {lean}`f` is the sum over
$`q \in T` of its restrictions to the cosets $`q`, each written through the representative
{name}`Quotient.out` of $`q`.
-/
@[to_additive /-- If {lean}`f` vanishes off the cosets in a finite set {lean}`T`, then {lean}`f` is
the sum over $`q \in T` of its restrictions to the cosets $`q`, each written through the
representative {name}`Quotient.out` of $`q`. -/]
theorem sum_ite_out_inv_mul_mem {M : Type*} [AddCommMonoid M] {T : Finset (G ⧸ H)} {f : G → M}
    (hT : ∀ a, f a ≠ 0 → (a : G ⧸ H) ∈ T) (a : G) :
    ∑ q ∈ T, (if q.out⁻¹ * a ∈ H then f a else 0) = f a := by
  have hq (q : G ⧸ H) : q.out⁻¹ * a ∈ H ↔ (a : G ⧸ H) = q := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]
  simp_rw [hq, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (hT a (Ne.symm hne))

/-- The chosen representative of the translate $`g \cdot q` of a left coset {lean}`q` lies in the
same coset as {lean}`g` times the chosen representative of {lean}`q`. -/
@[to_additive]
theorem mk_out_smul (g : G) (q : G ⧸ H) : ((g • q).out : G ⧸ H) = (g * q.out : G) := by
  simp [← smul_eq_mul]

/-- The inverse of a representative {lean}`g` of a left coset {lean}`q` translates {lean}`q` to the
base point {lean}`⟦1⟧`. -/
@[to_additive /-- The negative of a representative {lean}`g` of a left coset {lean}`q` translates
{lean}`q` to the base point {lean}`⟦0⟧`. -/]
theorem inv_smul_of_mk_eq {g : G} {q : G ⧸ H} (h : (g : G ⧸ H) = q) :
    g⁻¹ • q = ((1 : G) : G ⧸ H) := by
  rw [← h, MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel]

/-- The inverse of the chosen representative of a left coset {lean}`q` translates {lean}`q` to the
base point {lean}`⟦1⟧`. -/
@[to_additive (attr := simp) /-- The negative of the chosen representative of a left coset {lean}`q`
translates {lean}`q` to the base point {lean}`⟦0⟧`. -/]
theorem out_inv_smul (q : G ⧸ H) : q.out⁻¹ • q = ((1 : G) : G ⧸ H) :=
  inv_smul_of_mk_eq (QuotientGroup.out_eq' q)

/-- The orbit map {lean}`fun g : G ↦ g • ((1 : G) : G ⧸ H)` of the base point of $`G / H` is the
projection $`G \to G / H`. -/
@[to_additive /-- The orbit map {lean}`fun g : G ↦ g +ᵥ ((0 : G) : G ⧸ H)` of the base point of
$`G / H` is the projection $`G \to G / H`. -/]
theorem smul_mk_one_eq_mk : (fun g : G ↦ g • ((1 : G) : G ⧸ H)) = (QuotientGroup.mk : G → G ⧸ H) :=
  funext fun g ↦ by rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]

/-- For $`h \in H` and a coset $`k` in {lean}`H ⧸ K.subgroupOf H`, the elements
{lean}`a * (h • k).out` and {lean}`a * h * k.out` of {lean}`G` lie in the same left coset of
{lean}`K`, for every $`a \in G`. No inclusion $`K \le H` is needed. -/
@[to_additive]
theorem mk_mul_out_smul {K : Subgroup G} (a : G) (h : H) (k : H ⧸ K.subgroupOf H) :
    ((a * (h • k).out : G) : G ⧸ K) = (a * h * k.out : G) := by
  -- `(h • k).out` and `h * k.out` differ by an element of `K.subgroupOf H`, i.e. of `K`.
  simpa [QuotientGroup.eq, Subgroup.mem_subgroupOf, mul_assoc] using
    QuotientGroup.eq.mp (mk_out_smul h k)

/-- The cocycle of the translation action of {lean}`G` on $`G / H` relative to the chosen
representatives: the element {lean}`(g • q).out⁻¹ * g * q.out` of {lean}`H`, so that
{lean}`g * q.out = (g • q).out * outCocycle g q`. -/
@[to_additive /-- The cocycle of the translation action of {lean}`G` on $`G / H` relative to the
chosen representatives: the element {lean}`-(g +ᵥ q).out + g + q.out` of {lean}`H`, so that
$`g + \operatorname{out}(q) = \operatorname{out}(g +_{v} q) + \operatorname{outCocycle}(g, q)`. -/]
noncomputable def outCocycle (g : G) (q : G ⧸ H) : H :=
  ⟨(g • q).out⁻¹ * g * q.out, by simpa [mul_assoc] using QuotientGroup.eq.mp (mk_out_smul g q)⟩

@[to_additive (attr := simp)]
theorem coe_outCocycle (g : G) (q : G ⧸ H) :
    (outCocycle g q : G) = (g • q).out⁻¹ * g * q.out :=
  (rfl)

-- Not `@[simp]`: `coe_outCocycle` already rewrites the left-hand side.
/-- Translating a chosen representative by {lean}`g` gives the chosen representative of the
translated coset times the cocycle. -/
@[to_additive /-- Translating a chosen representative by {lean}`g` gives the chosen
representative of the translated coset plus the cocycle. -/]
theorem out_mul_outCocycle (g : G) (q : G ⧸ H) :
    (g • q).out * (outCocycle g q : G) = g * q.out := by
  simp [mul_assoc]

@[to_additive (attr := simp)]
theorem outCocycle_one (q : G ⧸ H) : outCocycle 1 q = 1 := by
  ext
  simp

/-- The cocycle identity. -/
@[to_additive /-- The cocycle identity. -/]
theorem outCocycle_mul (g h : G) (q : G ⧸ H) :
    outCocycle (g * h) q = outCocycle g (h • q) * outCocycle h q := by
  ext
  simp [mul_smul, mul_assoc]

section SectionOffset

variable (s : G ⧸ H → G) (hs : ∀ q, (s q : G ⧸ H) = q)

/-- For a section {lean}`s` of $`G \to G / H`, the element $`(s(g H))^{-1} \cdot g` of {lean}`H`,
measuring how far {lean}`g` is from the chosen representative of its coset. -/
@[to_additive /-- For a section {lean}`s` of $`G \to G / H`, the element $`-s(g + H) + g` of
{lean}`H`, measuring how far {lean}`g` is from the chosen representative of its coset. -/]
def sectionOffset (g : G) : H :=
  ⟨(s g)⁻¹ * g, QuotientGroup.eq.1 (hs g)⟩

@[to_additive (attr := simp)]
theorem coe_sectionOffset (g : G) : (sectionOffset s hs g : G) = (s g)⁻¹ * g :=
  (rfl)

-- Not `@[simp]`: `coe_sectionOffset` already rewrites the left-hand side.
/-- An element is the representative of its coset times its offset. -/
@[to_additive /-- An element is the representative of its coset plus its offset. -/]
theorem mul_sectionOffset (g : G) : s g * (sectionOffset s hs g : G) = g := by
  simp

/-- The offset of a representative is trivial. -/
@[to_additive (attr := simp) /-- The offset of a representative is zero. -/]
theorem sectionOffset_section (q : G ⧸ H) : sectionOffset s hs (s q) = 1 := by
  ext
  simp [hs]

/-- Right multiplication by an element of {lean}`H` multiplies the offset by it. -/
@[to_additive /-- Right addition of an element of {lean}`H` adds it to the offset. -/]
theorem sectionOffset_mul (g : G) (h : H) :
    sectionOffset s hs (g * h) = sectionOffset s hs g * h := by
  ext
  simp [QuotientGroup.mk_mul_of_mem g h.property, mul_assoc]

end SectionOffset

section Action

open scoped Pointwise

variable {α : Type*} [MulAction G α] {V : Set α}

/-- The translates of {lean}`V` by the chosen coset representatives cover $`\bigcup g, g \cdot V`,
when {lean}`H` maps {lean}`V` onto itself. -/
@[to_additive /-- The translates of {lean}`V` by the chosen coset representatives cover
{lean}`⋃ g : G, g +ᵥ V`, when {lean}`H` maps {lean}`V` onto itself. -/]
theorem iUnion_out_smul_eq (hH : ∀ h ∈ H, h • V = V) :
    ⋃ q : G ⧸ H, (q.out : G) • V = ⋃ g : G, g • V := by
  refine Set.Subset.antisymm
    (Set.iUnion_subset fun q => Set.subset_iUnion (fun g : G => g • V) _) ?_
  refine Set.iUnion_subset fun g => ?_
  obtain ⟨h, hh⟩ := mk_out_eq_mul H g
  -- `g = out * h⁻¹`, and `h⁻¹` maps `V` onto itself.
  have hg : g • V = ((g : G ⧸ H).out : G) • V := by
    rw [hh, mul_smul, hH _ h.property]
  exact hg ▸ Set.subset_iUnion (fun q : G ⧸ H => (q.out : G) • V) _

/-- Translates of {lean}`V` by distinct chosen coset representatives are disjoint, when every
$`g \notin H` moves {lean}`V` off itself. -/
@[to_additive /-- Translates of {lean}`V` by distinct chosen coset representatives are disjoint,
when every $`g \notin H` moves {lean}`V` off itself. -/]
theorem pairwise_disjoint_out_smul (hdisj : ∀ g ∉ H, Disjoint (g • V) V) :
    Pairwise (Function.onFun Disjoint fun q : G ⧸ H => (q.out : G) • V) := by
  intro q q' hqq'
  have hmem : ((q'.out : G))⁻¹ * q.out ∉ H := fun hm => by
    have h := (QuotientGroup.eq (s := H) (a := q'.out) (b := q.out)).2 hm
    rw [out_eq', out_eq'] at h
    exact hqq' h.symm
  have := (Set.disjoint_smul_set (a := (q'.out : G))).2 (hdisj _ hmem)
  rwa [smul_smul, mul_inv_cancel_left] at this

variable {K : Subgroup G}

/-- For subgroups $`K \le H`, the left cosets $`\operatorname{out}(q) \cdot K` of {lean}`K`, for the
chosen representatives of $`q \in H / (H \cap K)`, cover {lean}`H`. -/
@[to_additive /-- For additive subgroups $`K \le H`, the cosets $`\operatorname{out}(q) +_{v} K` of
{lean}`K`, for the chosen representatives of $`q` in {lean}`H ⧸ K.addSubgroupOf H`, cover {lean}`H`.
-/]
theorem iUnion_out_smul_subgroupOf_eq (hKH : K ≤ H) :
    ⋃ q : H ⧸ K.subgroupOf H, ((q.out : H) : G) • (K : Set G) = H := by
  refine (iUnion_out_smul_eq (G := H) (V := (K : Set G))
    fun h hh ↦ smul_coe_set (Subgroup.mem_subgroupOf.mp hh)).trans ?_
  refine Set.Subset.antisymm (Set.iUnion_subset fun h ↦ ?_) fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, 1, K.one_mem, by simp [Subgroup.smul_def]⟩
  rintro _ ⟨k, hk, rfl⟩
  simpa [Subgroup.smul_def] using H.mul_mem h.property (hKH hk)

/-- For subgroups $`K \le H`, the left cosets $`\operatorname{out}(q) \cdot K` of {lean}`K` for
distinct $`q \in H / (H \cap K)` are disjoint. -/
@[to_additive /-- For additive subgroups $`K \le H`, the cosets $`\operatorname{out}(q) +_{v} K` of
{lean}`K` for distinct $`q` in {lean}`H ⧸ K.addSubgroupOf H` are disjoint. -/]
theorem pairwise_disjoint_out_smul_subgroupOf :
    Pairwise (Function.onFun Disjoint
      fun q : H ⧸ K.subgroupOf H ↦ ((q.out : H) : G) • (K : Set G)) := by
  refine pairwise_disjoint_out_smul (G := H) (V := (K : Set G)) fun h hh ↦
    Set.disjoint_left.mpr ?_
  rintro _ ⟨k, hk, rfl⟩ hk'
  refine hh (Subgroup.mem_subgroupOf.mpr ?_)
  simpa [Subgroup.smul_def] using K.mul_mem hk' (K.inv_mem hk)

end Action

/-- Reindex a {name}`finsum` over $`G / K` along left multiplication by $`a : G` when the summand is
right {lean}`K`-invariant. No finiteness of the support of the summand is needed. -/
@[to_additive /-- Reindex a {name}`finsum` over $`G / K` along left addition of $`a : G` when the
summand is right {lean}`K`-invariant. No finiteness of the support of the summand is needed. -/]
theorem finsum_mulLeft_eq {G M : Type*} [Group G] [AddCommMonoid M] {K : Subgroup G}
    (a : G) (F : G → M) (hF : ∀ g : G, ∀ k ∈ K, F (g * k) = F g) :
    (∑ᶠ q : G ⧸ K, F (a * q.out)) = ∑ᶠ q : G ⧸ K, F q.out := by
  refine (finsum_congr fun q ↦ ?_).trans (finsum_comp_equiv (MulAction.toPerm a))
  rw [MulAction.toPerm_apply, apply_out_smul hF]

end QuotientGroup

namespace Subgroup

/-- If a map $`\tau : G \to G` sends every $`g^{-1}` into the double coset $`K \cdot g \cdot K`,
then {lean}`τ g ∈ K ↔ g ∈ K` for every $`g : G`. No compatibility of {lean}`τ` with the group
structure is needed. -/
theorem map_mem_iff_of_inv_mem_doubleCoset {G : Type*} [Group G] {K : Subgroup G} {τ : G → G}
    (hτg : ∀ g : G, ∃ a ∈ K, ∃ b ∈ K, τ g⁻¹ = a * g * b) (g : G) :
    τ g ∈ K ↔ g ∈ K := by
  -- `τ g = a * g⁻¹ * b` with `a, b ∈ K`, so `τ g ∈ K` exactly when `g⁻¹ ∈ K`.
  obtain ⟨a, ha, b, hb, hg⟩ := hτg g⁻¹
  rw [inv_inv] at hg
  rw [hg, K.mul_mem_cancel_right hb, K.mul_mem_cancel_left ha, K.inv_mem_iff]

/-- If a surjective group endomorphism {lean}`τ : G →* G` sends every $`g^{-1}` into the double
coset $`K \cdot g \cdot K`, then {lean}`K.map τ = K`. -/
theorem map_eq_self_of_inv_mem_doubleCoset {G : Type*} [Group G] {K : Subgroup G} (τ : G →* G)
    (hτ : Function.Surjective τ) (hτg : ∀ g : G, ∃ a ∈ K, ∃ b ∈ K, τ g⁻¹ = a * g * b) :
    K.map τ = K := by
  ext g
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (K.map_mem_iff_of_inv_mem_doubleCoset hτg x).2 hx
  · obtain ⟨x, rfl⟩ := hτ g
    exact ⟨x, (K.map_mem_iff_of_inv_mem_doubleCoset hτg x).1 hg, rfl⟩

/-- *The sum over cosets of an orbit map is invariant.* For a subgroup {lean}`H` of {lean}`G` with
finitely many cosets and an element {lean}`m`, fixed by {lean}`H`, of an additive commutative monoid
with a distributive {lean}`G`-action, the relative trace {lean}`∑ q : G ⧸ H, q.out • m` is fixed by
{lean}`G`: translation by {lean}`g` permutes the cosets, and $`\operatorname{out}(q) \cdot m`
depends only on the coset $`q`. -/
theorem smul_sum_out_smul {G : Type*} [Group G] {H : Subgroup G} [Fintype (G ⧸ H)] {M : Type*}
    [AddCommMonoid M] [DistribMulAction G M] {m : M} (hm : ∀ h ∈ H, h • m = m) (g : G) :
    g • ∑ q : G ⧸ H, q.out • m = ∑ q : G ⧸ H, q.out • m := by
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q ↦ ?_
  rw [smul_smul, MulAction.toPerm_apply]
  exact (QuotientGroup.apply_out_smul (f := fun x : G ↦ x • m)
    (fun x h hh ↦ by rw [mul_smul, hm h hh]) g q).symm

end Subgroup
