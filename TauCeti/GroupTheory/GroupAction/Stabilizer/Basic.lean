/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.QuotientGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Point stabilisers: their cardinality, and when they are normal

A homomorphism of acting groups compatible at a point restricts to a homomorphism of its
stabilizers. This restriction has the original kernel inside the source stabilizer, and is
surjective when the original homomorphism is. A subgroup inclusion restricts to an injective
map on point stabilizers, so the smaller stabilizer order divides the larger one. When a point
has a finite stabilizer, orbit–stabilizer makes the group, and each of its subgroups, finite
exactly when the orbit of that point is finite.

A count defined through a point stabiliser is useful only alongside the rules for moving it. Three
such rules are recorded here, all consequences of Mathlib machinery rather than new mathematics, and
all stated for {name}`Nat.card` because that is the form a numerical invariant of an orbit is wanted
in. The first of them is what lets the count descend to the orbit space, so that descent is recorded
here as well, as the definition
{forward (full := TauCeti.cardStabilizerOnOrbit)}`cardStabilizerOnOrbit`.

_Along an orbit_ the stabiliser order does not change: related points have conjugate
stabilisers, by {name}`MulAction.stabilizerEquivStabilizerOfOrbitRel`.

_Along an equivariant injection_ it does not change either: a map $`\alpha \to \beta` carrying the
action of $`G` to that of $`H` along a group isomorphism $`G \simeq_{*} H`, and separating the point
from its translates, identifies the stabilisers. So when the map is an equivalence, the equivalence
of orbit spaces it induces, {name}`TauCeti.MulAction.orbitRelQuotientCongr`, preserves
{forward (full := TauCeti.cardStabilizerOnOrbit)}`cardStabilizerOnOrbit`, and so does the splitting
{name}`TauCeti.MulAction.orbitRelQuotientSumEquiv` of the orbit space of an action on a sum
$`\alpha \oplus \beta`. These are what move a weighted count of orbits from one action to another.

_Along a surjection_ it divides: if a group homomorphism $`f` from $`G` to $`H` is onto and the two
actions agree at the point in question, then the $`G`-order of that point's stabiliser is
{name}`Nat.card` of {name}`MonoidHom.ker` $`f` times its $`H`-order. Taking $`f` to be a quotient
map gives the projective case, where the divisor is the subgroup quotiented out.

Over a single point the stabiliser also counts the group elements carrying a base point into a
subset of its orbit: each target point is reached by exactly one coset of the stabiliser.

The stabilizer of a point for the action of a subgroup $`H` is, inside the ambient group, the
intersection of $`H` with the ambient stabilizer ({forward}`Subgroup.map_subtype_stabilizer`).

A set is stabilized by a group element exactly when the element and its inverse both map the set
into itself; this is how stabilizers of sets are compared with monoids of maps preserving a set.

A subgroup $`T` normalized by the stabilizer of a point $`a` has a well-defined conjugate at each
point of the orbit of $`a`: the conjugate $`g T g^{-1}` depends only on $`g \cdot a`. This is how a
family of subgroups indexed by the points of a transitive action is built from one subgroup.

Finally, a group of prime order acting on its own finite subsets by translation has trivial
stabilisers away from the two fixed points $`\emptyset` and {name (full := Finset.univ)}`univ`: a
stabiliser is a subgroup, so it is trivial or everything, and a subset fixed by every translation is
empty or everything.

A point stabiliser of a permutation representation $`\rho`, a group homomorphism from $`G` to
{name}`Equiv.Perm` $`\alpha`, is a subgroup of the source, namely the comap of the stabiliser in
{forward_lean}`Equiv.Perm α`. The last two results say when that subgroup is the kernel — so in
particular normal — and, for a transitive representation, that normality of it is equivalent to
freeness of the action of the image.

## Main results

* {forward}`TauCeti.finite_iff_finite_orbit_of_finite_stabilizer` and
  {forward}`Subgroup.finite_iff_finite_orbit_of_finite_stabilizer`: when a point has a finite
  stabilizer, the group, or any subgroup of it, is finite exactly when the orbit of that point is
  finite.
* {forward}`MonoidHom.stabilizerMap`: restriction of a compatible homomorphism to point stabilizers,
  with {forward}`MonoidHom.stabilizerMap_surjective` and {forward}`MonoidHom.ker_stabilizerMap`
  describing its surjectivity and kernel.
* {forward}`Subgroup.eq_top_of_stabilizer_le`: a subgroup that contains the stabilizer of a point
  and moves that point to every point of its orbit is the whole group.

* {forward}`TauCeti.stabilizer_smul_eq_conj_smul`: the stabilizer of a translated point $`g \cdot a`
  is the pointwise conjugate $`\operatorname{conj}(g) \cdot \operatorname{stabilizer}(G, a)`.
* {forward}`MulAction.conj_smul_stabilizer`: pointwise conjugation of
  $`\operatorname{stabilizer}(G, a)` by $`g` equals $`\operatorname{stabilizer}(G, g \cdot a)`, with
  {forward}`MulAction.mem_normalizer_stabilizer_iff` and
  {forward}`MulAction.normalizer_stabilizer_eq_self_iff` characterizing the normalizer and
  self-normalizing property of $`\operatorname{stabilizer}(G, a)` pointwise along the orbit of $`a`.
* {forward}`MulAction.stabilizer_smul_eq_iff_mem_normalizer`: if the stabilizer of $`a` is $`K`, the
  stabilizer of $`g \cdot a` is $`K` exactly when $`g` normalizes $`K`.
* {forward}`TauCeti.conj_smul_eq_conj_smul_of_smul_eq`: if the stabilizer of $`a` normalizes $`T`,
  then the conjugate $`g T g^{-1}` depends only on $`g \cdot a`.
* {forward}`TauCeti.mem_stabilizer_set_iff_mapsTo`: an element stabilizes a set if and only if it
  and its inverse map the set into itself.
* {forward}`TauCeti.mem_stabilizer_set_units_iff`, {forward}`TauCeti.mem_iff_zpow_mul_mem`: a unit
  of a monoid stabilizes a set exactly when left multiplication by it preserves membership, and then
  so does left multiplication by each of its integer powers.
* {forward}`TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer`: two group elements carry $`x_0` to the
  same point exactly when they differ on the right by an element of the stabilizer of $`x_0`.
* {forward}`TauCeti.smul_left_inj_of_smul_eq_self_imp`,
  {forward}`TauCeti.op_smul_left_inj_of_op_smul_eq_self_imp`: pointwise orbit cancellation from
  trivial stabilizer at a point, for left and right ($`G^{mop}`) actions.
* {forward}`TauCeti.smul_eq_self_imp_of_smul`, {forward}`TauCeti.op_smul_eq_self_imp_of_op_smul`:
  trivial stabilizer is preserved along an orbit, for left and right ($`G^{mop}`) actions.
* {forward}`TauCeti.stabilizer_finset_eq_bot_of_prime_card_of_isPretransitive`: a transitive group
  of prime order acts freely on the nonempty proper finite subsets, with
  {forward}`TauCeti.stabilizer_finset_eq_bot_of_prime_card` the case of translation on the group
  itself.
* {forward}`TauCeti.card_stabilizer_of_orbitRel`: the stabiliser order is an invariant of the orbit,
  with {forward}`TauCeti.card_stabilizer_smul` the translate-presented corollary.
* {forward}`TauCeti.cardStabilizerOnOrbit`: that order as a function on the orbit space, with
  {forward}`TauCeti.cardStabilizerOnOrbit_mk` its evaluation lemma, and
  {forward}`TauCeti.cardStabilizerOnOrbit_dvd_card`,
  {forward}`TauCeti.cardStabilizerOnOrbit_le_card`: it divides, and so for a finite group is at
  most, the order of the group.
* {forward}`TauCeti.natCard_smul_mem_eq_natCard_mul_natCard_stabilizer`: the elements carrying a
  base point into a subset $`S` of its orbit number $`|S|` times the order of its stabiliser.
* {forward}`TauCeti.card_stabilizer_congr`: the stabiliser order is preserved by a map carrying one
  action to another along a group isomorphism, if it separates the point from its translates.
* {forward}`TauCeti.cardStabilizerOnOrbit_orbitRelQuotientCongr`: the orbit-space equivalence
  {name}`TauCeti.MulAction.orbitRelQuotientCongr` induced by an equivariant equivalence preserves
  the stabiliser orders.
* {forward}`TauCeti.cardStabilizerOnOrbit_orbitRelQuotientSMulEquiv`: so does its instance
  {name}`TauCeti.MulAction.orbitRelQuotientSMulEquiv`, translation between the orbits of conjugate
  subgroups.
* {forward}`TauCeti.cardStabilizerOnOrbit_orbitRelQuotientSumEquiv_symm`: the splitting
  {name}`TauCeti.MulAction.orbitRelQuotientSumEquiv` of the orbit space of an action on
  $`\alpha \oplus \beta` preserves the stabiliser orders.
* {forward}`MulAction.smul_eq_self_of_mem_sup_of_normal`: a point fixed by $`j^{-1}(I)`
  ($`I \trianglelefteq G`) and by lifts of every element of $`V' \le G` is fixed by
  $`j^{-1}(I \sqcup V')`.
* {forward}`TauCeti.card_stabilizer_eq_card_ker_mul_card_stabilizer`: the stabiliser order divides
  by {name}`Nat.card` of {name}`MonoidHom.ker` $`f` along a surjection $`f`, with
  {forward}`TauCeti.card_stabilizer_eq_card_subgroup_mul_card_stabilizer_quotient` the quotient-map
  corollary and {forward}`TauCeti.card_stabilizer_eq_card_subgroupOf_mul_card_stabilizer_map` its
  relative form, for a subgroup mapped into the quotient.
* {forward}`TauCeti.card_stabilizer_subgroupOf`: the degenerate case of that surjection, where the
  map is the isomorphism from $`\mathcal{G}`, as a subgroup of $`\mathcal{H}` via
  {name}`Subgroup.subgroupOf`, onto $`\mathcal{G}` and the order is unchanged.
* {forward}`TauCeti.card_stabilizer_coset_eq_card_stabilizer_inv_smul`: the class of $`g` in
  $`G / H` has, inside $`\operatorname{stabilizer}(G, p)`, a stabiliser of the same order as
  $`g^{-1} \cdot p` has inside $`H` — conjugation by $`g` is the bijection.
* {forward}`MonoidHom.comap_stabilizer_eq_ker`: the point stabiliser of a permutation representation
  is its kernel as soon as the image has trivial stabiliser at that point, and
  {forward}`MonoidHom.normal_comap_stabilizer_iff_isCancelSMul`: for a transitive representation
  that happens exactly when the image acts freely, which is exactly when the point stabiliser is
  normal.
-/

public section

namespace TauCeti

/-- *Orbit–stabilizer for finiteness*: a group acting with a finite point stabilizer is finite
exactly when the orbit of that point is finite. -/
theorem finite_iff_finite_orbit_of_finite_stabilizer {G X : Type*} [Group G] [MulAction G X]
    (x : X) [Finite (MulAction.stabilizer G x)] : Finite G ↔ (MulAction.orbit G x).Finite := by
  refine ⟨fun _ ↦ Finite.finite_mulAction_orbit x, fun h ↦ ?_⟩
  have := h.to_subtype
  exact Finite.of_equiv _ (MulAction.orbitProdStabilizerEquivGroup G x)

end TauCeti

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X]
  {Δ Γ : Subgroup G} (h : Δ ≤ Γ) (x : X)

/-- Inclusion of groups restricts to an inclusion of their stabilizers at the same point. -/
def stabilizerInclusion : MulAction.stabilizer Δ x →* MulAction.stabilizer Γ x where
  toFun g := ⟨⟨g.val.val, h g.val.property⟩, g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The inclusion of point stabilizers is injective. -/
theorem stabilizerInclusion_injective : Function.Injective (stabilizerInclusion h x) := by
  intro a b hab
  exact Subtype.ext (Subtype.ext (congrArg (fun g : MulAction.stabilizer Γ x => g.val.val) hab))

/-- The stabilizer order for a subgroup divides that for a larger group. -/
theorem card_stabilizer_dvd_card_stabilizer (h : Δ ≤ Γ) (x : X) :
    Nat.card (MulAction.stabilizer Δ x) ∣ Nat.card (MulAction.stabilizer Γ x) :=
  card_dvd_of_injective (stabilizerInclusion h x) (stabilizerInclusion_injective h x)

open MulAction

/-- Restricting a group action to a smaller subgroup preserves finiteness of a point
stabilizer. -/
theorem finite_stabilizer_of_le {G X : Type*} [Group G] [MulAction G X]
    {Δ Γ : Subgroup G} (h : Δ ≤ Γ) (x : X)
    [Finite (stabilizer Γ x)] : Finite (stabilizer Δ x) := by
  let f : stabilizer Δ x → stabilizer Γ x := fun g =>
    ⟨⟨g.val.val, h g.val.property⟩, by
      simpa only [mem_stabilizer_iff, Subgroup.smul_def] using g.property⟩
  exact Finite.of_injective f (by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun y : stabilizer Γ x => (y.val : Γ).val) hab)

/-- If a point has a finite stabilizer in {lean}`G`, then a subgroup of {lean}`G` is finite exactly
when the orbit of that point under the subgroup is finite. -/
theorem finite_iff_finite_orbit_of_finite_stabilizer {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) {x : X} [Finite (stabilizer G x)] : Finite H ↔ (orbit H x).Finite := by
  have : Finite (stabilizer H x) := by
    rw [← stabilizer_subgroupOf, ← comap_subtype]
    exact Finite.of_injective _ (H.subtype.subgroupComap_injective _ H.subtype_injective)
  exact TauCeti.finite_iff_finite_orbit_of_finite_stabilizer x

/-- A subgroup that contains the stabilizer of a point and moves that point to every point of its
orbit is the whole group. -/
@[to_additive /-- An additive subgroup that contains the stabilizer of a point and moves that
point to every point of its orbit is the whole group. -/]
theorem eq_top_of_stabilizer_le {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G}
    {x : X} (hH : stabilizer G x ≤ H) (h : ∀ g : G, ∃ k ∈ H, k • x = g • x) : H = ⊤ := by
  refine (eq_top_iff' H).mpr fun g ↦ ?_
  obtain ⟨k, hk, hkg⟩ := h g
  have hfix : k⁻¹ * g ∈ stabilizer G x := by
    rw [mem_stabilizer_iff, mul_smul, ← hkg, inv_smul_smul]
  simpa using H.mul_mem hk (hH hfix)

/-- The stabilizer of a point for the action of a subgroup {lean}`H`, viewed as a subgroup of the
ambient group, is the intersection of {lean}`H` with the stabilizer of the point. -/
@[to_additive (attr := simp) /-- The stabilizer of a point for the action of an additive subgroup
{lean}`H`, viewed as a subgroup of the ambient group, is the intersection of {lean}`H` with the
stabilizer of the point. -/]
theorem map_subtype_stabilizer (H : Subgroup G) (x : X) :
    (stabilizer H x).map H.subtype = H ⊓ stabilizer G x := by
  rw [← stabilizer_subgroupOf, subgroupOf_map_subtype, inf_comm]

end Subgroup

namespace MonoidHom

variable {G H α : Type*} [Group G] [Group H] [MulAction G α] [MulAction H α]

-- Adapted from the shared stabilizer restriction in
-- https://github.com/TauCetiProject/TauCeti/pull/20774/commits/453aea4ba653d79832226b40eacc05787333934e
/-- A homomorphism of acting groups compatible at {lean}`a` restricts to its stabilizers. -/
def stabilizerMap (f : G →* H) (a : α)
    (hcompat : ∀ g : G, f g • a = g • a) :
    MulAction.stabilizer G a →* MulAction.stabilizer H a :=
  (f.comp (MulAction.stabilizer G a).subtype).codRestrict _ fun g ↦ by
    simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply,
      MulAction.mem_stabilizer_iff, hcompat] using g.property

/-- The restricted homomorphism has the same underlying value as the original map. -/
@[simp]
theorem stabilizerMap_apply (f : G →* H) (a : α)
    (hcompat : ∀ g : G, f g • a = g • a) (g : MulAction.stabilizer G a) :
    (stabilizerMap f a hcompat g : H) = f g := (rfl)

/-- Surjectivity of a compatible group homomorphism descends to point stabilizers. -/
theorem stabilizerMap_surjective
    (f : G →* H) (hf : Function.Surjective f) (a : α)
    (hcompat : ∀ g : G, f g • a = g • a) : Function.Surjective (stabilizerMap f a hcompat) := by
  rintro ⟨q, hq⟩
  obtain ⟨g, rfl⟩ := hf q
  have hg : g ∈ MulAction.stabilizer G a := by
    simpa only [MulAction.mem_stabilizer_iff, hcompat] using hq
  exact ⟨⟨g, hg⟩, Subtype.ext (stabilizerMap_apply f a hcompat ⟨g, hg⟩)⟩

/-- The stabilizer map kills exactly the original kernel elements in the stabilizer. -/
@[simp]
theorem ker_stabilizerMap (f : G →* H) (a : α)
    (hcompat : ∀ g : G, f g • a = g • a) :
    (stabilizerMap f a hcompat).ker = f.ker.subgroupOf (MulAction.stabilizer G a) :=
  MonoidHom.ker_codRestrict _ _ _

end MonoidHom

namespace TauCeti

open Set in
open scoped Pointwise in
/-- A point in a set disjoint from each of its nontrivial translates has trivial stabilizer.

Injectivity of the orbit projection on the set alone does not imply this: it separates points,
whereas triviality of a stabilizer distinguishes group elements acting at the same point. -/
theorem stabilizer_eq_bot_of_disjoint_smul
    {G X : Type*} [Group G] [MulAction G X] {U : Set X}
    (hU : ∀ g : G, g ≠ 1 → Disjoint (g • U) U) {x : X} (hx : x ∈ U) :
    MulAction.stabilizer G x = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  have hgx := MulAction.mem_stabilizer_iff.mp hg
  by_contra hne
  exact disjoint_left.mp (hU g hne) (hgx ▸ smul_mem_smul_set hx) hx

variable {G α : Type*} [Group G] [MulAction G α]

open Set in
open scoped Pointwise in
/-- An element stabilizes a set if and only if it and its inverse map the set into itself. -/
theorem mem_stabilizer_set_iff_mapsTo {a : G} {s : Set α} :
    a ∈ MulAction.stabilizer G s ↔ MapsTo (a • ·) s s ∧ MapsTo (a⁻¹ • ·) s s := by
  rw [MulAction.mem_stabilizer_set]
  refine ⟨fun h => ⟨fun x hx => (h x).2 hx, fun x hx => (h _).1 (by simpa using hx)⟩,
    fun h x => ⟨fun hx => by simpa using h.2 hx, fun hx => h.1 hx⟩⟩

open scoped Pointwise in
/-- A unit {lean}`u` of a monoid stabilizes a set {lean}`s` exactly when left multiplication by
{lean}`u` preserves membership in {lean}`s`. -/
theorem mem_stabilizer_set_units_iff {M : Type*} [Monoid M] {u : Mˣ} {s : Set M} :
    u ∈ MulAction.stabilizer Mˣ s ↔ ∀ x, x ∈ s ↔ (u : M) * x ∈ s := by
  simp only [MulAction.mem_stabilizer_set, Units.smul_def, smul_eq_mul, iff_comm]

open scoped Pointwise in
/-- If left multiplication by a nonzero {lean}`c` preserves membership in a set {lean}`s`, so does
left multiplication by every integer power of {lean}`c`: the unit {lean}`c` lies in the stabilizer
of {lean}`s`. -/
theorem mem_iff_zpow_mul_mem {G₀ : Type*} [GroupWithZero G₀] {s : Set G₀} {c : G₀} (hc : c ≠ 0)
    (h : ∀ x, x ∈ s ↔ c * x ∈ s) (n : ℤ) (x : G₀) : x ∈ s ↔ c ^ n * x ∈ s := by
  have hU : Units.mk0 c hc ∈ MulAction.stabilizer G₀ˣ s := mem_stabilizer_set_units_iff.2 h
  simpa using mem_stabilizer_set_units_iff.1 (zpow_mem hU n) x

/-- Two group elements carrying the same point to {lean}`y` differ by an element stabilizing
{lean}`y`. -/
theorem mul_inv_mem_stabilizer_of_smul_eq (g h : G) {x y : α}
    (hg : g • x = y) (hh : h • x = y) : g * h⁻¹ ∈ MulAction.stabilizer G y := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff.mpr hh.symm, hg]

/-- Two group elements carry {lean}`x₀` to the same point exactly when they differ on the right by
an element of the stabilizer of {lean}`x₀`. -/
@[to_additive /-- Two additive-group elements carry {lean}`x₀` to the same point exactly when they
differ by an element of the additive stabilizer of {lean}`x₀`. -/]
theorem smul_eq_smul_iff_inv_mul_mem_stabilizer (x₀ : α) (a b : G) :
    a • x₀ = b • x₀ ↔ a⁻¹ * b ∈ MulAction.stabilizer G x₀ := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]

/-- Pointwise cancellation: trivial stabilizer at {lean}`x` implies
$`g \cdot x = h \cdot x \leftrightarrow g = h`. -/
@[to_additive /-- Pointwise additive cancellation: trivial stabilizer at {lean}`x` implies
{lean}`g +ᵥ x = h +ᵥ x ↔ g = h`. -/]
theorem smul_left_inj_of_smul_eq_self_imp {x : α}
    (hfree : ∀ g : G, g • x = x → g = 1) {g h : G} : g • x = h • x ↔ g = h :=
  (smul_eq_smul_iff_inv_mul_mem_stabilizer x g h).trans
    ⟨fun hm ↦ inv_mul_eq_one.1 (hfree _ hm), fun e ↦ by simp [e]⟩

/-- Right-action ({lean}`MulAction Gᵐᵒᵖ α`) pointwise cancellation: trivial stabilizer at {lean}`x`
implies $`op g \cdot x = op h \cdot x \leftrightarrow g = h`. -/
@[to_additive /-- Right additive-action ({lean}`AddAction Gᵃᵒᵖ α`) pointwise cancellation: trivial
stabilizer at {lean}`x` implies
$`\operatorname{op}(g) \mathbin{+_v} x = \operatorname{op}(h) \mathbin{+_v} x \iff g = h`. -/]
theorem op_smul_left_inj_of_op_smul_eq_self_imp {G α : Type*} [Group G] [MulAction Gᵐᵒᵖ α]
    {x : α} (hfree : ∀ g : G, MulOpposite.op g • x = x → g = 1) {g h : G} :
    MulOpposite.op g • x = MulOpposite.op h • x ↔ g = h :=
  (smul_left_inj_of_smul_eq_self_imp (G := Gᵐᵒᵖ) fun k hk ↦ MulOpposite.unop_injective
    ((hfree k.unop (k.op_unop.symm ▸ hk)).trans MulOpposite.unop_one.symm)).trans
    MulOpposite.op_injective.eq_iff

/-- Trivial stabilizer is preserved along an orbit: if {lean}`x` has trivial stabilizer under
{lean}`G`, so does $`h \cdot x` for every $`h : G`. -/
@[to_additive /-- Trivial stabilizer is preserved along an orbit: if {lean}`x` has trivial
stabilizer under {lean}`G`, so does {lean}`h +ᵥ x` for every $`h : G`. -/]
theorem smul_eq_self_imp_of_smul {x : α} (hfree : ∀ g : G, g • x = x → g = 1) (h : G) :
    ∀ g : G, g • (h • x) = h • x → g = 1 :=
  fun g hg ↦ conj_eq_one_iff.1
    (hfree (h⁻¹ * g * (h⁻¹)⁻¹) (by rw [inv_inv, mul_smul, mul_smul, hg, inv_smul_smul]))

/-- Trivial stabilizer is preserved along a right ({lean}`MulAction Gᵐᵒᵖ α`) orbit: if {lean}`x` has
trivial stabilizer under $`G^{mop}`, so does $`op h \cdot x` for every $`h : G`. -/
@[to_additive /-- Trivial stabilizer is preserved along a right ({lean}`AddAction Gᵃᵒᵖ α`) orbit: if
{lean}`x` has trivial stabilizer under $`G^{aop}`, so does $`\operatorname{op}(h) \mathbin{+_v} x`
for every $`h : G`. -/]
theorem op_smul_eq_self_imp_of_op_smul {G α : Type*} [Group G] [MulAction Gᵐᵒᵖ α] {x : α}
    (hfree : ∀ g : G, MulOpposite.op g • x = x → g = 1) (h : G) :
    ∀ g : G, MulOpposite.op g • (MulOpposite.op h • x) = MulOpposite.op h • x → g = 1 :=
  fun g hg ↦ MulOpposite.op_injective (smul_eq_self_imp_of_smul (G := Gᵐᵒᵖ)
    (fun k hk ↦ MulOpposite.unop_injective
      ((hfree k.unop (k.op_unop.symm ▸ hk)).trans MulOpposite.unop_one.symm))
    (MulOpposite.op h) (MulOpposite.op g) hg)

end TauCeti

namespace MulAction

variable {G α : Type*} [Group G] [MulAction G α]

open scoped Pointwise in
/-- Pointwise conjugation of a point stabilizer moves the stabilized point by the conjugating
element. -/
@[simp]
theorem conj_smul_stabilizer (g : G) (a : α) :
    MulAut.conj g • stabilizer G a = stabilizer G (g • a) :=
  (TauCeti.map_conj_eq_conj_smul g _).symm.trans (stabilizer_smul_eq_stabilizer_map_conj g a).symm

/-- An element {lean}`g` normalizes the point stabilizer of {lean}`a` if and only if $`g \cdot a`
and {lean}`a` have the same stabilizer. -/
theorem mem_normalizer_stabilizer_iff (a : α) (g : G) :
    g ∈ Subgroup.normalizer (stabilizer G a : Set G) ↔ stabilizer G (g • a) = stabilizer G a := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, ← MulEquiv.toMonoidHom_eq_coe,
    ← stabilizer_smul_eq_stabilizer_map_conj]

/-- *Translates of a point with stabilizer {lean}`K`.* If the stabilizer of {lean}`a` is {lean}`K`,
then the stabilizer of $`g \cdot a` is {lean}`K` exactly when {lean}`g` normalizes {lean}`K`. -/
theorem stabilizer_smul_eq_iff_mem_normalizer {K : Subgroup G} {a : α}
    (ha : stabilizer G a = K) {g : G} :
    stabilizer G (g • a) = K ↔ g ∈ Subgroup.normalizer (K : Set G) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, ha, Subgroup.mem_normalizer_iff_map_conj_eq,
    MulEquiv.toMonoidHom_eq_coe]

/-- A point stabilizer {lean}`stabilizer G a` is self-normalizing if and only if no translate
$`g \cdot a` distinct from {lean}`a` has the same stabilizer as {lean}`a`. -/
theorem normalizer_stabilizer_eq_self_iff (a : α) :
    Subgroup.normalizer (stabilizer G a : Set G) = stabilizer G a ↔
      ∀ g : G, stabilizer G (g • a) = stabilizer G a → g • a = a := by
  rw [le_antisymm_iff, and_iff_left Subgroup.le_normalizer, IsMemLE.le_iff_mem_imp_mem]
  simp only [mem_normalizer_stabilizer_iff, mem_stabilizer_iff]

end MulAction

namespace TauCeti

variable {G α : Type*} [Group G] [MulAction G α]

open scoped Pointwise in
/-- The stabilizer of a translated point $`g \cdot a` is the pointwise conjugate
{lean}`MulAut.conj g • MulAction.stabilizer G a`. -/
theorem stabilizer_smul_eq_conj_smul (g : G) (a : α) :
    MulAction.stabilizer G (g • a) = MulAut.conj g • MulAction.stabilizer G a := by
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulEquiv.toMonoidHom_eq_coe,
    map_conj_eq_conj_smul]

open scoped Pointwise in
/-- If the stabilizer of {lean}`a` normalizes a subgroup {lean}`T`, then the conjugate $`g T g^{-1}`
depends only on the point $`g \cdot a`. -/
theorem conj_smul_eq_conj_smul_of_smul_eq {T : Subgroup G} {a : α}
    (hT : MulAction.stabilizer G a ≤ Subgroup.normalizer (T : Set G)) {g h : G}
    (hgh : g • a = h • a) : MulAut.conj g • T = MulAut.conj h • T := by
  have hmem : g⁻¹ * h ∈ Subgroup.normalizer (T : Set G) :=
    hT (by rw [MulAction.mem_stabilizer_iff, mul_smul, ← hgh, inv_smul_smul])
  have hfix : MulAut.conj (g⁻¹ * h) • T = T := by
    rw [Subgroup.pointwise_smul_def]
    exact Subgroup.mem_normalizer_iff_map_conj_eq.mp hmem
  conv_rhs => rw [← mul_inv_cancel_left g h, map_mul, mul_smul, hfix]

/-- *The order of a stabiliser is constant along an orbit*: points related by the orbit
relation have conjugate stabilisers, hence stabilisers of equal cardinality.

This is what lets a count defined through a point stabiliser — the order $`e_P` of an elliptic
point of a Fuchsian group, say — be read as an invariant of the orbit. It holds with no
finiteness hypothesis: for an infinite stabiliser both sides are $`0`, by {name}`Nat.card`'s
convention. -/
theorem card_stabilizer_of_orbitRel {a b : α} (h : MulAction.orbitRel G α a b) :
    Nat.card (MulAction.stabilizer G a) = Nat.card (MulAction.stabilizer G b) :=
  Nat.card_congr (MulAction.stabilizerEquivStabilizerOfOrbitRel h).toEquiv

/-- The orbit invariance of {name}`card_stabilizer_of_orbitRel` in the form wanted when the second
point is presented as a translate of the first.

Not {attr}`@[simp]`: whether {lean}`Nat.card (MulAction.stabilizer G (g • a))` is in normal form
depends on the action, since a {tactic}`simp` lemma for the particular $`\bullet` can rewrite inside
it. -/
theorem card_stabilizer_smul (g : G) (a : α) :
    Nat.card (MulAction.stabilizer G (g • a)) = Nat.card (MulAction.stabilizer G a) :=
  card_stabilizer_of_orbitRel (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit a g))

/-- *The stabiliser order as a function on the orbit space.* {name}`card_stabilizer_of_orbitRel`
says the order is constant along an orbit, so it descends to
{lean}`MulAction.orbitRel.Quotient G α`, which is the form wanted when the count is summed over
orbits rather than over points.

Note this counts the stabiliser in {lean}`G` itself. When the action is not faithful the kernel sits
inside every stabiliser and inflates each value by {name}`Nat.card` of it — so for a group acting
through a quotient, this is the order upstairs, not the order of the group that acts effectively.
{forward}`card_stabilizer_eq_card_subgroup_mul_card_stabilizer_quotient` is the conversion between
the two. -/
noncomputable def cardStabilizerOnOrbit (q : MulAction.orbitRel.Quotient G α) : ℕ :=
  Quotient.liftOn' q (fun a ↦ Nat.card (MulAction.stabilizer G a))
    fun _ _ h ↦ card_stabilizer_of_orbitRel h

/-- Evaluating {name}`cardStabilizerOnOrbit` on the orbit of {lean}`a` recovers the stabiliser order
at {lean}`a`. -/
@[simp]
theorem cardStabilizerOnOrbit_mk (a : α) :
    cardStabilizerOnOrbit (Quotient.mk'' a : MulAction.orbitRel.Quotient G α) =
      Nat.card (MulAction.stabilizer G a) := by
  unfold cardStabilizerOnOrbit
  rfl

/-- The stabiliser order of an orbit divides the order of the group. -/
theorem cardStabilizerOnOrbit_dvd_card (q : MulAction.orbitRel.Quotient G α) :
    cardStabilizerOnOrbit q ∣ Nat.card G := by
  induction q using Quotient.inductionOn with | h a => ?_
  rw [cardStabilizerOnOrbit_mk]
  exact Subgroup.card_subgroup_dvd_card _

/-- For a finite group, the stabiliser order of an orbit is at most the order of the group. -/
theorem cardStabilizerOnOrbit_le_card [Finite G] (q : MulAction.orbitRel.Quotient G α) :
    cardStabilizerOnOrbit q ≤ Nat.card G :=
  Nat.le_of_dvd Nat.card_pos (cardStabilizerOnOrbit_dvd_card q)

/-- *Stabilisers are finite in a subgroup of finite index exactly when they are finite in the larger
group.* For $`V \le U` of finite index, the stabiliser of {lean}`x` in {lean}`V` is the intersection
of its stabiliser in {lean}`U` with {lean}`V`, which has finite index in it. Finiteness is stated as
{lean}`Nat.card ≠ 0`. -/
theorem natCard_stabilizer_ne_zero_iff_of_le {V U : Subgroup G} (hle : V ≤ U)
    [V.IsFiniteRelIndex U] (x : α) :
    Nat.card (MulAction.stabilizer V x) ≠ 0 ↔ Nat.card (MulAction.stabilizer U x) ≠ 0 := by
  set H : Subgroup U := V.subgroupOf U
  -- `H ⊓ stabilizer U x` is the stabiliser of `x` in `V`, read inside `U`
  have he : (H ⊓ MulAction.stabilizer U x : Subgroup U) ≃ MulAction.stabilizer V x :=
    { toFun u := ⟨⟨u.val.val, Subgroup.mem_subgroupOf.mp (Subgroup.mem_inf.mp u.property).1⟩,
        (Subgroup.mem_inf.mp u.property).2⟩
      invFun v := ⟨⟨v.val.val, hle v.val.property⟩, Subgroup.mem_inf.mpr
        ⟨Subgroup.mem_subgroupOf.mpr v.val.property, v.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have := Subgroup.isFiniteRelIndex_of_finiteIndex (H := H) (K := MulAction.stabilizer U x)
  rw [← Subgroup.relIndex_mul_card (H := H) (K := MulAction.stabilizer U x), Nat.card_congr he]
  exact ⟨mul_ne_zero Subgroup.relIndex_ne_zero, right_ne_zero_of_mul⟩

section Congr

variable {H β : Type*} [Group H] [MulAction H β]

/-- *Stabiliser orders are preserved by an equivariant injection*: if $`f : \alpha \to \beta`
carries the {lean}`G`-action at {lean}`a` to the {lean}`H`-action along a group isomorphism
{lean}`φ : G ≃* H`, and separates {lean}`a` from its translates, then {lean}`φ` maps the stabiliser
of {lean}`a` onto that of {lean}`f a`, so the two have the same order.

Both hypotheses are asked for only at {lean}`a`, as that is all the count needs: a caller holding an
equivariant injective {lean}`f` supplies $`g \mapsto h\varphi(g, a)` and {lean}`fun _ h ↦ hf h`. -/
theorem card_stabilizer_congr (φ : G ≃* H) {f : α → β} (a : α)
    (hφ : ∀ g : G, f (g • a) = φ g • f a) (hf : ∀ g : G, f (g • a) = f a → g • a = a) :
    Nat.card (MulAction.stabilizer H (f a)) = Nat.card (MulAction.stabilizer G a) :=
  Nat.card_congr (φ.toEquiv.subtypeEquiv fun g ↦ by
    simpa [← hφ] using ⟨congrArg f, hf g⟩).symm

/-- {name}`MulAction.orbitRelQuotientCongr` preserves the stabiliser order of an orbit. -/
@[simp]
theorem cardStabilizerOnOrbit_orbitRelQuotientCongr (φ : G ≃* H) (e : α ≃ β)
    (he : ∀ (g : G) (a : α), e (g • a) = φ g • e a) (q : MulAction.orbitRel.Quotient G α) :
    cardStabilizerOnOrbit (MulAction.orbitRelQuotientCongr φ e he q) = cardStabilizerOnOrbit q :=
  Quotient.inductionOn q fun a ↦ by simpa only [MulAction.orbitRelQuotientCongr_mk,
    cardStabilizerOnOrbit_mk] using card_stabilizer_congr φ a (he · a) fun _ h ↦ e.injective h

end Congr

open scoped Pointwise in
/-- {name}`MulAction.orbitRelQuotientSMulEquiv` applied to {lean}`g` and {lean}`hHK` preserves the
stabiliser orders of the orbits. -/
@[simp]
theorem cardStabilizerOnOrbit_orbitRelQuotientSMulEquiv (g : G) {H K : Subgroup G}
    (hHK : ConjAct.toConjAct g • H = K) (q : MulAction.orbitRel.Quotient H α) :
    cardStabilizerOnOrbit (MulAction.orbitRelQuotientSMulEquiv g hHK q) =
      cardStabilizerOnOrbit q := by
  rw [MulAction.orbitRelQuotientSMulEquiv_eq_orbitRelQuotientCongr]
  exact cardStabilizerOnOrbit_orbitRelQuotientCongr _ _ _ q

section Sum

variable {β : Type*} [MulAction G β]

/-- {name}`MulAction.orbitRelQuotientSumEquiv` preserves the stabiliser order of an orbit: the orbit
it sends to {forward_lean}`Sum.inl q` or to {forward_lean}`Sum.inr q` has the stabiliser order of
$`q`. -/
@[simp]
theorem cardStabilizerOnOrbit_orbitRelQuotientSumEquiv_symm
    (s : MulAction.orbitRel.Quotient G α ⊕ MulAction.orbitRel.Quotient G β) :
    cardStabilizerOnOrbit (MulAction.orbitRelQuotientSumEquiv.symm s) =
      s.elim cardStabilizerOnOrbit cardStabilizerOnOrbit := by
  rcases s with (q | q) <;> induction q using Quotient.inductionOn <;>
    simp only [MulAction.orbitRelQuotientSumEquiv_symm_inl_mk,
      MulAction.orbitRelQuotientSumEquiv_symm_inr_mk, cardStabilizerOnOrbit_mk, Sum.elim_inl,
      Sum.elim_inr] <;>
    exact card_stabilizer_congr (.refl G) _ (by simp) (by simp)

end Sum

/-- *A surjection of acting groups divides stabiliser orders by its kernel*: if {lean}`f : G →* H`
is surjective and the {lean}`H`-action agrees with the {lean}`G`-action along {lean}`f` _at the
point {lean}`a`_, then the stabiliser of {lean}`a` in {lean}`G` is {lean}`Nat.card f.ker` times its
stabiliser in {lean}`H`.

Compatibility is asked for only at {lean}`a`, not globally, since that is all the count needs; a
caller holding the global statement supplies $`g \mapsto h(g, a)`. -/
theorem card_stabilizer_eq_card_ker_mul_card_stabilizer {H : Type*} [Group H] [MulAction H α]
    (f : G →* H) (hf : Function.Surjective f) (a : α) (hcompat : ∀ g : G, f g • a = g • a) :
    Nat.card (MulAction.stabilizer G a) =
      Nat.card f.ker * Nat.card (MulAction.stabilizer H a) := by
  have hle : f.ker ≤ MulAction.stabilizer G a := fun n hn ↦ by
    rw [MulAction.mem_stabilizer_iff, ← hcompat n, MonoidHom.mem_ker.mp hn, one_smul]
  let φ := f.stabilizerMap a hcompat
  have hsurj : Function.Surjective φ := f.stabilizerMap_surjective hf a hcompat
  have hker : φ.ker = f.ker.subgroupOf (MulAction.stabilizer G a) :=
    f.ker_stabilizerMap a hcompat
  rw [← φ.ker.card_mul_index, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, hker,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
  simp

/-- *Passing to a quotient group divides stabiliser orders by the subgroup*: the case of
{name}`card_stabilizer_eq_card_ker_mul_card_stabilizer` for the quotient map, whose kernel is
{lean}`N`.

This is the step from a matrix-group stabiliser order to the projective one. The divisor is
{lean}`Nat.card N` in general; for
$`\operatorname{SL}(2, \mathbb{Z}) \twoheadrightarrow \operatorname{PSL}(2, \mathbb{Z})` that is the
centre $`\pm1`, so there the elliptic orders $`e_P` are the matrix counts halved. For a Fuchsian
$`\Gamma` with $`-I \notin \Gamma` the two counts coincide. -/
theorem card_stabilizer_eq_card_subgroup_mul_card_stabilizer_quotient (N : Subgroup G) [N.Normal]
    [MulAction (G ⧸ N) α] (a : α)
    (hcompat : ∀ g : G, (QuotientGroup.mk g : G ⧸ N) • a = g • a) :
    Nat.card (MulAction.stabilizer G a) =
      Nat.card N * Nat.card (MulAction.stabilizer (G ⧸ N) a) := by
  have h := card_stabilizer_eq_card_ker_mul_card_stabilizer (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) a hcompat
  rwa [QuotientGroup.ker_mk'] at h

/-- *The relative form: a subgroup, and its image in the quotient.* For $`\Gamma \le G`, the
stabiliser of {lean}`a` in {lean}`Γ` is {lean}`Nat.card (N.subgroupOf Γ)` — the part of {lean}`N`
that {lean}`Γ` actually contains — times the stabiliser of {lean}`a` in the image of {lean}`Γ` in
$`G / N`.

{name}`card_stabilizer_eq_card_subgroup_mul_card_stabilizer_quotient` is the case $`\Gamma = \top`,
where the divisor is all of {lean}`N`. The relative statement is what a Fuchsian group needs, where
{lean}`Γ` is a subgroup of $`\operatorname{SL}(2, \mathbb{Z})` and {lean}`N` the centre: there the
divisor measures how much of $`\pm I` lies in {lean}`Γ`, and the projective elliptic order $`e_P` is
the matrix stabiliser order divided by it. Evaluating that divisor is a fact about the particular
{lean}`Γ` and is not proved here. -/
theorem card_stabilizer_eq_card_subgroupOf_mul_card_stabilizer_map (N : Subgroup G) [N.Normal]
    [MulAction (G ⧸ N) α] (Γ : Subgroup G) (a : α)
    (hcompat : ∀ g : Γ, (QuotientGroup.mk (g : G) : G ⧸ N) • a = (g : G) • a) :
    Nat.card (MulAction.stabilizer Γ a) = Nat.card (N.subgroupOf Γ) *
      Nat.card (MulAction.stabilizer (Γ.map (QuotientGroup.mk' N)) a) := by
  rw [card_stabilizer_eq_card_ker_mul_card_stabilizer ((QuotientGroup.mk' N).subgroupMap Γ)
    (MonoidHom.subgroupMap_surjective _ _) a hcompat, Subgroup.ker_subgroupMap,
    QuotientGroup.ker_mk']

/-- *Stabiliser orders agree across {name (full := Subgroup.subgroupOf)}`subgroupOf`.* For
$`\mathcal{G} \le \mathcal{H}`, a point has the same stabiliser order in {lean}`𝒢.subgroupOf ℋ` as
in {lean}`𝒢` itself.

This is the transport wanted whenever an orbit count produced inside {lean}`ℋ` has to be read
against the {lean}`𝒢`-orbit it weights, since {name}`cardStabilizerOnOrbit` reads the order in
{lean}`𝒢`. Mathlib's {name}`MulAction.stabilizerEquivStabilizer` transports between two _points_ of
one group, not between two groups at one point, so it does not apply here. -/
-- Not `@[simp]`, tested: the same reason as `card_stabilizer_smul` above — the left-hand side is
-- not in simp-normal form, because `MulAction.mem_stabilizer_iff` rewrites the membership
-- condition underneath the `Nat.card`, taking it to `Nat.card { x // x • a = a }`. `simpNF`
-- rejects the attribute.
theorem card_stabilizer_subgroupOf {𝒢 ℋ : Subgroup G} (hle : 𝒢 ≤ ℋ) (a : α) :
    Nat.card (MulAction.stabilizer (↥(𝒢.subgroupOf ℋ)) a) =
      Nat.card (MulAction.stabilizer 𝒢 a) := by
  -- the degenerate case of `card_stabilizer_eq_card_ker_mul_card_stabilizer`: the two groups act
  -- through the same elements of `G`, so the comparison map `Subgroup.subgroupOfEquivOfLe` is an
  -- isomorphism and the kernel factor is `1`
  rw [card_stabilizer_eq_card_ker_mul_card_stabilizer (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hle).surjective a
      -- both groups act through the same element of `G`; `Subgroup.smul_def` unfolds the two
      -- `Subgroup.instMulAction` layers and `subgroupOfEquivOfLe`'s structure projection, rather
      -- than leaving that chain to `rfl`
      fun g ↦ by simp [Subgroup.smul_def],
    MonoidHom.ker_eq_bot _ (Subgroup.subgroupOfEquivOfLe hle).injective]
  simp

open _root_.MulAction in
open scoped Pointwise in
/-- *The stabiliser of a coset and the stabiliser of the translated point have the same order.* The
class of {lean}`g` in $`G / H` is stabilised inside {lean}`stabilizer G p` by exactly as many
elements as $`g^{-1} \cdot p` is stabilised by inside {lean}`H`.

Stated at the level of a single group acting on {lean}`α`; the two-group form used below is the
instance $`G := \mathcal{H}`, $`H` the {name}`Subgroup.subgroupOf` of $`\mathcal{G}` in
$`\mathcal{H}`, $`g := \uparrow h`. -/
-- Not `@[simp]`, tested: `simpNF` runs over
-- the whole library, so the downstream global `@[simp]`
-- `TauCeti.stabilizer_eq_mackeySubgroup_subgroupOf` rewrites the left-hand side to
-- `Nat.card ((mackeySubgroup g H (stabilizer G p)).subgroupOf (stabilizer G p))` regardless of
-- which module carries the attribute. The obstruction is that lemma, not this one's placement.
theorem card_stabilizer_coset_eq_card_stabilizer_inv_smul (H : Subgroup G) (p : α) (g : G) :
    Nat.card (stabilizer (↥(stabilizer G p)) ((g : G ⧸ H))) =
      Nat.card (stabilizer (↥H) (g⁻¹ • p)) := by
  -- conjugation by `g` is the bijection: an `x` fixing `p` and fixing the class of `g` satisfies
  -- `g⁻¹ * x * g ∈ H`, and that conjugate fixes `g⁻¹ • p`; conjugating back is the inverse
  refine Nat.card_congr ⟨fun x => ⟨⟨g⁻¹ * (x : G) * g, ?_⟩, ?_⟩,
    fun h => ⟨⟨g * (h : G) * g⁻¹, ?_⟩, ?_⟩, fun x => ?_, fun h => ?_⟩
  · -- the stabiliser of a coset is the conjugate subgroup, by `stabilizer_quotientGroup_mk`
    have hx := x.property
    rw [mem_stabilizer_iff, Subgroup.smul_def, ← mem_stabilizer_iff,
      stabilizer_quotientGroup_mk, mem_conj_smul] at hx
    exact hx
  · -- `g⁻¹ * x * g` sends `g⁻¹ • p` to `g⁻¹ • (x • p)`, and `x` fixes `p`
    have hp := (x : ↥(stabilizer G p)).property
    rw [mem_stabilizer_iff] at hp
    rw [mem_stabilizer_iff, Subgroup.smul_def, mul_smul, mul_smul, smul_inv_smul, hp]
  · -- `hh` is stated for the `↥H`-action; `Subgroup.smul_def` puts it in the `G`-action the
    -- conjugated element acts by
    have hh := h.property
    rw [mem_stabilizer_iff, Subgroup.smul_def] at hh
    rw [mem_stabilizer_iff, mul_smul, mul_smul, hh, smul_inv_smul]
  · -- same route back: membership in the conjugate subgroup is `h ∈ H` after cancellation
    rw [mem_stabilizer_iff, Subgroup.smul_def, ← mem_stabilizer_iff,
      stabilizer_quotientGroup_mk, mem_conj_smul]
    simp [mul_assoc]
  · exact Subtype.ext (Subtype.ext (by simp [mul_assoc]))
  · exact Subtype.ext (Subtype.ext (by simp [mul_assoc]))

open _root_.MulAction in
/-- *Counting group elements by where they send a point.* If every point of {lean}`S` lies in the
orbit of {lean}`b`, then the elements $`g` with $`g \cdot b \in S` number $`|S|` times the order of
the stabilizer of {lean}`b`: over each point of {lean}`S` they form a coset of that stabilizer. -/
theorem natCard_smul_mem_eq_natCard_mul_natCard_stabilizer (b : α) {S : Set α}
    (hS : S ⊆ orbit G b) :
    Nat.card {g : G // g • b ∈ S} = Nat.card S * Nat.card (stabilizer G b) := by
  -- The orbit-stabilizer decomposition `G ≃ orbit G b × stabilizer G b` has orbit component
  -- `g • b`, the coset of `g` read through `orbitEquivQuotientStabilizer`.
  have hfst (g : G) : (((orbitProdStabilizerEquivGroup G b).symm g).1 : α) = g • b :=
    orbitEquivQuotientStabilizer_symm_apply G b g
  calc Nat.card {g : G // g • b ∈ S}
      = Nat.card {p : orbit G b × stabilizer G b // (p.1 : α) ∈ S} :=
        Nat.card_congr ((orbitProdStabilizerEquivGroup G b).symm.subtypeEquiv fun g ↦ by
          rw [hfst])
    _ = Nat.card ({o : orbit G b // (o : α) ∈ S} × stabilizer G b) :=
        Nat.card_congr
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun o : orbit G b ↦ (o : α) ∈ S))
    _ = Nat.card S * Nat.card (stabilizer G b) := by
        rw [Nat.card_prod, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype fun hx ↦ hS hx)]

section PrimeCard

open scoped Pointwise

/-- *A transitive group of prime order acts freely on the nonempty proper subsets.* If {lean}`G` has
prime order and acts transitively on a finite type {lean}`α`, the setwise stabiliser of a nonempty
finset {lean}`S ≠ Finset.univ` of {lean}`α` is trivial. -/
theorem stabilizer_finset_eq_bot_of_prime_card_of_isPretransitive {G α : Type*} [Group G]
    [MulAction G α] [MulAction.IsPretransitive G α] [Fintype α] [DecidableEq α]
    (hG : (Nat.card G).Prime) {S : Finset α} (hne : S.Nonempty) (hS : S ≠ Finset.univ) :
    MulAction.stabilizer G S = ⊥ := by
  have := Fact.mk hG
  refine (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_right fun htop ↦ hS ?_
  obtain ⟨a, ha⟩ := hne
  refine Finset.eq_univ_of_forall fun b ↦ ?_
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G a b
  have hg : g ∈ MulAction.stabilizer G S := htop ▸ Subgroup.mem_top _
  rw [MulAction.mem_stabilizer_iff] at hg
  rw [← hg]
  exact Finset.smul_mem_smul_finset ha

/-- *Translation by a group of prime order is free on the nonempty proper subsets.* If {lean}`G` has
prime order, the stabiliser of a nonempty finset {lean}`S ≠ Finset.univ` of {lean}`G` under
translation is trivial. -/
theorem stabilizer_finset_eq_bot_of_prime_card {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : (Nat.card G).Prime) {S : Finset G} (hne : S.Nonempty) (hS : S ≠ Finset.univ) :
    MulAction.stabilizer G S = ⊥ :=
  stabilizer_finset_eq_bot_of_prime_card_of_isPretransitive hG hne hS

end PrimeCard

end TauCeti

namespace MonoidHom

open Equiv

variable {G α : Type*} [Group G]

/-- If a point has trivial stabiliser under the image of a permutation representation, then its
stabiliser in the source is the kernel of the representation. -/
theorem comap_stabilizer_eq_ker (ρ : G →* Perm α) (i : α)
    (hi : MulAction.stabilizer ρ.range i = ⊥) :
    (MulAction.stabilizer (Perm α) i).comap ρ = ρ.ker := by
  ext g
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, MonoidHom.mem_ker]
  refine ⟨fun hg => ?_, fun hg => by rw [hg, one_smul]⟩
  let h : ρ.range := ⟨ρ g, MonoidHom.mem_range.mpr ⟨g, rfl⟩⟩
  have hh : h = 1 := by
    rw [← Subgroup.mem_bot, ← hi, MulAction.mem_stabilizer_iff]
    exact hg
  exact congrArg Subtype.val hh

/-- For a transitive permutation representation, a point stabiliser is normal in the source
exactly when the image acts freely. -/
theorem normal_comap_stabilizer_iff_isCancelSMul (ρ : G →* Perm α)
    (hρ : MulAction.IsPretransitive ρ.range α) (i : α) :
    ((MulAction.stabilizer (Perm α) i).comap ρ).Normal ↔ IsCancelSMul ρ.range α := by
  refine ⟨fun hN => ?_, fun hfree => ?_⟩
  · set K := (MulAction.stabilizer (Perm α) i).comap ρ
    have hK : ∀ (g : G) (j : α), ρ g j = j ↔ g ∈ K := by
      intro g j
      obtain ⟨h, hh⟩ := hρ.exists_smul_eq i j
      obtain ⟨k, hk⟩ : (h : Perm α) ∈ ρ.range := h.property
      have hki : ρ k i = j := hk ▸ hh
      have hconj : k⁻¹ * g * k ∈ K ↔ ρ g j = j := by
        rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
        simp only [map_mul, map_inv, Perm.smul_def, Perm.mul_apply]
        calc
          (ρ k)⁻¹ (ρ g (ρ k i)) = i ↔ ρ g (ρ k i) = ρ k i := by
            rw [Perm.inv_eq_iff_eq]
          _ ↔ ρ g j = j := by rw [hki]
      rw [← hconj]
      exact ⟨fun hg => by simpa [mul_assoc] using hN.conj_mem _ hg k,
        fun hg => by simpa using hN.conj_mem _ hg k⁻¹⟩
    refine isCancelSMul_iff_stabilizer_eq_bot.mpr fun j => ?_
    refine (Subgroup.eq_bot_iff_forall _).mpr fun h hh => ?_
    obtain ⟨g, hg⟩ : (h : Perm α) ∈ ρ.range := h.property
    have hgj : ρ g j = j := hg ▸ hh
    refine Subtype.ext <| hg ▸ Equiv.ext fun k => ?_
    exact (hK g k).mpr ((hK g j).mp hgj)
  · rw [comap_stabilizer_eq_ker ρ i (IsCancelSMul.stabilizer_eq_bot i)]
    infer_instance

end MonoidHom

namespace MulAction

/-- If $`I \trianglelefteq G` is normal, {lean}`x` is fixed by $`j^{-1}(I)`, and every element of
$`V' \le G` lifts along {lean}`j` to an element of {lean}`Γ` fixing {lean}`x`, then {lean}`x` is
fixed by $`j^{-1}(I \sqcup V')`. -/
theorem smul_eq_self_of_mem_sup_of_normal {Γ G X : Type*} [Monoid Γ] [Group G] [MulAction Γ X]
    (j : Γ →* G) {I V' : Subgroup G} [I.Normal] {x : X} (hI : ∀ g : Γ, j g ∈ I → g • x = x)
    (hV : ∀ v ∈ V', ∃ t : Γ, t • x = x ∧ j t = v) {g : Γ} (hg : j g ∈ I ⊔ V') :
    g • x = x := by
  obtain ⟨i, hi, v, hv, h_eq⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  obtain ⟨t, ht, hjt⟩ := hV v⁻¹ (V'.inv_mem hv)
  have hgt : j (g * t) ∈ I := by simpa [map_mul, ← h_eq, hjt] using hi
  calc g • x = g • (t • x) := by rw [ht]
    _ = (g * t) • x := (mul_smul g t x).symm
    _ = x := hI _ hgt

end MulAction

end
