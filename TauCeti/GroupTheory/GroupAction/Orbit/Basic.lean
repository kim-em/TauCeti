/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import TauCeti.Algebra.Group.Action.Basic
public import TauCeti.Dynamics.ForwardOrbit
import Mathlib.GroupTheory.GroupAction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariant-and-witness orbit criteria

To certify that the orbit $`\operatorname{orbit}(H, a)` of a point $`a` under a subset-like
structure $`H` (such as a subgroup or submonoid acting via instances {forward_lean}`SetLike S G` and
{forward_lean}`SMul G α`) equals a target set $`s`, it suffices to bound the orbit from above and
below independently:

* *Upper bound ({forward}`MulAction.orbit_subset_of_invariant`):* an invariant function
  $`f : \alpha \to \beta` taking the constant value $`f(a)` along the orbit confines the orbit
  inside $`s`, provided every point with $`f(x) = f(a)` lies in $`s`.
* *Lower bound ({forward}`MulAction.image_smul_subset_orbit`):* any witness set $`W \subseteq H`
  maps into $`\operatorname{orbit}(H, a)` under $`g \mapsto g \cdot a`.

Combining the two gives {forward}`MulAction.orbit_eq_of_invariant` for an arbitrary witness set
{forward_lean}`(W : Set G)`, and {forward}`MulAction.orbit_eq_of_invariant_list` for an explicit
witness list $`\mathit{ws}`, a {name}`List` of elements of $`G`. Separating the witness membership
condition ($`\forall g \in \mathit{ws},\ g \in H`) from the covering check
($`\forall x \in s,\ x \in \operatorname{map}((\cdot \bullet a), \mathit{ws})`) lets computational
proofs discharge the covering check on concrete ambient elements without packing subgroup-membership
proofs into the witness list.

The file also identifies two orbits of cyclic actions: the orbit of $`x` under the
$`\mathbb{N}`-action of {forward_lean}`IterateMulAct f` is its forward orbit
{forward_lean}`Function.forwardOrbit f x = Set.range fun n ↦ f^[n] x`, and the orbit under
{name}`Subgroup.zpowers` of $`g` consists of the points $`g^n \cdot x`, $`n : \mathbb{Z}`.

## Main results

* {forward}`MulAction.orbit_subset_of_invariant`: a function constant along the $`M`-orbit of $`a`
  confines $`\operatorname{orbit}(M, a)` inside any set containing its fiber through $`a`.
* {forward}`MulAction.image_smul_subset_orbit`: the translates of $`a` by elements of
  $`W \subseteq H` lie in $`\operatorname{orbit}(H, a)`.
* {forward}`MulAction.orbit_eq_of_invariant`: $`\operatorname{orbit}(H, a) = s` from a function
  constant along the $`H`-orbit of $`a` whose fiber lies in $`s`, together with a witness set
  $`W \subseteq H` covering $`s`.
* {forward}`MulAction.orbit_eq_of_invariant_list`: specialization of
  {forward}`MulAction.orbit_eq_of_invariant` to an explicit witness list $`\mathit{ws}`, a
  {name}`List` of elements of $`G`.
* {forward}`MulAction.orbit_eq_of_eq_top`: a subgroup equal to $`\top` has the same orbits as the
  ambient group.
* {forward}`MulAction.orbit_submonoid_mono`, {forward}`MulAction.orbit_subgroup_mono`: orbits grow
  with the acting submonoid or subgroup.
* {forward}`MulAction.orbit_subgroupOf`: the orbit under {name}`Subgroup.subgroupOf` applied to $`H`
  and $`K` is the orbit under $`H \sqcap K`.
* {forward}`MulAction.orbit_subgroup_map`: the orbit under the image $`f(\Gamma)` of a subgroup is
  the orbit under $`\Gamma` acting through $`f`.
* {forward}`MulAction.minimalPeriod_conj_smul`: minimal periods of actions are invariant under
  simultaneous conjugation of the acting element and translation of the basepoint.
* {forward}`MulAction.orbit_iterateMulAct`: the orbit under {forward_lean}`IterateMulAct f` is the
  forward orbit of $`f`.
* {forward}`MulAction.mem_orbit_zpowers_iff`: membership in the orbit under {name}`Subgroup.zpowers`
  of $`g`.
-/

public section

namespace MulAction

/-- If {lean}`f` takes the constant value {lean}`f a` along the {lean}`M`-orbit of {lean}`a`, and
every point with $`f(x) = f(a)` lies in {lean}`s`, then {lean}`orbit M a ⊆ s`. -/
@[to_additive /-- If {lean}`f` takes the constant value {lean}`f a` along the additive
{lean}`M`-orbit of {lean}`a`, and every point with $`f(x) = f(a)` lies in {lean}`s`, then
$`\operatorname{orbit}(M, a) \subseteq s`. -/]
theorem orbit_subset_of_invariant {M α : Type*} {β : Sort*} [SMul M α] {a : α} {s : Set α}
    (f : α → β) (hf : ∀ m : M, f (m • a) = f a) (hs : ∀ x, f x = f a → x ∈ s) :
    orbit M a ⊆ s := by
  rintro _ ⟨m, rfl⟩
  exact hs _ (hf m)

/-- The translates $`(\cdot \cdot a) '' W` of {lean}`a` by elements of a subset $`W \subseteq H` lie
in {lean}`orbit H a`. -/
@[to_additive /-- The translates {lean}`(· +ᵥ a) '' W` of {lean}`a` by elements of a subset
$`W \subseteq H` lie in $`\operatorname{orbit}(H, a)`. -/]
theorem image_smul_subset_orbit {G α S : Type*} [SetLike S G] [SMul G α] {H : S} {a : α}
    {W : Set G} (hW : W ⊆ (H : Set G)) :
    (· • a) '' W ⊆ orbit H a := by
  rintro _ ⟨g, hg, rfl⟩
  exact mem_orbit_iff.mpr ⟨⟨g, hW hg⟩, rfl⟩

/-- The {lean}`H`-orbit of {lean}`a` equals {lean}`s` when a function {lean}`f` takes the constant
value {lean}`f a` along the orbit, every point with $`f(x) = f(a)` lies in {lean}`s`, and a witness
set $`W \subseteq H` reaches every point of {lean}`s` from {lean}`a`. -/
@[to_additive /-- The additive {lean}`H`-orbit of {lean}`a` equals {lean}`s` when a function
{lean}`f` takes the constant value {lean}`f a` along the orbit, every point with $`f(x) = f(a)` lies
in {lean}`s`, and a witness set $`W \subseteq H` reaches every point of {lean}`s` from {lean}`a`.
-/]
theorem orbit_eq_of_invariant {G α S : Type*} {β : Sort*} [SetLike S G] [SMul G α]
    {H : S} {a : α} {s : Set α} (f : α → β) (W : Set G)
    (hf : ∀ g ∈ H, f (g • a) = f a) (hs : ∀ x, f x = f a → x ∈ s)
    (hW : W ⊆ (H : Set G)) (hcov : s ⊆ (· • a) '' W) :
    orbit H a = s :=
  Set.Subset.antisymm
    (orbit_subset_of_invariant f (fun g : H ↦ hf g g.property) hs)
    (hcov.trans (image_smul_subset_orbit hW))

/-- The {lean}`H`-orbit of {lean}`a` equals {lean}`s` when a function {lean}`f` takes the constant
value {lean}`f a` along the orbit, every point with $`f(x) = f(a)` lies in {lean}`s`, and a list
{lean}`ws` of elements of {lean}`H` reaches every point of {lean}`s` from {lean}`a`. -/
@[to_additive /-- The additive {lean}`H`-orbit of {lean}`a` equals {lean}`s` when a function
{lean}`f` takes the constant value {lean}`f a` along the orbit, every point with $`f(x) = f(a)` lies
in {lean}`s`, and a list {lean}`ws` of elements of {lean}`H` reaches every point of {lean}`s` from
{lean}`a`. -/]
theorem orbit_eq_of_invariant_list {G α S : Type*} {β : Sort*} [SetLike S G] [SMul G α]
    {H : S} {a : α} {s : Set α} (f : α → β) (ws : List G)
    (hf : ∀ g ∈ H, f (g • a) = f a) (hs : ∀ x, f x = f a → x ∈ s)
    (hws : ∀ g ∈ ws, g ∈ H) (hcov : ∀ x ∈ s, x ∈ ws.map (· • a)) :
    orbit H a = s :=
  orbit_eq_of_invariant f {g | g ∈ ws} hf hs hws fun x hx ↦ by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (hcov x hx)
    exact ⟨g, hg, rfl⟩

/-- If a subgroup {lean}`H` equals $`\top`, its orbits coincide with those of the ambient group. -/
@[to_additive /-- If an additive subgroup {lean}`H` equals $`\top`, its orbits coincide with those
of the ambient group. -/]
theorem orbit_eq_of_eq_top {G α : Type*} [Group G] [MulAction G α] {H : Subgroup G}
    (hH : H = ⊤) (a : α) : orbit H a = orbit G a :=
  Set.Subset.antisymm (orbit_subgroup_subset H a) fun _ ⟨g, hg⟩ ↦
    ⟨⟨g, hH ▸ Subgroup.mem_top g⟩, hg⟩

/-- The orbit of a point under a submonoid lies in its orbit under any larger submonoid. -/
@[to_additive /-- The orbit of a point under an additive submonoid lies in its orbit under any
larger additive submonoid. -/]
theorem orbit_submonoid_mono {M α : Type*} [Monoid M] [MulAction M α] {S T : Submonoid M}
    (hST : S ≤ T) (a : α) : orbit S a ⊆ orbit T a := by
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨g, hST g.property⟩, rfl⟩

/-- The orbit of a point under a subgroup lies in its orbit under any larger subgroup. -/
@[to_additive /-- The orbit of a point under an additive subgroup lies in its orbit under any
larger additive subgroup. -/]
theorem orbit_subgroup_mono {G α : Type*} [Group G] [MulAction G α] {L H : Subgroup G}
    (hLH : L ≤ H) (a : α) : orbit L a ⊆ orbit H a :=
  orbit_submonoid_mono (S := L.toSubmonoid) (T := H.toSubmonoid) hLH a

/-- The orbit of a point under {lean}`H.subgroupOf K` is its orbit under $`H \sqcap K`. -/
@[to_additive /-- The orbit of a point under {lean}`H.addSubgroupOf K` is its orbit under
$`H \sqcap K`. -/]
theorem orbit_subgroupOf {G α : Type*} [Group G] [MulAction G α] (H K : Subgroup G) (a : α) :
    orbit (H.subgroupOf K) a = orbit (H ⊓ K : Subgroup G) a := by
  ext b
  rw [← orbitRel_apply, ← orbitRel_apply, orbitRel_subgroupOf]

/-- The orbit of a point under the image {lean}`Γ.map f` of a subgroup is its orbit under {lean}`Γ`
acting through {lean}`f`. -/
@[to_additive /-- The orbit of a point under the image {lean}`Γ.map f` of an additive subgroup is
its orbit under {lean}`Γ` acting through {lean}`f`. -/]
theorem orbit_subgroup_map {M N α : Type*} [Group M] [Group N] [MulAction N α] (f : M →* N)
    (Γ : Subgroup M) (a : α) : orbit (Γ.map f) a = Set.range fun γ : Γ ↦ f γ • a := by
  ext b
  constructor
  · rintro ⟨⟨_, γ, hγ, rfl⟩, rfl⟩
    exact ⟨⟨γ, hγ⟩, rfl⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨⟨f γ, γ, γ.property, rfl⟩, rfl⟩

/-- *Conjugation invariance of minimal period.* Conjugating an acting group element by {lean}`c`
and translating the point by {lean}`c` preserves the minimal period of the action. -/
theorem minimalPeriod_conj_smul {G α : Type*} [Group G] [MulAction G α] (g c : G) (x : α) :
    Function.minimalPeriod ((c * g * c⁻¹) • ·) (c • x) = Function.minimalPeriod (g • ·) x := by
  have hsc : Function.Semiconj (c • · : α → α) (g • ·) ((c * g * c⁻¹) • ·) :=
    TauCeti.smul_smul_eq_mul_mul_inv_smul_smul c g
  refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← (hsc.iterate_right n).eq]
  exact (MulAction.injective c).eq_iff

/-- The orbit of {lean}`x` under the $`\mathbb{N}`-action of {lean}`IterateMulAct f` is its forward
orbit. -/
@[to_additive (attr := simp) /-- The orbit of {lean}`x` under the $`\mathbb{N}`-action of
{lean}`IterateAddAct f` is its forward orbit. -/]
theorem orbit_iterateMulAct {α : Type*} (f : α → α) (x : α) :
    orbit (IterateMulAct f) x = Function.forwardOrbit f x := by
  ext y
  rw [Function.mem_forwardOrbit]
  constructor
  · rintro ⟨⟨n⟩, rfl⟩
    exact ⟨n, (IterateMulAct.mk_smul n x).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n⟩, IterateMulAct.mk_smul n x⟩

/-- The orbit of {lean}`x` under {lean}`Subgroup.zpowers g` consists of the points $`g^n \cdot x`,
$`n : \mathbb{Z}`. -/
@[to_additive /-- The orbit of {lean}`x` under {lean}`AddSubgroup.zmultiples g` consists of the
points $`n \cdot g + x`, $`n : \mathbb{Z}`. -/]
theorem mem_orbit_zpowers_iff {G α : Type*} [Group G] [MulAction G α] {g : G} {x y : α} :
    y ∈ orbit (Subgroup.zpowers g) x ↔ ∃ n : ℤ, g ^ n • x = y := by
  simp only [mem_orbit_iff, Subgroup.exists_zpowers, Subgroup.smul_def]

end MulAction
