/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Burnside
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.GroupTheory.QuotientGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Double cosets as orbits

For subgroups $`H` and $`K` of a group $`G`, a double coset is an orbit in two ways.

The double coset $`KsH` is the preimage in $`G` of the $`K`-orbit of the coset $`sH`
({forward}`TauCeti.preimage_orbit_eq_doubleCoset`), so the partition of $`G / H` into $`K`-orbits is
the partition of $`G` into $`K`-$`H` double cosets.

Globally, the diagonal action of $`G` on $`(G / H) \times (G / K)` has orbits in bijection with the
double cosets $`H \backslash G / K`: the orbit of $`(aH, bK)` is recorded by the double coset
$`H a^{-1} b K`, and every orbit meets the slice $`\{(H, gK) \mid g \in G\}`.

Combining that bijection with Burnside's lemma counts double cosets by a sum of fixed-point
numbers, which is the group-theoretic half of the statement that the permutation character of
$`G` on $`G / H` pairs with the permutation character on $`G / K` to $`\#(H \backslash G / K)`.

## Main definitions

* {forward}`TauCeti.doubleCosetEquivOrbitQuotient`: the bijection
  $`H \backslash G / K \simeq ((G / H) \times (G / K)) / G`.
* {forward}`TauCeti.doubleCosetQuotientEquivOrbitRelQuotient`: the class set
  $`\Gamma \backslash G / J` as the orbit space of $`J` acting on $`G / \Gamma`, by
  $`\Gamma g J \mapsto J \cdot g^{-1} \Gamma`.
* {forward}`TauCeti.orbitRelQuotientEquivOrbitRelQuotient`: the orbits of $`J` on $`G / \Gamma`
  correspond to the orbits of $`\Gamma` on $`G / J`, by
  $`J \cdot g\Gamma \mapsto \Gamma \cdot g^{-1}J`.
* {forward}`TauCeti.orbitOfCosetTranslate`: the $`\mathcal{G}`-orbit a class in
  $`\mathcal{H} / \mathcal{G}` translates a point into — the index map along which a coset sum is
  regrouped into an orbit sum.
* {forward}`Subgroup.orbitOfRightCoset`: for a subgroup $`\Gamma` and a point $`v`, the map
  $`\Gamma g \mapsto \Gamma (g \cdot v)` from right cosets of $`\Gamma` to $`\Gamma`-orbits induced
  by the orbit map of $`v`.

## Main statements

* {forward}`TauCeti.mem_doubleCoset_iff_mk_mem_orbit`: an element lies in $`KsH` exactly when its
  coset lies in the $`K`-orbit of $`sH`.
* {forward}`TauCeti.orbitRel_smul_iff_mem_doubleCoset_stabilizer`: the same for an arbitrary action
  — two translates of a point share a $`K`-orbit exactly when the translating elements share a
  $`K`-{name}`MulAction.stabilizer` double coset.
* {forward}`TauCeti.orbitOfCosetTranslate_eq_iff`: the fibres of that index map are the orbits of
  $`\operatorname{stabilizer}(\mathcal{H}, p)` on $`\mathcal{H} / \mathcal{G}` (with $`\mathcal{G}`
  viewed in $`\mathcal{H}` by {name}`Subgroup.subgroupOf`), so a fibre count is an orbit-stabiliser
  count.
* {forward}`TauCeti.card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_coset`: that count, carried
  out — the fibre size times the order of the stabiliser of the class inside
  $`\operatorname{stabilizer}(\mathcal{H}, p)` is the order of
  $`\operatorname{stabilizer}(\mathcal{H}, p)`.
* {forward}`TauCeti.orbitOfCosetTranslate_smul`: translating the point by $`u \in \mathcal{H}`
  translates the coset argument by $`u^{-1}`, so a sum over the cosets depends only on the
  $`\mathcal{H}`-orbit of the point.
* {forward}`TauCeti.card_fiber_orbitOfCosetTranslate_mul_cardStabilizerOnOrbit`: the multiplicity
  identity behind regrouping a sum over $`\mathcal{H} / \mathcal{G}` (with $`\mathcal{G}` viewed in
  $`\mathcal{H}` by {name}`Subgroup.subgroupOf`) into a sum over $`\mathcal{G}`-orbits — the fibre
  size times the stabiliser order on the orbit is $`|\operatorname{stabilizer}(\mathcal{H}, p)|`,
  with {forward}`TauCeti.card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_inv_smul` its form at
  a chosen representative. Stated multiplicatively, so it holds also when the stabilisers are
  infinite ({lean}`Nat.card = 0`).
* {forward}`TauCeti.card_fiber_orbitOfCosetTranslate_eq_relIndex`: the fibre size itself, as the
  relative index of the stabilisers of the translate $`h^{-1} \cdot p` in $`\mathcal{G}` and in
  $`\mathcal{H}`; this determines the fibre also when the stabilisers are infinite.
* {forward}`Subgroup.ncard_fiber_orbitOfRightCoset_eq_relIndex`: the fibre of
  {forward}`Subgroup.orbitOfRightCoset` over the orbit of $`x \in G \cdot v` has
  $`\operatorname{relIndex}(\Gamma, \operatorname{stabilizer}(G, x))` ({name}`Subgroup.relIndex`)
  elements, the right-coset counterpart of
  {forward}`TauCeti.card_fiber_orbitOfCosetTranslate_eq_relIndex` taken in $`G` itself.
* {forward}`TauCeti.preimage_orbit_eq_doubleCoset`: the double coset $`KsH` is the preimage of the
  $`K`-orbit of $`sH`.
* {forward}`TauCeti.card_doubleCosetQuotient_eq_card_orbitQuotient`: the two sides of that bijection
  have the same cardinality.
* {forward}`TauCeti.mem_orbit_iff_inv_mem_doubleCoset`: $`(yH, K)` lies in the orbit of $`(H, gK)`
  exactly when $`y^{-1} \in H g K`; {forward}`TauCeti.mk_mem_orbit_iff_inv_mul_mem_doubleCoset` is
  the same for a general pair $`(xH, yK)`, with $`x^{-1} y` in place of $`y^{-1}`, and
  {forward}`TauCeti.mk_one_mem_orbit_iff_mem_doubleCoset` specialises it to $`(H, yK)` and
  $`y \in H g K`.
* {forward}`TauCeti.doubleCoset_eq_iUnion_op_out_inv_smul`: the inverses
  $`\operatorname{out}(t)^{-1}` of representatives of the left cosets $`t` with
  $`\operatorname{out}(t)^{-1} \in H g K` represent the right cosets of $`H` in $`H g K`, without
  repetition by {name}`QuotientGroup.op_out_inv_smul_injective`.
* {forward}`TauCeti.sum_card_fixedBy_mul_card_fixedBy_eq_card_doubleCosetQuotient_mul_card_group`:
  Burnside's lemma read through that bijection,
  $`\sum_g |(G / H)^g| \cdot |(G / K)^g| = \#(H \backslash G / K) \cdot |G|`.

## Implementation notes

Mathlib's {name}`DoubleCoset.Quotient` applied to $`H`, as a {name}`Set` of $`G`, and to $`K` takes
the two subgroups as sets, and its representatives multiply as $`h \cdot a \cdot k`. The bijection
below is built from the slice map $`g \mapsto` the orbit of $`(H, gK)`, which is surjective because
$`a \cdot (H, a^{-1}bK) = (aH, bK)`, and injective because the pair $`(aH, bK)` determines
$`H a^{-1} b K`.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, Chapter 7.3.
-/

public section

open MulAction

namespace TauCeti

variable {G : Type*} [Group G]

section SingleCoset

/-- The double coset $`KsH` consists exactly of those {lean}`x` whose class in $`G / H` lies in the
{lean}`K`-orbit of the class of {lean}`s`. -/
@[simp]
theorem mem_doubleCoset_iff_mk_mem_orbit (s : G) (H K : Subgroup G) {x : G} :
    x ∈ DoubleCoset.doubleCoset s (K : Set G) (H : Set G) ↔
      ((x : G ⧸ H)) ∈ orbit K ((s : G ⧸ H)) := by
  rw [DoubleCoset.mem_doubleCoset, mem_orbit_iff]
  -- `K` acts on `G ⧸ H` through `Subgroup.subtype K` (`MulAction.mulLeftCosetsCompSubtypeVal`),
  -- so `Subgroup.smul_def` is what turns a `K`-translate back into a `G`-translate.
  constructor
  · rintro ⟨k, hk, h, hh, rfl⟩
    refine ⟨⟨k, hk⟩, ?_⟩
    rw [Subgroup.smul_def, Quotient.smul_coe,
      smul_eq_mul, QuotientGroup.eq]
    simpa [mul_assoc] using hh
  · rintro ⟨k, hkx⟩
    rw [Subgroup.smul_def, Quotient.smul_coe,
      smul_eq_mul, QuotientGroup.eq] at hkx
    exact ⟨k, k.property, ((k : G) * s)⁻¹ * x, hkx, (mul_inv_cancel_left _ _).symm⟩

/-- The double coset $`KsH` is the preimage, under $`G \to G / H`, of the {lean}`K`-orbit of the
coset $`sH`. So the partition of {lean}`G` into {lean}`K`-{lean}`H` double cosets is the partition
of $`G / H` into {lean}`K`-orbits. -/
theorem preimage_orbit_eq_doubleCoset (s : G) (H K : Subgroup G) :
    QuotientGroup.mk ⁻¹' (orbit K ((s : G ⧸ H)))
      = DoubleCoset.doubleCoset s (K : Set G) (H : Set G) :=
  Set.ext fun _ => (mem_doubleCoset_iff_mk_mem_orbit s H K).symm

end SingleCoset

section Orbits

variable (H K : Subgroup G)

/-- The orbit of the pair of cosets $`(H, gK)` under the diagonal action of {lean}`G` on
$`(G / H) \times (G / K)`. Every orbit is of this form, and {forward}`doubleCosetOrbit_eq_iff` says
that the double coset $`HgK` is a complete invariant of it. -/
def doubleCosetOrbit (g : G) : orbitRel.Quotient G ((G ⧸ H) × (G ⧸ K)) :=
  Quotient.mk'' (((1 : G) : G ⧸ H), ((g : G) : G ⧸ K))

variable {H K}

/-- Two points of the slice $`\{(H, gK) \mid g \in G\}` lie in the same orbit exactly when their
labels lie in the same double coset. -/
@[simp]
theorem doubleCosetOrbit_eq_iff {a b : G} :
    doubleCosetOrbit H K a = doubleCosetOrbit H K b ↔
      DoubleCoset.mk H K a = DoubleCoset.mk H K b := by
  rw [doubleCosetOrbit, doubleCosetOrbit, Quotient.eq'', eq_comm, DoubleCoset.eq]
  constructor
  · rintro ⟨g, hg⟩
    rw [Prod.ext_iff] at hg
    obtain ⟨hg₁, hg₂⟩ := hg
    have hgH : g ∈ H := by simpa using H.inv_mem (QuotientGroup.eq.mp hg₁)
    refine ⟨g, hgH, (g * b)⁻¹ * a, QuotientGroup.eq.mp hg₂, ?_⟩
    simp [mul_assoc]
  · rintro ⟨h, hh, k, hk, rfl⟩
    refine ⟨h, ?_⟩
    rw [Prod.ext_iff]
    exact ⟨QuotientGroup.eq.mpr (by simpa using H.inv_mem hh),
      QuotientGroup.eq.mpr (by simpa [mul_assoc] using hk)⟩

/-- $`(yH, K)` lies in the orbit of $`(H, gK)` exactly when $`y^{-1} \in H g K`. -/
theorem mem_orbit_iff_inv_mem_doubleCoset (g y : G) :
    ((y : G ⧸ H), ((1 : G) : G ⧸ K)) ∈ orbit G (((1 : G) : G ⧸ H), (g : G ⧸ K)) ↔
      y⁻¹ ∈ DoubleCoset.doubleCoset g (H : Set G) K := by
  simp only [mem_orbit_iff, Prod.smul_mk, Quotient.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq,
    QuotientGroup.eq, DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨k, hky, hkg⟩
    refine ⟨(k⁻¹ * y)⁻¹, inv_mem hky, (k * g)⁻¹, ?_, by group⟩
    simpa using hkg
  · rintro ⟨a, ha, b, hb, hy⟩
    refine ⟨b⁻¹ * g⁻¹, ?_, ?_⟩
    · rw [← inv_inv y, hy]
      simpa [mul_assoc] using inv_mem ha
    · simpa [mul_assoc] using hb

/-- $`(xH, yK)` lies in the orbit of $`(H, gK)` exactly when $`x^{-1} y \in H g K`. -/
theorem mk_mem_orbit_iff_inv_mul_mem_doubleCoset (g x y : G) :
    ((x : G ⧸ H), (y : G ⧸ K)) ∈ orbit G (((1 : G) : G ⧸ H), (g : G ⧸ K)) ↔
      x⁻¹ * y ∈ DoubleCoset.doubleCoset g (H : Set G) K := by
  have hxy : ((x : G ⧸ H), (y : G ⧸ K)) = y • (((y⁻¹ * x : G) : G ⧸ H), ((1 : G) : G ⧸ K)) := by
    simp [Prod.smul_mk, Quotient.smul_mk, smul_eq_mul]
  rw [hxy, ← orbit_eq_iff, orbit_smul, orbit_eq_iff, mem_orbit_iff_inv_mem_doubleCoset,
    mul_inv_rev, inv_inv]

/-- $`(H, yK)` lies in the orbit of $`(H, gK)` exactly when $`y \in H g K`. -/
theorem mk_one_mem_orbit_iff_mem_doubleCoset (g y : G) :
    (((1 : G) : G ⧸ H), (y : G ⧸ K)) ∈ orbit G (((1 : G) : G ⧸ H), (g : G ⧸ K)) ↔
      y ∈ DoubleCoset.doubleCoset g (H : Set G) K := by
  rw [mk_mem_orbit_iff_inv_mul_mem_doubleCoset, inv_one, one_mul]

variable (H K)

/-- *Double cosets are orbits.* The double cosets $`H \backslash G / K` are in bijection with the
orbits of {lean}`G` acting diagonally on $`(G / H) \times (G / K)`, the double coset of $`g`
corresponding to the orbit of $`(H, gK)`. -/
noncomputable def doubleCosetEquivOrbitQuotient :
    DoubleCoset.Quotient (H : Set G) K ≃ orbitRel.Quotient G ((G ⧸ H) × (G ⧸ K)) :=
  Equiv.ofBijective
    (Quotient.lift (doubleCosetOrbit H K)
      fun _ _ hab => doubleCosetOrbit_eq_iff.mpr (Quotient.sound hab))
    ⟨by
      refine fun x y => Quotient.inductionOn₂ x y fun a b hab => ?_
      exact doubleCosetOrbit_eq_iff.mp hab, by
      refine fun x => Quotient.inductionOn x fun p => ?_
      obtain ⟨x, y⟩ := p
      refine QuotientGroup.induction_on x fun a => QuotientGroup.induction_on y fun b => ?_
      refine ⟨DoubleCoset.mk H K (a⁻¹ * b), Quotient.sound ⟨a⁻¹, ?_⟩⟩
      rw [Prod.ext_iff]
      exact ⟨by simp, by simp⟩⟩

@[simp]
theorem doubleCosetEquivOrbitQuotient_apply_mk (g : G) :
    doubleCosetEquivOrbitQuotient H K (DoubleCoset.mk H K g) = doubleCosetOrbit H K g :=
  -- The parentheses keep this out of `@[defeq]` inference: the proof is `rfl`, but the two sides
  -- are only definitionally equal after unfolding the (unexposed) definitions above.
  (rfl)

/-- The number of double cosets $`H \backslash G / K` is the number of orbits of {lean}`G` on
$`(G / H) \times (G / K)`. -/
theorem card_doubleCosetQuotient_eq_card_orbitQuotient :
    Nat.card (DoubleCoset.Quotient (H : Set G) K) =
      Nat.card (orbitRel.Quotient G ((G ⧸ H) × (G ⧸ K))) :=
  Nat.card_congr (doubleCosetEquivOrbitQuotient H K)


section ClassSet

variable (Γ J : Subgroup G)

/-- Two cosets $`g^{-1} \Gamma` and $`h^{-1} \Gamma` lie in one {lean}`J`-orbit exactly when
{lean}`g` and {lean}`h` lie in one double coset $`\Gamma g J`. -/
theorem orbitRel_mk_inv_eq_iff_doubleCoset_mk_eq {g h : G} :
    (Quotient.mk'' ((g⁻¹ : G) : G ⧸ Γ) : orbitRel.Quotient J (G ⧸ Γ)) =
        Quotient.mk'' ((h⁻¹ : G) : G ⧸ Γ) ↔
      DoubleCoset.mk Γ J g = DoubleCoset.mk Γ J h := by
  rw [Quotient.eq'', orbitRel_apply, ← mem_doubleCoset_iff_mk_mem_orbit,
    DoubleCoset.mem_doubleCoset, DoubleCoset.eq]
  constructor
  · rintro ⟨u, hu, γ, hγ, h'⟩
    exact ⟨γ, hγ, u, hu, by rw [← inv_inv g, h']; group⟩
  · rintro ⟨γ, hγ, u, hu, h'⟩
    exact ⟨u, hu, γ, hγ, by rw [h']; group⟩

/-- *The class set as an orbit space.* The double coset space $`\Gamma \backslash G / J` is the
orbit space of {lean}`J` acting on the left cosets $`G / \Gamma`, by
$`\Gamma g J \mapsto J \cdot g^{-1} \Gamma`.
-/
noncomputable def doubleCosetQuotientEquivOrbitRelQuotient :
    DoubleCoset.Quotient (Γ : Set G) J ≃ orbitRel.Quotient J (G ⧸ Γ) :=
  Equiv.ofBijective
    (Quotient.lift (fun g ↦ Quotient.mk'' ((g⁻¹ : G) : G ⧸ Γ)) fun _ _ h ↦
      (orbitRel_mk_inv_eq_iff_doubleCoset_mk_eq Γ J).mpr (Quotient.sound h))
    ⟨fun p q ↦ by
      induction p using Quotient.inductionOn with | h g => ?_
      induction q using Quotient.inductionOn with | h h => ?_
      exact (orbitRel_mk_inv_eq_iff_doubleCoset_mk_eq Γ J).mp,
    fun p ↦ by
      induction p using Quotient.inductionOn with | h x => ?_
      induction x using QuotientGroup.induction_on with | H g => ?_
      exact ⟨DoubleCoset.mk Γ J g⁻¹, by simp [DoubleCoset.mk]⟩⟩

@[simp]
theorem doubleCosetQuotientEquivOrbitRelQuotient_mk (g : G) :
    doubleCosetQuotientEquivOrbitRelQuotient Γ J (DoubleCoset.mk Γ J g) =
      Quotient.mk'' ((g⁻¹ : G) : G ⧸ Γ) :=
  (rfl)

@[simp]
theorem doubleCosetQuotientEquivOrbitRelQuotient_symm_mk (g : G) :
    (doubleCosetQuotientEquivOrbitRelQuotient Γ J).symm (Quotient.mk'' (g : G ⧸ Γ)) =
      DoubleCoset.mk Γ J g⁻¹ := by
  rw [Equiv.symm_apply_eq, doubleCosetQuotientEquivOrbitRelQuotient_mk, inv_inv]

/-- *Exchanging the acting subgroup and the subgroup divided out.* The orbits of {lean}`J` on the
cosets $`G / \Gamma` correspond to the orbits of {lean}`Γ` on the cosets $`G / J`, the orbit of
$`g\Gamma` going to the orbit of $`g^{-1}J`: both orbit spaces are double coset spaces,
$`\Gamma \backslash G / J` and $`J \backslash G / \Gamma`, which inversion exchanges
({name}`DoubleCoset.quotientInvEquiv`). -/
noncomputable def orbitRelQuotientEquivOrbitRelQuotient :
    orbitRel.Quotient J (G ⧸ Γ) ≃ orbitRel.Quotient Γ (G ⧸ J) :=
  (doubleCosetQuotientEquivOrbitRelQuotient Γ J).symm.trans
    ((DoubleCoset.quotientInvEquiv Γ J).trans (doubleCosetQuotientEquivOrbitRelQuotient J Γ))

/-- The orbit of $`g\Gamma` under {lean}`J` goes to the orbit of $`g^{-1}J` under {lean}`Γ`. -/
@[simp]
theorem orbitRelQuotientEquivOrbitRelQuotient_mk (g : G) :
    orbitRelQuotientEquivOrbitRelQuotient Γ J (Quotient.mk'' (g : G ⧸ Γ)) =
      Quotient.mk'' ((g⁻¹ : G) : G ⧸ J) := by
  simp [orbitRelQuotientEquivOrbitRelQuotient]

end ClassSet

section RightCosets

open scoped Pointwise

variable {H K}

/-- If {lean}`S` is the set of left cosets $`t` with $`\operatorname{out}(t)^{-1} \in H g K`, the
inverses $`\operatorname{out}(t)^{-1}` represent the right cosets of {lean}`H` in $`H g K`. -/
theorem doubleCoset_eq_iUnion_op_out_inv_smul (g : G) {S : Set (G ⧸ H)}
    (hS : ∀ t : G ⧸ H, t ∈ S ↔ (t.out⁻¹ : G) ∈ DoubleCoset.doubleCoset g (H : Set G) K) :
    DoubleCoset.doubleCoset g (H : Set G) K =
      ⋃ t : S, MulOpposite.op (((t : G ⧸ H).out)⁻¹ : G) • (H : Set G) := by
  ext x
  simp only [Set.mem_iUnion, mem_rightCoset_iff, inv_inv, SetLike.mem_coe]
  constructor
  · intro hx
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul H x⁻¹
    refine ⟨⟨((x⁻¹ : G) : G ⧸ H), (hS _).2 ?_⟩, ?_⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.mem_doubleCoset.1 hx
      refine DoubleCoset.mem_doubleCoset.2
        ⟨(u : G)⁻¹ * a, mul_mem (inv_mem u.property) ha, b, hb, ?_⟩
      rw [hu, hab]
      group
    · simp only [hu, mul_inv_cancel_left]
      exact u.property
  · rintro ⟨⟨t, ht⟩, hxt⟩
    obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.mem_doubleCoset.1 ((hS t).1 ht)
    refine DoubleCoset.mem_doubleCoset.2 ⟨x * t.out * a, mul_mem hxt ha, b, hb, ?_⟩
    have hx : x = x * t.out * (t.out)⁻¹ := by group
    rw [hab] at hx
    simpa [mul_assoc] using hx

end RightCosets

section GeneralAction

variable {α : Type*} [MulAction G α]

/-- *Two translates of a point lie in one {lean}`K`-orbit exactly when the translating elements lie
in one double coset.* For $`K \le G` acting on {lean}`α` and a point {lean}`p`, the {lean}`K`-orbits
inside the {lean}`G`-orbit of {lean}`p` are indexed by the {lean}`K`-{lean}`stabilizer G p` double
cosets.

This is the companion of {name}`mem_doubleCoset_iff_mk_mem_orbit` for an arbitrary action rather
than the action on $`G / H`: taking $`H = \operatorname{stabilizer}(G, p)` there and transporting
along {name}`MulAction.orbitEquivQuotientStabilizer` gives the same statement. -/
theorem orbitRel_smul_iff_mem_doubleCoset_stabilizer (K : Subgroup G) (p : α) (x y : G) :
    orbitRel K α (x • p) (y • p) ↔
      x ∈ DoubleCoset.doubleCoset y (K : Set G) (stabilizer G p : Set G) := by
  rw [orbitRel_apply, mem_orbit_iff, DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(k : G), k.property, y⁻¹ * ((k : G)⁻¹ * x), ?_, by simp [mul_assoc]⟩
    rw [SetLike.mem_coe, mem_stabilizer_iff, mul_smul, mul_smul, ← hk, Subgroup.smul_def,
      inv_smul_smul, inv_smul_smul]
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [Subgroup.smul_def, mul_smul, mul_smul, mem_stabilizer_iff.mp (SetLike.mem_coe.mp hb)]

/-- *The {lean}`𝒢`-orbit that a coset translates a point into.* For
$`\mathcal{G} \le \mathcal{H} \le G` acting on {lean}`α` and a point {lean}`p`, a class in
{lean}`ℋ ⧸ 𝒢.subgroupOf ℋ` determines the {lean}`𝒢`-orbit of $`h^{-1} \cdot p`, independently of the
representative $`h`.

Well-definedness is the content: another representative is $`h \cdot g` with $`g \in \mathcal{G}`,
and $`(h \cdot g)^{-1} \cdot p = g^{-1} \cdot (h^{-1} \cdot p)` lies in the same {lean}`𝒢`-orbit.
This is the index map along which a sum over the coset space {lean}`ℋ ⧸ 𝒢.subgroupOf ℋ` is regrouped
into a sum over {lean}`𝒢`-orbits, with {name}`orbitRel_smul_iff_mem_doubleCoset_stabilizer`
identifying its fibres as double cosets. -/
noncomputable def orbitOfCosetTranslate {𝒢 ℋ : Subgroup G} (p : α) (q : ℋ ⧸ 𝒢.subgroupOf ℋ) :
    orbitRel.Quotient 𝒢 α :=
  Quotient.liftOn' q (fun h ↦ Quotient.mk'' ((h : G)⁻¹ • p))
    fun a b hab ↦ by
      refine Quotient.sound' ?_
      rw [orbitRel_apply, mem_orbit_iff]
      exact ⟨⟨(a : G)⁻¹ * (b : G),
        (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab))⟩, by
        simp [Subgroup.smul_def, mul_smul]⟩

/-- Evaluating {name}`orbitOfCosetTranslate` on the class of {lean}`h` gives the orbit of
$`h^{-1} \cdot p`. -/
-- The two sides are the same term after `Quotient.liftOn'` reduces on a representative. The
-- definition is deliberately not `@[expose]`d, so the parentheses in `(rfl)` keep the
-- definitional step inside this module and leave this lemma as the whole interface for importers.
@[simp]
theorem orbitOfCosetTranslate_mk {𝒢 ℋ : Subgroup G} (p : α) (h : ℋ) :
    orbitOfCosetTranslate (𝒢 := 𝒢) p (⟦h⟧ : ℋ ⧸ 𝒢.subgroupOf ℋ) = Quotient.mk'' ((h : G)⁻¹ • p) :=
  (rfl)

/-- Translating the base point by $`u \in \mathcal{H}` translates the coset argument of
{name}`orbitOfCosetTranslate` by $`u^{-1}`. -/
theorem orbitOfCosetTranslate_smul {𝒢 ℋ : Subgroup G} (u : ℋ) (p : α)
    (c : ℋ ⧸ 𝒢.subgroupOf ℋ) :
    orbitOfCosetTranslate (𝒢 := 𝒢) (u • p) c = orbitOfCosetTranslate p (u⁻¹ • c) := by
  induction c using QuotientGroup.induction_on with
  | H k =>
    rw [MulAction.Quotient.smul_mk, orbitOfCosetTranslate_mk, orbitOfCosetTranslate_mk]
    simp [Subgroup.smul_def, mul_smul]

/-- *The fibres of {name}`orbitOfCosetTranslate` are the {lean}`stabilizer ℋ p`-orbits.* Two classes
have the same image exactly when they lie in one orbit of the stabilizer of {lean}`p`, acting on the
coset space by left translation.

This is the fibre description the definition exists for: it turns a fibre of that index map into
an orbit, so that a fibre count becomes an orbit-stabiliser count via
{name}`MulAction.index_stabilizer`.

{lean}`hle : 𝒢 ≤ ℋ` is what puts the translating element back inside {lean}`ℋ`: the witness
{name}`orbitRel_smul_iff_mem_doubleCoset_stabilizer` produces lies in {lean}`𝒢`, and the stabilising
factor is an element of {lean}`ℋ` only once {lean}`𝒢` is. -/
theorem orbitOfCosetTranslate_eq_iff {𝒢 ℋ : Subgroup G} (hle : 𝒢 ≤ ℋ) (p : α)
    (q r : ℋ ⧸ 𝒢.subgroupOf ℋ) :
    orbitOfCosetTranslate p q = orbitOfCosetTranslate (𝒢 := 𝒢) p r ↔
      q ∈ MulAction.orbit (stabilizer ℋ p) r := by
  induction q using QuotientGroup.induction_on with
  | H a =>
    induction r using QuotientGroup.induction_on with
    | H b =>
      rw [orbitOfCosetTranslate_mk, orbitOfCosetTranslate_mk, Quotient.eq'',
        orbitRel_smul_iff_mem_doubleCoset_stabilizer, DoubleCoset.mem_doubleCoset, mem_orbit_iff]
      constructor
      · rintro ⟨x, hx, y, hy, hr⟩
        -- `y` lies in `ℋ`: solving `hr` gives `y = b * x⁻¹ * a⁻¹`, and `𝒢 ≤ ℋ` puts `x` there
        have hyH : y ∈ ℋ := by
          have hy2 : y = (b : G) * x⁻¹ * (a : G)⁻¹ := by rw [hr]; simp [mul_assoc]
          exact hy2 ▸ mul_mem (mul_mem b.property (inv_mem (hle (SetLike.mem_coe.1 hx))))
              (inv_mem a.property)
        have ha : (a : G) = y⁻¹ * (b : G) * x⁻¹ := by
          rw [← inv_inv (a : G), hr]; simp [mul_assoc]
        refine ⟨⟨(⟨y, hyH⟩ : ℋ)⁻¹, inv_mem ((Subgroup.mem_subgroupOf (H := stabilizer G p)).2
          (SetLike.mem_coe.1 hy))⟩, ?_⟩
        -- the action is left translation (the idiom at `mem_doubleCoset_iff_mk_mem_orbit`), so
        -- the goal is a coset equality, with witness `x⁻¹`
        rw [Subgroup.smul_def, Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq,
          Subgroup.mem_subgroupOf]
        have hval : ((((⟨y, hyH⟩ : ℋ)⁻¹ * b)⁻¹ * a : ℋ) : G) = x⁻¹ := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inv, ha]
          simp [mul_assoc]
        exact hval ▸ SetLike.mem_coe.1 (inv_mem hx)
      · rintro ⟨s, hs⟩
        rw [Subgroup.smul_def, Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq,
          Subgroup.mem_subgroupOf] at hs
        refine ⟨(((((s : ℋ) * b)⁻¹ * a : ℋ)⁻¹ : ℋ) : G), SetLike.mem_coe.2 (inv_mem hs),
          ((s : ℋ) : G)⁻¹,
          SetLike.mem_coe.2 (inv_mem ((Subgroup.mem_subgroupOf (H
              := stabilizer G p)).1 s.property)), ?_⟩
        rw [Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul]
        simp [mul_assoc]

/-- The fibre of {name}`orbitOfCosetTranslate` through {lean}`q` is the {lean}`stabilizer ℋ p`-orbit
of {lean}`q`, so it has as many elements as that orbit. -/
private theorem card_fiber_orbitOfCosetTranslate_eq_ncard_orbit {𝒢 ℋ : Subgroup G}
    (hle : 𝒢 ≤ ℋ) (p : α) (q : ℋ ⧸ 𝒢.subgroupOf ℋ) :
    Nat.card {r : ℋ ⧸ 𝒢.subgroupOf ℋ // orbitOfCosetTranslate p r =
        orbitOfCosetTranslate (𝒢 := 𝒢) p q} = (orbit (stabilizer ℋ p) q).ncard := by
  have hset : {r : ℋ ⧸ 𝒢.subgroupOf ℋ | orbitOfCosetTranslate p r =
      orbitOfCosetTranslate (𝒢 := 𝒢) p q} = orbit (stabilizer ℋ p) q :=
    Set.ext fun r => orbitOfCosetTranslate_eq_iff hle p r _
  -- `Set.coe_ofPred` is the subtype/`Set.Elem` step; spelling it out keeps the proof off the
  -- unstated defeq, which has already been renamed once upstream (`Set.coe_setOf`)
  rw [← hset, ← Nat.card_coe_set_eq, Set.coe_ofPred]

/-- *The fibre size as an index.* The number of coset classes that translate {lean}`p` into the same
orbit as {lean}`q` does is the index of the stabiliser of {lean}`q` inside {lean}`stabilizer ℋ p`.

{lean}`q` ranges over arbitrary classes, and no finiteness is assumed: unlike the multiplicative
form {forward}`card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_coset` below, this determines
the fibre size even when the stabilisers are infinite. For a chosen representative, see
{forward}`card_fiber_orbitOfCosetTranslate_eq_relIndex`. -/
theorem card_fiber_orbitOfCosetTranslate_eq_index_stabilizer {𝒢 ℋ : Subgroup G}
    (hle : 𝒢 ≤ ℋ) (p : α) (q : ℋ ⧸ 𝒢.subgroupOf ℋ) :
    Nat.card {r : ℋ ⧸ 𝒢.subgroupOf ℋ // orbitOfCosetTranslate p r =
        orbitOfCosetTranslate (𝒢 := 𝒢) p q} = (stabilizer (stabilizer ℋ p) q).index := by
  rw [card_fiber_orbitOfCosetTranslate_eq_ncard_orbit hle, index_stabilizer]

/-- *Orbit-stabiliser for the fibres of {name}`orbitOfCosetTranslate`.* The number of coset classes
that translate {lean}`p` into the same orbit as {lean}`q` does, times the order of the stabiliser of
{lean}`q` inside {lean}`stabilizer ℋ p`, is the order of {lean}`stabilizer ℋ p`.

{lean}`q` ranges over arbitrary classes rather than classes of a chosen representative, so a
consumer already holding a class can apply this directly, with no {name}`QuotientGroup.induction_on`
step and no representative to discharge afterwards. Use
{forward}`TauCeti.card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_inv_smul` below when a
representative is what is in hand instead.

Carries no finiteness hypothesis, and holds verbatim in the infinite case under {name}`Nat.card`'s
convention that an infinite type has cardinality $`0` — so it may be used without first
establishing that any of the three groups is finite. -/
theorem card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_coset {𝒢 ℋ : Subgroup G}
    (hle : 𝒢 ≤ ℋ) (p : α) (q : ℋ ⧸ 𝒢.subgroupOf ℋ) :
    Nat.card {r : ℋ ⧸ 𝒢.subgroupOf ℋ // orbitOfCosetTranslate p r =
        orbitOfCosetTranslate (𝒢 := 𝒢) p q} *
      Nat.card (stabilizer (↥(stabilizer ℋ p)) q) = Nat.card (stabilizer ℋ p) := by
  rw [card_fiber_orbitOfCosetTranslate_eq_ncard_orbit hle, ← MulAction.index_stabilizer,
    Subgroup.index_mul_card]

/-- *The multiplicity identity at a chosen representative.* For $`h : \mathcal{H}`, the number of
coset classes translating {lean}`p` into the same orbit as the class of {lean}`h` does, times the
order of the stabiliser of the translate $`h^{-1} \cdot p` *inside {lean}`𝒢`*, is the order of the
stabiliser of {lean}`p` *inside {lean}`ℋ`*.

The orbit-indexed form, which is what a consumer summing over orbits wants, is
{forward}`card_fiber_orbitOfCosetTranslate_mul_cardStabilizerOnOrbit` below.

This is the form to reach for when a representative $`h : \mathcal{H}` is what is in hand rather
than a class, and when the stabiliser weight is wanted in {lean}`𝒢` itself rather than in
{lean}`𝒢.subgroupOf ℋ` — the shape a coset-indexed sum over {lean}`𝒢`-stabilisers needs. For an
arbitrary class, and for the weight in {lean}`𝒢.subgroupOf ℋ`, use
{name}`card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_coset` above. -/
theorem card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_inv_smul {𝒢 ℋ : Subgroup G}
    (hle : 𝒢 ≤ ℋ) (p : α) (h : ℋ) :
    Nat.card {r : ℋ ⧸ 𝒢.subgroupOf ℋ // orbitOfCosetTranslate p r =
        orbitOfCosetTranslate (𝒢 := 𝒢) p ((h : ℋ ⧸ 𝒢.subgroupOf ℋ))} *
      Nat.card (stabilizer 𝒢 ((h : ℋ)⁻¹ • p)) = Nat.card (stabilizer ℋ p) := by
  rw [← card_stabilizer_subgroupOf hle, ← card_stabilizer_coset_eq_card_stabilizer_inv_smul,
    card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_coset hle]

open scoped Pointwise in
/-- *The fibre size as a relative index.* The representative specialisation of
{name}`card_fiber_orbitOfCosetTranslate_eq_index_stabilizer`: for $`h : \mathcal{H}`, the number of
coset classes translating {lean}`p` into the same {lean}`𝒢`-orbit as the class of {lean}`h` is the
relative index of {lean}`𝒢` in the stabiliser of the translate $`h^{-1} \cdot p` in {lean}`ℋ`, that
is,
$`[\operatorname{stabilizer}(\mathcal{H}, h^{-1} \cdot p) : \operatorname{stabilizer}(\mathcal{G}, h^{-1} \cdot p)]`.

The multiplicative identity {name}`card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_inv_smul`
degenerates to $`0 = 0` when the stabilisers are infinite; this form determines the fibre size in
every case, for instance for the infinite cyclic stabilisers of cusps of Fuchsian groups. -/
theorem card_fiber_orbitOfCosetTranslate_eq_relIndex {𝒢 ℋ : Subgroup G}
    (hle : 𝒢 ≤ ℋ) (p : α) (h : ℋ) :
    Nat.card {r : ℋ ⧸ 𝒢.subgroupOf ℋ // orbitOfCosetTranslate p r =
        orbitOfCosetTranslate (𝒢 := 𝒢) p ((h : ℋ ⧸ 𝒢.subgroupOf ℋ))} =
      (𝒢.subgroupOf ℋ).relIndex (stabilizer ℋ (h⁻¹ • p)) := by
  -- orbit-stabiliser, then conjugate the stabiliser `h (𝒢 ∩ ℋ) h⁻¹` of the class back by `h⁻¹`
  calc _ = (stabilizer (stabilizer ℋ p) ((h : ℋ ⧸ 𝒢.subgroupOf ℋ))).index :=
        card_fiber_orbitOfCosetTranslate_eq_index_stabilizer hle p _
    _ = (MulAut.conj h • 𝒢.subgroupOf ℋ).relIndex (stabilizer ℋ p) := by
        rw [← stabilizer_quotientGroup_mk, Subgroup.relIndex, stabilizer_subgroupOf]
    _ = _ := by
        rw [← Subgroup.relIndex_pointwise_smul (MulAut.conj h)⁻¹, inv_smul_smul]
        congr 1
        ext x
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, mem_stabilizer_iff,
          mem_stabilizer_iff, MulAut.smul_def, MulAut.conj_apply, mul_smul, mul_smul,
          smul_eq_iff_eq_inv_smul]

/-- *The orbit-indexed form*, which is the one a consumer wants: the weight is
{name}`TauCeti.cardStabilizerOnOrbit`, a function of the orbit rather than of a representative.

A sum over {lean}`MulAction.orbitRel.Quotient 𝒢 α` weights each orbit once, and in a sum such as
$`\Sigma_P (1/e_P)` the weight $`e_P` is read off the orbit, so a use site holding a class {lean}`q`
can apply this directly instead of doing {name}`QuotientGroup.induction_on` and rewriting the order
into orbit form by hand. -/
theorem card_fiber_orbitOfCosetTranslate_mul_cardStabilizerOnOrbit {𝒢 ℋ : Subgroup G}
    (hle : 𝒢 ≤ ℋ) (p : α) (q : ℋ ⧸ 𝒢.subgroupOf ℋ) :
    Nat.card {r : ℋ ⧸ 𝒢.subgroupOf ℋ // orbitOfCosetTranslate p r =
        orbitOfCosetTranslate (𝒢 := 𝒢) p q} *
      cardStabilizerOnOrbit (orbitOfCosetTranslate (𝒢 := 𝒢) p q) = Nat.card (stabilizer ℋ p) := by
  induction q using QuotientGroup.induction_on with
  | H h =>
    -- the weight at the class of `h` is the order in `𝒢` at `h⁻¹ • p`; `simp` rather than `rw`
    -- because `QuotientGroup.induction_on` supplies the class as `↑h`, which does not
    -- syntactically match the `⟦h⟧` of `orbitOfCosetTranslate_mk`
    have hw : cardStabilizerOnOrbit (orbitOfCosetTranslate (𝒢 := 𝒢) p
        ((h : ℋ ⧸ 𝒢.subgroupOf ℋ))) = Nat.card (stabilizer 𝒢 ((h : ℋ)⁻¹ • p)) := by
      simp [Subgroup.smul_def]
    rw [hw]
    exact card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_inv_smul hle p h

end GeneralAction

end Orbits

/-- *Double cosets are counted by fixed cosets.* For a finite group {lean}`G` and subgroups
{lean}`H` and {lean}`K`, the sum over $`g : G` of the number of cosets of {lean}`H` fixed by $`g`
times the number of cosets of {lean}`K` fixed by $`g` is the number of double cosets
$`H \backslash G / K`, times the order of {lean}`G`. -/
theorem sum_card_fixedBy_mul_card_fixedBy_eq_card_doubleCosetQuotient_mul_card_group
    [Fintype G] (H K : Subgroup G) :
    ∑ g : G, Nat.card (fixedBy (G ⧸ H) g) * Nat.card (fixedBy (G ⧸ K) g) =
      Nat.card (DoubleCoset.Quotient (H : Set G) K) * Nat.card G := by
  have : Finite G := Finite.of_fintype G
  rw [card_doubleCosetQuotient_eq_card_orbitQuotient]
  exact sum_card_fixedBy_mul_card_fixedBy_eq_card_orbits_mul_card_group (G ⧸ H) (G ⧸ K)

end TauCeti

namespace Subgroup

open QuotientGroup

variable {G α : Type*} [Group G] [MulAction G α]

/-- The map $`\Gamma g \mapsto \Gamma (g \cdot v)` from right cosets of {lean}`Γ` to
{lean}`Γ`-orbits induced by the orbit map of {lean}`v`. -/
def orbitOfRightCoset (Γ : Subgroup G) (v : α) :
    Quotient (rightRel Γ) → orbitRel.Quotient Γ α :=
  Quotient.lift (fun g ↦ Quotient.mk (orbitRel Γ α) (g • v)) fun a b hab ↦ by
    refine Quotient.sound (orbitRel_apply.mpr ⟨⟨a * b⁻¹, ?_⟩, ?_⟩)
    · simpa using inv_mem (rightRel_apply.mp hab)
    · simp [Subgroup.smul_def, mul_smul]

variable {Γ : Subgroup G} {v : α}

/-- {name}`Subgroup.orbitOfRightCoset` sends the coset of {lean}`g` to the orbit of $`g \cdot v`. -/
@[simp]
theorem orbitOfRightCoset_mk (g : G) :
    Γ.orbitOfRightCoset v (Quotient.mk (rightRel Γ) g) = Quotient.mk (orbitRel Γ α) (g • v) :=
  (rfl)

/-- *The fibre of {name}`Subgroup.orbitOfRightCoset` over the orbit of $`x = g \cdot v`* has
$`[\operatorname{stabilizer}(G, x) : \Gamma \sqcap \operatorname{stabilizer}(G, x)]` elements: the
coset of $`h \cdot g` for $`h` in the stabilizer of {lean}`x` runs through the fibre, and two such
cosets agree exactly when the elements of the stabilizer differ by an element of {lean}`Γ`. -/
theorem ncard_fiber_orbitOfRightCoset_eq_relIndex {x : α} (hx : x ∈ orbit G v) :
    (Γ.orbitOfRightCoset v ⁻¹' {Quotient.mk (orbitRel Γ α) x}).ncard =
      Γ.relIndex (stabilizer G x) := by
  obtain ⟨g, rfl⟩ := hx
  set K := stabilizer G (g • v)
  have hrel : ∀ a b : K, (Quotient.mk (rightRel Γ) ((a : G) * g) =
      Quotient.mk (rightRel Γ) ((b : G) * g)) ↔ rightRel (Γ.subgroupOf K) a b := by
    intro a b
    rw [Quotient.eq, rightRel_apply, rightRel_apply, mem_subgroupOf]
    simp [mul_assoc]
  let ψ : Quotient (rightRel (Γ.subgroupOf K)) → Quotient (rightRel Γ) :=
    Quotient.lift (fun a : K ↦ Quotient.mk (rightRel Γ) ((a : G) * g))
      fun a b hab ↦ (hrel a b).mpr hab
  have hψ : Function.Injective ψ := by
    intro c d hcd
    induction c using Quotient.inductionOn
    induction d using Quotient.inductionOn
    exact Quotient.sound ((hrel _ _).mp hcd)
  have hrange : Set.range ψ = Γ.orbitOfRightCoset v ⁻¹' {Quotient.mk (orbitRel Γ α) (g • v)} := by
    ext c
    induction c using Quotient.inductionOn with
    | h k =>
      simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, orbitOfRightCoset_mk]
      constructor
      · rintro ⟨d, hd⟩
        induction d using Quotient.inductionOn with
        | h a =>
          -- `ψ` evaluates on the class of `a` by the computation rule of `Quotient.lift`
          have hk : Quotient.mk (rightRel Γ) k = Quotient.mk (rightRel Γ) ((a : G) * g) := hd.symm
          rw [← orbitOfRightCoset_mk, hk, orbitOfRightCoset_mk, mul_smul,
            mem_stabilizer_iff.mp a.property]
      · intro hk
        obtain ⟨γ, hγ⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hk))
        have ha : (γ : G)⁻¹ * k * g⁻¹ ∈ K := by
          rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, ← hγ, Subgroup.smul_def,
            inv_smul_smul]
        refine ⟨Quotient.mk _ ⟨_, ha⟩, Quotient.sound (rightRel_apply.mpr ?_)⟩
        simp [mul_assoc]
  rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hψ, Set.ncard_univ,
    Nat.card_congr (quotientRightRelEquivQuotientLeftRel _), relIndex, index_eq_card]

/-- The fibres of {name}`Subgroup.orbitOfRightCoset` over the orbits of points of $`G \cdot v` are
nonempty. -/
theorem nonempty_fiber_orbitOfRightCoset {x : α} (hx : x ∈ orbit G v) :
    (Γ.orbitOfRightCoset v ⁻¹' {Quotient.mk (orbitRel Γ α) x}).Nonempty := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨Quotient.mk _ g, rfl⟩

end Subgroup
