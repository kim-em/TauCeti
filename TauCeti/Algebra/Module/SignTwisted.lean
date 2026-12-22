/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.Data.ZMod.IntUnitsPower
public import TauCeti.Data.ZMod.Two
public import TauCeti.LinearAlgebra.FixedSubmodule.OddOrder
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.Algebra.CharP.Invertible
import TauCeti.GroupTheory.Index.DomRestrict
import TauCeti.LinearAlgebra.Determinant.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Ring.SumsOfSquares
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps twisted by sign characters on finite covers

Let $`j` be a homomorphism from a commutative group $`G` to a monoid $`A`, such as the inclusion of
a lattice $`\Lambda` in $`\mathbb{C}`, and let $`\chi`, an additive homomorphism from $`G` to
{lean}`ZMod 2` be a sign character. A map $`v : A \to E` is _twisted by $`\chi` along $`j`_ if
$`v (z + j g) = (-1)^{\chi} g \cdot v z` for all $`g` and $`z`, the sign being the power
$`(-1 : \mathbb{Z}^x)^{\chi} g` by {lean}`ZMod 2`. For $`A = \mathbb{C}` and a lattice $`\Lambda`,
these are the sections of the flat real line bundle of $`\chi` over the torus
$`\mathbb{C} / \Lambda`; for $`\chi = 0`, the $`\Lambda`-periodic maps. For a ring $`R` acting on
$`E`, they form an $`R`-submodule of $`A \to E`, {forward}`TauCeti.signTwisted` applied to $`R`,
$`j` and $`\chi`.

Twisted maps pull back along homomorphisms $`f` from $`G'` to $`G`
({forward}`TauCeti.signTwisted_le_signTwisted_comp`), with equality when $`f` is surjective, as for
a change of basis of the lattice ({forward}`TauCeti.signTwisted_comp_of_surjective`).

For the inclusion of a subgroup $`N` of a commutative group $`B`, the maps twisted by $`0` are the
$`N`-periodic maps, that is the lifts of the maps on $`B / N`
({forward}`TauCeti.comp_quotientMk_mem_signTwisted_zero`,
{forward}`TauCeti.signTwistedZeroEquivQuotientFun`).

The double cover of the torus defined by a nonzero sign character $`\iota` is
$`\mathbb{C} / \ker \iota`. When $`2` is invertible in the scalars, a map on it twisted by the
restriction of $`\chi` is uniquely the sum of a map twisted by $`\chi` and a map twisted by
$`\chi + \iota` along all of $`\Lambda`, the two sign characters restricting to the same one on
$`\ker \iota`:

* {forward}`TauCeti.disjoint_signTwisted_add`: the two summands meet only in $`0`;
* {forward}`TauCeti.signTwisted_domRestrict_ker_inf_eq_sup`: for every submodule $`S` of $`A \to E`
  invariant under the translations by $`j`, such as the solutions of a translation-invariant linear
  equation, the maps of $`S` twisted along $`\ker \iota` are the sums of maps of $`S` twisted by
  $`\chi` and by $`\chi + \iota`. With $`v_0 = v(\cdot + j(g_0))` for some $`g_0` with
  $`\iota g_0 = 1` and $`s` the sign of $`\chi g_0`, the summands are $`(v + s v_0) / 2` and
  $`(v - s v_0) / 2`.

So a translation-invariant equation has no nonzero solution twisted along $`\ker \iota` exactly when
it has none twisted by $`\chi` and none twisted by $`\chi + \iota`
({forward}`TauCeti.signTwisted_domRestrict_ker_inf_eq_bot_iff`). Applying this twice, for a second
sign character $`\kappa` not vanishing on $`\ker \iota`, the equation has no nonzero periodic
solution on the four-fold cover $`\ker \kappa|\ker \iota` exactly when it has no nonzero solution
twisted by any of $`0`, $`\iota`, $`\kappa` and $`\kappa + \iota`
({forward}`TauCeti.signTwisted_zero_domRestrict_ker_domRestrict_ker_inf_eq_bot_iff`). For a lattice
of rank two these are the four sign characters, and the four-fold cover is $`\mathbb{C} / 2\Lambda`.

This is the kernel-level comparison behind Taubes's labels of square-zero tori: for any
translation-invariant subspace, such as the kernel of the normal operator, the maps twisted along
$`\ker \iota` by the restriction of $`\chi` split into those twisted by $`\chi` and by
$`\chi + \iota`.

The other sign characters $`\varphi` of $`\ker \iota`, those not pulled back from $`G`, are those
with $`\varphi (g_0 + g_0) = 1` for $`\iota g_0 = 1`
({name}`AddMonoidHom.exists_domRestrict_ker_eq_iff_zmod_two`). A map twisted along $`\ker \iota` by
$`\varphi` changes sign under the translation by $`j g_0 + j g_0`
({forward}`TauCeti.apply_add_add_eq_neg_one_uzpow_smul_of_mem_signTwisted_domRestrict_ker`), so the
translation by $`j g_0` ({forward}`TauCeti.signTwistedTranslate`) squares to $`-1` on the maps of a
translation-invariant submodule twisted by $`\varphi`
({forward}`TauCeti.signTwistedTranslate_mul_self`). Over a field in which $`-1` is not a square,
such as $`\mathbb{R}`, these maps therefore form a space of even dimension
({forward}`TauCeti.even_finrank_signTwisted_domRestrict_ker_inf`). For the kernel of a
translation-invariant operator, the translation is a complex structure commuting with the operator.

For a subgroup $`H` of odd index, such as the lattice of a cover of odd degree, there is no such
splitting, but the dimensions still agree modulo $`2` over a real closed field such as
$`\mathbb{R}`: the maps of a translation-invariant submodule twisted along $`H` by the restriction
of $`\chi` have, when finite-dimensional, the dimension of those twisted by $`\chi` along $`G`
modulo $`2` ({forward}`TauCeti.finrank_signTwisted_inf_modEq_of_odd_index`). For $`g` of odd order
$`n` modulo $`H`, the translation by $`g`, twisted by the sign of $`\chi g`, has order $`n` on the
maps twisted along $`H`, and its fixed vectors are the maps twisted along $`H \sqcup \mathbb{Z} g`
({name}`LinearMap.finrank_fixedSubmodule_modEq_of_pow_eq_one`).

For a homomorphism $`f` from $`G'` to $`G` with image of finite index, such as the inclusion of the
lattice of any finite cover, the two cases combine into a congruence: over a real closed field, the
maps of a translation-invariant submodule twisted along $`j \circ f` by a sign character $`\varphi`
of $`G'` have, when finite-dimensional, the dimension modulo $`2` of the sum, over the finitely many
sign characters $`\chi` of $`G` with $`\chi \circ f = \varphi`, of the dimensions of the maps
twisted by $`\chi` along $`G` ({forward}`TauCeti.finrank_signTwisted_comp_inf_modEq_finsum`, and
{forward}`TauCeti.finrank_signTwisted_domRestrict_inf_modEq_finsum` for a subgroup). The image of
$`f` lies in a subgroup of odd index or in the kernel of a nonzero sign character
({name}`AddMonoidHom.exists_ne_zero_le_ker_zmod_of_dvd_index`), and induction on the index chains
the two cases. This is the kernel-level counterpart of the signs
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter.Cover")}`TauCeti.coverTwistSign`
of a cover, the products of the signs of the $`\chi` restricting to $`\varphi`.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  *44* (1996), 818–893.
-/

public section

namespace TauCeti

variable (R : Type*) {G G' A E : Type*} [Ring R] [AddCommGroup G] [AddCommGroup G'] [AddMonoid A]
  [AddCommGroup E] [Module R E]

/-- The maps $`v : A \to E` *twisted by the sign character {lean}`χ` along {lean}`j`*:
$`v (z + j g) = (-1)^{\chi} g \cdot v z` for all $`g` and $`z`. For the inclusion {lean}`j` of a
lattice of $`\mathbb{C}`, these are the sections of the flat real line bundle of {lean}`χ` over the
torus. -/
def signTwisted (j : G →+ A) (χ : G →+ ZMod 2) : Submodule R (A → E) where
  carrier := {v | ∀ g z, v (z + j g) = (-1 : ℤˣ) ^ χ g • v z}
  add_mem' {v w} hv hw g z := by simp [hv g z, hw g z]
  zero_mem' g z := by simp
  smul_mem' c v hv g z := by simp [hv g z, smul_comm c ((-1 : ℤˣ) ^ χ g)]

variable {R} {j : G →+ A} {χ : G →+ ZMod 2} {v : A → E}

@[simp]
theorem mem_signTwisted :
    v ∈ signTwisted R j χ ↔ ∀ g z, v (z + j g) = (-1 : ℤˣ) ^ χ g • v z :=
  Iff.rfl

/-- Maps twisted by the trivial sign character are the periodic maps. -/
theorem mem_signTwisted_zero : v ∈ signTwisted R j 0 ↔ ∀ g z, v (z + j g) = v z := by
  simp

/-- *Pullback of twisted maps.* A map twisted by {lean}`χ` along {lean}`j` is twisted by
$`\chi \circ f` along $`j \circ f`, for every homomorphism {lean}`f`, such as the inclusion of the
lattice of a finite cover. -/
theorem signTwisted_le_signTwisted_comp (f : G' →+ G) :
    (signTwisted R j χ : Submodule R (A → E)) ≤ signTwisted R (j.comp f) (χ.comp f) :=
  fun _ hv g z ↦ hv (f g) z

/-- *Change of trivialization.* Twisting along a surjective reparametrization of the lattice,
such as a change of its basis, gives the same maps. -/
theorem signTwisted_comp_of_surjective {f : G' →+ G} (hf : Function.Surjective f) :
    (signTwisted R (j.comp f) (χ.comp f) : Submodule R (A → E)) = signTwisted R j χ := by
  refine le_antisymm (fun v hv g z ↦ ?_) (signTwisted_le_signTwisted_comp f)
  obtain ⟨g', rfl⟩ := hf g
  exact hv g' z

/-- The elements of {lean}`G` along which {lean}`v` satisfies the twisting law of {lean}`χ` form a
subgroup. -/
private def twistSubgroup (j : G →+ A) (χ : G →+ ZMod 2) (v : A → E) : AddSubgroup G where
  carrier := {g | ∀ z, v (z + j g) = (-1 : ℤˣ) ^ χ g • v z}
  add_mem' {a b} ha hb z := by
    rw [map_add, ← add_assoc, hb, ha, smul_smul, map_add, uzpow_add, mul_comm]
  zero_mem' z := by simp
  neg_mem' {a} ha z := by
    have h := ha (z + j (-a))
    rw [add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero] at h
    rw [h, smul_smul, map_neg χ a, ZMod.neg_eq_self_mod_two, Int.units_mul_self, one_smul]

private theorem mem_twistSubgroup {g : G} :
    g ∈ twistSubgroup j χ v ↔ ∀ z, v (z + j g) = (-1 : ℤˣ) ^ χ g • v z :=
  Iff.rfl

/-- *Twisted maps along a basis.* For {lean}`j : ℤ × ℤ →+ A`, a map is twisted by a sign character
{lean}`ψ` of $`\mathbb{Z} \times \mathbb{Z}` along {lean}`j` exactly when it is twisted by the
values of {lean}`ψ` on the two basis vectors $`(1, 0)` and $`(0, 1)`. -/
theorem mem_signTwisted_int_prod_iff {j : ℤ × ℤ →+ A} {ψ : ℤ × ℤ →+ ZMod 2} {v : A → E} :
    v ∈ signTwisted R j ψ ↔
      (∀ z, v (z + j (1, 0)) = (-1 : ℤˣ) ^ ψ (1, 0) • v z) ∧
        ∀ z, v (z + j (0, 1)) = (-1 : ℤˣ) ^ ψ (0, 1) • v z := by
  rw [mem_signTwisted]
  refine ⟨fun hv ↦ ⟨hv (1, 0), hv (0, 1)⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  intro g z
  have hg : g = g.1 • ((1 : ℤ), (0 : ℤ)) + g.2 • ((0 : ℤ), (1 : ℤ)) := by
    ext <;> simp
  -- The elements along which `v` is twisted by `ψ` form a subgroup containing the basis.
  have hmem : g ∈ twistSubgroup j ψ v :=
    hg ▸ add_mem ((twistSubgroup j ψ v).zsmul_mem (mem_twistSubgroup.2 h₁) g.1)
      ((twistSubgroup j ψ v).zsmul_mem (mem_twistSubgroup.2 h₂) g.2)
  exact mem_twistSubgroup.1 hmem z

/-- *Periodic maps along the image of a subgroup.* For a subgroup {lean}`H` of {lean}`G` and
{lean}`j : G →+ B`, the maps periodic along the image $`j(H)`, read as a subgroup of {lean}`B`, are
the maps periodic along the restriction of {lean}`j` to {lean}`H`. For the subgroup $`\ker \iota` of
a lattice $`\Lambda \subseteq \mathbb{C}` these are the maps on the double cover
$`\mathbb{C} / j(\ker \iota)`. -/
theorem signTwisted_subtype_map_zero {B : Type*} [AddCommGroup B] (j : G →+ B)
    (H : AddSubgroup G) :
    (signTwisted R (H.map j).subtype 0 : Submodule R (B → E)) =
      signTwisted R (j.domRestrict H) 0 := by
  rw [← signTwisted_comp_of_surjective (j.addSubgroupMap_surjective H), AddMonoidHom.zero_comp]
  -- The map onto `j(H)` followed by its inclusion is the restriction of `j`.
  refine congrArg (signTwisted R · 0) (AddMonoidHom.ext fun h ↦ ?_)
  rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, AddMonoidHom.addSubgroupMap_apply_coe,
    AddMonoidHom.domRestrict_apply]

/-- Restricting the lattice to a subgroup {lean}`H` keeps twisted maps twisted, by the restriction
of the sign character. -/
theorem signTwisted_le_signTwisted_domRestrict (H : AddSubgroup G) :
    (signTwisted R j χ : Submodule R (A → E)) ≤
      signTwisted R (j.domRestrict H) (χ.domRestrict H) :=
  signTwisted_le_signTwisted_comp H.subtype

/-- Translating a twisted map by an element of {lean}`A` commuting with the image of {lean}`j` keeps
it twisted. -/
theorem translate_mem_signTwisted (hv : v ∈ signTwisted R j χ) {a : A}
    (ha : ∀ g, j g + a = a + j g) : (fun z ↦ v (z + a)) ∈ signTwisted R j χ := by
  intro g z
  simp only [add_assoc, ha g]
  rw [← add_assoc, hv g]

/-- *Extension of twisted maps from a double cover.* If {lean}`v` is twisted along $`\ker \iota` by
the restriction of {lean}`χ`, and the twisting law holds at one {lean}`g₀` with {lean}`ι g₀ = 1`,
then {lean}`v` is twisted by {lean}`χ` along all of {lean}`G`. -/
theorem mem_signTwisted_of_mem_signTwisted_domRestrict_ker {ι : G →+ ZMod 2} {g₀ : G}
    (hg₀ : ι g₀ = 1) (hv : v ∈ signTwisted R (j.domRestrict ι.ker) (χ.domRestrict ι.ker))
    (h₀ : ∀ z, v (z + j g₀) = (-1 : ℤˣ) ^ χ g₀ • v z) : v ∈ signTwisted R j χ := by
  intro g z
  by_cases hg : ι g = 0
  · exact hv ⟨g, hg⟩ z
  · -- Otherwise `g - g₀` lies in `ker ι`, and the law at `g` is the law at `g₀` and at `g - g₀`.
    have hk : ι (g - g₀) = 0 := by rw [map_sub, hg₀, ZMod.ne_zero_iff_eq_one.mp hg, sub_self]
    have hj : j g = j g₀ + j (g - g₀) := by rw [← map_add, add_sub_cancel]
    have := hv ⟨g - g₀, hk⟩ (z + j g₀)
    simp only [AddMonoidHom.domRestrict_apply] at this
    rw [hj, ← add_assoc, this, h₀, smul_smul, ← uzpow_add, ← map_add, sub_add_cancel]

/-- *Products of twisted maps.* The product of a map twisted by {lean}`χ` and a map twisted by
{lean}`χ'` is twisted by $`\chi + \chi'`: the flat sign lines multiply by adding their characters.
-/
theorem mul_mem_signTwisted {S : Type*} [Ring S] [Module R S] {χ' : G →+ ZMod 2} {f v : A → S}
    (hf : f ∈ signTwisted R j χ) (hv : v ∈ signTwisted R j χ') :
    f * v ∈ signTwisted R j (χ + χ') := by
  intro g z
  simp only [Pi.mul_apply, hf g z, hv g z, AddMonoidHom.add_apply, uzpow_add, Units.smul_def,
    smul_mul_smul_comm, mul_smul]

/-- *Inverses of twisted maps.* The pointwise inverse of a map twisted by {lean}`χ` is twisted by
{lean}`χ`, since each sign is its own inverse. -/
theorem inv_mem_signTwisted {S : Type*} [DivisionRing S] [Module R S] {f : A → S}
    (hf : f ∈ signTwisted R j χ) : f⁻¹ ∈ signTwisted R j χ := by
  intro g z
  simp only [Pi.inv_apply, hf g z]
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ χ g) with h | h <;> simp [h, Units.smul_def]

/-- *Translation by twice an element on a double cover.* A map twisted along $`\ker \iota` by
{lean}`φ` changes under the translation by {lean}`j g₀ + j g₀` by the sign of {lean}`φ` at
$`g_0 + g_0`, which lies in $`\ker \iota`. -/
theorem apply_add_add_eq_neg_one_uzpow_smul_of_mem_signTwisted_domRestrict_ker {ι : G →+ ZMod 2}
    {φ : ι.ker →+ ZMod 2} (hv : v ∈ signTwisted R (j.domRestrict ι.ker) φ) (g₀ : G) (z : A) :
    v (z + j g₀ + j g₀) =
      (-1 : ℤˣ) ^ φ ⟨g₀ + g₀, ι.add_self_mem_ker_zmod_two g₀⟩ • v z := by
  rw [add_assoc, ← map_add]
  exact hv ⟨g₀ + g₀, ι.add_self_mem_ker_zmod_two g₀⟩ z

/-- A map twisted along $`\ker \iota` by the restriction of {lean}`χ` is invariant under the
translation by twice any {lean}`g₀`: twice {lean}`g₀` lies in $`\ker \iota`, and every sign
character vanishes on it. -/
private theorem apply_add_add_eq_of_mem_signTwisted_domRestrict_ker {ι : G →+ ZMod 2}
    (hv : v ∈ signTwisted R (j.domRestrict ι.ker) (χ.domRestrict ι.ker)) (g₀ : G) (z : A) :
    v (z + j g₀ + j g₀) = v z := by
  rw [apply_add_add_eq_neg_one_uzpow_smul_of_mem_signTwisted_domRestrict_ker hv,
    AddMonoidHom.domRestrict_apply, AddMonoidHom.mem_ker.1 (χ.add_self_mem_ker_zmod_two g₀),
    uzpow_zero, one_smul]

/-! ### Sign characters of a double cover not pulled back from the base

A sign character $`\varphi` of $`\ker \iota` with $`\varphi (g_0 + g_0) = 1`, for $`\iota g_0 = 1`,
is not the restriction of a sign character of $`G`
({name}`AddMonoidHom.exists_domRestrict_ker_eq_iff_zmod_two`). On the maps twisted by such a
$`\varphi` the translation by $`j g_0` squares to $`-1`, so it is a complex structure, commuting
with every translation-invariant equation. -/

/-- *Translation of twisted maps.* For a subgroup {lean}`H` of {lean}`G`, a sign character {lean}`φ`
of {lean}`H` and a submodule {lean}`S` of $`A \to E` invariant under the translations by {lean}`j`,
the translation $`v \mapsto v(\cdot + j(g))` by $`g : G` as an endomorphism of the maps of {lean}`S`
twisted along {lean}`H` by {lean}`φ`. -/
def signTwistedTranslate {H : AddSubgroup G} (φ : H →+ ZMod 2) {S : Submodule R (A → E)}
    (hS : ∀ g, ∀ v ∈ S, (fun z ↦ v (z + j g)) ∈ S) (g : G) :
    Module.End R ↥(signTwisted R (j.domRestrict H) φ ⊓ S) :=
  (LinearMap.funLeft R E (· + j g)).restrict fun v hv ↦
    ⟨translate_mem_signTwisted hv.1 fun h ↦ by
      simp only [AddMonoidHom.domRestrict_apply, ← map_add, add_comm], hS g v hv.2⟩

@[simp]
theorem coe_signTwistedTranslate_apply {H : AddSubgroup G} (φ : H →+ ZMod 2)
    {S : Submodule R (A → E)} (hS : ∀ g, ∀ v ∈ S, (fun z ↦ v (z + j g)) ∈ S) (g : G)
    (v : ↥(signTwisted R (j.domRestrict H) φ ⊓ S)) (z : A) :
    (signTwistedTranslate φ hS g v : A → E) z = (v : A → E) (z + j g) :=
  (rfl)

/-- *A complex structure on a double cover.* If $`\varphi (g_0 + g_0) = 1` for a sign character
{lean}`φ` of $`\ker \iota`, then the translation by {lean}`j g₀` squares to $`-1` on the maps of a
translation-invariant submodule {lean}`S` twisted along $`\ker \iota` by {lean}`φ`. Such a {lean}`φ`
is not pulled back from {lean}`G`, and then {lean}`ι g₀ = 1`. -/
theorem signTwistedTranslate_mul_self {ι : G →+ ZMod 2} {φ : ι.ker →+ ZMod 2}
    {S : Submodule R (A → E)} (hS : ∀ g, ∀ v ∈ S, (fun z ↦ v (z + j g)) ∈ S) {g₀ : G}
    (hφ : φ ⟨g₀ + g₀, ι.add_self_mem_ker_zmod_two g₀⟩ = 1) :
    signTwistedTranslate φ hS g₀ * signTwistedTranslate φ hS g₀ = -1 := by
  ext v z
  simp only [mul_apply_eq_comp, coe_signTwistedTranslate_apply, LinearMap.neg_apply,
    one_apply_eq_self, Submodule.coe_neg, Pi.neg_apply]
  rw [apply_add_add_eq_neg_one_uzpow_smul_of_mem_signTwisted_domRestrict_ker v.property.1, hφ,
    uzpow_one, Units.neg_smul, one_smul]

/-- *Even dimension on a double cover.* Let {lean}`ι` be a sign character of {lean}`G` and {lean}`φ`
a sign character of $`\ker \iota` that is not the restriction of a sign character of {lean}`G`. Over
a field in which $`-1` is not a square, such as $`\mathbb{R}`, the maps of a translation-invariant
submodule {lean}`S`, such as the solutions of a translation-invariant linear equation, twisted along
$`\ker \iota` by {lean}`φ` form a space of even dimension: a translation is a complex structure on
it ({name}`TauCeti.signTwistedTranslate_mul_self`). (An infinite-dimensional space has
{name (full := Module.finrank)}`finrank` zero.) -/
theorem even_finrank_signTwisted_domRestrict_ker_inf {K : Type*} [Field K] [Module K E]
    (hK : ¬IsSquare (-1 : K)) {ι : G →+ ZMod 2} {φ : ι.ker →+ ZMod 2} {S : Submodule K (A → E)}
    (hS : ∀ g, ∀ v ∈ S, (fun z ↦ v (z + j g)) ∈ S)
    (hφ : ∀ χ : G →+ ZMod 2, χ.domRestrict ι.ker ≠ φ) :
    Even (Module.finrank K ↥(signTwisted K (j.domRestrict ι.ker) φ ⊓ S)) := by
  obtain ⟨g₀, -, h₁⟩ :=
    AddMonoidHom.exists_eq_one_and_apply_add_self_eq_one_of_forall_domRestrict_ne hφ
  exact Module.End.even_finrank_of_mul_self_eq_neg_one hK (signTwistedTranslate_mul_self hS h₁)

section Quotient

variable {B : Type*} [AddCommGroup B] {N : AddSubgroup B}

/-- The lift {lean}`f ∘ ((↑) : B → B ⧸ N)` of a map {lean}`f` on $`B / N` is {lean}`N`-periodic. -/
theorem comp_quotientMk_mem_signTwisted_zero (f : B ⧸ N → E) :
    (fun z : B ↦ f z) ∈ signTwisted R N.subtype 0 :=
  mem_signTwisted_zero.2 fun g z ↦ by
    rw [AddSubgroup.coe_subtype, QuotientAddGroup.mk_add_of_mem z g.property]

variable (R N) in
/-- *Periodic maps are maps on the quotient.* The maps on {lean}`B` twisted by the trivial sign
character along the inclusion of {lean}`N`, that is the {lean}`N`-periodic maps, descend to
$`B / N`; their descents are all the maps on $`B / N`, with inverse the lift
{lean}`fun f : B ⧸ N → E ↦ f ∘ ((↑) : B → B ⧸ N)`. -/
def signTwistedZeroEquivQuotientFun :
    (signTwisted R N.subtype 0 : Submodule R (B → E)) ≃ₗ[R] (B ⧸ N → E) where
  toFun v x := Quotient.liftOn' x (v : B → E) fun a b h ↦ by
    have := mem_signTwisted_zero.1 v.property ⟨-a + b, QuotientAddGroup.leftRel_apply.1 h⟩ a
    rwa [AddSubgroup.coe_subtype, add_neg_cancel_left, eq_comm] at this
  invFun f := ⟨fun z ↦ f z, comp_quotientMk_mem_signTwisted_zero f⟩
  map_add' _ _ := funext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl
  map_smul' _ _ := funext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl
  left_inv _ := rfl
  right_inv _ := funext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl

/-- The descent of a periodic map {lean}`v` takes the value {lean}`(v : B → E) z` at the class of
{lean}`z`. -/
@[simp]
theorem signTwistedZeroEquivQuotientFun_apply_mk
    (v : (signTwisted R N.subtype 0 : Submodule R (B → E))) (z : B) :
    signTwistedZeroEquivQuotientFun R N v z = (v : B → E) z :=
  (rfl)

/-- The inverse of the descent is the lift {lean}`fun f : B ⧸ N → E ↦ f ∘ ((↑) : B → B ⧸ N)`. -/
@[simp]
theorem coe_signTwistedZeroEquivQuotientFun_symm_apply (f : B ⧸ N → E) :
    ((signTwistedZeroEquivQuotientFun R N).symm f : B → E) = fun z : B ↦ f z :=
  (rfl)

end Quotient

variable [Invertible (2 : R)]

/-- *Twists differing by a nonzero sign character are independent.* No nonzero map is twisted
both by {lean}`χ` and by $`\chi + \iota` when $`\iota \ne 0` and $`2` is invertible. -/
theorem disjoint_signTwisted_add {ι : G →+ ZMod 2} (hι : ι ≠ 0) :
    Disjoint (signTwisted R j χ) (signTwisted R j (χ + ι) : Submodule R (A → E)) := by
  rw [Submodule.disjoint_def]
  intro v h₁ h₂
  obtain ⟨g₀, hg₀⟩ := ι.exists_eq_one_of_ne_zero hι
  funext z
  have h := (h₁ g₀ z).symm.trans (h₂ g₀ z)
  rw [AddMonoidHom.add_apply, hg₀, neg_one_uzpow_add_one, Units.neg_smul] at h
  have := eq_zero_of_eq_neg_of_invertible_two (R := R) h
  rwa [smul_eq_zero_iff_eq] at this

/-- *Splitting of twisted maps on a double cover.* Let {lean}`S` be a submodule of $`A \to E`
invariant under the translations by {lean}`j`, and {lean}`ι` a sign character. The maps of {lean}`S`
twisted along $`\ker \iota` by the restriction of {lean}`χ` are the sums of maps of {lean}`S`
twisted by {lean}`χ` and by $`\chi + \iota` along all of {lean}`G`. For $`\iota \ne 0` the sum is
direct ({name}`TauCeti.disjoint_signTwisted_add`). -/
theorem signTwisted_domRestrict_ker_inf_eq_sup {ι : G →+ ZMod 2} {S : Submodule R (A → E)}
    (hS : ∀ g, ∀ v ∈ S, (fun z ↦ v (z + j g)) ∈ S) :
    signTwisted R (j.domRestrict ι.ker) (χ.domRestrict ι.ker) ⊓ S =
      signTwisted R j χ ⊓ S ⊔ signTwisted R j (χ + ι) ⊓ S := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_right _ (signTwisted_le_signTwisted_domRestrict _)) ?_)
  · rintro v ⟨hv, hvS⟩
    rcases eq_or_ne ι 0 with rfl | hι
    · -- For `ι = 0` the cover is trivial: `ker ι` is all of `G`.
      exact Submodule.mem_sup_left ⟨fun g z ↦ hv ⟨g, by simp⟩ z, hvS⟩
    obtain ⟨g₀, hg₀⟩ := ι.exists_eq_one_of_ne_zero hι
    -- With `s` the sign of `χ g₀` and `w = v (· + j g₀)`, the summands are `(v ± s w) / 2`.
    set s := (-1 : ℤˣ) ^ χ g₀ with hs
    set w : A → E := fun z ↦ v (z + j g₀)
    have hw : w ∈ signTwisted R (j.domRestrict ι.ker) (χ.domRestrict ι.ker) :=
      translate_mem_signTwisted hv fun g ↦ by
        simp only [AddMonoidHom.domRestrict_apply, ← map_add, add_comm]
    have hvw : ∀ z, v (z + j g₀) = w z := fun _ ↦ rfl
    have hww : ∀ z, w (z + j g₀) = v z :=
      apply_add_add_eq_of_mem_signTwisted_domRestrict_ker hv g₀
    have hsw : s • w ∈ signTwisted R (j.domRestrict ι.ker) (χ.domRestrict ι.ker) := by
      rw [Units.smul_def]; exact Submodule.smul_of_tower_mem _ _ hw
    have hswS : s • w ∈ S := by
      rw [Units.smul_def]; exact Submodule.smul_of_tower_mem _ _ (hS g₀ v hvS)
    have h₁ : v + s • w ∈ signTwisted R j χ :=
      mem_signTwisted_of_mem_signTwisted_domRestrict_ker hg₀ (add_mem hv hsw) fun z ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, ← hs, hvw, hww, smul_add, smul_smul,
          Int.units_mul_self, one_smul, add_comm]
    have h₂ : v - s • w ∈ signTwisted R j (χ + ι) :=
      mem_signTwisted_of_mem_signTwisted_domRestrict_ker (χ := χ + ι) hg₀
        (by rw [AddMonoidHom.domRestrict_ker_add_self]; exact sub_mem hv hsw) fun z ↦ by
        rw [AddMonoidHom.add_apply, hg₀, neg_one_uzpow_add_one]
        simp only [Pi.sub_apply, Pi.smul_apply, ← hs, hvw, hww, smul_sub, smul_smul, neg_mul,
          Int.units_mul_self, Units.neg_smul, one_smul, sub_neg_eq_add, neg_add_eq_sub]
    have hv₂ : v = ⅟(2 : R) • (v + s • w) + ⅟(2 : R) • (v - s • w) := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul R v, smul_smul, invOf_mul_self, one_smul]
    rw [hv₂]
    exact Submodule.add_mem_sup ⟨Submodule.smul_mem _ _ h₁, S.smul_mem _ (add_mem hvS hswS)⟩
      ⟨Submodule.smul_mem _ _ h₂, S.smul_mem _ (sub_mem hvS hswS)⟩
  · refine inf_le_inf_right _ ?_
    rw [← AddMonoidHom.domRestrict_ker_add_self χ ι]
    exact signTwisted_le_signTwisted_domRestrict _

/-- Without a constraint, the maps twisted along $`\ker \iota` by the restriction of {lean}`χ` are
the sums of maps twisted by {lean}`χ` and by $`\chi + \iota`. -/
theorem signTwisted_domRestrict_ker_eq_sup (ι : G →+ ZMod 2) :
    signTwisted R (j.domRestrict ι.ker) (χ.domRestrict ι.ker) =
      (signTwisted R j χ ⊔ signTwisted R j (χ + ι) : Submodule R (A → E)) := by
  simpa using signTwisted_domRestrict_ker_inf_eq_sup (R := R) (j := j) (χ := χ) (ι := ι)
    (S := ⊤) fun _ _ _ ↦ trivial

/-- *Nondegeneracy on a double cover.* A translation-invariant submodule {lean}`S`, such as the
solutions of a translation-invariant linear equation, has no nonzero map twisted along $`\ker \iota`
by the restriction of {lean}`χ` exactly when it has none twisted by {lean}`χ` and none twisted by
$`\chi + \iota`. -/
theorem signTwisted_domRestrict_ker_inf_eq_bot_iff {ι : G →+ ZMod 2} {S : Submodule R (A → E)}
    (hS : ∀ g, ∀ v ∈ S, (fun z ↦ v (z + j g)) ∈ S) :
    signTwisted R (j.domRestrict ι.ker) (χ.domRestrict ι.ker) ⊓ S = ⊥ ↔
      signTwisted R j χ ⊓ S = ⊥ ∧ signTwisted R j (χ + ι) ⊓ S = ⊥ := by
  rw [signTwisted_domRestrict_ker_inf_eq_sup hS, sup_eq_bot_iff]

/-- *Nondegeneracy on the four-fold cover.* Let {lean}`ι` and {lean}`κ` be sign characters and $`K`
the kernel of the restriction of {lean}`κ` to $`\ker \iota`. A translation-invariant submodule
{lean}`S` has no nonzero periodic map along $`K` exactly when it has no nonzero map twisted by any
of $`0`, {lean}`ι`, {lean}`κ` and $`\kappa + \iota`. When $`\iota \ne 0` and {lean}`κ` does not
vanish on $`\ker \iota`, $`K` has index four; for a lattice of rank two these are then its four sign
characters and $`K = 2G`. -/
theorem signTwisted_zero_domRestrict_ker_domRestrict_ker_inf_eq_bot_iff {ι κ : G →+ ZMod 2}
    {S : Submodule R (A → E)} (hS : ∀ g, ∀ v ∈ S, (fun z ↦ v (z + j g)) ∈ S) :
    signTwisted R ((j.domRestrict ι.ker).domRestrict (κ.domRestrict ι.ker).ker) 0 ⊓ S = ⊥ ↔
      signTwisted R j 0 ⊓ S = ⊥ ∧ signTwisted R j ι ⊓ S = ⊥ ∧
        signTwisted R j κ ⊓ S = ⊥ ∧ signTwisted R j (κ + ι) ⊓ S = ⊥ := by
  have h₀ := signTwisted_domRestrict_ker_inf_eq_bot_iff (χ := 0) (ι := ι) hS
  have h := signTwisted_domRestrict_ker_inf_eq_bot_iff (χ := 0) (ι := κ.domRestrict ι.ker)
    (j := j.domRestrict ι.ker) fun g ↦ hS g
  have hz₀ : (0 : G →+ ZMod 2).domRestrict ι.ker = 0 := by ext; simp
  have hz : (0 : ι.ker →+ ZMod 2).domRestrict (κ.domRestrict ι.ker).ker = 0 := by
    ext; simp only [AddMonoidHom.domRestrict_apply, AddMonoidHom.zero_apply]
  rw [zero_add, hz₀] at h₀
  rw [zero_add, hz] at h
  rw [h, h₀, signTwisted_domRestrict_ker_inf_eq_bot_iff hS, and_assoc]

/-! ### Covers of odd degree

For a subgroup $`H` of odd index, such as the lattice of a torus cover of odd degree, the maps of a
translation-invariant submodule twisted along $`H` by the restriction of $`\chi` differ from those
twisted by $`\chi` along all of $`G` by a space of even dimension, over a real closed field such as
$`\mathbb{R}`. For $`H \sqcup \mathbb{Z} g` the twisted translation by $`g` has odd order on the
maps twisted along $`H`, and its fixed vectors are the maps twisted along $`H \sqcup \mathbb{Z} g`;
induction on the index does the rest. -/

section OddIndex

open Module

variable {K : Type*} [Field K] [Module K E]

private theorem mem_signTwisted_domRestrict_iff_le {H : AddSubgroup G} :
    v ∈ signTwisted K (j.domRestrict H) (χ.domRestrict H) ↔ H ≤ twistSubgroup j χ v :=
  ⟨fun hv g hg ↦ hv ⟨g, hg⟩, fun h g ↦ h g.property⟩

/-- The step $`H \le H \sqcup \mathbb{Z} g` for {lean}`g` of odd order modulo {lean}`H`: the twisted
translation by {lean}`g` has odd order on the maps twisted along {lean}`H`, with fixed vectors the
maps twisted along $`H \sqcup \mathbb{Z} g`. -/
private theorem finrank_signTwisted_sup_zmultiples_inf_modEq [IsRealClosed K]
    {S : Submodule K (A → E)} (hS : ∀ g, ∀ v ∈ S, (fun z ↦ v (z + j g)) ∈ S)
    {H : AddSubgroup G} {g : G} {n : ℕ}
    (hn : Odd n) (hng : n • g ∈ H)
    [FiniteDimensional K ↥(signTwisted K (j.domRestrict H) (χ.domRestrict H) ⊓ S)] :
    finrank K ↥(signTwisted K (j.domRestrict (H ⊔ AddSubgroup.zmultiples g))
        (χ.domRestrict (H ⊔ AddSubgroup.zmultiples g)) ⊓ S) ≡
      finrank K ↥(signTwisted K (j.domRestrict H) (χ.domRestrict H) ⊓ S) [MOD 2] := by
  set V := signTwisted K (j.domRestrict H) (χ.domRestrict H) ⊓ S
  -- The translation by `g` twisted by the sign of `χ g`.
  set T : Module.End K V := (-1 : ℤˣ) ^ χ g • signTwistedTranslate (χ.domRestrict H) hS g
  have hT : ∀ (v : V) z, (T v : A → E) z = (-1 : ℤˣ) ^ χ g • (v : A → E) (z + j g) :=
    fun v z ↦ by
      simp only [T, LinearMap.smul_apply, Submodule.coe_smul_of_tower, Pi.smul_apply]
      exact congrArg ((-1 : ℤˣ) ^ χ g • ·) (coe_signTwistedTranslate_apply _ hS g v z)
  have hpow : ∀ (k : ℕ) (v : V) z,
      ((T ^ k) v : A → E) z = (-1 : ℤˣ) ^ χ (k • g) • (v : A → E) (z + j (k • g)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro v z
      rw [pow_succ', mul_apply_eq_comp, hT, ih, succ_nsmul', map_add, map_add, uzpow_add,
        mul_smul, add_assoc]
  -- It has order `n`, since `n • g ∈ H`.
  have hTn : T ^ n = 1 := by
    refine LinearMap.ext fun v ↦ Subtype.ext (funext fun z ↦ ?_)
    rw [hpow, one_apply_eq_self,
      mem_twistSubgroup.1 (mem_signTwisted_domRestrict_iff_le.1 v.property.1 hng) z, smul_smul,
      Int.units_mul_self, one_smul]
  -- Its fixed vectors are the maps twisted along `H ⊔ ℤ g`.
  have hfix : T.fixedSubmodule.map V.subtype =
      signTwisted K (j.domRestrict (H ⊔ AddSubgroup.zmultiples g))
        (χ.domRestrict (H ⊔ AddSubgroup.zmultiples g)) ⊓ S := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_fixedSubmodule_iff, Submodule.mem_inf,
      Submodule.coe_subtype, mem_signTwisted_domRestrict_iff_le]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨sup_le (mem_signTwisted_domRestrict_iff_le.1 v.property.1)
        (AddSubgroup.zmultiples_le.2 fun z ↦ ?_), v.property.2⟩
      have h := congrFun (congrArg Subtype.val hv) z
      rw [hT] at h
      rw [← h, smul_smul, Int.units_mul_self, one_smul]
    · rintro ⟨hw, hwS⟩
      refine ⟨⟨w, mem_signTwisted_domRestrict_iff_le.2 (le_sup_left.trans hw), hwS⟩,
        Subtype.ext (funext fun z ↦ ?_), rfl⟩
      rw [hT]
      dsimp only
      rw [mem_twistSubgroup.1 (hw (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples g))) z,
        smul_smul, Int.units_mul_self, one_smul]
  rw [← hfix, ← (Submodule.equivMapOfInjective _ V.injective_subtype _).finrank_eq]
  exact LinearMap.finrank_fixedSubmodule_modEq_of_pow_eq_one hn hTn

/-- *Twisted maps on a cover of odd degree.* Let {lean}`H` be a subgroup of {lean}`G` of odd index
and {lean}`S` a submodule of $`A \to E` invariant under the translations by {lean}`j`, such as the
solutions of a translation-invariant linear equation, over a real closed field {lean}`K` such as
$`\mathbb{R}`. If the maps of {lean}`S` twisted along {lean}`H` by the restriction of {lean}`χ` form
a finite-dimensional space, its dimension is that of the maps of {lean}`S` twisted by {lean}`χ`
along all of {lean}`G`, modulo $`2`. For the lattice $`G = \Lambda` of a torus, {lean}`H` is the
lattice of a cover of odd degree. -/
theorem finrank_signTwisted_inf_modEq_of_odd_index [IsRealClosed K] {S : Submodule K (A → E)}
    (hS : ∀ g, ∀ v ∈ S, (fun z ↦ v (z + j g)) ∈ S)
    {H : AddSubgroup G} (hH : Odd H.index)
    [FiniteDimensional K ↥(signTwisted K (j.domRestrict H) (χ.domRestrict H) ⊓ S)] :
    finrank K ↥(signTwisted K j χ ⊓ S) ≡
      finrank K ↥(signTwisted K (j.domRestrict H) (χ.domRestrict H) ⊓ S) [MOD 2] := by
  obtain ⟨k, hk⟩ : ∃ k, H.index = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing H with
  | _ k ih =>
  by_cases htop : H = ⊤
  · -- Along `⊤` the twisted maps are those along `G`.
    subst htop
    have h : signTwisted K (j.domRestrict (⊤ : AddSubgroup G)) (χ.domRestrict ⊤) =
        (signTwisted K j χ : Submodule K (A → E)) :=
      signTwisted_comp_of_surjective (R := K) (E := E) (j := j) (χ := χ)
        (f := (⊤ : AddSubgroup G).subtype)
        fun g ↦ ⟨⟨g, AddSubgroup.mem_top g⟩, rfl⟩
    rw [h]
  -- Otherwise enlarge `H` by some `g ∉ H`, whose order modulo `H` divides the odd index.
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra! hcon
    exact htop (eq_top_iff.2 fun g _ ↦ hcon g)
  have hlt : H < H ⊔ AddSubgroup.zmultiples g := lt_of_le_of_ne le_sup_left fun h ↦
    hg (h ▸ AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples g))
  have : H.FiniteIndex := AddSubgroup.finiteIndex_iff.2 hH.pos.ne'
  have hodd : Odd (addOrderOf (g : G ⧸ H)) :=
    hH.of_dvd_nat (AddSubgroup.index_eq_card H ▸ addOrderOf_dvd_natCard (g : G ⧸ H))
  have hng : addOrderOf (g : G ⧸ H) • g ∈ H := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, addOrderOf_nsmul_eq_zero]
  have : FiniteDimensional K ↥(signTwisted K (j.domRestrict (H ⊔ AddSubgroup.zmultiples g))
      (χ.domRestrict (H ⊔ AddSubgroup.zmultiples g)) ⊓ S) :=
    Submodule.finiteDimensional_of_le <| inf_le_inf_right S fun v hv ↦
      mem_signTwisted_domRestrict_iff_le.2 (le_sup_left.trans
        (mem_signTwisted_domRestrict_iff_le.1 hv))
  exact (ih _ (hk ▸ AddSubgroup.index_strictAnti hlt)
    (hH.of_dvd_nat (AddSubgroup.index_dvd_of_le hlt.le)) rfl).trans
    (finrank_signTwisted_sup_zmultiples_inf_modEq hS hodd hng)

end OddIndex

/-! ### Covers of finite degree

Let $`f` from $`G'` to $`G` have image of finite index, such as the inclusion of the lattice of a
finite cover of a torus. The maps twisted along $`j \circ f` by a sign character $`\varphi` of $`G'`
are, modulo $`2` in dimension, the sum of the maps twisted along $`j` by the sign characters $`\chi`
of $`G` with $`\chi \circ f = \varphi`. The proof factors $`f` through a chain of subgroups of $`G`,
each of odd index or of index two in the next: for odd index the restriction of sign characters is a
bijection and the dimensions agree modulo $`2`
({forward}`TauCeti.finrank_signTwisted_inf_modEq_of_odd_index`); for index two, the kernel of a
nonzero sign character $`\iota`, the maps twisted by a restriction $`\chi|\ker \iota` split into
those twisted by $`\chi` and by $`\chi + \iota`
({forward}`TauCeti.signTwisted_domRestrict_ker_inf_eq_sup`), while the maps twisted by a sign
character of $`\ker \iota` that is not a restriction form a space of even dimension
({forward}`TauCeti.even_finrank_signTwisted_domRestrict_ker_inf`). -/

section FiniteIndex

open Module

universe u

variable {K : Type*} [Field K] [IsRealClosed K] [Module K E]

/-- The step $`M \le G` for a subgroup {lean}`M` of odd index, read in $`\mathbb{Z}/2`: the sign
character {lean}`ψ` of {lean}`M` is the restriction of exactly one sign character of {lean}`G`. -/
private theorem natCast_finrank_signTwisted_domRestrict_inf_of_odd_index
    {S : Submodule K (A → E)} (hS : ∀ g, ∀ v ∈ S, (fun z ↦ v (z + j g)) ∈ S)
    {M : AddSubgroup G} (hM : Odd M.index) (ψ : M →+ ZMod 2)
    [FiniteDimensional K ↥(signTwisted K (j.domRestrict M) ψ ⊓ S)] :
    (finrank K ↥(signTwisted K (j.domRestrict M) ψ ⊓ S) : ZMod 2) =
      ∑ᶠ χ ∈ {χ : G →+ ZMod 2 | χ.domRestrict M = ψ},
        (finrank K ↥(signTwisted K j χ ⊓ S) : ZMod 2) := by
  have hbij := AddMonoidHom.domRestrictHom_zmod_bijective_of_coprime M hM.coprime_two_right
  obtain ⟨χ₀, hχ₀⟩ := hbij.2 ψ
  have hχ₀' : χ₀.domRestrict M = ψ := by rwa [AddMonoidHom.domRestrictHom_apply] at hχ₀
  subst hχ₀'
  have hset : {χ : G →+ ZMod 2 | χ.domRestrict M = χ₀.domRestrict M} = {χ₀} :=
    Set.ext fun χ ↦ by
      simpa only [AddMonoidHom.domRestrictHom_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff] using
        hbij.1.eq_iff
  rw [hset, finsum_mem_singleton, ZMod.natCast_eq_natCast_iff]
  exact (finrank_signTwisted_inf_modEq_of_odd_index hS hM).symm

/-- The step $`\ker \iota \le G` for a nonzero sign character {lean}`ι`, read in $`\mathbb{Z}/2`: a
sign character of $`\ker \iota` is the restriction of exactly two sign characters $`\chi` and
$`\chi + \iota` of {lean}`G`, whose twisted maps split those along $`\ker \iota`, or of none, and
then its twisted maps have even dimension. -/
private theorem natCast_finrank_signTwisted_domRestrict_ker_inf {S : Submodule K (A → E)}
    (hS : ∀ g, ∀ v ∈ S, (fun z ↦ v (z + j g)) ∈ S) {ι : G →+ ZMod 2} (hι : ι ≠ 0)
    (ψ : ι.ker →+ ZMod 2) [FiniteDimensional K ↥(signTwisted K (j.domRestrict ι.ker) ψ ⊓ S)] :
    (finrank K ↥(signTwisted K (j.domRestrict ι.ker) ψ ⊓ S) : ZMod 2) =
      ∑ᶠ χ ∈ {χ : G →+ ZMod 2 | χ.domRestrict ι.ker = ψ},
        (finrank K ↥(signTwisted K j χ ⊓ S) : ZMod 2) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  by_cases hψ : ∃ χ : G →+ ZMod 2, χ.domRestrict ι.ker = ψ
  · obtain ⟨χ, rfl⟩ := hψ
    have hset : {χ' : G →+ ZMod 2 | χ'.domRestrict ι.ker = χ.domRestrict ι.ker} = {χ, χ + ι} := by
      ext χ'
      rw [Set.mem_ofPred_eq, AddMonoidHom.domRestrict_ker_eq_domRestrict_ker_iff_zmod_two hι,
        Set.mem_insert_iff, Set.mem_singleton_iff]
    have hne : χ ≠ χ + ι := fun h ↦ hι (by simpa using h)
    -- The two summands lie in the maps twisted along `ker ι`, so they are finite-dimensional.
    have h₁ : signTwisted K j χ ⊓ S ≤
        signTwisted K (j.domRestrict ι.ker) (χ.domRestrict ι.ker) ⊓ S :=
      inf_le_inf_right S (signTwisted_le_signTwisted_domRestrict _)
    have h₂ : signTwisted K j (χ + ι) ⊓ S ≤
        signTwisted K (j.domRestrict ι.ker) (χ.domRestrict ι.ker) ⊓ S := by
      rw [← AddMonoidHom.domRestrict_ker_add_self χ ι]
      exact inf_le_inf_right S (signTwisted_le_signTwisted_domRestrict _)
    have := Submodule.finiteDimensional_of_le h₁
    have := Submodule.finiteDimensional_of_le h₂
    have hdisj : signTwisted K j χ ⊓ S ⊓ (signTwisted K j (χ + ι) ⊓ S) = ⊥ :=
      ((disjoint_signTwisted_add hι).mono inf_le_left inf_le_left).eq_bot
    rw [hset, finsum_mem_pair hne, signTwisted_domRestrict_ker_inf_eq_sup hS,
      ← Nat.cast_add, ← Submodule.finrank_sup_add_finrank_inf_eq, hdisj, finrank_bot, add_zero]
  · have hset : {χ : G →+ ZMod 2 | χ.domRestrict ι.ker = ψ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun χ hχ ↦ hψ ⟨χ, hχ⟩
    rw [hset, finsum_mem_empty, ZMod.natCast_eq_zero_iff_even]
    exact even_finrank_signTwisted_domRestrict_ker_inf
      (fun h ↦ IsSemireal.not_isSumSq_neg_one K h.isSumSq) hS fun χ hχ ↦ hψ ⟨χ, hχ⟩

/-- The base case: along a surjective {lean}`f`, the maps twisted by $`\chi \circ f` are those
twisted by $`\chi`, and a sign character not of this form takes the value $`1` on $`\ker f`, so only
$`0` is twisted. -/
private theorem natCast_finrank_signTwisted_comp_inf_of_surjective {S : Submodule K (A → E)}
    {f : G' →+ G} (hf : Function.Surjective f) (φ : G' →+ ZMod 2) :
    (finrank K ↥(signTwisted K (j.comp f) φ ⊓ S) : ZMod 2) =
      ∑ᶠ χ ∈ {χ : G →+ ZMod 2 | χ.comp f = φ}, (finrank K ↥(signTwisted K j χ ⊓ S) : ZMod 2) := by
  by_cases hφ : ∃ χ : G →+ ZMod 2, χ.comp f = φ
  · obtain ⟨χ, rfl⟩ := hφ
    have hset : {χ' : G →+ ZMod 2 | χ'.comp f = χ.comp f} = {χ} :=
      Set.ext fun _ ↦ AddMonoidHom.cancel_right hf
    rw [hset, finsum_mem_singleton, signTwisted_comp_of_surjective hf]
  · have hset : {χ : G →+ ZMod 2 | χ.comp f = φ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun χ hχ ↦ hφ ⟨χ, hχ⟩
    -- If `φ` vanished on `ker f`, it would factor through `f`.
    obtain ⟨g, hg, hφg⟩ : ∃ g, f g = 0 ∧ φ g = 1 := by
      by_contra! h
      exact hφ ⟨AddMonoidHom.liftOfRightInverse f _ (Function.rightInverse_surjInv hf)
        ⟨φ, fun g hg ↦ by_contra fun hne ↦ h g hg (ZMod.ne_zero_iff_eq_one.1 hne)⟩,
        AddMonoidHom.liftOfRightInverse_comp _ _ _ _⟩
    let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    have hbot : signTwisted K (j.comp f) φ ⊓ S = ⊥ := by
      refine eq_bot_iff.2 fun v hv ↦ (Submodule.mem_bot K).2 (funext fun z ↦ ?_)
      have h := hv.1 g z
      simp only [AddMonoidHom.comp_apply, hg, map_zero, add_zero, hφg, uzpow_one,
        Units.neg_smul, one_smul] at h
      exact eq_zero_of_eq_neg_of_invertible_two (R := K) h
    rw [hset, finsum_mem_empty, hbot, finrank_bot, Nat.cast_zero]

/-- The inductive step: a proper subgroup {lean}`H` of finite index lies in a subgroup $`M`, of odd
index or the kernel of a nonzero sign character, in which it has smaller index, and over which the
twisted maps of every sign character of $`M` are computed, in $`\mathbb{Z}/2`, by those of
{lean}`G`. -/
private theorem exists_le_relIndex_lt_forall_natCast_finrank_eq_finsum {S : Submodule K (A → E)}
    (hS : ∀ g, ∀ v ∈ S, (fun z ↦ v (z + j g)) ∈ S) {H : AddSubgroup G} [H.FiniteIndex]
    (hH : H ≠ ⊤) :
    ∃ M : AddSubgroup G, H ≤ M ∧ H.relIndex M < H.index ∧
      ∀ ψ : M →+ ZMod 2, FiniteDimensional K ↥(signTwisted K (j.domRestrict M) ψ ⊓ S) →
        (finrank K ↥(signTwisted K (j.domRestrict M) ψ ⊓ S) : ZMod 2) =
          ∑ᶠ χ ∈ {χ : G →+ ZMod 2 | χ.domRestrict M = ψ},
            (finrank K ↥(signTwisted K j χ ⊓ S) : ZMod 2) := by
  have hpos := AddSubgroup.FiniteIndex.index_ne_zero (H := H)
  rcases Nat.even_or_odd H.index with heven | hodd
  · obtain ⟨ι, hι, hle⟩ := AddMonoidHom.exists_ne_zero_le_ker_zmod_of_dvd_index
      (even_iff_two_dvd.1 heven)
    refine ⟨ι.ker, hle, ?_, fun ψ _ ↦ natCast_finrank_signTwisted_domRestrict_ker_inf hS hι ψ⟩
    have := AddSubgroup.relIndex_mul_index hle
    rw [AddMonoidHom.index_ker_zmod hι] at this
    omega
  · refine ⟨H, le_rfl, ?_, fun ψ _ ↦
      natCast_finrank_signTwisted_domRestrict_inf_of_odd_index hS hodd ψ⟩
    have := AddSubgroup.index_eq_one.not.2 hH
    rw [AddSubgroup.relIndex_self]
    omega

/-- The statement of {forward}`TauCeti.finrank_signTwisted_comp_inf_modEq_finsum` in
$`\mathbb{Z}/2`, by strong induction on the index {lean}`n` of the image of {lean}`f`, for every
ambient group {lean}`G`. -/
private theorem natCast_finrank_signTwisted_comp_inf_eq_finsum (n : ℕ) :
    ∀ {G : Type u} [AddCommGroup G] (j : G →+ A) {S : Submodule K (A → E)},
      (∀ g, ∀ v ∈ S, (fun z ↦ v (z + j g)) ∈ S) → ∀ f : G' →+ G, f.range.index = n → n ≠ 0 →
      ∀ φ : G' →+ ZMod 2, FiniteDimensional K ↥(signTwisted K (j.comp f) φ ⊓ S) →
      (finrank K ↥(signTwisted K (j.comp f) φ ⊓ S) : ZMod 2) =
        ∑ᶠ χ ∈ {χ : G →+ ZMod 2 | χ.comp f = φ},
          (finrank K ↥(signTwisted K j χ ⊓ S) : ZMod 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ j S hS f hn hn0 φ _
  by_cases htop : f.range = ⊤
  · exact natCast_finrank_signTwisted_comp_inf_of_surjective (AddMonoidHom.range_eq_top.1 htop) φ
  have : f.range.FiniteIndex := AddSubgroup.finiteIndex_iff.2 (hn ▸ hn0)
  obtain ⟨M, hRM, hlt, hstep⟩ := exists_le_relIndex_lt_forall_natCast_finrank_eq_finsum hS htop
  rw [hn] at hlt
  have hrel0 : f.range.relIndex M ≠ 0 := by
    have := AddSubgroup.relIndex_mul_index hRM
    rw [hn] at this
    exact left_ne_zero_of_mul (this ▸ hn0)
  -- The factorization `f = M.subtype ∘ f'`.
  set f' : G' →+ M := f.codRestrict M fun x ↦ hRM ⟨x, rfl⟩
  have hjf : (j.domRestrict M).comp f' = j.comp f := AddMonoidHom.domRestrict_comp_codRestrict ..
  have hχf : ∀ χ : G →+ ZMod 2, (χ.domRestrict M).comp f' = χ.comp f :=
    fun _ ↦ AddMonoidHom.domRestrict_comp_codRestrict ..
  have hrange : f'.range.index = f.range.relIndex M := by
    refine congrArg AddSubgroup.index (AddSubgroup.ext fun g ↦ ?_)
    simp [f', AddSubgroup.mem_addSubgroupOf, Subtype.ext_iff]
  have : f'.range.FiniteIndex := AddSubgroup.finiteIndex_iff.2 (hrange ▸ hrel0)
  have : M.FiniteIndex := AddSubgroup.finiteIndex_of_le hRM
  have hfd : FiniteDimensional K ↥(signTwisted K ((j.domRestrict M).comp f') φ ⊓ S) := by
    rwa [hjf]
  have hih := ih _ hlt (j.domRestrict M) (fun g ↦ hS g) f' hrange hrel0 φ hfd
  rw [hjf] at hih
  -- Each sign character `ψ` of `M` over `φ` has finite-dimensional twisted maps.
  have hfin : ∀ ψ ∈ {ψ : M →+ ZMod 2 | ψ.comp f' = φ},
      FiniteDimensional K ↥(signTwisted K (j.domRestrict M) ψ ⊓ S) := by
    rintro ψ (hψ : ψ.comp f' = φ)
    refine Submodule.finiteDimensional_of_le (S₂ := signTwisted K (j.comp f) φ ⊓ S)
      (inf_le_inf_right S ?_)
    rw [← hjf, ← hψ]
    exact signTwisted_le_signTwisted_comp f'
  rw [hih, finsum_mem_congr rfl fun ψ hψ ↦ hstep ψ (hfin ψ hψ), ← finsum_mem_biUnion]
  · refine finsum_mem_congr (Set.ext fun χ ↦ ?_) fun _ _ ↦ rfl
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨ψ, hψ, hχ⟩ ↦ by rw [← hχf, hχ]; exact hψ, fun h ↦ ⟨_, (hχf χ).trans h, rfl⟩⟩
  · exact fun ψ₁ _ ψ₂ _ hne ↦ Set.disjoint_left.2 fun χ (h₁ : χ.domRestrict M = ψ₁)
      (h₂ : χ.domRestrict M = ψ₂) ↦ hne (h₁.symm.trans h₂)
  · exact AddMonoidHom.finite_setOf_comp_eq f' φ
  · intro ψ _
    have : M.subtype.range.FiniteIndex := by rwa [AddSubgroup.range_subtype]
    exact (AddMonoidHom.finite_setOf_comp_eq M.subtype ψ).subset
      fun χ (hχ : χ.domRestrict M = ψ) ↦ (χ.domRestrict_eq_comp_subtype M).symm.trans hχ

/-- *Twisted maps on a finite cover.* Let {lean}`f : G' →+ G` have image of finite index, such as
the inclusion of the lattice of a finite cover of a torus, and let {lean}`S` be a submodule of
$`A \to E` invariant under the translations by {lean}`j`, such as the solutions of a
translation-invariant linear equation, over a real closed field {lean}`K` such as $`\mathbb{R}`. If
the maps of {lean}`S` twisted along $`j \circ f` by a sign character {lean}`φ` of {lean}`G'` form a
finite-dimensional space, its dimension is, modulo $`2`, the sum of the dimensions of the maps of
{lean}`S` twisted along {lean}`j` by the sign characters $`\chi` of {lean}`G` with
$`\chi \circ f = \varphi`. There are finitely many such $`\chi`
({name}`AddMonoidHom.finite_setOf_comp_eq`), possibly none. This is the kernel-level shadow of the
splitting of the flat bundle of {lean}`φ` pushed forward along the cover into the sign lines of
these $`\chi` and planes with complex holonomy. -/
theorem finrank_signTwisted_comp_inf_modEq_finsum {S : Submodule K (A → E)}
    (hS : ∀ g, ∀ v ∈ S, (fun z ↦ v (z + j g)) ∈ S) (f : G' →+ G) [f.range.FiniteIndex]
    (φ : G' →+ ZMod 2) [FiniteDimensional K ↥(signTwisted K (j.comp f) φ ⊓ S)] :
    finrank K ↥(signTwisted K (j.comp f) φ ⊓ S) ≡
      ∑ᶠ χ ∈ {χ : G →+ ZMod 2 | χ.comp f = φ}, finrank K ↥(signTwisted K j χ ⊓ S) [MOD 2] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_finsum_mem (AddMonoidHom.finite_setOf_comp_eq f φ)]
  exact natCast_finrank_signTwisted_comp_inf_eq_finsum _ j hS f rfl
    (AddSubgroup.FiniteIndex.index_ne_zero) φ inferInstance

/-- *Twisted maps on a finite cover, for a subgroup.* For a subgroup {lean}`H` of finite index, such
as the lattice of a finite cover of a torus, the maps of a translation-invariant {lean}`S` twisted
along {lean}`H` by a sign character {lean}`φ` of {lean}`H` have, when finite-dimensional, the
dimension modulo $`2` of the sum over the sign characters $`\chi` of {lean}`G` restricting to
{lean}`φ` of the dimensions of the maps of {lean}`S` twisted by $`\chi`. For {lean}`H` of odd index
this is {name}`TauCeti.finrank_signTwisted_inf_modEq_of_odd_index`, and for the kernel of a nonzero
sign character it follows from {name}`TauCeti.signTwisted_domRestrict_ker_inf_eq_sup` and
{name}`TauCeti.even_finrank_signTwisted_domRestrict_ker_inf`. -/
theorem finrank_signTwisted_domRestrict_inf_modEq_finsum
    {S : Submodule K (A → E)} (hS : ∀ g, ∀ v ∈ S, (fun z ↦ v (z + j g)) ∈ S)
    (H : AddSubgroup G) [H.FiniteIndex] (φ : H →+ ZMod 2)
    [FiniteDimensional K ↥(signTwisted K (j.domRestrict H) φ ⊓ S)] :
    finrank K ↥(signTwisted K (j.domRestrict H) φ ⊓ S) ≡
      ∑ᶠ χ ∈ {χ : G →+ ZMod 2 | χ.domRestrict H = φ},
        finrank K ↥(signTwisted K j χ ⊓ S) [MOD 2] := by
  have : H.subtype.range.FiniteIndex := by rwa [AddSubgroup.range_subtype]
  have : FiniteDimensional K ↥(signTwisted K (j.comp H.subtype) φ ⊓ S) := by
    rwa [← AddMonoidHom.domRestrict_eq_comp_subtype]
  simp_rw [AddMonoidHom.domRestrict_eq_comp_subtype]
  exact finrank_signTwisted_comp_inf_modEq_finsum hS H.subtype φ

end FiniteIndex

end TauCeti
