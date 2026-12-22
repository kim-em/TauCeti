/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
import scripts.DocRoles

set_option doc.verso true

/-!
# The group of $`n`th power classes $`G / G^n`

For a commutative group $`G` the subgroup $`G^n` of $`n`th powers is the range of
$`\operatorname{powMonoidHom}(n)`, and this file names it together with the quotient $`G / G^n` and
the class of an element. At $`n = 2` the subgroup is Mathlib's {name}`Subgroup.square` of $`G`, by
{name}`TauCeti.square_eq_range_powMonoidHom`.

## Main definitions

* {forward}`TauCeti.powerSubgroup`: the subgroup $`G^n \le G`, whose elements are characterised as
  the $`n`th powers by {forward}`TauCeti.mem_powerSubgroup_iff`, and which is the range of
  $`\operatorname{powMonoidHom}(n)` by {forward}`TauCeti.powerSubgroup_eq_range_powMonoidHom`.
* {forward}`TauCeti.powerClassQuotient`, {forward}`TauCeti.powerClassHom`: the quotient $`G / G^n`
  and the map taking an element to its power class. It is surjective
  ({forward}`TauCeti.powerClassHom_surjective`) with kernel $`G^n`
  ({forward}`TauCeti.ker_powerClassHom`), so it presents $`G / G^n` as the quotient of $`G` by the
  $`n`th powers. For $`n = 1` the quotient is trivial.
* {forward}`Units.powerClassHom_eq_one_iff_exists_pow` tests triviality of a unit's power class by
  taking roots in the underlying monoid.
* {forward}`Subgroup.powerSubgroup_index_le`: a subgroup of index $`m` contains $`G^m`.
* {forward}`TauCeti.powerClassMap`: the map $`G / G^n \to H / H^n` induced by a homomorphism from
  $`G` to $`H`, which carries $`n`th powers to $`n`th powers. It is functorial
  ({forward}`TauCeti.powerClassMap_id`, {forward}`TauCeti.powerClassMap_comp`); for a field
  extension $`L/K` and $`f` the map from $`K^\times` to $`L^\times` it is the map of power classes
  along which Kummer theory is natural in the field.
-/

public section

namespace TauCeti

variable (G : Type*) [CommGroup G] (n : ℕ)

/-- *The subgroup of {lean}`n`th powers* $`G^n \le G`. -/
def powerSubgroup : Subgroup G :=
  (powMonoidHom n : G →* G).range

/-- The subgroup $`G^n` is the range of the {lean}`n`th power homomorphism. -/
theorem powerSubgroup_eq_range_powMonoidHom :
    powerSubgroup G n = (powMonoidHom n : G →* G).range :=
  (rfl)

/-- *The group of {lean}`n`th power classes* $`G / G^n`. -/
abbrev powerClassQuotient : Type _ :=
  G ⧸ powerSubgroup G n

/-- The quotient homomorphism $`G \to G / G^n`. -/
def powerClassHom : G →* powerClassQuotient G n :=
  QuotientGroup.mk' (powerSubgroup G n)

/-- The kernel of the power-class homomorphism is the subgroup $`G^n` of {lean}`n`th powers. -/
@[simp]
theorem ker_powerClassHom : (powerClassHom G n).ker = powerSubgroup G n :=
  QuotientGroup.ker_mk' (powerSubgroup G n)

/-- Every power class is the class of an element: {name}`powerClassHom` is surjective. -/
theorem powerClassHom_surjective : Function.Surjective (powerClassHom G n) :=
  QuotientGroup.mk'_surjective (powerSubgroup G n)

variable {G}

/-- The power-class homomorphism sends {lean}`g` to its quotient class. -/
@[simp]
theorem powerClassHom_apply (g : G) : powerClassHom G n g = QuotientGroup.mk g := by
  exact QuotientGroup.mk'_apply (powerSubgroup G n) g

/-- An element belongs to $`G^n` exactly when it is an {lean}`n`th power. -/
@[simp]
theorem mem_powerSubgroup_iff {g : G} : g ∈ powerSubgroup G n ↔ ∃ h : G, h ^ n = g := by
  rw [powerSubgroup, MonoidHom.mem_range]
  exact exists_congr fun h => by rw [powMonoidHom_apply]

/-- A unit has trivial power class exactly when its value has a {lean}`k`th root in the
underlying monoid. This includes $`k = 0`, when both sides say that the unit is one. -/
theorem _root_.Units.powerClassHom_eq_one_iff_exists_pow {M : Type*} [CommMonoid M] {k : ℕ}
    (u : Mˣ) :
    powerClassHom Mˣ k u = 1 ↔ ∃ z : M, z ^ k = u := by
  rw [← MonoidHom.mem_ker, ker_powerClassHom, powerSubgroup_eq_range_powMonoidHom,
    ← QuotientGroup.eq_one_iff, powMonoidHom_range_mk_eq_one_iff_exists_pow]

/-- *{lean}`n` kills the power classes*: every element of $`G / G^n` has {lean}`n`th power $`1`. -/
@[simp]
theorem powerClassQuotient_pow_eq_one (x : powerClassQuotient G n) : x ^ n = 1 :=
  QuotientGroup.pow_eq_one_quotient_range_powMonoidHom n x

/-- For exponent one, every element represents the same power class. -/
instance instSubsingletonPowerClassQuotientOne : Subsingleton (powerClassQuotient G 1) :=
  subsingleton_of_forall_eq 1 fun x ↦ by
    simpa only [pow_one] using powerClassQuotient_pow_eq_one 1 x

/-- *A subgroup contains the powers to the exponent of its index*: $`(G / H)` has order $`[G : H]`,
so $`g^{[G : H]} \in H` for every $`g`. When {lean}`H` has infinite index the exponent is $`0` and
the statement is trivial. -/
theorem _root_.Subgroup.powerSubgroup_index_le (H : Subgroup G) :
    powerSubgroup G H.index ≤ H := fun _ hx ↦ by
  obtain ⟨g, rfl⟩ := (mem_powerSubgroup_iff _).1 hx
  exact H.pow_index_mem g

/-! ### Functoriality -/

variable {H : Type*} [CommGroup H]

/-- A homomorphism carries {lean}`n`th powers to {lean}`n`th powers: $`G^n` lies in the preimage of
$`H^n`. -/
theorem powerSubgroup_le_comap (f : G →* H) :
    powerSubgroup G n ≤ (powerSubgroup H n).comap f := by
  rintro _ ⟨g, rfl⟩
  exact ⟨f g, (map_pow f g n).symm⟩

/-- When $`G^n` (as the range of $`\operatorname{powMonoidHom}(n)`) has finite index in {lean}`G`,
{lean}`powerSubgroup G n` has finite index in {lean}`G`, so the quotient
{lean}`powerClassQuotient G n` is finite. -/
instance instFiniteIndexPowerSubgroup {G : Type*} [CommGroup G] {n : ℕ}
    [(powMonoidHom n : G →* G).range.FiniteIndex] :
    (powerSubgroup G n).FiniteIndex :=
  powerSubgroup_eq_range_powMonoidHom G n ▸ inferInstance

/-- When $`G^n` has finite index in {lean}`G`, it has finite relative index in every subgroup
{lean}`Δ` of {lean}`G` (equivalently, {lean}`Δ` has finite index over $`\Delta \cap G^n`). -/
instance instIsFiniteRelIndexRangePowMonoidHom {G : Type*} [CommGroup G] {n : ℕ}
    [(powMonoidHom n : G →* G).range.FiniteIndex] (Δ : Subgroup G) :
    (powMonoidHom n : G →* G).range.IsFiniteRelIndex Δ :=
  Subgroup.isFiniteRelIndex_of_finiteIndex

/-- A subgroup {lean}`Δ` of {lean}`G` meeting $`G^n` in a subgroup of finite index also meets the
preimage of $`H^n` under a homomorphism {lean}`f : G →* H` in a subgroup of finite index. -/
instance _root_.MonoidHom.isFiniteRelIndex_comap_range_powMonoidHom {G H : Type*} [CommGroup G]
    [CommGroup H] (f : G →* H) (n : ℕ) (Δ : Subgroup G)
    [(powMonoidHom n : G →* G).range.IsFiniteRelIndex Δ] :
    ((powMonoidHom n : H →* H).range.comap f).IsFiniteRelIndex Δ := by
  let : (powerSubgroup G n).IsFiniteRelIndex Δ := by
    simpa only [powerSubgroup] using
      (inferInstance : (powMonoidHom n : G →* G).range.IsFiniteRelIndex Δ)
  exact Subgroup.isFiniteRelIndex_of_le_left Δ (powerSubgroup_le_comap n f)

/-- *The map of power classes* $`G / G^n \to H / H^n` induced by a homomorphism {lean}`f : G →* H`,
the class of $`g` going to the class of $`f(g)`. -/
def powerClassMap (f : G →* H) : powerClassQuotient G n →* powerClassQuotient H n :=
  QuotientGroup.map (powerSubgroup G n) (powerSubgroup H n) f (powerSubgroup_le_comap n f)

/-- {name}`powerClassMap` sends the class of {lean}`g` to the class of {lean}`f g`. -/
@[simp]
theorem powerClassMap_mk (f : G →* H) (g : G) :
    powerClassMap n f (QuotientGroup.mk g) = QuotientGroup.mk (f g) :=
  QuotientGroup.map_mk _ _ _ _ g

/-- {name}`powerClassMap` is the map of power classes compatible with {name}`powerClassHom`:
{lean}`powerClassMap n f ∘ powerClassHom G n = powerClassHom H n ∘ f`. -/
theorem powerClassMap_comp_powerClassHom (f : G →* H) :
    (powerClassMap n f).comp (powerClassHom G n) = (powerClassHom H n).comp f := by
  ext g
  simp

/-- The identity induces the identity on power classes. -/
@[simp]
theorem powerClassMap_id : powerClassMap n (MonoidHom.id G) = MonoidHom.id _ := by
  ext g
  simp

/-- The map of power classes of a composite is the composite of the maps of power classes. -/
theorem powerClassMap_comp {P : Type*} [CommGroup P] (f : G →* H) (f' : H →* P) :
    powerClassMap n (f'.comp f) = (powerClassMap n f').comp (powerClassMap n f) := by
  ext g
  simp

end TauCeti
