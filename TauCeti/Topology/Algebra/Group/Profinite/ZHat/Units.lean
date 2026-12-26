/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Units of the profinite integers

An element of the profinite integers {forward_lean (ns := TauCeti.zHat)}`Additive zHat` is a unit
exactly when all of its finite reductions are units, equivalently when all of its
$`\mathcal{l}`-adic components are units. The product decomposition of the profinite integers
therefore restricts to a topological group isomorphism between their unit group and the product of
the groups $`\mathbb{Z}_\ell^\times`.

A compatible family of characters monoid homomorphisms from $`G` to
$`(\mathbb{Z}/n\mathbb{Z})^\times` consequently assembles uniquely into a character
from $`G` to {forward_lean (ns := TauCeti.zHat)}`(Additive zHat)ˣ`. The assembled character is
continuous whenever all of its finite-level characters are continuous.

## Main definitions

* {forward}`TauCeti.zHat.unitsEquivPiPadicInt`: the topological group isomorphism
  {forward_lean (ns := TauCeti.zHat)}`(Additive zHat)ˣ ≃ₜ* ∀ ℓ : Nat.Primes, ℤ_[ℓ]ˣ`.
* {forward}`TauCeti.zHat.unitsLift`: the character into the profinite units assembled from
  compatible characters at every finite level.

## Main results

* {forward}`TauCeti.zHat.isUnit_iff_toZMod`, {forward}`TauCeti.zHat.isUnit_iff_component`: the
  finite-level and $`\mathcal{l}`-adic unit criteria.
* {forward}`TauCeti.zHat.map_toZMod_unitsLift`, {forward}`TauCeti.zHat.unitsLift_unique`: the
  characterizing property of the assembled character.
* {forward}`TauCeti.zHat.continuous_unitsLift`: continuity is detected at the finite levels.
* {forward}`TauCeti.zHat.unitsMap_toZMod_surjective`: reduction of profinite units modulo every
  positive integer $`n` is surjective onto {forward_lean}`(ZMod n)ˣ`.
* {forward}`TauCeti.zHat.surjective_of_forall_surjective_unitsMap_toZMod`: a continuous map from a
  compact space into {forward_lean (ns := TauCeti.zHat)}`(Additive zHat)ˣ` is surjective when it is
  surjective at every finite level.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, Sections 2.3 and 4.1.
-/

public section

namespace TauCeti

namespace zHat

universe u v

/-- A profinite integer is a unit exactly when each of its $`\mathcal{l}`-adic components is a unit.
-/
theorem isUnit_iff_component (a : Additive zHat.{u}) :
    IsUnit a ↔ ∀ (ℓ : ℕ) (_ : Fact ℓ.Prime), IsUnit (component ℓ a) := by
  constructor
  · exact fun ha ℓ _ ↦ ha.map (component ℓ)
  · intro h
    rw [← MulEquiv.isUnit_map ringEquivPiPadicInt.{u}, Pi.isUnit_iff]
    exact fun ℓ ↦ by simpa only [ringEquivPiPadicInt_apply] using h ℓ ⟨ℓ.property⟩

/-- A profinite integer is a unit exactly when its reduction modulo every positive integer is a
unit. -/
theorem isUnit_iff_toZMod (a : Additive zHat.{u}) :
    IsUnit a ↔ ∀ n : ℕ+, IsUnit (toZMod n a) := by
  refine ⟨fun ha n ↦ ha.map (toZMod n), fun h ↦ (isUnit_iff_component a).2 fun ℓ hℓ ↦ ?_⟩
  by_contra hunit
  have hdvd : (ℓ : ℤ_[ℓ]) ∣ component ℓ a :=
    PadicInt.norm_lt_one_iff_dvd _ |>.mp (PadicInt.not_isUnit_iff.mp hunit)
  have hz : PadicInt.toZModPow 1 (component ℓ a) = 0 :=
    (PadicInt.toZModPow_eq_zero_iff_dvd 1 _).2 (by simpa using hdvd)
  have hlevel : IsUnit (PadicInt.toZModPow 1 (component ℓ a)) := by
    rw [toZModPow_component]
    exact h _
  have : Nontrivial (ZMod (ℓ ^ 1)) :=
    ZMod.nontrivial_iff.mpr (by simpa using hℓ.out.ne_one)
  rw [hz] at hlevel
  exact not_isUnit_zero hlevel

/-- *The unit-group decomposition of the profinite integers.* The product decomposition
{lean}`Additive zHat ≃+* ∀ ℓ : Nat.Primes, ℤ_[ℓ]` restricts to an isomorphism of topological groups
on units. -/
noncomputable def unitsEquivPiPadicInt :
    (Additive zHat.{u})ˣ ≃ₜ* ∀ ℓ : Nat.Primes, ℤ_[ℓ]ˣ :=
  let e : Additive zHat.{u} ≃ₜ* (∀ ℓ : Nat.Primes, ℤ_[ℓ]) :=
    { toMulEquiv := ringEquivPiPadicInt.toMulEquiv
      continuous_toFun := continuous_ringEquivPiPadicInt
      continuous_invFun := continuous_ringEquivPiPadicInt_symm }
  (Units.mapContinuousMulEquiv e).trans ContinuousMulEquiv.piUnits

/-- The {lean}`ℓ`-adic coordinate of the unit-group decomposition is induced by
{lean}`zHat.component ℓ`. -/
@[simp]
theorem unitsEquivPiPadicInt_apply (a : (Additive zHat.{u})ˣ) (ℓ : Nat.Primes) :
    unitsEquivPiPadicInt a ℓ = Units.map (component ℓ) a := by
  rw [unitsEquivPiPadicInt, ContinuousMulEquiv.trans_apply]
  apply Units.ext
  refine (MulEquiv.val_piUnits_apply _ _).trans ?_
  rw [Units.mapContinuousMulEquiv_apply, Units.coe_map, Units.coe_map]
  exact ringEquivPiPadicInt_apply (a : Additive zHat.{u}) ℓ

/-- The {lean}`ℓ`-adic component of the inverse unit-group decomposition is the prescribed unit. -/
@[simp]
theorem component_unitsEquivPiPadicInt_symm (a : ∀ ℓ : Nat.Primes, ℤ_[ℓ]ˣ)
    (ℓ : Nat.Primes) :
    component ℓ (unitsEquivPiPadicInt.symm a : Additive zHat.{u}) = a ℓ := by
  have h := congrFun (unitsEquivPiPadicInt.apply_symm_apply a) ℓ
  rw [unitsEquivPiPadicInt_apply] at h
  exact congrArg Units.val h

section UnitsLift

variable {G : Type v} [Monoid G]
variable (χ : ∀ n : ℕ+, G →* (ZMod n)ˣ)
variable (hχ : ∀ (m n : ℕ+) (h : (n : ℕ) ∣ m) (g : G),
  ZMod.unitsMap h (χ m g) = χ n g)

include hχ

private theorem unitsCoe_compatible (g : G) (m n : ℕ+) (h : (m : ℕ) ∣ n) :
    ZMod.castHom h (ZMod m) (χ n g : ZMod n) = (χ m g : ZMod m) := by
  exact congrArg Units.val (hχ n m h g)

private noncomputable def unitsLiftValue (g : G) : Additive zHat.{u} :=
  (existsUnique_forall_toZMod_eq (fun n ↦ (χ n g : ZMod n))
    (unitsCoe_compatible χ hχ g)).exists.choose

private theorem toZMod_unitsLiftValue (g : G) (n : ℕ+) :
    toZMod n (unitsLiftValue χ hχ g) = (χ n g : ZMod n) :=
  (existsUnique_forall_toZMod_eq (fun n ↦ (χ n g : ZMod n))
    (unitsCoe_compatible χ hχ g)).exists.choose_spec n

private noncomputable def unitsLiftMonoid : G →* Additive zHat.{u} :=
  { toFun := unitsLiftValue χ hχ
    map_one' := ext_of_toZMod fun n ↦ by
      rw [toZMod_unitsLiftValue, map_one, map_one, Units.val_one]
    map_mul' := fun g g' ↦ ext_of_toZMod fun n ↦ by
      rw [toZMod_unitsLiftValue, map_mul, map_mul, toZMod_unitsLiftValue,
        toZMod_unitsLiftValue, Units.val_mul] }

private theorem unitsLiftMonoid_apply (g : G) :
    unitsLiftMonoid χ hχ g = unitsLiftValue χ hχ g := rfl

private theorem isUnit_unitsLiftMonoid (g : G) : IsUnit (unitsLiftMonoid χ hχ g) :=
  (isUnit_iff_toZMod _).2 fun n ↦ by
    simpa only [unitsLiftMonoid_apply, toZMod_unitsLiftValue] using Units.isUnit (χ n g)

/-- *Assembly of compatible finite-level characters.* A family of characters $`\chi(n)` from $`G` to
$`(\mathbb{Z}/n\mathbb{Z})^\times` compatible with reduction along divisibility assembles into a
character {lean}`G →* (Additive zHat)ˣ`, characterized by {forward}`zHat.map_toZMod_unitsLift`. -/
noncomputable def unitsLift : G →* (Additive zHat.{u})ˣ :=
  IsUnit.liftRight (unitsLiftMonoid χ hχ) (isUnit_unitsLiftMonoid χ hχ)

/-- The underlying profinite integer of the assembled character has the prescribed reduction
modulo {lean}`n`. -/
@[simp]
theorem toZMod_coe_unitsLift (n : ℕ+) (g : G) :
    toZMod n (unitsLift.{u, v} χ hχ g : Additive zHat.{u}) = (χ n g : ZMod n) := by
  rw [unitsLift, IsUnit.coe_liftRight]
  exact toZMod_unitsLiftValue χ hχ g n

/-- The reduction modulo {lean}`n` of the assembled character is its prescribed level-{lean}`n`
character. -/
@[simp]
theorem map_toZMod_unitsLift (n : ℕ+) (g : G) :
    Units.map (toZMod.{u} n) (unitsLift.{u, v} χ hχ g) = χ n g := by
  apply Units.ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass, toZMod_coe_unitsLift]

/-- The compatible finite-level reductions uniquely determine the assembled character. -/
theorem unitsLift_unique (ψ : G →* (Additive zHat.{u})ˣ)
    (hψ : ∀ (n : ℕ+) (g : G), Units.map (toZMod.{u} n) (ψ g) = χ n g) :
    ψ = unitsLift.{u, v} χ hχ := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  apply ext_of_toZMod
  intro n
  have hn := congrArg Units.val
    ((hψ n g).trans (map_toZMod_unitsLift χ hχ n g).symm)
  simp only [Units.coe_map, MonoidHom.coe_ofClass] at hn
  exact hn

/-- The assembled character is continuous whenever all of its finite-level characters are
continuous. -/
theorem continuous_unitsLift [TopologicalSpace G]
    (hcont : ∀ n : ℕ+, Continuous (χ n)) : Continuous (unitsLift.{u, v} χ hχ) := by
  apply Units.continuous_iff.mpr
  constructor
  · apply continuous_iff_forall_continuous_toZMod.mpr
    intro n
    exact (Units.continuous_val.comp (hcont n)).congr fun g ↦
      (toZMod_coe_unitsLift χ hχ n g).symm
  · apply continuous_iff_forall_continuous_toZMod.mpr
    intro n
    exact (Units.continuous_coe_inv.comp (hcont n)).congr fun g ↦ by
      simpa only [Function.comp_apply, Units.coe_map_inv, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass] using
        congrArg Units.val (congrArg Inv.inv (map_toZMod_unitsLift χ hχ n g).symm)

end UnitsLift

/-- *Reduction of profinite units modulo {lean}`n` is surjective.* Every unit of
$`\mathbb{Z}/n\mathbb{Z}` lifts to a unit of $`\hat{\mathbb{Z}}`: lifting the residue representative
$`a \in \mathbb{N}` coprime to {lean}`n` to $`a` in each $`\mathcal{l}`-adic factor with
$`\mathcal{l} \mid n` and to $`1` in all other factors produces a profinite unit reducing to it. -/
theorem unitsMap_toZMod_surjective (n : ℕ+) :
    Function.Surjective (Units.map (toZMod.{u} n).toMonoidHom) := fun v ↦ by
  classical
  let a : ℕ := (v : ZMod n).val
  have hcop : a.Coprime n := ZMod.val_coe_unit_coprime v
  have hunit (ℓ : Nat.Primes) (hℓ : (ℓ : ℕ) ∣ n) : IsUnit (a : ℤ_[ℓ]) := by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.property⟩
    exact PadicInt.isUnit_natCast_of_coprime (hcop.symm.coprime_dvd_left hℓ)
  let f : ∀ ℓ : Nat.Primes, ℤ_[ℓ]ˣ := fun ℓ ↦
    if hℓ : (ℓ : ℕ) ∣ n then (hunit ℓ hℓ).unit else 1
  refine ⟨unitsEquivPiPadicInt.symm f, Units.ext ?_⟩
  rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  refine ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd fun p k hp hk hpk ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ n := (dvd_pow_self p hk).trans hpk
  rw [cast_toZMod_eq_toZModPow_component n hpk,
    component_unitsEquivPiPadicInt_symm f ⟨p, hp⟩]
  simp only [f, hpn, ↓reduceDIte, IsUnit.unit_spec, map_natCast, a]
  rw [← ZMod.cast_natCast hpk, ZMod.natCast_zmod_val]

/-- *Surjectivity onto the profinite units is detected at the finite levels.* A continuous map
from a compact space into {lean}`(Additive zHat)ˣ` is surjective once each of its reductions onto
{forward_lean}`(ZMod n)ˣ` is surjective. -/
theorem surjective_of_forall_surjective_unitsMap_toZMod {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {f : X → (Additive zHat.{u})ˣ} (hf : Continuous f)
    (h : ∀ n : ℕ+, Function.Surjective fun x ↦ (Units.map (toZMod.{u} n) (f x) : (ZMod n)ˣ)) :
    Function.Surjective f := by
  intro a
  refine (exists_eq_of_forall_exists_toZMod_eq (Units.continuous_val.comp hf) a fun n ↦ ?_).imp
    fun x hx ↦ Units.ext hx
  obtain ⟨x, hx⟩ := h n (Units.map (toZMod.{u} n) a)
  refine ⟨x, ?_⟩
  simpa only [Function.comp_apply, Units.coe_map, MonoidHom.coe_ofClass] using
    congrArg Units.val hx

end zHat

end TauCeti
