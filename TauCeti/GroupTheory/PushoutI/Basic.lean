/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.Coprod.Factors
import scripts.DocRoles

set_option doc.verso true

/-!
# Amalgamated products: non-injective maps, centralizers, and the amalgamation of groups

Mathlib's pushout {name}`Monoid.PushoutI` is defined for an arbitrary family of homomorphisms
$`\varphi i` from $`H` to $`G i`, and {name}`Monoid.PushoutI.of_injective` shows that the factors
$`G i` embed in it when every $`\varphi i` is injective. This file records the converse obstruction:
two elements of $`H` identified by one map $`\varphi j` have the same image in the pushout, so a
factor $`G i` that embeds forces $`\varphi i` to identify them as well. In particular, if
$`\varphi i` is injective and some $`\varphi j` is not, then $`G i` does not embed in the pushout.

This is the reason the boundary maps of a graph of groups are required to be injective: for the data
of an amalgam $`A *_C B` with a non-injective map from $`C` to $`B` and an injective map from $`C`
to $`A`, the vertex group $`A` does not embed in the amalgam, and the normal form theorem fails.

For a pushout of groups along $`\varphi i` from $`C` to $`G i`, the image
$`\operatorname{base}(\varphi, c)` of an element of $`C` is also the image of $`\varphi i c` under
the inclusion of $`G i`, so the image of $`C` lies in the image of every factor. In particular, an
element of a factor $`G i` that centralizes the image of $`C` in $`G i` commutes in the pushout with
every element of the image of $`C`.

Conversely, two injective homomorphisms $`\varphi` from $`C` to $`A` and $`\psi` from $`C` to $`B`
of groups are completed to a commutative square of injective homomorphisms into a group: the
amalgamated product $`A *_C B`, in which both factors embed by the normal form theorem. This is the
amalgamation property of the class of groups. For instance, for $`n \ne 0` every element $`g` of a
group $`G` becomes an $`n`-th power in some group containing $`G`: in the dihedral group of order
$`2 \cdot n \cdot \operatorname{orderOf}(g)`, the power $`r^n` of the rotation $`r` of order
$`n \cdot \operatorname{orderOf}(g)` has the order of $`g`, and $`G` embeds in its amalgam with that
dihedral group along $`g = r^n`. For $`n = 2`, $`r^2 = [r, s]` with a reflection $`s`, so $`g` also
becomes a commutator.

## Main results

* {forward}`Monoid.PushoutI.apply_eq_apply_of_injective_of`: if $`G i` embeds in the pushout, then
  $`\varphi i` identifies every pair of elements identified by some $`\varphi j`.
* {forward}`Monoid.PushoutI.not_injective_of`: if $`\varphi i` is injective and $`\varphi j` is not,
  then $`G i` does not embed in the pushout.
* {forward}`Monoid.PushoutI.base_range_le_of_range`: the image of $`C` in the pushout lies in the
  image of every factor.
* {forward}`Monoid.PushoutI.commute_of_base_of_mem_centralizer`: an element of a factor centralizing
  the image of $`C` commutes with the image of $`C` in the pushout.
* {forward}`Monoid.PushoutI.exists_injective_comp_eq_comp`: two injective homomorphisms out of a
  group $`C` are completed to a commutative square of injective homomorphisms.
* {forward}`Monoid.PushoutI.exists_injective_pow_eq`: for $`n \ne 0`, every element of a group is an
  $`n`-th power in some group containing it.
* {forward}`Monoid.PushoutI.exists_injective_commutatorElement_eq`: every element of a group is a
  commutator in some group containing it.

## References

* J.-P. Serre, _Trees_, Chapter I, §1.1 and §1.2, Theorem 1 (the factors embed in the amalgam).
* B. H. Neumann, _Adjunction of elements to groups_, J. London Math. Soc. 18 (1943), 4–11
  (adjoining roots of elements by amalgamated products).
-/

public section

namespace Monoid.PushoutI

section Monoid

variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Monoid (G i)] [Monoid H]
  {φ : ∀ i, H →* G i} {i : ι}

/-- If the factor {lean}`G i` embeds in the pushout of the maps {lean}`(φ : (k : ι) → H →* G k)`,
then {lean}`φ i` identifies any two elements of {lean}`H` that some map {lean}`φ j` identifies: both
pairs of images are the images of the same two elements of {lean}`H` in the pushout. -/
theorem apply_eq_apply_of_injective_of (hi : Function.Injective (of (φ := φ) i)) {j : ι}
    {x y : H} (hxy : φ j x = φ j y) : φ i x = φ i y :=
  hi <| by rw [of_apply_eq_base, of_apply_eq_base, ← of_apply_eq_base φ j, hxy, of_apply_eq_base]

/-- If {lean}`φ i` is injective and some {lean}`φ j` is not, then the factor {lean}`G i` does not
embed in the pushout of the maps {lean}`(φ : (k : ι) → H →* G k)`. -/
theorem not_injective_of (hi : Function.Injective (φ i)) {j : ι}
    (hj : ¬ Function.Injective (φ j)) : ¬ Function.Injective (of (φ := φ) i) :=
  fun h => hj fun _ _ hxy => hi (apply_eq_apply_of_injective_of h hxy)

end Monoid

section Group

variable {ι : Type*} {G : ι → Type*} {C : Type*} [∀ i, Group (G i)] [Group C]
  {φ : ∀ i, C →* G i}

/-- The image of the amalgamating group in the pushout lies in the image of every factor. -/
theorem base_range_le_of_range (i : ι) : (base φ).range ≤ (of (φ := φ) i).range := by
  rintro _ ⟨c, rfl⟩
  exact ⟨φ i c, of_apply_eq_base φ i c⟩

/-- An element of a factor centralizing the image of the amalgamating group commutes in the
pushout with every element of the image of the amalgamating group. -/
theorem commute_of_base_of_mem_centralizer {i : ι} {z : G i}
    (hz : z ∈ Subgroup.centralizer (Set.range (φ i))) (c : C) :
    Commute (of (φ := φ) i z) (base φ c) := by
  rw [← of_apply_eq_base φ i]
  exact (Commute.map (Subgroup.mem_centralizer_iff.mp hz (φ i c) ⟨c, rfl⟩) (of i)).symm

end Group

section Amalgamation

universe u v w

/-- *Amalgamation of groups.* Two injective homomorphisms {lean}`φ : C →* A` and {lean}`ψ : C →* B`
of groups are completed to a commutative square by two injective homomorphisms $`\alpha` from $`A`
to $`P` and $`\beta` from $`B` to $`P` into a group $`P`, the amalgamated product $`A *_C B`. -/
theorem exists_injective_comp_eq_comp {A : Type u} {B : Type v} {C : Type w} [Group A] [Group B]
    [Group C] {φ : C →* A} {ψ : C →* B} (hφ : Function.Injective φ) (hψ : Function.Injective ψ) :
    ∃ (P : Type (max u v w)) (_ : Group P) (α : A →* P) (β : B →* P),
      Function.Injective α ∧ Function.Injective β ∧ α.comp φ = β.comp ψ := by
  let χ (i : Bool) : C →* Monoid.Coprod.Factors A B i :=
    Bool.rec (motive := fun i => C →* Monoid.Coprod.Factors A B i)
      ((MulEquiv.ulift.symm : A ≃* ULift.{v} A).toMonoidHom.comp φ)
      ((MulEquiv.ulift.symm : B ≃* ULift.{u} B).toMonoidHom.comp ψ) i
  have hχ (i : Bool) : Function.Injective (χ i) := by
    cases i
    · exact MulEquiv.ulift.symm.injective.comp hφ
    · exact MulEquiv.ulift.symm.injective.comp hψ
  refine ⟨PushoutI χ, inferInstance,
    (of (φ := χ) false).comp (MulEquiv.ulift.symm : A ≃* ULift.{v} A).toMonoidHom,
    (of (φ := χ) true).comp (MulEquiv.ulift.symm : B ≃* ULift.{u} B).toMonoidHom,
    (of_injective hχ false).comp MulEquiv.ulift.symm.injective,
    (of_injective hχ true).comp MulEquiv.ulift.symm.injective, ?_⟩
  ext c
  exact (of_apply_eq_base χ false c).trans (of_apply_eq_base χ true c).symm

open DihedralGroup Subgroup

open scoped commutatorElement

/-- For $`n \ne 0`, a group {lean}`G` embeds in a group $`P` that receives the dihedral group of
order $`2 \cdot n \cdot \operatorname{orderOf}(g)` by a homomorphism sending $`r^n` to {lean}`g`,
where {name}`r` is the rotation {lean}`r 1`, of order $`n \cdot \operatorname{orderOf}(g)`: the
amalgamated product of {lean}`G` and the dihedral group along $`g = r^n`. -/
private theorem exists_injective_dihedral {G : Type u} [Group G] {n : ℕ} (hn : n ≠ 0) (g : G) :
    ∃ (P : Type u) (_ : Group P) (ι : G →* P) (β : DihedralGroup (n * orderOf g) →* P),
      Function.Injective ι ∧ β (r 1 ^ n) = ι g := by
  have hord : orderOf g = orderOf (r 1 ^ n : DihedralGroup (n * orderOf g)) := by
    rw [orderOf_pow' _ hn, orderOf_r_one, Nat.gcd_mul_right_left,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn)]
  -- the embedding `⟨g⟩ →* D`, `g ↦ rⁿ`
  let ψ := (zpowers _).subtype.comp (zpowersMulEquivOfOrderOfEq hord).toMonoidHom
  have hψ : Function.Injective ψ := (zpowers _).subtype_injective.comp (MulEquiv.injective _)
  obtain ⟨P, _, α, β, hα, -, h⟩ := exists_injective_comp_eq_comp (zpowers g).subtype_injective hψ
  exact ⟨P, _, α, β, hα, by simpa [ψ] using (DFunLike.congr_fun h ⟨g, mem_zpowers g⟩).symm⟩

/-- For $`n \ne 0`, every element of a group {lean}`G` is an {lean}`n`-th power in a group
containing {lean}`G`: $`g = r^n` in the amalgamated product of {lean}`G` and a dihedral group along
$`g = r^n`. -/
theorem exists_injective_pow_eq {G : Type u} [Group G] {n : ℕ} (hn : n ≠ 0) (g : G) :
    ∃ (P : Type u) (_ : Group P) (ι : G →* P), Function.Injective ι ∧ ∃ a : P, a ^ n = ι g := by
  obtain ⟨P, _, ι, β, hι, h⟩ := exists_injective_dihedral hn g
  exact ⟨P, _, ι, hι, β (r 1), by rw [← map_pow, h]⟩

/-- Every element of a group {lean}`G` is a commutator in a group containing {lean}`G`:
$`g = r^2 = [r, s]` in the amalgamated product of {lean}`G` and a dihedral group along $`g = r^2`,
where $`s` is a reflection. -/
theorem exists_injective_commutatorElement_eq {G : Type u} [Group G] (g : G) :
    ∃ (P : Type u) (_ : Group P) (ι : G →* P), Function.Injective ι ∧ ∃ a b : P, ⁅a, b⁆ = ι g := by
  obtain ⟨P, _, ι, β, hι, h⟩ := exists_injective_dihedral two_ne_zero g
  have hrs : ⁅(r 1 : DihedralGroup (2 * orderOf g)), (sr 0 : DihedralGroup (2 * orderOf g))⁆ =
      r 1 ^ 2 := by
    simp only [commutatorElement_def, inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr, sq, r_mul_r]
    congr 1
    ring
  exact ⟨P, _, ι, hι, β (r 1), β (sr 0), by rw [← map_commutatorElement, hrs, h]⟩

end Amalgamation

end Monoid.PushoutI
