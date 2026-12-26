/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic

import TauCeti.RingTheory.Localization.Away.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Localization commutes with binary products of commutative semirings

If ring homomorphisms $`f_1` from $`A` to $`B_1` and $`f_2` from $`A` to $`B_2` identify $`A` with
$`B_1 \times B_2` (that is, $`x \mapsto (f_1 x, f_2 x)` is bijective), and $`M \subseteq A` is a
submonoid, then for any localizations $`S` of $`A` at $`M`, $`S_1` of $`B_1` at the image $`f_1(M)`
({name}`Submonoid.map`), and $`S_2` of $`B_2` at $`f_2(M)`, the product $`S_1 \times S_2` is itself
a localization of $`A` at $`M` ({forward}`IsLocalization.prod_of_bijective`), and hence the induced
product map $`S \to S_1 \times S_2` is bijective ({forward}`IsLocalization.bijective_prod_map`).
Specializing to $`M = \operatorname{powers}(r)` gives the corresponding result for away
localizations ({forward}`IsLocalization.Away.bijective_prod_map`).

## Main results

* {forward}`IsLocalization.prod_of_bijective`: if $`f_1` from $`A` to $`B_1` and $`f_2` from $`A` to
  $`B_2` identify $`A` with $`B_1 \times B_2`, then $`S_1 \times S_2` is a localization of $`A` at
  $`M` via the induced $`A`-algebra structure.
* {forward}`IsLocalization.bijective_prod_map`: localization at an arbitrary submonoid $`M`
  preserves binary-product decompositions of commutative semirings.
* {forward}`IsLocalization.Away.bijective_prod_map`: specialization to away localizations
  {name}`IsLocalization.Away` of $`r` and $`S`.
-/

public section

namespace IsLocalization

/-- If {lean}`f₁ : A →+* B₁` and {lean}`f₂ : A →+* B₂` identify {lean}`A` with $`B_1 \times B_2`,
and $`S_1 \times S_2` carries an {lean}`A`-algebra structure compatible with {lean}`f₁` and
{lean}`f₂`, then $`S_1 \times S_2` is a localization of {lean}`A` at {lean}`M`. -/
theorem prod_of_bijective {A B₁ B₂ S₁ S₂ : Type*} [CommSemiring A] [CommSemiring B₁]
    [CommSemiring B₂] [CommSemiring S₁] [CommSemiring S₂]
    [Algebra B₁ S₁] [Algebra B₂ S₂] [Algebra A (S₁ × S₂)]
    (M : Submonoid A) (f₁ : A →+* B₁) (f₂ : A →+* B₂)
    [IsLocalization (M.map f₁) S₁] [IsLocalization (M.map f₂) S₂]
    (hf : Function.Bijective fun x : A ↦ (f₁ x, f₂ x))
    (hmap : ∀ a : A, algebraMap A (S₁ × S₂) a =
      (algebraMap B₁ S₁ (f₁ a), algebraMap B₂ S₂ (f₂ a))) :
    IsLocalization M (S₁ × S₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    rw [hmap]
    exact Prod.isUnit_iff.mpr
      ⟨IsLocalization.map_units (M := M.map f₁) S₁ ⟨f₁ m, Submonoid.mem_map_of_mem f₁ hm⟩,
        IsLocalization.map_units (M := M.map f₂) S₂ ⟨f₂ m, Submonoid.mem_map_of_mem f₂ hm⟩⟩
  · rintro ⟨z₁, z₂⟩
    obtain ⟨⟨b₁, _, ⟨m₁, hm₁, rfl⟩⟩, h₁⟩ := IsLocalization.surj (M.map f₁) z₁
    obtain ⟨⟨b₂, _, ⟨m₂, hm₂, rfl⟩⟩, h₂⟩ := IsLocalization.surj (M.map f₂) z₂
    dsimp only at h₁ h₂
    obtain ⟨a, ha⟩ := hf.surjective (b₁ * f₁ m₂, b₂ * f₂ m₁)
    have ha₁ : f₁ a = b₁ * f₁ m₂ := congrArg Prod.fst ha
    have ha₂ : f₂ a = b₂ * f₂ m₁ := congrArg Prod.snd ha
    refine ⟨(a, ⟨m₁ * m₂, M.mul_mem hm₁ hm₂⟩), ?_⟩
    rw [hmap, hmap]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul, ha₁, map_mul, ← h₁]; ring
    · simp only [Prod.snd_mul, ha₂, map_mul, ← h₂]; ring
  · intro a b hab
    rw [hmap, hmap] at hab
    obtain ⟨⟨_, ⟨m₁, hm₁, rfl⟩⟩, hm₁_eq⟩ :=
      IsLocalization.exists_of_eq (M := M.map f₁) (congrArg Prod.fst hab)
    obtain ⟨⟨_, ⟨m₂, hm₂, rfl⟩⟩, hm₂_eq⟩ :=
      IsLocalization.exists_of_eq (M := M.map f₂) (congrArg Prod.snd hab)
    dsimp only at hm₁_eq hm₂_eq
    refine ⟨⟨m₁ * m₂, M.mul_mem hm₁ hm₂⟩, hf.injective (Prod.ext ?_ ?_)⟩
    · simpa only [map_mul, mul_assoc, mul_left_comm] using congrArg (f₁ m₂ * ·) hm₁_eq
    · simpa only [map_mul, mul_assoc] using congrArg (f₂ m₁ * ·) hm₂_eq

/-- If {lean}`f₁ : A →+* B₁` and {lean}`f₂ : A →+* B₂` identify {lean}`A` with $`B_1 \times B_2`,
then the induced map from a localization {lean}`S` of {lean}`A` at {lean}`M` to $`S_1 \times S_2`
(localizations of {lean}`B₁` at {lean}`M.map f₁` and {lean}`B₂` at {lean}`M.map f₂`) is bijective.
-/
theorem bijective_prod_map {A B₁ B₂ S S₁ S₂ : Type*} [CommSemiring A] [CommSemiring B₁]
    [CommSemiring B₂] [CommSemiring S] [CommSemiring S₁] [CommSemiring S₂]
    [Algebra A S] [Algebra B₁ S₁] [Algebra B₂ S₂]
    (M : Submonoid A) [IsLocalization M S]
    (f₁ : A →+* B₁) (f₂ : A →+* B₂)
    [IsLocalization (M.map f₁) S₁] [IsLocalization (M.map f₂) S₂]
    (hf : Function.Bijective fun x : A ↦ (f₁ x, f₂ x)) :
    Function.Bijective fun z : S ↦
      (IsLocalization.map S₁ f₁ (M.le_comap_map (f := f₁)) z,
        IsLocalization.map S₂ f₂ (M.le_comap_map (f := f₂)) z) := by
  let φ : A →+* S₁ × S₂ := ((algebraMap B₁ S₁).comp f₁).prod ((algebraMap B₂ S₂).comp f₂)
  let _ : Algebra A (S₁ × S₂) := φ.toAlgebra
  have _ : IsLocalization M (S₁ × S₂) :=
    prod_of_bijective M f₁ f₂ hf fun _ ↦ rfl
  let e : S ≃ₐ[A] S₁ × S₂ := IsLocalization.algEquiv M S (S₁ × S₂)
  have hring : (IsLocalization.map S₁ f₁ (M.le_comap_map (f := f₁))).prod
      (IsLocalization.map S₂ f₂ (M.le_comap_map (f := f₂))) = e.toRingHom :=
    IsLocalization.ringHom_ext M (RingHom.ext fun a ↦ Prod.ext
      (by simp [e, φ, RingHom.algebraMap_toAlgebra])
      (by simp [e, φ, RingHom.algebraMap_toAlgebra]))
  have heq : (fun z : S ↦ (IsLocalization.map S₁ f₁ (M.le_comap_map (f := f₁)) z,
      IsLocalization.map S₂ f₂ (M.le_comap_map (f := f₂)) z)) = e :=
    funext fun z ↦ RingHom.congr_fun hring z
  rw [heq]
  exact e.bijective

/-- Specialization of {name}`IsLocalization.bijective_prod_map` to away localizations: if
{lean}`f₁ : A →+* B₁` and {lean}`f₂ : A →+* B₂` identify {lean}`A` with $`B_1 \times B_2`, then the
induced map $`S \to S_1 \times S_2` on localizations away from {lean}`r`, {lean}`f₁ r`, {lean}`f₂ r`
is bijective. -/
theorem Away.bijective_prod_map {A B₁ B₂ S S₁ S₂ : Type*} [CommSemiring A] [CommSemiring B₁]
    [CommSemiring B₂] [CommSemiring S] [CommSemiring S₁] [CommSemiring S₂]
    [Algebra A S] [Algebra B₁ S₁] [Algebra B₂ S₂]
    (r : A) [IsLocalization.Away r S]
    (f₁ : A →+* B₁) (f₂ : A →+* B₂)
    [IsLocalization.Away (f₁ r) S₁] [IsLocalization.Away (f₂ r) S₂]
    (hf : Function.Bijective fun x : A ↦ (f₁ x, f₂ x)) :
    Function.Bijective fun z : S ↦
      (IsLocalization.Away.map S S₁ f₁ r z, IsLocalization.Away.map S S₂ f₂ r z) := by
  simpa only [Away.map_eq_map] using IsLocalization.bijective_prod_map (Submonoid.powers r) f₁ f₂ hf

end IsLocalization
