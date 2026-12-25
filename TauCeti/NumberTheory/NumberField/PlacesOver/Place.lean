/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Place
public import TauCeti.NumberTheory.NumberField.PlacesOver.InfinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.PlacesOver.Relative

import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace
import scripts.DocRoles

set_option doc.verso true

/-!
# Places as normalised absolute values, compared with infinite and finite places

A place of a field $`L` of characteristic zero is a $`\mathbb{Q}`-normalised absolute value
({name}`AbsoluteValue.Place` of $`L`). This file compares the places with Mathlib's two types of
places.

* *Infinite places.* For any field $`L` of characteristic zero, the infinite places of $`L` ($`w`
  not {name}`IsNonarchimedean`) are exactly the underlying absolute values of Mathlib's
  {name}`NumberField.InfinitePlace` of $`L`: every infinite place of $`L` restricts to the real
  absolute value on $`\mathbb{Q}` ({name}`NumberField.InfinitePlace.under_rat`), and an absolute
  value of $`L` lying over the real absolute value of $`\mathbb{Q}` is an infinite place of $`L`
  (Tau Ceti's {name}`NumberField.isInfinitePlace_iff_of_liesOver`). This gives the bijection
  {forward}`AbsoluteValue.Place.infinitePlaceEquiv`, and every infinite place of $`L` is
  $`x \mapsto \|\varphi x\|` for an embedding $`\varphi`, a ring homomorphism from $`L` to
  $`\mathbb{C}` ({forward}`AbsoluteValue.Place.exists_forall_apply_eq_norm`).
* *Finite places.* For a number field $`K`, Mathlib's {name}`NumberField.FinitePlace` of $`K` is
  normalised by the absolute norm of its prime, not on $`\mathbb{Q}`. Its local-degree root over
  $`\mathbb{Q}` ({name}`NumberField.FinitePlace.relativeAbsValue`) is a place
  ({forward}`NumberField.FinitePlace.toPlace`), and every finite place of $`K` arises in this way
  from exactly one finite place of $`K` ({forward}`AbsoluteValue.Place.finitePlaceEquiv`), by the
  classification of the absolute values over a finite place of $`\mathbb{Q}`
  ({name}`NumberField.existsUnique_finitePlace_rpow_inv_eq_of_liesOver`).

## Main definitions

* {forward}`NumberField.InfinitePlace.toPlace`, {forward}`NumberField.FinitePlace.toPlace`: the
  place attached to an infinite or a finite place.
* {forward}`AbsoluteValue.Place.infinitePlaceEquiv`: the infinite places of a field $`L` of
  characteristic zero correspond to {name}`NumberField.InfinitePlace` of $`L`.
* {forward}`AbsoluteValue.Place.finitePlaceEquiv`: the finite places of a number field $`K`
  correspond to {name}`NumberField.FinitePlace` of $`K`.

## References

* J. Neukirch, _Algebraic Number Theory_, Springer, 1999, Ch. II, §§3 and 8.
* E. Bombieri and W. Gubler, _Heights in Diophantine Geometry_, Cambridge University Press, 2006,
  §1.3.
-/

public section

open AbsoluteValue IsDedekindDomain Rat.HeightOneSpectrum

open scoped NumberField

namespace NumberField

/-! ### Infinite places -/

namespace InfinitePlace

variable {L : Type*} [Field L] [CharZero L]

/-- The place underlying an infinite place. -/
def toPlace (v : InfinitePlace L) : Place L :=
  ⟨v.val, by rw [under_rat]; exact .real⟩

@[simp]
theorem val_toPlace (v : InfinitePlace L) : v.toPlace.val = v.val := (rfl)

theorem toPlace_injective : Function.Injective (toPlace : InfinitePlace L → Place L) :=
  fun _ _ h ↦ Subtype.ext <| by rw [← Place.val_inj, val_toPlace, val_toPlace] at h; exact h

/-- The place underlying an infinite place is archimedean. -/
theorem not_isNonarchimedean_toPlace (v : InfinitePlace L) : ¬ IsNonarchimedean v.toPlace.val :=
  v.not_isNonarchimedean

end InfinitePlace

end NumberField

namespace AbsoluteValue.Place

open NumberField

variable {L : Type*} [Field L] [CharZero L]

/-- A place of {lean}`L` is an infinite place of {lean}`L` exactly when it is archimedean. -/
theorem isInfinitePlace_iff (w : Place L) : IsInfinitePlace w.val ↔ ¬ IsNonarchimedean w.val := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨v, hv⟩ := (NumberField.isInfinitePlace_iff w.val).mp h
    exact hv ▸ v.not_isNonarchimedean
  · have hreal : Rat.infinitePlace.val = Rat.AbsoluteValue.real := by
      ext q
      rw [← InfinitePlace.coe_apply, Rat.infinitePlace_apply, Rat.AbsoluteValue.real_eq_abs,
        Rat.cast_abs]
    rw [isInfinitePlace_iff_of_liesOver (w.val.under ℚ) w.val, w.not_isNonarchimedean_iff.mp h,
      ← hreal]
    exact Rat.infinitePlace.isInfinitePlace

variable (L) in
/-- *Infinite places.* The archimedean places of a field {lean}`L` of characteristic zero correspond
to Mathlib's infinite places of {lean}`L`, with the same underlying absolute values. -/
noncomputable def infinitePlaceEquiv :
    {w : Place L // ¬ IsNonarchimedean w.val} ≃ InfinitePlace L where
  toFun w := ⟨w.val.val, (isInfinitePlace_iff w.val).mpr w.property⟩
  invFun v := ⟨v.toPlace, v.not_isNonarchimedean_toPlace⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem val_infinitePlaceEquiv_apply (w : {w : Place L // ¬ IsNonarchimedean w.val}) :
    (infinitePlaceEquiv L w).val = w.val.val := (rfl)

@[simp]
theorem infinitePlaceEquiv_symm_apply (v : InfinitePlace L) :
    ((infinitePlaceEquiv L).symm v).val = v.toPlace := (rfl)

/-- An infinite place is the place underlying the Mathlib infinite place it corresponds to. -/
@[simp]
theorem toPlace_infinitePlaceEquiv (w : {w : Place L // ¬ IsNonarchimedean w.val}) :
    (infinitePlaceEquiv L w).toPlace = w.val := (rfl)

/-- The infinite place corresponding to an infinite place {lean}`w` has the values of {lean}`w`. -/
@[simp]
theorem infinitePlaceEquiv_apply (w : {w : Place L // ¬ IsNonarchimedean w.val}) (x : L) :
    infinitePlaceEquiv L w x = w.val x := by
  rw [InfinitePlace.coe_apply, val_infinitePlaceEquiv_apply, coe_apply]

/-- An infinite place {lean}`w` with $`w x = \|\varphi x\|` for all $`x` is the place underlying
{lean}`NumberField.InfinitePlace.mk φ`. -/
theorem eq_toPlace_mk {w : Place L} {φ : L →+* ℂ} (hφ : ∀ x, w x = ‖φ x‖) :
    w = (InfinitePlace.mk φ).toPlace :=
  Place.ext fun x ↦ by
    rw [hφ, coe_apply, InfinitePlace.val_toPlace, ← InfinitePlace.coe_apply, InfinitePlace.apply]

/-- An infinite place {lean}`w` with $`w x = \|\varphi x\|` for all $`x` corresponds to
{lean}`NumberField.InfinitePlace.mk φ`. -/
theorem infinitePlaceEquiv_eq_mk {w : Place L} (hw : ¬ IsNonarchimedean w.val) {φ : L →+* ℂ}
    (hφ : ∀ x, w x = ‖φ x‖) : infinitePlaceEquiv L ⟨w, hw⟩ = InfinitePlace.mk φ :=
  InfinitePlace.ext _ _ fun x ↦ by rw [infinitePlaceEquiv_apply, InfinitePlace.apply, hφ]

/-- *Infinite places are given by complex embeddings.* Every infinite place {lean}`w` of {lean}`L`
is $`x \mapsto \|\varphi x\|` for an embedding $`\varphi`, a ring homomorphism from $`L` to
$`\mathbb{C}`, unique up to complex conjugation ({name}`NumberField.InfinitePlace.mk_eq_iff`). -/
theorem exists_forall_apply_eq_norm (w : Place L) (hw : ¬ IsNonarchimedean w.val) :
    ∃ φ : L →+* ℂ, ∀ x, w x = ‖φ x‖ :=
  ⟨(infinitePlaceEquiv L ⟨w, hw⟩).embedding, fun x ↦ by
    rw [InfinitePlace.norm_embedding_eq, infinitePlaceEquiv_apply]⟩

/-- The infinite place of {lean}`K` below the infinite place of {lean}`L` corresponding to {lean}`w`
corresponds to the restriction of {lean}`w` to {lean}`K`. -/
theorem comap_infinitePlaceEquiv {K : Type*} [Field K] [CharZero K] [Algebra K L] (w : Place L)
    (hw : ¬ IsNonarchimedean w.val) :
    (infinitePlaceEquiv L ⟨w, hw⟩).comap (algebraMap K L) =
      infinitePlaceEquiv K ⟨w.under K, not_isNonarchimedean_under K hw⟩ :=
  InfinitePlace.ext _ _ fun x ↦ by
    rw [InfinitePlace.comap_apply, infinitePlaceEquiv_apply, infinitePlaceEquiv_apply, under_apply]

end AbsoluteValue.Place

namespace NumberField

/-- Mathlib's action of the Galois group on the infinite places agrees with the action on
places. -/
@[simp]
theorem InfinitePlace.toPlace_smul {k L : Type*} [Field k] [Field L] [CharZero L] [Algebra k L]
    (σ : L ≃ₐ[k] L) (v : InfinitePlace L) : (σ • v).toPlace = σ • v.toPlace :=
  Place.val_injective <| AbsoluteValue.ext fun x ↦ by
    simp [← coe_apply, AlgEquiv.smul_def, AlgEquiv.aut_inv]

/-! ### Finite places -/

namespace FinitePlace

variable {K : Type*} [Field K] [NumberField K]

/-- The local-degree root over $`\mathbb{Q}` of a finite place restricts to a $`p`-adic absolute
value on $`\mathbb{Q}`. -/
theorem isStandard_under_relativeAbsValue (v : FinitePlace K) :
    Rat.AbsoluteValue.IsStandard ((v.relativeAbsValue ℚ).under ℚ) := by
  have : Fact (primesEquiv (v.under ℚ).maximalIdeal : ℕ).Prime :=
    ⟨(primesEquiv (v.under ℚ).maximalIdeal).property⟩
  rw [LiesOver.under_eq (v.relativeAbsValue ℚ) (v.under ℚ).val, val_eq_padic]
  exact .padic _

/-- The place attached to a finite place {lean}`v` of a number field: its local-degree root over
$`\mathbb{Q}`, $`x \mapsto v(x)^{(e f)^{-1}}`, which restricts to a $`p`-adic absolute value on
$`\mathbb{Q}`. -/
noncomputable def toPlace (v : FinitePlace K) : Place K :=
  ⟨v.relativeAbsValue ℚ, v.isStandard_under_relativeAbsValue⟩

@[simp]
theorem val_toPlace (v : FinitePlace K) : v.toPlace.val = v.relativeAbsValue ℚ := (rfl)

/-- The place attached to a finite place is equivalent to it. -/
theorem isEquiv_toPlace (v : FinitePlace K) : v.val.IsEquiv v.toPlace.val :=
  v.isEquiv_relativeAbsValue

/-- The place attached to a finite place is nonarchimedean. -/
theorem isNonarchimedean_toPlace (v : FinitePlace K) : IsNonarchimedean v.toPlace.val :=
  (isNonarchimedean_iff_of_liesOver (v.relativeAbsValue ℚ) (v.under ℚ).val).mpr (v.under ℚ).add_le

theorem toPlace_injective : Function.Injective (toPlace : FinitePlace K → Place K) :=
  fun _ _ h ↦ relativeAbsValue_injective (congrArg Subtype.val h)

/-- Every nonarchimedean place of a number field is the place attached to a finite place. -/
theorem exists_toPlace_eq {w : Place K} (hw : IsNonarchimedean w.val) :
    ∃ v : FinitePlace K, v.toPlace = w := by
  obtain ⟨p, _, hp⟩ := w.isNonarchimedean_iff.mp hw
  let 𝔭 := (primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩
  have : w.val.LiesOver (FinitePlace.mk 𝔭).val :=
    ⟨hp.trans (Nat.Primes.finitePlace_mk_val_eq_padic ⟨p, Fact.out⟩).symm⟩
  obtain ⟨𝔓, -, h𝔓⟩ :=
    (existsUnique_finitePlace_rpow_inv_eq_of_liesOver (𝔭 := 𝔭) (w := w.val)).exists
  refine ⟨FinitePlace.mk 𝔓, Place.val_injective <| AbsoluteValue.ext fun y ↦ ?_⟩
  simp only [val_toPlace, relativeAbsValue_apply, localDegree_def, maximalIdeal_mk, Nat.cast_mul,
    h𝔓]

end FinitePlace

end NumberField

namespace AbsoluteValue.Place

open NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- *Finite places.* The nonarchimedean places of a number field {lean}`K` correspond to Mathlib's
finite places of {lean}`K`. A finite place $`v` corresponds to its local-degree root over
$`\mathbb{Q}`, {name}`NumberField.FinitePlace.toPlace` of $`v`, which differs from $`v` unless $`v`
has local degree one over $`\mathbb{Q}`. -/
noncomputable def finitePlaceEquiv : {w : Place K // IsNonarchimedean w.val} ≃ FinitePlace K :=
  .symm <| .ofBijective (fun v ↦ ⟨v.toPlace, v.isNonarchimedean_toPlace⟩)
    ⟨fun _ _ h ↦ FinitePlace.toPlace_injective (congrArg Subtype.val h),
      fun w ↦ (FinitePlace.exists_toPlace_eq w.property).imp fun _ h ↦ Subtype.ext h⟩

@[simp]
theorem toPlace_finitePlaceEquiv (w : {w : Place K // IsNonarchimedean w.val}) :
    (finitePlaceEquiv K w).toPlace = w.val :=
  congrArg Subtype.val ((finitePlaceEquiv K).symm_apply_apply w)

@[simp]
theorem finitePlaceEquiv_symm_apply (v : FinitePlace K) :
    ((finitePlaceEquiv K).symm v).val = v.toPlace := (rfl)

end AbsoluteValue.Place
