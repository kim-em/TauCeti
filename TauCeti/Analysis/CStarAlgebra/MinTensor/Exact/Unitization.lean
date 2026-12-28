/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Unitization
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.Nuclear

set_option doc.verso true

/-!
# Exactness and the unitization

A C⋆-algebra $`A` is exact ({name}`TauCeti.CStarAlgebra.IsExact`) if and only if its unitization
$`A^+` over $`\mathbb{C}` ({name}`Unitization`) is
({forward}`TauCeti.CStarAlgebra.isExact_unitization_iff`).

Both directions rest on the split extension $`0 \to A \to A^+ \to \mathbb{C} \to 0`. Write
$`\iota : A \to A^+` for the inclusion and $`e : A^+ \to A^+`, the map
{name}`Unitization.starMap` applied to $`0`, $`(r, a) \mapsto (r, 0)`, for the idempotent star
homomorphism through $`\mathbb{C}`. For every C⋆-algebra $`B` and every
$`x \in A^+ \otimes\min B`, the element $`x - (e \otimes 1) x` lies in the image of
$`A \otimes\min B`
({forward}`TauCeti.MinTensorProduct.sub_map_starMap_zero_mem_range`): on elementary tensors
$`a \otimes b - e(a) \otimes b = \iota(a_2) \otimes b`, where $`a_2` is the $`A`-component of
$`a`, and the image of $`A \otimes\min B` is closed. So the kernel of $`e \otimes 1` is the image
of $`A \otimes\min B`
({forward}`TauCeti.MinTensorProduct.map_starMap_zero_eq_zero_iff_mem_range`), and
$`A^+ \otimes\min B` is the sum of this image and the image of $`\mathbb{C} \otimes\min B`.

* If $`A^+` is exact, an element of the kernel of $`A \otimes\min B \to A \otimes\min (B/J)` comes
  from some $`v \in A^+ \otimes\min J`, and $`(e \otimes 1) v = 0` because $`e \circ \iota = 0`,
  so $`v` comes from $`A \otimes\min J`.
* If $`A` is exact, an element $`x` of the kernel of
  $`A^+ \otimes\min B \to A^+ \otimes\min (B/J)` splits as $`x - (e \otimes 1) x`, handled by
  exactness of $`A`, plus $`(e \otimes 1) x`, which factors through $`\mathbb{C} \otimes\min B`
  and is handled by exactness of $`\mathbb{C}` ({name}`TauCeti.CStarAlgebra.IsNuclear.isExact`).

## Main statements

* {forward}`TauCeti.MinTensorProduct.sub_map_starMap_zero_mem_range`: $`x - (e \otimes 1) x`
  comes from $`A \otimes\min B`.
* {forward}`TauCeti.MinTensorProduct.map_starMap_zero_eq_zero_iff_mem_range`: the kernel of
  $`e \otimes 1` is the image of $`A \otimes\min B`.
* {forward}`TauCeti.CStarAlgebra.IsExact.unitization`: $`A^+` is exact when $`A` is (an
  instance).
* {forward}`TauCeti.CStarAlgebra.IsExact.of_unitization`: $`A` is exact when $`A^+` is.
* {forward}`TauCeti.CStarAlgebra.isExact_unitization_iff`: $`A^+` is exact iff $`A` is.
-/

public section

noncomputable section

open TensorProduct
open scoped CStarAlgebra ComplexOrder

universe w

namespace TauCeti

namespace MinTensorProduct

open CStarTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- For every $`x \in A^+ \otimes\min B`, the element $`x - (e \otimes 1) x` comes from
$`A \otimes\min B`, where $`e`, defined as {lean}`Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)`, is the
star homomorphism $`(r, a) \mapsto (r, 0)` of $`A^+`. -/
theorem sub_map_starMap_zero_mem_range (x : MinTensorProduct (Unitization ℂ A) B) :
    x - map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)).toNonUnitalStarAlgHom
        (NonUnitalStarAlgHom.id ℂ B) x ∈
      Set.range (map (Unitization.inrNonUnitalStarAlgHom ℂ A) (NonUnitalStarAlgHom.id ℂ B)) := by
  induction x using CStarTensorProduct.induction_on with
  | hp =>
    exact (NonUnitalStarAlgHom.isClosed_setRange _).preimage
      (continuous_id.sub (map_continuous _))
  | ih t =>
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      refine ⟨of _ (a.snd ⊗ₜ b), ?_⟩
      rw [map_of_tmul, map_of_tmul, ← map_sub, NonUnitalStarAlgHom.coe_id, id_eq,
        ← TensorProduct.sub_tmul]
      congr 2
      ext <;> simp
    | add t t' ht ht' =>
      obtain ⟨u, hu⟩ := ht
      obtain ⟨u', hu'⟩ := ht'
      refine ⟨u + u', ?_⟩
      simp only [map_add, hu, hu']
      abel

/-- The kernel of $`e \otimes 1` on $`A^+ \otimes\min B` is the image of $`A \otimes\min B`, where
$`e`, defined as {lean}`Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)`, is the star homomorphism
$`(r, a) \mapsto (r, 0)` of $`A^+`. -/
theorem map_starMap_zero_eq_zero_iff_mem_range (x : MinTensorProduct (Unitization ℂ A) B) :
    map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)).toNonUnitalStarAlgHom
        (NonUnitalStarAlgHom.id ℂ B) x = 0 ↔
      x ∈ Set.range
        (map (Unitization.inrNonUnitalStarAlgHom ℂ A) (NonUnitalStarAlgHom.id ℂ B)) := by
  refine ⟨fun h ↦ by simpa [h] using sub_map_starMap_zero_mem_range x, ?_⟩
  rintro ⟨w, rfl⟩
  have heι : (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)).toNonUnitalStarAlgHom.comp
      (Unitization.inrNonUnitalStarAlgHom ℂ A) = 0 :=
    NonUnitalStarAlgHom.ext fun a ↦ by simp
  rw [map_map, heι, map_zero_left, NonUnitalStarAlgHom.zero_apply]

end MinTensorProduct

namespace CStarAlgebra

open MinTensorProduct TwoSidedIdeal.Quotient

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- If the unitization $`A^+` is exact, then so is {lean}`A`: a kernel element of
$`A \otimes\min B \to A \otimes\min (B/J)` comes from some $`v \in A^+ \otimes\min J` with
$`(e \otimes 1) v = 0`, hence from $`A \otimes\min J`. -/
theorem IsExact.of_unitization [IsExact.{w} (Unitization ℂ A)] : IsExact.{w} A := by
  set ι := Unitization.inrNonUnitalStarAlgHom ℂ A
  set e := (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)).toNonUnitalStarAlgHom
  refine isExact_iff.2 fun B _ J _ z hz ↦ ?_
  have h1 : map (NonUnitalStarAlgHom.id ℂ _) (mkStarAlgHom J)
      (map ι (NonUnitalStarAlgHom.id ℂ B) z) = 0 := by
    rw [← map_id_map_comm, hz, map_zero]
  obtain ⟨v, hv⟩ := (IsExact.exact_map (A := Unitization ℂ A) B J _).1 h1
  -- `(e ⊗ 1) v = 0`, since its image in `A⁺ ⊗min B` is `(e ⊗ 1)` of an element from `A ⊗min B`.
  have h2 : map e (NonUnitalStarAlgHom.id ℂ J) v = 0 := by
    refine map_injective_right J.starAlgHom_injective ?_
    rw [map_zero, ← map_id_map_comm, hv]
    exact (map_starMap_zero_eq_zero_iff_mem_range _).2 ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := (map_starMap_zero_eq_zero_iff_mem_range v).1 h2
  refine ⟨w, map_injective_left (φ := ι) Unitization.inr_injective ?_⟩
  rw [map_id_map_comm, hw, hv]

/-- If {lean}`A` is exact, then so is its unitization $`A^+`: a kernel element $`x` of
$`A^+ \otimes\min B \to A^+ \otimes\min (B/J)` splits as $`x - (e \otimes 1) x`, handled by
exactness of {lean}`A`, plus $`(e \otimes 1) x`, which factors through $`\mathbb{C} \otimes\min B`
and is handled by exactness of $`\mathbb{C}`. -/
instance IsExact.unitization [IsExact.{w} A] : IsExact.{w} (Unitization ℂ A) := by
  set ι := Unitization.inrNonUnitalStarAlgHom ℂ A
  set e := (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)).toNonUnitalStarAlgHom
  refine isExact_iff.2 fun B _ J _ x hx ↦ ?_
  obtain ⟨z, hz⟩ := sub_map_starMap_zero_mem_range (B := B) x
  -- Both `x` and `(e ⊗ 1) x` vanish in `A⁺ ⊗min (B/J)`, hence so does the image of `z`.
  have hqe : map (NonUnitalStarAlgHom.id ℂ _) (mkStarAlgHom J)
      (map e (NonUnitalStarAlgHom.id ℂ B) x) = 0 := by
    rw [← map_id_map_comm, hx, map_zero]
  have hqz : map (NonUnitalStarAlgHom.id ℂ A) (mkStarAlgHom J) z = 0 := by
    refine map_injective_left (φ := ι) Unitization.inr_injective ?_
    rw [map_zero, map_id_map_comm, hz, map_sub, hx, hqe, sub_zero]
  obtain ⟨z', hz'⟩ := (IsExact.exact_map (A := A) B J _).1 hqz
  set ε := (Unitization.fstStarAlgHom ℂ A).toNonUnitalStarAlgHom
  set υ := (StarAlgHom.ofId ℂ (Unitization ℂ A)).toNonUnitalStarAlgHom
  have hqw : map (NonUnitalStarAlgHom.id ℂ ℂ) (mkStarAlgHom J)
      (map ε (NonUnitalStarAlgHom.id ℂ B) x) = 0 := by
    rw [← map_id_map_comm, hx, map_zero]
  obtain ⟨w', hw'⟩ := ((IsNuclear.isExact.{w} (A := ℂ)).exact_map B J _).1 hqw
  refine ⟨map ι (NonUnitalStarAlgHom.id ℂ J) z' + map υ (NonUnitalStarAlgHom.id ℂ J) w', ?_⟩
  have hυε : υ.comp ε = e := NonUnitalStarAlgHom.ext fun a ↦ by
    ext <;> simp [υ, ε, e, Unitization.fstStarAlgHom_apply, Unitization.algebraMap_eq_inl]
  have he : map e (NonUnitalStarAlgHom.id ℂ B) x =
      map υ (NonUnitalStarAlgHom.id ℂ B) (map ε (NonUnitalStarAlgHom.id ℂ B) x) := by
    rw [MinTensorProduct.map_map, NonUnitalStarAlgHom.id_comp, hυε]
  -- The two summands lift `x - (e ⊗ 1) x` and `(e ⊗ 1) x` respectively.
  have h₁ : map (NonUnitalStarAlgHom.id ℂ _) J.starAlgHom (map ι (NonUnitalStarAlgHom.id ℂ J) z') =
      map ι (NonUnitalStarAlgHom.id ℂ B) z := by
    rw [← map_id_map_comm, hz']
  have h₂ : map (NonUnitalStarAlgHom.id ℂ _) J.starAlgHom (map υ (NonUnitalStarAlgHom.id ℂ J) w') =
      map e (NonUnitalStarAlgHom.id ℂ B) x := by
    rw [← map_id_map_comm, hw', he]
  rw [map_add, h₁, h₂, hz, sub_add_cancel]

/-- *Exactness and the unitization*: $`A^+` is exact if and only if {lean}`A` is. -/
theorem isExact_unitization_iff : IsExact.{w} (Unitization ℂ A) ↔ IsExact.{w} A :=
  ⟨fun _ ↦ .of_unitization, fun _ ↦ inferInstance⟩

end CStarAlgebra

end TauCeti
