/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Quotient
public import TauCeti.RingTheory.Ideal.ArtinRees
import scripts.DocRoles

set_option doc.verso true

/-!
# Artin–Rees for kernels of a two-term complex modulo powers of an ideal

Let $`R` be a Noetherian ring, $`I` an ideal, $`d_P : P_0 \longrightarrow P_1` a map to a finite
$`R`-module and $`\varphi : (P_0 \to P_1) \longrightarrow (C_0 \to C_1)` a morphism of two-term
complexes. Reduce modulo $`I^n`, that is, extend scalars along $`R \to R / I^n`. If $`\varphi` maps
the kernel of $`d_P` onto that of $`d_C` after reduction, then every element of the reduced kernel
of $`d_C` agrees modulo $`I` with the reduction of an element of the kernel of $`d_C`, as soon as
$`n` exceeds a bound depending only on $`d_P`
({forward}`TauCeti.ArtinRees.exists_forall_exists_sub_oneTmul_mem`).

The bound is the Artin–Rees exponent of the image of $`d_P` in $`P_1`
({name}`TauCeti.ArtinRees.exists_controlled_lift`): an element $`y` of $`P_0` whose image under
$`d_P` lies in $`I^n \cdot P_1` differs by an element of $`I \cdot P_0` from an element of the
kernel of $`d_P`.

This is the step of the theorem on formal functions used to lift sections from infinitesimal
neighbourhoods, for a complex of finite projective modules computing cohomology.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti.ArtinRees

variable {R : Type u} [CommRing R]

/-- *Artin–Rees for a two-term complex.* Let {lean}`dP : P₀ ⟶ P₁` be a map to a finite module over a
Noetherian ring and $`\varphi` a morphism from it to another two-term complex {lean}`dC : C₀ ⟶ C₁`.
There is $`c` such that for every $`n > c` the following holds, provided $`\varphi` induces a
surjection from the kernel of {lean}`dP` to that of {lean}`dC` after extension of scalars to
$`R / I^n`: every element of the kernel of {lean}`dC` modulo $`I^n` agrees, modulo {lean}`I`, with
the reduction of an element of the kernel of {lean}`dC`. -/
theorem exists_forall_exists_sub_oneTmul_mem [IsNoetherianRing R] (I : Ideal R)
    {P₀ P₁ C₀ C₁ : ModuleCat.{v} R} [Module.Finite R P₁] (dP : P₀ ⟶ P₁) (dC : C₀ ⟶ C₁)
    (φ₀ : P₀ ⟶ C₀) (φ₁ : P₁ ⟶ C₁) (w : φ₀ ≫ dC = dP ≫ φ₁) :
    ∃ c : ℕ, ∀ n : ℕ, c < n →
      (∀ z, (ModuleCat.extendScalars (Ideal.Quotient.mk (I ^ n))).map dC z = 0 →
        ∃ p, (ModuleCat.extendScalars (Ideal.Quotient.mk (I ^ n))).map dP p = 0 ∧
          (ModuleCat.extendScalars (Ideal.Quotient.mk (I ^ n))).map φ₀ p = z) →
      ∀ z, (ModuleCat.extendScalars (Ideal.Quotient.mk (I ^ n))).map dC z = 0 →
        ∃ x : C₀, dC x = 0 ∧
          z - ModuleCat.ExtendScalars.oneTmul (Ideal.Quotient.mk (I ^ n)) C₀ x ∈
            (I.map (Ideal.Quotient.mk (I ^ n)) • ⊤ : Submodule (R ⧸ I ^ n)
              ((ModuleCat.extendScalars (Ideal.Quotient.mk (I ^ n))).obj C₀)) := by
  obtain ⟨k, hk⟩ := exists_controlled_lift I (LinearMap.range dP.hom)
  refine ⟨k, fun n hn hsurj z hz ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := hsurj z hz
  obtain ⟨y, rfl⟩ := Ideal.oneTmul_mk_surjective (I ^ n) p
  rw [ModuleCat.ExtendScalars.map_oneTmul, Ideal.oneTmul_mk_eq_zero_iff] at hp
  -- `dP y` lies in `I ^ n • P₁ ⊆ I ^ (1 + k) • P₁`, so it is `dP u` for some `u ∈ I • P₀`.
  have hy : dP y ∈ (I ^ (1 + k) • ⊤ : Submodule R P₁) :=
    Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) hp
  obtain ⟨u, hu, hdu⟩ := hk dP.hom.rangeRestrict dP.hom.surjective_rangeRestrict 1
    ⟨dP y, LinearMap.mem_range_self _ _⟩ hy
  rw [pow_one] at hu
  have hdu' : dP u = dP y := congrArg Subtype.val hdu
  refine ⟨φ₀ (y - u), ?_, ?_⟩
  · rw [← ConcreteCategory.comp_apply, w, ConcreteCategory.comp_apply, map_sub, hdu', sub_self,
      map_zero]
  · rw [ModuleCat.ExtendScalars.map_oneTmul, map_sub, map_sub, sub_sub_cancel]
    exact Ideal.oneTmul_mk_mem_map_smul_top (Submodule.smul_top_le_comap_smul_top I φ₀.hom hu)

end TauCeti.ArtinRees
