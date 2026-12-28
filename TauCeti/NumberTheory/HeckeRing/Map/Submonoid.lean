/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Defs
public import TauCeti.NumberTheory.HeckeRing.Associativity
public import TauCeti.NumberTheory.HeckeRing.Degree
public import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv

import TauCeti.NumberTheory.HeckeRing.LinearExtension

set_option doc.verso true

/-!
# Enlarging the ambient submonoid of a Hecke coset module

When $`\Delta_1 \le \Delta_2` are submonoids of a group $`G` and $`H_1, H_2, H_3 \le G` are held
fixed, widening $`\Delta_1` to $`\Delta_2` embeds {name}`HeckeCoset` of $`(\Delta_1, H_1, H_2)`
injectively into {name}`HeckeCoset` of $`(\Delta_2, H_1, H_2)` with the same underlying double
cosets and decomposition quotients, and any coset appearing with nonzero multiplicity in a product
of $`\Delta_1`-cosets already lies in $`\Delta_1`. Pushing combinations forward along
{name}`HeckeCoset.map` therefore gives an injective $`R`-linear map
{forward}`HeckeCosetModule.mapSubmonoid` compatible with {name}`HeckeCosetModule.mul` and an
injective ring homomorphism {forward}`HeckeCosetModule.mapSubmonoidRingHom` from {name}`HeckeRing`
of $`(\Delta_1, H, R)` to {name}`HeckeRing` of $`(\Delta_2, H, R)` (the abstract half of Proposition
3.16 of {cite "shimura1971"}[Shimura] and §2 of {cite "rhodes1999"}[Rhodes–Shemanske]).

## Main definitions and results

* {forward}`HeckeCoset.toSet_map_of_le`, {forward}`HeckeCoset.map_injective_of_le`,
  {forward}`HeckeCoset.mem_range_map_of_le_iff`: injectivity and range of {name}`HeckeCoset.map`
  along $`\Delta_1 \le \Delta_2` with the subgroups fixed.
* {forward}`HeckeCosetModule.mapSubmonoid`, {forward}`HeckeCosetModule.mapSubmonoid_mul`: the
  injective $`R`-linear pushforward intertwining {name}`HeckeCosetModule.mul`.
* {forward}`HeckeCosetModule.mapSubmonoidRingHom`: the injective ring homomorphism from
  {name}`HeckeRing` of $`(\Delta_1, H, R)` to {name}`HeckeRing` of $`(\Delta_2, H, R)`.
* {forward}`HeckeCosetModule.deg_mapSubmonoidRingHom`: it preserves the degree homomorphism.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.1–3.2.
* {cite "rhodes1999"}[J. A. Rhodes and T. R. Shemanske,
  _Rationality theorems for Hecke operators on $`\mathrm{GL}_n`_], §2.
-/

public section

open DoubleCoset

namespace HeckeCoset

variable {G : Type*} [Group G] {Δ₁ Δ₂ : Submonoid G} {H₁ H₂ : Subgroup G}

/-- Widening the ambient submonoid while keeping the left and right subgroups fixed leaves the
underlying subset $`H_1 g H_2 \subseteq G` unchanged. -/
@[simp]
theorem toSet_map_of_le (hΔ : Δ₁ ≤ Δ₂) (D : HeckeCoset Δ₁ H₁ H₂) :
    (D.map hΔ le_rfl le_rfl).toSet = D.toSet := by
  induction D using HeckeCoset.induction with | h g => simp

/-- Widening the ambient submonoid with the subgroups fixed injects {lean}`HeckeCoset Δ₁ H₁ H₂` into
{lean}`HeckeCoset Δ₂ H₁ H₂`. -/
theorem map_injective_of_le (hΔ : Δ₁ ≤ Δ₂) :
    Function.Injective (HeckeCoset.map hΔ (le_refl H₁) (le_refl H₂)) := fun D₁ D₂ h ↦
  toSet_injective (by rw [← toSet_map_of_le hΔ D₁, ← toSet_map_of_le hΔ D₂, h])

/-- For a Hecke triple $`(H_1, \Delta_1, H_2)` with $`\Delta_1 \le \Delta_2`, a double coset of
{lean}`Δ₂` lies in the image of {lean}`HeckeCoset Δ₁ H₁ H₂` if and only if its chosen representative
lies in {lean}`Δ₁`. -/
theorem mem_range_map_of_le_iff [IsHeckeTriple Δ₁ H₁ H₂] (hΔ : Δ₁ ≤ Δ₂)
    {E : HeckeCoset Δ₂ H₁ H₂} :
    E ∈ Set.range (HeckeCoset.map hΔ (le_refl H₁) (le_refl H₂)) ↔ (E.rep : G) ∈ Δ₁ := by
  refine ⟨?_, fun hE ↦ ⟨mk H₁ H₂ ⟨(E.rep : G), hE⟩,
    by rw [map_mk, mk_congr_val (Submonoid.coe_inclusion hΔ _), mk_rep]⟩⟩
  rintro ⟨D, rfl⟩
  have hmem : ((D.map hΔ le_rfl le_rfl).rep : G) ∈ doubleCoset (D.rep : G) H₁ H₂ := by
    rw [← toSet_eq_doubleCoset_rep, ← toSet_map_of_le hΔ]; exact rep_mem _
  exact IsHeckeTriple.mem_of_mem_doubleCoset D.rep.property hmem

end HeckeCoset

namespace HeckeCosetModule

open scoped HeckeCosetModule

variable {G : Type*} [Group G] {Δ₁ Δ₂ Δ₃ : Submonoid G} {H₁ H₂ H₃ H : Subgroup G}
variable (R : Type*) [Semiring R]

/-- Push finitely supported double-coset combinations forward along a submonoid inclusion
$`\Delta_1 \le \Delta_2` with the subgroups $`H_1, H_2` held fixed. -/
noncomputable def mapSubmonoid (hΔ : Δ₁ ≤ Δ₂) :
    HeckeCosetModule Δ₁ H₁ H₂ R →ₗ[R] HeckeCosetModule Δ₂ H₁ H₂ R :=
  Finsupp.lmapDomain R R (HeckeCoset.map hΔ le_rfl le_rfl)

/-- Evaluating {lean}`mapSubmonoid R hΔ f` at an embedded coset recovers {lean}`f` at the source
coset. -/
@[simp]
theorem mapSubmonoid_apply_map (hΔ : Δ₁ ≤ Δ₂) (f : HeckeCosetModule Δ₁ H₁ H₂ R)
    (D : HeckeCoset Δ₁ H₁ H₂) :
    mapSubmonoid R hΔ f (D.map hΔ le_rfl le_rfl) = f D :=
  Finsupp.mapDomain_apply_of_injective (HeckeCoset.map_injective_of_le hΔ) f D

/-- Outside the image of {lean}`HeckeCoset Δ₁ H₁ H₂`, {lean}`mapSubmonoid R hΔ f` vanishes. -/
theorem mapSubmonoid_apply_of_notMem_range (hΔ : Δ₁ ≤ Δ₂) (f : HeckeCosetModule Δ₁ H₁ H₂ R)
    {E : HeckeCoset Δ₂ H₁ H₂}
    (hE : E ∉ Set.range (HeckeCoset.map hΔ (le_refl H₁) (le_refl H₂))) :
    mapSubmonoid R hΔ f E = 0 :=
  Finsupp.mapDomain_of_notMem_range f E hE

/-- {name}`mapSubmonoid` sends each basis element {lean}`single R D b` to the mapped basis element
in {lean}`Δ₂`. -/
@[simp]
theorem mapSubmonoid_single (hΔ : Δ₁ ≤ Δ₂) (D : HeckeCoset Δ₁ H₁ H₂) (b : R) :
    mapSubmonoid R hΔ (single R D b) = single R (D.map hΔ le_rfl le_rfl) b :=
  mapDomain_single R _ D b

/-- Enlarging the ambient submonoid embeds {lean}`HeckeCosetModule Δ₁ H₁ H₂ R` injectively into
{lean}`HeckeCosetModule Δ₂ H₁ H₂ R`. -/
theorem mapSubmonoid_injective (hΔ : Δ₁ ≤ Δ₂) :
    Function.Injective (mapSubmonoid R (H₁ := H₁) (H₂ := H₂) hΔ) :=
  Finsupp.mapDomain_injective (HeckeCoset.map_injective_of_le hΔ)

/-- {name}`mapSubmonoid` acts as the identity along $`\Delta_1 \le \Delta_1`. -/
@[simp]
theorem mapSubmonoid_id : mapSubmonoid R (H₁ := H₁) (H₂ := H₂) (le_refl Δ₁) = LinearMap.id := by
  rw [mapSubmonoid, funext HeckeCoset.map_id]
  exact Finsupp.lmapDomain_id R R

/-- {name}`mapSubmonoid` is functorial along a chain $`\Delta_1 \le \Delta_2 \le \Delta_3`. -/
theorem mapSubmonoid_comp (h₁₂ : Δ₁ ≤ Δ₂) (h₂₃ : Δ₂ ≤ Δ₃) :
    (mapSubmonoid R (H₁ := H₁) (H₂ := H₂) h₂₃).comp (mapSubmonoid R h₁₂) =
      mapSubmonoid R (h₁₂.trans h₂₃) := by
  rw [mapSubmonoid, mapSubmonoid, mapSubmonoid,
    funext fun D ↦ (HeckeCoset.map_map h₁₂ le_rfl le_rfl h₂₃ le_rfl le_rfl D).symm]
  exact (Finsupp.lmapDomain_comp R R _ _).symm

/-- {name}`mapSubmonoid` preserves the multiplicative identity of a Hecke ring. -/
@[simp]
theorem mapSubmonoid_one (hΔ : Δ₁ ≤ Δ₂) : mapSubmonoid R hΔ (1 : 𝕋 Δ₁ H R) = (1 : 𝕋 Δ₂ H R) := by
  rw [one_def, one_def, mapSubmonoid_single, HeckeCoset.map_one]

/-- Pushing the structure constants at $`(D_1, D_2)` along $`\Delta_1 \le \Delta_2` yields the
structure constants at the mapped cosets. -/
theorem mapSubmonoid_structureConstants [IsHeckeTriple Δ₁ H₁ H₂] [IsHeckeTriple Δ₁ H₂ H₃]
    [IsHeckeTriple Δ₂ H₁ H₂] [IsHeckeTriple Δ₂ H₂ H₃] (hΔ : Δ₁ ≤ Δ₂)
    (D₁ : HeckeCoset Δ₁ H₁ H₂) (D₂ : HeckeCoset Δ₁ H₂ H₃) :
    mapSubmonoid R hΔ (structureConstants R H₁ H₂ H₃ D₁.rep D₂.rep) =
      structureConstants R H₁ H₂ H₃ (D₁.map hΔ le_rfl le_rfl).rep
        (D₂.map hΔ le_rfl le_rfl).rep := by
  ext E
  by_cases hE : E ∈ Set.range (HeckeCoset.map hΔ (le_refl H₁) (le_refl H₃))
  · obtain ⟨D, rfl⟩ := hE
    rw [mapSubmonoid_apply_map, structureConstants_apply, structureConstants_apply,
      HeckeCoset.multiplicity_map_rep hΔ le_rfl le_rfl le_rfl D₁ D₂ D]
  · rw [mapSubmonoid_apply_of_notMem_range R hΔ _ hE, structureConstants_apply,
      multiplicity_doubleCoset_congr_first H₁ H₂ H₃ _ _
        (HeckeCoset.rep_map_mem_doubleCoset hΔ le_rfl le_rfl D₁),
      multiplicity_doubleCoset_congr_second H₁ H₂ H₃ _ _
        (HeckeCoset.rep_map_mem_doubleCoset hΔ le_rfl le_rfl D₂)]
    suffices hm : multiplicity H₁ H₂ H₃ (D₁.rep : G) (D₂.rep : G) (E.rep : G) = 0 by
      rw [hm, Nat.cast_zero]
    by_contra hne
    obtain ⟨w, hw, k, hk, hEq⟩ := mem_doubleCoset.mp (multiplicity_ne_zero_iff.mp hne)
    have : IsHeckeTriple Δ₁ H₁ H₃ := IsHeckeTriple.trans (H₂ := H₂)
    exact hE ((HeckeCoset.mem_range_map_of_le_iff hΔ).mpr (hEq ▸
      Δ₁.mul_mem (Δ₁.mul_mem (IsHeckeTriple.mem_of_mem_doubleCoset D₁.rep.property hw)
          D₂.rep.property)
        (IsHeckeTriple.mem_of_mem_right H₂ hk)))

/-- {name}`mapSubmonoid` intertwines the bimodule convolution product {name}`HeckeCosetModule.mul`.
-/
theorem mapSubmonoid_mul [IsHeckeTriple Δ₁ H₁ H₂] [IsHeckeTriple Δ₁ H₂ H₃]
    [IsHeckeTriple Δ₂ H₁ H₂] [IsHeckeTriple Δ₂ H₂ H₃] (hΔ : Δ₁ ≤ Δ₂)
    (f : HeckeCosetModule Δ₁ H₁ H₂ R) (g : HeckeCosetModule Δ₁ H₂ H₃ R) :
    mapSubmonoid R hΔ (mul R f g) = mul R (mapSubmonoid R hΔ f) (mapSubmonoid R hΔ g) :=
  map_mul_of_structureConstants R hΔ le_rfl le_rfl le_rfl (mapSubmonoid R hΔ) (mapSubmonoid R hΔ)
    (mapSubmonoid R hΔ) (mapSubmonoid_single R hΔ) (mapSubmonoid_single R hΔ)
    (mapSubmonoid_structureConstants R hΔ) f g

/-- Enlarging the ambient submonoid from {lean}`Δ₁` to {lean}`Δ₂` induces an injective ring
homomorphism {lean}`𝕋 Δ₁ H R →+* 𝕋 Δ₂ H R` over any coefficient semiring {lean}`R`. -/
noncomputable def mapSubmonoidRingHom [IsHeckeTriple Δ₁ H H] [IsHeckeTriple Δ₂ H H]
    (hΔ : Δ₁ ≤ Δ₂) : 𝕋 Δ₁ H R →+* 𝕋 Δ₂ H R :=
  { (mapSubmonoid R hΔ).toAddMonoidHom with
    map_one' := mapSubmonoid_one R hΔ
    map_mul' := mapSubmonoid_mul R hΔ }

/-- {name}`mapSubmonoidRingHom` coerces to {name}`mapSubmonoid`. -/
-- Deliberately not `@[simp]`: rewriting `⇑(mapSubmonoidRingHom …)` to a `LinearMap` prevents
-- generic ring-homomorphism simp lemmas (`map_mul`, `map_one`) from firing.
theorem coe_mapSubmonoidRingHom [IsHeckeTriple Δ₁ H H] [IsHeckeTriple Δ₂ H H] (hΔ : Δ₁ ≤ Δ₂) :
    ⇑(mapSubmonoidRingHom R (H := H) hΔ) = mapSubmonoid R hΔ := (rfl)

/-- {name}`mapSubmonoidRingHom` sends a basis element {lean}`single R D b` to the mapped basis
element. -/
@[simp]
theorem mapSubmonoidRingHom_single [IsHeckeTriple Δ₁ H H] [IsHeckeTriple Δ₂ H H]
    (hΔ : Δ₁ ≤ Δ₂) (D : HeckeCoset Δ₁ H H) (b : R) :
    mapSubmonoidRingHom R hΔ (single R D b) = single R (D.map hΔ le_rfl le_rfl) b :=
  mapSubmonoid_single R hΔ D b

/-- {name}`mapSubmonoidRingHom` is injective. -/
theorem mapSubmonoidRingHom_injective [IsHeckeTriple Δ₁ H H] [IsHeckeTriple Δ₂ H H]
    (hΔ : Δ₁ ≤ Δ₂) : Function.Injective (mapSubmonoidRingHom R (H := H) hΔ) :=
  mapSubmonoid_injective R hΔ

/-- {name}`mapSubmonoidRingHom` along $`\Delta_1 \le \Delta_1` is the identity ring homomorphism. -/
@[simp]
theorem mapSubmonoidRingHom_id [IsHeckeTriple Δ₁ H H] :
    mapSubmonoidRingHom R (H := H) (le_refl Δ₁) = RingHom.id (𝕋 Δ₁ H R) :=
  RingHom.ext fun f ↦ DFunLike.congr_fun (mapSubmonoid_id R) f

/-- {name}`mapSubmonoidRingHom` is functorial along $`\Delta_1 \le \Delta_2 \le \Delta_3`. -/
theorem mapSubmonoidRingHom_comp [IsHeckeTriple Δ₁ H H] [IsHeckeTriple Δ₂ H H]
    [IsHeckeTriple Δ₃ H H] (h₁₂ : Δ₁ ≤ Δ₂) (h₂₃ : Δ₂ ≤ Δ₃) :
    (mapSubmonoidRingHom R (H := H) h₂₃).comp (mapSubmonoidRingHom R h₁₂) =
      mapSubmonoidRingHom R (h₁₂.trans h₂₃) :=
  RingHom.ext fun f ↦ DFunLike.congr_fun (mapSubmonoid_comp R h₁₂ h₂₃) f

/-- *{name}`mapSubmonoidRingHom` preserves the degree homomorphism*: a double coset of {lean}`Δ₁`
has the same left cosets in both Hecke triples. -/
@[simp]
theorem deg_mapSubmonoidRingHom [IsHeckeTriple Δ₁ H H] [IsHeckeTriple Δ₂ H H] (hΔ : Δ₁ ≤ Δ₂)
    (f : 𝕋 Δ₁ H R) :
    LeftCosetModule.deg Δ₂ H R (mapSubmonoidRingHom R hΔ f) = LeftCosetModule.deg Δ₁ H R f := by
  induction f using induction_linear with
  | h0 => simp only [map_zero]
  | hadd _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | hsingle D a =>
    induction D using HeckeCoset.induction with
    | h g =>
      rw [mapSubmonoidRingHom_single, HeckeCoset.map_mk, LeftCosetModule.deg_single,
        LeftCosetModule.deg_single, HeckeCoset.degree_mk, HeckeCoset.degree_mk,
        Submonoid.coe_inclusion]

end HeckeCosetModule

end
