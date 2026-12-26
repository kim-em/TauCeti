/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Dimension.LinearMap
import TauCeti.LinearAlgebra.Dimension.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The coboundary linear map of a representation

For a representation $`\rho` ({name}`Representation`) of a monoid $`\Gamma` on an $`R`-module
$`T`, this file defines the $`R`-linear coboundary map {forward}`Representation.coboundary`,
$`T \to_R (\Gamma \to T)`, $`x \mapsto (g \mapsto \rho(g)(x) - x)`, establishes its $`1`-cocycle law
({forward}`Representation.coboundary_apply_mul`), relates its kernel to
{name}`Representation.invariants` of $`\rho` and its values to Mathlib's
{name}`groupCohomology.d₀₁` of {name}`Rep.of` $`\rho`, and derives the torsion-modulo-coboundaries
criterion {forward}`Representation.exists_coboundary_eq_smul_of_rank_eq` and evaluation vanishing
{forward}`Representation.apply_eq_zero_of_coboundary_injective_of_rank_eq` from
{name}`LinearMap.exists_smul_mem_range_of_rank_eq`.

## Provenance

{forward}`Representation.exists_coboundary_eq_smul_of_rank_eq` and
{forward}`Representation.apply_eq_zero_of_coboundary_injective_of_rank_eq` are adapted and
generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/BlochKato.lean][BlochKato]
(the source's lemma New.Period.IsPotentiallyCrystalline.exists\_coboundary\_eq\_smul,
the source's lemma New.Period.crysCocycles.apply\_eq\_zero\_of\_cyclotomicGp).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[BlochKato]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/BlochKato.lean
-/

public section

namespace Representation

section Basic

variable {R Γ T : Type*} [Semiring R] [Monoid Γ] [AddCommGroup T] [Module R T]

/-- The {lean}`R`-linear coboundary map $`x \mapsto (g \mapsto \rho(g)(x) - x)` associated to a
representation {lean}`ρ : Representation R Γ T`. -/
def coboundary (ρ : Representation R Γ T) : T →ₗ[R] Γ → T where
  toFun x g := ρ g x - x
  map_add' x y := funext fun g ↦ by simp only [map_add, Pi.add_apply]; abel
  map_smul' r x := funext fun g ↦ by simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_sub]

/-- Evaluating {lean}`ρ.coboundary` on $`x : T` and $`g : \Gamma`. -/
@[simp]
theorem coboundary_apply (ρ : Representation R Γ T) (x : T) (g : Γ) :
    ρ.coboundary x g = ρ g x - x := by
  rfl

/-- Coboundaries for {lean}`ρ.comp φ` are the pullbacks of coboundaries for {lean}`ρ`. -/
theorem coboundary_comp_apply {Γ' : Type*} [Monoid Γ'] (ρ : Representation R Γ T) (φ : Γ' →* Γ)
    (x : T) (g' : Γ') :
    Representation.coboundary (ρ.comp φ) x g' = ρ.coboundary x (φ g') := by
  simp [coboundary_apply]

/-- Pullback along a surjective monoid homomorphism {lean}`φ : Γ' →* Γ` preserves and reflects
coboundaries. -/
theorem comp_mem_range_coboundary_iff {Γ' : Type*} [Monoid Γ'] (ρ : Representation R Γ T)
    {φ : Γ' →* Γ} (hφ_surj : Function.Surjective φ) {c : Γ → T} :
    c ∘ φ ∈ LinearMap.range (Representation.coboundary (ρ.comp φ)) ↔
      c ∈ LinearMap.range ρ.coboundary := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, funext fun g ↦ ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, funext fun g' ↦ ?_⟩⟩
  · obtain ⟨g', rfl⟩ := hφ_surj g
    simpa only [coboundary_comp_apply, Function.comp_apply] using congrFun hx g'
  · simpa only [coboundary_comp_apply, Function.comp_apply] using congrFun hx (φ g')

/-- Coboundaries commute with any scalar action on {lean}`T` that commutes with {lean}`ρ`. -/
theorem coboundary_smul {S : Type*} [DistribSMul S T] (ρ : Representation R Γ T) (s : S) (x : T)
    (hs : ∀ g : Γ, ρ g (s • x) = s • ρ g x) :
    ρ.coboundary (s • x) = s • ρ.coboundary x :=
  funext fun g ↦ by simp [hs g, smul_sub]

/-- Evaluating {lean}`ρ.coboundary` on a product satisfies the $`1`-cocycle law. -/
theorem coboundary_apply_mul (ρ : Representation R Γ T) (x : T) (g h : Γ) :
    ρ.coboundary x (g * h) = ρ g (ρ.coboundary x h) + ρ.coboundary x g := by
  simp only [coboundary_apply, map_mul, mul_apply_eq_comp, map_sub]
  abel

/-- An element $`x : T` has zero coboundary if and only if it is fixed by every $`g : \Gamma`. -/
@[simp]
theorem coboundary_eq_zero_iff (ρ : Representation R Γ T) (x : T) :
    ρ.coboundary x = 0 ↔ ∀ g : Γ, ρ g x = x := by
  simp only [funext_iff, coboundary_apply, Pi.zero_apply, sub_eq_zero]

/-- {lean}`ρ.coboundary` is injective if and only if $`0` is the only {lean}`Γ`-invariant element of
{lean}`T`. -/
theorem coboundary_injective_iff (ρ : Representation R Γ T) :
    Function.Injective ρ.coboundary ↔ ∀ x : T, (∀ g : Γ, ρ g x = x) → x = 0 := by
  simp only [injective_iff_map_eq_zero, coboundary_eq_zero_iff]

end Basic

/-- The kernel of {lean}`ρ.coboundary` is the submodule of {lean}`Γ`-invariants
{lean}`ρ.invariants`. -/
@[simp]
theorem ker_coboundary {R Γ T : Type*} [CommRing R] [Group Γ] [AddCommGroup T] [Module R T]
    (ρ : Representation R Γ T) :
    LinearMap.ker ρ.coboundary = ρ.invariants := by
  ext x
  simp [LinearMap.mem_ker, mem_invariants]

/-- For a group representation over a commutative ring, {lean}`ρ.coboundary` coincides with
Mathlib's degree-0 group cohomology differential {lean}`groupCohomology.d₀₁ (Rep.of ρ)`. -/
theorem coboundary_eq_d₀₁_hom.{u} {R Γ T : Type u} [CommRing R] [Group Γ] [AddCommGroup T]
    [Module R T] (ρ : Representation R Γ T) :
    ρ.coboundary = (groupCohomology.d₀₁ (Rep.of ρ)).hom := by
  ext x g
  rw [coboundary_apply, groupCohomology.d₀₁_hom_apply, Rep.of_ρ]

/-- If $`Z \le (\Gamma \to T)` is a finite-rank {lean}`R`-submodule
({lean}`Module.rank R Z < Cardinal.aleph0`) containing all coboundaries of {lean}`ρ`,
{lean}`ρ.coboundary` is injective, and {lean}`Module.rank R Z = Module.rank R T`, then every
$`c \in Z` is torsion modulo coboundaries: there exist $`t \ne 0` in {lean}`R` and $`x : T` such
that {lean}`fun (x : T) (t : R) => ρ.coboundary x = t • c`. -/
theorem exists_coboundary_eq_smul_of_rank_eq.{u} {Γ T : Type u} {R : Type*} [Monoid Γ] [CommRing R]
    [IsDomain R] [AddCommGroup T] [Module R T]
    (ρ : Representation R Γ T) (hinj : Function.Injective ρ.coboundary)
    {Z : Submodule R (Γ → T)} (hcob : ∀ x : T, ρ.coboundary x ∈ Z)
    (h_lt : Module.rank R Z < Cardinal.aleph0)
    (hrank : Module.rank R Z = Module.rank R T)
    {c : Γ → T} (hc : c ∈ Z) :
    ∃ t ≠ (0 : R), ∃ x : T, ρ.coboundary x = t • c := by
  let d : T →ₗ[R] Z := ρ.coboundary.codRestrict Z hcob
  have hd : Function.Injective d := (LinearMap.injective_codRestrict_iff ..).mpr hinj
  have hrange : Module.rank R (LinearMap.range d) = Module.rank R Z := by
    rw [rank_range_of_injective d hd, hrank]
  obtain ⟨t, ht, hmem⟩ := LinearMap.exists_smul_mem_range_of_rank_eq d h_lt hrange ⟨c, hc⟩
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hmem
  refine ⟨t, ht, x, ?_⟩
  have hx' := congrArg Subtype.val hx
  simpa only [d, LinearMap.codRestrict_apply, Submodule.coe_smul] using hx'

/-- If {lean}`T` is torsion-free over an integral domain {lean}`R`, {lean}`ρ.coboundary` is
injective, and $`Z \le (\Gamma \to T)` is a finite-rank {lean}`R`-submodule containing all
coboundaries with {lean}`Module.rank R Z = Module.rank R T`, then every $`c \in Z` vanishes at every
$`s : \Gamma` with {lean}`ρ s = 1`. -/
theorem apply_eq_zero_of_coboundary_injective_of_rank_eq.{u} {Γ T : Type u} {R : Type*}
    [Monoid Γ] [CommRing R] [IsDomain R] [AddCommGroup T] [Module R T] [Module.IsTorsionFree R T]
    (ρ : Representation R Γ T) (hinj : Function.Injective ρ.coboundary)
    {Z : Submodule R (Γ → T)} (hcob : ∀ x : T, ρ.coboundary x ∈ Z)
    (h_lt : Module.rank R Z < Cardinal.aleph0)
    (hrank : Module.rank R Z = Module.rank R T)
    {c : Γ → T} (hc : c ∈ Z) {s : Γ} (hρs : ρ s = 1) :
    c s = 0 := by
  obtain ⟨t, ht, x, hx⟩ := ρ.exists_coboundary_eq_smul_of_rank_eq hinj hcob h_lt hrank hc
  have hs : t • c s = 0 := by
    have := congrFun hx s
    simpa [hρs] using this.symm
  exact (smul_eq_zero.mp hs).resolve_left ht

end Representation
