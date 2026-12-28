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

import Mathlib.Tactic.Group
import TauCeti.NumberTheory.HeckeRing.LinearExtension

set_option doc.verso true

/-!
# Extending both subgroup and submonoid along a subgroup intersection

Suppose $`H, H', P \le G` are subgroups with $`H = H' \sqcap P`, and $`\Delta \le \Delta'` are
submonoids of $`G` with $`\Delta \le P`, such that every $`\delta' \in \Delta'` translates into
$`\Delta` on the left by $`H'` and for every $`g \in \Delta`, every left coset of
$`H' \cap g H' g^{-1}` in $`H'` meets $`H`. Then {name}`HeckeCoset.map` gives a bijection
$`\operatorname{HeckeCoset} \Delta H H \simeq \operatorname{HeckeCoset} \Delta' H' H'`, Shimura's
multiplicities agree on $`\Delta` ({name}`DoubleCoset.multiplicity_eq_of_inf`), and pushing
coefficients forward yields a ring isomorphism
$`\mathbb{T} \Delta H R \simeq_{+*} \mathbb{T} \Delta' H' R` over any semiring $`R` (the abstract
core of Proposition 3.16 of {cite "shimura1971"}[Shimura] and §2 of
{cite "rhodes1999"}[Rhodes–Shemanske]).

## Main definitions and results

* {forward}`HeckeCoset.map_bijective_of_inf`, {forward}`HeckeCoset.mapEquivOfInf`: the bijection
  $`\operatorname{HeckeCoset} \Delta H H \simeq \operatorname{HeckeCoset} \Delta' H' H'`.
* {forward}`HeckeCosetModule.mapSubgroupLinearEquiv`: the $`R`-linear equivalence
  $`\mathbb{T} \Delta H R \simeq_{R} \mathbb{T} \Delta' H' R`.
* {forward}`HeckeCosetModule.mapSubgroupRingEquiv`: the ring isomorphism
  $`\mathbb{T} \Delta H R \simeq_{+*} \mathbb{T} \Delta' H' R`.
* {forward}`HeckeCoset.degree_map_of_inf`, {forward}`HeckeCosetModule.deg_mapSubgroupRingEquiv`:
  the bijection and the ring isomorphism preserve degrees.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], Proposition 3.16.
* {cite "rhodes1999"}[J. A. Rhodes and T. R. Shemanske,
  _Rationality theorems for Hecke operators on $`\mathrm{GL}_n`_], §2.
-/

public section

open scoped Pointwise

namespace HeckeCoset

open DoubleCoset

variable {G : Type*} [Group G] {Δ Δ' : Submonoid G} {H H' P : Subgroup G}
  (hHP : H = H' ⊓ P) (hΔ : Δ ≤ Δ') (hΔP : Δ ≤ P.toSubmonoid)
  (hsurj : ∀ δ' : Δ', ∃ u ∈ H', u * (δ' : G) ∈ Δ)
  (hstab : ∀ g : Δ, ∀ u ∈ H', ∃ x ∈ H, x⁻¹ * u ∈ ConjAct.toConjAct (g : G) • H')

include hΔP hsurj hstab in
/-- Under $`H = H' \sqcap P`, $`\Delta \le \Delta'`, $`\Delta \le P`, left-coset surjectivity of
{lean}`Δ` in {lean}`Δ'` modulo {lean}`H'`, and the stabilizer condition {lean}`hstab`,
{name}`HeckeCoset.map` : {lean}`HeckeCoset Δ H H → HeckeCoset Δ' H' H'` is bijective. -/
theorem map_bijective_of_inf :
    Function.Bijective
      (HeckeCoset.map hΔ (hHP ▸ inf_le_left : H ≤ H') (hHP ▸ inf_le_left : H ≤ H')) := by
  have hmem_iff (w : G) : w ∈ H ↔ w ∈ H' ∧ w ∈ P := by rw [hHP, Subgroup.mem_inf]
  have hleP : H ≤ P := hHP ▸ inf_le_right
  refine ⟨fun D₁ D₂ hEq ↦ ?_, fun E ↦ ?_⟩
  · induction D₁ using HeckeCoset.induction with | h g₁ =>
    induction D₂ using HeckeCoset.induction with | h g₂ =>
    rw [map_mk, map_mk, eq_iff, Submonoid.coe_inclusion, Submonoid.coe_inclusion] at hEq
    obtain ⟨u₁, hu₁, u₂, hu₂, hg₁⟩ := mem_doubleCoset.mp (hEq ▸ mem_doubleCoset_self H' H' _)
    obtain ⟨x, hxH, hxu₁⟩ := hstab g₂ u₁ hu₁
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_inv,
      ConjAct.ofConjAct_toConjAct, inv_inv] at hxu₁
    set v : G := (g₂ : G)⁻¹ * (x⁻¹ * u₁) * (g₂ : G)
    have hfact : x * (g₂ : G) * (v * u₂) = (g₁ : G) := by rw [hg₁]; dsimp only [v]; group
    have hvu₂ : v * u₂ = (g₂ : G)⁻¹ * x⁻¹ * (g₁ : G) := by rw [← hfact]; group
    exact mk_eq_mk_of_mem (mem_doubleCoset.mpr ⟨x, hxH, v * u₂, (hmem_iff _).mpr
      ⟨H'.mul_mem hxu₁ hu₂,
        hvu₂ ▸ P.mul_mem (P.mul_mem (P.inv_mem (hΔP g₂.property)) (P.inv_mem (hleP hxH)))
            (hΔP g₁.property)⟩,
      hfact.symm⟩)
  · induction E using HeckeCoset.induction with | h δ' =>
    obtain ⟨u, huH', huΔ⟩ := hsurj δ'
    refine ⟨mk H H ⟨u * (δ' : G), huΔ⟩, (map_mk _ _ _ _).trans (mk_eq_mk_of_mem ?_)⟩
    rw [Submonoid.coe_inclusion]; exact mem_doubleCoset.mpr ⟨u, huH', 1, H'.one_mem, by simp⟩

include hHP hΔ hΔP hsurj hstab in
/-- The bijection {lean}`HeckeCoset Δ H H ≃ HeckeCoset Δ' H' H'` bundled as an {name}`Equiv`. -/
noncomputable def mapEquivOfInf : HeckeCoset Δ H H ≃ HeckeCoset Δ' H' H' :=
  Equiv.ofBijective _ (map_bijective_of_inf hHP hΔ hΔP hsurj hstab)

/-- {name}`mapEquivOfInf` acts via {name}`HeckeCoset.map`. -/
@[simp]
theorem mapEquivOfInf_apply (D : HeckeCoset Δ H H) :
    mapEquivOfInf hHP hΔ hΔP hsurj hstab D = D.map hΔ (hHP ▸ inf_le_left) (hHP ▸ inf_le_left) :=
  (rfl)

include hΔP hstab in
/-- Under $`H = H' \sqcap P`, $`\Delta \le P` and the stabilizer condition {lean}`hstab`,
{name}`HeckeCoset.map` preserves degrees: the decomposition quotients correspond by
{name}`decompQuotientEquivOfInf`. -/
theorem degree_map_of_inf (D : HeckeCoset Δ H H) :
    (D.map hΔ (hHP ▸ inf_le_left) (hHP ▸ inf_le_left)).degree = D.degree := by
  induction D using HeckeCoset.induction with
  | h g =>
    rw [map_mk, degree_mk, degree_mk]
    exact Nat.card_congr (decompQuotientEquivOfInf hHP (hΔP g.property) (hstab g)).symm

end HeckeCoset

namespace HeckeCosetModule

open DoubleCoset
open scoped HeckeCosetModule

variable {G : Type*} [Group G] {Δ Δ' : Submonoid G} {H H' P : Subgroup G}

section LinearEquiv

variable (R : Type*) [Semiring R] (hHP : H = H' ⊓ P) (hΔ : Δ ≤ Δ') (hΔP : Δ ≤ P.toSubmonoid)
  (hsurj : ∀ δ' : Δ', ∃ u ∈ H', u * (δ' : G) ∈ Δ)
  (hstab : ∀ g : Δ, ∀ u ∈ H', ∃ x ∈ H, x⁻¹ * u ∈ ConjAct.toConjAct (g : G) • H')

include hHP hΔ hΔP hsurj hstab in
/-- The {lean}`R`-linear equivalence {lean}`𝕋 Δ H R ≃ₗ[R] 𝕋 Δ' H' R` induced by
{name}`HeckeCoset.mapEquivOfInf`. -/
noncomputable def mapSubgroupLinearEquiv : 𝕋 Δ H R ≃ₗ[R] 𝕋 Δ' H' R :=
  Finsupp.mapDomain.linearEquiv R R (HeckeCoset.mapEquivOfInf hHP hΔ hΔP hsurj hstab)

/-- Evaluating {name}`mapSubgroupLinearEquiv` at a mapped coset recovers the source coefficient. -/
@[simp]
theorem mapSubgroupLinearEquiv_apply_map (f : 𝕋 Δ H R) (D : HeckeCoset Δ H H) :
    mapSubgroupLinearEquiv R hHP hΔ hΔP hsurj hstab f
        (D.map hΔ (hHP ▸ inf_le_left) (hHP ▸ inf_le_left)) = f D :=
  Finsupp.mapDomain_apply_of_injective
    (HeckeCoset.map_bijective_of_inf hHP hΔ hΔP hsurj hstab).1 f D

/-- {name}`mapSubgroupLinearEquiv` sends each basis element {lean}`single R D b` to the mapped basis
element. -/
@[simp]
theorem mapSubgroupLinearEquiv_single (D : HeckeCoset Δ H H) (b : R) :
    mapSubgroupLinearEquiv R hHP hΔ hΔP hsurj hstab (single R D b) =
      single R (D.map hΔ (hHP ▸ inf_le_left) (hHP ▸ inf_le_left)) b :=
  mapDomain_single R _ D b

end LinearEquiv

section RingEquiv

variable (R : Type*) [Semiring R] [IsHeckeTriple Δ H H] [IsHeckeTriple Δ' H' H']
  (hHP : H = H' ⊓ P) (hΔ : Δ ≤ Δ') (hΔP : Δ ≤ P.toSubmonoid)
  (hsurj : ∀ δ' : Δ', ∃ u ∈ H', u * (δ' : G) ∈ Δ)
  (hstab : ∀ g : Δ, ∀ u ∈ H', ∃ x ∈ H, x⁻¹ * u ∈ ConjAct.toConjAct (g : G) • H')

/-- {name}`mapSubgroupLinearEquiv` sends structure constants on {lean}`H` to structure constants on
{lean}`H'`. -/
theorem mapSubgroupLinearEquiv_structureConstants (D₁ D₂ : HeckeCoset Δ H H) :
    mapSubgroupLinearEquiv R hHP hΔ hΔP hsurj hstab (structureConstants R H H H D₁.rep D₂.rep) =
      structureConstants R H' H' H'
        (D₁.map hΔ (hHP ▸ inf_le_left) (hHP ▸ inf_le_left)).rep
        (D₂.map hΔ (hHP ▸ inf_le_left) (hHP ▸ inf_le_left)).rep := by
  ext E; obtain ⟨D, rfl⟩ := (HeckeCoset.map_bijective_of_inf hHP hΔ hΔP hsurj hstab).2 E
  rw [mapSubgroupLinearEquiv_apply_map, structureConstants_apply, structureConstants_apply,
    HeckeCoset.multiplicity_map_rep hΔ (hHP ▸ inf_le_left) (hHP ▸ inf_le_left) (hHP ▸ inf_le_left)
      D₁ D₂ D,
    multiplicity_eq_of_inf hHP (hΔP D₁.rep.property) (hΔP D₂.rep.property) (hΔP D.rep.property)
        (hstab D₁.rep)
      (hstab D₂.rep)]

/-- {name}`mapSubgroupLinearEquiv` preserves the Hecke product. -/
theorem mapSubgroupLinearEquiv_mul (f g : 𝕋 Δ H R) :
    mapSubgroupLinearEquiv R hHP hΔ hΔP hsurj hstab (f * g) =
      mapSubgroupLinearEquiv R hHP hΔ hΔP hsurj hstab f *
        mapSubgroupLinearEquiv R hHP hΔ hΔP hsurj hstab g := by
  let L := (mapSubgroupLinearEquiv R hHP hΔ hΔP hsurj hstab).toLinearMap
  exact map_mul_of_structureConstants R hΔ (hHP ▸ inf_le_left) (hHP ▸ inf_le_left)
    (hHP ▸ inf_le_left) L L L (mapSubgroupLinearEquiv_single R hHP hΔ hΔP hsurj hstab)
    (mapSubgroupLinearEquiv_single R hHP hΔ hΔP hsurj hstab)
    (mapSubgroupLinearEquiv_structureConstants R hHP hΔ hΔP hsurj hstab) f g

include hHP hΔ hΔP hsurj hstab in
/-- *Subgroup-extension isomorphism for Hecke rings* (Shimura Proposition 3.16 / Rhodes–Shemanske
§2): under $`H = H' \sqcap P`, $`\Delta \le P`, left-coset surjectivity, and {lean}`hstab`,
{name}`HeckeCoset.map` induces {lean}`𝕋 Δ H R ≃+* 𝕋 Δ' H' R` over any semiring {lean}`R`. -/
noncomputable def mapSubgroupRingEquiv : 𝕋 Δ H R ≃+* 𝕋 Δ' H' R :=
  { mapSubgroupLinearEquiv R hHP hΔ hΔP hsurj hstab with
    map_mul' := mapSubgroupLinearEquiv_mul R hHP hΔ hΔP hsurj hstab }

/-- {name}`mapSubgroupRingEquiv` coerces to {name}`mapSubgroupLinearEquiv`. -/
-- Deliberately not `@[simp]`: rewriting `⇑(mapSubgroupRingEquiv …)` to a `LinearEquiv` prevents
-- generic ring-homomorphism simp lemmas (`map_mul`, `map_one`) from firing.
theorem coe_mapSubgroupRingEquiv :
    ⇑(mapSubgroupRingEquiv R hHP hΔ hΔP hsurj hstab) =
      mapSubgroupLinearEquiv R hHP hΔ hΔP hsurj hstab := (rfl)

/-- {name}`mapSubgroupRingEquiv` sends a basis element {lean}`single R D b` to the mapped basis
element. -/
@[simp]
theorem mapSubgroupRingEquiv_single (D : HeckeCoset Δ H H) (b : R) :
    mapSubgroupRingEquiv R hHP hΔ hΔP hsurj hstab (single R D b) =
      single R (D.map hΔ (hHP ▸ inf_le_left) (hHP ▸ inf_le_left)) b :=
  mapSubgroupLinearEquiv_single R hHP hΔ hΔP hsurj hstab D b

/-- The inverse of {name}`mapSubgroupRingEquiv` sends a mapped basis element back to
{lean}`single R D b`. -/
@[simp]
theorem mapSubgroupRingEquiv_symm_single_map (D : HeckeCoset Δ H H) (b : R) :
    (mapSubgroupRingEquiv R hHP hΔ hΔP hsurj hstab).symm
        (single R (D.map hΔ (hHP ▸ inf_le_left) (hHP ▸ inf_le_left)) b) =
      single R D b :=
  (mapSubgroupRingEquiv R hHP hΔ hΔP hsurj hstab).injective (by simp)

/-- *{name}`mapSubgroupRingEquiv` preserves the degree homomorphism.* -/
@[simp]
theorem deg_mapSubgroupRingEquiv (f : 𝕋 Δ H R) :
    LeftCosetModule.deg Δ' H' R (mapSubgroupRingEquiv R hHP hΔ hΔP hsurj hstab f) =
      LeftCosetModule.deg Δ H R f := by
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp only [map_zero]
  | hadd _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | hsingle D a =>
    rw [mapSubgroupRingEquiv_single, LeftCosetModule.deg_single, LeftCosetModule.deg_single,
      HeckeCoset.degree_map_of_inf hHP hΔ hΔP hstab]

end RingEquiv

end HeckeCosetModule

end
