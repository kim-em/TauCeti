/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Invariant
public import TauCeti.NumberTheory.LocalField.Teichmuller
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Uniformizer
public import TauCeti.RingTheory.DiscreteValuationRing.RamificationGroup
public import TauCeti.RingTheory.Invariant.Basic
public import TauCeti.RingTheory.LocalRing.FixedPoints.Basic
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.RingTheory.LocalRing.RamificationGroup.UnitFiltration
import TauCeti.RingTheory.Valuation.ValuativeRel.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# The quotient embeddings of the ramification filtration of a local field

Let $`L` be a nonarchimedean local field and let a group $`G` act on $`L` by ring automorphisms
preserving the ring of integers, so that both the ramification filtration
$`G_i = \operatorname{ramificationGroup}(G, \mathcal{O}[L], i)` and the ambient-field unit
filtration $`U(L,i)` = {name}`TauCeti.unitFiltration` applied to $`L` and $`i` are defined. The
motivating case is the Galois group of $`K`-algebra automorphisms of $`L` for a finite extension
of local fields, for which
{name}`TauCeti.integerRingIsInvariantSubring` supplies the invariance hypothesis.

The general discrete-valuation-ring unit-filtration comparison
({forward (full := TauCeti.uniformizerRatio)}`uniformizerRatio` and the graded embeddings monoid
homomorphisms from $`G_i / G_{i+1}` to {name}`TauCeti.UnitFiltrationGraded` of $`\mathcal{O}[L]` and
$`i`) lives in {module}`TauCeti.RingTheory.DiscreteValuationRing.RamificationGroup`, while the
general local-ring tame character {name}`TauCeti.IsLocalRing.tameCharacter` of $`G` and
$`\mathcal{O}[L]`, positive-depth residue
coordinates {name}`TauCeti.IsLocalRing.ramificationGroupGradedToResidueField`, cyclicity,
$`p`-group, and Sylow statements live in
{module}`TauCeti.RingTheory.LocalRing.RamificationGroup.Graded`. This file transports the
unit-filtration embeddings to the ambient-field unit filtration $`U(L,i)` via
{name}`TauCeti.unitFiltrationEquivInteger` and {name}`TauCeti.unitFiltrationGradedEquivInteger`,
records the valuation and Teichmüller-lift statements specific to local fields, and specializes the
general local-ring theorems to $`\mathcal{O}[L]` over its $`G`-fixed subalgebra (whose residue
extension is separable because $`\mathcal{k}[L]` is finite).

## Main definitions

* {forward}`TauCeti.uniformizerRatio`: the ratio $`\sigma \varpi / \varpi`, as an element of
  $`U(L,i)`.
* {forward}`TauCeti.ramificationGroupToUnitFiltrationGraded`: the homomorphism
  $`G_i \to U(L,i) / U(L,i+1)`, and
  {forward}`TauCeti.ramificationGroupGradedToUnitFiltrationGraded`: the induced embedding
  $`\theta_i` on $`G_i / G_{i+1}`.

## Main results

* {forward}`TauCeti.mem_ramificationGroup_natCast_iff_valuation_le`: the valuation form of the
  ramification filtration, $`v(\sigma x - x) \le v(\varpi)^{i+1}` for every integer $`x`.
* {forward}`TauCeti.ramificationGroupToUnitFiltrationGraded_eq_of_irreducible` and
  {forward}`TauCeti.ramificationGroupGradedToUnitFiltrationGraded_eq_of_irreducible`: independence
  of the choice of uniformizer.
* {forward}`TauCeti.smul_teichmullerLift_of_mem_ramificationGroup_zero`: $`G_0` fixes every
  Teichmüller representative.
* {forward}`TauCeti.mem_ramificationGroup_natCast_iff_smul_sub_mem`: an element of $`G_0` lies in
  $`G_n` exactly when it moves a uniformizer by an element of $`\mathcal{m}[L]^{n + 1}`.
* {forward}`TauCeti.smul_div_mem_unitFiltration`: for $`\sigma \in G_i`, every ratio $`\sigma y / y`
  lies in $`U(L,i)`.
* {forward}`TauCeti.mem_ramificationGroup_one_of_valuation_pow_sub_one_lt_one`: an element of $`G_0`
  lies in $`G_1` once a $`p`-power of $`\sigma \varpi / \varpi` is congruent to $`1`.
* {forward}`TauCeti.valuation_smul_div_pow_sub_one_lt_one`: if $`\sigma \in G_0` fixes an element of
  valuation $`v(a)^n`, then $`(\sigma a / a)^n` is congruent to $`1`.
* {forward}`TauCeti.ker_ramificationGroupToUnitFiltrationGraded` and
  {forward}`TauCeti.ramificationGroupGradedToUnitFiltrationGraded_injective`: the kernel is exactly
  $`G_{i+1}`, and $`\theta_i` is injective.
* {forward}`TauCeti.isCyclic_ramificationGroupGraded_zero` and
  {forward}`TauCeti.card_ramificationGroupGraded_zero_dvd_card_residueField_sub_one`: the tame
  quotient is cyclic, of order dividing $`q - 1`.
* {forward}`TauCeti.isPGroup_ramificationGroupGraded_natCast_succ` and
  {forward}`TauCeti.isPGroup_ramificationGroup`: the positive-depth graded pieces, and, for a
  faithful action with finite $`G_0`, the positive-depth ramification groups, are $`p`-groups.
* {forward}`TauCeti.not_dvd_index_ramificationGroup_one`: the index of $`G_1` in $`G_0` is prime to
  $`p`.
* {forward}`TauCeti.natCard_ramificationGroup_one`: the order of $`G_1` is the $`p`-part of the
  order of $`G_0`.
* {forward}`TauCeti.ramificationGroup_one_eq_bot_iff_not_dvd_card_ramificationGroup_zero`: $`G_1` is
  trivial exactly when $`p` does not divide {forward_lean}`Nat.card G_0`, that is when $`G_0` is
  finite of order prime to $`p` (the tame case), since {forward_lean}`Nat.card G_0 = 0` when $`G_0`
  is infinite.

## Implementation notes

The ramification groups are indexed by $`\mathbb{Z}` and the unit filtration by $`\mathbb{N}`. Every
general statement below therefore fixes a natural index $`i` and reads the ramification group at
$`(i : \mathbb{Z})`. Since the residue field $`\mathcal{k}[L]` of a local field is finite, any group
action on $`\mathcal{O}[L]` has a separable residue extension over its fixed subring, so the DVR
injectivity results apply without specifying a base field.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter IV, §2, Propositions 5 to 7.
-/

public section
noncomputable section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField TauCeti.IsLocalRing

namespace TauCeti

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]
variable {G : Type*} [Group G] [MulSemiringAction G L] [IsInvariantSubring G 𝒪[L]]
variable {ϖ : 𝒪[L]} {i : ℕ} {σ : G}

/-! ### The valuation form of the ramification filtration -/

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The displacement $`\sigma y - y` of an integer of {lean}`L`, read in {lean}`L`. -/
private theorem coe_smul_sub_integer (σ : G) (y : 𝒪[L]) :
    ((σ • y - y : 𝒪[L]) : L) = σ • (y : L) - (y : L) := by
  rw [AddSubgroupClass.coe_sub, coe_smul_integer]

/-- Lying in a power of the maximal ideal, for a difference $`\sigma y - y`, is a valuation
inequality measured against a uniformizer. -/
private theorem sub_mem_maximalIdeal_pow_iff (hϖ : Irreducible ϖ) (σ : G) (y : 𝒪[L]) (n : ℕ) :
    σ • y - y ∈ 𝓂[L] ^ n ↔ valuation L (σ • (y : L) - (y : L)) ≤ valuation L (ϖ : L) ^ n := by
  rw [← coe_smul_sub_integer]
  exact Set.ext_iff.mp
    (hϖ.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation L) n) (σ • y - y)

/-- *Serre's valuation form* of the ramification filtration: {lean}`σ` lies in $`G_i` exactly when
it moves every integer of {lean}`L` by an element of valuation at most $`v(\varpi)^{i + 1}`, for
{lean}`ϖ` a uniformizer. The left-hand side does not mention {lean}`ϖ`, so neither side depends on
the choice. The same condition read through the additive valuation of the discrete valuation ring
$`\mathcal{O}[L]` is {name}`TauCeti.IsLocalRing.mem_ramificationGroup_iff_le_addVal`; the
multiplicative form below is the one in which the unit filtration is stated. -/
theorem mem_ramificationGroup_natCast_iff_valuation_le (hϖ : Irreducible ϖ) :
    σ ∈ ramificationGroup G 𝒪[L] (i : ℤ) ↔
      ∀ y : 𝒪[L], valuation L (σ • (y : L) - (y : L)) ≤ valuation L (ϖ : L) ^ (i + 1) := by
  rw [mem_ramificationGroup_natCast_iff]
  exact forall_congr' fun y ↦ sub_mem_maximalIdeal_pow_iff hϖ σ y (i + 1)

/-! ### The ratio of a uniformizer -/

/-- For {lean}`σ` in the {lean}`i`-th ramification group and {lean}`x` a unit of $`\mathcal{O}[L]`,
the ratio $`\sigma x / x` lies one step deeper in the unit filtration, in $`U(L, i+1)`. -/
theorem mem_unitFiltration_succ_of_val_eq_smul_div
    (hσ : σ ∈ ramificationGroup G 𝒪[L] (i : ℤ)) {x y : Lˣ} (hx : x ∈ unitFiltration L 0)
    (hy : (y : L) = σ • (x : L) / (x : L)) : y ∈ unitFiltration L (i + 1) := by
  set u : 𝒪[L]ˣ := unitFiltrationToIntegerUnits 0 ⟨x, hx⟩
  set w : 𝒪[L]ˣ := Units.map (MulSemiringAction.toRingHom G 𝒪[L] σ).toMonoidHom u / u
  have hw : Units.map (Subring.subtype 𝒪[L]).toMonoidHom w = y := by
    apply Units.ext
    have hu : ((u : 𝒪[L]) : L) = (x : L) := coe_unitFiltrationToIntegerUnits 0 ⟨x, hx⟩
    simp [w, hy, div_eq_mul_inv, coe_smul_integer, hu]
  simpa [← hw] using ((unitFiltrationEquivInteger (K := L) (i + 1)).symm
    ⟨w, unitsMap_div_mem_unitFiltration_succ hσ u⟩).property

variable (i) in
/-- The ratio $`\sigma \varpi / \varpi` of a uniformizer {lean}`ϖ` and its image under an element
{lean}`σ` of the {lean}`i`-th ramification group, as an element of the {lean}`i`-th step $`U(L,i)`
of the unit filtration. -/
def uniformizerRatio (hϖ : Irreducible ϖ) (σ : ramificationGroup G 𝒪[L] (i : ℤ)) :
    unitFiltration L i :=
  (unitFiltrationEquivInteger i).symm
    (TauCeti.IsDiscreteValuationRing.uniformizerRatio i hϖ σ)

@[simp]
theorem coe_uniformizerRatio (hϖ : Irreducible ϖ) (σ : ramificationGroup G 𝒪[L] (i : ℤ)) :
    ((uniformizerRatio i hϖ σ : Lˣ) : L) = (σ : G) • (ϖ : L) / (ϖ : L) := by
  have hϖ0 : (ϖ : L) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  apply mul_left_cancel₀ hϖ0
  rw [mul_div_cancel₀ _ hϖ0, uniformizerRatio, coe_unitFiltrationEquivInteger_symm]
  simp [← Subring.coe_mul, TauCeti.IsDiscreteValuationRing.mul_coe_uniformizerRatio,
    coe_smul_integer]

/-- For {lean}`σ` in the {lean}`i`-th ramification group and {lean}`ϖ` a uniformizer, the ratio
$`\sigma \varpi / \varpi` lies in the {lean}`i`-th step $`U(L,i)` of the unit filtration. -/
theorem mem_unitFiltration_of_val_eq_smul_div (hϖ : Irreducible ϖ)
    (hσ : σ ∈ ramificationGroup G 𝒪[L] (i : ℤ)) {y : Lˣ}
    (hy : (y : L) = σ • (ϖ : L) / (ϖ : L)) : y ∈ unitFiltration L i := by
  have hy' : y = uniformizerRatio i hϖ ⟨σ, hσ⟩ :=
    Units.ext (by rw [hy, coe_uniformizerRatio])
  exact hy' ▸ (uniformizerRatio i hϖ ⟨σ, hσ⟩).property

/-- For {lean}`σ` in the {lean}`i`-th ramification group, the ratio $`\sigma y / y` of any nonzero
{lean}`y` lies in the {lean}`i`-th step $`U(L,i)` of the unit filtration. For a uniformizer this is
{name}`TauCeti.mem_unitFiltration_of_val_eq_smul_div`, and for a unit it is one step deeper, by
{name}`TauCeti.mem_unitFiltration_succ_of_val_eq_smul_div`. -/
theorem smul_div_mem_unitFiltration (hσ : σ ∈ ramificationGroup G 𝒪[L] (i : ℤ)) {y z : Lˣ}
    (hz : (z : L) = σ • (y : L) / (y : L)) : z ∈ unitFiltration L i := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hϖ0 : (ϖ : L) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  -- The ratio `y ↦ σ y / y` is a homomorphism `Lˣ →* Lˣ`.
  let f : Lˣ →* Lˣ := Units.map (MulSemiringAction.toRingHom G L σ).toMonoidHom / MonoidHom.id Lˣ
  have hf (y : Lˣ) : ((f y : Lˣ) : L) = σ • (y : L) / (y : L) := by
    simp [f, div_eq_mul_inv]
  -- Write `y = ϖ ^ k u` with `u` a unit of `𝒪[L]`.
  obtain ⟨⟨k, u⟩, rfl, -⟩ := existsUnique_eq_zpow_mul (normalizedValuation_irreducible hϖ) y
  have h₁ : f (Units.mk0 _ hϖ0) ∈ unitFiltration L i :=
    mem_unitFiltration_of_val_eq_smul_div hϖ hσ (hf _)
  have h₂ : f u ∈ unitFiltration L i := unitFiltration_antitone (Nat.le_succ i)
    (mem_unitFiltration_succ_of_val_eq_smul_div hσ u.property (hf _))
  rw [show z = f (Units.mk0 _ hϖ0 ^ k * u) from Units.ext (by rw [hz, hf]), map_mul, map_zpow]
  exact mul_mem (zpow_mem h₁ k) h₂

/-! ### The quotient homomorphism -/

variable (i) in
/-- The *quotient homomorphism* attached to a uniformizer {lean}`ϖ`: the homomorphism
$`G_i \to U(L,i) / U(L,i+1)` carrying $`\sigma` to the class of $`\sigma \varpi / \varpi`. It kills
$`G_{i+1}`, so it may fail to be injective; the map it induces on $`G_i / G_{i+1}` is the embedding
$`\theta_i` of {forward}`TauCeti.ramificationGroupGradedToUnitFiltrationGraded`. -/
def ramificationGroupToUnitFiltrationGraded (hϖ : Irreducible ϖ) :
    ramificationGroup G 𝒪[L] (i : ℤ) →* UnitFiltrationGraded L i :=
  (unitFiltrationGradedEquivInteger (K := L) i).symm.toMonoidHom.comp
    (TauCeti.IsDiscreteValuationRing.ramificationGroupToUnitFiltrationGraded i hϖ)

@[simp]
theorem ramificationGroupToUnitFiltrationGraded_apply (hϖ : Irreducible ϖ)
    (σ : ramificationGroup G 𝒪[L] (i : ℤ)) :
    ramificationGroupToUnitFiltrationGraded i hϖ σ =
      QuotientGroup.mk (uniformizerRatio i hϖ σ) := by
  simp [ramificationGroupToUnitFiltrationGraded, uniformizerRatio]

/-- The quotient homomorphism does not depend on the choice of uniformizer: two uniformizers
differ by a unit of $`\mathcal{O}[L]`, and $`\sigma` moves that unit inside $`U(L,i+1)`. -/
theorem ramificationGroupToUnitFiltrationGraded_eq_of_irreducible {ϖ' : 𝒪[L]}
    (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ') :
    ramificationGroupToUnitFiltrationGraded (G := G) i hϖ =
      ramificationGroupToUnitFiltrationGraded (G := G) i hϖ' := by
  rw [ramificationGroupToUnitFiltrationGraded, ramificationGroupToUnitFiltrationGraded,
    TauCeti.IsDiscreteValuationRing.ramificationGroupToUnitFiltrationGraded_eq_of_irreducible
      i hϖ hϖ']

/-! ### Teichmüller lifts and valuation criteria -/

/-- An element of the inertia group $`G_0` fixes every Teichmüller representative: its image is
again fixed by the $`q`-th power map and has the same residue. -/
@[simp]
theorem smul_teichmullerLift_of_mem_ramificationGroup_zero
    (hσ : σ ∈ ramificationGroup G 𝒪[L] 0) (a : 𝓀[L]) :
    σ • teichmullerLift L a = teichmullerLift L a := by
  refine (eq_teichmullerLift_iff L).2 ⟨?_, ?_⟩
  · have h := mem_ramificationGroup_zero_iff.mp hσ (teichmullerLift L a)
    rwa [← residue_eq_zero_iff, map_sub, sub_eq_zero, residue_teichmullerLift] at h
  · rw [← smul_pow', teichmullerLift_pow_natCard]

/-- The residue field of {lean}`L` is separable over the residue field of the invariant subring of
$`\mathcal{O}[L]`, because it is finite, hence perfect. So the invariant subring, which is local by
{name}`TauCeti.FixedPoints.isLocalRing_subalgebra`, is a base ring for the uniformizer criterion
{name}`TauCeti.IsLocalRing.mem_ramificationGroup_natCast_iff_smul_sub_mem` and the graded embeddings
of {module}`TauCeti.RingTheory.LocalRing.RamificationGroup.Graded`. -/
instance instIsSeparableResidueFieldFixedPointsSubalgebra :
    Algebra.IsSeparable (ResidueField (FixedPoints.subalgebra ℤ 𝒪[L] G)) 𝓀[L] := by
  have : Finite (ResidueField (FixedPoints.subalgebra ℤ 𝒪[L] G)) :=
    Finite.of_injective _ (algebraMap _ 𝓀[L]).injective
  infer_instance

/-- *Membership in the ramification filtration is decided at a uniformizer*: an element {lean}`σ` of
the inertia group $`G_0` lies in $`G_n` exactly when $`\sigma \varpi \equiv \varpi` modulo
$`\mathcal{m}[L]^{n + 1}`. This is the local-field case of
{name}`TauCeti.IsLocalRing.mem_ramificationGroup_natCast_iff_smul_sub_mem`, over the invariant
subring of $`\mathcal{O}[L]`. -/
theorem mem_ramificationGroup_natCast_iff_smul_sub_mem (hϖ : Irreducible ϖ)
    (hσ : σ ∈ ramificationGroup G 𝒪[L] 0) {n : ℕ} :
    σ ∈ ramificationGroup G 𝒪[L] (n : ℤ) ↔ σ • ϖ - ϖ ∈ 𝓂[L] ^ (n + 1) :=
  IsLocalRing.mem_ramificationGroup_natCast_iff_smul_sub_mem (FixedPoints.subalgebra ℤ 𝒪[L] G)
    hϖ.maximalIdeal_eq hσ

/-- An element of the inertia group $`G_0` lies in $`G_1` as soon as the ratio
$`\sigma \varpi / \varpi` of a uniformizer {lean}`ϖ` has a {lean}`p`-power congruent to $`1` modulo
the maximal ideal, for {lean}`p` the residue characteristic. -/
theorem mem_ramificationGroup_one_of_valuation_pow_sub_one_lt_one (hϖ : Irreducible ϖ)
    (hσ : σ ∈ ramificationGroup G 𝒪[L] 0) (p k : ℕ) [CharP 𝓀[L] p]
    (h : valuation L ((σ • (ϖ : L) / (ϖ : L)) ^ p ^ k - 1) < 1) :
    σ ∈ ramificationGroup G 𝒪[L] 1 := by
  have : Fact p.Prime := ⟨CharP.char_is_prime 𝓀[L] p⟩
  refine TauCeti.IsDiscreteValuationRing.mem_ramificationGroup_one_of_pow_sub_one_mem_maximalIdeal
    (FixedPoints.subalgebra ℤ 𝒪[L] G) hϖ hσ p k ?_
  rw [mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  have hcoe :
      (((TauCeti.IsDiscreteValuationRing.uniformizerRatio 0 hϖ ⟨σ, hσ⟩ : 𝒪[L]ˣ) : 𝒪[L]) : L) =
        σ • (ϖ : L) / (ϖ : L) := by
    rw [← coe_uniformizerRatio (i := 0) hϖ ⟨σ, hσ⟩, uniformizerRatio,
      coe_unitFiltrationEquivInteger_symm, Units.coe_map, MonoidHom.coe_ofClass,
      Subring.coe_subtype]
  simpa [hcoe] using h

/-- For {lean}`σ` in the inertia group $`G_0` fixing an element {lean}`b` of valuation $`v(a)^n`,
the {lean}`n`-th power of the ratio $`\sigma a / a` is congruent to $`1` modulo the maximal ideal.
-/
theorem valuation_smul_div_pow_sub_one_lt_one (hσ : σ ∈ ramificationGroup G 𝒪[L] 0)
    {a b : L} {n : ℕ} (ha : a ≠ 0) (hab : valuation L b = valuation L a ^ n) (hσb : σ • b = b) :
    valuation L ((σ • a / a) ^ n - 1) < 1 := by
  set d := σ • a / a
  have hd : valuation L d = 1 := by
    have hσa : σ • a ≠ 0 := (smul_ne_zero_iff_ne _).2 ha
    exact (mem_unitFiltration_zero _).1 (smul_div_mem_unitFiltration (i := 0)
      (y := Units.mk0 a ha) (z := Units.mk0 d (div_ne_zero hσa ha)) (by exact_mod_cast hσ) rfl)
  have hd0 : d ≠ 0 := by
    rintro h
    simp [h] at hd
  -- `w = b / a ^ n` is a unit of `𝒪[L]`, and `σ w = w / d ^ n`.
  set w := b / a ^ n with hw_def
  have hw : valuation L w = 1 := by
    rw [hw_def, map_div₀, hab, map_pow, div_self (pow_ne_zero _ ((map_ne_zero _).2 ha))]
  have hw0 : w ≠ 0 := by
    rintro h
    simp [h] at hw
  have hσw : σ • w = w / d ^ n := by
    rw [hw_def, smul_div₀', smul_pow', hσb, div_pow, div_div, mul_div_cancel₀ _ (pow_ne_zero _ ha)]
  have hmem := mem_ramificationGroup_zero_iff.mp hσ ⟨w, hw.le⟩
  rw [mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one,
    coe_smul_sub_integer] at hmem
  -- `d ^ n - 1 = (σ w - w) · (-d ^ n / w)`, whose valuation is that of `σ w - w`.
  have : d ^ n - 1 = (σ • w - w) * (-d ^ n / w) := by
    rw [hσw]
    field_simp
    ring
  rw [this, map_mul, map_div₀, Valuation.map_neg, map_pow, hd, hw, one_pow, div_one, mul_one]
  exact hmem

/-! ### The kernel and the embedding of the graded pieces -/

/-- The kernel of the quotient homomorphism, as a valuation condition at the chosen uniformizer:
{lean}`σ` is killed exactly when it moves {lean}`ϖ` one step deeper than membership in $`G_i`
requires. -/
theorem mem_ker_ramificationGroupToUnitFiltrationGraded_iff (hϖ : Irreducible ϖ)
    {σ : ramificationGroup G 𝒪[L] (i : ℤ)} :
    σ ∈ (ramificationGroupToUnitFiltrationGraded i hϖ).ker ↔
      valuation L ((σ : G) • (ϖ : L) - (ϖ : L)) ≤ valuation L (ϖ : L) ^ (i + 2) := by
  rw [ramificationGroupToUnitFiltrationGraded, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.ker_mulEquiv_comp,
    TauCeti.IsDiscreteValuationRing.mem_ker_ramificationGroupToUnitFiltrationGraded_iff hϖ,
    sub_mem_maximalIdeal_pow_iff hϖ]

/-- The next step $`G_{i+1}` of the ramification filtration is killed by the quotient
homomorphism. -/
theorem ramificationGroup_succ_subgroupOf_le_ker (hϖ : Irreducible ϖ) :
    (ramificationGroup G 𝒪[L] ((i : ℤ) + 1)).subgroupOf (ramificationGroup G 𝒪[L] (i : ℤ)) ≤
      (ramificationGroupToUnitFiltrationGraded i hϖ).ker := by
  rw [ramificationGroupToUnitFiltrationGraded, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.ker_mulEquiv_comp]
  exact TauCeti.IsDiscreteValuationRing.ramificationGroup_succ_subgroupOf_le_ker i hϖ

/-- *The kernel of the quotient homomorphism is exactly $`G_{i+1}`*, which is what makes the
induced $`\theta_i` on $`G_i / G_{i+1}` an embedding. -/
theorem ker_ramificationGroupToUnitFiltrationGraded (hϖ : Irreducible ϖ) :
    (ramificationGroupToUnitFiltrationGraded i hϖ).ker =
      (ramificationGroup G 𝒪[L] ((i : ℤ) + 1)).subgroupOf (ramificationGroup G 𝒪[L] (i : ℤ)) := by
  rw [ramificationGroupToUnitFiltrationGraded, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.ker_mulEquiv_comp]
  exact TauCeti.IsDiscreteValuationRing.ker_ramificationGroupToUnitFiltrationGraded
    (FixedPoints.subalgebra ℤ 𝒪[L] G) i hϖ

variable (i) in
/-- The *quotient map* $`\theta_i`, a monoid homomorphism from $`G_i / G_{i+1}` to
$`U(L,i) / U(L,i+1)`, induced by $`\sigma \mapsto \sigma \varpi / \varpi` for a uniformizer
{lean}`ϖ`. It is an embedding
({forward}`TauCeti.ramificationGroupGradedToUnitFiltrationGraded_injective`). -/
def ramificationGroupGradedToUnitFiltrationGraded (hϖ : Irreducible ϖ) :
    RamificationGroupGraded G 𝒪[L] (i : ℤ) →* UnitFiltrationGraded L i :=
  (unitFiltrationGradedEquivInteger (K := L) i).symm.toMonoidHom.comp
    (TauCeti.IsDiscreteValuationRing.ramificationGroupGradedToUnitFiltrationGraded i hϖ)

@[simp]
theorem ramificationGroupGradedToUnitFiltrationGraded_mk (hϖ : Irreducible ϖ)
    (σ : ramificationGroup G 𝒪[L] (i : ℤ)) :
    ramificationGroupGradedToUnitFiltrationGraded i hϖ (QuotientGroup.mk σ) =
      QuotientGroup.mk (uniformizerRatio i hϖ σ) := by
  simp [ramificationGroupGradedToUnitFiltrationGraded, uniformizerRatio]

/-- *The quotient embeddings are injective.* -/
theorem ramificationGroupGradedToUnitFiltrationGraded_injective (hϖ : Irreducible ϖ) :
    Function.Injective (ramificationGroupGradedToUnitFiltrationGraded (G := G) i hϖ) :=
  (unitFiltrationGradedEquivInteger i).symm.injective.comp
    (TauCeti.IsDiscreteValuationRing.ramificationGroupGradedToUnitFiltrationGraded_injective
      (FixedPoints.subalgebra ℤ 𝒪[L] G) i hϖ)

/-- The descended quotient map does not depend on the choice of uniformizer. -/
theorem ramificationGroupGradedToUnitFiltrationGraded_eq_of_irreducible {ϖ' : 𝒪[L]}
    (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ') :
    ramificationGroupGradedToUnitFiltrationGraded (G := G) i hϖ =
      ramificationGroupGradedToUnitFiltrationGraded (G := G) i hϖ' := by
  rw [ramificationGroupGradedToUnitFiltrationGraded, ramificationGroupGradedToUnitFiltrationGraded,
    TauCeti.IsDiscreteValuationRing.ramificationGroupGradedToUnitFiltrationGraded_eq_of_irreducible
      i hϖ hϖ']

/-! ### The tame quotient -/

variable (G L) in
/-- *The tame quotient is cyclic*: the tame character
{name}`TauCeti.IsLocalRing.tameCharacterGraded` embeds $`G_0 / G_1` into the multiplicative group of
the residue field, which is cyclic because the residue field is finite. Unlike
{name}`TauCeti.IsLocalRing.isCyclic_ramificationGroupGraded_zero`, no finiteness of $`G_0 / G_1` is
assumed. -/
theorem isCyclic_ramificationGroupGraded_zero :
    IsCyclic (RamificationGroupGraded G 𝒪[L] (0 : ℤ)) :=
  isCyclic_of_injective _
    (IsLocalRing.tameCharacterGraded_injective (G := G) (FixedPoints.subalgebra ℤ 𝒪[L] G))

variable (G L) in
/-- The order of the tame quotient $`G_0 / G_1` divides $`q - 1`, for $`q` the cardinality of the
residue field. -/
theorem card_ramificationGroupGraded_zero_dvd_card_residueField_sub_one :
    Nat.card (RamificationGroupGraded G 𝒪[L] (0 : ℤ)) ∣ Nat.card 𝓀[L] - 1 :=
  IsLocalRing.card_ramificationGroupGraded_zero_dvd_card_residueField_sub_one G 𝒪[L]
    (FixedPoints.subalgebra ℤ 𝒪[L] G)

/-! ### Wild inertia is a $`p`-group -/

variable (G) in
/-- At positive depth {lean}`i`, the graded piece $`G_i / G_{i+1}` is a {lean}`p`-group for the
residue characteristic {lean}`p`. This is the local-field case of
{name}`TauCeti.IsLocalRing.isPGroup_ramificationGroupGraded`. -/
theorem isPGroup_ramificationGroupGraded_natCast_succ (p : ℕ) [CharP 𝓀[L] p] (i : ℕ) :
    IsPGroup p (RamificationGroupGraded G 𝒪[L] ((i + 1 : ℕ) : ℤ)) :=
  IsLocalRing.isPGroup_ramificationGroupGraded p (by omega)

variable (G) in
/-- *The positive-depth ramification groups are {lean}`p`-groups*, for {lean}`p` the residue
characteristic, whenever the action is faithful and $`G_0` is finite; in particular the wild
inertia group $`G_1` is a {lean}`p`-group. This is the local-field case of
{name}`TauCeti.IsLocalRing.isPGroup_ramificationGroup`. -/
theorem isPGroup_ramificationGroup (p : ℕ) [CharP 𝓀[L] p] [FaithfulSMul G 𝒪[L]]
    [Finite (ramificationGroup G 𝒪[L] 0)] {i : ℤ} (hi : 0 < i) :
    IsPGroup p (ramificationGroup G 𝒪[L] i) :=
  IsLocalRing.isPGroup_ramificationGroup G 𝒪[L] p hi

/-! ### Wild inertia as the Sylow subgroup of inertia -/

variable (G) in
/-- The index of $`G_1` in $`G_0` is prime to the residue characteristic {lean}`p`. This is the
local-field case of {name}`TauCeti.IsLocalRing.not_dvd_index_ramificationGroup_one`, where
$`G_0 / G_1` is finite because it embeds in $`\mathcal{k}[L]^x`. -/
theorem not_dvd_index_ramificationGroup_one (p : ℕ) [CharP 𝓀[L] p] :
    ¬p ∣ ((ramificationGroup G 𝒪[L] 1).subgroupOf
      (ramificationGroup G 𝒪[L] 0)).index := by
  have : Finite (RamificationGroupGraded G 𝒪[L] 0) := Finite.of_injective _
    (IsLocalRing.tameCharacterGraded_injective (G := G) (FixedPoints.subalgebra ℤ 𝒪[L] G))
  exact IsLocalRing.not_dvd_index_ramificationGroup_one (FixedPoints.subalgebra ℤ 𝒪[L] G) p

variable (G) in
/-- The order of wild inertia is the residue-characteristic part of the order of inertia:
$`\#G_1 = p^{v_p(\#G_0)}`. -/
theorem natCard_ramificationGroup_one (p : ℕ) [CharP 𝓀[L] p]
    [FaithfulSMul G 𝒪[L]] [Finite (ramificationGroup G 𝒪[L] 0)] :
    Nat.card (ramificationGroup G 𝒪[L] 1) =
      p ^ (Nat.card (ramificationGroup G 𝒪[L] 0)).factorization p := by
  have : Fact p.Prime := ⟨CharP.char_is_prime 𝓀[L] p⟩
  exact IsLocalRing.natCard_ramificationGroup_one G 𝒪[L] (FixedPoints.subalgebra ℤ 𝒪[L] G) p

variable (G) in
/-- *Wild inertia is trivial exactly in the tame case.* For the residue characteristic {lean}`p`,
the first ramification group $`G_1` is trivial if and only if {lean}`p` does not divide
{forward_lean}`Nat.card G_0`, that is, if and only if the inertia group $`G_0` is finite of order
prime to {lean}`p`: when $`G_0` is infinite, {forward_lean}`Nat.card G_0 = 0`, and $`G_1` is
nontrivial because $`G_0 / G_1` embeds in the finite group $`\mathcal{k}[L]^x`. When $`G_0` is
finite, $`G_1` is its Sylow {lean}`p`-subgroup. -/
theorem ramificationGroup_one_eq_bot_iff_not_dvd_card_ramificationGroup_zero (p : ℕ)
    [CharP 𝓀[L] p] [FaithfulSMul G 𝒪[L]] :
    ramificationGroup G 𝒪[L] 1 = ⊥ ↔ ¬ p ∣ Nat.card (ramificationGroup G 𝒪[L] 0) := by
  have : Fact p.Prime := ⟨CharP.char_is_prime 𝓀[L] p⟩
  exact
    ramificationGroup_one_eq_bot_iff_not_dvd_card_ramificationGroup_zero_of_finite_residueField
      G 𝒪[L] (FixedPoints.subalgebra ℤ 𝒪[L] G) p

end TauCeti
