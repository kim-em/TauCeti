/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Units.Decomposition
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
public import Mathlib.GroupTheory.ResiduallyFinite
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplicative group of a nonarchimedean local field

Let $`K` be a nonarchimedean local field, with normalized valuation $`v_K`, integer ring
$`\mathcal{O}[K]`, residue field $`\mathcal{k}[K]` of cardinality $`q`, and unit filtration
$`U(K,i)`. This file resolves $`K^x` into its three standard pieces:

{forward}`TauCeti.unitsEquivProd`, attached to a choice of uniformizer $`\pi`, is the isomorphism

$`K^\times \simeq_{*} \operatorname{Multiplicative}(\mathbb{Z}) \times \mathcal{O}[K]^\times`,

whose first component is $`v_K` and whose inverse sends $`(n, u)` to $`\pi^n \cdot u`, and

{forward}`TauCeti.integerUnitsEquivProd`, which needs no choice, is the isomorphism

$`\mathcal{O}[K]^\times \simeq_{*} \mathcal{k}[K]^\times \times U(K,1)`,

whose first component is reduction and whose inverse sends $`(\alpha, y)` to
$`\omega(\alpha) \cdot y`, where $`\omega` is the Teichmüller lift. Since $`\omega` identifies
$`\mathcal{k}[K]^x` with the group $`\mu_{q-1}` of $`(q-1)`-st roots of unity of $`\mathcal{O}[K]`
({name}`TauCeti.range_teichmuller`), the second isomorphism is the splitting of the units of
$`\mathcal{O}[K]` into their prime-to-$`p` torsion and the principal units.

Both splittings come from the same mechanism: an exact sequence of abelian groups with a
distinguished section. For the first, the surjection is $`v_K`, whose kernel is $`U(K,0)`
({name}`TauCeti.ker_normalizedValuation`), and the section is $`n \mapsto \pi^n`; the dependence on
$`\pi` is confined to that section, and the first component of the splitting is $`v_K` no matter
which uniformizer is chosen. For the second, the surjection is reduction
$`\mathcal{O}[K]^x \to \mathcal{k}[K]^x`, whose kernel is $`U(K,1)`
({name}`TauCeti.mem_unitFiltration_one_iff_residue_eq_one`), and the section is the Teichmüller
lift.

Together the two reduce every multiplicative question about $`K` to one about $`\mathbb{Z}`, about
the finite group $`\mathcal{k}[K]^x`, and about the principal units $`U(K,1)`, whose own structure
is read off the graded pieces of the unit filtration. This is the shape used to count power classes
$`K^x / (K^x)^n` and to compute norm groups.

## Main definitions

* {forward}`TauCeti.unitsProdHom` and {forward}`TauCeti.unitsEquivProd`: the splitting
  $`K^\times \simeq_{*} \operatorname{Multiplicative}(\mathbb{Z}) \times \mathcal{O}[K]^\times`
  attached to a uniformizer.
* {forward}`TauCeti.integerUnitsProdHom` and {forward}`TauCeti.integerUnitsEquivProd`: the
  Teichmüller splitting $`\mathcal{O}[K]^\times \simeq_{*} \mathcal{k}[K]^\times \times U(K,1)`.

## Main results

* {name}`TauCeti.ker_normalizedValuation`: the kernel of the normalized valuation is $`U(K,0)`.
* {forward}`TauCeti.fst_unitsEquivProd`: the $`\mathbb{Z}`-component of the first splitting is the
  normalized valuation; in particular it does not depend on the uniformizer.
* {forward}`TauCeti.fst_integerUnitsEquivProd`: the $`\mathcal{k}[K]^x`-component of the second
  splitting is reduction.
* {forward}`TauCeti.unitsMap_subtype_snd_unitsEquivProd` and
  {forward}`TauCeti.unitFiltrationToIntegerUnits_snd_integerUnitsEquivProd`: the remaining
  components, which are what is left after dividing by the image of the section.
* {forward}`TauCeti.exists_forall_pow_eq_mem_unitFiltration_mul_zpow`: for any $`\varpi` of nonzero
  valuation and any depth $`i`, the quotient $`K^x / (U(K,i) \cdot \varpi^{\mathbb{Z}})` has finite
  exponent.
* {forward}`TauCeti.residuallyFinite_units`: $`K^x` is residually finite.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter II, §§4–5.
* J. Neukirch, _Algebraic Number Theory_, Chapter II, §5.
-/

public section

noncomputable section

open IsLocalRing ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-! ### The kernel of the normalized valuation -/

attribute [simp] ker_normalizedValuation

/-- The normalized valuation is trivial on the units of $`\mathcal{O}[K]`. -/
@[simp]
theorem normalizedValuation_integerUnits (u : 𝒪[K]ˣ) :
    normalizedValuation K (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) = 1 := by
  rw [← MonoidHom.mem_ker, ker_normalizedValuation]
  exact mem_unitFiltration_iff_exists.mpr ⟨u, by simp, rfl⟩

/-! ### The valuation splitting $`K^x \simeq \mathbb{Z} \times \mathcal{O}[K]^x` -/

section Uniformizer

variable {π : 𝒪[K]}

/-- The homomorphism $`(n, u) \mapsto \pi^n \cdot u` out of {lean}`Multiplicative ℤ × 𝒪[K]ˣ`, built
from a uniformizer {lean}`π` of {lean}`K`. It is the section-and-inclusion map of the exact sequence
$`1 \to \mathcal{O}[K]^x \to K^x \to \mathbb{Z} \to 1`, and {forward}`unitsProdHom_bijective` shows
that it splits it. -/
def unitsProdHom (hπ : Irreducible π) : Multiplicative ℤ × 𝒪[K]ˣ →* Kˣ :=
  (zpowersHom Kˣ (Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h))).coprod
    (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K))

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The defining formula of {name}`unitsProdHom`. -/
@[simp]
theorem unitsProdHom_apply (hπ : Irreducible π) (p : Multiplicative ℤ × 𝒪[K]ˣ) :
    unitsProdHom hπ p =
      (Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h)) ^ p.1.toAdd *
        Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) p.2 := (rfl)

/-- *A uniformizer splits $`K^x`.* Every unit of {lean}`K` is uniquely $`\pi^n \cdot u` with
$`n : \mathbb{Z}` and $`u` a unit of $`\mathcal{O}[K]`. -/
theorem unitsProdHom_bijective (hπ : Irreducible π) :
    Function.Bijective (unitsProdHom hπ) := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    rintro ⟨n, u⟩ hnu
    rw [unitsProdHom_apply] at hnu
    -- The valuation of the product reads off the `ℤ`-coordinate, since `u` has valuation `0`.
    have hv := congrArg (normalizedValuation K) hnu
    simp only [map_mul, map_zpow, map_one, normalizedValuation_irreducible hπ,
      normalizedValuation_integerUnits u, mul_one] at hv
    have hn : n = 1 := Multiplicative.toAdd.injective (by simpa using hv)
    subst hn
    have hu : u = 1 := Units.map_injective (f := (Subring.subtype 𝒪[K] : 𝒪[K] →* K))
      Subtype.coe_injective (by simpa using hnu)
    simp [hu]
  · intro x
    obtain ⟨u, n, hu, rfl⟩ := exists_eq_mul_zpow_of_irreducible hπ x
    obtain ⟨w, -, hw⟩ := mem_unitFiltration_iff_exists.mp ((mem_unitFiltration_zero u).mpr hu)
    have hwu : Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) w = u := Units.ext hw
    refine ⟨(Multiplicative.ofAdd n, w), ?_⟩
    rw [unitsProdHom_apply, hwu]
    simp [mul_comm]

/-- *The multiplicative group of a local field, split by a uniformizer*: $`K^x` is the product of
$`\mathbb{Z}`, through the normalized valuation, and the units of $`\mathcal{O}[K]`. The isomorphism
depends on the uniformizer {lean}`π` only through its inverse {forward}`unitsEquivProd_symm_apply`;
its first component is {lean}`normalizedValuation K`, by {forward}`fst_unitsEquivProd`. -/
def unitsEquivProd (hπ : Irreducible π) : Kˣ ≃* Multiplicative ℤ × 𝒪[K]ˣ :=
  (MulEquiv.ofBijective _ (unitsProdHom_bijective hπ)).symm

/-- The inverse of the splitting attached to {lean}`π` is $`(n, u) \mapsto \pi^n \cdot u`. -/
@[simp]
theorem unitsEquivProd_symm_apply (hπ : Irreducible π) (p : Multiplicative ℤ × 𝒪[K]ˣ) :
    (unitsEquivProd hπ).symm p = unitsProdHom hπ p := (rfl)

/-- The $`\mathbb{Z}`-component of the splitting attached to a uniformizer is the normalized
valuation. In particular it is the same for every uniformizer. -/
@[simp]
theorem fst_unitsEquivProd (hπ : Irreducible π) (x : Kˣ) :
    (unitsEquivProd hπ x).1 = normalizedValuation K x := by
  conv_rhs => rw [← (unitsEquivProd hπ).symm_apply_apply x]
  rw [unitsEquivProd_symm_apply, unitsProdHom_apply, map_mul, map_zpow,
    normalizedValuation_irreducible hπ, normalizedValuation_integerUnits, mul_one]
  simp [← ofAdd_zsmul]

/-- The $`\mathcal{O}[K]^x`-component of the splitting attached to {lean}`π` is {lean}`x` divided by
$`\pi^v_K(x)`. -/
@[simp]
theorem unitsMap_subtype_snd_unitsEquivProd (hπ : Irreducible π) (x : Kˣ) :
    Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) (unitsEquivProd hπ x).2 =
      x * (Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h)) ^
        (-(normalizedValuation K x).toAdd) := by
  have h := (unitsEquivProd hπ).symm_apply_apply x
  rw [unitsEquivProd_symm_apply, unitsProdHom_apply, fst_unitsEquivProd] at h
  rw [zpow_neg, eq_mul_inv_iff_mul_eq, mul_comm]
  exact h

end Uniformizer

/-! ### The Teichmüller splitting $`\mathcal{O}[K]^x \simeq \mathcal{k}[K]^x \times U(K,1)` -/

section Teichmuller

/-- The homomorphism $`(\alpha, y) \mapsto \omega(\alpha) \cdot y` out of
$`\mathcal{k}[K]^x \times U(K,1)`, where $`\omega` is the Teichmüller lift. It is the
section-and-inclusion map of the reduction sequence
$`1 \to U(K,1) \to \mathcal{O}[K]^x \to \mathcal{k}[K]^x \to 1`, and
{forward}`integerUnitsProdHom_bijective` shows that it splits it. -/
def integerUnitsProdHom : 𝓀[K]ˣ × unitFiltration K 1 →* 𝒪[K]ˣ :=
  (TauCeti.teichmuller 𝒪[K]).coprod (unitFiltrationToIntegerUnits 1)

/-- The defining formula of {name}`integerUnitsProdHom`. -/
@[simp]
theorem integerUnitsProdHom_apply (p : 𝓀[K]ˣ × unitFiltration K 1) :
    integerUnitsProdHom p =
      TauCeti.teichmuller 𝒪[K] p.1 * unitFiltrationToIntegerUnits 1 p.2 :=
  by simp [integerUnitsProdHom]

/-- *The Teichmüller lift splits the units of $`\mathcal{O}[K]`.* Every unit of $`\mathcal{O}[K]` is
uniquely the product of a $`(q-1)`-st root of unity and a principal unit. -/
theorem integerUnitsProdHom_bijective :
    Function.Bijective (integerUnitsProdHom (K := K)) := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro p h
    rw [integerUnitsProdHom_apply] at h
    -- Reduction reads off the `𝓀[K]ˣ`-coordinate, since the other factor reduces to `1`.
    have hres := congrArg (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K])) h
    rw [map_mul, unitsMap_residue_unitFiltrationToIntegerUnits_one, mul_one, map_one,
      TauCeti.unitsMap_residue_teichmuller] at hres
    rw [hres, map_one, one_mul] at h
    exact Prod.ext hres (unitFiltrationToIntegerUnits_injective 1 (by simp [h]))
  · intro u
    set α := Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u with hα
    have hw : Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K])
        ((TauCeti.teichmuller 𝒪[K] α)⁻¹ * u) = 1 := by
      rw [map_mul, map_inv, TauCeti.unitsMap_residue_teichmuller, ← hα,
        inv_mul_cancel]
    have hres : residue 𝒪[K]
        ((((TauCeti.teichmuller 𝒪[K] α)⁻¹ * u : 𝒪[K]ˣ) : 𝒪[K])) = 1 := by
      simpa using congrArg Units.val hw
    have hmem : Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K)
        ((TauCeti.teichmuller 𝒪[K] α)⁻¹ * u) ∈ unitFiltration K 1 :=
      (mem_unitFiltration_one_iff_residue_eq_one _).mpr hres
    refine ⟨(α, ⟨_, hmem⟩), ?_⟩
    have hcoe : unitFiltrationToIntegerUnits 1 (⟨_, hmem⟩ : unitFiltration K 1) =
        (TauCeti.teichmuller 𝒪[K] α)⁻¹ * u :=
      Units.map_injective (f := (Subring.subtype 𝒪[K] : 𝒪[K] →* K)) Subtype.coe_injective
        (by rw [unitsMap_subtype_unitFiltrationToIntegerUnits])
    rw [integerUnitsProdHom_apply, hcoe]
    group

/-- *The units of the integer ring of a local field, split by the Teichmüller lift*:
$`\mathcal{O}[K]^x` is the product of the multiplicative group of the residue field, through
reduction, and the principal units $`U(K,1)`. The residue-field factor is carried by the $`(q-1)`-st
roots of unity of $`\mathcal{O}[K]`, which {name}`TauCeti.range_teichmuller` identifies with the
image of the lift. -/
def integerUnitsEquivProd : 𝒪[K]ˣ ≃* 𝓀[K]ˣ × unitFiltration K 1 :=
  (MulEquiv.ofBijective _ integerUnitsProdHom_bijective).symm

/-- The inverse of the Teichmüller splitting is $`(\alpha, y) \mapsto \omega(\alpha) \cdot y`. -/
@[simp]
theorem integerUnitsEquivProd_symm_apply (p : 𝓀[K]ˣ × unitFiltration K 1) :
    (integerUnitsEquivProd (K := K)).symm p = integerUnitsProdHom p := (rfl)

/-- The residue-field component of the Teichmüller splitting is reduction. -/
@[simp]
theorem fst_integerUnitsEquivProd (u : 𝒪[K]ˣ) :
    (integerUnitsEquivProd u).1 = Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u := by
  conv_rhs => rw [← (integerUnitsEquivProd (K := K)).symm_apply_apply u]
  rw [integerUnitsEquivProd_symm_apply, integerUnitsProdHom_apply, map_mul,
    unitsMap_residue_unitFiltrationToIntegerUnits_one, mul_one,
    TauCeti.unitsMap_residue_teichmuller]

/-- The principal-unit component of the Teichmüller splitting is {lean}`u` divided by the
Teichmüller representative of its residue. -/
@[simp]
theorem unitFiltrationToIntegerUnits_snd_integerUnitsEquivProd (u : 𝒪[K]ˣ) :
    unitFiltrationToIntegerUnits 1 (integerUnitsEquivProd u).2 =
      (TauCeti.teichmuller 𝒪[K]
        (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u))⁻¹ * u := by
  have h := (integerUnitsEquivProd (K := K)).symm_apply_apply u
  rw [integerUnitsEquivProd_symm_apply, integerUnitsProdHom_apply,
    fst_integerUnitsEquivProd] at h
  rw [eq_inv_mul_iff_mul_eq]
  exact h

end Teichmuller

/-! ### Units up to a deep unit and a power of a fixed element -/

/-- For every depth {lean}`i` and every $`\varpi : K^x` of nonzero valuation, a single exponent
$`M \ne 0` carries every unit of {lean}`K` into $`U(K,i) \cdot \varpi^{\mathbb{Z}}`:
$`K^x / (U(K,i) \cdot \varpi^{\mathbb{Z}})` has finite exponent. Taking $`\varpi = p` in a $`p`-adic
field, this is how $`K^x` is compared with its deep units, on which the logarithm is an isomorphism.
-/
theorem exists_forall_pow_eq_mem_unitFiltration_mul_zpow (i : ℕ) {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ ≠ 1) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ u : Kˣ, ∃ w ∈ unitFiltration K i, ∃ k : ℤ, u ^ M = w * ϖ ^ k := by
  set e := (normalizedValuation K ϖ).toAdd
  have he : e ≠ 0 := by simpa [e] using hϖ
  set R := (unitFiltration K i).relIndex (unitFiltration K 0)
  refine ⟨e.natAbs * R, mul_ne_zero (Int.natAbs_ne_zero.mpr he) Subgroup.relIndex_ne_zero,
    fun u ↦ ?_⟩
  -- `u ^ |e|` and `ϖ ^ (± v_K(u))` have the same valuation, so their quotient is a unit.
  set k := (normalizedValuation K u).toAdd
  set w₀ : Kˣ := u ^ e.natAbs * ϖ ^ (-(k * e.sign))
  have hw₀ : w₀ ∈ unitFiltration K 0 := by
    rw [← ker_normalizedValuation, MonoidHom.mem_ker, ← toAdd_eq_zero]
    simp only [w₀, map_mul, map_pow, map_zpow, toAdd_mul, toAdd_pow, toAdd_zpow, smul_eq_mul]
    rw [nsmul_eq_mul, ← Int.sign_mul_self e]
    ring
  refine ⟨w₀ ^ R, Subgroup.pow_relIndex_mem _ hw₀, k * e.sign * R, ?_⟩
  rw [mul_pow, mul_assoc, ← zpow_natCast (ϖ ^ _), ← zpow_mul, ← zpow_add, pow_mul]
  simp

/-! ### Residual finiteness -/

variable (K) in
/-- *The multiplicative group of a nonarchimedean local field is residually finite*: the subgroups
of finite index of $`K^x` intersect in $`1`. Through the splitting
$`K^x \simeq \mathbb{Z} \times U(K,0)` attached to a uniformizer, $`x` lies in the kernel of the
reduction of its valuation modulo every $`n \ge 1`, so it is a unit, and in the kernel of
$`U(K,0) \to U(K,0) / U(K,i)` for every $`i`, so it lies in $`\bigcap_i U(K,i) = 1`. -/
instance residuallyFinite_units : Group.ResiduallyFinite Kˣ := by
  rw [Group.residuallyFinite_iff_forall_finiteIndex]
  intro x hx
  -- the valuation of `x` is divisible by every positive integer, so it vanishes
  have hv : normalizedValuation K x = 1 := by
    set k := (normalizedValuation K x).toAdd
    let f : Kˣ →* Multiplicative (ZMod (k.natAbs + 1)) :=
      (normalizedValuationMod K (k.natAbs + 1)).toMultiplicativeRight
    have hk : (k : ZMod (k.natAbs + 1)) = 0 := by
      simpa [f] using congrArg Multiplicative.toAdd (hx f.ker)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
    rw [← toAdd_eq_zero]
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hk (by omega)
  -- `x` lies in every step of the unit filtration
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  have hU (i : ℕ) : x ∈ unitFiltration K i := by
    let f : Kˣ →* unitFiltration K 0 ⧸ (unitFiltration K i).subgroupOf (unitFiltration K 0) :=
      (QuotientGroup.mk' _).comp
        ((MonoidHom.snd _ _).comp (unitsEquivIntProd K ϖ hϖ).toMulEquiv.toMonoidHom)
    have hx' : ((unitsEquivIntProd K ϖ hϖ x).2 : Kˣ) ∈ unitFiltration K i :=
      Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 (hx f.ker))
    rwa [coe_unitsEquivIntProd_apply_snd, hv, toAdd_one, neg_zero,
      zpow_zero, mul_one] at hx'
  rw [← Subgroup.mem_bot, ← iInf_unitFiltration, Subgroup.mem_iInf]
  exact hU

end TauCeti
