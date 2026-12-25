/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import TauCeti.Analysis.Normed.Algebra.NoSmallSubgroups
public import TauCeti.NumberTheory.LocalField.Norm.Open
public import TauCeti.NumberTheory.LocalField.Unramified.Basic

import TauCeti.NumberTheory.ClassFieldTheory.Local.Reciprocity
import TauCeti.NumberTheory.LocalField.InertiaDegree
import TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Local conductors

Let $`K` be a nonarchimedean local field with unit filtration $`U(K,n)`. The steps $`U(K,n)` form a
basis of open neighbourhoods of $`1` in $`K^x` consisting of subgroups, so every open subgroup of
$`K^x` contains one of them, and so does the kernel of every continuous character
$`K^x \to \mathbb{C}^x`. The least such step is the conductor.

* For a finite separable extension $`L/K` the norm group $`N_{L/K}(L^x)` is open, and the
  *conductor exponent* $`c(L/K)` is the least $`n` with $`U(K,n) \subseteq N_{L/K}(L^x)`. The
  *conductor* of $`L/K` is the ideal $`\mathfrak{m}_K^c(L/K)` of $`\mathcal{O}[K]`.
* For a continuous character $`\chi : K^x \to \mathbb{C}^x`, the *character conductor exponent* is
  the least $`n` with $`U(K,n) \subseteq \ker \chi`. Attainment uses that $`\mathbb{C}^x` has no
  small subgroups: continuity alone does not suffice, as the identity of $`K^x` is trivial on no
  step of the filtration.

Both are attained minima
({forward (full := TauCeti.ClassFieldTheory.unitFiltration_conductorExponent_le_normGroup)}`unitFiltration_conductorExponent_le_normGroup`,
{forward (full := TauCeti.ClassFieldTheory.unitFiltration_characterConductorExp_le_ker)}`unitFiltration_characterConductorExp_le_ker`),
characterized by
{forward (full := TauCeti.ClassFieldTheory.conductorExponent_le_iff)}`conductorExponent_le_iff` and
{forward (full := TauCeti.ClassFieldTheory.characterConductorExp_le_iff)}`characterConductorExp_le_iff`.

The conductor detects ramification. If $`L/K` is unramified, the norm maps the units of $`L` onto
those of $`K`, so the conductor exponent is $`0`. Conversely, for a finite *abelian* extension,
local reciprocity gives $`[K^x : N_{L/K}(L^x)] = [L : K]`. If the units of $`K` are norms, the norm
group contains every element whose valuation is a multiple of the residue degree $`f`, since the
norm of a uniformizer of $`L` has valuation $`f`. Its index is then at most $`f`, so $`[L : K] = f`
and $`L/K` is unramified
({forward (full := TauCeti.ClassFieldTheory.conductorExponent_eq_zero_iff)}`conductorExponent_eq_zero_iff`).
The abelian hypothesis cannot be dropped: by norm limitation a nonabelian extension has the norm
group of its maximal abelian subextension, which may be unramified while the extension itself is
not.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.conductorExponent` K L (for $`L/K`): the least $`n` with
  $`U(K,n) \subseteq N_{L/K}(L^x)`.
* {forward}`TauCeti.ClassFieldTheory.conductorIdeal` K L (for $`L/K`): the conductor
  $`\mathfrak{m}_K^c(L/K)` of $`L/K`.
* {forward}`TauCeti.ClassFieldTheory.characterConductorExp` K χ: the least $`n` with
  $`U(K,n) \subseteq \ker \chi`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.conductorExponent_le_iff`: $`c(L/K) \le n` exactly when
  $`U(K,n) \subseteq N_{L/K}(L^x)`.
* {forward}`TauCeti.ClassFieldTheory.conductorExponent_eq_zero_of_isUnramified`: an unramified
  extension has conductor exponent $`0`.
* {forward}`TauCeti.ClassFieldTheory.conductorExponent_eq_zero_iff`: a finite abelian extension has
  conductor exponent $`0` exactly when it is unramified.
* {forward}`TauCeti.ClassFieldTheory.characterConductorExp_le_iff`: the character conductor exponent
  of $`\chi` is at most $`n` exactly when $`\chi` is trivial on $`U(K,n)`.
* {forward}`TauCeti.ClassFieldTheory.characterConductorExp_mul_of_unitFiltration_zero_le_ker`:
  twisting by an unramified character does not change the character conductor exponent.

## References

* J.-P. Serre, _Local Fields_, Chapter XV, §2.
* J. Neukirch, _Algebraic Number Theory_, Chapter V, §1.
-/

public section

noncomputable section

open ValuativeRel IsLocalRing

namespace TauCeti.ClassFieldTheory

/-! ### The conductor of a finite extension -/

section Extension

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L]

open Classical in
/-- The *conductor exponent* of a finite separable extension $`L/K` of a nonarchimedean local field:
the least $`n` such that the step $`U(K,n)` of the unit filtration consists of norms from {lean}`L`.
Such an $`n` exists because the norm group is open ({name}`exists_unitFiltration_le_normGroup`), so
the minimum is attained ({forward}`unitFiltration_conductorExponent_le_normGroup`). -/
def conductorExponent : ℕ :=
  Nat.find (exists_unitFiltration_le_normGroup (K := K) (L := L))

/-- The *conductor* of a finite separable extension $`L/K` of a nonarchimedean local field: the
ideal $`\mathfrak{m}_K^c(L/K)` of $`\mathcal{O}[K]`, where $`c(L/K)` is the conductor exponent. -/
def conductorIdeal : Ideal 𝒪[K] :=
  𝓂[K] ^ conductorExponent K L

/-- The conductor is the power of the maximal ideal given by the conductor exponent. -/
theorem conductorIdeal_def : conductorIdeal K L = 𝓂[K] ^ conductorExponent K L :=
  (rfl)

/-- The conductor is the unit ideal exactly when the conductor exponent is $`0`. -/
@[simp]
theorem conductorIdeal_eq_top_iff : conductorIdeal K L = ⊤ ↔ conductorExponent K L = 0 := by
  simp [conductorIdeal_def, (maximalIdeal.isMaximal 𝒪[K]).ne_top]

/-- *The conductor exponent is attained*: $`U(K, c(L/K))` consists of norms from {lean}`L`. -/
theorem unitFiltration_conductorExponent_le_normGroup :
    unitFiltration K (conductorExponent K L) ≤ normGroup K L :=
  open Classical in Nat.find_spec (exists_unitFiltration_le_normGroup (K := K) (L := L))

/-- *The characterizing property of the conductor exponent*: $`c(L/K) \le n` exactly when every
element of $`U(K,n)` is a norm from {lean}`L`. -/
theorem conductorExponent_le_iff {n : ℕ} :
    conductorExponent K L ≤ n ↔ unitFiltration K n ≤ normGroup K L :=
  ⟨fun h ↦ (unitFiltration_antitone h).trans (unitFiltration_conductorExponent_le_normGroup K L),
    fun h ↦ open Classical in Nat.find_min' _ h⟩

/-! ### Ramification and the conductor -/

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L]

/-- *An unramified extension has conductor exponent $`0`*: its norm maps the units of {lean}`L` onto
the units of {lean}`K`. -/
theorem conductorExponent_eq_zero_of_isUnramified [IsUnramified K L] :
    conductorExponent K L = 0 := by
  have h : unitFiltration K 0 ≤ normGroup K L := by
    rw [← map_normUnits_unitFiltration K L 0]
    rintro _ ⟨y, -, rfl⟩
    exact mem_normGroup_iff.2 ⟨y, by simp⟩
  exact Nat.eq_zero_of_le_zero ((conductorExponent_le_iff K L).2 h)

end Extension

/-! ### The unramified criterion for abelian extensions -/

section Abelian

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  [IsAbelianGalois K L]

/-- *A finite abelian extension with conductor exponent $`0` is unramified.* -/
theorem isUnramified_of_conductorExponent_eq_zero
    (h : conductorExponent K L = 0) : IsUnramified K L := by
  have hU : unitFiltration K 0 ≤ normGroup K L := (conductorExponent_le_iff K L).1 h.le
  have hf := inertiaDegree_pos (K := K) (L := L)
  have hdvd := Subgroup.index_dvd_of_le (comap_zmultiples_inertiaDegree_le_normGroup hU)
  rw [Subgroup.index_comap_of_surjective _ normalizedValuation_surjective,
    AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_natCast,
    index_normGroup_of_isMulCommutative, ← ramificationIndex_mul_inertiaDegree K L] at hdvd
  rw [isUnramified_iff_ramificationIndex_eq_one]
  exact Nat.dvd_one.mp <| (Nat.mul_dvd_mul_iff_right hf).mp (by rwa [one_mul])

/-- *The unramified criterion for the conductor*: a finite abelian extension of nonarchimedean local
fields has conductor exponent $`0`, that is, every unit of {lean}`K` is a norm, exactly when it is
unramified. -/
@[simp]
theorem conductorExponent_eq_zero_iff :
    conductorExponent K L = 0 ↔ IsUnramified K L :=
  ⟨isUnramified_of_conductorExponent_eq_zero K L,
    fun _ ↦ conductorExponent_eq_zero_of_isUnramified K L⟩

end Abelian

/-! ### The conductor of a character -/

section Character

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- A continuous character $`K^x \to \mathbb{C}^x` is trivial on a step of the unit filtration: the
steps are arbitrarily small subgroups, and $`\mathbb{C}^x` has no small subgroups. -/
theorem exists_unitFiltration_le_ker (χ : Kˣ →ₜ* ℂˣ) : ∃ n, unitFiltration K n ≤ χ.ker := by
  obtain ⟨N, hN, hNker⟩ := χ.exists_mem_nhds_one_forall_le_ker
  obtain ⟨n, -, hn⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.mp hN
  exact ⟨n, hNker _ hn⟩

/-- The *conductor exponent of a continuous character* $`\chi : K^x \to \mathbb{C}^x`: the least
$`n` such that {lean}`χ` is trivial on the step $`U(K,n)` of the unit filtration. The minimum is
attained ({forward}`unitFiltration_characterConductorExp_le_ker`). -/
def characterConductorExp (χ : Kˣ →ₜ* ℂˣ) : ℕ :=
  sInf {n : ℕ | unitFiltration K n ≤ χ.ker}

/-- *The character conductor exponent is attained*: {lean}`χ` is trivial on
$`U(K, \operatorname{characterConductorExp}(K, \chi))`. -/
theorem unitFiltration_characterConductorExp_le_ker (χ : Kˣ →ₜ* ℂˣ) :
    unitFiltration K (characterConductorExp K χ) ≤ χ.ker :=
  Nat.sInf_mem (s := {n : ℕ | unitFiltration K n ≤ χ.ker}) (exists_unitFiltration_le_ker K χ)

/-- *The characterizing property of the character conductor exponent*: it is at most {lean}`n`
exactly when {lean}`χ` is trivial on $`U(K,n)`. -/
theorem characterConductorExp_le_iff (χ : Kˣ →ₜ* ℂˣ) {n : ℕ} :
    characterConductorExp K χ ≤ n ↔ unitFiltration K n ≤ χ.ker :=
  ⟨fun h ↦ (unitFiltration_antitone h).trans (unitFiltration_characterConductorExp_le_ker K χ),
    fun h ↦ Nat.sInf_le h⟩

/-- A continuous character has conductor exponent $`0` exactly when it is *unramified*, that is,
trivial on the units $`U(K,0)` of $`\mathcal{O}[K]`. -/
@[simp]
theorem characterConductorExp_eq_zero_iff (χ : Kˣ →ₜ* ℂˣ) :
    characterConductorExp K χ = 0 ↔ unitFiltration K 0 ≤ χ.ker := by
  rw [← Nat.le_zero, characterConductorExp_le_iff]

/-- *Twisting by an unramified character preserves the conductor exponent*: if {lean}`χ` is trivial
on $`U(K,0)`, then $`c(\omega \chi) = c(\omega)`. -/
theorem characterConductorExp_mul_of_unitFiltration_zero_le_ker (ω χ : Kˣ →ₜ* ℂˣ)
    (hχ : unitFiltration K 0 ≤ χ.ker) :
    characterConductorExp K (ω * χ) = characterConductorExp K ω := by
  -- On every step `U(K,n) ⊆ U(K,0)` the twist `χ` is trivial, so the two kernels agree there.
  have h (n : ℕ) : unitFiltration K n ≤ (ω * χ).ker ↔ unitFiltration K n ≤ ω.ker := by
    refine forall₂_congr fun u hu ↦ ?_
    have hu' : χ u = 1 := hχ (unitFiltration_antitone (Nat.zero_le n) hu)
    simp [MonoidHom.mem_ker, hu']
  refine le_antisymm ?_ ?_
  · rw [characterConductorExp_le_iff, h]
    exact unitFiltration_characterConductorExp_le_ker K ω
  · rw [characterConductorExp_le_iff, ← h]
    exact unitFiltration_characterConductorExp_le_ker K _

end Character

end TauCeti.ClassFieldTheory
