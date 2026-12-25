/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Parabolic
import TauCeti.GroupTheory.Coxeter.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Weyl.Chamber
import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The cohomological weight dictionary of higher Coleman theory

Let $`G` be a reductive group with a Borel subgroup $`B \subseteq P` inside the parabolic subgroup
$`P` of a Hodge cocharacter, with Levi subgroup $`M` and Weyl group $`W_M \subseteq W`, and let
$`w_0,M` be the longest element of $`W_M`. The strata of the flag variety relevant to higher Hida
and Coleman theory are indexed by Kostant's representatives $`{}^M W`, the minimal elements of the
cosets $`W_M w`. To an automorphic vector bundle of $`M`-dominant weight $`\kappa` and a stratum
$`w`, Boxer and Pilloni attach a weight $`\nu_w(\kappa)` of the torus, and conversely; and coherent
Serre duality replaces $`\kappa` by a dual weight $`\kappa^\vee`. In the root datum of $`G`, with
$`\rho` the half-sum of the positive roots and $`2\rho_{nc}` the sum of the roots of the unipotent
radical of $`P`:

* $`\nu_w(\kappa) = -w^{-1} w_0,M (\kappa + \rho) - \rho` ({forward}`TauCeti.stratumTorusWeight`);
* $`\kappa_w(\nu) = -w_0,M w (\nu + \rho) - \rho` ({forward}`TauCeti.stratumBundleWeight`);
* $`\kappa^\vee = -w_0,M \kappa - 2\rho_{nc}` ({forward}`TauCeti.serreDualWeight`);
* the strata compatible with $`\kappa` for the two cohomology theories with supports,
  $`C_{\kappa}^+ = \{w \in {}^M W \mid -w^{-1} w_0,M (\kappa + \rho) \text{ is dominant}\}`
  ({forward}`TauCeti.plusCompatibleStrata`) and
  $`C_{\kappa}^- = \{w \in {}^M W \mid w^{-1} (\kappa + \rho) \text{ is dominant}\}`
  ({forward}`TauCeti.minusCompatibleStrata`).

The parabolic is encoded by its set $`J` of simple roots and $`W_M` by the standard parabolic
subgroup {name}`CoxeterSystem.parabolic` of $`J` in the Coxeter system
{name}`TauCeti.weylCoxeterSystem` of $`P` and $`b`; Kostant's representatives $`w` of the cosets
$`W_M w` are the $`w` for which $`w^{-1}` is a minimal coset representative for $`J`
({name}`CoxeterSystem.IsMinimalCosetRep`).

The main results are:

* $`\nu_w` and $`\kappa_w` are mutually inverse
  ({forward}`TauCeti.stratumTorusWeight_stratumBundleWeight`,
  {forward}`TauCeti.stratumBundleWeight_stratumTorusWeight`), and $`w \in C_{\kappa}^+` exactly when
  $`\nu_w(\kappa) + \rho` is dominant
  ({forward}`TauCeti.mem_plusCompatibleStrata_iff_stratumTorusWeight`). For two strata,
  $`\nu_w(\kappa) - \nu_{w'}(\kappa) = x - w'^{-1} w x` with $`x = -w^{-1} w_0,M (\kappa + \rho)`
  ({forward}`TauCeti.stratumTorusWeight_sub_stratumTorusWeight`).
* $`\kappa^\vee + \rho = -w_0,M (\kappa + \rho)`
  ({forward}`TauCeti.serreDualWeight_add_weylVector`), because $`w_0,M` negates the positive roots
  of $`M` and permutes the others, so $`w_0,M \rho = 2\rho_{nc} - \rho`
  ({name}`TauCeti.smul_weylVector_eq_twoParabolicWeylVector_sub`). Hence *Serre duality is an
  involution exchanging the two theories*: $`(\kappa^\vee)^\vee = \kappa`
  ({forward}`TauCeti.serreDualWeight_serreDualWeight`,
  {forward}`TauCeti.serreDualWeight_serreDualWeight_of_forall_length_le`), and
  $`C_{\kappa^\vee}^+ = C_{\kappa}^-`, $`C_{\kappa^\vee}^- = C_{\kappa}^+`
  ({forward}`TauCeti.plusCompatibleStrata_serreDualWeight`,
  {forward}`TauCeti.minusCompatibleStrata_serreDualWeight`).
* *A regular $`\kappa + \rho` has at most one compatible stratum* for each theory
  ({forward}`TauCeti.plusCompatibleStrata_subsingleton`,
  {forward}`TauCeti.minusCompatibleStrata_subsingleton`), since the Weyl group acts freely on
  regular weights; a singular one may have several.
* *The Kostant involution $`w \mapsto w_0,M w w_0` exchanges the two theories at a fixed weight*,
  for $`w_0` the longest element of $`W`: $`w_0,M w w_0 \in C_{\kappa}^+` exactly when
  $`w \in C_{\kappa}^-` ({forward}`TauCeti.mul_mul_longestElement_mem_plusCompatibleStrata_iff`). It
  sends $`\mathcal{l}(w)` to $`d - \mathcal{l}(w)`
  ({name}`TauCeti.length_mul_mul_longestElement_add_length`), where $`d = |\Phi_u|` is the dimension
  of the flag variety $`G / P`, so for a regular $`\kappa + \rho` the compatible strata
  $`w^+ \in C_{\kappa}^+` and $`w^- \in C_{\kappa}^-` have
  $`\mathcal{l}(w^+) + \mathcal{l}(w^-) = d`
  ({forward}`TauCeti.length_add_length_eq_ncard_unipotentRoots`): the degree
  $`\mathcal{l}^+(w^+) = \mathcal{l}(w^+)` of the $`+` theory equals the degree
  $`\mathcal{l}^-(w^-) = d - \mathcal{l}(w^-)` of the $`-` theory.
* *Compatible strata exist* when $`\kappa + \rho` is strictly dominant for $`M`, in particular when
  $`\kappa` is $`M`-dominant: then the minimality condition in $`C_{\kappa}^{\pm}` is automatic
  ({forward}`TauCeti.mem_minusCompatibleStrata_iff_of_forall_coroot'_pos`,
  {forward}`TauCeti.mem_plusCompatibleStrata_iff_of_forall_coroot'_pos`), and moving
  $`\kappa + \rho` into the dominant chamber produces a compatible stratum
  ({forward}`TauCeti.minusCompatibleStrata_nonempty`,
  {forward}`TauCeti.plusCompatibleStrata_nonempty`). If moreover $`\kappa + \rho` is regular, there
  is exactly one ({forward}`TauCeti.exists_minusCompatibleStrata_eq_singleton`,
  {forward}`TauCeti.exists_plusCompatibleStrata_eq_singleton`).

The formulas are stated on the real (or rational) weight space $`M` of the root datum, where $`\rho`
lives; on the character lattice they agree with the lattice formulas of Boxer–Pilloni, the
differences $`w \rho - \rho` and $`2\rho_{nc}` being sums of roots.

## References

* G. Boxer and V. Pilloni, _Higher Coleman theory_, §§1.1–1.3, §4.1, §5.11 and §6.5.4.
* G. Boxer and V. Pilloni, _Higher Hida theory for Siegel modular forms_, §1.3.
-/

public section

namespace TauCeti

open RootPairing

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] (b : P.Base)

/-! ### The weights of a stratum -/

section Weights

variable [Invertible (2 : R)]

/-- The torus weight $`\nu_w(\kappa) = -w^{-1} w_0,M (\kappa + \rho) - \rho` attached to a bundle
weight {lean}`κ` on the stratum {lean}`w`, for {lean}`w₀` the longest element of the Levi Weyl
group. -/
noncomputable def stratumTorusWeight (w₀ w : P.weylGroup) (κ : M) : M :=
  -((w⁻¹ * w₀) • (κ + weylVector P b)) - weylVector P b

/-- The bundle weight $`\kappa_w(\nu) = -w_0,M w (\nu + \rho) - \rho` attached to a torus weight
{lean}`ν` on the stratum {lean}`w`, for {lean}`w₀` the longest element of the Levi Weyl group. -/
noncomputable def stratumBundleWeight (w₀ w : P.weylGroup) (ν : M) : M :=
  -((w₀ * w) • (ν + weylVector P b)) - weylVector P b

variable {P b} {w₀ w : P.weylGroup}

lemma stratumTorusWeight_def (κ : M) :
    stratumTorusWeight P b w₀ w κ = -((w⁻¹ * w₀) • (κ + weylVector P b)) - weylVector P b :=
  (rfl)

lemma stratumBundleWeight_def (ν : M) :
    stratumBundleWeight P b w₀ w ν = -((w₀ * w) • (ν + weylVector P b)) - weylVector P b :=
  (rfl)

/-- The $`\rho`-shift of $`\nu_w(\kappa)` is $`-w^{-1} w_0,M (\kappa + \rho)`. -/
@[simp]
theorem stratumTorusWeight_add_weylVector (κ : M) :
    stratumTorusWeight P b w₀ w κ + weylVector P b = -((w⁻¹ * w₀) • (κ + weylVector P b)) := by
  rw [stratumTorusWeight_def, sub_add_cancel]

/-- *The difference of the torus weights of two strata* is $`x - w'^{-1} w x` for
$`x = -w^{-1} w_0,M (\kappa + \rho)`, the $`\rho`-shift of $`\nu_w(\kappa)`. -/
theorem stratumTorusWeight_sub_stratumTorusWeight (w' : P.weylGroup) (κ : M) :
    stratumTorusWeight P b w₀ w κ - stratumTorusWeight P b w₀ w' κ =
      -((w⁻¹ * w₀) • (κ + weylVector P b)) -
        (w'⁻¹ * w) • -((w⁻¹ * w₀) • (κ + weylVector P b)) := by
  rw [← add_sub_add_right_eq_sub _ _ (weylVector P b), stratumTorusWeight_add_weylVector,
    stratumTorusWeight_add_weylVector, smul_neg, smul_smul, mul_assoc, mul_inv_cancel_left]

/-- The $`\rho`-shift of $`\kappa_w(\nu)` is $`-w_0,M w (\nu + \rho)`. -/
@[simp]
theorem stratumBundleWeight_add_weylVector (ν : M) :
    stratumBundleWeight P b w₀ w ν + weylVector P b = -((w₀ * w) • (ν + weylVector P b)) := by
  rw [stratumBundleWeight_def, sub_add_cancel]

/-- *$`\nu_w` inverts $`\kappa_w`*, for an involution {lean}`w₀`. -/
@[simp]
theorem stratumTorusWeight_stratumBundleWeight (h₀ : w₀ * w₀ = 1) (ν : M) :
    stratumTorusWeight P b w₀ w (stratumBundleWeight P b w₀ w ν) = ν := by
  have h₀' (v : P.weylGroup) : w₀ * (w₀ * v) = v := by rw [← mul_assoc, h₀, one_mul]
  simp [stratumTorusWeight_def, smul_smul, mul_assoc, h₀']

/-- *$`\kappa_w` inverts $`\nu_w`*, for an involution {lean}`w₀`. -/
@[simp]
theorem stratumBundleWeight_stratumTorusWeight (h₀ : w₀ * w₀ = 1) (κ : M) :
    stratumBundleWeight P b w₀ w (stratumTorusWeight P b w₀ w κ) = κ := by
  simp [stratumBundleWeight_def, smul_smul, ← mul_assoc, h₀]

end Weights

/-! ### Serre duality -/

section SerreDual

variable (J : Set b.support)

/-- The *Serre dual weight* $`\kappa^\vee = -w_0,M \kappa - 2\rho_{nc}` of a bundle weight
{lean}`κ`, for {lean}`w₀` the longest element of the Weyl group of the Levi subgroup of {lean}`J`.
On a Shimura variety with Hodge parabolic $`P_J`, whose canonical bundle has weight $`-2\rho_{nc}`,
coherent Serre duality pairs the cohomology of the automorphic bundle of weight {lean}`κ` with that
of weight $`\kappa^\vee`. -/
noncomputable def serreDualWeight (w₀ : P.weylGroup) (κ : M) : M :=
  -(w₀ • κ) - twoParabolicWeylVector P b J

variable {P b J} {w₀ : P.weylGroup}

lemma serreDualWeight_def (κ : M) :
    serreDualWeight P b J w₀ κ = -(w₀ • κ) - twoParabolicWeylVector P b J :=
  (rfl)

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- *Serre duality is an involution*: $`(\kappa^\vee)^\vee = \kappa`. -/
@[simp]
theorem serreDualWeight_serreDualWeight (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
    (h₀ : w₀ * w₀ = 1) (κ : M) :
    serreDualWeight P b J w₀ (serreDualWeight P b J w₀ κ) = κ := by
  simp [serreDualWeight_def, smul_sub, smul_smul, h₀, smul_twoParabolicWeylVector P b J hw₀]

variable (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
  (hmax : ∀ v ∈ (weylCoxeterSystem P b).parabolic J,
    (weylCoxeterSystem P b).length v ≤ (weylCoxeterSystem P b).length w₀)

include hw₀ hmax in
/-- *Serre duality is an involution* when {lean}`w₀` is the longest element of the Levi Weyl group
$`W_M`: $`(\kappa^\vee)^\vee = \kappa`. -/
theorem serreDualWeight_serreDualWeight_of_forall_length_le (κ : M) :
    serreDualWeight P b J w₀ (serreDualWeight P b J w₀ κ) = κ :=
  serreDualWeight_serreDualWeight hw₀
    ((weylCoxeterSystem P b).mul_self_of_forall_length_le hw₀ hmax) κ

variable [Invertible (2 : R)]

include hw₀ hmax in
/-- *The $`\rho`-shift of the Serre dual weight* is $`\kappa^\vee + \rho = -w_0,M (\kappa + \rho)`.
-/
theorem serreDualWeight_add_weylVector (κ : M) :
    serreDualWeight P b J w₀ κ + weylVector P b = -(w₀ • (κ + weylVector P b)) := by
  rw [serreDualWeight_def, smul_add, smul_weylVector_eq_twoParabolicWeylVector_sub hw₀ hmax]
  abel

include hw₀ hmax in
/-- The torus weight of the Serre dual weight on a stratum {lean}`w` is
$`w^{-1} (\kappa + \rho) - \rho`. -/
theorem stratumTorusWeight_serreDualWeight (w : P.weylGroup) (κ : M) :
    stratumTorusWeight P b w₀ w (serreDualWeight P b J w₀ κ) =
      w⁻¹ • (κ + weylVector P b) - weylVector P b := by
  rw [stratumTorusWeight_def, serreDualWeight_add_weylVector hw₀ hmax, smul_neg, neg_neg,
    smul_smul, (weylCoxeterSystem P b).mul_mul_cancel_right_of_forall_length_le hw₀ hmax]

end SerreDual

/-! ### Compatible strata -/

section Compatible

variable [Invertible (2 : R)] [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic]
  [P.IsReduced] (J : Set b.support)

/-- The strata
$`C_{\kappa}^+ = \{w \in {}^M W \mid -w^{-1} w_0,M (\kappa + \rho) \text{ is dominant}\}`
*compatible with {lean}`κ`* for cohomology with the $`+` supports, where $`{}^M W` is the set of
minimal representatives $`w` of the cosets $`W_M w` of the Weyl group of the Levi subgroup of
{lean}`J`. -/
def plusCompatibleStrata (w₀ : P.weylGroup) (κ : M) : Set P.weylGroup :=
  {w | (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ ∧
    -((w⁻¹ * w₀) • (κ + weylVector P b)) ∈ dominantChamber P b}

/-- The strata $`C_{\kappa}^- = \{w \in {}^M W \mid w^{-1} (\kappa + \rho) \text{ is dominant}\}`
*compatible with {lean}`κ`* for cohomology with the $`-` supports, where $`{}^M W` is the set of
minimal representatives $`w` of the cosets $`W_M w` of the Weyl group of the Levi subgroup of
{lean}`J`. -/
def minusCompatibleStrata (κ : M) : Set P.weylGroup :=
  {w | (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ ∧
    w⁻¹ • (κ + weylVector P b) ∈ dominantChamber P b}

variable {P b J} {w₀ w : P.weylGroup} {κ : M}

@[simp]
lemma mem_plusCompatibleStrata :
    w ∈ plusCompatibleStrata P b J w₀ κ ↔ (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ ∧
      -((w⁻¹ * w₀) • (κ + weylVector P b)) ∈ dominantChamber P b :=
  Iff.rfl

@[simp]
lemma mem_minusCompatibleStrata :
    w ∈ minusCompatibleStrata P b J κ ↔ (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ ∧
      w⁻¹ • (κ + weylVector P b) ∈ dominantChamber P b :=
  Iff.rfl

/-- *The compatibility test reads off the torus weight*: $`w \in C_{\kappa}^+` exactly when
$`w \in {}^M W` and $`\nu_w(\kappa) + \rho` is dominant. -/
theorem mem_plusCompatibleStrata_iff_stratumTorusWeight :
    w ∈ plusCompatibleStrata P b J w₀ κ ↔ (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ ∧
      stratumTorusWeight P b w₀ w κ + weylVector P b ∈ dominantChamber P b := by
  rw [stratumTorusWeight_add_weylVector, mem_plusCompatibleStrata]

/-- *A regular $`\kappa + \rho` has at most one stratum compatible with {lean}`κ` for the $`-`
supports.* -/
theorem minusCompatibleStrata_subsingleton [P.flip.IsReduced]
    (hκ : IsRegularWeight P (κ + weylVector P b)) :
    (minusCompatibleStrata P b J κ).Subsingleton := fun _ hw _ hw' ↦
  inv_injective (eq_of_smul_mem_dominantChamber_of_isRegularWeight P b hκ hw.2 hw'.2)

/-- *A regular $`\kappa + \rho` has at most one stratum compatible with {lean}`κ` for the $`+`
supports.* -/
theorem plusCompatibleStrata_subsingleton [P.flip.IsReduced]
    (hκ : IsRegularWeight P (κ + weylVector P b)) :
    (plusCompatibleStrata P b J w₀ κ).Subsingleton := by
  intro w hw w' hw'
  have hreg : IsRegularWeight P (-(w₀ • (κ + weylVector P b))) := by
    rwa [isRegularWeight_neg, isRegularWeight_smul]
  rw [mem_plusCompatibleStrata, mul_smul, ← smul_neg] at hw hw'
  exact inv_injective (eq_of_smul_mem_dominantChamber_of_isRegularWeight P b hreg hw.2 hw'.2)

variable (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
  (hmax : ∀ v ∈ (weylCoxeterSystem P b).parabolic J,
    (weylCoxeterSystem P b).length v ≤ (weylCoxeterSystem P b).length w₀)

include hw₀ hmax in
/-- *Serre duality exchanges the two theories*: the strata compatible with $`\kappa^\vee` for the
$`+` supports are those compatible with {lean}`κ` for the $`-` supports. -/
theorem plusCompatibleStrata_serreDualWeight (κ : M) :
    plusCompatibleStrata P b J w₀ (serreDualWeight P b J w₀ κ) = minusCompatibleStrata P b J κ := by
  ext w
  simp [serreDualWeight_add_weylVector hw₀ hmax, smul_smul, mul_assoc,
    (weylCoxeterSystem P b).mul_self_of_forall_length_le hw₀ hmax]

include hw₀ hmax in
/-- *Serre duality exchanges the two theories*: the strata compatible with $`\kappa^\vee` for the
$`-` supports are those compatible with {lean}`κ` for the $`+` supports. -/
theorem minusCompatibleStrata_serreDualWeight (κ : M) :
    minusCompatibleStrata P b J (serreDualWeight P b J w₀ κ) = plusCompatibleStrata P b J w₀ κ := by
  ext w
  rw [mem_plusCompatibleStrata, mem_minusCompatibleStrata,
    serreDualWeight_add_weylVector hw₀ hmax, smul_neg, smul_smul]

/-! ### The Kostant involution -/

variable [P.flip.IsReduced]

include hw₀ hmax in
/-- *The Kostant involution exchanges the two theories at a fixed weight*: $`w_0,M w w_0` is
compatible with {lean}`κ` for the $`+` supports exactly when {lean}`w` is compatible with {lean}`κ`
for the $`-` supports, where {lean}`w₀` is the longest element of $`W`. -/
theorem mul_mul_longestElement_mem_plusCompatibleStrata_iff :
    w₀ * w * longestElement P b ∈ plusCompatibleStrata P b J w₀ κ ↔
      w ∈ minusCompatibleStrata P b J κ := by
  have hlong := isLongest_longestElement P b
  have hinv : (w₀ * w * longestElement P b)⁻¹ * w₀ = longestElement P b * w⁻¹ := by
    rw [hlong.mul_mul_inv hw₀ hmax, mul_assoc,
      (weylCoxeterSystem P b).mul_self_of_forall_length_le hw₀ hmax, mul_one]
  rw [mem_plusCompatibleStrata, mem_minusCompatibleStrata, hinv, mul_smul]
  refine and_congr ⟨fun h ↦ ?_, hlong.isMinimalCosetRep_inv_mul_mul hw₀ hmax⟩
    ⟨fun h ↦ ?_, neg_smul_mem_dominantChamber_longestElement⟩
  · have := hlong.isMinimalCosetRep_inv_mul_mul hw₀ hmax h
    rwa [hlong.mul_mul_mul_mul_cancel hw₀ hmax] at this
  · simpa [smul_smul_longestElement] using neg_smul_mem_dominantChamber_longestElement h

include hw₀ hmax in
/-- *The Kostant involution exchanges the two theories at a fixed weight*: $`w_0,M w w_0` is
compatible with {lean}`κ` for the $`-` supports exactly when {lean}`w` is compatible with {lean}`κ`
for the $`+` supports, where {lean}`w₀` is the longest element of $`W`. -/
theorem mul_mul_longestElement_mem_minusCompatibleStrata_iff :
    w₀ * w * longestElement P b ∈ minusCompatibleStrata P b J κ ↔
      w ∈ plusCompatibleStrata P b J w₀ κ := by
  rw [← mul_mul_longestElement_mem_plusCompatibleStrata_iff hw₀ hmax,
    (isLongest_longestElement P b).mul_mul_mul_mul_cancel hw₀ hmax]

include hw₀ hmax in
/-- *The strata compatible with a regular weight for the two theories have complementary lengths.*
If $`\kappa + \rho` is regular, $`w \in C_{\kappa}^+` and $`w' \in C_{\kappa}^-`, then
$`\mathcal{l}(w) + \mathcal{l}(w') = d`, where $`d = |\Phi_u|` is the dimension of $`G / P`: the
degree $`\mathcal{l}^+(w) = \mathcal{l}(w)` attached to {lean}`w` equals the degree
$`\mathcal{l}^-(w') = d - \mathcal{l}(w')` attached to {lean}`w'`. -/
theorem length_add_length_eq_ncard_unipotentRoots (hreg : IsRegularWeight P (κ + weylVector P b))
    {w' : P.weylGroup} (hw : w ∈ plusCompatibleStrata P b J w₀ κ)
    (hw' : w' ∈ minusCompatibleStrata P b J κ) :
    (weylCoxeterSystem P b).length w + (weylCoxeterSystem P b).length w' =
      (unipotentRoots P b J).ncard := by
  obtain rfl := plusCompatibleStrata_subsingleton hreg hw
    ((mul_mul_longestElement_mem_plusCompatibleStrata_iff hw₀ hmax).mpr hw')
  exact length_mul_mul_longestElement_add_length hw₀ hmax hw'.1

/-! ### Existence of compatible strata -/

/-- *The minimality condition in $`C_{\kappa}^-` is automatic* when every simple coroot of {lean}`M`
is positive on $`\kappa + \rho`, as it is for an {lean}`M`-dominant {lean}`κ`: then
$`w \in C_{\kappa}^-` exactly when $`w^{-1} (\kappa + \rho)` is dominant. -/
theorem mem_minusCompatibleStrata_iff_of_forall_coroot'_pos
    (hκ : ∀ j ∈ J, 0 < P.coroot' j (κ + weylVector P b)) :
    w ∈ minusCompatibleStrata P b J κ ↔ w⁻¹ • (κ + weylVector P b) ∈ dominantChamber P b :=
  ⟨And.right, fun h ↦ ⟨isMinimalCosetRep_of_smul_mem_dominantChamber hκ h, h⟩⟩

include hw₀ hmax in
/-- *The minimality condition in $`C_{\kappa}^+` is automatic* when every simple coroot of {lean}`M`
is positive on $`\kappa + \rho`, as it is for an {lean}`M`-dominant {lean}`κ`: then
$`w \in C_{\kappa}^+` exactly when $`-w^{-1} w_0,M (\kappa + \rho)` is dominant. -/
theorem mem_plusCompatibleStrata_iff_of_forall_coroot'_pos
    (hκ : ∀ j ∈ J, 0 < P.coroot' j (κ + weylVector P b)) :
    w ∈ plusCompatibleStrata P b J w₀ κ ↔
      -((w⁻¹ * w₀) • (κ + weylVector P b)) ∈ dominantChamber P b := by
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  -- The Kostant image `w₀,M w w₀` moves `κ + ρ` to `-w₀ (-w⁻¹ w₀,M (κ + ρ))`, which is dominant.
  have hmem : w₀ * w * longestElement P b ∈ minusCompatibleStrata P b J κ := by
    rw [mem_minusCompatibleStrata_iff_of_forall_coroot'_pos hκ,
      (isLongest_longestElement P b).mul_mul_inv hw₀ hmax, mul_assoc, mul_smul]
    simpa using neg_smul_mem_dominantChamber_longestElement h
  exact ((mul_mul_longestElement_mem_minusCompatibleStrata_iff hw₀ hmax).mp hmem).1

/-- *A stratum compatible with {lean}`κ` for the $`-` supports exists* when every simple coroot of
{lean}`M` is positive on $`\kappa + \rho`, as it is for an {lean}`M`-dominant {lean}`κ`. -/
theorem minusCompatibleStrata_nonempty (hκ : ∀ j ∈ J, 0 < P.coroot' j (κ + weylVector P b)) :
    (minusCompatibleStrata P b J κ).Nonempty := by
  have := P.finite_weylGroup_of_base b
  obtain ⟨u, hu⟩ := exists_mem_dominantChamber_of_finite_weylGroup P b (κ + weylVector P b)
  exact ⟨u⁻¹, (mem_minusCompatibleStrata_iff_of_forall_coroot'_pos hκ).mpr (by rwa [inv_inv])⟩

include hw₀ hmax in
/-- *A stratum compatible with {lean}`κ` for the $`+` supports exists* when every simple coroot of
{lean}`M` is positive on $`\kappa + \rho`, as it is for an {lean}`M`-dominant {lean}`κ`. -/
theorem plusCompatibleStrata_nonempty (hκ : ∀ j ∈ J, 0 < P.coroot' j (κ + weylVector P b)) :
    (plusCompatibleStrata P b J w₀ κ).Nonempty :=
  let ⟨_, hw⟩ := minusCompatibleStrata_nonempty hκ
  ⟨_, (mul_mul_longestElement_mem_plusCompatibleStrata_iff hw₀ hmax).mpr hw⟩

/-- *A regular $`\kappa + \rho` has exactly one stratum compatible with {lean}`κ` for the $`-`
supports*, when every simple coroot of {lean}`M` is positive on $`\kappa + \rho`. -/
theorem exists_minusCompatibleStrata_eq_singleton
    (hκ : ∀ j ∈ J, 0 < P.coroot' j (κ + weylVector P b))
    (hreg : IsRegularWeight P (κ + weylVector P b)) :
    ∃ w, minusCompatibleStrata P b J κ = {w} :=
  Set.exists_eq_singleton_iff_nonempty_subsingleton.mpr
    ⟨minusCompatibleStrata_nonempty hκ, minusCompatibleStrata_subsingleton hreg⟩

include hw₀ hmax in
/-- *A regular $`\kappa + \rho` has exactly one stratum compatible with {lean}`κ` for the $`+`
supports*, when every simple coroot of {lean}`M` is positive on $`\kappa + \rho`. -/
theorem exists_plusCompatibleStrata_eq_singleton
    (hκ : ∀ j ∈ J, 0 < P.coroot' j (κ + weylVector P b))
    (hreg : IsRegularWeight P (κ + weylVector P b)) :
    ∃ w, plusCompatibleStrata P b J w₀ κ = {w} :=
  Set.exists_eq_singleton_iff_nonempty_subsingleton.mpr
    ⟨plusCompatibleStrata_nonempty hw₀ hmax hκ, plusCompatibleStrata_subsingleton hreg⟩

end Compatible

end TauCeti
