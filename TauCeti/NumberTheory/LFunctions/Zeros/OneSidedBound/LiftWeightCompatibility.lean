/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ResidueCharacter
public import TauCeti.NumberTheory.ModularForms.ThetaLift.LiftCharacters
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Bounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Admissible
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Row.Budget
import TauCeti.RingTheory.Norm.Embeddings
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.UnitQuotient
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM

set_option doc.verso true

/-!
# Unit compatibility of the first theta-lift weight

The initial weight is the two-cutoff weight plus the common half-gap. At an integral
norm-one point, the two-cutoff weight contributes trivially because it is divisible by
the cyclotomic order. The contribution of the half-gap is a power of the relative norm
of the point to the quadratic base, which is one. The point is a $`q_1`-th root of unity, so
every tame family trivial on the $`q_1`-torsion of the residue fields is compatible with it.

## Main definitions

* {forward (full := TauCeti.OneSidedBound.AdmissibleData.liftWeight)}`AdmissibleData.liftWeight`:
  the lift-weight parameter $`\kappa_j = w_0 + j \Delta` of the $`j`-th lift; the character of
  the $`j`-th lift has weight $`-\kappa_j`.
* {forward (full := TauCeti.OneSidedBound.AdmissibleData.chiZero)}`AdmissibleData.chiZero`
  ($`\chi_0`) and {forward (full := TauCeti.OneSidedBound.AdmissibleData.chiM)}`AdmissibleData.chiM`
  ($`\chi_M`): fixed characters of weight $`-w_0` with trivial tame part, and of weight $`0` with
  tame part $`\omega`, with their specifications
  {forward (full := TauCeti.OneSidedBound.AdmissibleData.hasWeightTamePart_chiZero)}`hasWeightTamePart_chiZero`,
  {forward (full := TauCeti.OneSidedBound.AdmissibleData.hasWeightTamePart_chiM)}`hasWeightTamePart_chiM`,
  {forward (full := TauCeti.OneSidedBound.AdmissibleData.chiZero_apply_eq_one)}`chiZero_apply_eq_one`
  and {forward (full := TauCeti.OneSidedBound.AdmissibleData.chiM_apply_eq_one)}`chiM_apply_eq_one`.
* {forward (full := TauCeti.OneSidedBound.AdmissibleData.untwistedLiftChar)}`AdmissibleData.untwistedLiftChar`
  ($`\mu_j^0 = \chi_0 (\upsilon^{-\Delta} \chi_M)^j`): the character of lift $`j` at the trivial
  twist, {name}`TauCeti.ThetaLift.untwistedLiftCharacter` of $`\chi_0`, $`\upsilon` and
  $`\chi_M`, with
  {forward (full := TauCeti.OneSidedBound.AdmissibleData.hasWeightTamePart_untwistedLiftChar)}`hasWeightTamePart_untwistedLiftChar`
  (weight $`-\kappa_j`, tame part $`\omega^j`).

## Main results

* {forward (full := TauCeti.OneSidedBound.AdmissibleData.liftWeight_eq_cutoffWeight_add)}`AdmissibleData.liftWeight_eq_cutoffWeight_add`:
  $`\kappa_j(v) = \operatorname{cutoffWeight}(v) + (2 j + 1) g`, with half-gap
  $`g = (3^{e'})^8`.
* {forward (full := TauCeti.OneSidedBound.AdmissibleData.two_mul_sq_add_lt_liftWeight)}`AdmissibleData.two_mul_sq_add_lt_liftWeight`:
  $`2 g^2 + 5 \cdot 3^{e'} < \kappa_j(v)`.

* {forward (full := TauCeti.OneSidedBound.AdmissibleData.prod_hostEmbedding_zpow_initialLiftWeight_eq_one)}`AdmissibleData.prod_hostEmbedding_zpow_initialLiftWeight_eq_one`:
  at a $`q_1`th root of unity $`y` of the host, the product over the labels $`v` of
  $`\sigma_v(y)^{-a \cdot w_0(v)}` is $`1`.
* {forward (full := TauCeti.OneSidedBound.AdmissibleData.prod_initialLiftWeight_mul_prod_residue_eq_one)}`AdmissibleData.prod_initialLiftWeight_mul_prod_residue_eq_one`:
  the weight and any tame family trivial on $`q_1`-torsion are compatible on the units $`u` of
  $`\mathcal{O}_E` with $`u^{q_1} = 1`, which are the integral principal norm-one points.
* {forward (full := TauCeti.OneSidedBound.AdmissibleData.exists_hasWeightTamePart_initialLiftWeight)}`AdmissibleData.exists_hasWeightTamePart_initialLiftWeight`:
  hence, by the existence theorem {name}`TauCeti.CMType.exists_hasWeightTamePart` at the host CM
  type, some character of the norm-one ideles, trivial on the principal ones, has that weight and
  tame part.
* {forward (full := TauCeti.OneSidedBound.AdmissibleData.exists_hasWeightTamePart_auxiliaryResidueChar)}`AdmissibleData.exists_hasWeightTamePart_auxiliaryResidueChar`:
  the tame part $`\omega^n` for the residue characters $`\omega`
  ({name}`TauCeti.OneSidedBound.AdmissibleData.auxiliaryResidueChar`) of the auxiliary places,
  read on the completions
  ({name (full := TauCeti.OneSidedBound.AdmissibleData.completedAuxiliaryResidueChar)}`completedAuxiliaryResidueChar`).

The compatibility calculation is that of [New.Data.exists_char_hasWeight][ChosenPlaces-230] and
[New.Data.prod_phi_zeta_pow_pow_liftWeight_zero_eq_one][ChosenPlaces-212] in
[lsernau/grh-lean, {lit}`New/Derivatives/Field/ChosenPlaces.lean`][short-proof]. The unit
compatibility condition for algebraic Hecke characters is classical (Weil, *On a certain type
of characters of the idèle-class group of an algebraic number-field*, 1956). The lift weight
{forward (full := TauCeti.OneSidedBound.AdmissibleData.liftWeight)}`liftWeight` follows
[New.Data.liftWeight][AdmissibleData-246] and [New.Data.shiftedWeight][AdmissibleData-243] in
[{lit}`New/Reduction/Data/AdmissibleData.lean`][lift-weight] of grh-lean.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/ChosenPlaces.lean
[lift-weight]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean
[ChosenPlaces-230]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/ChosenPlaces.lean#L230
[ChosenPlaces-212]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/ChosenPlaces.lean#L212
[AdmissibleData-246]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L246
[AdmissibleData-243]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L243
-/

public noncomputable section

open IntermediateField IsDedekindDomain IsCyclotomicExtension NumberField NumberField.IsCMField
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "s" => 22 * D.e
local notation "E" => P.hostField s

/-- The initial lift weight at a cyclotomic place label: the base weight at that place
plus one half-gap. -/
def initialLiftWeight (v : (ZMod (P.q₁ s))ˣ) : ℕ :=
  (if v ∈ D.bPlaces then D.b else x * D.b / D.x₁) + ((3 : ℕ) ^ D.e') ^ 8

/-- The initial lift weight is the large or small cutoff weight, shifted by the same half-gap. -/
theorem initialLiftWeight_def (v : (ZMod (P.q₁ s))ˣ) :
    D.initialLiftWeight v =
      (if v ∈ D.bPlaces then D.b else x * D.b / D.x₁) + ((3 : ℕ) ^ D.e') ^ 8 := (rfl)

/-- At a large-cutoff label, the initial weight is the large cutoff plus the half-gap. -/
@[simp] theorem initialLiftWeight_of_mem {v : (ZMod (P.q₁ s))ˣ} (h : v ∈ D.bPlaces) :
    D.initialLiftWeight v = D.b + ((3 : ℕ) ^ D.e') ^ 8 := by
  simp [D.initialLiftWeight_def, h]

/-- At a small-cutoff label, the initial weight is the small cutoff plus the half-gap. -/
@[simp] theorem initialLiftWeight_of_notMem {v : (ZMod (P.q₁ s))ˣ} (h : v ∉ D.bPlaces) :
    D.initialLiftWeight v = x * D.b / D.x₁ + ((3 : ℕ) ^ D.e') ^ 8 := by
  simp [D.initialLiftWeight_def, h]

/-- The lift-weight parameter $`\kappa_j = \kappa + (j + 1/2) \Delta = w_0 + j \Delta` of the
{lean}`j`-th lift at a place label (the character of the {lean}`j`-th lift has weight $`-\kappa_j`),
where $`w_0 = \kappa + \Delta / 2` is the initial lift weight and $`\Delta / 2` equal to
{lean}`((3 : ℕ) ^ D.e') ^ 8` the half-gap. -/
def liftWeight (j : ℕ) (v : (ZMod (P.q₁ s))ˣ) : ℕ :=
  D.initialLiftWeight v + 2 * j * ((3 : ℕ) ^ D.e') ^ 8

/-- The defining formula of {name}`AdmissibleData.liftWeight`. -/
theorem liftWeight_def (j : ℕ) (v : (ZMod (P.q₁ s))ˣ) :
    D.liftWeight j v = D.initialLiftWeight v + 2 * j * ((3 : ℕ) ^ D.e') ^ 8 :=
  (rfl)

/-- At step $`0` the lift weight is the initial lift weight $`w_0`. -/
@[simp] theorem liftWeight_zero (v : (ZMod (P.q₁ s))ˣ) :
    D.liftWeight 0 v = D.initialLiftWeight v := by
  simp [liftWeight_def]

/-- The lift weight is the cutoff weight plus {lean}`2 * j + 1` half-gaps. -/
theorem liftWeight_eq_cutoffWeight_add (j : ℕ) (v : (ZMod (P.q₁ s))ˣ) :
    D.liftWeight j v = D.cutoffWeight v + (2 * j + 1) * ((3 : ℕ) ^ D.e') ^ 8 := by
  rw [liftWeight_def, initialLiftWeight_def, cutoffWeight_def]
  ring

/-- Every lift weight exceeds $`2 g^2 + 5 r`, with rank $`r` equal to {lean}`(3 : ℕ) ^ D.e'` and
half-gap $`g = r^8`. -/
theorem two_mul_sq_add_lt_liftWeight (j : ℕ) (v : (ZMod (P.q₁ s))ˣ) :
    2 * (((3 : ℕ) ^ D.e') ^ 8) ^ 2 + 5 * 3 ^ D.e' < D.liftWeight j v := by
  have hx : 3 ^ 8 ≤ x := D.three_pow_eight_le_cutoff
  have hg := D.halfGap_le_pow_forty_one
  have hκ : x ^ 100 ≤ x * D.b / D.x₁ := (OneSidedBound.cutoffWeight_mem_Icc (k := 100) D.x_pos
    (D.pow_x_le_x₁_of_le (by norm_num)) (D.pow_x₁_le_b_of_le (by norm_num))).1
  have hw : x * D.b / D.x₁ ≤ D.liftWeight j v := by
    have := (D.cutoffWeight_mem_Icc v).1
    rw [D.liftWeight_eq_cutoffWeight_add]
    omega
  have h41 : x ^ 41 ≤ x ^ 96 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h16 : (((3 : ℕ) ^ D.e') ^ 8) ^ 2 ≤ x ^ 96 := (Nat.pow_le_pow_left hg 2).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num))
  have hr : 3 ^ D.e' ≤ x ^ 96 := ((Nat.le_self_pow (n := 8) (by norm_num) _).trans hg).trans h41
  have h4 : 8 ≤ x ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hx 4)
  have hpos : 0 < x ^ 96 := by positivity
  have h100 : x ^ 100 = x ^ 4 * x ^ 96 := by rw [← pow_add]
  rw [h100] at hκ
  nlinarith

/-- Every initial weight is congruent to the common half-gap modulo the cyclotomic order. -/
theorem initialLiftWeight_modEq (v : (ZMod (P.q₁ s))ˣ) :
    D.initialLiftWeight v ≡ ((3 : ℕ) ^ D.e') ^ 8 [MOD P.q₁ s] := by
  have hx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have h := (dvd_and_cutoffWeight_mem_Icc (v ∈ D.bPlaces) hx₁ D.order_mul_dvd_b).1
  rw [D.initialLiftWeight_def]
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr h).add_right (((3 : ℕ) ^ D.e') ^ 8)

private theorem prod_hostEmbedding_hostRoot_pow_zpow_initialLiftWeight_eq_one (a : ℤ) (k : ℕ) :
    (∏ v : (ZMod (P.q₁ s))ˣ,
      P.hostEmbedding s v (P.hostRoot s ^ k) ^ (-a * D.initialLiftWeight v)) = 1 := by
  let e := Equiv.ofBijective (P.hostEmbedding s) (P.hostEmbedding_bijective s)
  have hζ := P.isPrimitiveRoot_hostRoot s
  have hord : 2 < P.q₁ s := by
    have := P.le_q₀.trans (Nat.le_of_dvd (P.q₁_pos s) (P.q₀_dvd_q₁ s))
    omega
  have hpow : (P.hostRoot s ^ k) ^ P.q₁ s = 1 := by
    rw [pow_right_comm]
    simp [hζ.pow_eq_one]
  calc
    _ = ∏ σ : E →ₐ[P.baseField] ℂ,
        σ (P.hostRoot s ^ k) ^ (-a * D.initialLiftWeight (e.symm σ)) := by
      refine Fintype.prod_equiv e _ _ fun v ↦ ?_
      rw [e.symm_apply_apply, Equiv.ofBijective_apply]
    _ = algebraMap P.baseField ℂ
        (Algebra.norm P.baseField (P.hostRoot s ^ k) ^ (-a * ((3 : ℤ) ^ D.e') ^ 8)) := by
      apply Algebra.prod_embeddings_zpow_eq_norm_zpow_of_modEq hpow
      intro σ
      have h := (Int.natCast_modEq_iff.mpr (D.initialLiftWeight_modEq (e.symm σ))).mul_left (-a)
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    _ = 1 := by
      simp [hζ.norm_eq_one hord.ne' (P.irreducible_cyclotomic_baseField s)]

/-- At a $`q_1`th root of unity {lean}`y` of the host, the product over the labels $`v` of
$`\sigma_v(y)^{-a \cdot w_0(v)}` is $`1`, where $`w_0` is the initial lift weight. -/
theorem prod_hostEmbedding_zpow_initialLiftWeight_eq_one (a : ℤ) {y : E}
    (hy : y ^ P.q₁ s = 1) :
    ∏ v : (ZMod (P.q₁ s))ˣ, P.hostEmbedding s v y ^ (-a * D.initialLiftWeight v) = 1 := by
  obtain ⟨k, -, rfl⟩ := (P.isPrimitiveRoot_hostRoot s).eq_pow_of_pow_eq_one hy
  exact D.prod_hostEmbedding_hostRoot_pow_zpow_initialLiftWeight_eq_one a k

/-- The weight $`-a` times the initial lift weight is compatible with every tame family {lean}`ψ`
trivial on the $`q_1`-torsion of the residue fields, on the units {lean}`u` of $`\mathcal{O} E` with
$`u^q_1 = 1`: the condition for extension to an automorphic character. The residue characters
{lean}`ψ` can be taken at any finite set {lean}`Q` of places. -/
theorem prod_initialLiftWeight_mul_prod_residue_eq_one
    (a : ℤ) (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
    (hψ : ∀ w r, r ^ P.q₁ s = 1 → ψ w r = 1)
    (u : (𝓞 E)ˣ) (hu : u ^ P.q₁ s = 1) :
    (∏ v : (ZMod (P.q₁ s))ˣ, P.hostEmbedding s v (u.val : E) ^ (-a * D.initialLiftWeight v)) *
      ∏ w : Q, (ψ w (w.val.integralUnitsReduction
        ⟨FiniteAdeleRing.unitEmbedding (𝓞 E) E (Units.map (algebraMap (𝓞 E) E : 𝓞 E →* E) u),
          FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u⟩) : ℂ) = 1 := by
  have harch := D.prod_hostEmbedding_zpow_initialLiftWeight_eq_one a (y := (u.val : E))
    (by simpa using congrArg (fun x : (𝓞 E)ˣ ↦ (x : E)) hu)
  refine (congrArg (· * _) harch).trans ((one_mul _).trans (Finset.prod_eq_one fun w _ ↦ ?_))
  have hx : (⟨_, FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u⟩ :
      FiniteAdeleRing.integralUnits (𝓞 E) E) ^ P.q₁ s = 1 :=
    Subtype.ext (by simp [← map_pow, hu])
  rw [hψ w _ (by rw [← map_pow, hx, map_one]), Circle.coe_one]

open TauCeti.GlobalNumberFields in
/-- *Characters of weight $`-a \cdot w_0` and a given tame part*, where $`w_0` is the initial lift
weight {lean}`D.initialLiftWeight` read through
{name (full := TauCeti.OneSidedBound.Parameters.hostPlaceEquiv)}`hostPlaceEquiv`. For every integer
{lean}`a` and every family {lean}`ψ` of residue characters at a finite set {lean}`Q` of places,
trivial on the $`q_1`-torsion of the residue fields, some continuous character of the norm-one
ideles of the host, trivial on the principal ones, has weight $`-a \cdot w_0` and tame part
{lean}`ψ`, read in the host CM type. -/
theorem exists_hasWeightTamePart_initialLiftWeight
    (a : ℤ) (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
    (hψ : ∀ w r, r ^ P.q₁ s = 1 → ψ w r = 1) :
    ∃ χ : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
        (ideleNormMap (maximalRealSubfield E) E)) →ₜ* Circle,
      (∀ x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1) ∧
        (P.hostCMType s).HasWeightTamePart
          (fun w ↦ -a * D.initialLiftWeight (P.hostPlaceEquiv s w)) ψ χ := by
  refine TauCeti.CMType.exists_hasWeightTamePart _ _ _ fun u hU hu ↦ ?_
  -- `u` is the image of a unit `u'` of `𝓞 E`, a root of unity since its idele has norm one.
  obtain ⟨u', rfl⟩ := MonoidHom.mem_range.mp
    ((FiniteAdeleRing.comap_unitEmbedding_integralUnits (𝓞 E) E).le hu)
  have htor := u'.ideleNormMap_unitEmbedding_ringOfIntegers_eq_one_iff.mp (MonoidHom.mem_ker.mp hU)
  have hfin : IsOfFinOrder ((u' : 𝓞 E) : E) :=
    (algebraMap (𝓞 E) E).toMonoidHom.isOfFinOrder
      ((Units.coeHom _).isOfFinOrder ((CommGroup.mem_torsion _).mp htor))
  have hq : u' ^ P.q₁ s = 1 := NumberField.Units.coe_injective E <| by
    beta_reduce
    rw [NumberField.Units.coe_pow, NumberField.Units.coe_one]
    exact P.pow_q₁_eq_one_of_isOfFinOrder s hfin
  -- Read the labelled embeddings through `hostPlaceEquiv` and apply the compatibility.
  simp only [P.embedding_hostCMType, Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe,
    ← RingOfIntegers.coe_eq_algebraMap]
  rw [Fintype.prod_equiv (P.hostPlaceEquiv s) _
    (fun v ↦ P.hostEmbedding s v (u'.val : E) ^ (-a * D.initialLiftWeight v)) fun _ ↦ rfl]
  exact D.prod_initialLiftWeight_mul_prod_residue_eq_one a Q ψ hψ u' hq

open TauCeti.GlobalNumberFields in
/-- *Characters of weight $`-a \cdot w_0` and tame part $`\omega^n`.* For all integers {lean}`a` and
{lean}`n`, some continuous character of the norm-one ideles of the host, trivial on the principal
ones, has weight $`-a \cdot w_0` and tame part $`\omega^n`, where $`\omega` is the family
{lean}`D.auxiliaryResidueChar` at the auxiliary places, read on the residue fields of the
completions. -/
theorem exists_hasWeightTamePart_auxiliaryResidueChar (a n : ℤ) :
    ∃ χ : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
        (ideleNormMap (maximalRealSubfield E) E)) →ₜ* Circle,
      (∀ x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1) ∧
        (P.hostCMType s).HasWeightTamePart
          (fun w ↦ -a * D.initialLiftWeight (P.hostPlaceEquiv s w))
          (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ n) χ :=
  D.exists_hasWeightTamePart_initialLiftWeight a _ _ fun w r hr ↦ by
    rw [MonoidHom.zpow_apply, D.completedAuxiliaryResidueChar_apply_eq_one_of_pow_q₁_eq_one w hr,
      one_zpow]

open TauCeti.GlobalNumberFields in
/-- $`\chi_0`: a fixed character of the norm-one ideles of the host, trivial on the principal ones,
of weight $`-w_0` and trivial tame part (the case $`(a, n) = (1, 0)`). -/
def chiZero : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (ideleNormMap (maximalRealSubfield E) E)) →ₜ* Circle :=
  (D.exists_hasWeightTamePart_auxiliaryResidueChar 1 0).choose

open TauCeti.GlobalNumberFields in
/-- $`\chi_0` is trivial on the principal norm-one ideles. -/
theorem chiZero_apply_eq_one {x : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (ideleNormMap (maximalRealSubfield E) E))}
    (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) : D.chiZero x = 1 :=
  (D.exists_hasWeightTamePart_auxiliaryResidueChar 1 0).choose_spec.1 x hx

/-- $`\chi_0` has weight $`-w_0` and trivial tame part at the auxiliary places. -/
theorem hasWeightTamePart_chiZero :
    (P.hostCMType s).HasWeightTamePart
      (fun w ↦ -(D.initialLiftWeight (P.hostPlaceEquiv s w) : ℤ))
      (fun _ : D.auxiliaryPrimePlaces ↦ 1) D.chiZero := by
  rw [chiZero]
  simpa only [neg_one_mul, zpow_zero] using
    (D.exists_hasWeightTamePart_auxiliaryResidueChar 1 0).choose_spec.2

open TauCeti.GlobalNumberFields in
/-- $`\chi_M`: a fixed character of the norm-one ideles of the host, trivial on the principal ones,
of weight $`0` and tame part $`\omega` (the case $`(a, n) = (0, 1)`). -/
def chiM : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (ideleNormMap (maximalRealSubfield E) E)) →ₜ* Circle :=
  (D.exists_hasWeightTamePart_auxiliaryResidueChar 0 1).choose

open TauCeti.GlobalNumberFields in
/-- $`\chi_M` is trivial on the principal norm-one ideles. -/
theorem chiM_apply_eq_one {x : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (ideleNormMap (maximalRealSubfield E) E))}
    (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) : D.chiM x = 1 :=
  (D.exists_hasWeightTamePart_auxiliaryResidueChar 0 1).choose_spec.1 x hx

/-- $`\chi_M` has weight $`0` and tame part $`\omega` at the auxiliary places. -/
theorem hasWeightTamePart_chiM :
    (P.hostCMType s).HasWeightTamePart (fun _ ↦ 0)
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w) D.chiM := by
  rw [chiM]
  simpa only [neg_zero, zero_mul, zpow_one] using
    (D.exists_hasWeightTamePart_auxiliaryResidueChar 0 1).choose_spec.2

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (GlobalNumberFields.ideleNormMap (maximalRealSubfield E) E))

/-- $`\kappa_j \le 2b` for $`j \le 2m`. -/
theorem liftWeight_le_two_mul_b {j : ℕ} (hj : j ≤ 2 * 2 ^ D.e) (v : (ZMod (P.q₁ s))ˣ) :
    D.liftWeight j v ≤ 2 * D.b := by
  have hx₁ := D.x_le_x₁_and_x₁_le_b.1
  have h := D.shiftedWeight_le_two_mul (i := 2 * j)
    (dvd_and_cutoffWeight_mem_Icc (v ∈ D.bPlaces) hx₁ D.order_mul_dvd_b).2.2 (by omega)
  linarith [D.liftWeight_def j v, D.initialLiftWeight_def v]

/-- $`\mu_j^0 = \chi_0 (\upsilon^{-\Delta} \chi_M)^j` with $`\Delta = 2 (3^{e'})^8`, the character
of lift {lean}`j` at the trivial twist: {name}`TauCeti.ThetaLift.untwistedLiftCharacter` of
$`\chi_0`, {lean}`υ` and $`\chi_M`. -/
def untwistedLiftChar (υ : U →ₜ* Circle) (j : ℕ) : U →ₜ* Circle :=
  ThetaLift.untwistedLiftCharacter (((3 : ℕ) ^ D.e') ^ 8) j D.chiZero υ D.chiM

/-- $`\mu_j^0` is {name}`ThetaLift.untwistedLiftCharacter` of $`\chi_0`, {lean}`υ` and $`\chi_M`. -/
@[simp] theorem untwistedLiftChar_def (υ : U →ₜ* Circle) (j : ℕ) :
    D.untwistedLiftChar υ j =
      ThetaLift.untwistedLiftCharacter (((3 : ℕ) ^ D.e') ^ 8) j D.chiZero υ D.chiM := (rfl)

/-- $`\mu_j^0` is trivial at a principal point where {lean}`υ` is trivial. -/
theorem untwistedLiftChar_apply_eq_one_of_mem_principalSubgroup {υ : U →ₜ* Circle} (j : ℕ)
    {y : U} (hy : y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) (hυ : υ y = 1) :
    D.untwistedLiftChar υ j y = 1 :=
  ThetaLift.untwistedLiftCharacter_apply_eq_one _ j (D.chiZero_apply_eq_one hy) hυ
    (D.chiM_apply_eq_one hy)

/-- If {lean}`υ` has weight one and trivial tame part, $`\mu_j^0` has weight $`-\kappa_j` and tame
part $`\omega^j`. -/
theorem hasWeightTamePart_untwistedLiftChar {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType s).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ) (j : ℕ) :
    (P.hostCMType s).HasWeightTamePart
      (fun w ↦ -(D.liftWeight j (P.hostPlaceEquiv s w) : ℤ))
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ j)
      (D.untwistedLiftChar υ j) := by
  have h : D.untwistedLiftChar υ j = D.chiZero *
      (υ ^ (-(2 * ((((3 : ℕ) ^ D.e') ^ 8 : ℕ) : ℤ))) * D.chiM) ^ j := by
    ext x; simp [pow_apply, ContinuousMonoidHom.zpow_apply]
  rw [h]
  convert D.hasWeightTamePart_chiZero.mul
    (((hυ.zpow (-(2 * ((((3 : ℕ) ^ D.e') ^ 8 : ℕ) : ℤ)))).mul D.hasWeightTamePart_chiM).pow j)
    using 1
  · funext w; simp [liftWeight_def]; ring
  · funext w; simp

end TauCeti.OneSidedBound.AdmissibleData
