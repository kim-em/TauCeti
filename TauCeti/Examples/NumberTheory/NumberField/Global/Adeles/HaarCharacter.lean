/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the idele norm as the Haar character of the adeles

Checks of {name}`TauCeti.GlobalNumberFields.distribHaarChar_adeleRing` (the Haar character of an
idele on the additive group of the adeles is its idele norm) at an idele concentrated at a finite
uniformizer, at a complex place, and at the principal idele $`2` over $`\mathbb{Q}`.

* *A finite uniformizer.* The idele concentrated at a finite place $`v` with a uniformizer there has
  Haar character $`q_v^{-1}`, where $`q_v = N(v)` is the size of the residue field
  ({forward (full := TauCeti.Examples.AdeleHaarCharacter.distribHaarChar_ofAdicCompletion_of_valued_eq_exp_neg_one)}`distribHaarChar_ofAdicCompletion_of_valued_eq_exp_neg_one`).
* *A complex place.* The idele concentrated at a complex place $`w` with value $`z` has Haar
  character $`|z|^2`
  ({forward (full := TauCeti.Examples.AdeleHaarCharacter.distribHaarChar_ofCompletion_of_isComplex)}`distribHaarChar_ofCompletion_of_isComplex`);
  for $`z = 2` it is $`4`, not $`2`
  ({forward (full := TauCeti.Examples.AdeleHaarCharacter.distribHaarChar_ofCompletion_two_of_isComplex)}`distribHaarChar_ofCompletion_two_of_isComplex`).
* *The principal idele $`2` over $`\mathbb{Q}`.* Its Haar character on $`\mathbb{A}_{\mathbb{Q}}` is
  $`1`
  ({forward (full := TauCeti.Examples.AdeleHaarCharacter.distribHaarChar_twoIdele)}`distribHaarChar_twoIdele`).
  Its real part has Haar character $`2` on $`\mathbb{R} = \mathbb{Q}_{\infty}`
  ({forward (full := TauCeti.Examples.AdeleHaarCharacter.distribHaarChar_twoIdeleInfinite)}`distribHaarChar_twoIdeleInfinite`),
  so its finite part has Haar character $`1/2` on $`\mathbb{A}_{\mathbb{Q},f}`
  ({forward (full := TauCeti.Examples.AdeleHaarCharacter.distribHaarChar_twoIdeleFinite)}`distribHaarChar_twoIdeleFinite`)
  and pushes the normalized finite-adele Haar measure forward to twice itself
  ({forward (full := TauCeti.Examples.AdeleHaarCharacter.map_finiteAdeleHaar_mul_twoIdeleFinite)}`map_finiteAdeleHaar_mul_twoIdeleFinite`).
-/

public section

noncomputable section

open IsDedekindDomain MeasureTheory Measure NumberField TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.Examples.AdeleHaarCharacter

/-! ## Ideles concentrated at one place -/

section Place

variable {K : Type*} [Field K] [NumberField K]

/-- *The Check at a finite uniformizer.* The idele concentrated at a finite place {lean}`v` with a
uniformizer {lean}`u` there has Haar character $`q_v^{-1} = N(v)^{-1}` on the adeles. -/
theorem distribHaarChar_ofAdicCompletion_of_valued_eq_exp_neg_one (v : HeightOneSpectrum (𝓞 K))
    {u : (v.adicCompletion K)ˣ} (hu : Valued.v (u : v.adicCompletion K) = WithZero.exp (-1)) :
    (distribHaarChar (AdeleRing (𝓞 K) K) (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) : ℝ) =
      (v.asIdeal.absNorm : ℝ)⁻¹ := by
  rw [distribHaarChar_adeleRing]
  exact coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one v hu

/-- *The Check at a complex place.* The idele concentrated at a complex place {lean}`w` with value
{lean}`z` has Haar character $`|z|^2` on the adeles. -/
theorem distribHaarChar_ofCompletion_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex)
    (z : w.Completionˣ) :
    (distribHaarChar (AdeleRing (𝓞 K) K) (IdeleGroup.ofCompletion (𝓞 K) K w z) : ℝ) =
      ‖(z : w.Completion)‖ ^ 2 := by
  rw [distribHaarChar_adeleRing, coe_ideleNorm_ofCompletion,
    InfinitePlace.completionNormalizedAbsValue_of_isComplex w hw]

/-- *Multiplication by $`2` at a complex place has Haar character $`4`.* -/
theorem distribHaarChar_ofCompletion_two_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex) :
    (distribHaarChar (AdeleRing (𝓞 K) K)
      (IdeleGroup.ofCompletion (𝓞 K) K w (Units.mk0 2 two_ne_zero)) : ℝ) = 4 := by
  rw [distribHaarChar_ofCompletion_of_isComplex hw, Units.val_mk0,
    InfinitePlace.Completion.norm_ofNat]
  norm_num

end Place

/-! ### The principal idele $`2` over $`\mathbb{Q}` -/

/-- The principal idele $`2` of $`\mathbb{Q}`. -/
noncomputable abbrev twoIdele : IdeleGroup (𝓞 ℚ) ℚ :=
  IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ (Units.mk0 2 two_ne_zero)

/-- The real part of the principal idele $`2`, a unit of $`\mathbb{Q}_{\infty}`. -/
noncomputable abbrev twoIdeleInfinite : (InfiniteAdeleRing ℚ)ˣ :=
  Units.map (MonoidHom.fst (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)) twoIdele

/-- The finite part of the principal idele $`2`, a finite idele of $`\mathbb{Q}`. -/
noncomputable abbrev twoIdeleFinite : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ :=
  IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ twoIdele

/-- *The principal idele $`2` has Haar character $`1`* on $`\mathbb{A}_{\mathbb{Q}}`. -/
theorem distribHaarChar_twoIdele : distribHaarChar (AdeleRing (𝓞 ℚ) ℚ) twoIdele = 1 := by
  rw [distribHaarChar_adeleRing, ideleNorm_unitEmbedding, Units.val_one]

/-- The real part of the principal idele $`2` is $`2 \in \mathbb{Q}_{\infty}`. -/
theorem twoIdeleInfinite_apply :
    (twoIdeleInfinite : InfiniteAdeleRing ℚ) Rat.infinitePlace = 2 := by
  have h := congrArg Units.val
    (Rat.infinitePlace.ideleInfiniteCoord_unitEmbedding (R := 𝓞 ℚ) (Units.mk0 2 two_ne_zero))
  rw [InfinitePlace.coe_ideleInfiniteCoord] at h
  simpa using h

/-- *The real part of the principal idele $`2` has Haar character $`2`* on
$`\mathbb{Q}_{\infty} = \mathbb{R}`. -/
theorem distribHaarChar_twoIdeleInfinite :
    distribHaarChar (InfiniteAdeleRing ℚ) twoIdeleInfinite = 2 := by
  rw [distribHaarChar_infiniteAdeleRing, Fintype.prod_subsingleton _ Rat.infinitePlace,
    Rat.isReal_infinitePlace.mult_eq_one, pow_one, twoIdeleInfinite_apply]
  ext
  rw [coe_nnNorm, InfinitePlace.Completion.norm_ofNat, NNReal.coe_ofNat]

/-- *The finite part of the principal idele $`2` has Haar character $`1/2`* on
$`\mathbb{A}_{\mathbb{Q},f}`. -/
theorem distribHaarChar_twoIdeleFinite :
    distribHaarChar (FiniteAdeleRing (𝓞 ℚ) ℚ) twoIdeleFinite = 2⁻¹ := by
  -- `𝔸_ℚ = ℚ_∞ × 𝔸_{ℚ,f}`, so the character `1` of `2` on `𝔸_ℚ` is the product of the
  -- character `2` of its real part and that of its finite part.
  have h := distribHaarChar_adeleRing_eq_mul ℚ twoIdele
  rw [distribHaarChar_twoIdele, ← twoIdeleInfinite, distribHaarChar_twoIdeleInfinite] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- *The finite part of the principal idele $`2` pushes $`\mu_f` forward to $`2 \mu_f`.* -/
theorem map_finiteAdeleHaar_mul_twoIdeleFinite :
    (finiteAdeleHaar ℚ).map ((twoIdeleFinite : FiniteAdeleRing (𝓞 ℚ) ℚ) * ·) =
      (2 : ℝ≥0) • finiteAdeleHaar ℚ := by
  simp_rw [← smul_eq_mul, ← Units.smul_def]
  rw [map_smul_eq_inv_distribHaarChar_smul, distribHaarChar_twoIdeleFinite, inv_inv]

end TauCeti.Examples.AdeleHaarCharacter
