/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Haar

set_option doc.verso true

/-!
# Unit boxes for the normalized Haar measure on the ideles

Example computations of the normalized Haar measure $`d^\times x` on the ideles
({name}`TauCeti.GlobalNumberFields.ideleHaar`) on the unit box $`\prod_v \mathcal{O}_v^x \times B`,
where $`B` is $`[1, e]` at the real places and the annulus $`1 \le |z| \le e` at the complex places:

* over $`\mathbb{Q}`, which has one real place and no complex place,
  $`d^\times x\left(\prod_p \mathbb{Z}_p^\times \times [1, e]\right) = 1`;
* over $`\mathbb{Q}(i)`, a $`4`-th cyclotomic extension of $`\mathbb{Q}` with no real place and one
  complex place, the mass is $`4\pi` ($`2 \cdot 2\pi \cdot \log e`; the density
  $`dx dy / (x^2 + y^2)` without the factor $`2` would give $`2\pi`).
-/

public section

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  IsDedekindDomain

namespace TauCeti.GlobalNumberFields

open scoped Classical in
/-- *The unit box of the ideles over $`\mathbb{Q}`.*
$`d^\times x\left(\prod_p \mathbb{Z}_p^\times \times [1, e]\right) = 1`: $`\mathbb{Q}` has one real
place and no complex place. -/
theorem ideleHaar_rat_box_one_exp_one :
    ideleHaar ℚ (ContinuousMulEquiv.prodUnits _ _ ⁻¹'
        ((fun x : (InfiniteAdeleRing ℚ)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace ℚ x) ⁻¹'
          (Set.univ.pi (fun _ ↦ Set.Icc 1 (Real.exp 1)) ×ˢ
            Set.univ.pi fun _ ↦ {z : ℂ | ‖z‖ ∈ Set.Icc 1 (Real.exp 1)})) ×ˢ
          (FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ)) = 1 := by
  rw [ideleHaar_box_one_exp_one, nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ),
    pow_zero]

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

open scoped Classical in
/-- *The unit annulus box of the ideles over $`\mathbb{Q}(i)`.* Over $`\mathbb{Q}(i)`, $`d^\times x`
of $`\prod_v \mathcal{O}_v^x` times the annulus $`1 \le |z| \le e` at the complex place is $`4\pi`.
-/
theorem ideleHaar_gaussian_box_one_exp_one :
    ideleHaar K (ContinuousMulEquiv.prodUnits _ _ ⁻¹'
        ((fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) ⁻¹'
          (Set.univ.pi (fun _ ↦ Set.Icc 1 (Real.exp 1)) ×ˢ
            Set.univ.pi fun _ ↦ {z : ℂ | ‖z‖ ∈ Set.Icc 1 (Real.exp 1)})) ×ˢ
          (FiniteAdeleRing.integralUnits (𝓞 K) K)) = ENNReal.ofReal (4 * Real.pi) := by
  have hc : nrComplexPlaces K = 1 := by
    rw [IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4 K]
    decide
  rw [ideleHaar_box_one_exp_one, hc, pow_one]

end TauCeti.GlobalNumberFields
