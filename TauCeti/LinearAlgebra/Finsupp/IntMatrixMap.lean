/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.LinearAlgebra.Finsupp.SignReversal
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear maps between free modules with integer matrices

For integers $`\kappa p q` indexed by $`p : \alpha` and $`q : \beta`, with $`\beta` finite, and any
ring $`R`, {forward}`Finsupp.intMatrixMap` R κ is the $`R`-linear map from $`\alpha \to_0 R` to
$`\beta \to_0 R` whose matrix is $`\kappa`: it sends {name}`Finsupp.single` $`p` $`a` to the
finitely supported function $`q \mapsto a \cdot \kappa(p, q)`. Since its entries are integers, it
commutes with every change of coefficients along an additive map, and multiplying the entries by
signs at the source and at the target conjugates it by sign reversals. Morse boundaries and the maps
between Morse chain modules over a ring are maps of this kind.

## Main definitions

* {forward}`Finsupp.intMatrixMap` R κ: the $`R`-linear map from $`\alpha \to_0 R` to
  $`\beta \to_0 R` with integer matrix $`\kappa`.

## Main results

* {forward}`Finsupp.intMatrixMap_apply`, {forward}`Finsupp.intMatrixMap_single_apply`: its values.
* {forward}`Finsupp.intMatrixMap_comp_intMatrixMap`: the composite of the maps of $`\kappa` and of
  $`\kappa'` is the map of the product matrix.
* {forward}`Finsupp.intMatrixMap_ite_eq`: the map of the identity matrix is the identity.
* {forward}`Finsupp.mapRange_intMatrixMap`: it commutes with changes of coefficients.
* {forward}`Finsupp.intMatrixMap_eq_signReversal_comp`: multiplying the entries by signs on $`S_0`
  and on $`S_1` conjugates it by the sign reversals {name}`Finsupp.signReversal` on $`S_0` and on
  $`S_1`.
-/

public section

namespace Finsupp

variable {α β : Type*} [Finite β] (R : Type*) [Ring R]

/-- The *{lean}`R`-linear map with integer matrix {lean}`κ`*, from the free {lean}`R`-module on
{lean}`α` to that on the finite type {lean}`β`: it sends {name}`Finsupp.single` $`p` $`a` to the
function $`q \mapsto a \cdot \kappa(p, q)`. -/
noncomputable def intMatrixMap (κ : α → β → ℤ) : (α →₀ R) →ₗ[R] (β →₀ R) :=
  linearCombination R fun p ↦ equivFunOnFinite.symm fun q ↦ (κ p q : R)

variable {R} (κ : α → β → ℤ)

/-- The coefficient of {lean}`q` in the image of {lean}`c` is the sum over $`p` of $`c(p)` times
$`\kappa p q`. -/
theorem intMatrixMap_apply (c : α →₀ R) (q : β) :
    intMatrixMap R κ c q = c.sum fun p a ↦ a * (κ p q : R) :=
  linearCombination_equivFunOnFinite_symm_apply _ c q

/-- The coefficient of {lean}`q` in the image of {lean}`single p a` is {lean}`a * κ p q`. -/
@[simp]
theorem intMatrixMap_single_apply (p : α) (a : R) (q : β) :
    intMatrixMap R κ (single p a) q = a * (κ p q : R) :=
  linearCombination_equivFunOnFinite_symm_single_apply _ p q a

/-- *Integer matrix maps compose as their matrices multiply.* Following the map of {lean}`κ` by the
map of {lean}`κ'` is the map of the product matrix {lean}`fun p r ↦ ∑ q, κ p q * κ' q r`: a row
vector of coefficients is multiplied by {lean}`κ` and then by {lean}`κ'`. -/
theorem intMatrixMap_comp_intMatrixMap {γ : Type*} [Fintype β] [Finite γ] (κ' : β → γ → ℤ) :
    intMatrixMap R κ' ∘ₗ intMatrixMap R κ = intMatrixMap R fun p r ↦ ∑ q, κ p q * κ' q r := by
  refine lhom_ext fun p a ↦ ext fun r ↦ ?_
  rw [LinearMap.comp_apply, intMatrixMap_apply, sum_fintype _ _ fun _ ↦ zero_mul _,
    intMatrixMap_single_apply]
  simp only [intMatrixMap_single_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, mul_assoc]

/-- *The identity matrix gives the identity map.* -/
@[simp]
theorem intMatrixMap_ite_eq [DecidableEq β] :
    intMatrixMap R (fun p q : β ↦ if p = q then 1 else 0) = LinearMap.id := by
  refine lhom_ext fun p a ↦ ext fun q ↦ ?_
  rw [intMatrixMap_single_apply, LinearMap.id_apply, single_apply]
  split_ifs <;> simp_all [eq_comm]

/-- *Change of coefficients.* An additive map $`g : R \to R'`, for instance a ring homomorphism,
applied to the coefficients intertwines the maps with integer matrix {lean}`κ` over {lean}`R` and
over {lean}`R'`: {lean}`g` commutes with integer multiples. -/
theorem mapRange_intMatrixMap {R' F : Type*} [Ring R'] [FunLike F R R']
    [AddMonoidHomClass F R R'] (g : F) (c : α →₀ R) :
    mapRange g (map_zero g) (intMatrixMap R κ c) =
      intMatrixMap R' κ (mapRange g (map_zero g) c) := by
  ext q
  rw [mapRange_apply, intMatrixMap_apply, intMatrixMap_apply,
    sum_mapRange_index (fun _ ↦ zero_mul _), map_finsuppSum]
  simp only [← zsmul_eq_mul', map_zsmul]

/-- *Changing the signs of the entries conjugates the map.* If {lean}`κ'` is {lean}`κ` with the
entry at $`(p, q)` multiplied by $`-1` for $`p \in S_0` and by $`-1` for $`q \in S_1`, then the map
with matrix {lean}`κ'` is that with matrix {lean}`κ` composed on both sides with the sign reversals
on {lean}`S₀` and on {lean}`S₁`. -/
theorem intMatrixMap_eq_signReversal_comp (S₀ : Set α) [DecidablePred (· ∈ S₀)] (S₁ : Set β)
    [DecidablePred (· ∈ S₁)] {κ' : α → β → ℤ}
    (h : ∀ p q, κ' p q = (if p ∈ S₀ then -1 else 1) * (if q ∈ S₁ then -1 else 1) * κ p q) :
    intMatrixMap R κ' =
      (signReversal R S₁).toLinearMap ∘ₗ intMatrixMap R κ ∘ₗ (signReversal R S₀).toLinearMap := by
  refine lhom_ext fun p a ↦ ext fun q ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [intMatrixMap_single_apply, signReversal_single, signReversal_apply, h]
  by_cases hp : p ∈ S₀ <;> by_cases hq : q ∈ S₁ <;> simp [hp, hq]

end Finsupp
