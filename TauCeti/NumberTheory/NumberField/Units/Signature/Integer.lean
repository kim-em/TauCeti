/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Units
public import TauCeti.NumberTheory.NumberField.Units.Signature.Surjective
import scripts.DocRoles

set_option doc.verso true

/-!
# The total sign homomorphism of a number field, valued in $`\mathbb{Z}^x`

{name}`NumberField.fieldUnitSignature` records the sign of a field unit of $`K` at each real place
as a class in {lean}`ℝˣ ⧸ Units.posSubgroup ℝ`. Transporting each of those classes along the sign
isomorphism {name}`Units.signEquiv` gives the same data in the concrete two-element group
$`\mathbb{Z}^x`. The result is the monoid homomorphism
{forward}`TauCeti.GlobalNumberFields.signHom`, written
$`\operatorname{signHom} : K^\times \to^{*} (\{w : \operatorname{InfinitePlace}(K) \mid w \text{ real}\} \to \mathbb{Z}^\times)`.

This is the archimedean half of a multiplicative congruence in group-theoretic form: $`x` is totally
positive exactly when {name}`signHom` of $`x` equals $`1`. There is no second sign homomorphism here
— this is {name}`NumberField.fieldUnitSignature` read in $`\mathbb{Z}^x`, and the two are
interchangeable through {name}`Units.signEquiv`.

Surjectivity of {name}`signHom` is not formal — it is weak approximation at the real places, and is
inherited from {name}`NumberField.fieldUnitSignature_surjective`. The composite
$`(\mathcal{O}_K)^\times \to K^\times \to (\{w \mid w \text{ real}\} \to \mathbb{Z}^\times)` need
_not_ be surjective, and its failure to be so is exactly the obstruction that separates the narrow
class group from the wide one; nothing here asserts otherwise.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.signHom`: the total sign homomorphism, valued in
  $`\mathbb{Z}^x`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff` and
  {forward}`TauCeti.GlobalNumberFields.signHom_apply_eq_neg_one_iff`: the two possible signs, read
  off as positivity and negativity of the real embedding.
* {forward}`TauCeti.GlobalNumberFields.signHom_eq_one_iff`: an element lies in the kernel exactly
  when it is totally positive.
* {forward}`TauCeti.GlobalNumberFields.signHom_surjective`: every pattern of signs at the real
  places is realized by a field unit of $`K`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §1.
-/

public section

open NumberField NumberField.InfinitePlace

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K]

/-- *The total sign homomorphism of a number field*: the signs of a field unit of {lean}`K` at all
of the real places at once, valued in the product of copies of $`\mathbb{Z}^x` indexed by those
places.

It is {name}`NumberField.fieldUnitSignature` with each component read through the sign isomorphism
{name}`Units.signEquiv`, so it carries exactly the same information.

The domain is $`K^x` rather than {lean}`K`, so that every value really is a sign: a formulation on
{lean}`K` would have to invent a sign for $`0`. -/
noncomputable def signHom : Kˣ →* ({w : InfinitePlace K // w.IsReal} → ℤˣ) :=
  (MulEquiv.piCongrRight fun _ : {w : InfinitePlace K // w.IsReal} =>
    Units.signEquiv ℝ).toMonoidHom.comp fieldUnitSignature

/-- Componentwise evaluation of the total sign homomorphism. -/
@[simp] theorem signHom_apply (x : Kˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    signHom x w = Units.signEquiv ℝ (fieldUnitSignature x w) := (rfl)

/-- *A sign is $`1` exactly at a positive element.* -/
theorem signHom_apply_eq_one_iff (x : Kˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    signHom x w = 1 ↔ 0 < embedding_of_isReal w.property (x : K) := by
  rw [signHom_apply, fieldUnitSignature_apply, Units.signEquiv_mk_eq_one_iff]
  simp

/-- *A sign is $`-1` exactly at a negative element.* -/
theorem signHom_apply_eq_neg_one_iff (x : Kˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    signHom x w = -1 ↔ embedding_of_isReal w.property (x : K) < 0 := by
  rw [signHom_apply, fieldUnitSignature_apply, Units.signEquiv_mk_eq_neg_one_iff]
  simp

/-- *The kernel of the total sign homomorphism is the totally positive elements.* -/
@[simp] theorem signHom_eq_one_iff (x : Kˣ) : signHom x = 1 ↔ IsTotallyPositive (x : K) := by
  rw [← fieldUnitSignature_eq_one_iff, funext_iff, funext_iff]
  exact forall_congr' fun w => by
    rw [Pi.one_apply, Pi.one_apply, signHom_apply,
      map_eq_one_iff _ (Units.signEquiv ℝ).injective]

/-- *The total sign homomorphism is surjective on $`K^x`.*  Every pattern of signs at the real
places of {lean}`K` is realized by an element of $`K^x`.

This is {name}`NumberField.fieldUnitSignature_surjective` read in $`\mathbb{Z}^x`. Surjectivity
fails in general after restricting along {lean}`(𝓞 K)ˣ → Kˣ`, and that failure is the obstruction
which separates the narrow class group of {lean}`K` from the wide one; nothing here bears on the
restricted map. -/
theorem signHom_surjective [NumberField K] : Function.Surjective (signHom (K := K)) := fun s => by
  exact (MulEquiv.piCongrRight fun _ : {w : InfinitePlace K // w.IsReal} =>
    Units.signEquiv ℝ).surjective.comp NumberField.fieldUnitSignature_surjective s

end TauCeti.GlobalNumberFields
