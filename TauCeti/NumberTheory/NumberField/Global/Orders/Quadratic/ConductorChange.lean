/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.Overorder
public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the conductor of a quadratic order

Let $`K` be a quadratic field with quadratic character $`\chi_D`, and write
$`O_f = \mathbb{Z} + f \mathcal{O} K`. For $`g \mid f` the orders satisfy $`O_f \subseteq O_g`, and
extension of invertible ideals is a surjection $`\operatorname{Pic} O_f \to \operatorname{Pic} O_g`
({name (full := TauCeti.GlobalNumberFields.NumberFieldOrder.mapPic_ofLE_surjective)}`NumberFieldOrder.mapPic_ofLE_surjective`).
Dividing the class number formulas of the two orders computes the size of its kernel: with
$`f = g m` and $`u = [O_g^x : O_f^x]`,

```
#ker · u · ∏_{p ∣ f, p ∤ g} p = m · ∏_{p ∣ f, p ∤ g} (p - χ_D(p)).
```

For a single prime $`\mathcal{l}` and $`f = c \mathcal{l}` this is the conductor-change formula

```
#ker · u = ℓ - χ_D(ℓ)  if ℓ ∤ c,        #ker · u = ℓ  if ℓ ∣ c,
```

so for ordinary unit index one the kernel has order $`\mathcal{l} + 1`, $`\mathcal{l} - 1` or
$`\mathcal{l}` according as $`\mathcal{l}` is inert, split or ramified in $`K`, and order
$`\mathcal{l}` once $`\mathcal{l}` already divides the conductor. In an imaginary quadratic field
the unit index $`u` is $`1` when $`c > 1`, while for $`c = 1` it is half the number of roots of
unity. For instance in $`\mathbb{Q}(i)`, at $`c = 1` and $`\mathcal{l} = 3`, the unit index is $`2`
and the kernel has order $`2`, not $`4`.

By class field theory, for $`K` imaginary quadratic these kernels are the Galois groups
$`\operatorname{Gal}(K[f] / K[g])` between ring class fields, so the cardinalities computed here are
the degrees of the successive layers of the tower of ring class fields.

Unit groups of orders are viewed inside $`(\mathcal{O} K)^x`, as the images of {name}`Units.map` of
the inclusions, so $`u` is the relative index of these images.

## Main results

All in the namespace {name}`TauCeti.GlobalNumberFields.NumberFieldOrder`:

* {forward (full := TauCeti.GlobalNumberFields.NumberFieldOrder.card_ker_mapPic_intAddMulOrder_mul_relIndex_mul_prod)}`card_ker_mapPic_intAddMulOrder_mul_relIndex_mul_prod`:
  the kernel of $`\operatorname{Pic} O_{g m} \to \operatorname{Pic} O_g`, for any $`g, m \ge 1`.
* {forward (full := TauCeti.GlobalNumberFields.NumberFieldOrder.card_ker_mapPic_intAddMulOrder_mul_relIndex_of_not_dvd)}`card_ker_mapPic_intAddMulOrder_mul_relIndex_of_not_dvd`
  and
  {forward (full := TauCeti.GlobalNumberFields.NumberFieldOrder.card_ker_mapPic_intAddMulOrder_mul_relIndex_of_dvd)}`card_ker_mapPic_intAddMulOrder_mul_relIndex_of_dvd`:
  the kernel of $`\operatorname{Pic} O_{c \mathcal{l}} \to \operatorname{Pic} O_c` for a prime
  $`\mathcal{l}`.
* {forward (full := TauCeti.GlobalNumberFields.NumberFieldOrder.relIndex_range_unitsMap_intAddMulOrder_mul)}`relIndex_range_unitsMap_intAddMulOrder_mul`:
  the unit index $`[O_c^x : O_{c m}^x]` in an imaginary quadratic field.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §7, Theorem 7.24, and §9, Exercise 9.20 (degrees of ring
  class fields).
* B. H. Gross, _Kolyvagin's work on modular elliptic curves_, §3.
-/

public section
noncomputable section

open NumberField
open TauCeti.Multiquadratic (fundamentalDiscriminantChar)
open NumberField.QuadraticField (isFundamentalDiscr_discr)

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K]

/-- *The kernel of a change of conductor.* For a quadratic field {lean}`K` with quadratic character
$`\chi_D` and conductors $`g, m \ge 1`, let $`S` be the set of primes dividing $`g m` but not
{lean}`g`, and $`u = [O_g^x : O_{g m}^x]`. Then the kernel of the surjection
$`\operatorname{Pic} O_{g m} \to \operatorname{Pic} O_g` satisfies

$`\# \ker \cdot u \cdot \prod_{p \in S} p = m \cdot \prod_{p \in S} (p - \chi_D(p))`. -/
theorem card_ker_mapPic_intAddMulOrder_mul_relIndex_mul_prod (hK : Module.finrank ℚ K = 2)
    (g m : ℕ) [NeZero g] [NeZero m] :
    (Nat.card (Hom.ofLE (intAddMulOrder_le_intAddMulOrder_of_dvd K
        (dvd_mul_right g m))).mapPic.ker : ℤ) *
        (Units.map ((intAddMulOrder K (g * m)).toRingOfIntegers.val :
          (intAddMulOrder K (g * m)).toRingOfIntegers →* 𝓞 K)).range.relIndex
          (Units.map ((intAddMulOrder K g).toRingOfIntegers.val :
            (intAddMulOrder K g).toRingOfIntegers →* 𝓞 K)).range *
        ∏ p ∈ (g * m).primeFactors \ g.primeFactors, (p : ℤ) =
      m * ∏ p ∈ (g * m).primeFactors \ g.primeFactors,
        ((p : ℤ) - fundamentalDiscriminantChar (NumberField.discr K)
          (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)
          p) := by
  classical
  have hF := card_pic_intAddMulOrder_mul_index_mul_prod hK (g * m)
  have hG := card_pic_intAddMulOrder_mul_index_mul_prod hK g
  set χ := fundamentalDiscriminantChar (NumberField.discr K) (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)
  set S := (g * m).primeFactors \ g.primeFactors
  have hsub : g.primeFactors ⊆ (g * m).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_right g m) (NeZero.ne _)
  -- `#Pic O_{g m} = #ker · #Pic O_g` and `[(𝓞 K)ˣ : O_{g m}ˣ] = u · [(𝓞 K)ˣ : O_gˣ]`.
  have hcard := congrArg (Nat.cast : ℕ → ℤ) (card_pic_eq_card_ker_mapPic_ofLE_mul
    (intAddMulOrder_le_intAddMulOrder_of_dvd K (dvd_mul_right g m)))
  have hindex := congrArg (Nat.cast : ℕ → ℤ) (Subgroup.relIndex_mul_index
    (range_unitsMap_le_range_unitsMap
    (intAddMulOrder_le_intAddMulOrder_of_dvd K (dvd_mul_right g m))))
  push_cast at hcard hindex
  -- In the class number formula for `O_{g m}`, split the products over the primes of `g m` into
  -- those over `S` and over the primes of `g`.
  rw [← Finset.prod_sdiff hsub, ← Finset.prod_sdiff hsub (f := fun p : ℕ ↦ (p : ℤ) - χ p), hcard,
    ← hindex] at hF
  have hA : (Nat.card (Pic (intAddMulOrder K g)) : ℤ) *
      (Units.map ((intAddMulOrder K g).toRingOfIntegers.val :
        (intAddMulOrder K g).toRingOfIntegers →* 𝓞 K)).range.index *
      ∏ p ∈ g.primeFactors, (p : ℤ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr
      (intAddMulOrder K g).index_range_unitsMap_ne_zero)) (Finset.prod_ne_zero_iff.mpr ?_)
    exact fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  refine mul_right_cancel₀ hA ?_
  push_cast at hF
  linear_combination hF - m * (∏ p ∈ S, ((p : ℤ) - χ p)) * hG

/-- *The kernel of a change of conductor at a new prime.* For a quadratic field {lean}`K` with
quadratic character $`\chi_D`, a conductor $`c \ge 1` and a prime $`\mathcal{l} \nmid c`, the kernel
of the surjection $`\operatorname{Pic} O_{c \mathcal{l}} \to \operatorname{Pic} O_c` satisfies
$`\# \ker \cdot [O_c^\times : O_{c \ell}^\times] = \ell - \chi_D(\ell)`. -/
theorem card_ker_mapPic_intAddMulOrder_mul_relIndex_of_not_dvd (hK : Module.finrank ℚ K = 2)
    (c ℓ : ℕ) [NeZero c] [Fact ℓ.Prime] (hℓc : ¬ ℓ ∣ c) :
    (Nat.card (Hom.ofLE (intAddMulOrder_le_intAddMulOrder_of_dvd K
        (dvd_mul_right c ℓ))).mapPic.ker : ℤ) *
        (Units.map ((intAddMulOrder K (c * ℓ)).toRingOfIntegers.val :
          (intAddMulOrder K (c * ℓ)).toRingOfIntegers →* 𝓞 K)).range.relIndex
          (Units.map ((intAddMulOrder K c).toRingOfIntegers.val :
            (intAddMulOrder K c).toRingOfIntegers →* 𝓞 K)).range =
      ℓ - fundamentalDiscriminantChar (NumberField.discr K)
        (@isFundamentalDiscr_discr K _ _ ⟨hK⟩) ℓ := by
  have hℓ := Fact.out (p := ℓ.Prime)
  have hS : (c * ℓ).primeFactors \ c.primeFactors = {ℓ} := by
    rw [Nat.primeFactors_mul (NeZero.ne c) hℓ.ne_zero, hℓ.primeFactors, Finset.union_sdiff_left,
      Finset.sdiff_eq_self_of_disjoint
        (Finset.disjoint_singleton_left.mpr fun h ↦ hℓc (Nat.dvd_of_mem_primeFactors h))]
  have h := card_ker_mapPic_intAddMulOrder_mul_relIndex_mul_prod hK c ℓ
  rw [hS, Finset.prod_singleton, Finset.prod_singleton] at h
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero) (h.trans (mul_comm _ _))

/-- *The kernel of a change of conductor at a repeated prime.* For a quadratic field {lean}`K`, a
conductor $`c \ge 1` and a prime $`\mathcal{l} \mid c`, the kernel of the surjection
$`\operatorname{Pic} O_{c \mathcal{l}} \to \operatorname{Pic} O_c` satisfies
$`\# \ker \cdot [O_c^\times : O_{c \ell}^\times] = \ell`. -/
theorem card_ker_mapPic_intAddMulOrder_mul_relIndex_of_dvd (hK : Module.finrank ℚ K = 2)
    (c ℓ : ℕ) [NeZero c] [Fact ℓ.Prime] (hℓc : ℓ ∣ c) :
    Nat.card (Hom.ofLE (intAddMulOrder_le_intAddMulOrder_of_dvd K
        (dvd_mul_right c ℓ))).mapPic.ker *
        (Units.map ((intAddMulOrder K (c * ℓ)).toRingOfIntegers.val :
          (intAddMulOrder K (c * ℓ)).toRingOfIntegers →* 𝓞 K)).range.relIndex
          (Units.map ((intAddMulOrder K c).toRingOfIntegers.val :
            (intAddMulOrder K c).toRingOfIntegers →* 𝓞 K)).range = ℓ := by
  have hℓ := Fact.out (p := ℓ.Prime)
  have hS : (c * ℓ).primeFactors \ c.primeFactors = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset, Nat.primeFactors_mul (NeZero.ne c) hℓ.ne_zero,
      hℓ.primeFactors, Finset.union_subset_iff]
    exact ⟨subset_rfl, Finset.singleton_subset_iff.mpr
      (Nat.mem_primeFactors.mpr ⟨hℓ, hℓc, NeZero.ne c⟩)⟩
  have h := card_ker_mapPic_intAddMulOrder_mul_relIndex_mul_prod hK c ℓ
  rw [hS, Finset.prod_empty, Finset.prod_empty, mul_one, mul_one] at h
  exact_mod_cast h

/-- *The unit index of a change of conductor.* In an imaginary quadratic field {lean}`K` and for
$`m > 1`, the index $`[O_c^x : O_{c m}^x]` is $`1` when $`c > 1`. When $`c = 1` it is $`2` if
$`\operatorname{disc}(K) = -4`, $`3` if $`\operatorname{disc}(K) = -3`, and $`1` otherwise. -/
theorem relIndex_range_unitsMap_intAddMulOrder_mul [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (c m : ℕ) [NeZero c] [NeZero m] (hm : 1 < m) :
    (Units.map ((intAddMulOrder K (c * m)).toRingOfIntegers.val :
        (intAddMulOrder K (c * m)).toRingOfIntegers →* 𝓞 K)).range.relIndex
        (Units.map ((intAddMulOrder K c).toRingOfIntegers.val :
          (intAddMulOrder K c).toRingOfIntegers →* 𝓞 K)).range =
      if c = 1 then
        if NumberField.discr K = -4 then 2 else if NumberField.discr K = -3 then 3 else 1
      else 1 := by
  have hindex := Subgroup.relIndex_mul_index
    (range_unitsMap_le_range_unitsMap (intAddMulOrder_le_intAddMulOrder_of_dvd K
      (dvd_mul_right c m)))
  have hcm : c * m ≠ 1 := fun h ↦ hm.ne' (Nat.eq_one_of_mul_eq_one_left h)
  rw [index_range_unitsMap_intAddMulOrder hK, index_range_unitsMap_intAddMulOrder hK] at hindex
  simp only [hcm, ↓reduceIte] at hindex
  split_ifs at hindex ⊢ <;> omega

end TauCeti.GlobalNumberFields.NumberFieldOrder
