/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue
public import TauCeti.NumberTheory.NumberField.Units.Signature.Integer

import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The residue-and-sign presentation of the congruence quotient

Let $`\mathfrak{m}` be a modulus of a number field $`K`. Congruence to one modulo $`\mathfrak{m}` is
two independent conditions on an element of $`\operatorname{primeToSubgroup}(\mathfrak{m})`:
reduction to one in $`(\mathcal{O}_K / \operatorname{finitePart}(\mathfrak{m}))^\times`, and
positivity at each real place selected by $`\operatorname{infinitePart}(\mathfrak{m})`. This file
packages the two conditions into one homomorphism

$$`\operatorname{residueSignHom}(\mathfrak{m}) : \operatorname{primeToSubgroup}(\mathfrak{m})
  \to_{*} (\mathcal{O}_K / \operatorname{finitePart}(\mathfrak{m}))^\times
  \times (\operatorname{infinitePart}(\mathfrak{m}) \to \mathbb{Z}^\times)`

and proves that it is surjective with kernel exactly
$`\operatorname{congruenceSubgroup}(\mathfrak{m})`. The resulting isomorphism
{forward (full := TauCeti.GlobalNumberFields.residueSignEquiv)}`residueSignEquiv` computes the
relative index

```
(congruenceSubgroup 𝔪).relIndex (primeToSubgroup 𝔪)
  = Nat.card (𝓞 K ⧸ 𝔪.finitePart)ˣ * 2 ^ 𝔪.infinitePart.card,
```

which is the residue-and-sign factor of the ray class number formula — the factor _before_ the image
of the global units is divided out — and strengthens the bare finiteness recorded by
{name (scope := "TauCeti.NumberTheory.NumberField.Global.RayClass.Finite")}`TauCeti.GlobalNumberFields.congruenceSubgroup_finiteIndex`.

Surjectivity is the arithmetic content and is _not_ a chinese-remainder statement: the residue class
and the signs have to be realized by one and the same element of $`K^x`, so the proof runs through
weak approximation at the mixed set of places consisting of the primes dividing
$`\operatorname{finitePart}(\mathfrak{m})` together with all real places
({name (full := TauCeti.GlobalNumberFields.exists_fieldUnit_valuation_sub_lt_and_signHom_eq)}`exists_fieldUnit_valuation_sub_lt_and_signHom_eq`).
An approximation to a chosen integral representative of the residue class, closely enough that the
$`v`-adic valuation on $`K` of their difference stays below
$`\exp(-\operatorname{exponent}(\mathfrak{m}, v))` at each prime of the support, has the same
reduction as that representative: the quotient of the two then differs from one by at most that
much, which is the congruence condition recorded by
{name (full := TauCeti.GlobalNumberFields.residue_eq_one_iff)}`residue_eq_one_iff`.

The global units of $`K` are nowhere quotiented out here.  Their image in this quotient is the
obstruction that glues the residue-unit and sign factors to the ordinary class group inside the
ray class group, and it is why the ray class group is not the product of the three.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.residueSignHom`: the reduction-and-signs homomorphism.
* {forward}`TauCeti.GlobalNumberFields.residueSignEquiv`: the induced isomorphism from the
  congruence quotient.

## Main results

* {forward}`TauCeti.GlobalNumberFields.residueSignHom_eq_one_iff` and
  {forward}`TauCeti.GlobalNumberFields.ker_residueSignHom`: the kernel is the congruence subgroup.
* {forward}`TauCeti.GlobalNumberFields.residueSignHom_surjective`: every residue unit and sign
  pattern is realized simultaneously, together with its archimedean half
  {forward}`TauCeti.GlobalNumberFields.modulusSignHom_comp_primeToSubgroup_surjective`.
* {forward}`TauCeti.GlobalNumberFields.relIndex_congruenceSubgroup`: the exact relative index.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §1.
* S. Lang, _Algebraic Number Theory_, Chapter VI, §1.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped nonZeroDivisors NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### The signs prescribed by a modulus -/

/-- *The signs of a field unit at the real places selected by a modulus.*  This is {name}`signHom`
restricted to {lean}`𝔪.infinitePart`; the real places outside the modulus are unconstrained and are
forgotten. -/
noncomputable def modulusSignHom (𝔪 : Modulus K) : Kˣ →* (𝔪.infinitePart → ℤˣ) where
  toFun x w := signHom x w.val
  map_one' := funext fun w ↦ by rw [map_one, Pi.one_apply, Pi.one_apply]
  map_mul' x y := funext fun w ↦ by rw [map_mul, Pi.mul_apply, Pi.mul_apply]

@[simp] theorem modulusSignHom_apply (𝔪 : Modulus K) (x : Kˣ) (w : 𝔪.infinitePart) :
    modulusSignHom 𝔪 x w = signHom x w.val := (rfl)

/-- *The prescribed signs are trivial exactly at an element positive on the infinite part.* -/
@[simp] theorem modulusSignHom_eq_one_iff {𝔪 : Modulus K} (x : Kˣ) :
    modulusSignHom 𝔪 x = 1 ↔
      ∀ w ∈ 𝔪.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (x : K) := by
  rw [funext_iff]
  refine ⟨fun h w hw ↦ ?_, fun h w ↦ ?_⟩
  · exact (signHom_apply_eq_one_iff x ⟨w, w.property⟩).mp (h ⟨w, hw⟩)
  · exact (signHom_apply_eq_one_iff x w.val).mpr (h w.val w.property)

/-! ### The reduction-and-signs homomorphism -/

/-- *The residue-and-sign presentation of a modulus.* An element of $`K^x` that is a unit at every
prime dividing {lean}`𝔪.finitePart` has both a reduction in {lean}`(𝓞 K ⧸ 𝔪.finitePart)ˣ` and a sign
at each real place selected by {lean}`𝔪`; congruence to one modulo {lean}`𝔪` is exactly the
vanishing of both.

The two factors are the finite and the archimedean halves of the ray class number formula. -/
noncomputable def residueSignHom (𝔪 : Modulus K) :
    primeToSubgroup 𝔪 →* (𝓞 K ⧸ 𝔪.finitePart)ˣ × (𝔪.infinitePart → ℤˣ) :=
  (residueHom 𝔪).prod ((modulusSignHom 𝔪).comp (primeToSubgroup 𝔪).subtype)

@[simp] theorem residueSignHom_fst (𝔪 : Modulus K) (x : primeToSubgroup 𝔪) :
    (residueSignHom 𝔪 x).1 = residueHom 𝔪 x := (rfl)

@[simp] theorem residueSignHom_snd (𝔪 : Modulus K) (x : primeToSubgroup 𝔪) :
    (residueSignHom 𝔪 x).2 = modulusSignHom 𝔪 (x : Kˣ) := (rfl)

/-- *Congruence to one is exactly trivial reduction together with trivial signs.* -/
@[simp] theorem residueSignHom_eq_one_iff {𝔪 : Modulus K} (x : primeToSubgroup 𝔪) :
    residueSignHom 𝔪 x = 1 ↔ (x : Kˣ) ∈ congruenceSubgroup 𝔪 := by
  rw [Prod.ext_iff, mem_congruenceSubgroup, isCongrOne_iff, Prod.fst_one, Prod.snd_one,
    residueSignHom_fst, residueSignHom_snd, modulusSignHom_eq_one_iff]
  refine and_congr_left fun hpos ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (residue_eq_one_iff x).mp ?_
    rw [← coe_residueHom 𝔪 x, h, Units.val_one]
  · exact residueHom_eq_one_of_mem_congruenceSubgroup
      (mem_congruenceSubgroup.mpr (isCongrOne_iff.mpr ⟨h, hpos⟩))

/-- *The kernel of the residue-and-sign presentation is the congruence subgroup.* -/
theorem ker_residueSignHom (𝔪 : Modulus K) :
    (residueSignHom 𝔪).ker = (congruenceSubgroup 𝔪).subgroupOf (primeToSubgroup 𝔪) := by
  ext x
  rw [MonoidHom.mem_ker, residueSignHom_eq_one_iff, Subgroup.mem_subgroupOf]

/-! ### Surjectivity -/

/-- *The residue-and-sign presentation is surjective.*  Every residue unit modulo the finite part
and every pattern of signs at the real places of the modulus are realized simultaneously by one
element of $`K^x` that is a unit at the finite part.

The two prescriptions are independent: no compatibility between a residue class and a sign pattern
is required, which is what makes the congruence quotient a direct product. -/
theorem residueSignHom_surjective (𝔪 : Modulus K) : Function.Surjective (residueSignHom 𝔪) := by
  -- Weak approximation at the primes of `𝔪.support` together with all the real places: approximate
  -- an integral representative of `u` closely enough to share its reduction, with the signs of `ε`.
  classical
  rintro ⟨u, ε⟩
  obtain ⟨⟨α, hα⟩, hαu⟩ := residueHom_surjective 𝔪 u
  -- Extend the prescribed signs by `1` at the real places outside the modulus.
  obtain ⟨x, hxα, hxs⟩ := exists_fieldUnit_valuation_sub_lt_and_signHom_eq (S := 𝔪.support)
    (fun _ ↦ (α : K)) (fun v ↦ WithZero.exp (-(𝔪.exponent v : ℤ)))
    (fun _ _ ↦ WithZero.exp_ne_zero)
    (fun w ↦ if h : w ∈ 𝔪.infinitePart then ε ⟨w, h⟩ else 1)
  -- The approximation is close enough to `α` to have its valuation at the support.
  have hxα' : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪.finitePart →
      v.valuation K ((x : K) - (α : K)) < v.valuation K (α : K) := fun v hv ↦ by
    rw [mem_primeToSubgroup.mp hα v hv]
    exact lt_of_lt_of_le (hxα v ((Modulus.mem_support_iff 𝔪 v).mpr hv))
      (WithZero.exp_le_one_iff.mpr (neg_nonpos.mpr (Int.natCast_nonneg _)))
  have hx : x ∈ primeToSubgroup 𝔪 := mem_primeToSubgroup.mpr fun v hv ↦ by
    rw [Valuation.map_eq_of_sub_lt (v.valuation K) (hxα' v hv)]
    exact mem_primeToSubgroup.mp hα v hv
  refine ⟨⟨x, hx⟩, Prod.ext ?_ ?_⟩
  · -- The quotient of the approximation by the representative reduces to one.
    have hquot : residueHom 𝔪 (⟨x, hx⟩ * ⟨α, hα⟩⁻¹) = 1 := by
      refine Units.ext ?_
      rw [coe_residueHom, Units.val_one]
      refine (residue_eq_one_iff _).mpr fun v hv ↦ ?_
      have hval : (((⟨x, hx⟩ * ⟨α, hα⟩⁻¹ : primeToSubgroup 𝔪) : Kˣ) : K) - 1 =
          ((x : K) - (α : K)) / (α : K) := by
        rw [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv, Units.val_inv_eq_inv_val]
        field_simp
      rw [hval, map_div₀, mem_primeToSubgroup.mp hα v hv, div_one]
      exact le_of_lt (hxα v ((Modulus.mem_support_iff 𝔪 v).mpr hv))
    rw [map_mul, map_inv, hαu, mul_inv_eq_one] at hquot
    rw [residueSignHom_fst, hquot]
  · rw [residueSignHom_snd]
    funext w
    rw [modulusSignHom_apply, hxs]
    exact dite_eq_left w.property

/-- *Every pattern of signs at the real places of a modulus is realized by a field unit prime to its
finite part.* This is the archimedean half of {name}`residueSignHom_surjective`, the finite half
being {name}`residueHom_surjective`. Unlike {name}`signHom_surjective`, the realizing element is
also constrained at the finite places: it is a unit at every prime dividing {lean}`𝔪.finitePart`. -/
theorem modulusSignHom_comp_primeToSubgroup_surjective (𝔪 : Modulus K) :
    Function.Surjective ((modulusSignHom 𝔪).comp (primeToSubgroup 𝔪).subtype) := fun ε ↦ by
  obtain ⟨x, hx⟩ := residueSignHom_surjective 𝔪 (1, ε)
  exact ⟨x, congrArg Prod.snd hx⟩

/-! ### The congruence quotient and its order -/

/-- *The congruence quotient of a modulus is the residue units times the prescribed signs.* This is
the presentation of
$`\operatorname{primeToSubgroup}(\mathfrak{m}) / \operatorname{congruenceSubgroup}(\mathfrak{m})`
that the ray class number formula is read off, and it is where the finite and the archimedean data
of a modulus become independent coordinates. -/
noncomputable def residueSignEquiv (𝔪 : Modulus K) :
    primeToSubgroup 𝔪 ⧸ (congruenceSubgroup 𝔪).subgroupOf (primeToSubgroup 𝔪) ≃*
      (𝓞 K ⧸ 𝔪.finitePart)ˣ × (𝔪.infinitePart → ℤˣ) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_residueSignHom 𝔪).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (residueSignHom_surjective 𝔪))

@[simp] theorem residueSignEquiv_apply_mk (𝔪 : Modulus K) (x : primeToSubgroup 𝔪) :
    residueSignEquiv 𝔪 (QuotientGroup.mk x) = residueSignHom 𝔪 x := by
  simp only [residueSignEquiv, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk]

/-- *The exact relative index of the congruence subgroup.*  The elements that are units at the
finite part of {lean}`𝔪`, modulo those congruent to one, are counted by the residue units modulo the
finite part times two for each real place of the infinite part.

This refines the finiteness statement
{name (scope := "TauCeti.NumberTheory.NumberField.Global.RayClass.Finite")}`TauCeti.GlobalNumberFields.congruenceSubgroup_finiteIndex`
to an equality. It is the residue-and-sign factor entering the ray class number formula, which
multiplies the class number only after the image of the global units in this quotient is divided
out; that image is the obstruction described in the module docstring. -/
theorem relIndex_congruenceSubgroup (𝔪 : Modulus K) :
    (congruenceSubgroup 𝔪).relIndex (primeToSubgroup 𝔪) =
      Nat.card (𝓞 K ⧸ 𝔪.finitePart)ˣ * 2 ^ 𝔪.infinitePart.card := by
  rw [Subgroup.relIndex, ← ker_residueSignHom, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (residueSignHom_surjective 𝔪),
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_prod, Nat.card_pi]
  congr 1
  rw [Finset.prod_const, Nat.card_eq_fintype_card, Fintype.card_units_int, Finset.card_univ,
    Fintype.card_coe]

end TauCeti.GlobalNumberFields
