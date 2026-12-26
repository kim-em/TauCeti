/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.NumberTheory.NumberField.Ideal.Torsion
import scripts.DocRoles

set_option doc.verso true

/-!
# The number of $`I`-torsion points of $`(\mathbb{A}_f/\hat{O})^n`

Let $`R` be a Dedekind domain with fraction field $`K` and $`n` a finite type. The $`R`-module
$`T_n = (\mathbb{A}_f/\hat{O})^n` is isomorphic to $`(K/R)^n`
({name}`IsDedekindDomain.FiniteAdeleRing.adelicTorsionEquiv`), and the elements of a product killed
by a set of scalars are the families of elements killed by it ({name}`Submodule.torsionBySet_pi`).
So for every set $`s \subseteq R` the $`s`-torsion of $`T_n` has $`\#(K/R)[s]^{|n|}` elements.

For the ring of integers $`\mathcal{O}_E` of a number field $`E` and an ideal $`I \ne 0`, the
$`I`-torsion of $`E/\mathcal{O}_E` is $`I^{-1}/\mathcal{O}_E`, of size $`N(I)`
({name}`Ideal.natCard_torsionBySet_quotient_one`). Hence the $`I`-torsion of $`\mathbb{A}_f/\hat{O}`
has $`N(I)` elements and the $`I`-torsion of $`T_n` has $`N(I)^{|n|}` elements. The counts also hold
for $`I = 0` with the convention that {name}`Nat.card` of an infinite type is $`0`.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.natCard_torsionBySet_pi_adeleQuotient`: the
  $`s`-torsion of $`(\mathbb{A}_f/\hat{O})^n` has $`\#(K/R)[s]^{|n|}` elements.
* {forward}`IsDedekindDomain.FiniteAdeleRing.natCard_torsionBySet_pi_adeleQuotient_eq_absNorm_pow`:
  over a number field, the $`I`-torsion of $`(\mathbb{A}_f/\hat{O})^n` has $`N(I)^{|n|}` elements.
* {forward}`IsDedekindDomain.FiniteAdeleRing.natCard_torsionBySet_adeleQuotient_eq_absNorm`,
  {forward}`IsDedekindDomain.FiniteAdeleRing.finite_torsionBySet_adeleQuotient`: over a number
  field, the $`I`-torsion of $`\mathbb{A}_f/\hat{O}` has $`N(I)` elements, so it is finite for
  $`I \ne 0`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.natCard_dvd_absNorm_pow_of_forall_smul_eq_zero`: a
  subgroup of $`(\mathbb{A}_f/\hat{O})^n` killed by $`x \in \mathcal{O}_E` has order dividing
  $`N(x)^{|n|}`.

## References

* the folder grh of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207
  ([New.card\_torsionBySet\_adelicTorsion][Model-764]; the bound
  {forward (full := IsDedekindDomain.FiniteAdeleRing.natCard_dvd_absNorm_pow_of_forall_smul_eq_zero)}`natCard_dvd_absNorm_pow_of_forall_smul_eq_zero`
  is the first step of
  [New.Variety.coprime\_card\_of\_le\_torsionBySet][PELDataExistence-250] in
  [Lib/Shimura/IntegralModel/PELDataExistence.lean][PELDataExistence]).

[PELDataExistence]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/IntegralModel/PELDataExistence.lean
[Model-764]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/HeckeTower/Model.lean#L764
[PELDataExistence-250]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/IntegralModel/PELDataExistence.lean#L250
-/

public section

open NumberField Submodule

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (R K) in
/-- *The {lean}`s`-torsion of $`(\mathbb{A}_f/\hat{O})^n` has $`\#(K/R)[s]^{|n|}` elements*: for a
Dedekind domain {lean}`R` with fraction field {lean}`K`, a finite type {lean}`n` and a set {lean}`s`
of scalars, the elements of {lean}`n → AdeleQuotient R K` killed by {lean}`s` are as many as the
$`|n|`-th power of the number of elements of $`K / R` killed by {lean}`s`. -/
theorem natCard_torsionBySet_pi_adeleQuotient (n : Type*) [Fintype n] (s : Set R) :
    Nat.card (torsionBySet R (n → AdeleQuotient R K) s) =
      Nat.card (torsionBySet R (K ⧸ (1 : Submodule R K)) s) ^ Fintype.card n := by
  have he : Nat.card (torsionBySet R (n → K ⧸ (1 : Submodule R K)) s) =
      Nat.card (torsionBySet R (n → AdeleQuotient R K) s) :=
    Nat.card_congr <| (adelicTorsionEquiv R K n).toEquiv.subtypeEquiv fun x ↦ by
      simp only [mem_torsionBySet_iff, LinearEquiv.coe_toEquiv, ← map_smul,
        LinearEquiv.map_eq_zero_iff]
  rw [← he, torsionBySet_pi, ← Nat.card_eq_fintype_card, ← Nat.card_fun]
  exact Nat.card_congr (Equiv.Set.univPi fun _ ↦ _)

/-- *The {lean}`I`-torsion of $`(\mathbb{A}_f/\hat{O})^n` has $`N(I)^{|n|}` elements*, for an ideal
{lean}`I` of the ring of integers $`\mathcal{O}_E` of a number field {lean}`E` and a finite type
{lean}`n`. For $`I = 0` and {lean}`n` nonempty both sides are $`0`, as {name}`Nat.card` of an
infinite type is $`0`. -/
theorem natCard_torsionBySet_pi_adeleQuotient_eq_absNorm_pow {E : Type*} [Field E]
    [NumberField E] (n : Type*) [Fintype n] (I : Ideal (𝓞 E)) :
    Nat.card (torsionBySet (𝓞 E) (n → AdeleQuotient (𝓞 E) E) I) =
      Ideal.absNorm I ^ Fintype.card n := by
  rw [natCard_torsionBySet_pi_adeleQuotient, Ideal.natCard_torsionBySet_quotient_one]

/-- *The {lean}`I`-torsion of $`\mathbb{A}_f/\hat{O}` has $`N(I)` elements*, for an ideal {lean}`I`
of the ring of integers $`\mathcal{O}_E` of a number field {lean}`E`. For $`I = 0` both sides are
$`0`, as {name}`Nat.card` of an infinite type is $`0`. -/
theorem natCard_torsionBySet_adeleQuotient_eq_absNorm {E : Type*} [Field E] [NumberField E]
    (I : Ideal (𝓞 E)) :
    Nat.card (torsionBySet (𝓞 E) (AdeleQuotient (𝓞 E) E) I) = Ideal.absNorm I := by
  rw [← Ideal.natCard_torsionBySet_quotient_one]
  exact Nat.card_congr <| ((quotientEquivQuotientIntegralAdeles (𝓞 E) E).toEquiv.subtypeEquiv
    fun x ↦ by simp only [mem_torsionBySet_iff, LinearEquiv.coe_toEquiv, ← map_smul,
      LinearEquiv.map_eq_zero_iff]).symm

/-- For a nonzero ideal {lean}`I` of the ring of integers $`\mathcal{O}_E` of a number field
{lean}`E`, the {lean}`I`-torsion of $`\mathbb{A}_f/\hat{O}` is finite. -/
theorem finite_torsionBySet_adeleQuotient {E : Type*} [Field E] [NumberField E]
    {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) : Finite (torsionBySet (𝓞 E) (AdeleQuotient (𝓞 E) E) I) :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_torsionBySet_adeleQuotient_eq_absNorm]
    exact Ideal.absNorm_eq_zero_iff.not.mpr hI

/-- A subgroup of $`(\mathbb{A}_f/\hat{O})^n` killed by an integer {lean}`x` of a number field
{lean}`E` has order dividing $`N(x)^{|n|}`, the order of the {lean}`x`-torsion. -/
theorem natCard_dvd_absNorm_pow_of_forall_smul_eq_zero {E : Type*} [Field E] [NumberField E]
    {n : Type*} [Fintype n] {T : AddSubgroup (n → AdeleQuotient (𝓞 E) E)} {x : 𝓞 E}
    (hT : ∀ s ∈ T, x • s = 0) :
    Nat.card T ∣ Ideal.absNorm (Ideal.span {x}) ^ Fintype.card n := by
  have hle : T ≤ (torsionBy (𝓞 E) (n → AdeleQuotient (𝓞 E) E) x).toAddSubgroup :=
    fun s hs ↦ (Submodule.mem_torsionBy_iff _ _).mpr (hT s hs)
  refine (AddSubgroup.card_dvd_of_le hle).trans (dvd_of_eq ?_)
  rw [← torsionBySet_span_singleton_eq, ← natCard_torsionBySet_pi_adeleQuotient_eq_absNorm_pow,
    Ideal.submodule_span_eq]
  -- a submodule and its additive subgroup have the same carrier
  rfl

end IsDedekindDomain.FiniteAdeleRing
