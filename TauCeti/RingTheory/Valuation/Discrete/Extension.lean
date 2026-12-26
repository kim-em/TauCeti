/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
public import TauCeti.RingTheory.Valuation.Discrete.HasExtension

import Mathlib.RingTheory.Valuation.Integral
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Valuation.Discrete.Basic
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.Integral.Basic
import TauCeti.RingTheory.Valuation.Surjective
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalized extension of a henselian discrete valuation to a finite extension

Let $`v` be a surjective $`\mathbb{Z}^{m0}`-valued valuation of a field $`F` whose valuation ring
$`R` is henselian, for instance complete (Mathlib's {name}`IsAdicComplete.henselianRing`), and let
$`E / F` be a finite extension. There is exactly one surjective $`\mathbb{Z}^{m0}`-valued valuation
$`w` of $`E` that is at most $`1` on $`R`. It is the _normalized extension_
{forward}`Valuation.normalizedExtension` applied to $`v`, $`E` and $`hv` of $`v` to $`E`: its
valuation ring is the integral closure of $`R` in $`E`, and on $`F` its order function is a positive
multiple of that of $`v`, $`\operatorname{ord}_w a = e \cdot \operatorname{ord}_v a`. The multiple
$`e`, the ramification index, is the value-group ramification index
{name}`Valuation.ramificationIdx` of $`w` over $`F` (which agrees with {name}`Valuation.ordIndex` of
the restriction of $`w` to $`F`).

Neither $`E / F` nor the residue field extension needs to be separable, and the residue field of
$`F` may be arbitrary. The construction is the adic valuation of the integral closure $`S` of $`R`
in $`E`, which is a discrete valuation ring because $`R` is henselian
({name}`TauCeti.integralClosure.isDiscreteValuationRing`, by Krull–Akizuki and the locality of
integral extensions of henselian rings). Uniqueness holds because a surjective valuation of $`E`
that is at most $`1` on $`R` is at most $`1` on $`S`, hence is the adic valuation of a height one
prime of $`S` ({name}`Valuation.valuation_heightOneSpectrum`), and the maximal ideal is the only
such prime.

In a finite tower $`F \subseteq K \subseteq E` the restriction to $`K` of the normalized extension
to $`E` is equivalent to the normalized extension to $`K`, and the ramification indices multiply.

## Main definitions

* {forward}`Valuation.normalizedExtension`: the normalized extension of $`v` to a finite extension
  $`E`.

## Main results

* {forward}`Valuation.isDiscreteValuationRing_integralClosure`,
  {forward}`Valuation.normalizedExtension_def`, {forward}`Valuation.normalizedExtension_surjective`,
  {forward}`Valuation.isRankOneDiscrete_normalizedExtension`,
  {forward}`Valuation.normalizedExtension_le_one_iff`,
  {forward}`Valuation.valuationSubring_normalizedExtension`,
  {forward}`Valuation.isEquiv_comap_normalizedExtension`,
  {forward}`Valuation.hasExtension_normalizedExtension`,
  {forward}`Valuation.ord_normalizedExtension_algebraMap`, and
  {forward}`Valuation.ramificationIdx_normalizedExtension_pos`: properties of the normalized
  extension.
* {forward}`Valuation.eq_normalizedExtension_of_forall_le_one` and
  {forward}`Valuation.eq_normalizedExtension_of_isEquiv`: uniqueness among surjective valuations of
  $`E`.
* {forward}`Valuation.normalizedExtension_self`: the normalized extension to $`F` itself is $`v`.
* {forward}`Valuation.isEquiv_comap_normalizedExtension_of_isScalarTower`,
  {forward}`Valuation.hasExtension_normalizedExtension_of_isScalarTower`, and
  {forward}`Valuation.ramificationIdx_normalizedExtension_eq_mul`: compatibility with a finite
  tower, and multiplicativity of ramification indices.

## References

* J.-P. Serre, _Local Fields_, Chapter II, §2, Proposition 3.
* P. Gille and T. Szamuely, _Central Simple Algebras and Galois Cohomology_, 2nd ed., Appendix
  A.6, Proposition A.6.8.
* The Stacks Project, Tag 09E4 and Remark 15.116.1 (Tag 09EM).
-/

public section

open scoped WithZero

namespace Valuation


open IsLocalRing IsDedekindDomain

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)
  [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]

section Extension

variable (E : Type*) [Field E] [Algebra F E] [FiniteDimensional F E]

/-- For a surjective $`\mathbb{Z}^{m0}`-valued valuation {lean}`v` of {lean}`F` with henselian
valuation ring, the integral closure of the valuation ring of {lean}`v` in a finite extension
{lean}`E` is a discrete valuation ring. This is not an instance, because it depends on the
surjectivity hypothesis {lean}`hv`. -/
theorem isDiscreteValuationRing_integralClosure (hv : Function.Surjective v) :
    IsDiscreteValuationRing (integralClosure v.valuationSubring E) :=
  have := valuationSubring_isDiscreteValuationRing_of_surjective v hv
  TauCeti.integralClosure.isDiscreteValuationRing v.valuationSubring F E

/-- The *normalized extension* of a surjective $`\mathbb{Z}^{m0}`-valued valuation {lean}`v` of
{lean}`F`, whose valuation ring is henselian, to a finite extension {lean}`E` of {lean}`F`: the
unique surjective $`\mathbb{Z}^{m0}`-valued valuation of {lean}`E` that is at most $`1` on the
valuation ring of {lean}`v` ({forward}`Valuation.eq_normalizedExtension_of_forall_le_one`). It is
the adic valuation of the integral closure of the valuation ring of {lean}`v` in {lean}`E`, which is
a discrete valuation ring. -/
noncomputable def normalizedExtension (hv : Function.Surjective v) : Valuation E ℤᵐ⁰ :=
  have := isDiscreteValuationRing_integralClosure v E hv
  have := integralClosure.isFractionRing_of_finite_extension (A := v.valuationSubring) F E
  (IsDiscreteValuationRing.maximalIdeal (integralClosure v.valuationSubring E)).valuation E

variable (hv : Function.Surjective v)

/-- The normalized extension is the adic valuation of the maximal ideal of the integral closure of
the valuation ring of {lean}`v` in {lean}`E`. -/
theorem normalizedExtension_def [IsDiscreteValuationRing (integralClosure v.valuationSubring E)]
    [IsFractionRing (integralClosure v.valuationSubring E) E] :
    v.normalizedExtension E hv =
      (IsDiscreteValuationRing.maximalIdeal (integralClosure v.valuationSubring E)).valuation E :=
  (rfl)

/-- The normalized extension is surjective onto $`\mathbb{Z}^{m0}`. -/
theorem normalizedExtension_surjective : Function.Surjective (v.normalizedExtension E hv) := by
  have := isDiscreteValuationRing_integralClosure v E hv
  have := integralClosure.isFractionRing_of_finite_extension (A := v.valuationSubring) F E
  rw [normalizedExtension_def]
  exact HeightOneSpectrum.valuation_surjective E _

/-- The normalized extension is rank-one discrete. -/
instance isRankOneDiscrete_normalizedExtension :
    (v.normalizedExtension E hv).IsRankOneDiscrete :=
  .of_surjective (normalizedExtension_surjective v E hv)

/-- *The valuation ring of the normalized extension is the integral closure* of the valuation
ring of {lean}`v` in {lean}`E`. -/
theorem normalizedExtension_le_one_iff {x : E} :
    v.normalizedExtension E hv x ≤ 1 ↔ IsIntegral v.valuationSubring x := by
  have := isDiscreteValuationRing_integralClosure v E hv
  have := integralClosure.isFractionRing_of_finite_extension (A := v.valuationSubring) F E
  rw [normalizedExtension_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
    exact y.property
  · exact HeightOneSpectrum.valuation_le_one _ (⟨x, h⟩ : integralClosure v.valuationSubring E)

/-- The valuation subring of the normalized extension is the integral closure of the valuation
ring of {lean}`v` in {lean}`E`. -/
theorem valuationSubring_normalizedExtension :
    (v.normalizedExtension E hv).valuationSubring.toSubring =
      (integralClosure v.valuationSubring E).toSubring := by
  ext x
  exact normalizedExtension_le_one_iff v E hv

/-- *The restriction of the normalized extension to {lean}`F` is equivalent to {lean}`v`.* -/
theorem isEquiv_comap_normalizedExtension :
    ((v.normalizedExtension E hv).comap (algebraMap F E)).IsEquiv v :=
  isEquiv_iff_val_le_one.mpr fun {a} ↦ by
    rw [comap_apply, normalizedExtension_le_one_iff, isIntegral_algebraMap_iff_le_one]

/-- The normalized extension extends {lean}`v` in the sense of {name}`Valuation.HasExtension`. -/
instance hasExtension_normalizedExtension : v.HasExtension (v.normalizedExtension E hv) :=
  ⟨(isEquiv_comap_normalizedExtension v E hv).symm⟩

/-- *On {lean}`F`, the order function of the normalized extension is the ramification index times
that of {lean}`v`.* The ramification index is positive by
{forward}`Valuation.ramificationIdx_normalizedExtension_pos`. -/
theorem ord_normalizedExtension_algebraMap (a : F) :
    ord (v.normalizedExtension E hv) (algebraMap F E a) =
      (v.normalizedExtension E hv).ramificationIdx F * ord v a := by
  have := IsRankOneDiscrete.of_surjective hv
  simpa [discreteNormalization_eq_self_of_surjective hv,
    discreteNormalization_eq_self_of_surjective (normalizedExtension_surjective v E hv)] using
    ord_discreteNormalization_algebraMap v (v.normalizedExtension E hv) a

/-- *The ramification index of the normalized extension is positive.* -/
theorem ramificationIdx_normalizedExtension_pos :
    0 < (v.normalizedExtension E hv).ramificationIdx F :=
  (v.normalizedExtension E hv).ramificationIdx_pos (K := F)

/-- *Uniqueness of the normalized extension.* A surjective $`\mathbb{Z}^{m0}`-valued valuation of
{lean}`E` that is at most $`1` on the valuation ring of {lean}`v` is the normalized extension. -/
theorem eq_normalizedExtension_of_forall_le_one {w : Valuation E ℤᵐ⁰}
    (hw : Function.Surjective w) (h : ∀ a : F, v a ≤ 1 → w (algebraMap F E a) ≤ 1) :
    w = v.normalizedExtension E hv := by
  have := isDiscreteValuationRing_integralClosure v E hv
  have := integralClosure.isFractionRing_of_finite_extension (A := v.valuationSubring) F E
  have := isNontrivial_of_surjective hw
  -- The ring of integers of `w` is integrally closed in `E` and contains the valuation ring of
  -- `v`, so it contains the integral closure `S` of the latter.
  have hS : ∀ s : integralClosure v.valuationSubring E,
      w (algebraMap (integralClosure v.valuationSubring E) E s) ≤ 1 := fun s ↦
    (Subring.integralClosure_le_iff (R := v.valuationSubring) (T := w.integer).mpr
      fun r ↦ h r r.property) s.property
  -- So `w` is the adic valuation of a height one prime of the discrete valuation ring `S`, and the
  -- maximal ideal is the only one.
  rw [normalizedExtension_def, ← HeightOneSpectrum.eq_maximalIdeal (heightOneSpectrum _ w hS),
    valuation_heightOneSpectrum hw hS]

/-- *Uniqueness of the normalized extension.* A surjective $`\mathbb{Z}^{m0}`-valued valuation of
{lean}`E` whose restriction to {lean}`F` is equivalent to {lean}`v` is the normalized extension. -/
theorem eq_normalizedExtension_of_isEquiv {w : Valuation E ℤᵐ⁰} (hw : Function.Surjective w)
    (h : (w.comap (algebraMap F E)).IsEquiv v) : w = v.normalizedExtension E hv :=
  eq_normalizedExtension_of_forall_le_one v E hv hw fun _ ha ↦ h.le_one_iff_le_one.mpr ha

end Extension

/-- *The normalized extension of {lean}`v` to {lean}`F` itself is {lean}`v`.* -/
@[simp]
theorem normalizedExtension_self (hv : Function.Surjective v) : v.normalizedExtension F hv = v :=
  (eq_normalizedExtension_of_forall_le_one v F hv hv fun _ ha ↦ by
    rwa [Algebra.algebraMap_self, RingHom.id_apply]).symm

section Tower

variable (K E : Type*) [Field K] [Field E] [Algebra F K] [Algebra F E] [Algebra K E]
  [IsScalarTower F K E] [FiniteDimensional F K] [FiniteDimensional F E]
  (hv : Function.Surjective v)

/-- *Normalized extensions in a tower.* For finite extensions $`F \subseteq K \subseteq E`, the
restriction to {lean}`K` of the normalized extension of {lean}`v` to {lean}`E` is equivalent to the
normalized extension of {lean}`v` to {lean}`K`. -/
theorem isEquiv_comap_normalizedExtension_of_isScalarTower :
    ((v.normalizedExtension E hv).comap (algebraMap K E)).IsEquiv (v.normalizedExtension K hv) :=
  isEquiv_iff_val_le_one.mpr fun {x} ↦ by
    rw [comap_apply, normalizedExtension_le_one_iff, normalizedExtension_le_one_iff,
      isIntegral_algebraMap_iff]

/-- In a tower $`F \subseteq K \subseteq E` of finite extensions, the normalized extension to
{lean}`E` extends the normalized extension to {lean}`K` in the sense of
{name}`Valuation.HasExtension`. -/
instance hasExtension_normalizedExtension_of_isScalarTower :
    (v.normalizedExtension K hv).HasExtension (v.normalizedExtension E hv) :=
  ⟨(isEquiv_comap_normalizedExtension_of_isScalarTower v K E hv).symm⟩

/-- *Ramification indices multiply in a tower* $`F \subseteq K \subseteq E` of finite extensions. -/
theorem ramificationIdx_normalizedExtension_eq_mul :
    (v.normalizedExtension E hv).ramificationIdx F =
      (v.normalizedExtension K hv).ramificationIdx F *
        (v.normalizedExtension E hv).ramificationIdx K :=
  ramificationIdx_tower F (v.normalizedExtension K hv) (v.normalizedExtension E hv)

end Tower

end Valuation
