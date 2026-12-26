/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import TauCeti.RingTheory.SplitAlgebra.Descent

import Mathlib.RingTheory.Flat.Localization
import TauCeti.RingTheory.Ideal.GoingUp
import scripts.DocRoles

set_option doc.verso true

/-!
# Trace splittings and the direct summand theorem over $`\mathbb{Q}`

Let $`R` be an integrally closed domain with fraction field $`K`, and let $`L` be a field extension
of $`K` of degree $`d`. The trace of an element of $`L` integral over $`R` is integral over $`R` and
lies in $`K`, hence lies in $`R`. So if $`d` is a unit of $`R`, the divided trace
$`d^{-1} \cdot \operatorname{Tr}_{L/K}` restricts to an $`R`-linear map from any integral
$`R`-algebra $`S` mapping to $`L` back to $`R`, and it takes $`1` to $`d^{-1} \cdot d = 1`: it
splits $`S` over $`R`.

Over a ring containing $`\mathbb{Q}` every positive degree is a unit. Choosing a prime of a finite
injective algebra $`S` lying over the zero ideal and taking $`L` to be the fraction field of the
quotient gives the direct summand theorem in this case: every finite $`R`-algebra with injective
structure map is split over an integrally closed domain $`R` containing $`\mathbb{Q}`. Since
splitting of finitely presented algebras is detected at maximal ideals, the same holds over every
ring containing $`\mathbb{Q}` whose localizations at maximal ideals are integrally closed domains,
for finitely presented algebras.

## Main results

* {forward}`TauCeti.exists_splitting_algebraMap_eq_trace`: for an integral $`R`-algebra $`S`, an
  $`R`-algebra map $`f : S \to L` and $`[L : K]` a unit of $`R`, the divided trace
  $`x \mapsto [L : K]^{-1} \cdot \operatorname{Tr}_{L/K}(f(x))` takes values in $`R` and splits $`S`
  over $`R`.
* {forward}`TauCeti.SplitAlgebra.of_isUnit_finrank`: the splitting statement alone.
* {forward}`TauCeti.SplitAlgebra.of_injective_of_algebraRat`: over an integrally closed domain
  containing $`\mathbb{Q}`, every finite algebra with injective structure map is split.
* {forward}`TauCeti.SplitAlgebra.of_injective_of_algebraRat_of_localization_maximal`: the same over
  a ring containing $`\mathbb{Q}` whose localizations at maximal ideals are integrally closed
  domains, for algebras finitely presented as modules.

## References

* Y. André, _La conjecture du facteur direct_, Publ. Math. IHÉS 127 (2018), §0.2.
* B. Bhatt, _Derived splinters in positive characteristic_, Compos. Math. 148 (2012),
  Example 1.1.
-/

public section

open Module

namespace TauCeti

section Trace

variable {R K L S : Type*} [CommRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Ring S] [Algebra R S] [Algebra.IsIntegral R S]

/-- The divided trace splits integral algebras over an integrally closed domain. Let {lean}`R` be an
integrally closed domain with fraction field {lean}`K`, let {lean}`L` be an extension of {lean}`K`
whose degree $`[L : K]` is a unit of {lean}`R`, and let $`f : S \to L` be an {lean}`R`-algebra map
from an integral {lean}`R`-algebra {lean}`S`. Then
$`x \mapsto [L : K]^{-1} \cdot \operatorname{Tr}_{L/K}(f(x))` takes values in {lean}`R`, and as an
{lean}`R`-linear map $`S \to R` it takes $`1` to $`1`. -/
theorem exists_splitting_algebraMap_eq_trace (f : S →ₐ[R] L) (hd : IsUnit (finrank K L : R)) :
    ∃ ρ : S →ₗ[R] R, ρ 1 = 1 ∧
      ∀ x, algebraMap R K (ρ x) = (finrank K L : K)⁻¹ * Algebra.trace K L (f x) := by
  have hdK : (finrank K L : K) ≠ 0 := by
    simpa using (hd.map (algebraMap R K)).ne_zero
  have : FiniteDimensional K L :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero fun h ↦ hdK (by simp [h]))
  -- `f` lands in the integral closure of `R` in `L`, where Mathlib restricts the trace to `R`.
  let g : S →ₐ[R] integralClosure R L :=
    f.codRestrict _ fun x ↦
      (mem_integralClosure_iff R L).2 ((Algebra.IsIntegral.isIntegral x).map f)
  let ρ : S →ₗ[R] R :=
    (hd.unit⁻¹ : Rˣ).val • (Algebra.intTraceAux R K L (integralClosure R L) ∘ₗ g.toLinearMap)
  have hu : algebraMap R K (hd.unit⁻¹ : Rˣ).val = (finrank K L : K)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_natCast (algebraMap R K), ← map_mul, hd.val_inv_mul, map_one]
  have hρ (x : S) :
      algebraMap R K (ρ x) = (finrank K L : K)⁻¹ * Algebra.trace K L (f x) := by
    simp only [ρ, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, map_mul, hu,
      Algebra.map_intTraceAux, AlgHom.toLinearMap_apply, Subalgebra.algebraMap_def,
      Algebra.algebraMap_self, RingHom.id_apply, AlgHom.coe_codRestrict, g]
  have h1 : Algebra.trace K L 1 = finrank K L := by
    simpa using Algebra.trace_algebraMap (S := L) (1 : K)
  refine ⟨ρ, IsFractionRing.injective R K ?_, hρ⟩
  simp [hρ, h1, hdK]

/-- An integral algebra {lean}`S` over an integrally closed domain {lean}`R` is split as soon as it
maps to a field extension {lean}`L` of the fraction field {lean}`K` of {lean}`R` whose degree
$`[L : K]` is a unit of {lean}`R`. -/
theorem SplitAlgebra.of_isUnit_finrank (f : S →ₐ[R] L) (hd : IsUnit (finrank K L : R)) :
    SplitAlgebra R S := by
  obtain ⟨ρ, hρ, -⟩ := exists_splitting_algebraMap_eq_trace f hd
  exact .of_map_one ρ hρ

end Trace

section Rat

/-- The direct summand theorem over an integrally closed domain containing $`\mathbb{Q}`: every
finite {lean}`R`-algebra {lean}`S` whose structure map is injective is split over {lean}`R`. -/
theorem SplitAlgebra.of_injective_of_algebraRat {R S : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Algebra ℚ R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (h : Function.Injective (algebraMap R S)) : SplitAlgebra R S := by
  -- A prime `q` of `S` over `0` gives a domain `S ⧸ q` finite over `R` and containing `R`; the
  -- divided trace of its fraction field over that of `R` splits `S`.
  obtain ⟨q, hq, hinj⟩ := Ideal.exists_isPrime_algebraMap_quotient_injective h
  have : IsTorsionFree R (S ⧸ q) := isTorsionFree_iff_algebraMap_injective.2 hinj
  let := FractionRing.liftAlgebra R (FractionRing (S ⧸ q))
  have hpos : 0 < finrank (FractionRing R) (FractionRing (S ⧸ q)) := Module.finrank_pos
  refine SplitAlgebra.of_isUnit_finrank (K := FractionRing R)
    ((IsScalarTower.toAlgHom R (S ⧸ q) (FractionRing (S ⧸ q))).comp (Ideal.Quotient.mkₐ R q)) ?_
  rw [← map_natCast (algebraMap ℚ R)]
  exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hpos.ne')).map _

/-- The direct summand theorem over a ring {lean}`R` containing $`\mathbb{Q}` whose localizations at
maximal ideals are integrally closed domains (for instance an integrally closed domain containing
$`\mathbb{Q}`): every {lean}`R`-algebra {lean}`S` finitely presented as an {lean}`R`-module whose
structure map is injective is split over {lean}`R`. -/
theorem SplitAlgebra.of_injective_of_algebraRat_of_localization_maximal {R S : Type*} [CommRing R]
    [Algebra ℚ R] [CommRing S] [Algebra R S] [Module.FinitePresentation R S]
    (hR : ∀ (m : Ideal R) [m.IsMaximal], IsDomain (Localization.AtPrime m) ∧
      IsIntegrallyClosed (Localization.AtPrime m))
    (h : Function.Injective (algebraMap R S)) : SplitAlgebra R S := by
  -- Splitting is detected at the maximal ideals, where the localized algebra is still finite and
  -- injective by flatness of localization.
  refine splitAlgebra_iff_localized_maximal.2 fun m _ ↦ ?_
  obtain ⟨_, _⟩ := hR m
  exact SplitAlgebra.of_injective_of_algebraRat
    (Algebra.TensorProduct.includeLeft_injective (S := Localization.AtPrime m) h)

end Rat

end TauCeti
