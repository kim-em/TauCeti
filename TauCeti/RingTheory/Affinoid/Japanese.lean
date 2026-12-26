/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Affinoid.Basic
public import TauCeti.RingTheory.Nagata

import TauCeti.RingTheory.Affinoid.FiniteQuotient
import TauCeti.RingTheory.Affinoid.Integral.Basic
import TauCeti.RingTheory.Affinoid.NoetherNormalization
import TauCeti.RingTheory.IntegralClosure.ReducedArtinian
import TauCeti.RingTheory.Localization.Reduced
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Japanese
import scripts.DocRoles

set_option doc.verso true

/-!
# Affinoid algebras are Japanese and Nagata, and finiteness of normalization

Every affinoid domain over a complete ultrametric normed field $`K` is Japanese, and every affinoid
algebra over $`K`—including non-domains, non-reduced algebras, and the zero algebra—is Nagata.

By affinoid Noether normalization ({name}`TauCeti.IsAffinoidAlgebra.exists_finite_injective`), any
affinoid domain $`A` admits a finite injective $`K`-algebra map from a Tate algebra
$`K\langle Y_1, \ldots, Y_d\rangle`. Since Tate algebras are Japanese
({name}`TauCeti.MvPowerSeries.isJapanese_isRestricted_subring`) and the Japanese property passes to
finite extension domains ({name}`TauCeti.Ring.IsJapanese.of_finite`), $`A` is Japanese. For a
general affinoid algebra $`A`, $`A` is Noetherian
({name}`TauCeti.IsAffinoidAlgebra.isNoetherianRing`) and every prime quotient $`A / p` is an
affinoid domain and therefore Japanese, so $`A` is Nagata.

Consequently ({name}`TauCeti.Ring.IsNagata.finite_of_isIntegralClosure`), for any reduced
$`A`-algebra $`B` essentially of finite type, any integral closure $`C` of $`A` in $`B` is a finite
$`A`-module. In particular, when $`A` is reduced, $`A` is N-1 ({name}`TauCeti.Ring.IsNagata.isN1`)
so its normalization in any total ring of fractions $`F` is a finite $`A`-module; when $`K` is
nontrivially normed, {name}`TauCeti.IsAffinoidAlgebra.of_finite` shows that these integral closures
are again affinoid $`K`-algebras ({forward}`TauCeti.IsAffinoidAlgebra.of_isIntegralClosure`).

## Main results

* {forward}`TauCeti.IsAffinoidAlgebra.isJapanese`: every affinoid domain over a complete ultrametric
  normed field is Japanese.
* {forward}`TauCeti.IsAffinoidAlgebra.isNagata`: every affinoid algebra over a complete ultrametric
  normed field is Nagata.
* {forward}`TauCeti.MvPowerSeries.isNagata_isRestricted_subring`: the Tate algebra
  $`K\langle X_1, \ldots, X_n\rangle` in finitely many variables is Nagata.
* {forward}`TauCeti.IsAffinoidAlgebra.of_isIntegralClosure`,
  {forward}`TauCeti.IsAffinoidAlgebra.integralClosure`,
  {forward}`TauCeti.IsAffinoidAlgebra.of_isIntegralClosure_of_isFractionRing`, and
  {forward}`TauCeti.IsAffinoidAlgebra.integralClosure_fractionRing`: over a nontrivially normed
  complete ultrametric field, these integral closures and normalizations are again affinoid
  $`K`-algebras.

## References

* {cite "bosch-guntzer-remmert"}[Bosch, Güntzer, Remmert, _Non-Archimedean Analysis_], §§5.3.1,
  6.1.2.
* B. Conrad, _Irreducible components of rigid spaces_, Ann. Inst. Fourier 49 (1999), 473–541,
  §1.1.
* [Stacks Project, Tags 032R and 03GH](https://stacks.math.columbia.edu/tag/032E).
-/

public section

namespace TauCeti.IsAffinoidAlgebra

open _root_.MvPowerSeries

section NormedField

variable {K : Type*} {A : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A]

/-- *Affinoid domains are Japanese.* Over any complete ultrametric normed field {lean}`K` (of
arbitrary characteristic and trivial or nontrivial valuation), every affinoid domain {lean}`A` is a
Japanese (N-2) domain. -/
theorem isJapanese [IsDomain A] (hA : IsAffinoidAlgebra K A) : Ring.IsJapanese A := by
  obtain ⟨d, g, hg_inj, hg_fin⟩ := hA.exists_finite_injective
  let : Algebra (IsRestricted.subring (R := K) (fun _ : Fin d ↦ 1)) A := g.toRingHom.toAlgebra
  have : Module.Finite (IsRestricted.subring (R := K) (fun _ : Fin d ↦ 1)) A :=
    RingHom.finite_algebraMap.mp hg_fin
  have : FaithfulSMul (IsRestricted.subring (R := K) (fun _ : Fin d ↦ 1)) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg_inj
  exact Ring.IsJapanese.of_finite (IsRestricted.subring (R := K) (fun _ : Fin d ↦ 1)) A

/-- *Affinoid algebras are Nagata.* Over any complete ultrametric normed field {lean}`K`, every
affinoid {lean}`K`-algebra {lean}`A` (including non-domains, non-reduced algebras, and the zero
algebra) is a Nagata ring: it is Noetherian and every prime quotient $`A / p` is a Japanese domain.
-/
theorem isNagata (hA : IsAffinoidAlgebra K A) : Ring.IsNagata A where
  toIsNoetherian := hA.isNoetherianRing
  isJapanese_quotient p _ := (hA.quotient p).isJapanese

end NormedField

section NontriviallyNormedField

variable {K : Type*} {A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CommRing A] [Algebra K A]

/-- Over a nontrivially normed complete ultrametric field {lean}`K`, any integral closure {name}`C`
of an affinoid {lean}`K`-algebra {lean}`A` in a reduced {lean}`A`-algebra {lean}`B` essentially of
finite type is again an affinoid {lean}`K`-algebra. -/
theorem of_isIntegralClosure (hA : IsAffinoidAlgebra K A) (B : Type*) [CommRing B] [IsReduced B]
    [Algebra A B] [Algebra.EssFiniteType A B]
    {C : Type*} [CommRing C] [Algebra K C] [Algebra A C] [IsScalarTower K A C]
    [Algebra C B] [IsScalarTower A C B] [IsIntegralClosure C A B] :
    IsAffinoidAlgebra K C :=
  have := hA.isNagata
  have : Module.Finite A C := Ring.IsNagata.finite_of_isIntegralClosure B C
  hA.of_finite

/-- Over a nontrivially normed complete ultrametric field {lean}`K`, the integral closure of an
affinoid {lean}`K`-algebra {lean}`A` in any reduced {lean}`A`-algebra {lean}`B` essentially of
finite type (with a compatible {lean}`K`-algebra structure) is again an affinoid {lean}`K`-algebra.
-/
theorem integralClosure (hA : IsAffinoidAlgebra K A) {B : Type*} [CommRing B] [IsReduced B]
    [Algebra K B] [Algebra A B] [IsScalarTower K A B] [Algebra.EssFiniteType A B] :
    IsAffinoidAlgebra K (_root_.integralClosure A B) :=
  hA.of_isIntegralClosure B

/-- Over a nontrivially normed complete ultrametric field {lean}`K`, any integral closure {name}`C`
of a reduced affinoid {lean}`K`-algebra {lean}`A` in a total ring of fractions {lean}`F` of
{lean}`A` is an affinoid {lean}`K`-algebra. -/
theorem of_isIntegralClosure_of_isFractionRing [IsReduced A] (hA : IsAffinoidAlgebra K A)
    (F : Type*) [CommRing F] [Algebra A F] [IsFractionRing A F]
    {C : Type*} [CommRing C] [Algebra K C] [Algebra A C] [IsScalarTower K A C]
    [Algebra C F] [IsScalarTower A C F] [IsIntegralClosure C A F] :
    IsAffinoidAlgebra K C :=
  have := hA.isNagata
  have : Module.Finite A C := Ring.IsN1.finite_of_isIntegralClosure F C
  hA.of_finite

/-- Over a nontrivially normed complete ultrametric field {lean}`K`, the normalization
{lean}`_root_.integralClosure A (FractionRing A)` of a reduced affinoid {lean}`K`-algebra {lean}`A`
in its total ring of fractions is an affinoid {lean}`K`-algebra. -/
theorem integralClosure_fractionRing [IsReduced A] (hA : IsAffinoidAlgebra K A) :
    IsAffinoidAlgebra K (_root_.integralClosure A (FractionRing A)) :=
  hA.of_isIntegralClosure_of_isFractionRing (FractionRing A)

end NontriviallyNormedField

end TauCeti.IsAffinoidAlgebra

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries

/-- *Tate algebras are Nagata.* Over any complete ultrametric normed field {lean}`K`, the Tate
algebra $`K\langle X_1, \ldots, X_n\rangle` in finitely many variables is a Nagata ring. -/
instance isNagata_isRestricted_subring {σ : Type*} {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [Finite σ] :
    Ring.IsNagata (IsRestricted.subring (R := K) (fun _ : σ ↦ 1)) :=
  isAffinoidAlgebra_tate.isNagata

end TauCeti.MvPowerSeries

namespace TauCeti.IsAffinoidAlgebra

open _root_.MvPowerSeries

section Examples

/-- A non-reduced affinoid quotient such as `K⟨X⟩ ⧸ (X²)` is Nagata by typeclass synthesis. -/
example {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    let T := IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)
    let x : T := ⟨_root_.MvPowerSeries.X 0, isRestricted_X _ 0⟩
    Ring.IsNagata (T ⧸ Ideal.span ({x ^ 2} : Set T)) :=
  inferInstance

/-- Over a nontrivially normed complete ultrametric field `K`, the normalization `C` of a reduced
affinoid `K`-algebra `A` in its total ring of fractions is simultaneously finite over `A`, an
affinoid `K`-algebra, and normal (every localization at a prime of `C` is an integrally closed
domain). -/
example {K : Type*} {A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [IsReduced A] [Algebra K A] (hA : IsAffinoidAlgebra K A) :
    let C := _root_.integralClosure A (FractionRing A)
    Module.Finite A C ∧ IsAffinoidAlgebra K C ∧
      ∀ Q : Ideal C, [Q.IsPrime] →
        IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) := by
  have := hA.isNagata
  refine ⟨Ring.IsN1.finite_integralClosure_fractionRing, hA.integralClosure_fractionRing,
    fun Q _ ↦ ?_⟩
  have := hA.isNoetherianRing
  have := IsFractionRing.isArtinianRing_of_isReduced A (FractionRing A)
  have := IsLocalization.isReduced (nonZeroDivisors A) (FractionRing A)
  have : IsIntegrallyClosedIn (_root_.integralClosure A (FractionRing A)) (FractionRing A) :=
    IsIntegrallyClosedIn.of_isIntegralClosure (R := A)
  exact ⟨IsIntegrallyClosedIn.isDomain_localization_atPrime (FractionRing A) Q,
    IsIntegrallyClosedIn.isIntegrallyClosed_localization_atPrime (FractionRing A) Q⟩

end Examples

end TauCeti.IsAffinoidAlgebra

/-! ### Further results -/

public section

namespace TauCeti

open _root_.MvPowerSeries

section NormedField

variable {K A : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A]

namespace IsAffinoidAlgebra

/-- Every reduced affinoid algebra over a complete nonarchimedean field is an N-1 ring. -/
theorem isN1 [IsReduced A] (hA : IsAffinoidAlgebra K A) : Ring.IsN1 A :=
  let := hA.isNagata
  inferInstance

/-- For an affinoid algebra {lean}`A` over a complete nonarchimedean field and a reduced
{lean}`A`-algebra {lean}`B` essentially of finite type, the integral closure of {lean}`A` in
{lean}`B` is a finite {lean}`A`-module. -/
theorem finite_integralClosure (hA : IsAffinoidAlgebra K A) (B : Type*) [CommRing B] [IsReduced B]
    [Algebra A B] [Algebra.EssFiniteType A B] : Module.Finite A (_root_.integralClosure A B) :=
  let := hA.isNagata
  Ring.IsNagata.finite_integralClosure B

/-- Abstract integral-closure form of {name}`IsAffinoidAlgebra.finite_integralClosure`. -/
theorem finite_of_isIntegralClosure (hA : IsAffinoidAlgebra K A) (B C : Type*) [CommRing B]
    [IsReduced B] [Algebra A B] [Algebra.EssFiniteType A B] [CommRing C] [Algebra A C]
    [Algebra C B] [IsScalarTower A C B] [IsIntegralClosure C A B] : Module.Finite A C :=
  let := hA.isNagata
  Ring.IsNagata.finite_of_isIntegralClosure B C

/-- For a reduced affinoid algebra {lean}`A` over a complete nonarchimedean field, the integral
closure of {lean}`A` in any localization {lean}`S` of {lean}`A` — in particular in its total ring of
fractions {lean}`Localization (nonZeroDivisors A)` — is a finite {lean}`A`-module
(Bosch–Güntzer–Remmert, _Non-Archimedean Analysis_, §6.1.2, Corollary 2). -/
theorem finite_integralClosure_of_isLocalization [IsReduced A] (hA : IsAffinoidAlgebra K A)
    (M : Submonoid A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization M S] :
    Module.Finite A (_root_.integralClosure A S) :=
  let := hA.isNagata
  Ring.IsNagata.finite_integralClosure_of_isLocalization M S

/-- The zero quotient `K ⧸ ⊤` is an affinoid algebra (with no Noether normalization injection from
a Tate algebra) and is Nagata. -/
example : IsAffinoidAlgebra K (K ⧸ (⊤ : Ideal K)) ∧ Ring.IsNagata (K ⧸ (⊤ : Ideal K)) :=
  let h0 := (isAffinoidAlgebra_self (K := K)).quotient (⊤ : Ideal K)
  ⟨h0, h0.isNagata⟩

end IsAffinoidAlgebra

end NormedField

section NontriviallyNormedField

namespace IsAffinoidAlgebra

variable {K A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A]

/-- *Normalization of a reduced affinoid algebra is affinoid* (Bosch–Güntzer–Remmert,
_Non-Archimedean Analysis_, §6.1.2, Corollary 2). Over a nontrivially normed complete nonarchimedean
field {lean}`K`, the integral closure of any reduced affinoid {lean}`K`-algebra {lean}`A` in any
localization {lean}`S` of {lean}`A` (for instance in its total ring of fractions
{lean}`Localization (nonZeroDivisors A)`) is an affinoid {lean}`K`-algebra. -/
theorem integralClosure_of_isLocalization [IsReduced A] (hA : IsAffinoidAlgebra K A)
    (M : Submonoid A) (S : Type*) [CommRing S] [Algebra K S] [Algebra A S]
    [IsScalarTower K A S] [IsLocalization M S] :
    IsAffinoidAlgebra K (_root_.integralClosure A S) :=
  have := hA.finite_integralClosure_of_isLocalization M S
  hA.of_finite

/-- The normalization of any reduced affinoid `K`-algebra `A` in its total ring of fractions
`Localization (nonZeroDivisors A)` is both finite over `A` and an affinoid `K`-algebra. -/
example [IsReduced A] (hA : IsAffinoidAlgebra K A) :
    Module.Finite A (_root_.integralClosure A (Localization (nonZeroDivisors A))) ∧
      IsAffinoidAlgebra K (_root_.integralClosure A (Localization (nonZeroDivisors A))) :=
  ⟨hA.finite_integralClosure_of_isLocalization (nonZeroDivisors A) _,
    hA.integralClosure_of_isLocalization (nonZeroDivisors A) _⟩

end IsAffinoidAlgebra

end NontriviallyNormedField

end TauCeti
