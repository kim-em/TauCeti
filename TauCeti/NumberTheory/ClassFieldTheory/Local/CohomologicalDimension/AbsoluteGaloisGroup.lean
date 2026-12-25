/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Kummer.CoeffProP
public import TauCeti.NumberTheory.ClassFieldTheory.Local.CohomologicalDimension.RootsOfUnity
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.TrivialFp
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence
import scripts.DocRoles

set_option doc.verso true

/-!
# The cohomological dimension of the absolute Galois group of a local field

For a nonarchimedean local field $`K` and a prime $`\mathcal{l}` invertible in $`K`, this file
proves

$$`cd_{\mathcal{l}} G_K = 2`

({forward (full := TauCeti.ClassFieldTheory.cohomologicalDimensionAt_absoluteGaloisGroup_eq_two_of_isUnit)}`cohomologicalDimensionAt_absoluteGaloisGroup_eq_two_of_isUnit`),
and in particular $`cd_{\mathcal{l}} G_K = 2` for every prime $`\mathcal{l}` when $`K` has
characteristic zero, that is when $`K` is a finite extension of some $`\mathbb{Q}_p`
({forward (full := TauCeti.ClassFieldTheory.cohomologicalDimensionAt_absoluteGaloisGroup_eq_two)}`cohomologicalDimensionAt_absoluteGaloisGroup_eq_two`).

* *$`cd_{\mathcal{l}} G_K \le 2`.* By the Sylow equality
  {name}`TauCeti.IsProPSylow.cohomologicalDimensionAt_eq`, it suffices to bound a Sylow
  pro-$`\mathcal{l}` subgroup $`P` of $`G_K`, and by the pro-$`\mathcal{l}` test
  {name}`TauCeti.IsProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp` it suffices that
  $`H^3(P, \mathbb{Z}/\mathcal{l}) = 0`. The group $`P` acts trivially on $`\mu_{\mathcal{l}}`: its
  image under the cyclotomic character $`G_K \to (\mathbb{Z}/\mathcal{l})^x` is an
  $`\mathcal{l}`-group in a group of order $`\mathcal{l} - 1`
  ({name}`TauCeti.smul_kummerCoeff_eq_self_of_isProP`). So $`\mu_{\mathcal{l}}` is a trivial
  $`P`-module of order $`\mathcal{l}`, and
  $`H^3(P, \mathbb{Z}/\mathcal{l}) \cong H^3(P, \mu_{\mathcal{l}})`, which vanishes because $`P` is
  closed ({name}`TauCeti.ClassFieldTheory.subsingleton_h3_kummerCoeff_of_isClosed`).
* *$`cd_{\mathcal{l}} G_K \ge 2`.* The group
  $`H^2(G_K, \mu_{\mathcal{l}}) \cong \mathbb{Z}/\mathcal{l}` is nonzero
  ({name}`TauCeti.ClassFieldTheory.nontrivial_h2_kummerCoeff`), and $`\mu_{\mathcal{l}}` is
  $`\mathcal{l}`-primary.

Both bounds are proved on Tau Ceti's $`\operatorname{Gal}(K^s/K)` and read on Mathlib's
{name}`Field.absoluteGaloisGroup` of $`K` through {name}`TauCeti.absoluteGaloisGroupRestrictEquiv`
and {name}`TauCeti.cohomologicalDimensionAt_congr`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.cohomologicalDimensionAt_absoluteGaloisGroup_le_two`,
  {forward}`TauCeti.ClassFieldTheory.two_le_cohomologicalDimensionAt_absoluteGaloisGroup`: the two
  bounds on $`\operatorname{Gal}(K^s/K)`.
* {forward}`TauCeti.ClassFieldTheory.cohomologicalDimensionAt_absoluteGaloisGroup_eq_two_of_isUnit`:
  $`cd_{\mathcal{l}} G_K = 2` for $`\mathcal{l}` invertible in $`K`.
* {forward}`TauCeti.ClassFieldTheory.cohomologicalDimensionAt_absoluteGaloisGroup_eq_two`:
  *$`cd_{\mathcal{l}} G_K = 2`* for a local field $`K` of characteristic zero and every prime
  $`\mathcal{l}`.

## References

* J.-P. Serre, _Galois Cohomology_, Ch. II, §5.3, Prop. 12.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (7.1.8)(i).
-/

public section

namespace TauCeti.ClassFieldTheory

open ContCohomology

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {ℓ : ℕ} [Fact ℓ.Prime]

/-- *$`cd_{\mathcal{l}} \operatorname{Gal}(K^s/K) \le 2`* for a prime {lean}`ℓ` invertible in
{lean}`K`: a Sylow pro-{lean}`ℓ` subgroup $`P` fixes $`\mu_{\mathcal{l}}`, so
$`H^3(P, \mathbb{Z}/\mathcal{l}) \cong H^3(P, \mu_{\mathcal{l}}) = 0`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_two (hℓ : IsUnit (ℓ : K)) :
    cohomologicalDimensionAt.{0} ℓ (AbsoluteGaloisGroup K) ≤ 2 := by
  obtain ⟨P, hP⟩ := exists_isProPSylow ℓ (AbsoluteGaloisGroup K)
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
  rw [hP.cohomologicalDimensionAt_eq]
  refine (hP.isProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 2).2 ?_
  refine (subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq
    (KummerCoeff K ℓ) (natCard_kummerCoeff hℓ)
    (smul_kummerCoeff_eq_self_of_isProP hℓ hP.isProP) 3).1 ?_
  exact subsingleton_h3_kummerCoeff_of_isClosed hℓ P hP.isClosed

/-- *$`cd_{\mathcal{l}} \operatorname{Gal}(K^s/K) \ge 2`* for a prime {lean}`ℓ` invertible in
{lean}`K`: $`H^2(G_K, \mu_{\mathcal{l}}) \cong \mathbb{Z}/\mathcal{l}` is nonzero. -/
theorem two_le_cohomologicalDimensionAt_absoluteGaloisGroup (hℓ : IsUnit (ℓ : K)) :
    2 ≤ cohomologicalDimensionAt.{0} ℓ (AbsoluteGaloisGroup K) := by
  by_contra h
  have h1 : cohomologicalDimensionAt.{0} ℓ (AbsoluteGaloisGroup K) ≤ (1 : ℕ) :=
    Order.le_of_lt_add_one (lt_of_not_ge h)
  have hM : IsAddPGroup ℓ (KummerCoeff K ℓ) :=
    IsAddPGroup.of_card (n := 1) (by rw [pow_one, natCard_kummerCoeff hℓ])
  have := (cohomologicalDimensionLE_iff.1 ((cohomologicalDimensionAt_le_iff ℓ _ 1).1 h1))
    (KummerCoeff K ℓ) hM 2 one_lt_two
  have := nontrivial_h2_kummerCoeff hℓ (Fact.out : ℓ.Prime).one_lt
  exact not_subsingleton _ ‹Subsingleton _›

/-- *$`cd_{\mathcal{l}} G_K = 2`* for a nonarchimedean local field {lean}`K` and a prime {lean}`ℓ`
invertible in {lean}`K`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_eq_two_of_isUnit (hℓ : IsUnit (ℓ : K)) :
    cohomologicalDimensionAt.{0} ℓ (Field.absoluteGaloisGroup K) = 2 := by
  rw [cohomologicalDimensionAt_congr (absoluteGaloisGroupRestrictEquiv K)]
  exact (cohomologicalDimensionAt_absoluteGaloisGroup_le_two hℓ).antisymm
    (two_le_cohomologicalDimensionAt_absoluteGaloisGroup hℓ)

/-- *$`cd_{\mathcal{l}} G_K = 2`* for every prime {lean}`ℓ` and every nonarchimedean local field
{lean}`K` of characteristic zero, that is every finite extension of some $`\mathbb{Q}_p` (NSW
(7.1.8)(i); Serre, _Galois Cohomology_, II §5.3): every prime is invertible in {lean}`K`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_eq_two [CharZero K] (ℓ : ℕ) [Fact ℓ.Prime] :
    cohomologicalDimensionAt.{0} ℓ (Field.absoluteGaloisGroup K) = 2 :=
  cohomologicalDimensionAt_absoluteGaloisGroup_eq_two_of_isUnit
    (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero).isUnit

end TauCeti.ClassFieldTheory
