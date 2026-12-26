/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import TauCeti.Algebra.GroupWithZero.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Localizations of products of rings

Each factor $`B_i` of a product $`\Pi j, B j` of commutative rings is the localization of the
product away from the idempotent {name}`Pi.single` $`i` $`1`, for the algebra structure given by the
projection ({forward}`Pi.isLocalization_away_single`). These idempotents generate the unit ideal
({name}`Ideal.span_single_eq_top`); indexing the factors by them ({forward}`Pi.singleIndex`) gives
the input of the local-to-global principles over a principal-localization cover, such as
{name (scope := "Mathlib.RingTheory.Flat.Localization")}`Module.flat_of_isLocalized_span`: the
factor $`B(\operatorname{singleIndex}(g))` is the localization of the product away from $`g`, so its
base change of a module $`X` is the localization of $`X` away from $`g` by Mathlib's instance
{name (scope := "Mathlib.RingTheory.Localization.BaseChange")}`IsLocalization.tensorProduct_isLocalizedModule`.

Let $`\{V_i\}` be a family of integral domains and $`L` a localization of the product $`\Pi i, V i`
at a submonoid $`M` of non-zero-divisors. Each coordinate projection (a ring homomorphism from
$`\Pi i, V i` to $`V(i)`) sends elements of $`M` to nonzero elements of $`V(i)` and therefore
induces a ring homomorphism from $`L` to $`\operatorname{FractionRing}(V(i))` compatible with
{name}`algebraMap`. Together these homomorphisms are jointly injective.

## Main results

* {forward}`Pi.isLocalization_away_single`: a factor of a product is a principal localization of it.
* {forward}`Pi.isLocalization_away_singleIndex`: the same, indexed by the idempotents
  {name}`Pi.single` $`i` $`1`.
* {forward}`IsLocalization.exists_jointly_injective_fractionRing`: a localization $`L` of
  $`\Pi i, V i` at a submonoid of non-zero-divisors admits a jointly injective family of ring
  homomorphisms from $`L` to $`\operatorname{FractionRing}(V(i))` compatible with
  {name}`algebraMap`.

## Provenance

Adapted from [grh-lean](https://github.com/lsernau/grh-lean) (at commit
[647eeedb4f0aad9f7b0068b7d46818b5e505f4fe][grh-commit], Apache 2.0, Copyright 2026 Anthropic,
PBC), file
[src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean)
(the source's theorem on bijectivity of generic points).

[grh-commit]: https://github.com/lsernau/grh-lean/commit/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe
-/

public section

/-- *A factor of a product is a localization of the product.* For the algebra structure given by the
projection, the factor $`B_i` of {lean}`Π j, B j` is the localization of {lean}`Π j, B j` away from
the idempotent {name}`Pi.single` $`i` $`1`.

The proof is extracted from the inline proofs in Mathlib's
{name (scope := "Mathlib.RingTheory.Finiteness.FinitePresentationLocal")}`Algebra.FinitePresentation.pi`
({module -checked}`Mathlib.RingTheory.Finiteness.FinitePresentationLocal`) and
{name (scope := "Mathlib.RingTheory.LocalIso")}`Algebra.IsLocalIso.pi_of_finite`
({module -checked}`Mathlib.RingTheory.LocalIso`). -/
theorem Pi.isLocalization_away_single {ι : Type*} [DecidableEq ι] {B : ι → Type*}
    [∀ i, CommRing (B i)] (i : ι) :
    letI : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
    IsLocalization.Away (Pi.single i 1 : ∀ j, B j) (B i) :=
  letI : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  IsLocalization.away_of_isIdempotentElem (by simp [IsIdempotentElem, ← Pi.single_mul_left])
    (RingHom.ker_evalRingHom _ _) (Pi.evalRingHom B i).surjective

namespace Pi

variable {ι : Type*} [DecidableEq ι] {B : ι → Type*} [∀ i, CommRing (B i)]

/-- An index $`i` with $`\operatorname{single}(i, 1) = g`, for {lean}`g` in the set of idempotents
{name}`Pi.single` $`i` $`1` of {lean}`Π j, B j`, which generate its unit ideal
({name}`Ideal.span_single_eq_top`). -/
noncomputable def singleIndex (g : Set.range fun i : ι ↦ (Pi.single i 1 : ∀ j, B j)) : ι :=
  g.property.choose

/-- The defining property of {name}`singleIndex`: the idempotent at index {lean}`singleIndex g` is
{lean}`g`. -/
@[simp]
theorem single_singleIndex (g : Set.range fun i : ι ↦ (Pi.single i 1 : ∀ j, B j)) :
    (Pi.single (singleIndex g) 1 : ∀ j, B j) = g.val :=
  g.property.choose_spec

/-- The factor {lean}`B (singleIndex g)` is the localization of {lean}`Π j, B j` away from
{lean}`g`. -/
theorem isLocalization_away_singleIndex
    (g : Set.range fun i : ι ↦ (Pi.single i 1 : ∀ j, B j)) :
    letI (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
    IsLocalization.Away g.val (B (singleIndex g)) :=
  letI (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  single_singleIndex g ▸ Pi.isLocalization_away_single _

end Pi

namespace IsLocalization

/-- For domains $`\{V_i\}` and a localization {lean}`L` of {lean}`Π i, V i` at a submonoid {lean}`M`
of non-zero-divisors, the coordinate projections induce a jointly injective family from $`L` to
$`\operatorname{FractionRing}(V(i))`. -/
theorem exists_jointly_injective_fractionRing {ι : Type*} {V : ι → Type*} [∀ i, CommRing (V i)]
    [∀ i, IsDomain (V i)] (M : Submonoid (∀ i, V i)) (hM : M ≤ nonZeroDivisors (∀ i, V i))
    (L : Type*) [CommRing L] [Algebra (∀ i, V i) L] [IsLocalization M L] :
    ∃ φ : ∀ i, L →+* FractionRing (V i),
      (∀ i r, φ i (algebraMap (∀ k, V k) L r) = algebraMap (V i) (FractionRing (V i)) (r i)) ∧
      (∀ t : L, (∀ i, φ i t = 0) → t = 0) := by
  have hunit (i : ι) (m : M) :
      IsUnit (((algebraMap (V i) (FractionRing (V i))).comp (Pi.evalRingHom V i)) m.val) :=
    IsUnit.mk0 _ <| (map_ne_zero_iff _ (IsFractionRing.injective (V i) _)).mpr <|
      nonZeroDivisors.ne_zero (Pi.mem_nonZeroDivisors_iff.mp (hM m.property) i)
  refine ⟨fun i ↦ IsLocalization.lift (M := M) (hunit i),
    fun i r ↦ IsLocalization.lift_eq (hunit i) r, fun t ht ↦ ?_⟩
  obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj M t
  have hr : r = 0 := funext fun i ↦ by
    have hspec := congrArg (IsLocalization.lift (M := M) (hunit i)) hrm
    rw [map_mul, ht i, zero_mul] at hspec
    exact (injective_iff_map_eq_zero _).mp (IsFractionRing.injective (V i) _) _
      ((IsLocalization.lift_eq (hunit i) r).symm.trans hspec.symm)
  rw [hr, map_zero] at hrm
  exact (IsLocalization.map_units L m).mul_left_eq_zero.mp hrm

end IsLocalization
