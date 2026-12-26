/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Index.NSmul
public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic
public import TauCeti.RingTheory.RootsOfUnity.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The order of the Selmer group

Let $`R` be a Dedekind domain with fraction field $`K`, let $`S` be a set of height-one primes of
$`R` and let $`n \ne 0`. The fundamental exact sequence
```
1 → 𝒪_S(K)ˣ / (𝒪_S(K)ˣ)ⁿ → K⟮S, n⟯ → Cl_S(R)[n] → 1
```
of {module}`TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic` computes the order of the
Selmer group:

$`\#K\langle S, n\rangle = (\mathcal{O}_S(K)^\times : (\mathcal{O}_S(K)^\times)^n) \cdot \#\operatorname{Cl}_S(R)[n]`.

For $`S = \emptyset` the $`S`-integers are $`R` itself, so
$`\#K\langle \emptyset, n\rangle = (R^\times : (R^\times)^n) \cdot \#\operatorname{Cl}(R)[n]`. When
$`n = 2`, $`2 \ne 0` in $`R` and $`R^x` is finitely generated of rank $`r`, the torsion of $`R^x`
contributes exactly the two square roots of unity $`\pm1`, so $`(R^x : (R^x)^2) = 2^{r + 1}` and

$`\#K\langle \emptyset, 2\rangle = 2^{r + 1} \cdot \#\operatorname{Cl}(R)[2]`.

This is the count through which the $`2`-Selmer group of an elliptic curve is bounded by the unit
ranks and class groups of the field factors of its étale algebra.

The identities hold with {name}`Nat.card` and {name}`Subgroup.index` as stated, with no finiteness
hypothesis: when the class group torsion or the index is infinite, both sides are $`0`.

## Main results

* {forward}`IsDedekindDomain.selmerGroup.card_eq`:
  $`\#K\langle S, n\rangle = (\mathcal{O}_S(K)^\times : (\mathcal{O}_S(K)^\times)^n) \cdot \#\operatorname{Cl}_S(R)[n]`.
* {forward}`IsDedekindDomain.selmerGroup.card_empty_eq`:
  $`\#K\langle \emptyset, n\rangle = (R^\times : (R^\times)^n) \cdot \#\operatorname{Cl}(R)[n]`.
* {forward}`IsDedekindDomain.selmerGroup.card_empty_two_eq`:
  $`\#K\langle \emptyset, 2\rangle = 2^{r + 1} \cdot \#\operatorname{Cl}(R)[2]`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], Proposition VIII.1.6,
  where $`K(S, m)` is shown to be finite through the same exact sequence.

## Provenance

The count of $`K\langle \emptyset, 2\rangle` follows the bound on the order of the unramified Selmer
group and the count [Units.card\_modPow\_two][SelmerGroup-402] of Michael Stoll's EllipticCurves
project ([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves], Apache-2.0, revision
[3bfe124][EllipticCurves-3bfe124]), [EllipticCurves/Mathlib/SelmerGroup.lean][SelmerGroup]. There
the class group is assumed trivial and only an upper bound is proved; here the order is computed
exactly from the fundamental exact sequence, for every class group.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[EllipticCurves-3bfe124]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/3bfe12446d7b2f5ac5c4ca138c932620fe24331c
[SelmerGroup]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/3bfe12446d7b2f5ac5c4ca138c932620fe24331c/EllipticCurves/Mathlib/SelmerGroup.lean
[SelmerGroup-402]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/3bfe12446d7b2f5ac5c4ca138c932620fe24331c/EllipticCurves/Mathlib/SelmerGroup.lean#L402
-/

public section

open Module

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

namespace selmerGroup

/-- *The order of the Selmer group.* For $`n \ne 0`,
$`\#K\langle S, n\rangle = (\mathcal{O}_S(K)^\times : (\mathcal{O}_S(K)^\times)^n) \cdot \#\operatorname{Cl}_S(R)[n]`:
the fundamental exact sequence identifies the kernel of {name}`toClassGroup` with the
{lean}`S`-units modulo {lean}`n`-th powers and its image with the {lean}`n`-torsion of the
{lean}`S`-class group. -/
theorem card_eq (S : Set (HeightOneSpectrum R)) (n : ℕ) [NeZero n] :
    Nat.card (selmerGroup (K := K) (S := S) (n := n)) =
      (powMonoidHom n : S.unit K →* S.unit K).range.index *
        Nat.card (powMonoidHom n : ClassGroup (S.integer K) →* ClassGroup (S.integer K)).ker := by
  rw [← Subgroup.card_ker_mul_card_range (toClassGroup K S n), ker_toClassGroup, range_toClassGroup,
    ← range_fromSUnitLift, Subgroup.index_eq_card]
  congr 1
  exact (Nat.card_congr (MonoidHom.ofInjective (fromSUnitLift_injective K S n)).toEquiv).symm

/-- *The order of the unramified Selmer group.* For $`n \ne 0`,
$`\#K\langle \emptyset, n\rangle = (R^\times : (R^\times)^n) \cdot \#\operatorname{Cl}(R)[n]`. This
is {name}`card_eq` for $`S = \emptyset`, whose $`S`-integers are {lean}`R`. -/
theorem card_empty_eq (n : ℕ) [NeZero n] :
    Nat.card (selmerGroup (R := R) (K := K) (S := ∅) (n := n)) =
      (powMonoidHom n : Rˣ →* Rˣ).range.index *
        Nat.card (powMonoidHom n : ClassGroup R →* ClassGroup R).ker := by
  set S : Set (HeightOneSpectrum R) := ∅
  -- the class group of the `∅`-integers is that of `R`, divided by the trivial subgroup
  let e : ClassGroup (S.integer K) ≃* ClassGroup R :=
    (integerClassGroupEquiv K S).trans <|
      (QuotientGroup.quotientMulEquivOfEq (by simp [S])).trans QuotientGroup.quotientBot
  have hker : (powMonoidHom n : ClassGroup (S.integer K) →* _).ker.map e.toMonoidHom =
      (powMonoidHom n).ker := by
    ext c
    rw [Subgroup.mem_map_equiv, MonoidHom.mem_ker, MonoidHom.mem_ker, powMonoidHom_apply,
      powMonoidHom_apply, ← map_pow, MulEquiv.map_eq_one_iff]
  rw [card_eq K S n, ← Subgroup.index_map_equiv _ (Set.unitEmptyEquivUnits K),
    MulEquiv.map_range_powMonoidHom, ← hker]
  exact congrArg _ (Nat.card_congr (Subgroup.equivMapOfInjective _ _ e.injective).toEquiv)

/-- *The unramified $`2`-Selmer group.* If $`2 \ne 0` in {lean}`R` and $`R^x` is finitely generated
of rank $`r`, then $`\#K\langle \emptyset, 2\rangle = 2^{r + 1} \cdot \#\operatorname{Cl}(R)[2]`. In
particular it has order $`2^{r + 1}` when the class number of {lean}`R` is odd. -/
theorem card_empty_two_eq [Group.FG Rˣ] (h2 : (2 : R) ≠ 0) :
    Nat.card (selmerGroup (R := R) (K := K) (S := ∅) (n := 2)) =
      2 ^ (finrank ℤ (Additive Rˣ) + 1) *
        Nat.card (powMonoidHom 2 : ClassGroup R →* ClassGroup R).ker := by
  -- `(Rˣ : (Rˣ)²) = 2 ^ r · #μ₂(R)`, and `μ₂(R) = {±1}` has two elements
  rw [card_empty_eq K 2, Subgroup.index_range_powMonoidHom_of_fg Rˣ _,
    ← rootsOfUnity_eq_ker, TauCeti.card_rootsOfUnity_two_eq_two_iff.2 h2, pow_succ]

end selmerGroup

end IsDedekindDomain

end
