/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.NumberTheory.NumberField.FixedField
public import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Ramification and residue degrees below a fixed field

Let $`H` be a subgroup of $`\operatorname{Gal}(L/K)`, let $`E = L^H`, and let $`Q` be a nonzero
prime of $`\mathcal{O} L` over $`\mathcal{O} K`. The product of the ramification index and residue
degree of $`Q \cap \mathcal{O} E` over $`\mathcal{O} K` is the relative index

$`[D(Q) : D(Q) \cap H]`.

Equivalently, multiplying that product by the order of $`D(Q) \cap H` gives the corresponding
product for $`Q` over $`\mathcal{O} K`. The proof combines multiplicativity of ramification indices
and residue degrees in the tower $`K \subseteq E \subseteq L` with the identification of the
decomposition group over $`E` with $`D(Q) \cap H`. Applied to a translate $`\sigma \cdot Q`, this is
the decomposition-group index formula for the prime of $`E` below that translate.

The ramification index alone is the relative index $`[I(Q) : I(Q) \cap H]` of inertia groups, by the
same argument with the inertia group of $`Q` over $`E` identified with $`I(Q) \cap H`. So the prime
below $`Q` in $`E` has $`e = 1` exactly when $`I(Q) \le H`, and $`e = f = 1` exactly when
$`D(Q) \le H`.

If $`Q` is unramified over $`K`, all ramification indices in the tower are one. The general formula
then specializes to the residue-degree identity previously used in Frobenius arguments. Nothing in
either statement needs $`H` cyclic: the Galois correspondence identifies $`\operatorname{Gal}(L/E)`
with $`H` acting on ideals exactly as it does over $`K`, so the decomposition group of $`Q` over
$`E` corresponds to $`H \sqcap D(Q)` and in particular has as many elements, and multiplicativity of
the two local invariants does the rest.

A Frobenius $`\varphi` at $`Q` generates $`D(Q)`, so the count is {name}`Subgroup.relIndex` — the
index of $`H \sqcap \langle\varphi\rangle` in $`\langle\varphi\rangle` — and the residue degree is
one exactly when $`\varphi \in H`. At $`H = \langle\varphi\rangle` membership is automatic and the
degree is one, which is the hypothesis of
{name (scope := "TauCeti.NumberTheory.NumberField.Frobenius.Tower")}`NumberField.restrictScalars_eq_of_inertiaDeg_eq_one`
and so the step a fixed-field fibre count runs through.

## Main results

* {forward}`Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_mul_card_inf`: the local degree
  below $`L^H`, multiplied by the order of $`D(Q) \cap H`, is the local degree of $`Q` over the
  base.
* {forward}`Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex`: the local degree
  below $`L^H` is $`[D(Q) : D(Q) \cap H]`.
* {forward}`Ideal.inertiaDeg_under_fixedField_eq_one_of_stabilizer_le`: if $`D(Q) \le H`, the
  residue degree below $`L^H` is one.
* {forward}`Ideal.ramificationIdx_under_fixedField_mul_card_inf`: the ramification index below
  $`L^H`, multiplied by the order of $`I(Q) \cap H`, is the ramification index of $`Q` over the
  base.
* {forward}`Ideal.ramificationIdx_under_fixedField_eq_relIndex`: the ramification index below $`L^H`
  is $`[I(Q) : I(Q) \cap H]`.
* {forward}`Ideal.ramificationIdx_under_fixedField_eq_one_iff`: the ramification index below $`L^H`
  is one exactly when $`I(Q) \le H`.
* {forward}`Ideal.isUnramifiedAt_fixedField_iff_inertia_inf_eq_bot`: unramifiedness over $`L^H` is
  equivalent to trivial intersection of inertia with $`H`.
* {forward}`Ideal.inertiaDeg_under_fixedField_mul_card_inf`: the number of elements of
  $`D(Q) \sqcap H` times the residue degree below $`L^H` is the residue degree of $`Q`.
* {forward}`Ideal.inertiaDeg_under_fixedField_eq_relIndex`: that residue degree is
  {name}`Subgroup.relIndex`, the index of $`H \sqcap \langle\varphi\rangle` in
  $`\langle\varphi\rangle`.
* {forward}`Ideal.isLeast_pow_mem_inertiaDeg_under_fixedField`: equivalently, it is the least
  $`n \ge 1` with $`\varphi^n \in H`.
* {forward}`Ideal.inertiaDeg_under_fixedField_eq_one_iff`: it is one exactly when a Frobenius lies
  in $`H`.
* {forward}`Ideal.inertiaDeg_under_fixedField_eq_one_of_isArithFrobAt`: at $`\sigma = \varphi`, it
  is one.

## References

The decomposition-group index formula is Neukirch, _Algebraic Number Theory_, Chapter I, §9, and
Janusz, _Algebraic Number Fields_, Chapter I. The unramified Frobenius specialization also appears
in Sharifi, _Algebraic Number Theory_, Theorem 7.2.2. The corresponding step of the Birkbeck--Brasca
Chebotarev development,
[CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density) (Apache-2.0) at
commit [55a89985d47a3befcf6069aca1da250ff088b5c7][chebotarevdensity-55a8998], is the private
declaration stating that the inertia degree under $`E` is one for a Frobenius in
[CebotarevDensity/FixedFieldDensity.lean][FixedFieldDensity]. There it is one conjunct of a triple
that also records the ramification index and the residue-field count, and it carries
$`\operatorname{ord}(\sigma) = |\operatorname{Gal}(L/E)|` as a hypothesis; that equality is a
consequence of the Galois correspondence and is derived here rather than assumed. Upstream states
only the $`\sigma = \varphi` case; the general residue degree above is not there.

[chebotarevdensity-55a8998]: https://github.com/CBirkbeck/chebotarev-density/tree/55a89985d47a3befcf6069aca1da250ff088b5c7
[FixedFieldDensity]: https://github.com/CBirkbeck/chebotarev-density/blob/55a89985d47a3befcf6069aca1da250ff088b5c7/CebotarevDensity/FixedFieldDensity.lean
-/

public section

open IntermediateField

open scoped NumberField Pointwise

namespace Ideal

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

omit [IsGalois K L] in
/-- *The local-degree product below a fixed field.* For any subgroup {lean}`H` and $`E = L^H`, the
ramification index times the residue degree of $`Q \cap \mathcal{O} E` over {lean}`𝓞 K`, multiplied
by the size of $`D(Q) \cap H`, is the ramification index times the residue degree of {lean}`Q` over
{lean}`𝓞 K`.

This is the division-free form of
{forward}`Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex`. -/
theorem ramificationIdx_mul_inertiaDeg_under_fixedField_mul_card_inf
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (H : Subgroup (L ≃ₐ[K] L)) :
    (Q.under (𝓞 ↥(fixedField H))).ramificationIdx (𝓞 K)
          * (Q.under (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K)
          * Nat.card ((MulAction.stabilizer (L ≃ₐ[K] L) Q ⊓ H : Subgroup (L ≃ₐ[K] L)))
      = Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) := by
  set E := fixedField H
  let _ : IsScalarTower K E L := E.isScalarTower_mid'
  let _ : IsGalois E L := IsGalois.of_fixed_field L H
  have hcard :
      Nat.card ((MulAction.stabilizer (L ≃ₐ[K] L) Q ⊓ H : Subgroup (L ≃ₐ[K] L)))
        = Q.ramificationIdx (𝓞 E) * Q.inertiaDeg (𝓞 E) := by
    rw [← card_stabilizer_fixedField_eq_card_inf Q H,
      Ideal.card_stabilizer_eq (Q.under (𝓞 E)) Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 E)) Q (L ≃ₐ[E] L),
      Ideal.inertiaDegIn_eq_inertiaDeg (Q.under (𝓞 E)) Q (L ≃ₐ[E] L)]
  rw [hcard, Ideal.ramificationIdx_tower (R := 𝓞 K) (Q.under (𝓞 E)) Q,
    Ideal.inertiaDeg_tower (R := 𝓞 K) (Q.under (𝓞 E)) Q]
  ring

/-- *The decomposition-group index formula.* For any subgroup {lean}`H` of
$`\operatorname{Gal}(L/K)`, the ramification index times the residue degree of the prime below
{lean}`Q` in $`L^H` is the index of $`D(Q) \cap H` in the decomposition group $`D(Q)`.

Instantiating this theorem at $`\sigma \cdot Q` gives the usual double-coset formula
$`e(\mathfrak{q}_\sigma/\mathfrak{p})\, f(\mathfrak{q}_\sigma/\mathfrak{p}) = [\sigma D\sigma^{-1} : H \cap \sigma D\sigma^{-1}]`.
-/
theorem ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (H : Subgroup (L ≃ₐ[K] L)) :
    (Q.under (𝓞 ↥(fixedField H))).ramificationIdx (𝓞 K)
        * (Q.under (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K) =
      H.relIndex (MulAction.stabilizer (L ≃ₐ[K] L) Q) := by
  let D := MulAction.stabilizer (L ≃ₐ[K] L) Q
  have hmul := ramificationIdx_mul_inertiaDeg_under_fixedField_mul_card_inf Q H
  have hcardD : Nat.card D = Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) := by
    rw [Ideal.card_stabilizer_eq (Q.under (𝓞 K)) Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 K)) Q (L ≃ₐ[K] L),
      Ideal.inertiaDegIn_eq_inertiaDeg (Q.under (𝓞 K)) Q (L ≃ₐ[K] L)]
  have hidx := Subgroup.relIndex_inf_mul_relIndex ⊥ H D
  simp only [Subgroup.relIndex_bot_left, bot_inf_eq] at hidx
  rw [inf_comm, hcardD, ← hmul, mul_comm] at hidx
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hidx.symm

/-- *Above the decomposition group the residue degree is one.* If {lean}`H` contains the
decomposition group $`D(Q)`, then the prime below {lean}`Q` in $`L^H` has residue degree one over
{lean}`𝓞 K`. -/
theorem inertiaDeg_under_fixedField_eq_one_of_stabilizer_le (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {H : Subgroup (L ≃ₐ[K] L)} (hH : MulAction.stabilizer (L ≃ₐ[K] L) Q ≤ H) :
    (Q.under (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K) = 1 :=
  (mul_eq_one.1 <| (ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex Q H).trans
    (Subgroup.relIndex_eq_one.2 hH)).2

omit [IsGalois K L] in
/-- *The ramification index below a fixed field.* For any subgroup {lean}`H` and $`E = L^H`, the
ramification index of $`Q \cap \mathcal{O} E` over {lean}`𝓞 K`, multiplied by the size of
$`I(Q) \cap H`, is the ramification index of {lean}`Q` over {lean}`𝓞 K`.

This is the division-free form of {forward}`Ideal.ramificationIdx_under_fixedField_eq_relIndex`. -/
theorem ramificationIdx_under_fixedField_mul_card_inf
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (H : Subgroup (L ≃ₐ[K] L)) :
    (Q.under (𝓞 ↥(fixedField H))).ramificationIdx (𝓞 K)
          * Nat.card ((Q.inertia (L ≃ₐ[K] L) ⊓ H : Subgroup (L ≃ₐ[K] L)))
      = Q.ramificationIdx (𝓞 K) := by
  set E := fixedField H
  let _ : IsScalarTower K E L := E.isScalarTower_mid'
  let _ : IsGalois E L := IsGalois.of_fixed_field L H
  rw [← card_inertia_fixedField_eq_card_inf Q H,
    Ideal.card_inertia_eq_ramificationIdx (𝓞 E) (L ≃ₐ[E] L) Q,
    Ideal.ramificationIdx_tower (R := 𝓞 K) (Q.under (𝓞 E)) Q]

/-- *The inertia-group index formula.* For any subgroup {lean}`H` of $`\operatorname{Gal}(L/K)`, the
ramification index of the prime below {lean}`Q` in $`L^H` is the index of $`I(Q) \cap H` in the
inertia group $`I(Q)`.

In particular that prime is unramified over {lean}`𝓞 K` exactly when $`I(Q) \le H`, by
{name}`Subgroup.relIndex_eq_one`. -/
theorem ramificationIdx_under_fixedField_eq_relIndex
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (H : Subgroup (L ≃ₐ[K] L)) :
    (Q.under (𝓞 ↥(fixedField H))).ramificationIdx (𝓞 K) =
      H.relIndex (Q.inertia (L ≃ₐ[K] L)) := by
  have hidx := Subgroup.relIndex_inf_mul_relIndex ⊥ H (Q.inertia (L ≃ₐ[K] L))
  simp only [Subgroup.relIndex_bot_left, bot_inf_eq] at hidx
  rw [inf_comm, Ideal.card_inertia_eq_ramificationIdx (𝓞 K) (L ≃ₐ[K] L) Q,
    ← ramificationIdx_under_fixedField_mul_card_inf Q H, mul_comm] at hidx
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hidx.symm

/-- *Unramified below a fixed field.* The prime below {lean}`Q` in $`L^H` has ramification index
one over {lean}`𝓞 K` exactly when {lean}`H` contains the inertia group $`I(Q)`. -/
theorem ramificationIdx_under_fixedField_eq_one_iff (Q : Ideal (𝓞 L)) [Q.IsPrime]
    (H : Subgroup (L ≃ₐ[K] L)) :
    (Q.under (𝓞 ↥(fixedField H))).ramificationIdx (𝓞 K) = 1 ↔ Q.inertia (L ≃ₐ[K] L) ≤ H := by
  rw [ramificationIdx_under_fixedField_eq_relIndex, Subgroup.relIndex_eq_one]

omit [IsGalois K L] in
/-- A prime of {lean}`L` is unramified over $`L^H` exactly when its inertia group over {lean}`K`
has trivial intersection with {lean}`H`. -/
theorem isUnramifiedAt_fixedField_iff_inertia_inf_eq_bot
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (H : Subgroup (L ≃ₐ[K] L)) :
    Algebra.IsUnramifiedAt (𝓞 ↥(fixedField H)) Q ↔
      Q.inertia (L ≃ₐ[K] L) ⊓ H = ⊥ := by
  let E := fixedField H
  let _ : IsScalarTower K E L := E.isScalarTower_mid'
  let _ : IsGalois E L := IsGalois.of_fixed_field L H
  rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := E) Q,
    ← Subgroup.card_eq_one, card_inertia_fixedField_eq_card_inf Q H,
    Subgroup.card_eq_one]

omit [IsGalois K L] in
/-- *The residue degree below a fixed field.* For any subgroup {lean}`H` and $`E = L^H`, the residue
degree of $`Q \cap \mathcal{O} E` over {lean}`𝓞 K` times the size of the intersection of {lean}`H`
with the decomposition group is the residue degree of {lean}`Q` itself. Stated as a product, so no
natural-number division is truncated. -/
theorem inertiaDeg_under_fixedField_mul_card_inf (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (H : Subgroup (L ≃ₐ[K] L)) :
    (Q.under (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K)
        * Nat.card ((MulAction.stabilizer (L ≃ₐ[K] L) Q ⊓ H : Subgroup (L ≃ₐ[K] L)))
      = Q.inertiaDeg (𝓞 K) := by
  let E := fixedField H
  have : IsScalarTower K ↥E L := E.isScalarTower_mid'
  have : IsGalois ↥E L := IsGalois.of_fixed_field L H
  have : Algebra.IsUnramifiedAt (𝓞 ↥E) Q := Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 K) Q
  have htower : Q.inertiaDeg (𝓞 K)
      = (Q.under (𝓞 ↥E)).inertiaDeg (𝓞 K) * Q.inertiaDeg (𝓞 ↥E) :=
    inertiaDeg_tower (Q.under (𝓞 ↥E)) Q
  rw [htower, ← card_stabilizer_eq_inertiaDeg_of_isUnramifiedAt Q,
    card_stabilizer_fixedField_eq_card_inf Q H]

/-- *The residue degree is a relative index.* For any subgroup {lean}`H` and {lean}`φ` a Frobenius
at an unramified {lean}`Q`, the residue degree below $`L^H` is {name}`Subgroup.relIndex`, Mathlib's
name for the index of $`H \sqcap \langle\varphi\rangle` in $`\langle\varphi\rangle`. -/
theorem inertiaDeg_under_fixedField_eq_relIndex (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (H : Subgroup (L ≃ₐ[K] L)) {φ : L ≃ₐ[K] L}
    (hφ : IsArithFrobAt (𝓞 K) φ Q) :
    (Q.under (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K) = H.relIndex (Subgroup.zpowers φ) := by
  have hmul := inertiaDeg_under_fixedField_mul_card_inf Q H
  rw [← zpowers_eq_stabilizer_of_isArithFrobAt Q hφ,
    ← orderOf_eq_inertiaDeg_of_isArithFrobAt Q hφ] at hmul
  have hidx := Subgroup.relIndex_inf_mul_relIndex ⊥ H (Subgroup.zpowers φ)
  simp only [Subgroup.relIndex_bot_left, bot_inf_eq] at hidx
  rw [inf_comm, Nat.card_zpowers φ, ← hmul, mul_comm] at hidx
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hidx.symm

/-- The residue degree below the fixed field of a power of a Frobenius is its exponent's
greatest common divisor with the Frobenius order. -/
theorem inertiaDeg_under_fixedField_zpowers_pow_eq_gcd (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] {φ : L ≃ₐ[K] L} (hφ : IsArithFrobAt (𝓞 K) φ Q) (k : ℕ) :
    (Q.under (𝓞 ↥(fixedField (Subgroup.zpowers (φ ^ k))))).inertiaDeg (𝓞 K) =
      Nat.gcd k (orderOf φ) := by
  rw [inertiaDeg_under_fixedField_eq_relIndex Q _ hφ,
    ← zpow_natCast, Subgroup.relIndex_zpowers_zpow]
  simp

/-- *The residue degree is the least exponent landing in {lean}`H`.* For {lean}`φ` a Frobenius at an
unramified {lean}`Q`, the residue degree below $`L^H` is the smallest $`n \ge 1` with
$`\varphi^n \in H`.

This is the characterization the fixed-field fibre count uses: it turns the residue degree into a
condition on powers of the Frobenius, with no index or relative index left to unfold. -/
theorem isLeast_pow_mem_inertiaDeg_under_fixedField (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (H : Subgroup (L ≃ₐ[K] L)) {φ : L ≃ₐ[K] L}
    (hφ : IsArithFrobAt (𝓞 K) φ Q) :
    IsLeast {n : ℕ | 0 < n ∧ φ ^ n ∈ H}
      ((Q.under (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K)) := by
  have : H.IsFiniteRelIndex (Subgroup.zpowers φ) := ⟨Subgroup.index_ne_zero_of_finite⟩
  rw [inertiaDeg_under_fixedField_eq_relIndex Q H hφ]
  exact Subgroup.isLeast_pow_mem_relIndex_zpowers φ H

/-- *Residue degree one is membership.*  The prime below {lean}`Q` in $`L^H` has residue degree one
over {lean}`𝓞 K` exactly when a Frobenius at {lean}`Q` lies in {lean}`H`. -/
-- Deliberately not `@[simp]`: `φ` occurs only in the hypothesis `hφ`, never in the left-hand
-- side, so `simp` cannot infer it and the rule would never fire. The simp-NF linter rejects
-- the attribute.
theorem inertiaDeg_under_fixedField_eq_one_iff (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (H : Subgroup (L ≃ₐ[K] L)) {φ : L ≃ₐ[K] L}
    (hφ : IsArithFrobAt (𝓞 K) φ Q) :
    (Q.under (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K) = 1 ↔ φ ∈ H := by
  rw [inertiaDeg_under_fixedField_eq_relIndex Q H hφ, Subgroup.relIndex_eq_one,
    Subgroup.zpowers_le]

/-- *The prime below {lean}`Q` in the fixed field of a Frobenius at {lean}`Q` has degree one.* The
case $`H = \langle\sigma\rangle` with {lean}`σ` itself the Frobenius, where membership is automatic.
-/
theorem inertiaDeg_under_fixedField_eq_one_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    (Q.under (𝓞 ↥(fixedField (Subgroup.zpowers σ)))).inertiaDeg (𝓞 K) = 1 :=
  (inertiaDeg_under_fixedField_eq_one_iff Q (Subgroup.zpowers σ) hσ).2 (Subgroup.mem_zpowers σ)

end Ideal
