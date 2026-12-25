/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Invariant
import TauCeti.Algebra.MonoidAlgebra.Telescope
import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral Demazure operator of a root

Let $`P` be a root datum with weight lattice $`M`, and write $`e^x` for the basis element of the
integral group algebra $`\mathbb{Z}[M]` at a weight $`x`. For a root $`\alpha = \alpha_i` with
coroot $`\alpha^\vee`, the *Demazure operator* $`D_i : \mathbb{Z}[M] \to \mathbb{Z}[M]` is the
$`\mathbb{Z}`-linear map sending $`e^x`, where $`m = \langle x, \alpha^\vee \rangle`, to the signed
$`\alpha`-string

* $`e^x + e^{x - \alpha} + \cdots + e^{x - m \alpha}` when $`m \ge 0`,
* $`0` when $`m = -1`,
* $`-(e^{x + \alpha} + e^{x + 2\alpha} + \cdots + e^{x + (-m - 1) \alpha})` when $`m \le -2`.

Geometrically, these strings are the torus characters of $`H^0 - H^1` of the degree-$`m` line bundle
on the projective line $`P_i/B`, which is the role $`D_i` plays in computing Euler characteristics
of line bundles on Bott–Samelson and Schubert varieties; this file treats only the combinatorial
operator. Every case is the single *localization identity*

$`(1 - e^{-\alpha}) D_i(f) = f - e^{-\alpha} s_i(f)`,

where $`s_i` acts on $`\mathbb{Z}[M]` by reindexing along the reflection of $`M`; that is,
$`D_i(e^x) = (e^x - e^{-\alpha} e^{s_i x}) / (1 - e^{-\alpha})`.

Since $`1 - e^{-\alpha}` is not a zero divisor in $`\mathbb{Z}[M]`, the localization identity
characterizes $`D_i`, and the remaining results follow from it algebraically: the image of $`D_i` is
fixed by $`s_i`, $`D_i` fixes exactly the $`s_i`-invariant elements, so $`D_i^2 = D_i`, and $`D_i`
is linear over the $`s_i`-invariant elements. In particular $`D_i` fixes every Weyl-invariant
element.

## Main definitions

* {forward}`RootPairing.demazureOperator`: the integral Demazure operator $`D_i` of the root
  $`\alpha_i`.

## Main results

* {forward}`RootPairing.demazureOperator_single_of_coroot'_eq_natCast`,
  {forward}`RootPairing.demazureOperator_single_of_coroot'_eq_neg_natCast_sub_one` and
  {forward}`RootPairing.demazureOperator_single_of_coroot'_eq_neg_one`: the root strings above.
* {forward}`RootPairing.one_sub_single_neg_root_mul_demazureOperator`: the localization identity,
  and {forward}`RootPairing.demazureOperator_eq_iff`: it characterizes $`D_i`, because
  multiplication by $`1 - e^{-\alpha_i}` is injective
  ({name}`RootPairing.isRegular_one_sub_single_neg_root`).
* {forward}`RootPairing.coeff_reflection_demazureOperator`: the coefficients of $`D_i f` are
  constant along $`s_i`.
* {forward}`RootPairing.demazureOperator_eq_self_iff`: $`D_i f = f` exactly when $`s_i f = f`.
* {forward}`RootPairing.demazureOperator_demazureOperator`: $`D_i^2 = D_i`.
* {forward}`RootPairing.demazureOperator_mul_of_reflection_eq`: $`D_i` is linear over
  $`s_i`-invariants.
* {forward}`RootPairing.demazureOperator_eq_self_of_isWeylInvariant`: $`D_i` fixes Weyl-invariant
  elements.

## References

* M. Demazure, _Désingularisation des variétés de Schubert généralisées_, Ann. Sci. École
  Norm. Sup. (4) 7 (1974), §2.
* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., Part II, §14.
* S. Kumar, _Kac–Moody Groups, their Flag Varieties and Representation Theory_, §8.1.
-/

public section

noncomputable section

namespace RootPairing

open AddMonoidAlgebra

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) (i : ι)

/-- *The integral Demazure operator* $`D_i` of the root $`\alpha_i`: the $`\mathbb{Z}`-linear
endomorphism of $`\mathbb{Z}[M]` sending $`e^x`, with $`m = \langle x, \alpha_i^\vee \rangle`, to
$`e^x + e^{x - \alpha_i} + \cdots + e^{x - m \alpha_i}` when $`m \ge 0` and to
$`-(e^{x + \alpha_i} + \cdots + e^{x + (-m - 1) \alpha_i})` when $`m < 0`. At most one of the two
sums in the defining formula is nonempty. -/
def demazureOperator : AddMonoidAlgebra ℤ M →ₗ[ℤ] AddMonoidAlgebra ℤ M :=
  (AddMonoidAlgebra.basis M ℤ).constr ℤ fun x ↦
    ∑ j ∈ Finset.range (P.coroot' i x + 1).toNat, single (x - j • P.root i) 1 -
      ∑ j ∈ Finset.range (-P.coroot' i x - 1).toNat, single (x + (j + 1) • P.root i) 1

/-- The defining formula of {name}`RootPairing.demazureOperator` on a basis element. -/
theorem demazureOperator_single (x : M) (c : ℤ) :
    P.demazureOperator i (single x c) =
      c • (∑ j ∈ Finset.range (P.coroot' i x + 1).toNat, single (x - j • P.root i) 1 -
        ∑ j ∈ Finset.range (-P.coroot' i x - 1).toNat, single (x + (j + 1) • P.root i) 1) := by
  have hc : single x c = c • single x (1 : ℤ) := by rw [smul_single', mul_one]
  rw [hc, map_smul, demazureOperator, ← AddMonoidAlgebra.basis_apply, Module.Basis.constr_basis]

/-- On a weight {lean}`x` with $`\langle x, \alpha_i^\vee \rangle = n \ge 0`, the Demazure operator
is the root string $`e^x + e^{x - \alpha_i} + \cdots + e^{x - n \alpha_i}` from {lean}`x` down to
$`s_i x`. -/
theorem demazureOperator_single_of_coroot'_eq_natCast {x : M} {n : ℕ}
    (h : P.coroot' i x = n) :
    P.demazureOperator i (single x 1) =
      ∑ j ∈ Finset.range (n + 1), single (x - j • P.root i) 1 := by
  have hneg : (-(n : ℤ) - 1).toNat = 0 := by omega
  have hpos : ((n : ℤ) + 1).toNat = n + 1 := by omega
  rw [demazureOperator_single, h, one_smul, hneg, hpos, Finset.range_zero, Finset.sum_empty,
    sub_zero]

/-- On a weight {lean}`x` with $`\langle x, \alpha_i^\vee \rangle = -n - 1 < 0`, the Demazure
operator is the negative of the root string $`e^{x + \alpha_i} + \cdots + e^{x + n \alpha_i}`
strictly between {lean}`x` and $`s_i x`. -/
theorem demazureOperator_single_of_coroot'_eq_neg_natCast_sub_one {x : M} {n : ℕ}
    (h : P.coroot' i x = -n - 1) :
    P.demazureOperator i (single x 1) =
      -∑ j ∈ Finset.range n, single (x + (j + 1) • P.root i) 1 := by
  have hpos : (-(n : ℤ) - 1 + 1).toNat = 0 := by omega
  have hneg : (-(-(n : ℤ) - 1) - 1).toNat = n := by omega
  rw [demazureOperator_single, h, one_smul, hpos, hneg, Finset.range_zero, Finset.sum_empty,
    zero_sub]

/-- On a weight {lean}`x` with $`\langle x, \alpha_i^\vee \rangle = -1`, the Demazure operator
vanishes. -/
@[simp]
theorem demazureOperator_single_of_coroot'_eq_neg_one {x : M} (h : P.coroot' i x = -1) :
    P.demazureOperator i (single x 1) = 0 := by
  rw [P.demazureOperator_single_of_coroot'_eq_neg_natCast_sub_one i (n := 0) (by simpa using h),
    Finset.range_zero, Finset.sum_empty, neg_zero]

/-- The Demazure operator fixes the unit $`e^0`. -/
@[simp]
theorem demazureOperator_one : P.demazureOperator i 1 = 1 := by
  rw [AddMonoidAlgebra.one_def,
    P.demazureOperator_single_of_coroot'_eq_natCast i (n := 0) (by simp)]
  simp

/-! ### The localization identity -/

/-- The localization identity on a basis element. -/
private lemma one_sub_single_neg_root_mul_demazureOperator_single (x : M) :
    (1 - single (-P.root i) 1) * P.demazureOperator i (single x 1) =
      single x 1 - single (-P.root i) 1 * single (P.reflection i x) 1 := by
  rw [single_mul_single, mul_one, reflection_apply]
  obtain ⟨n, hn | hn⟩ : ∃ n : ℕ, P.coroot' i x = n ∨ P.coroot' i x = -n - 1 := by
    rcases le_or_gt 0 (P.coroot' i x) with h | h
    · exact ⟨(P.coroot' i x).toNat, .inl (by omega)⟩
    · exact ⟨(-P.coroot' i x - 1).toNat, .inr (by omega)⟩
  · have hx : -P.root i + (x - (n : ℤ) • P.root i) = x - (n + 1) • P.root i := by
      rw [natCast_zsmul, succ_nsmul]; abel
    rw [P.demazureOperator_single_of_coroot'_eq_natCast i hn,
      AddCommute.one_sub_single_neg_mul_sum_sub (.all _ _), hn, hx]
  · have hx : -P.root i + (x - (-(n : ℤ) - 1) • P.root i) = x + n • P.root i := by
      rw [sub_smul, neg_smul, natCast_zsmul, one_smul]; abel
    rw [P.demazureOperator_single_of_coroot'_eq_neg_natCast_sub_one i hn, mul_neg,
      AddCommute.one_sub_single_neg_mul_sum_add (.all _ _), neg_sub, hn, hx]

/-- *The localization identity* of the Demazure operator:
$`(1 - e^{-\alpha_i}) D_i(f) = f - e^{-\alpha_i} s_i(f)`, where $`s_i` reindexes $`\mathbb{Z}[M]`
along the reflection of {lean}`M`. Equivalently,
$`D_i(e^x) = (e^x - e^{-\alpha_i} e^{s_i x}) / (1 - e^{-\alpha_i})`. -/
theorem one_sub_single_neg_root_mul_demazureOperator (f : AddMonoidAlgebra ℤ M) :
    (1 - single (-P.root i) 1) * P.demazureOperator i f =
      f - single (-P.root i) 1 * mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, mul_add, hf, hg, map_add, mul_add]; abel
  | single x c =>
    have hc : single x c = c • single x (1 : ℤ) := by rw [smul_single', mul_one]
    rw [hc, map_smul, mul_smul_comm, one_sub_single_neg_root_mul_demazureOperator_single,
      map_zsmul, mul_smul_comm, smul_sub]
    simp

/-- The localization identity characterizes the Demazure operator: $`D_i f` is the unique {lean}`g`
with $`(1 - e^{-\alpha_i}) g = f - e^{-\alpha_i} s_i(f)`. -/
theorem demazureOperator_eq_iff {f g : AddMonoidAlgebra ℤ M} :
    P.demazureOperator i f = g ↔
      (1 - single (-P.root i) 1) * g =
        f - single (-P.root i) 1 * mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv f := by
  refine ⟨fun h ↦ h ▸ P.one_sub_single_neg_root_mul_demazureOperator i f, fun h ↦ ?_⟩
  exact (P.isRegular_one_sub_single_neg_root i).left
    ((P.one_sub_single_neg_root_mul_demazureOperator i f).trans h.symm)

/-! ### Consequences of the localization identity -/

/-- The image of the Demazure operator is fixed by the reflection $`s_i`. -/
@[simp]
theorem mapDomainRingEquiv_reflection_demazureOperator (f : AddMonoidAlgebra ℤ M) :
    mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv (P.demazureOperator i f) =
      P.demazureOperator i f := by
  have hs : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv (single (-P.root i) 1) =
      single (P.root i) 1 := by
    simp
  have hss (g : AddMonoidAlgebra ℤ M) : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv
      (mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv g) = g :=
    AddMonoidAlgebra.ext (Finsupp.ext fun x ↦ by simp [← LinearEquiv.coe_inv])
  have hα : single (-P.root i) (1 : ℤ) * single (P.root i) 1 = 1 := by
    rw [single_mul_single, neg_add_cancel, mul_one, one_def]
  -- Apply `sᵢ` to the localization identity, which exchanges `e^{-αᵢ}` and `e^{αᵢ}`, and
  -- multiply by `e^{-αᵢ}`.
  have key := congr(single (-P.root i) (1 : ℤ) * mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv
    $(P.one_sub_single_neg_root_mul_demazureOperator i f))
  simp only [map_mul, map_sub, map_one, hs, hss] at key
  refine ((P.demazureOperator_eq_iff i).mpr ?_).symm
  linear_combination -key -
    (mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv (P.demazureOperator i f) - f) * hα

/-- The coefficients of the image of the Demazure operator are constant along the reflection $`s_i`:
the coefficient form of {name}`RootPairing.mapDomainRingEquiv_reflection_demazureOperator`. -/
theorem coeff_reflection_demazureOperator (f : AddMonoidAlgebra ℤ M) (x : M) :
    (P.demazureOperator i f).coeff (P.reflection i x) = (P.demazureOperator i f).coeff x := by
  have h := congr(($(P.mapDomainRingEquiv_reflection_demazureOperator i f)).coeff x)
  rw [coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply] at h
  -- The inverse of `sᵢ` is `sᵢ` itself (`RootPairing.reflection_inv`).
  simpa [← LinearEquiv.coe_inv] using h

/-- The Demazure operator fixes {lean}`f` exactly when {lean}`f` is fixed by the reflection $`s_i`.
-/
theorem demazureOperator_eq_self_iff {f : AddMonoidAlgebra ℤ M} :
    P.demazureOperator i f = f ↔ mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv f = f := by
  refine ⟨fun h ↦ h ▸ P.mapDomainRingEquiv_reflection_demazureOperator i f, fun h ↦ ?_⟩
  rw [demazureOperator_eq_iff, h, sub_mul, one_mul]

/-- *The Demazure operator is idempotent*, $`D_i^2 = D_i`. -/
@[simp]
theorem demazureOperator_demazureOperator (f : AddMonoidAlgebra ℤ M) :
    P.demazureOperator i (P.demazureOperator i f) = P.demazureOperator i f :=
  (P.demazureOperator_eq_self_iff i).mpr (P.mapDomainRingEquiv_reflection_demazureOperator i f)

/-- The Demazure operator is linear over the elements fixed by the reflection $`s_i`. -/
theorem demazureOperator_mul_of_reflection_eq {g : AddMonoidAlgebra ℤ M}
    (hg : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv g = g) (f : AddMonoidAlgebra ℤ M) :
    P.demazureOperator i (g * f) = g * P.demazureOperator i f := by
  rw [demazureOperator_eq_iff, map_mul, hg, mul_left_comm,
    P.one_sub_single_neg_root_mul_demazureOperator i f]
  ring

/-- The Demazure operator fixes every Weyl-invariant element. -/
theorem demazureOperator_eq_self_of_isWeylInvariant {f : AddMonoidAlgebra ℤ M}
    (hf : TauCeti.IsWeylInvariant P f) : P.demazureOperator i f = f := by
  refine (P.demazureOperator_eq_self_iff i).mpr (AddMonoidAlgebra.ext (Finsupp.ext fun x ↦ ?_))
  simpa [← LinearEquiv.coe_inv] using hf.coeff_smul (weylGroup.ofIdx P i) x

end RootPairing
