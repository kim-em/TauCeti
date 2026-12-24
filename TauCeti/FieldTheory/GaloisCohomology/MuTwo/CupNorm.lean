/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.CupProduct
public import TauCeti.NumberTheory.HilbertSymbol.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The cup-norm theorem

Let $`K` be a field in which $`2` is invertible. For units $`a b : K^x`, the cup product
$`(a) \cup (b) \in H^2(G_K, \mathbb{F}_2)` of their Kummer classes vanishes exactly when the norm
equation $`b = x^2 - a y^2` has a solution in $`K` ({forward}`TauCeti.cup_kummerClass_eq_zero_iff`).
The cup product is the one supplied by continuous cohomology at the multiplication pairing of
$`\mathbb{F}_2`, so the statement genuinely concerns that pairing. No further hypothesis on $`K` is
needed: in particular nothing is assumed about a residue characteristic, and dyadic fields are
included.

The proof reads the vanishing of $`(a) \cup (b)` in the Brauer group. The comparison
$`\operatorname{Br}(K) \simeq H^2_{\mathrm{cont}}(G_K, (K^s)^\times)` sends the quaternion symbol
$`[(a, b)]` to the image of $`(a) \cup (b)` under the injective map
$`H^2(G_K, \mathbb{F}_2) \to H^2_{\mathrm{cont}}(G_K, (K^s)^\times)`
({name}`TauCeti.brauerCohomologyEquiv_quaternionClass`), so $`(a) \cup (b) = 0` exactly when
$`[(a, b)] = 1`, that is when $`\mathbb{H}[K, a, b]` is split. The four-fold splitting criterion for
quaternion algebras then turns splitting into the norm equation, into a norm from the quadratic
algebra $`K[\sqrt{a}]`, and into the isotropy of $`\langle1, -a, -b\rangle`; the norm-equation
Hilbert symbol records the same condition as the sign $`+1`.

## Main results

* {forward}`TauCeti.cup_kummerClass_eq_zero_iff`: *the cup-norm theorem*, $`(a) \cup (b) = 0` if and
  only if $`b = x^2 - a y^2` for some $`x, y \in K`.
* {forward}`TauCeti.cup_kummerClass_eq_zero_iff_quaternionClass_eq_one`,
  {forward}`TauCeti.cup_kummerClass_eq_zero_iff_nonempty_algEquiv_matrix`,
  {forward}`TauCeti.cup_kummerClass_eq_zero_iff_exists_norm_eq`,
  {forward}`TauCeti.cup_kummerClass_eq_zero_iff_not_anisotropic_weightedSumSquares`,
  {forward}`TauCeti.cup_kummerClass_eq_zero_iff_hilbertSymbol_eq_one`: the vanishing of
  $`(a) \cup (b)` is equivalent to the triviality of the quaternion symbol, to the splitting of
  $`\mathbb{H}[K, a, b]`, to $`b` being a norm from $`K[\sqrt{a}]`, to the isotropy of
  $`\langle1, -a, -b\rangle`, and to $`(a, b) = +1`.
* {forward}`TauCeti.cup_kummerClass_eq_cup_kummerClass_iff_quaternionClass_eq`: two cup products of
  Kummer classes agree exactly when the corresponding quaternion symbols agree.
* {forward}`TauCeti.cup_kummerClass_congr`: the binary cup identity $`(a) \cup (b) = (c) \cup (d)`
  for isometric binary forms $`\langle a, b\rangle \cong \langle c, d\rangle`.
* {forward}`TauCeti.cup_kummerClass_neg_self`, {forward}`TauCeti.cup_kummerClass_self` and
  {forward}`TauCeti.cup_kummerClass_eq_zero_of_add_eq_one`: the relations $`(a) \cup (-a) = 0`,
  $`(a) \cup (a) = (a) \cup (-1)` and, for $`a + b = 1`, $`(a) \cup (b) = 0`.

## References

* J.-P. Serre, _Local Fields_, Graduate Texts in Mathematics 67, Springer (1979), Chapter XIV,
  §2, Propositions 4 and 5.
* P. Gille and T. Szamuely, _Central Simple Algebras and Galois Cohomology_ (2006),
  Proposition 4.7.1.
-/

public section

noncomputable section

namespace TauCeti

universe u

open _root_.ContinuousCohomology

open scoped Quaternion

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-- *The cup product of two Kummer classes vanishes exactly when the quaternion symbol is trivial*:
$`(a) \cup (b) = 0` in $`H^2(G_K, \mathbb{F}_2)` if and only if $`[(a, b)] = 1` in
$`\operatorname{Br}(K)`. -/
theorem cup_kummerClass_eq_zero_iff_quaternionClass_eq_one (a b : Kˣ) :
    (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass b) = 0 ↔
      BrauerGroup.quaternionClass a b = 1 := by
  rw [← map_eq_zero_iff _ (h2MuToUnits_injective K), ← brauerCohomologyEquiv_quaternionClass,
    AddEquiv.map_eq_zero_iff, ofMul_eq_zero]

/-- *Two cup products of Kummer classes agree exactly when the quaternion symbols do*:
$`(a) \cup (b) = (c) \cup (d)` in $`H^2(G_K, \mathbb{F}_2)` if and only if $`[(a, b)] = [(c, d)]` in
$`\operatorname{Br}(K)`. -/
theorem cup_kummerClass_eq_cup_kummerClass_iff_quaternionClass_eq (a b c d : Kˣ) :
    (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass b) =
        (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass c) (kummerClass d) ↔
      BrauerGroup.quaternionClass a b = BrauerGroup.quaternionClass c d := by
  rw [← (h2MuToUnits_injective K).eq_iff, ← brauerCohomologyEquiv_quaternionClass,
    ← brauerCohomologyEquiv_quaternionClass, (brauerCohomologyEquiv K).injective.eq_iff,
    EmbeddingLike.apply_eq_iff_eq]

/-- *The binary cup identity*: $`(a) \cup (b) = (c) \cup (d)` whenever the binary forms
$`\langle a, b\rangle` and $`\langle c, d\rangle` are isometric. This is what makes the second
Stiefel–Whitney class of a diagonal form an invariant of its isometry class. -/
theorem cup_kummerClass_congr {a b c d : Kˣ}
    (h : (QuadraticMap.weightedSumSquares K ![(a : K), b]).Equivalent
      (QuadraticMap.weightedSumSquares K ![(c : K), d])) :
    (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass b) =
      (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass c) (kummerClass d) :=
  (cup_kummerClass_eq_cup_kummerClass_iff_quaternionClass_eq a b c d).2
    (BrauerGroup.quaternionClass_congr h)

/-- *The cup-norm theorem.* For units {lean}`a` and {lean}`b` of a field in which $`2` is
invertible, the cup product $`(a) \cup (b) \in H^2(G_K, \mathbb{F}_2)` of their Kummer classes
vanishes if and only if the norm equation $`b = x^2 - a y^2` has a solution in {lean}`K`. -/
theorem cup_kummerClass_eq_zero_iff (a b : Kˣ) :
    (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass b) = 0 ↔
      ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 :=
  (cup_kummerClass_eq_zero_iff_quaternionClass_eq_one a b).trans
    (BrauerGroup.quaternionClass_eq_one_iff_exists_eq_sq_sub_mul_sq a b)

/-- $`(a) \cup (b) = 0` if and only if the quaternion algebra $`\mathbb{H}[K, a, b]` is split. -/
theorem cup_kummerClass_eq_zero_iff_nonempty_algEquiv_matrix (a b : Kˣ) :
    (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass b) = 0 ↔
      Nonempty (ℍ[K,(a : K),(b : K)] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) :=
  (cup_kummerClass_eq_zero_iff_quaternionClass_eq_one a b).trans
    (BrauerGroup.quaternionClass_eq_one_iff a b)

/-- $`(a) \cup (b) = 0` if and only if {lean}`b` is a norm from the quadratic algebra
$`K[\sqrt{a}]`. -/
theorem cup_kummerClass_eq_zero_iff_exists_norm_eq (a b : Kˣ) :
    (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass b) = 0 ↔
      ∃ z : QuadraticAlgebra K (a : K) 0, z.norm = b :=
  (cup_kummerClass_eq_zero_iff_nonempty_algEquiv_matrix a b).trans
    (QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_norm_eq a b)

/-- $`(a) \cup (b) = 0` if and only if the ternary form $`\langle1, -a, -b\rangle` is isotropic. -/
theorem cup_kummerClass_eq_zero_iff_not_anisotropic_weightedSumSquares (a b : Kˣ) :
    (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass b) = 0 ↔
      ¬(QuadraticMap.weightedSumSquares K ![1, -(a : K), -(b : K)]).Anisotropic :=
  (cup_kummerClass_eq_zero_iff_quaternionClass_eq_one a b).trans
    (BrauerGroup.quaternionClass_eq_one_iff_not_anisotropic_weightedSumSquares a b)

/-- $`(a) \cup (b) = 0` if and only if the norm-equation Hilbert symbol $`(a, b)` is $`+1`. Over a
nonarchimedean local field this is the classical $`\{\pm 1\}`-valued Hilbert symbol. -/
theorem cup_kummerClass_eq_zero_iff_hilbertSymbol_eq_one (a b : Kˣ) :
    (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass b) = 0 ↔
      hilbertSymbol a b = 1 :=
  (cup_kummerClass_eq_zero_iff a b).trans (hilbertSymbol_eq_one_iff a b).symm

/-- The relation $`(a) \cup (-a) = 0`. -/
@[simp]
theorem cup_kummerClass_neg_self (a : Kˣ) :
    (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass (-a)) =
      0 :=
  (cup_kummerClass_eq_zero_iff_quaternionClass_eq_one a (-a)).2
    (BrauerGroup.quaternionClass_neg_self a)

/-- The relation $`(a) \cup (a) = (a) \cup (-1)`, the cohomological form of $`[(a, a)] = [(a, -1)]`.
-/
@[simp]
theorem cup_kummerClass_self (a : Kˣ) :
    (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass a) =
      (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass (-1)) := by
  have h := cup_kummerClass_neg_self a
  rw [← neg_one_mul, kummerClass_mul, map_add] at h
  rw [eq_neg_of_add_eq_zero_right h, ZModModule.neg_eq_self]

/-- *The Steinberg relation*: $`(a) \cup (b) = 0` for units {lean}`a` and {lean}`b` with
$`a + b = 1`. -/
theorem cup_kummerClass_eq_zero_of_add_eq_one {a b : Kˣ} (hab : (a : K) + b = 1) :
    (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass b) = 0 :=
  (cup_kummerClass_eq_zero_iff a b).2 ⟨1, 1, by linear_combination hab⟩

end TauCeti
