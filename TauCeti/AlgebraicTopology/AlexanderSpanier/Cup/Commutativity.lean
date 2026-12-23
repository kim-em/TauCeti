/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Relative
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Reverse

import all TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Basic
import TauCeti.Data.Nat.Choose.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Graded commutativity of the Alexander–Spanier cup product

Let $`X` be a topological space and $`\Lambda` a commutative algebra over a commutative ring $`R`.
The cup product on Alexander–Spanier cohomology ({name}`TauCeti.AlexanderSpanier.cohomologyCup`) is
*graded commutative*:

$`\beta \smile \alpha = (-1)^{p q} \alpha \smile \beta`

for classes $`\alpha \in H^p(X; \Lambda)` and $`\beta \in H^q(X; \Lambda)`
({forward}`TauCeti.AlexanderSpanier.cohomologyCup_comm`). Together with associativity and the unit
of {module}`TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Basic`, this makes
$`\bigoplus_p H^p(X; \Lambda)` a graded-commutative graded $`R`-algebra. In particular a class of
odd degree anticommutes with itself, so its square vanishes when $`2` is invertible in $`R`
({forward}`TauCeti.AlexanderSpanier.cohomologyCup_self_eq_zero_of_odd`), for instance over
$`\mathbb{R}`.

The cup product is not graded commutative on cochains: it multiplies the value of one cochain on the
front face of a tuple with the value of the other on the back face. The order-reversing operator
$`\rho` of {module}`TauCeti.AlgebraicTopology.AlexanderSpanier.Reverse` exchanges front and back
faces, $`\rho(\rho(b) \smile \rho(a)) = (-1)^{p q} a \smile b`
({forward}`TauCeti.AlexanderSpanier.reverse_f_cup_reverse`), and it fixes the class of every cocycle
({name}`TauCeti.AlexanderSpanier.homologyπ_cyclesMap_reverse`). These two facts give graded
commutativity on cohomology. The sign $`(-1)^{p q}` is the Koszul sign of exchanging a class of
degree $`p` with one of degree $`q`.

The same argument applies to a pair $`(X, A)`. The order-reversing operator preserves relative
cochains and fixes relative classes
({name}`TauCeti.AlexanderSpanier.homologyπ_cyclesMap_relativeReverse`), so the product
$`\beta \smile \alpha` of a relative class $`\beta \in H^q(X, A; \Lambda)` with a class
$`\alpha \in H^p(X; \Lambda)` ({name}`TauCeti.AlexanderSpanier.relativeCohomologyCupRight`) is
$`(-1)^{p q} \alpha \smile \beta`, for the relative cup product $`\alpha \smile \beta` of
{name}`TauCeti.AlexanderSpanier.relativeCohomologyCup`
({forward}`TauCeti.AlexanderSpanier.relativeCohomologyCupRight_comm`).

The argument and the shape of the statements follow the Čech version,
{name (scope := "TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Reverse")}`TauCeti.CategoryTheory.cechReverse_cechCup_cechReverse`
and
{name (scope := "TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Cup.Commutativity")}`TauCeti.CategoryTheory.cechCupHomology_comm`.

## Main results

* {forward}`TauCeti.AlexanderSpanier.reverse_f_cup_reverse`:
  $`\rho(\rho(b) \smile \rho(a)) = (-1)^{p q} a \smile b` on cochains.
* {forward}`TauCeti.AlexanderSpanier.cohomologyCup_comm`: graded commutativity of the cup product on
  Alexander–Spanier cohomology.
* {forward}`TauCeti.AlexanderSpanier.cohomologyCup_self_eq_zero_of_odd`: when $`2` is invertible,
  the cup square of a class of odd degree vanishes.
* {forward}`TauCeti.AlexanderSpanier.relativeCohomologyCupRight_comm`: the two relative cup products
  $`H^p(X; \Lambda) \times H^q(X, A; \Lambda) \to H^n(X, A; \Lambda)` and
  $`H^q(X, A; \Lambda) \times H^p(X; \Lambda) \to H^n(X, A; \Lambda)` differ by the Koszul sign
  $`(-1)^{p q}`.

## References

* E. H. Spanier, _Algebraic Topology_, McGraw–Hill, 1966, Chapter 6, Section 6.5.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex

universe w u v

namespace TauCeti.AlexanderSpanier

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {Λ : Type v} [CommRing Λ]
  [Algebra R Λ]

/-- *The order-reversing operator reverses cup products.* For commutative coefficients,
$`\rho(\rho(b) \smile \rho(a)) = (-1)^{p q} a \smile b` for Alexander–Spanier cochains {lean}`a` of
degree {lean}`p` and {lean}`b` of degree {lean}`q`. The cup product is not graded commutative on
cochains; this identity, together with the fact that $`\rho` fixes the class of every cocycle, makes
it graded commutative on cohomology. -/
theorem reverse_f_cup_reverse {p q n : ℕ} (h : p + q = n) (a : (cochainComplex R X Λ).X p)
    (b : (cochainComplex R X Λ).X q) :
    ((reverse R X Λ).f n).hom (cup R X Λ q p n (by omega) (((reverse R X Λ).f q).hom b)
        (((reverse R X Λ).f p).hom a)) =
      (-1 : ℤ) ^ (p * q) • cup R X Λ p q n h a b := by
  subst h
  obtain ⟨φ, rfl⟩ := cochainClass_surjective p a
  obtain ⟨ψ, rfl⟩ := cochainClass_surjective q b
  simp only [reverse_f_cochainClass, cup_cochainClass, ← map_zsmul]
  congr 1
  funext y
  rw [Pi.smul_apply, smul_mul_smul_comm, mul_comm (ψ _), smul_smul,
    Nat.neg_one_pow_add_add_one_choose_two_mul]
  congr 2 <;> exact apply_comp_eq_of_val _ y fun i ↦ by simp [Fin.val_rev]; omega

/-- *Graded commutativity* of the cup product in Alexander–Spanier cohomology: for commutative
coefficients, $`\beta \smile \alpha = (-1)^{p q} \alpha \smile \beta` for classes {lean}`α` of
degree {lean}`p` and {lean}`β` of degree {lean}`q`. -/
theorem cohomologyCup_comm {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (α : cohomology R X Λ p) (β : cohomology R X Λ q) :
    cohomologyCup R X Λ q p n h' β α = (-1 : ℤ) ^ (p * q) • cohomologyCup R X Λ p q n h α β := by
  obtain ⟨a, rfl⟩ := (cochainComplex R X Λ).moduleCat_homologyπ_surjective p α
  obtain ⟨b, rfl⟩ := (cochainComplex R X Λ).moduleCat_homologyπ_surjective q β
  -- Replace `a` and `b` by their reversals, then `ρ a ⌣ ρ b` by its reversal, on the right.
  conv_rhs => rw [← homologyπ_cyclesMap_reverse a, ← homologyπ_cyclesMap_reverse b,
    cohomologyCup_homologyπ, ← homologyπ_cyclesMap_reverse, ← map_zsmul]
  rw [cohomologyCup_homologyπ]
  congr 1
  apply moduleCat_iCycles_injective
  simp [reverse_f_cup_reverse h', smul_smul, mul_comm q p, ← pow_add]

/-- *Odd classes square to zero* when $`2` is invertible: by graded commutativity a class {lean}`α`
of odd degree anticommutes with itself, $`\alpha \smile \alpha = -(\alpha \smile \alpha)`, so
$`\alpha \smile \alpha = 0`. -/
theorem cohomologyCup_self_eq_zero_of_odd (h2 : IsUnit (2 : R)) {p n : ℕ} (hp : Odd p)
    (h : p + p = n) (α : cohomology R X Λ p) : cohomologyCup R X Λ p p n h α α = 0 := by
  have hα := cohomologyCup_comm h h α α
  rw [(hp.mul hp).neg_one_pow, neg_one_zsmul, eq_neg_iff_add_eq_zero, ← two_smul R] at hα
  exact (h2.smul_left_cancel (y := (0 : cohomology R X Λ n))).1 (by rwa [smul_zero])

/-! ### Relative cohomology -/

section Relative

variable (A : Set X)

/-- *The order-reversing operator exchanges the two relative cup products.* For commutative
coefficients, $`\rho(\rho(b) \smile \rho(a)) = (-1)^{p q} a \smile b` for a cochain {lean}`a` of
{name}`X` of degree {lean}`p` and a relative cochain {lean}`b` of $`(X, A)` of degree {lean}`q`,
where on the left $`\rho(b) \smile \rho(a)` is the product with the relative cochain on the left
({name}`TauCeti.AlexanderSpanier.relativeCupRight`) and on the right $`a \smile b` is the product
with the relative cochain on the right ({name}`TauCeti.AlexanderSpanier.relativeCup`). -/
theorem relativeReverse_f_relativeCupRight_relativeReverse {p q n : ℕ} (h : p + q = n)
    (a : (cochainComplex R X Λ).X p) (b : (relativeCochainComplex R Λ A).X q) :
    ((relativeReverse R Λ A).f n).hom (relativeCupRight R Λ A q p n (by omega)
        (((relativeReverse R Λ A).f q).hom b) (((reverse R X Λ).f p).hom a)) =
      (-1 : ℤ) ^ (p * q) • relativeCup R Λ A p q n h a b := by
  apply relativeCochainComplexι_f_injective R Λ A n
  simp [reverse_f_cup_reverse h]

/-- *Graded commutativity of the relative cup product*: for commutative coefficients,
$`\beta \smile \alpha = (-1)^{p q} \alpha \smile \beta` for $`\alpha \in H^p(X; \Lambda)` and
$`\beta \in H^q(X, A; \Lambda)`, where $`\beta \smile \alpha` is the product with the relative class
on the left ({name}`TauCeti.AlexanderSpanier.relativeCohomologyCupRight`) and $`\alpha \smile \beta`
the product with the relative class on the right
({name}`TauCeti.AlexanderSpanier.relativeCohomologyCup`). -/
theorem relativeCohomologyCupRight_comm {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (α : cohomology R X Λ p) (β : relativeCohomology R Λ A q) :
    relativeCohomologyCupRight R Λ A q p n h' β α =
      (-1 : ℤ) ^ (p * q) • relativeCohomologyCup R Λ A p q n h α β := by
  obtain ⟨a, rfl⟩ := (cochainComplex R X Λ).moduleCat_homologyπ_surjective p α
  obtain ⟨b, rfl⟩ := (relativeCochainComplex R Λ A).moduleCat_homologyπ_surjective q β
  -- Replace `a` and `b` by their reversals, then `ρ b ⌣ ρ a` by its reversal, on the left.
  conv_lhs => rw [← homologyπ_cyclesMap_reverse a, ← homologyπ_cyclesMap_relativeReverse b,
    relativeCohomologyCupRight_homologyπ, ← homologyπ_cyclesMap_relativeReverse]
  rw [relativeCohomologyCup_homologyπ, ← map_zsmul]
  congr 1
  apply moduleCat_iCycles_injective
  simp [relativeReverse_f_relativeCupRight_relativeReverse A h]

end Relative

end TauCeti.AlexanderSpanier
