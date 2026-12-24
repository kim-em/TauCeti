/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Pre
import scripts.DocRoles

set_option doc.verso true

/-!
# F-symbols and R-symbols

A linear monoidal category whose objects are finite direct sums of simple objects $`S_a`, each with
endomorphisms the base ring, can be described by finite data. Fix a finite index set $`\iota` of
simple objects with a unit index $`u`, the multiplicities $`N_{ab}^c` of $`S_c` in
$`S_a \otimes S_b`, and bases $`\varphi^{ab\to c}_i`, $`i : \operatorname{Fin}(N_{ab}^c)`, of the
fusion spaces $`\operatorname{Hom}(S_a \otimes S_b, S_c)`. Then:

* the *F-symbols* $`F^{abc}_d` are the matrices expressing the basis
  $`(\varphi^{ab\to e}_i \triangleright S_c) \gg \varphi^{ec\to d}_j` of
  $`\operatorname{Hom}((S_a \otimes S_b) \otimes S_c, S_d)` in the basis
  $`\alpha_{S_a,S_b,S_c} \gg (S_a \triangleleft \varphi^{bc\to f}_k) \gg \varphi^{af\to d}_l`,
  coming from $`\operatorname{Hom}(S_a \otimes (S_b \otimes S_c), S_d)`; the pentagon axiom of the
  associator becomes the _pentagon equation_ between their entries, and the triangle axiom becomes
  the _triangle equation_;
* given a braiding, the *R-symbols* $`R^{ab}_c` are the matrices expressing the basis
  $`\varphi^{ab\to c}_i` in the basis $`\beta_{S_a,S_b} \gg \varphi^{ba\to c}_j`, and the two
  hexagon axioms become the two _hexagon equations_.

This file imposes the pentagon and hexagon equations on this data over a commutative semiring
{forward (full := TauCeti.RSymbols.R)}`R`: no category appears. Commutativity of
{forward (full := TauCeti.RSymbols.R)}`R` is not used by the definitions; it is the setting in which
this data describes linear monoidal categories, since the endomorphisms of the tensor unit of a
monoidal category commute.

## Main definitions

* {forward_lean}`TauCeti.FusionRules ι`: a unit index $`\operatorname{unit} : \iota` and
  multiplicities $`N : \iota \to \iota \to \iota \to \mathbb{N}` satisfying the unit laws
  $`N_{ua}^b = N_{au}^b = [a = b]` (imported from
  {module}`TauCeti.CategoryTheory.Monoidal.FSymbols.Pre`).
* {name}`TauCeti.FusionRules.Left` and {name}`TauCeti.FusionRules.Right`: the row and column index
  types $`\Sigma_e\, \operatorname{Fin}(N_{ab}^e) \times \operatorname{Fin}(N_{ec}^d)` and
  $`\Sigma_f\, \operatorname{Fin}(N_{bc}^f) \times \operatorname{Fin}(N_{af}^d)` of $`F^{abc}_d`
  (imported from {module}`TauCeti.CategoryTheory.Monoidal.FSymbols.Pre`).
* {name}`TauCeti.PreFSymbols` over $`R` and $`N`: invertible F-matrices satisfying the triangle,
  before imposing the pentagon (imported from
  {module}`TauCeti.CategoryTheory.Monoidal.FSymbols.Pre`).
* {forward}`TauCeti.FSymbols` over $`R` and $`N`: matrices $`F^{abc}_d` with two-sided inverses
  $`(F^{abc}_d)^{-1}`, satisfying the pentagon and triangle equations.
* {forward}`TauCeti.RSymbols` of $`P`: for F-symbols $`P`, matrices $`R^{ab}_c` with two-sided
  inverses, satisfying the two hexagon equations.

## Main results

* {forward}`TauCeti.FSymbols.ext` and {forward}`TauCeti.RSymbols.ext`: since a matrix has at most
  one two-sided inverse, F-symbols are determined by $`F`, and R-symbols by
  {forward (full := TauCeti.RSymbols.R)}`R`.
* {forward}`TauCeti.RSymbols.cast_eq_of_R_eq`: over equal F-symbols, equal R-matrices give equal
  R-symbols after transporting along the F-symbol equality.

## Conventions

The matrix $`F^{abc}_d` has rows indexed by {name}`TauCeti.FusionRules.Left` of $`a, b, c, d` and
columns by {name}`TauCeti.FusionRules.Right` of $`a, b, c, d`, and is defined by
$`(\varphi^{ab\to e}_i \triangleright S_c) \gg \varphi^{ec\to d}_j =`
$`\sum_{(f,k,l)} F^{abc}_d[(e,i,j),(f,k,l)] \cdot (\alpha_{S_a,S_b,S_c} \gg (S_a \triangleleft \varphi^{bc\to f}_k) \gg \varphi^{af\to d}_l)`.
The matrix $`R^{ab}_c` points in the same direction:
$`\varphi^{ab\to c}_i = \sum_j R^{ab}_c[i,j] \cdot (\beta \gg \varphi^{ba\to c}_j)`. Only the
triangle equation is imposed among the unit conditions; it normalizes the fusion bases through the
left and right unitors.

## References

* A. Kitaev, _Anyons in an exactly solved model and beyond_, Ann. Physics 321 (2006),
  Appendix E: §E.1, eq. (177) and Fig. 17a (F-symbols and the pentagon), and §E.3, eq. (207) and
  Fig. 20 (R-symbols and the hexagons).
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_, Mathematical Surveys and
  Monographs 205, AMS (2015), §4.9.
-/

public section

namespace TauCeti

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- *F-symbols* over a commutative semiring {lean}`R` for fusion rules {lean}`N`: matrices
$`F^{abc}_d`, with rows {lean}`N.Left` applied to $`a, b, c, d` and columns {lean}`N.Right` applied
to $`a, b, c, d`, and two-sided inverses $`(F^{abc}_d)^{-1}`, satisfying the pentagon and triangle
equations.

The pentagon equation compares the two composites $`\alpha_{AB,C,D} \gg \alpha_{A,B,CD}` (left side)
and $`(\alpha_{A,B,C} \triangleright D) \gg \alpha_{A,BC,D} \gg (A \triangleleft \alpha_{B,C,D})`
(right side) on the left basis of $`\operatorname{Hom}(((A \otimes B) \otimes C) \otimes D, E)`,
through the intermediate objects $`p, q` (from $`A \otimes B`, then $`p \otimes C`) and $`r, s`
(from $`C \otimes D`, then $`B \otimes r`). The inverse is part of the data because rows and columns
are indexed by different types; it is determined by $`F` ({name}`TauCeti.PreFSymbols.ext`). -/
structure FSymbols (R : Type v) [CommSemiring R] (N : FusionRules ι)
    extends PreFSymbols R N where
  /-- The pentagon equation (Kitaev, Fig. 17a) at every five outer indices. -/
  pentagon : ∀ A B C D E, toPreFSymbols.PentagonAt A B C D E

namespace FSymbols

variable {R : Type v} [CommSemiring R] {N : FusionRules ι}

/-- Forgetting pentagon coherence is injective. -/
theorem toPreFSymbols_injective :
    Function.Injective (toPreFSymbols : FSymbols R N → PreFSymbols R N) := by
  rintro ⟨P, hP⟩ ⟨Q, hQ⟩ h
  cases h
  rfl

/-- F-symbols are determined by their F-matrices. -/
@[ext]
theorem ext {P Q : FSymbols R N} (h : P.F = Q.F) : P = Q :=
  toPreFSymbols_injective (PreFSymbols.ext h)

end FSymbols

/-- *R-symbols* for F-symbols {lean}`P`: matrices $`R^{ab}_c`, with rows
$`\operatorname{Fin}(N_{ab}^c)` and columns $`\operatorname{Fin}(N_{ba}^c)`, and two-sided inverses,
satisfying the two hexagon equations relating them to the F-matrices $`F^{abc}_d` and their
inverses. -/
structure RSymbols {K : Type v} [CommSemiring K] {N : FusionRules ι} (P : FSymbols K N) where
  /-- The R-matrix $`R^{ab}_c`, in the same direction as the F-matrices. -/
  R : ∀ a b c : ι, Matrix (Fin (N.N a b c)) (Fin (N.N b a c)) K
  /-- The inverse of $`R^{ab}_c`. -/
  Rinv : ∀ a b c : ι, Matrix (Fin (N.N b a c)) (Fin (N.N a b c)) K
  /-- {name}`TauCeti.RSymbols.Rinv` at $`a, b, c` is a right inverse of {name}`TauCeti.RSymbols.R`
  at $`a, b, c`. -/
  R_mul_Rinv : ∀ a b c, R a b c * Rinv a b c = 1
  /-- {name}`TauCeti.RSymbols.Rinv` at $`a, b, c` is a left inverse of {name}`TauCeti.RSymbols.R` at
  $`a, b, c`. -/
  Rinv_mul_R : ∀ a b c, Rinv a b c * R a b c = 1
  /-- The forward hexagon equation (Kitaev, eq. (207)), for
  $`(e,i,j) : \operatorname{Left}(a, b, c, d)`, $`n : \operatorname{Fin}(N_{ca}^g)` and
  $`o : \operatorname{Fin}(N_{bg}^d)`. -/
  hexagon_forward : ∀ (a b c d e g : ι) (i : Fin (N.N a b e)) (j : Fin (N.N e c d))
    (n : Fin (N.N c a g)) (o : Fin (N.N b g d)),
    ∑ f : ι, ∑ k : Fin (N.N b c f), ∑ l : Fin (N.N a f d), ∑ m : Fin (N.N f a d),
        P.F a b c d ⟨e, i, j⟩ ⟨f, k, l⟩ * R a f d l m * P.F b c a d ⟨f, k, m⟩ ⟨g, n, o⟩ =
      ∑ p : Fin (N.N b a e), ∑ q : Fin (N.N a c g),
        R a b e i p * P.F b a c d ⟨e, p, j⟩ ⟨g, q, o⟩ * R a c g q n
  /-- The reverse hexagon equation (Kitaev, Fig. 20), for
  $`(f,k,l) : \operatorname{Right}(a, b, c, d)`, $`n : \operatorname{Fin}(N_{ca}^g)` and
  $`o : \operatorname{Fin}(N_{gb}^d)`. -/
  hexagon_reverse : ∀ (a b c d f g : ι) (k : Fin (N.N b c f)) (l : Fin (N.N a f d))
    (n : Fin (N.N c a g)) (o : Fin (N.N g b d)),
    ∑ e : ι, ∑ i : Fin (N.N a b e), ∑ j : Fin (N.N e c d), ∑ m : Fin (N.N c e d),
        P.Finv a b c d ⟨f, k, l⟩ ⟨e, i, j⟩ * R e c d j m * P.Finv c a b d ⟨e, i, m⟩ ⟨g, n, o⟩ =
      ∑ p : Fin (N.N c b f), ∑ q : Fin (N.N a c g),
        R b c f k p * P.Finv a c b d ⟨f, p, l⟩ ⟨g, q, o⟩ * R a c g q n

namespace RSymbols

variable {K : Type v} [CommSemiring K] {N : FusionRules ι} {P : FSymbols K N}

/-- The inverse R-matrix is the only left inverse of the R-matrix. -/
theorem Rinv_eq_of_mul_eq_one (Q : RSymbols P) {a b c : ι}
    {M : Matrix (Fin (N.N b a c)) (Fin (N.N a b c)) K} (h : M * Q.R a b c = 1) :
    Q.Rinv a b c = M := by
  rw [← Matrix.one_mul (Q.Rinv a b c), ← h, Matrix.mul_assoc, Q.R_mul_Rinv, Matrix.mul_one]

/-- R-symbols are determined by their R-matrices. -/
@[ext]
theorem ext {Q Q' : RSymbols P} (h : Q.R = Q'.R) : Q = Q' := by
  have hinv : Q'.Rinv = Q.Rinv := by
    funext a b c
    exact Q'.Rinv_eq_of_mul_eq_one (by rw [← h, Q.Rinv_mul_R])
  cases Q
  cases Q'
  cases h
  cases hinv
  rfl

/-- Over equal F-symbols, equality of the {name}`R` matrices implies equality after transport. -/
theorem cast_eq_of_R_eq (Q : RSymbols P) {P' : FSymbols K N} {Q' : RSymbols P'}
    (h : P = P') (hR : Q.R = Q'.R) : cast (congrArg RSymbols h) Q = Q' := by
  subst P'
  exact RSymbols.ext hR

end RSymbols

end TauCeti
