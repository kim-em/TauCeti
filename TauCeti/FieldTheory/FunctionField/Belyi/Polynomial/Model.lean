/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Belyi.Model.Basic
public import TauCeti.FieldTheory.FunctionField.Belyi.Polynomial.Bundled
import TauCeti.Algebra.Polynomial.Belyi
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial Belyi pairs are defined over the field of their coefficients

A polynomial $`q' \in k[X]` of positive degree whose critical values lie in $`\{0, 1\}` defines the
algebraic Belyi pair {forward}`TauCeti.AlgebraicBelyiPair.ofPolynomial` applied to $`q'`: the
rational function field $`k(x)` over $`k(t)`, with $`t = q'(x)`. If the coefficients of $`q'` lie in
a subfield $`K`, that is $`q'` is the image of some $`q \in K[X]` with the same property, then the
pair {forward}`TauCeti.AlgebraicBelyiPair.ofPolynomial` applied to $`q` over $`K` is a model of
{forward}`TauCeti.AlgebraicBelyiPair.ofPolynomial` applied to $`q'`
({forward}`TauCeti.AlgebraicBelyiPair.Model.ofPolynomial`): applying $`K \to k` to the coefficients
embeds $`K(x)` into $`k(x)`, fixing $`x` and hence $`t = q(x)`. So the class of
{forward}`TauCeti.AlgebraicBelyiPair.ofPolynomial` applied to $`q'` is defined over $`K`.

The two basic examples have rational coefficients, so they are defined over $`\mathbb{Q}` over every
field of characteristic zero: the power map $`t = x^n`, totally ramified over $`0` and $`\infty` and
unramified over $`1`, and the Chebyshev map $`t = 4 x (1 - x)`, of degree $`2`, unramified over $`0`
and ramified over $`1` and $`\infty`. These are the algebraic counterparts of the analytic Belyi
pairs $`z \mapsto z^n` and $`z \mapsto 4 z (1 - z)` on the Riemann sphere.

The Galois-side counterparts, that automorphisms of $`k` fixing the coefficients fix the class,
are proved directly from the coefficients in
{module -checked}`TauCeti.FieldTheory.FunctionField.Belyi.Polynomial.GaloisAction` and
{module -checked}`TauCeti.FieldTheory.FunctionField.Belyi.Polynomial.FieldOfModuli`, without models.

## Main definitions

* {forward}`TauCeti.AlgebraicBelyiPair.Model.ofPolynomial`: the model over $`K` of a polynomial
  Belyi pair whose polynomial has coefficients in $`K`.

## Main results

* {forward}`TauCeti.AlgebraicBelyiPair.IsoClass.isDefinedOver_mk_ofPolynomial`: the class of a
  polynomial Belyi pair is defined over every field containing the coefficients of its polynomial.
* {forward}`TauCeti.AlgebraicBelyiPair.IsoClass.isDefinedOver_mk_ofPolynomial_X_pow` and
  {forward}`TauCeti.AlgebraicBelyiPair.IsoClass.isDefinedOver_mk_ofPolynomial_C_four_mul_X_mul_one_sub_X`:
  the power map $`x^n` and the Chebyshev map $`4 x (1 - x)` are defined over $`\mathbb{Q}`.

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMS Student Texts 79, Cambridge University Press, 2012, Chapter 3, for fields of
  definition and fields of moduli of Belyi pairs.
* S. K. Lando and A. K. Zvonkin, _Graphs on Surfaces and Their Applications_, Encyclopaedia of
  Mathematical Sciences 141, Springer, 2004, §2.2, for Shabat polynomials and their fields of
  definition.
-/

public section

open Polynomial

universe u v

namespace TauCeti

namespace AlgebraicBelyiPair

variable {k : Type u} [Field k] [CharZero k]

/-! ### The model over the field of coefficients -/

section Model

variable {K : Type v} [Field K] [CharZero K] [Algebra K k]
  {q : K[X]} (hq : 0 < q.natDegree)
  (hcrit : ∀ (L : Type v) [Field L] [Algebra K L], q.criticalValues L ⊆ {0, 1})
  {q' : k[X]} (hq' : 0 < q'.natDegree)
  (hcrit' : ∀ (L : Type u) [Field L] [Algebra k L], q'.criticalValues L ⊆ {0, 1})
  (h : q.map (algebraMap K k) = q')

/-- The *coefficient map* $`K(x) \to k(x)` between the function fields of the polynomial Belyi pairs
{lean}`ofPolynomial q` over {lean}`K` and {lean}`ofPolynomial q'` over {lean}`k`: it applies
$`K \to k` to the coefficients of a rational function in the coordinate $`x`, and sends $`x` to
$`x`. It carries $`t` to $`t` when {lean}`q'` is the image of {lean}`q`
({forward}`TauCeti.AlgebraicBelyiPair.ofPolynomialMap_algebraMap_X`). -/
noncomputable def ofPolynomialMap : ofPolynomial q hq hcrit →+* ofPolynomial q' hq' hcrit' :=
  ((ofPolynomialEquiv q' hq' hcrit').symm : RatFunc k →+* _).comp <|
    (RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap K k))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (by simpa using Polynomial.map_injective _ (algebraMap K k).injective))).comp
      (ofPolynomialEquiv q hq hcrit : _ →+* RatFunc K)

/-- The coefficient map sends a polynomial $`p(x)` in the coordinate to $`p'(x)`, where $`p'` is the
image of {lean}`p` in $`k[X]`. -/
@[simp]
theorem ofPolynomialMap_aeval (p : K[X]) :
    ofPolynomialMap hq hcrit hq' hcrit' (aeval (ofPolynomialGen q hq hcrit) p) =
      aeval (ofPolynomialGen q' hq' hcrit') (p.map (algebraMap K k)) := by
  -- Pass to `K(X)`, where the coefficient map sends `p` to its image in `k[X]`, then come back.
  simp only [ofPolynomialMap, RingHom.comp_apply, RingHom.coe_coe, ← aeval_algHom_apply,
    ofPolynomialEquiv_ofPolynomialGen, RatFunc.aeval_X_left_eq_algebraMap,
    RatFunc.mapRingHom_algebraMap, coe_mapRingHom]
  simp only [← RatFunc.aeval_X_left_eq_algebraMap, ← aeval_algHom_apply, ofPolynomialEquiv_symm_X]

/-- The coefficient map fixes the coordinate $`x`. -/
@[simp]
theorem ofPolynomialMap_ofPolynomialGen :
    ofPolynomialMap hq hcrit hq' hcrit' (ofPolynomialGen q hq hcrit) =
      ofPolynomialGen q' hq' hcrit' := by
  simpa using ofPolynomialMap_aeval hq hcrit hq' hcrit' X

/-- The coefficient map applies $`K \to k` to the constants. -/
@[simp]
theorem ofPolynomialMap_algebraMap (c : K) :
    ofPolynomialMap hq hcrit hq' hcrit' (algebraMap K _ c) = algebraMap k _ (algebraMap K k c) := by
  simpa using ofPolynomialMap_aeval hq hcrit hq' hcrit' (C c)

include h in
/-- When {lean}`q'` is the image of {lean}`q`, the coefficient map carries $`t = q(x)` to
$`t = q'(x)`. -/
theorem ofPolynomialMap_algebraMap_X :
    ofPolynomialMap hq hcrit hq' hcrit' (algebraMap (RatFunc K) _ RatFunc.X) =
      algebraMap (RatFunc k) _ RatFunc.X := by
  rw [algebraMap_ofPolynomial_X, ofPolynomialMap_aeval, h, algebraMap_ofPolynomial_X]

/-- *A polynomial Belyi pair has a model over the field of its coefficients.* If $`q' \in k[X]` is
the image of $`q \in K[X]`, then the polynomial pair {lean}`ofPolynomial q` over {lean}`K`, the
rational function field $`K(x)` with $`t = q(x)`, is a model over {lean}`K` of the polynomial pair
{lean}`ofPolynomial q'` over {lean}`k`, through the coefficient map $`K(x) \to k(x)`. -/
@[expose, simps pair embedding]
noncomputable def Model.ofPolynomial : Model K (ofPolynomial q' hq' hcrit') :=
  have hq : 0 < q.natDegree := by rwa [← h, natDegree_map] at hq'
  { pair := AlgebraicBelyiPair.ofPolynomial q hq hcrit
    embedding := ofPolynomialMap hq hcrit hq' hcrit'
    embedding_algebraMap := ofPolynomialMap_algebraMap hq hcrit hq' hcrit'
    embedding_algebraMap_X := ofPolynomialMap_algebraMap_X hq hcrit hq' hcrit' h
    adjoin_range_embedding := by
      refine eq_top_iff.mpr ((adjoin_ofPolynomialGen q' hq' hcrit').symm.le.trans ?_)
      exact IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin k _
        ⟨_, ofPolynomialMap_ofPolynomialGen hq hcrit hq' hcrit'⟩) }

namespace IsoClass

include hcrit h in
/-- *A polynomial Belyi pair is defined over the field of its coefficients*: if $`q' \in k[X]` is
the image of $`q \in K[X]`, the class of {lean}`ofPolynomial q'` is defined over {lean}`K`. -/
theorem isDefinedOver_mk_ofPolynomial : (mk (ofPolynomial q' hq' hcrit')).IsDefinedOver K :=
  isDefinedOver_mk_iff.mpr ⟨Model.ofPolynomial hcrit hq' hcrit' h⟩

end IsoClass

end Model

/-! ### The power map and the Chebyshev map are defined over $`\mathbb{Q}` -/

namespace IsoClass

/-- *The power map is defined over $`\mathbb{Q}`*: the class of the polynomial Belyi pair $`t = x^n`
is defined over $`\mathbb{Q}`. -/
theorem isDefinedOver_mk_ofPolynomial_X_pow {n : ℕ} (hq : 0 < (X ^ n : k[X]).natDegree)
    (hcrit : ∀ (L : Type u) [Field L] [Algebra k L], (X ^ n : k[X]).criticalValues L ⊆ {0, 1}) :
    (mk (ofPolynomial (X ^ n) hq hcrit)).IsDefinedOver ℚ := by
  refine isDefinedOver_mk_ofPolynomial (q := X ^ n) (fun L _ _ ↦ ?_) hq hcrit (by simp)
  rw [← belyiPolynomial_zero_right]
  exact criticalValues_belyiPolynomial_subset L n 0

/-- *The Chebyshev map is defined over $`\mathbb{Q}`*: the class of the polynomial Belyi pair
$`t = 4 x (1 - x)` is defined over $`\mathbb{Q}`. -/
theorem isDefinedOver_mk_ofPolynomial_C_four_mul_X_mul_one_sub_X
    (hq : 0 < (C 4 * X * (1 - X) : k[X]).natDegree)
    (hcrit : ∀ (L : Type u) [Field L] [Algebra k L],
      (C 4 * X * (1 - X) : k[X]).criticalValues L ⊆ {0, 1}) :
    (mk (ofPolynomial (C 4 * X * (1 - X)) hq hcrit)).IsDefinedOver ℚ := by
  refine isDefinedOver_mk_ofPolynomial (q := C 4 * X * (1 - X)) (fun L _ _ ↦ ?_) hq hcrit
    (by simp)
  rw [← belyiPolynomial_one_one]
  exact criticalValues_belyiPolynomial_subset L 1 1

end IsoClass

end AlgebraicBelyiPair

end TauCeti
