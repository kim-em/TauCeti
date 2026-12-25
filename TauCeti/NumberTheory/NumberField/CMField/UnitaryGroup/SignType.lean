/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.EllipticSimilitude
public import TauCeti.LinearAlgebra.Matrix.Charpoly.SignPolynomial
public import TauCeti.RingTheory.Polynomial.RootEnumeration
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Sign types of frames with an elliptic similitude

Let $`E` be a CM field with a CM type $`\Phi`, write $`\Phi_w` for the embedding of $`\Phi` above
the infinite place $`w`, and let $`A` be a commutative $`E`-algebra with an involution compatible
with complex conjugation on $`E`, such as the finite adeles of $`E`. For a matrix $`y` over $`E`,
the complex roots of the characteristic polynomial of $`y` under $`\Phi_w` are numbered once and for
all by the index type $`n` ({name}`Polynomial.rootEnumeration`). For signs
$`\varepsilon_w : n \to \operatorname{SignType}`, the _sign polynomial_
$`\operatorname{signPolynomial}(\Phi_w, y, \varepsilon_w)` is the Lagrange interpolation polynomial
of the values $`\varepsilon_w i` at the numbered roots; when $`y` is an elliptic similitude these
roots are distinct, so it takes the value $`\varepsilon_w i` at the $`i`-th root.

A pair $`(y, x)` with $`x \in \operatorname{GL}_n(A)` has _type_ $`(\varepsilon, \nu, F)`
({forward}`Matrix.HasSignType`), for signs $`\varepsilon = (\varepsilon_w)`, $`\nu \in \mathbb{Q}`
and a set $`F` of matrices over $`A`, if for some matrix $`\beta` over $`E`: $`y` is an elliptic
similitude of $`\beta` with multiplier $`\nu` ({name}`Matrix.IsEllipticSimilitude`); the Gram matrix
$`x^{\mathsf{H}} \cdot \beta \cdot x` of $`\beta` in the frame $`x` lies in $`F`; and at each
infinite place $`w`, the complex form $`\beta^{\Phi_w} \cdot p_w(y^{\Phi_w})` is positive definite,
$`p_w` being the sign polynomial of $`\varepsilon_w`. In an eigenbasis of $`y^{\Phi_w}` in which
$`\beta^{\Phi_w}` is diagonal, this says that the diagonal entry of $`\beta^{\Phi_w}` at the
eigenvector of the $`i`-th root has the sign $`\varepsilon_w i`.

The signs are changed by moving the frame. Let $`\delta` be a polynomial over $`E` whose value at
the $`i`-th root under $`\Phi_w` has the sign $`\eta_w i`, so that $`\delta(y)` is invertible
({name}`Matrix.isUnit_aeval_iff_forall_eval_rootEnumeration_ne_zero`). Replacing $`\beta` by
$`\beta \cdot \delta(y)` keeps $`y` an elliptic similitude with multiplier $`\nu`, and multiplies
the signs at the roots by $`\eta`
({forward}`Matrix.IsEllipticSimilitude.posDef_map_mul_aeval_signPolynomial_mul_iff`). If moreover
polynomials $`c` over $`E` and $`g` over $`A` satisfy $`X \cdot c \equiv \nu` and
$`(\operatorname{conj}(g))(c) \cdot g \equiv \delta` modulo the characteristic polynomial of $`y`,
where $`\operatorname{conj}(g)` has the conjugated coefficients of $`g`, then $`g(y)` is invertible
({name (scope := "TauCeti.LinearAlgebra.Matrix.Charpoly.CayleyHamilton")}`Matrix.isUnit_aeval_map_of_dvd`,
with $`p = (\operatorname{conj}(g))(c)`) and the Gram matrix of $`\beta` in the frame
$`g(y) \cdot x` is that of $`\beta \cdot \delta(y)` in the frame $`x`
({name}`Matrix.conjTranspose_aeval_mul_map_mul_aeval_eq_map_mul_aeval`). Hence $`(y, x)` has type
$`(\varepsilon \cdot \eta, \nu, F)` if and only if $`(y, g(y) \cdot x)` has type
$`(\varepsilon, \nu, F)` ({forward}`Matrix.hasSignType_mul_iff_hasSignType_mul`). As $`g(y)` is a
polynomial in $`y`, it commutes with every matrix commuting with $`y`
({name}`Matrix.aeval_mul_eq_mul_aeval`).

For $`A` the finite adeles, class field theory of the CM field $`E[X]/(P)`, $`P` the characteristic
polynomial, supplies $`\delta`, $`c` and $`g`: $`\delta` and $`g` represent an element $`a` with the
prescribed signs at the infinite places, provided these signs have product $`1` over the infinite
places of $`E[X]/(P)`, and a finite idele $`u^{-1}` with {forward_lean}`a * u * ū = 1`, and $`c`
represents the conjugate of the root of $`P`. This is how the signs of an elliptic similitude at the
infinite places are changed by a finite adelic frame in the comparison of traces between unitary
groups.

## Main definitions

* {forward}`Matrix.HasSignType` y x Φ ε ν F: the pair $`(y, x)` has type $`(\varepsilon, \nu, F)`.

## Main results

* {forward}`Matrix.HasSignType.irreducible_charpoly`,
  {forward}`Matrix.HasSignType.star_mul_self_of_mem_roots`: a matrix with a sign type has an
  irreducible characteristic polynomial whose complex roots $`r` satisfy
  $`\operatorname{star}(r) \cdot r = \nu`.
* {forward}`Matrix.IsEllipticSimilitude.posDef_map_mul_aeval_signPolynomial_mul_iff`: changing the
  form by $`\delta(y)` multiplies the signs by those of $`\delta` at the roots.
* {forward}`Matrix.hasSignType_mul_iff_hasSignType_mul`: *change of signs*, $`(y, x)` has type
  $`(\varepsilon \cdot \eta, \nu, F)` if and only if $`(y, g(y) \cdot x)` has type
  $`(\varepsilon, \nu, F)`.

## Provenance

The definitions and the change of signs follow the shorter formal proof of the ShortGRH family,
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
[src/Lib/Adelic/TraceFormula/ChangingSigns.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Adelic/TraceFormula/ChangingSigns.lean)
(the source's sign-type definition (here {forward}`Matrix.HasSignType`), its lemmas on how
multiplying the form by $`\delta(y)` changes its signs at an infinite place, that the Gram matrix
in the frame $`g(y)` is $`\beta \delta(y)`, and that a polynomial over the finite adeles shifts
the sign type); the formal proofs here are written independently.
-/

public section

open Polynomial NumberField Finset
open scoped ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]
  {A : Type*} [CommRing A] [StarRing A] [Algebra E A]

/-- A pair $`(y, x)`, with {lean}`y` a matrix over the CM field {lean}`E` and {lean}`x` an
invertible matrix over a commutative {lean}`E`-algebra {lean}`A` with involution, *has type
$`(\varepsilon, \nu, F)`* for the CM type {lean}`Φ`, signs
$`\varepsilon(w) : n \to \operatorname{SignType}` at the infinite places $`w`, $`\nu \in \mathbb{Q}`
and a set {lean}`F` of matrices over {lean}`A`, if there is a matrix $`\beta` over {lean}`E` such
that {lean}`y` is an elliptic similitude of $`\beta` with multiplier {lean}`ν`, the Gram matrix
$`x^{\mathsf{H}} \cdot \beta \cdot x` lies in {lean}`F`, and at every infinite place $`w` the
complex form $`\beta^{\Phi_w} \cdot p_w(y^{\Phi_w})` is positive definite, $`p_w` the sign
polynomial of $`\varepsilon w` at the embedding $`\Phi_w` of {lean}`Φ` above $`w`. -/
def HasSignType (y : Matrix n n E) (x : GL n A) (Φ : TauCeti.CMType E)
    (ε : InfinitePlace E → n → SignType) (ν : ℚ) (F : Set (Matrix n n A)) : Prop :=
  ∃ β : Matrix n n E, y.IsEllipticSimilitude β ν ∧
    (x : Matrix n n A)ᴴ * β.map (algebraMap E A) * x ∈ F ∧
    ∀ w : InfinitePlace E, (β.map (Φ.embedding w) *
      aeval (y.map (Φ.embedding w)) (signPolynomial (Φ.embedding w) y (ε w))).PosDef

/-- The defining property of {name}`Matrix.HasSignType`. -/
theorem hasSignType_iff {y : Matrix n n E} {x : GL n A} {Φ : TauCeti.CMType E}
    {ε : InfinitePlace E → n → SignType} {ν : ℚ} {F : Set (Matrix n n A)} :
    y.HasSignType x Φ ε ν F ↔ ∃ β : Matrix n n E, y.IsEllipticSimilitude β ν ∧
      (x : Matrix n n A)ᴴ * β.map (algebraMap E A) * x ∈ F ∧
      ∀ w : InfinitePlace E, (β.map (Φ.embedding w) *
        aeval (y.map (Φ.embedding w)) (signPolynomial (Φ.embedding w) y (ε w))).PosDef :=
  Iff.rfl

/-- A matrix {lean}`y` with a sign type has an irreducible characteristic polynomial. -/
theorem HasSignType.irreducible_charpoly {y : Matrix n n E} {x : GL n A} {Φ : TauCeti.CMType E}
    {ε : InfinitePlace E → n → SignType} {ν : ℚ} {F : Set (Matrix n n A)}
    (h : y.HasSignType x Φ ε ν F) : Irreducible y.charpoly := by
  obtain ⟨_, hβ, -⟩ := hasSignType_iff.1 h
  exact hβ.irreducible_charpoly

/-- If $`(y, x)` has type $`(\varepsilon, \nu, F)`, every complex root {lean}`r` of the
characteristic polynomial of {lean}`y` under every complex embedding of {lean}`E` satisfies
{lean}`star r * r = ν`. -/
theorem HasSignType.star_mul_self_of_mem_roots {y : Matrix n n E} {x : GL n A}
    {Φ : TauCeti.CMType E} {ε : InfinitePlace E → n → SignType} {ν : ℚ} {F : Set (Matrix n n A)}
    (h : y.HasSignType x Φ ε ν F) :
    ∀ φ : E →+* ℂ, ∀ r ∈ (y.charpoly.map φ).roots, star r * r = (ν : ℂ) := by
  obtain ⟨_, hβ, -⟩ := hasSignType_iff.1 h
  exact hβ.star_mul_self_of_mem_roots

variable {y β : Matrix n n E} {ν : ℚ}

/-- *Changing the form by $`\delta(y)` multiplies the signs by those of {lean}`δ`.* Let {lean}`y` be
an elliptic similitude of {lean}`β` and {lean}`φ` a complex embedding, and let {lean}`δ` be a
polynomial over {lean}`E` whose value at the $`i`-th complex root of the characteristic polynomial
of {lean}`y` under {lean}`φ` has the sign $`\eta i`, that is
$`0 < \eta(i) \cdot \delta^{\varphi}(r_i)`. Then
$`(\beta \cdot \delta(y))^{\varphi} \cdot p_{\varepsilon \cdot \eta}(y^{\varphi})` is positive
definite if and only if $`\beta^{\varphi} \cdot p_{\varepsilon}(y^{\varphi})` is, where
$`p_{\varepsilon}` is the sign polynomial of {lean}`ε`. -/
theorem IsEllipticSimilitude.posDef_map_mul_aeval_signPolynomial_mul_iff
    (h : y.IsEllipticSimilitude β ν) (φ : E →+* ℂ) {δ : E[X]} {η : n → SignType}
    (hη : ∀ i, 0 < (η i : ℂ) * (δ.map φ).eval ((y.charpoly.map φ).rootEnumeration ℂ n i))
    (ε : n → SignType) :
    ((β * aeval y δ).map φ * aeval (y.map φ) (signPolynomial φ y (ε * η))).PosDef ↔
      (β.map φ * aeval (y.map φ) (signPolynomial φ y ε)).PosDef := by
  set r := (y.charpoly.map φ).rootEnumeration ℂ n
  obtain ⟨P, d, b, hP, hb, -⟩ := h.exists_mul_eq_mul_diagonal φ
  rw [Matrix.map_mul, ← aeval_map, Matrix.mul_assoc, ← map_mul, posDef_mul_aeval_iff hP hb,
    posDef_mul_aeval_iff hP hb]
  refine forall_congr' fun i ↦ ?_
  -- The eigenvalue `d i` is the `j`-th numbered root for some `j`.
  obtain ⟨j, hj⟩ : d i ∈ Set.range r := by
    have hroot := mem_roots_charpoly_of_mul_eq_mul_diagonal hP i
    rw [charpoly_map, mem_roots ((charpoly_monic y).map φ).ne_zero] at hroot
    rw [(isRootEnumeration_rootEnumeration_charpoly_map (IsAlgClosed.splits _)).range_eq_rootSet,
      mem_rootSet_of_ne ((charpoly_monic y).map φ).ne_zero, coe_aeval_eq_eval]
    exact hroot
  have hsep := h.separable_charpoly
  rw [← hj, eval_mul, eval_signPolynomial_rootEnumeration hsep.map,
    eval_signPolynomial_rootEnumeration hsep.map, Pi.mul_apply, SignType.coe_mul]
  -- `b * (δ(r_j) * (ε_j * η_j)) = (η_j * δ(r_j)) * (b * ε_j)`, and `η_j * δ(r_j) > 0`.
  have hcomm : b i * ((δ.map φ).eval (r j) * ((ε j : ℂ) * (η j : ℂ))) =
      ((η j : ℂ) * (δ.map φ).eval (r j)) * (b i * (ε j : ℂ)) := by ring
  rw [hcomm]
  exact mul_pos_iff_of_pos_left (hη j)

/-- *Change of signs.* Let {lean}`y` be a matrix over the CM field {lean}`E`, {lean}`η` signs at the
infinite places and {lean}`δ` a polynomial over {lean}`E` whose value at the $`i`-th complex root of
the characteristic polynomial of {lean}`y` under the embedding $`\Phi_w` of the CM type above $`w`
has the sign $`\eta w i`. Let {lean}`c` be a polynomial over {lean}`E` with $`X \cdot c \equiv \nu`
modulo the characteristic polynomial of {lean}`y`, and {lean}`g` a polynomial over {lean}`A` with
$`(\operatorname{conj}(g))(c) \cdot g \equiv \delta` modulo its image in $`A[X]`, where
$`\operatorname{conj}(g)` has the conjugated coefficients of {lean}`g`. For an invertible matrix
{lean}`U` over {lean}`A` equal to $`g(y)` (such a {lean}`U` exists by
{name}`Matrix.isUnit_aeval_iff_forall_eval_rootEnumeration_ne_zero` and
{name (scope := "TauCeti.LinearAlgebra.Matrix.Charpoly.CayleyHamilton")}`Matrix.isUnit_aeval_map_of_dvd`),
the pair $`(y, x)` has type $`(\varepsilon \cdot \eta, \nu, F)` if and only if $`(y, U \cdot x)` has
type $`(\varepsilon, \nu, F)`. -/
theorem hasSignType_mul_iff_hasSignType_mul [StarModule E A] {Φ : TauCeti.CMType E}
    {η : InfinitePlace E → n → SignType} {δ c : E[X]} {g : A[X]}
    (hη : ∀ w i, 0 < (η w i : ℂ) * (δ.map (Φ.embedding w)).eval
      ((y.charpoly.map (Φ.embedding w)).rootEnumeration ℂ n i))
    (hc : y.charpoly ∣ X * c - C (ν : E))
    (hg : y.charpoly.map (algebraMap E A) ∣
      (g.map (starRingEnd A)).comp (c.map (algebraMap E A)) * g - δ.map (algebraMap E A))
    {U : GL n A} (hU : (U : Matrix n n A) = aeval (y.map (algebraMap E A)) g)
    (ε : InfinitePlace E → n → SignType) (F : Set (Matrix n n A)) (x : GL n A) :
    y.HasSignType x Φ (ε * η) ν F ↔ y.HasSignType (U * x) Φ ε ν F := by
  let w : InfinitePlace E := .mk (Classical.choice inferInstance)
  have hδ : IsUnit (aeval y δ) := isUnit_aeval_of_mul_eval_pos (IsAlgClosed.splits _) (hη w)
  -- The form `β` for `(y, U * x)` corresponds to the form `β * δ(y)` for `(y, x)`.
  refine (hδ.unit.mulRight.exists_congr fun β ↦ ?_).symm
  rw [Units.mulRight_apply, IsUnit.unit_spec, isEllipticSimilitude_mul_aeval_iff hδ]
  refine and_congr_right fun h ↦ and_congr ?_ (forall_congr' fun w ↦
    (h.posDef_map_mul_aeval_signPolynomial_mul_iff _ (hη w) (ε w)).symm)
  have hν : IsLeftRegular (ν : E) :=
    (IsRegular.of_ne_zero (Rat.cast_ne_zero.2 h.multiplier_ne_zero)).left
  -- The Gram matrix of `β` in the frame `U * x` is that of `β * δ(y)` in the frame `x`.
  have hframe : ((U * x : GL n A) : Matrix n n A)ᴴ * β.map (algebraMap E A) * (U * x : GL n A) =
      (x : Matrix n n A)ᴴ * (β * aeval y δ).map (algebraMap E A) * x := by
    rw [Units.val_mul, conjTranspose_mul, hU,
      ← conjTranspose_aeval_mul_map_mul_aeval_eq_map_mul_aeval hν h.conjTranspose_mul_mul hc hg]
    simp only [Matrix.mul_assoc]
  rw [hframe]

end Matrix
