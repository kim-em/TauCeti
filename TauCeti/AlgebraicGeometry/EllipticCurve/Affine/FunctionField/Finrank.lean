/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.Relrank
public import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.IntermediateField.FieldRange
import scripts.DocRoles

set_option doc.verso true

/-!
# Rank two over a Weierstrass curve's rational parameter

Mathlib gives the coordinate ring $`R[W]` a power basis $`\{1, Y\}` over $`R[X]`, and defines the
total fraction ring $`R(W)` as its fraction ring. Its rank over any fraction ring of $`R[X]` acting
through a compatible scalar tower is two, for any nontrivial commutative base ring $`R`. The rank
and finite-dimensionality results require only a module action of the fraction ring. Over an
integral domain these fraction rings are fields. The algebra structure for that pair is Mathlib's
{name}`FractionRing.liftAlgebra`, which is not a general instance because it collides with the
identity structure on {name}`FractionRing` of $`R[X]` itself. This file exports the specialized
action as an instance. Over a field $`F`, it also computes the degree above the copy of the rational
function field that sits inside $`F(W)` as an intermediate field.

## Main results

* {forward}`WeierstrassCurve.Affine.moduleFinite_coordinateRing`: the coordinate ring is a finite
  $`R[X]`-module — the companion of Mathlib's {name}`Module.Free` instance, which Mathlib has only
  as a lemma, so instance search cannot reach it.
* {forward}`WeierstrassCurve.Affine.finrank_coordinateRing`: the coordinate ring's
  {name}`Module.finrank` over $`R[X]` is two, over any nontrivial commutative base ring.
* {forward}`WeierstrassCurve.Affine.algebraFractionRingFunctionField`: the $`R(x)`-algebra structure
  on $`R(W)`, over any integral domain. Exporting it is enough to bring Mathlib's own
  {name}`FractionRing.liftAlgebra` API to bear on this pair — the tower
  $`R[X] \subseteq R(x) \subseteq R(W)` is then found by instance search, and the induced map is
  {name}`FractionRing.algebraMap_liftAlgebra` applied to $`R[X]` and $`W`'s
  {name}`WeierstrassCurve.Affine.FunctionField`; neither needs restating here.
* {forward}`WeierstrassCurve.Affine.finrank_functionField`: $`[R(W) : L] = 2` for any commutative
  fraction ring $`L` of $`R[X]` acting through the polynomial-ring scalar tower — so it serves
  {name}`RatFunc` of $`R` as well as {name}`FractionRing` of $`R[X]` when $`R` is a field.
* {forward}`WeierstrassCurve.Affine.finiteDimensional_functionField`: the extension is
  finite-dimensional over any fraction field $`L` of $`R[X]`, which {name}`Module.finrank` $`= 2`
  does not give by instance search.
* {forward}`WeierstrassCurve.Affine.isFunctionField`: {name}`WeierstrassCurve.Affine.FunctionField`
  of $`W` is an algebraic function field of one variable over $`F`.
* {forward}`WeierstrassCurve.Affine.ratFuncRange`: the copy of the rational function field $`F(x)`
  inside $`F(W)`, as an {name}`IntermediateField`. Its API is
  {forward (full := WeierstrassCurve.Affine.ratFuncRange_eq_map)}`ratFuncRange_eq_map`, the defining
  equation in the {name}`IntermediateField.map` of $`\top` form that {name}`IntermediateField.map`
  lemmas consume, and
  {forward (full := WeierstrassCurve.Affine.mem_ratFuncRange)}`mem_ratFuncRange`, the membership
  characterisation; the body is not exposed, so those two lemmas are the interface.
* {forward}`WeierstrassCurve.Affine.finrank_ratFuncRange`: $`[F(W) : F(x)] = 2` for that copy. This
  is the degree above a subfield of $`F(W)` rather than above an abstract $`L`, which is what any
  argument comparing two subfields of $`F(W)` — a tower, or a relative degree — needs; the two are
  related by {name}`AlgHom.finrank_fieldRange`, since the copy and {name}`RatFunc` of $`F` are
  isomorphic as fields acting on $`F(W)`.
* {forward}`WeierstrassCurve.Affine.relfinrank_map_ratFuncRange_fieldRange`: mapping the pair
  $`F(x) \subseteq F(W)` along a function-field embedding preserves its relative degree two.
* {forward}`WeierstrassCurve.Affine.finrank_map_ratFuncRange`: consequently the image of $`F(x)`
  sits twice the degree of the image of $`F(W)` below the target.

The degree is useful in function-field towers, such as $`K(W) \supseteq K(x) \supseteq K(x^q)` when
computing the degree of Frobenius. It follows from Mathlib's {name}`IsFractionRing.finrank_eq`: $`L`
and $`R(W)` are fraction rings of $`R[X]` and $`R[W]`, so their ranks agree, without algebraicity,
finiteness or base-change hypotheses.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], II.2.

## Provenance

Ported from the AINTLIB HasseWeil project ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0,
[dev/hasse-weil @ 513e83879e2f][AINTLIB-513e838]),
[HasseWeil/FrobeniusIsogeny.lean][FrobeniusIsogeny]: the declarations
[coordinateRing\_finite][FrobeniusIsogeny-107],
[finrank\_coordinateRing\_eq\_two][FrobeniusIsogeny-112], its anonymous {name}`Algebra`
structure of {name}`FractionRing` of $`K[X]` on $`K(W)` instance, and its function-field rank-two
lemma (ported as {forward}`WeierstrassCurve.Affine.finrank_functionField`).
{forward (full := WeierstrassCurve.Affine.finiteDimensional_functionField)}`finiteDimensional_functionField`
is not in the source.

Changes from the source. They are stated there inside a file that also builds the Frobenius isogeny;
here they are separated out, since the degree of $`R(W)` over the rational function field is a fact
about the curve and not about any isogeny. The source states everything over a field; here both rank
computations need only a nontrivial commutative base ring, and the degree is stated over an
arbitrary commutative fraction ring of $`R[X]` rather than over {name}`FractionRing` of $`R[X]`
alone. The canonical fraction-field algebra instance still assumes an integral domain, while
finiteness over a field $`L` needs no separate domain or nontriviality hypothesis on $`R`.

The source's remaining declarations are *not* ported, each being reachable without them: its
{name}`Module` structure of $`K[W]` over $`K[X]`, {name}`IsScalarTower` instance for $`K[X]`,
$`K(x)`, $`K(W)`, {name}`Algebra.IsIntegral` instance of $`K[W]` over $`K[X]` and two
{name}`FaithfulSMul` instances are all found by instance search (the source's injectivity lemma for
the polynomial algebra map is now an instance in Mathlib's affine point file, and Mathlib has
{name}`FaithfulSMul.algebraMap_injective`); and its base-change lemma from the coordinate ring to
the function field, with the two private localization instances beneath it, is not needed at all —
Mathlib's {name}`IsFractionRing.finrank_eq` states the degree equality outright, and Mathlib has
deprecated its own base-change-flavoured version in favour of it.

{forward (full := WeierstrassCurve.Affine.toAlgHom_ratFuncX)}`toAlgHom_ratFuncX` and
{forward (full := WeierstrassCurve.Affine.relfinrank_map_ratFuncRange_fieldRange)}`relfinrank_map_ratFuncRange_fieldRange`
are *not* ported: the first names the affine coordinate inside the copy of the rational function
field, and the second is the {name}`IntermediateField.relfinrank_map_map` transport of
{forward (full := WeierstrassCurve.Affine.finrank_ratFuncRange)}`finrank_ratFuncRange`, which the
source has only in the specialised form of a degree lemma over the Frobenius image.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
[FrobeniusIsogeny]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/FrobeniusIsogeny.lean
[FrobeniusIsogeny-107]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/FrobeniusIsogeny.lean#L107
[FrobeniusIsogeny-112]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/FrobeniusIsogeny.lean#L112
-/

public section

open Polynomial

open scoped nonZeroDivisors

namespace WeierstrassCurve.Affine

section CommRing

variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)

/-- *The coordinate ring is a finite $`R[X]`-module.* -/
-- Mathlib registers `Module.Free R[X] R[W]` off the same basis (`Affine/Point.lean`) but not
-- `Module.Finite`, which it has only as the lemma `Polynomial.Monic.finite_adjoinRoot`; instance
-- search cannot reach a lemma. Its consumers in this repository are the two Dedekind theorems of
-- `Affine/CoordinateRing.lean` and `isIntegral_pullback_of_isIntegral_X` in
-- `Isogeny/FunctionField.lean`, each of which used to re-derive it from the basis by hand.
instance moduleFinite_coordinateRing : Module.Finite R[X] W.CoordinateRing :=
  .of_basis (CoordinateRing.basis W)

/-- The coordinate ring has rank two over $`R[X]` for any nontrivial commutative base ring. -/
@[simp]
lemma finrank_coordinateRing [Nontrivial R] :
    Module.finrank R[X] W.CoordinateRing = 2 :=
  (Module.finrank_eq_card_basis (CoordinateRing.basis W)).trans (Fintype.card_fin 2)

/-- The total fraction ring of the coordinate ring has rank two over any fraction ring {lean}`L` of
$`R[X]` acting through a compatible scalar tower; a module structure suffices. When {lean}`R` is an
integral domain, this says that the function field is a quadratic extension of the rational
function field. -/
@[simp]
theorem finrank_functionField [Nontrivial R] (L : Type*) [CommRing L] [Algebra R[X] L]
    [IsFractionRing R[X] L] [Module L W.FunctionField] [IsScalarTower R[X] L W.FunctionField] :
    Module.finrank L W.FunctionField = 2 := by
  -- `L` and `R(W)` are fraction rings of `R[X]` and `R[W]`, so their degrees agree.
  rw [IsFractionRing.finrank_eq R[X] L W.CoordinateRing W.FunctionField, finrank_coordinateRing]

/-- The function field is finite-dimensional over any fraction field of $`R[X]`.
{name}`Module.finrank` $`= 2` does not give this by instance search, and downstream
norm/trace/separability arguments need it. -/
instance finiteDimensional_functionField (L : Type*) [Field L] [Algebra R[X] L]
    [IsFractionRing R[X] L] [Module L W.FunctionField] [IsScalarTower R[X] L W.FunctionField] :
    FiniteDimensional L W.FunctionField := by
  have : Nontrivial R := ((algebraMap R[X] L).comp C).domain_nontrivial
  exact .of_finrank_pos (by simp)

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] (W : WeierstrassCurve.Affine R)

/-- The action of $`R(x)` on $`R(W)` obtained by extending the polynomial-ring action to
fractions. It supplies the scalar tower $`R[X] \subseteq R(x) \subseteq R(W)`. -/
noncomputable instance algebraFractionRingFunctionField :
    Algebra (FractionRing R[X]) W.FunctionField :=
  FractionRing.liftAlgebra R[X] W.FunctionField

end Domain

section Field

open scoped RatFunc

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

/-- *The function field of a Weierstrass curve is an algebraic function field of one variable*
over the base field, the affine coordinate $`x` being a rational parameter: $`F(W) / F(x)` is
finite, of degree two.

This is what makes the general theory of places, divisors and degrees applicable to a Weierstrass
curve. -/
theorem isFunctionField : TauCeti.IsFunctionField F W.FunctionField :=
  TauCeti.isFunctionField_iff_functionField.2
    (inferInstanceAs (FiniteDimensional (RatFunc F) W.FunctionField))

/-- The image of the rational function field $`F(x)` inside the function field $`F(W)`. -/
noncomputable def ratFuncRange : IntermediateField F W.FunctionField :=
  (IsScalarTower.toAlgHom F (RatFunc F) W.FunctionField).fieldRange

/-- The copy of the rational function field inside $`F(W)` is the image of all of $`F(x)`. This is
the defining equation of {name}`ratFuncRange`, in the form that carries it along
{name}`IntermediateField.map` lemmas. -/
theorem ratFuncRange_eq_map :
    ratFuncRange W = (⊤ : IntermediateField F (RatFunc F)).map
      (IsScalarTower.toAlgHom F (RatFunc F) W.FunctionField) :=
  AlgHom.fieldRange_eq_map _

/-- The affine coordinate of {lean}`W`, read as the image of the rational function {name}`X`. -/
@[simp]
theorem toAlgHom_ratFuncX :
    IsScalarTower.toAlgHom F (RatFunc F) W.FunctionField _root_.RatFunc.X =
      algebraMap F[X] W.FunctionField X := by
  rw [IsScalarTower.toAlgHom_apply, ← _root_.RatFunc.algebraMap_X,
    ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) W.FunctionField]

/-- An element of $`F(W)` lies in the copy of the rational function field exactly when it is the
image of a rational function. -/
@[simp]
theorem mem_ratFuncRange {z : W.FunctionField} :
    z ∈ ratFuncRange W ↔
      ∃ r : RatFunc F, IsScalarTower.toAlgHom F (RatFunc F) W.FunctionField r = z :=
  AlgHom.mem_fieldRange

/-- *$`[F(W) : F(x)] = 2`*, for the copy of the rational function field inside $`F(W)`: the $`L`
equal to {name}`RatFunc` of $`F` case of {name}`finrank_functionField`, transported along the
embedding by {name}`AlgHom.finrank_fieldRange`. -/
@[simp]
theorem finrank_ratFuncRange : Module.finrank (ratFuncRange W) W.FunctionField = 2 :=
  ((IsScalarTower.toAlgHom F (RatFunc F) W.FunctionField).finrank_fieldRange
    fun z ↦ (IsScalarTower.toAlgHom_apply F (RatFunc F) W.FunctionField z).symm).trans
      (finrank_functionField W (RatFunc F))

/-- *The image of $`F(W)` has degree two over the image of $`F(x)`.* Mapping the pair
$`F(x) \subseteq F(W)` along a function-field embedding preserves its relative degree. -/
@[simp]
theorem relfinrank_map_ratFuncRange_fieldRange {M : Type*} [Field M] [Algebra F M]
    (f : W.FunctionField →ₐ[F] M) :
    IntermediateField.relfinrank ((ratFuncRange W).map f) f.fieldRange = 2 := by
  rw [AlgHom.fieldRange_eq_map, IntermediateField.relfinrank_map_map,
    IntermediateField.relfinrank_top_right, finrank_ratFuncRange]

/-- *The image of $`F(x)` sits twice the degree of the image of $`F(W)` below the target*, the
bottom step of the tower having relative degree $`2`. It converts a degree over the image of $`F(W)`
into one over a rational subfield. -/
@[simp]
theorem finrank_map_ratFuncRange {M : Type*} [Field M] [Algebra F M]
    (f : W.FunctionField →ₐ[F] M) :
    Module.finrank ((ratFuncRange W).map f) M = 2 * Module.finrank f.fieldRange M := by
  have hle : (ratFuncRange W).map f ≤ f.fieldRange := by
    rw [AlgHom.fieldRange_eq_map]
    exact IntermediateField.map_mono _ le_top
  rw [← IntermediateField.relfinrank_mul_finrank_top hle, relfinrank_map_ratFuncRange_fieldRange]

end Field

end WeierstrassCurve.Affine

end
