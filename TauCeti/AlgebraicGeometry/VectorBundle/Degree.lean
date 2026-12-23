/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
public import TauCeti.AlgebraicGeometry.Cohomology.Skyscraper
public import TauCeti.AlgebraicGeometry.VectorBundle.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Curves.Finite
public import TauCeti.AlgebraicGeometry.VectorBundle.FreeSubsheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.VectorBundle
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Tensor
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Curves.Cohomology.VectorBundle
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of a vector bundle on a curve

Let $`X` be a scheme over a field $`k` and $`E` a finite locally free sheaf of constant rank $`r` on
$`X`. Its degree is

$`\deg E := \chi(X, E) - r \cdot \chi(X, \mathcal{O}_X)`,

where $`\chi(X, M) = \dim H^0(X, M) - \dim H^1(X, M)` is the degree-$`2` truncation
{name (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow)}`Scheme.Modules.eulerCharBelow`
applied to $`k`, $`X`, $`M` and $`2` of the Euler characteristic. On a proper scheme of dimension at
most one over $`k` this is the degree of $`E` in the sense of the Stacks Project, Definition 0AYR:
by Grothendieck vanishing $`H^1` is the top cohomology there, so the truncation is the full Euler
characteristic. As for
{name (full := TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree)}`InvertibleSheaf.eulerDegree`,
no hypothesis is needed to form the invariant, which takes junk values when the cohomology is
infinite-dimensional or does not vanish above degree one.

The degree is normalised by the trivial bundle, is additive in short exact sequences of vector
bundles (Stacks, Lemma 0AYS) and is unchanged by extension of the ground field (Stacks, Lemma 0B59).
In rank one it is the Euler-characteristic degree of a line bundle, and hence, on a proper integral
curve whose codimension-one local rings are discrete valuation rings,
$`\deg \mathcal{O}_X(D) = \Sigma_y D(y) [\kappa(y) : k]` for a Weil divisor $`D` (Stacks, Lemma
0AYY).

A modification $`0 \longrightarrow E_1 \longrightarrow E_2 \longrightarrow T \longrightarrow 0` of a
vector bundle by a subsheaf of the same rank changes the degree by $`\chi(X, T)`. For an elementary
modification, the kernel of a surjection of $`E_2` onto the skyscraper sheaf $`\kappa(x)_x` at a
point, this is the residue degree $`[\kappa(x) : k]`. When $`T` is the direct image of a sheaf on an
affine scheme with finitely many closed points, for instance a closed subscheme finite over $`k`,
tensoring with a vector bundle $`V` of rank $`s` multiplies $`\chi(X, T)` by $`s`
({name}`AlgebraicGeometry.Scheme.Hom.eulerCharBelow_tensor_pushforward`), so
$`\deg (V \otimes E) - s \cdot \deg E` is unchanged by such a modification of $`E`. On a scheme
locally of finite type over $`k` this applies to every quotient $`T` supported on finitely many
points, which is the direct image of a sheaf on its scheme-theoretic support, a closed subscheme
finite over $`k` ({name}`AlgebraicGeometry.Scheme.Modules.eulerCharBelow_tensor_of_finite_support`).
On a curve every quotient whose stalk at the generic point vanishes has finite support.

Twisting by a line bundle $`L` changes the degree by $`r \cdot \deg L`: on a proper integral curve,
possibly singular, $`\deg (E \otimes L) = \deg E + r \cdot \deg L`, the case of rank-one $`V` of
Stacks, Lemma 0AYX. Writing $`L` as a difference of effective Cartier divisors reduces this to
twisting by $`\mathcal{O}_X(-D)` for an effective Cartier divisor $`D`. There the exact sequence
$`0 \longrightarrow E(-D) \longrightarrow E \longrightarrow E|_D \longrightarrow 0` and the
triviality of $`E|_D` on the finite scheme $`D` give
$`\chi(E(-D)) = \chi(E) - r \cdot \dim_k \Gamma(D, \mathcal{O}_D)`
({name (full := AlgebraicGeometry.Scheme.IdealSheafData.eulerCharBelow_tensor_sheaf)}`Scheme.IdealSheafData.eulerCharBelow_tensor_sheaf`).

On a proper integral curve, possibly singular, the cohomology of a vector bundle is
finite-dimensional ({name}`AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper`) and
vanishes above degree one
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.subsingleton_cohomology_of_two_le_of_isCurveOver)}`FiniteLocallyFreeSheaf.FixedRank.subsingleton_cohomology_of_two_le_of_isCurveOver`),
so the degree is additive in short exact sequences there. On such a curve the degree of a tensor
product is $`\deg (V \otimes E) = r \cdot \deg V + s \cdot \deg E` for bundles $`V` and $`E` of
ranks $`s` and $`r` (Stacks, Lemma 0AYX). A twist $`E \otimes L` of $`E` by a line bundle contains
the trivial bundle $`\mathcal{O}_X^r` with finitely supported quotient
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.exists_mono_free_twist_finite_support)}`FiniteLocallyFreeSheaf.FixedRank.exists_mono_free_twist_finite_support`);
by the formula for tensoring modifications with finitely supported cokernel,
$`\deg (V \otimes E') - s \cdot \deg E'` takes the same value $`r \cdot \deg V` for
$`E' = E \otimes L` as for $`\mathcal{O}_X^r`, and twisting by $`L` changes both terms by
$`r s \cdot \deg L`.

Pullback along a finite flat morphism $`f : X \longrightarrow Y` of constant rank $`d` onto a proper
integral curve multiplies the degree of a vector bundle of rank one by $`d`
({name (full := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_finrank_eq)}`LineBundleClass.eulerDegree_pullback_of_finrank_eq`),
and when $`X` is integral and $`f` dominant, $`d` is the degree $`[K(X) : f^* K(Y)]` of the
extension of function fields (the rank-one case of Stacks, Lemma 0AYZ). When $`Y` is a proper
integral curve, possibly singular, the same holds in every rank: $`f` is affine, so the cohomology
of $`X` is that of $`f_*` on $`Y`
({name}`AlgebraicGeometry.Scheme.Hom.eulerCharBelow_pushforward_of_isAffineHom`), and by the
projection formula $`f_* f^* E \cong E \otimes f_* \mathcal{O}_X`, where $`f_* \mathcal{O}_X` is a
vector bundle of rank $`d`
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pushforward_unit_apply)}`FiniteLocallyFreeSheaf.rank_pushforward_unit_apply`).
The formula for the degree of a tensor product then gives
$`\deg f^* E = \deg (E \otimes f_* \mathcal{O}_X) - r \cdot \deg (f_* \mathcal{O}_X) = d \cdot \deg E`.
A finite dominant morphism from an integral scheme onto a curve whose codimension-one local rings
are discrete valuation rings is flat, as the local rings of the curve are valuation rings. A
nonconstant morphism of curves over $`k` is dominant and finite
({name}`AlgebraicGeometry.Scheme.Hom.isFinite_of_isDominant_of_isCurveOver`), so the formula holds
for every nonconstant morphism of curves onto such a curve.

Pullback along a finite modification $`f : Y \longrightarrow X`, such as the normalization of a
singular curve, does not change the degree: tensoring the conductor sequence
$`0 \longrightarrow \mathcal{O}_X \longrightarrow f_* \mathcal{O}_Y \longrightarrow Q \longrightarrow 0`
with $`E` shows that $`\chi(Y, f^* E)` and $`r \cdot \chi(Y, \mathcal{O}_Y)` exceed $`\chi(X, E)`
and $`r \cdot \chi(X, \mathcal{O}_X)` by the same amount $`r \cdot \dim_k \Gamma(Q, \top)`
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.eulerCharBelow_pullback_eq_add_of_isModification)}`FiniteLocallyFreeSheaf.FixedRank.eulerCharBelow_pullback_eq_add_of_isModification`).

Invariance under finite modifications removes the regularity hypothesis on the target of a
nonconstant morphism $`f : X \longrightarrow Y` of curves. The normalization $`X'` of $`X` in
$`K(X)` is also the normalization of $`Y` in $`K(X)`, as $`f` is finite, so $`f` lifts to a morphism
$`g : X' \longrightarrow Y'` into the normalization $`Y'` of $`Y` in $`K(Y)`, which is a regular
curve. Both normalizations are finite modifications, which change neither the degree of a vector
bundle nor the degree of the extension of function fields
({name}`TauCeti.AlgebraicGeometry.IsModification.topologicalDegree_toRationalMap`), so the formula
for $`f` follows from the formula for $`g`. Thus $`\deg f^* E = [K(X) : f^* K(Y)] \cdot \deg E` for
every nonconstant morphism of proper integral curves over $`k`, both possibly singular (Stacks,
Lemma 0AYZ).

## Main declarations

* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree)}`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree`
  of $`E` over $`k`: the degree $`\chi(X, E) - r \cdot \chi(X, \mathcal{O}_X)` of a finite locally
  free sheaf of constant rank $`r`;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_congr)}`FixedRank.vectorBundleDegree_congr`:
  the degree is an isomorphism invariant;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_pullback_comp)}`FixedRank.vectorBundleDegree_pullback_comp`:
  pulling back along a composite is pulling back successively;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_free)}`FixedRank.vectorBundleDegree_free`:
  the trivial bundle $`\mathcal{O}_X^r` has degree zero;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_eq_eulerDegree_toInvertible)}`FixedRank.vectorBundleDegree_eq_eulerDegree_toInvertible`
  and
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_toFixedRankOne_obj)}`FixedRank.vectorBundleDegree_toFixedRankOne_obj`:
  in rank one the degree is
  {name (full := TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree)}`InvertibleSheaf.eulerDegree`;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_eq_relativeDegree)}`FixedRank.vectorBundleDegree_eq_relativeDegree`:
  the degree of $`\mathcal{O}_X(D)` is the degree of the divisor $`D`;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_biprod)}`FixedRank.vectorBundleDegree_biprod`
  and
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_biprod_of_isProper)}`FixedRank.vectorBundleDegree_biprod_of_isProper`:
  $`\deg (E \boxplus F) = \deg E + \deg F`, given finite-dimensional cohomology in degrees $`0` and
  $`1`, and on any proper scheme over $`k`;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_add_of_shortExact)}`FixedRank.vectorBundleDegree_add_of_shortExact`:
  additivity in a short exact sequence, given finite-dimensionality of the cohomology it reads and
  vanishing of $`H^2` of the subbundle, and
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_add_of_shortExact_of_isCurveOver)}`FixedRank.vectorBundleDegree_add_of_shortExact_of_isCurveOver`,
  where these hypotheses are discharged on a proper integral curve, possibly singular;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact)}`FixedRank.vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact`:
  for a short exact sequence
  $`0 \longrightarrow E_1 \longrightarrow E_2 \longrightarrow T \longrightarrow 0` with $`E_1` and
  $`E_2` of the same rank, $`\deg E_2 = \deg E_1 + \chi(X, T)`, and
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_elementaryModification)}`FixedRank.vectorBundleDegree_elementaryModification`,
  its case $`T = \kappa(x)_x`, where the degree drops by $`[\kappa(x) : k]`, with curve versions
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_isCurveOver)}`FixedRank.vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_isCurveOver`
  and
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_elementaryModification_of_isCurveOver)}`FixedRank.vectorBundleDegree_elementaryModification_of_isCurveOver`;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact)}`FixedRank.vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact`:
  for such a sequence whose quotient $`T = \iota_* G` comes from an affine scheme with finitely many
  closed points, and a vector bundle $`V` of rank $`s`,
  $`\deg (V \otimes E_2) = \deg (V \otimes E_1) + s \cdot \chi(X, T)`, with curve version
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_isCurveOver)}`FixedRank.vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_isCurveOver`;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_finite_support)}`FixedRank.vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_finite_support`:
  the same formula for a quotient $`T` supported on finitely many points of a scheme locally of
  finite type over $`k`, with curve version
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_finite_support_of_isCurveOver)}`vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_finite_support_of_isCurveOver`
  on proper integral curves;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_baseChange)}`FixedRank.vectorBundleDegree_baseChange`:
  the degree of the pullback of $`E` to $`X_K` for a field extension $`K / k` is the degree of $`E`;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_twist_toInvertibleSheaf)}`FixedRank.vectorBundleDegree_twist_toInvertibleSheaf`:
  $`\deg E(-D) = \deg E - r \cdot \deg D` for an effective Cartier divisor $`D` finite over $`k`, on
  any scheme over $`k`;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_twist)}`FixedRank.vectorBundleDegree_twist`,
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_twist_of_isEffective)}`FixedRank.vectorBundleDegree_twist_of_isEffective`
  and
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.finiteDimensional_cohomology_twist)}`FixedRank.finiteDimensional_cohomology_twist`:
  on a proper integral curve, $`\deg (E \otimes L) = \deg E + r \cdot \deg L` for every line bundle
  $`L`, $`\deg E(D) = \deg E + r \cdot \deg D` for an effective Cartier divisor $`D`, and twisting
  preserves finiteness of cohomology;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_tensor_free)}`FixedRank.vectorBundleDegree_tensor_free`
  and
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_tensor_of_isCurveOver)}`FixedRank.vectorBundleDegree_tensor_of_isCurveOver`:
  $`\deg (V \otimes \mathcal{O}_X^r) = r \cdot \deg V`, and
  $`\deg (V \otimes E) = r \cdot \deg V + s \cdot \deg E` on a proper integral curve;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_pullback_of_finrank_eq)}`FixedRank.vectorBundleDegree_pullback_of_finrank_eq`
  and
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_pullback_eq_finrank_functionField_mul)}`FixedRank.vectorBundleDegree_pullback_eq_finrank_functionField_mul`:
  for a vector bundle $`E` of rank one on a proper integral curve $`Y` and a finite flat morphism
  $`f : X \longrightarrow Y` of constant rank $`d`, $`\deg f^* E = d \cdot \deg E`, with
  $`d = [K(X) : f^* K(Y)]` when $`X` is integral and $`f` is dominant;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_pullback_of_finrank_eq_of_isCurveOver)}`FixedRank.vectorBundleDegree_pullback_of_finrank_eq_of_isCurveOver`
  and
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_pullback_eq_finrank_functionField_mul_of_isCurveOver)}`FixedRank.vectorBundleDegree_pullback_eq_finrank_functionField_mul_of_isCurveOver`:
  the same formulas for vector bundles of every constant rank, on a proper integral curve $`Y`, the
  second for a finite dominant morphism from an integral scheme when the codimension-one local rings
  of $`Y` are discrete valuation rings;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_pullback)}`FixedRank.vectorBundleDegree_pullback`:
  $`\deg f^* E = [K(X) : f^* K(Y)] \cdot \deg E` for a nonconstant morphism
  $`f : X \longrightarrow Y` of proper integral curves over $`k`, both possibly singular, and a
  vector bundle $`E` of constant rank on $`Y`; such a morphism is finite
  ({name}`AlgebraicGeometry.Scheme.Hom.isFinite_of_isDominant_of_isCurveOver`);
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_pullback_of_isModification)}`FixedRank.vectorBundleDegree_pullback_of_isModification`
  and
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_pullback_of_isModification_of_isCurveOver)}`FixedRank.vectorBundleDegree_pullback_of_isModification_of_isCurveOver`:
  $`\deg f^* E = \deg E` for a finite modification $`f : Y \longrightarrow X` of a proper scheme of
  dimension at most one, for instance the normalization of a curve.

## References

* [The Stacks Project, Section 33.44, Degrees on curves](https://stacks.math.columbia.edu/tag/0AYR):
  Definition 0AYR and Lemmas 0AYS, 0AYX, 0AYY, 0AYZ.
* [The Stacks Project, Lemma 0B59](https://stacks.math.columbia.edu/tag/0B59): invariance of the
  degree under extension of the ground field.
* M. Maruyama, _Elementary transformations in the theory of algebraic vector bundles_, in
  _Algebraic Geometry (La Rábida, 1981)_, Lecture Notes in Math. 961, Springer, 1982,
  pp. 241–266.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Order Scheme.Modules
open Module (finrank)

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

namespace FiniteLocallyFreeSheaf.FixedRank

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {r : ℕ}

/-- The degree $`\chi(X, E) - r \cdot \chi(X, \mathcal{O}_X)` of a finite locally free sheaf
{lean}`E` of constant rank {lean}`r` on a scheme over a field {lean}`k`, using the degree-$`2`
truncation $`\chi(X, M) = \dim H^0(X, M) - \dim H^1(X, M)` of the Euler characteristic.

On a proper scheme of dimension at most one over {lean}`k`, cohomology is finite-dimensional and
vanishes above degree one, and this is the degree of the vector bundle {lean}`E`. No hypothesis is
needed to form the invariant; elsewhere it has the junk values of
{name}`Scheme.Modules.eulerCharBelow`. -/
def vectorBundleDegree (E : FixedRank X r) : ℤ :=
  eulerCharBelow k X E.obj.obj 2 - r * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2

/-- The defining formula of the degree of a vector bundle. -/
lemma vectorBundleDegree_def (E : FixedRank X r) :
    vectorBundleDegree k E =
      eulerCharBelow k X E.obj.obj 2 -
        r * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 :=
  (rfl)

/-- The degree of a vector bundle expanded in terms of the dimensions of $`H^0` and $`H^1`. -/
lemma vectorBundleDegree_eq_finrank_sub (E : FixedRank X r) :
    vectorBundleDegree k E =
      ((finrank k (Scheme.Modules.Cohomology E.obj.obj 0) : ℤ) -
          (finrank k (Scheme.Modules.Cohomology E.obj.obj 1) : ℤ)) -
        r * ((finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) : ℤ) -
          (finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ)) := by
  rw [vectorBundleDegree_def, eulerCharBelow_two, eulerCharBelow_two]

/-- Vector bundles of the same rank with isomorphic underlying sheaves have the same degree. -/
lemma vectorBundleDegree_congr {E F : FixedRank X r} (e : E.obj.obj ≅ F.obj.obj) :
    vectorBundleDegree k E = vectorBundleDegree k F := by
  rw [vectorBundleDegree_def, vectorBundleDegree_def, eulerCharBelow_congr k e]

/-- The degree of the pullback of a vector bundle along a composite $`a \gg b` is the degree of its
successive pullback along {lean}`b` and then {lean}`a`. -/
lemma vectorBundleDegree_pullback_comp {Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (E : FixedRank Z r) :
    vectorBundleDegree k ((pullback (a ≫ b)).obj E) =
      vectorBundleDegree k ((pullback a).obj ((pullback b).obj E)) :=
  (vectorBundleDegree_congr k ((ObjectProperty.ι _).mapIso
    ((ObjectProperty.ι _).mapIso ((pullbackComp a b).app E)))).symm

variable (X r) in
/-- *The trivial vector bundle has degree zero*: $`\deg \mathcal{O}_X^r = 0`. No finiteness
hypothesis is needed, since $`\chi(X, \mathcal{O}_X^r) = r \cdot \chi(X, \mathcal{O}_X)` holds for
the truncated Euler characteristic as it stands. -/
@[simp]
lemma vectorBundleDegree_free : vectorBundleDegree k (FixedRank.free X r) = 0 := by
  simp [vectorBundleDegree_def, free_obj, FiniteLocallyFreeSheaf.free_obj, eulerCharBelow_free]

/-- *The degree in rank one* is the Euler-characteristic degree $`\chi(L) - \chi(\mathcal{O}_X)` of
the corresponding line bundle. -/
lemma vectorBundleDegree_eq_eulerDegree_toInvertible (E : FixedRank X 1) :
    vectorBundleDegree k E = ((toInvertible X).obj E).eulerDegree k := by
  rw [vectorBundleDegree_def, InvertibleSheaf.eulerDegree_def, toInvertible_obj_obj, Nat.cast_one,
    one_mul]

/-- The degree of a line bundle regarded as a vector bundle of rank one is its
Euler-characteristic degree. -/
@[simp]
lemma vectorBundleDegree_toFixedRankOne_obj (L : InvertibleSheaf X) :
    vectorBundleDegree k ((InvertibleSheaf.toFixedRankOne X).obj L) = L.eulerDegree k := by
  rw [vectorBundleDegree_def, InvertibleSheaf.eulerDegree_def,
    InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj, Nat.cast_one, one_mul]

/-- *The degree of $`\mathcal{O}_X(D)`.* On a proper integral curve over {lean}`k` whose
codimension-one local rings are discrete valuation rings and with $`H^1(X, \mathcal{O}_X)`
finite-dimensional, a vector bundle {lean}`E` of rank one with $`E \cong \mathcal{O}_X(D)` has
degree $`\deg D = \Sigma_y D(y) [\kappa(y) : k]`. -/
theorem vectorBundleDegree_eq_relativeDegree [IsIntegral X] [IsLocallyNoetherian X]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    [IsProper (X ↘ Spec (.of k))] (hX : ∀ y : X, coheight y ≤ 1)
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    {E : FixedRank X 1} {D : SchemeWeilDivisor X} (e : E.obj.obj ≅ SchemeWeilDivisor.sheaf D) :
    vectorBundleDegree k E = SchemeWeilDivisor.relativeDegree (X ↘ Spec (.of k)) D := by
  rw [vectorBundleDegree_eq_eulerDegree_toInvertible]
  exact InvertibleSheaf.eulerDegree_eq_relativeDegree k hX (eqToIso (toInvertible_obj_obj X E) ≪≫ e)

section Biprod

/-- The cohomology of the direct sum {lean}`E.biprod F` is finite-dimensional in every degree where
the cohomology of {lean}`E` and {lean}`F` is. -/
instance finiteDimensional_cohomology_biprod {s : ℕ} (E : FixedRank X r) (F : FixedRank X s)
    (i : ℕ) [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj i)]
    [FiniteDimensional k (Scheme.Modules.Cohomology F.obj.obj i)] :
    FiniteDimensional k (Scheme.Modules.Cohomology (E.biprod F).obj.obj i) :=
  (finiteDimensional_cohomology_congr k (biprodObjIso E F) i).mpr inferInstance

/-- *The degree of a direct sum.* For vector bundles {lean}`E` and {lean}`F` of constant ranks
{lean}`r` and {lean}`s` whose cohomology in degrees $`0` and $`1` is finite-dimensional,
$`\deg (E \boxplus F) = \deg E + \deg F`. No vanishing of $`H^2` is needed, since cohomology
commutes with direct sums in every degree. -/
theorem vectorBundleDegree_biprod {s : ℕ} (E : FixedRank X r) (F : FixedRank X s)
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology F.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology F.obj.obj 1)] :
    vectorBundleDegree k (E.biprod F) = vectorBundleDegree k E + vectorBundleDegree k F := by
  rw [vectorBundleDegree_def, vectorBundleDegree_def, vectorBundleDegree_def,
    eulerCharBelow_congr k (biprodObjIso E F) 2,
    eulerCharBelow_biprod k _ _ 2 (fun i hi ↦ by interval_cases i <;> infer_instance)
      (fun i hi ↦ by interval_cases i <;> infer_instance)]
  push_cast
  ring

/-- *The degree of a direct sum on a proper scheme.* On a proper scheme over {lean}`k`, for instance
a proper integral curve, possibly singular, $`\deg (E \boxplus F) = \deg E + \deg F` for vector
bundles {lean}`E` and {lean}`F` of constant ranks. -/
theorem vectorBundleDegree_biprod_of_isProper [IsProper (X ↘ Spec (.of k))] {s : ℕ}
    (E : FixedRank X r) (F : FixedRank X s) :
    vectorBundleDegree k (E.biprod F) = vectorBundleDegree k E + vectorBundleDegree k F := by
  have := finite_cohomology_of_isProper k E.obj.obj 0
  have := finite_cohomology_of_isProper k E.obj.obj 1
  have := finite_cohomology_of_isProper k F.obj.obj 0
  have := finite_cohomology_of_isProper k F.obj.obj 1
  exact vectorBundleDegree_biprod k E F

end Biprod

section ShortExact

variable {r₁ r₂ r₃ : ℕ} {E₁ : FixedRank X r₁} {E₂ : FixedRank X r₂} {E₃ : FixedRank X r₃}
  {f : E₁.obj.obj ⟶ E₂.obj.obj} {g : E₂.obj.obj ⟶ E₃.obj.obj} {w : f ≫ g = 0}

/-- *Additivity of the degree in short exact sequences.* For a short exact sequence
$`0 \longrightarrow E_1 \longrightarrow E_2 \longrightarrow E_3 \longrightarrow 0` of vector bundles
of constant ranks {lean}`r₁`, $`r_2 = r_1 + r_3` and {lean}`r₃`, with $`H^1(X, E_1)`, $`H^0(X, E_2)`
and $`H^1(X, E_2)` finite-dimensional and $`H^2(X, E_1) = 0`, the degrees add up:
$`\deg E_2 = \deg E_1 + \deg E_3`. -/
theorem vectorBundleDegree_add_of_shortExact (hS : (ShortComplex.mk f g w).ShortExact)
    (hr : r₂ = r₁ + r₃) [FiniteDimensional k (Scheme.Modules.Cohomology E₁.obj.obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E₂.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E₂.obj.obj 1)]
    (hvan : Subsingleton (Scheme.Modules.Cohomology E₁.obj.obj 2)) :
    vectorBundleDegree k E₂ = vectorBundleDegree k E₁ + vectorBundleDegree k E₃ := by
  have h := eulerCharBelow_eq_add k hS 2
    (fun i hi hi₀ ↦ by obtain rfl : i = 1 := (by omega); infer_instance)
    (fun i hi ↦ by interval_cases i <;> infer_instance) hvan
  subst hr
  rw [vectorBundleDegree_def, vectorBundleDegree_def, vectorBundleDegree_def]
  push_cast
  linear_combination h

/-- *Additivity of the degree on a curve.* On a proper integral curve over {lean}`k`, possibly
singular, the degree is additive in every short exact sequence
$`0 \longrightarrow E_1 \longrightarrow E_2 \longrightarrow E_3 \longrightarrow 0` of vector bundles
of constant ranks {lean}`r₁`, $`r_2 = r_1 + r_3` and {lean}`r₃`. -/
theorem vectorBundleDegree_add_of_shortExact_of_isCurveOver [X.IsCurveOver k]
    (hS : (ShortComplex.mk f g w).ShortExact) (hr : r₂ = r₁ + r₃) :
    vectorBundleDegree k E₂ = vectorBundleDegree k E₁ + vectorBundleDegree k E₃ := by
  have := finite_cohomology_of_isProper k E₁.obj.obj 1
  have := finite_cohomology_of_isProper k E₂.obj.obj 0
  have := finite_cohomology_of_isProper k E₂.obj.obj 1
  exact vectorBundleDegree_add_of_shortExact k hS hr
    (E₁.subsingleton_cohomology_of_two_le_of_isCurveOver k 2 le_rfl)

end ShortExact

section Modification

variable {E₁ E₂ : FixedRank X r} {T : X.Modules} {f : E₁.obj.obj ⟶ E₂.obj.obj}

/-- *The degree under a modification.* For a short exact sequence
$`0 \longrightarrow E_1 \longrightarrow E_2 \longrightarrow T \longrightarrow 0` of sheaves of
modules in which {lean}`E₁` and {lean}`E₂` are vector bundles of the same constant rank, with
$`H^1(X, E_1)`, $`H^0(X, E_2)` and $`H^1(X, E_2)` finite-dimensional and $`H^2(X, E_1) = 0`, the
degrees differ by the Euler characteristic of the quotient: $`\deg E_2 = \deg E_1 + \chi(X, T)`. -/
theorem vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact {g : E₂.obj.obj ⟶ T}
    {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact)
    [FiniteDimensional k (Scheme.Modules.Cohomology E₁.obj.obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E₂.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E₂.obj.obj 1)]
    (hvan : Subsingleton (Scheme.Modules.Cohomology E₁.obj.obj 2)) :
    vectorBundleDegree k E₂ = vectorBundleDegree k E₁ + eulerCharBelow k X T 2 := by
  have h := eulerCharBelow_eq_add k hS 2
    (fun i hi hi₀ ↦ by obtain rfl : i = 1 := (by omega); infer_instance)
    (fun i hi ↦ by interval_cases i <;> infer_instance) hvan
  rw [vectorBundleDegree_def, vectorBundleDegree_def]
  linear_combination h

/-- *The degree of an elementary modification.* If {lean}`E₁` is the kernel of a surjection
$`E_2 \longrightarrow \kappa(x)_x` from a vector bundle onto the skyscraper sheaf of the residue
field at a point {lean}`x`, and {lean}`E₁` is again a vector bundle of the same constant rank, then
$`\deg E_2 = \deg E_1 + [\kappa(x) : k]`, under the finiteness and vanishing hypotheses of
{name}`vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact`. -/
theorem vectorBundleDegree_elementaryModification {x : X}
    {g : E₂.obj.obj ⟶ Scheme.skyscraperResidueField x} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact)
    [FiniteDimensional k (Scheme.Modules.Cohomology E₁.obj.obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E₂.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E₂.obj.obj 1)]
    (hvan : Subsingleton (Scheme.Modules.Cohomology E₁.obj.obj 2)) :
    vectorBundleDegree k E₂ = vectorBundleDegree k E₁ + (X ↘ Spec (.of k)).residueDegree x := by
  rw [vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact k hS hvan,
    Scheme.eulerCharBelow_skyscraperResidueField]

/-- *The degree under a modification on a curve.* On a proper integral curve over {lean}`k`,
possibly singular, for every short exact sequence
$`0 \longrightarrow E_1 \longrightarrow E_2 \longrightarrow T \longrightarrow 0` of sheaves of
modules in which {lean}`E₁` and {lean}`E₂` are vector bundles of the same constant rank,
$`\deg E_2 = \deg E_1 + \chi(X, T)`. -/
theorem vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_isCurveOver [X.IsCurveOver k]
    {g : E₂.obj.obj ⟶ T} {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact) :
    vectorBundleDegree k E₂ = vectorBundleDegree k E₁ + eulerCharBelow k X T 2 := by
  have := finite_cohomology_of_isProper k E₁.obj.obj 1
  have := finite_cohomology_of_isProper k E₂.obj.obj 0
  have := finite_cohomology_of_isProper k E₂.obj.obj 1
  exact vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact k hS
    (E₁.subsingleton_cohomology_of_two_le_of_isCurveOver k 2 le_rfl)

/-- *The degree of an elementary modification on a curve.* On a proper integral curve over
{lean}`k`, possibly singular, if {lean}`E₁` is the kernel of a surjection
$`E_2 \longrightarrow \kappa(x)_x` from a vector bundle onto the skyscraper sheaf of the residue
field at a point {lean}`x`, and {lean}`E₁` is again a vector bundle of the same constant rank, then
$`\deg E_2 = \deg E_1 + [\kappa(x) : k]`. -/
theorem vectorBundleDegree_elementaryModification_of_isCurveOver [X.IsCurveOver k] {x : X}
    {g : E₂.obj.obj ⟶ Scheme.skyscraperResidueField x} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) :
    vectorBundleDegree k E₂ = vectorBundleDegree k E₁ + (X ↘ Spec (.of k)).residueDegree x := by
  rw [vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_isCurveOver k hS,
    Scheme.eulerCharBelow_skyscraperResidueField]

open MonoidalCategory in
/-- Tensoring a modification
$`0 \longrightarrow E_1 \longrightarrow E_2 \longrightarrow T \longrightarrow 0` of vector bundles
of the same constant rank with a vector bundle {lean}`V` changes the degree by the Euler
characteristic of $`V \otimes T`. -/
private theorem vectorBundleDegree_tensor_eq_add_eulerCharBelow_tensor_of_shortExact
    {g : E₂.obj.obj ⟶ T} {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact) {s : ℕ}
    (V : FixedRank X s)
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₁).obj.obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₂).obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₂).obj.obj 1)]
    (hvan : Subsingleton (Scheme.Modules.Cohomology (V.tensor E₁).obj.obj 2)) :
    vectorBundleDegree k (V.tensor E₂) = vectorBundleDegree k (V.tensor E₁) +
      eulerCharBelow k X (V.obj.obj ⊗ T) 2 := by
  -- Tensoring with `V` keeps the sequence exact; identifying its first two terms with the
  -- underlying sheaves of `V.tensor E₁` and `V.tensor E₂` makes it a modification of bundles.
  have hS' := Scheme.Modules.shortExact_map_tensorLeft V.obj.obj hS
  have e₁ := tensor_obj_obj V E₁
  have e₂ := tensor_obj_obj V E₂
  exact vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact k
    (f := eqToHom e₁ ≫ V.obj.obj ◁ f ≫ eqToHom e₂.symm) (g := eqToHom e₂ ≫ V.obj.obj ◁ g)
    (w := by simpa using ((ShortComplex.mk f g w).map (tensorLeft V.obj.obj)).zero)
    (ShortComplex.shortExact_of_iso (ShortComplex.isoMk (eqToIso e₁.symm) (eqToIso e₂.symm)
      (Iso.refl (V.obj.obj ⊗ T))) hS') hvan

/-- *Tensoring a modification with a vector bundle.* Let
$`0 \longrightarrow E_1 \longrightarrow E_2 \longrightarrow \iota_* G \longrightarrow 0` be a short
exact sequence in which {lean}`E₁` and {lean}`E₂` are vector bundles of the same constant rank and
the quotient is the direct image of a sheaf {lean}`G` along a morphism
$`\iota : Z \longrightarrow X` from an affine scheme with finitely many closed points, for instance
a closed subscheme finite over {lean}`k`. Let {lean}`V` be a vector bundle of constant rank
{lean}`s` such that $`H^1(X, V \otimes E_1)`, $`H^0(X, V \otimes E_2)` and $`H^1(X, V \otimes E_2)`
are finite-dimensional and $`H^2(X, V \otimes E_1) = 0`. Then
$`\deg (V \otimes E_2) = \deg (V \otimes E_1) + s \cdot \chi(X, \iota_* G)`. -/
theorem vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact {Z : Scheme.{u}}
    [IsAffine Z] [Finite (MaximalSpectrum Γ(Z, ⊤))] {ι : Z ⟶ X} {G : Z.Modules}
    {g : E₂.obj.obj ⟶ (Scheme.Modules.pushforward ι).obj G} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) {s : ℕ} (V : FixedRank X s)
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₁).obj.obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₂).obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₂).obj.obj 1)]
    (hvan : Subsingleton (Scheme.Modules.Cohomology (V.tensor E₁).obj.obj 2)) :
    vectorBundleDegree k (V.tensor E₂) = vectorBundleDegree k (V.tensor E₁) +
      s * eulerCharBelow k X ((Scheme.Modules.pushforward ι).obj G) 2 := by
  rw [← Scheme.Hom.eulerCharBelow_tensor_pushforward ι k V G 2]
  exact vectorBundleDegree_tensor_eq_add_eulerCharBelow_tensor_of_shortExact k hS V hvan

/-- *Tensoring a modification with a vector bundle on a curve.* On a proper integral curve over
{lean}`k`, possibly singular, let
$`0 \longrightarrow E_1 \longrightarrow E_2 \longrightarrow \iota_* G \longrightarrow 0` be a short
exact sequence in which {lean}`E₁` and {lean}`E₂` are vector bundles of the same constant rank and
the quotient is the direct image of a sheaf {lean}`G` along a morphism
$`\iota : Z \longrightarrow X` from an affine scheme with finitely many closed points, for instance
a closed subscheme finite over {lean}`k`. Then for every vector bundle {lean}`V` of constant rank
{lean}`s`, $`\deg (V \otimes E_2) = \deg (V \otimes E_1) + s \cdot \chi(X, \iota_* G)`. Together
with $`\deg E_2 = \deg E_1 + \chi(X, \iota_* G)`, this says that
$`\deg (V \otimes E) - s \cdot \deg E` is unchanged by such a modification of $`E`. -/
theorem vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_isCurveOver
    [X.IsCurveOver k] {Z : Scheme.{u}} [IsAffine Z] [Finite (MaximalSpectrum Γ(Z, ⊤))] {ι : Z ⟶ X}
    {G : Z.Modules} {g : E₂.obj.obj ⟶ (Scheme.Modules.pushforward ι).obj G} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) {s : ℕ} (V : FixedRank X s) :
    vectorBundleDegree k (V.tensor E₂) = vectorBundleDegree k (V.tensor E₁) +
      s * eulerCharBelow k X ((Scheme.Modules.pushforward ι).obj G) 2 := by
  have := finite_cohomology_of_isProper k (V.tensor E₁).obj.obj 1
  have := finite_cohomology_of_isProper k (V.tensor E₂).obj.obj 0
  have := finite_cohomology_of_isProper k (V.tensor E₂).obj.obj 1
  exact vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact k hS V
    ((V.tensor E₁).subsingleton_cohomology_of_two_le_of_isCurveOver k 2 le_rfl)

/-- *Tensoring a modification with finitely supported cokernel.* Let {lean}`X` be locally of finite
type over {lean}`k` and
$`0 \longrightarrow E_1 \longrightarrow E_2 \longrightarrow T \longrightarrow 0` a short exact
sequence in which {lean}`E₁` and {lean}`E₂` are vector bundles of the same constant rank and the
quotient {lean}`T` is supported on finitely many points. Let {lean}`V` be a vector bundle of
constant rank {lean}`s` such that $`H^1(X, V \otimes E_1)`, $`H^0(X, V \otimes E_2)` and
$`H^1(X, V \otimes E_2)` are finite-dimensional and $`H^2(X, V \otimes E_1) = 0`. Then
$`\deg (V \otimes E_2) = \deg (V \otimes E_1) + s \cdot \chi(X, T)`. -/
theorem vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_finite_support
    [LocallyOfFiniteType (X ↘ Spec (.of k))] {g : E₂.obj.obj ⟶ T} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact)
    (hT : {x : X | Nontrivial (T.presheaf.stalk x)}.Finite) {s : ℕ} (V : FixedRank X s)
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₁).obj.obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₂).obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (V.tensor E₂).obj.obj 1)]
    (hvan : Subsingleton (Scheme.Modules.Cohomology (V.tensor E₁).obj.obj 2)) :
    vectorBundleDegree k (V.tensor E₂) = vectorBundleDegree k (V.tensor E₁) +
      s * eulerCharBelow k X T 2 := by
  -- The quotient `T` is the cokernel of `f`, hence quasi-coherent and of finite type.
  have : T.IsQuasicoherent := (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (colimit.isoColimitCocone ⟨_, hS.gIsCokernel⟩) (Scheme.Modules.isQuasicoherent_cokernel f)
  have : Epi g := hS.epi_g
  have : T.IsFiniteType := Scheme.Modules.isFiniteType_of_epi g
  rw [← Scheme.Modules.eulerCharBelow_tensor_of_finite_support k V T hT 2]
  exact vectorBundleDegree_tensor_eq_add_eulerCharBelow_tensor_of_shortExact k hS V hvan

/-- *Tensoring a modification with finitely supported cokernel on a curve.* On a proper integral
curve over {lean}`k`, possibly singular, let
$`0 \longrightarrow E_1 \longrightarrow E_2 \longrightarrow T \longrightarrow 0` be a short exact
sequence in which {lean}`E₁` and {lean}`E₂` are vector bundles of the same constant rank and the
quotient {lean}`T` is supported on finitely many points. Then for every vector bundle {lean}`V` of
constant rank {lean}`s`, $`\deg (V \otimes E_2) = \deg (V \otimes E_1) + s \cdot \chi(X, T)`. A
quotient whose stalk at the generic point vanishes has finite support
({name}`Scheme.Modules.finite_setOf_nontrivial_stalk_of_subsingleton_stalk_genericPoint`). -/
theorem
  vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_finite_support_of_isCurveOver
    [X.IsCurveOver k]
    {g : E₂.obj.obj ⟶ T} {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact)
    (hT : {x : X | Nontrivial (T.presheaf.stalk x)}.Finite) {s : ℕ} (V : FixedRank X s) :
    vectorBundleDegree k (V.tensor E₂) = vectorBundleDegree k (V.tensor E₁) +
      s * eulerCharBelow k X T 2 := by
  have := finite_cohomology_of_isProper k (V.tensor E₁).obj.obj 1
  have := finite_cohomology_of_isProper k (V.tensor E₂).obj.obj 0
  have := finite_cohomology_of_isProper k (V.tensor E₂).obj.obj 1
  exact vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_finite_support k hS hT
    V ((V.tensor E₁).subsingleton_cohomology_of_two_le_of_isCurveOver k 2 le_rfl)

end Modification

section BaseChange

variable {k} {K : Type u} [Field K] [Algebra k K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
  {g : Y ⟶ X}

/-- *The degree is invariant under extension of the ground field.* For a field extension $`K / k`,
presented as a pullback square $`Y = X \times_k K` with projection $`g : Y \longrightarrow X`, the
pullback $`g^* E` of a vector bundle {lean}`E` of constant rank {lean}`r` has the same degree over
{lean}`K` as {lean}`E` has over {lean}`k`. The scheme {lean}`X` need only be quasi-compact and
quasi-separated, for instance proper over {lean}`k`; it need not be a curve, irreducible or
geometrically connected. -/
theorem vectorBundleDegree_baseChange
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    [CompactSpace X] [QuasiSeparatedSpace X] (E : FixedRank X r) :
    vectorBundleDegree K ((pullback g).obj E) = vectorBundleDegree k E := by
  -- The pullback of the structure sheaf `𝒪_X` is the structure sheaf `𝒪_Y`.
  let e := InvertibleSheaf.pullbackTrivialObjIso g
  rw [vectorBundleDegree_def, vectorBundleDegree_def, pullback_obj_obj,
    FiniteLocallyFreeSheaf.pullback_obj_obj, ← eulerCharBelow_congr K e 2,
    eulerCharBelow_pullback_eq_of_isPullback H, eulerCharBelow_pullback_eq_of_isPullback H]

end BaseChange

section Pullback

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] {f : X ⟶ Y} [f.IsOver (Spec (.of k))]
  [IsFinite f] [Flat f]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0)]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
  [IsIntegral Y] [IsProper (Y ↘ Spec (.of k))] [RelativeDimensionLE 1 (Y ↘ Spec (.of k))]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 0)]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 1)]

/-- *The degree of a rank-one bundle under finite flat pullback.* Let $`f : X \longrightarrow Y` be
a finite flat morphism of schemes over {lean}`k` of constant rank {lean}`d`, where {lean}`Y` is an
integral scheme proper over {lean}`k` with fibres of dimension at most one, and the structure
sheaves of {lean}`X` and {lean}`Y` have finite-dimensional $`H^0` and $`H^1`. Then
$`\deg f^* E = d \cdot \deg E` for every vector bundle {lean}`E` of rank one on {lean}`Y`. -/
theorem vectorBundleDegree_pullback_of_finrank_eq {d : ℕ} (hf : ∀ y, f.finrank y = d)
    (E : FixedRank Y 1) :
    vectorBundleDegree k ((pullback f).obj E) = d * vectorBundleDegree k E := by
  -- Both line bundles have underlying sheaf `f^* E`.
  have hpull : LineBundleClass.mk ((toInvertible X).obj ((pullback f).obj E)) =
      LineBundleClass.pullback f (LineBundleClass.mk ((toInvertible Y).obj E)) := by
    rw [LineBundleClass.pullback_mk]
    exact LineBundleClass.mk_eq_mk_iff.mpr ⟨eqToIso (by simp only [toInvertible_obj_obj,
      pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj])⟩
  simpa only [vectorBundleDegree_eq_eulerDegree_toInvertible, ← LineBundleClass.eulerDegree_mk,
    hpull] using LineBundleClass.eulerDegree_pullback_of_finrank_eq k f hf _

/-- *The degree of a rank-one bundle under pullback along a finite flat dominant morphism.* Let
$`f : X \longrightarrow Y` be a finite flat dominant morphism of integral schemes over {lean}`k`,
where {lean}`Y` is proper over {lean}`k` with fibres of dimension at most one, and the structure
sheaves of {lean}`X` and {lean}`Y` have finite-dimensional $`H^0` and $`H^1`. Then
$`\deg f^* E = [K(X) : f^* K(Y)] \cdot \deg E` for every vector bundle {lean}`E` of rank one on
{lean}`Y`.
-/
theorem vectorBundleDegree_pullback_eq_finrank_functionField_mul [IsIntegral X] [IsDominant f]
    (E : FixedRank Y 1) :
    vectorBundleDegree k ((pullback f).obj E) =
      Module.finrank f.functionFieldMap.hom.fieldRange X.functionField * vectorBundleDegree k E :=
  vectorBundleDegree_pullback_of_finrank_eq k f.finrank_eq_finrank_fieldRange_functionFieldMap E

end Pullback

section Twist

/-- *Twisting by $`\mathcal{O}_X(-D)` lowers the degree by $`r \cdot \deg D`.* Let
$`I \subseteq \mathcal{O}_X` be the ideal sheaf of an effective Cartier divisor $`D` finite over
{lean}`k`, so that $`I = \mathcal{O}_X(-D)` is a line bundle, and let {lean}`E` be a vector bundle
of constant rank {lean}`r` with $`H^0(X, E)` and $`H^1(X, E)` finite-dimensional. Then
$`\deg (E \otimes \mathcal{O}_X(-D)) = \deg E - r \cdot \dim_k \Gamma(D, \mathcal{O}_D)`, the
dimension being written as the rank of $`D \longrightarrow \operatorname{Spec} k` at the point
{lean}`s`. No integrality, properness or regularity of {lean}`X` is needed. -/
theorem vectorBundleDegree_twist_toInvertibleSheaf {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) [IsFinite (I.subschemeι ≫ X ↘ Spec (.of k))] (E : FixedRank X r)
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 1)] (s : Spec (.of k)) :
    vectorBundleDegree k (E.twist hI.toInvertibleSheaf) =
      vectorBundleDegree k E - r * (I.subschemeι ≫ X ↘ Spec (.of k)).finrank s := by
  rw [vectorBundleDegree_def, vectorBundleDegree_def, twist_obj_obj,
    Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj,
    Scheme.IdealSheafData.eulerCharBelow_tensor_sheaf k I E s]
  ring

section Curve

variable [IsIntegral X] [IsProper (X ↘ Spec (.of k))] [RelativeDimensionLE 1 (X ↘ Spec (.of k))]

/-- Twisting by a line bundle {lean}`L` on an integral proper curve preserves finiteness of $`H^0`
and $`H^1`, and changes the degree by $`r \cdot \deg L`. Write
$`[L] = [\mathcal{O}_X(D_1)] [\mathcal{O}_X(D_2)]^{-1}` with $`D_1` and $`D_2` effective; then
$`(E \otimes L) \otimes \mathcal{O}_X(-D_1) \cong E \otimes \mathcal{O}_X(-D_2)`, and both sides are
computed by {name}`vectorBundleDegree_twist_toInvertibleSheaf`. Only the degree formula needs
$`H^0(X, \mathcal{O}_X)` and $`H^1(X, \mathcal{O}_X)` finite-dimensional. -/
private theorem finiteDimensional_cohomology_twist_and_vectorBundleDegree_twist
    (E : FixedRank X r) [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 1)] (L : InvertibleSheaf X) :
    (∀ i < 2, FiniteDimensional k (Scheme.Modules.Cohomology (E.twist L).obj.obj i)) ∧
      ∀ [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0)]
        [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)],
        vectorBundleDegree k (E.twist L) = vectorBundleDegree k E + r * L.eulerDegree k := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨D₁, D₂, hD₁, hD₂, hD⟩ :=
    Scheme.CartierDivisor.exists_isEffective_toLineBundleClass_mul_inv_eq
    (coheight_le_of_relativeDimensionLE_of_field (d := 1) (X ↘ Spec (.of k)))
    (LineBundleClass.mk L)
  have hI₁ := hD₁.isEffectiveCartier_sectionsIdealSheaf
  have hI₂ := hD₂.isEffectiveCartier_sectionsIdealSheaf
  have : IsFinite (hD₁.sectionsIdealSheaf.subschemeι ≫ X ↘ Spec (.of k)) :=
    hI₁.isFinite_subschemeι_comp
  have : IsFinite (hD₂.sectionsIdealSheaf.subschemeι ≫ X ↘ Spec (.of k)) :=
    hI₂.isFinite_subschemeι_comp
  -- `L ⊗ 𝒪_X(-D₁) ≅ 𝒪_X(-D₂)`, since `[L] [𝒪_X(D₁)]⁻¹ = [𝒪_X(D₂)]⁻¹`.
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp
    (show LineBundleClass.mk (InvertibleSheaf.tensorProduct L hI₁.toInvertibleSheaf) =
        LineBundleClass.mk hI₂.toInvertibleSheaf by
      rw [LineBundleClass.mk_tensorProduct, hD₁.mk_toInvertibleSheaf_sectionsIdealSheaf,
        hD₂.mk_toInvertibleSheaf_sectionsIdealSheaf, ← hD, mul_right_comm, mul_inv_cancel, one_mul])
  -- Hence `(E ⊗ L) ⊗ 𝒪_X(-D₁) ≅ E ⊗ 𝒪_X(-D₂)`.
  let e' : ((E.twist L).twist hI₁.toInvertibleSheaf).obj.obj ≅
      (E.twist hI₂.toInvertibleSheaf).obj.obj :=
    (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso ((toFiniteLocallyFree X r).mapIso
      (twistTensorProductIso E L _ ≪≫ twistCongr (Iso.refl E) (ObjectProperty.isoMk _ e)))
  -- `E ⊗ 𝒪_X(-D₂)`, hence `(E ⊗ L) ⊗ 𝒪_X(-D₁)`, hence `E ⊗ L` has finite `H⁰` and `H¹`.
  have hiff (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
      [IsFinite (I.subschemeι ≫ X ↘ Spec (.of k))] (F : FixedRank X r) :
      (∀ i < 2, FiniteDimensional k
          (Scheme.Modules.Cohomology (F.twist hI.toInvertibleSheaf).obj.obj i)) ↔
        ∀ i < 2, FiniteDimensional k (Scheme.Modules.Cohomology F.obj.obj i) := by
    rw [twist_obj_obj, Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
    exact Scheme.IdealSheafData.finiteDimensional_cohomology_tensor_sheaf_iff I
  have hfin : ∀ i < 2, FiniteDimensional k (Scheme.Modules.Cohomology (E.twist L).obj.obj i) :=
    (hiff _ hI₁ _).mp fun i hi ↦ (finiteDimensional_cohomology_congr k e' i).mpr
      ((hiff _ hI₂ E).mpr (fun j hj ↦ by interval_cases j <;> infer_instance) i hi)
  refine ⟨hfin, fun {_ _} ↦ ?_⟩
  have := hfin 0 (by norm_num)
  have := hfin 1 (by norm_num)
  have h₁ := vectorBundleDegree_twist_toInvertibleSheaf k hI₁ (E.twist L) default
  have h₂ := vectorBundleDegree_twist_toInvertibleSheaf k hI₂ E default
  have h₃ := vectorBundleDegree_congr k e'
  -- `deg L = deg 𝒪_X(D₁) - deg 𝒪_X(D₂)`, the degrees of the effective divisors.
  have hL : L.eulerDegree k =
      (hD₁.sectionsIdealSheaf.subschemeι ≫ X ↘ Spec (.of k)).finrank default -
        (hD₂.sectionsIdealSheaf.subschemeι ≫ X ↘ Spec (.of k)).finrank default := by
    rw [← LineBundleClass.eulerDegree_mk, ← hD, LineBundleClass.eulerDegree_mul_of_isIntegral,
      LineBundleClass.eulerDegree_inv_of_isIntegral, hD₁.eulerDegree_toLineBundleClass k,
      hD₂.eulerDegree_toLineBundleClass k, sub_eq_add_neg]
  rw [hL]
  linear_combination h₂ - h₁ + h₃

/-- *Twisting preserves finiteness of cohomology.* On an integral scheme {lean}`X`, proper over
{lean}`k` with fibres of dimension at most one, if a vector bundle {lean}`E` of constant rank has
finite-dimensional $`H^0` and $`H^1`, then so does its twist $`E \otimes L` by any line bundle
{lean}`L`. -/
theorem finiteDimensional_cohomology_twist (E : FixedRank X r)
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 1)] (L : InvertibleSheaf X) {i : ℕ}
    (hi : i < 2) : FiniteDimensional k (Scheme.Modules.Cohomology (E.twist L).obj.obj i) :=
  (finiteDimensional_cohomology_twist_and_vectorBundleDegree_twist k E L).1 i hi

variable [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0)]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]

/-- *Twisting by a line bundle.* On an integral scheme {lean}`X`, proper over {lean}`k` with fibres
of dimension at most one and with finite-dimensional $`H^0(X, \mathcal{O}_X)` and
$`H^1(X, \mathcal{O}_X)`, let {lean}`E` be a vector bundle of constant rank {lean}`r` with
finite-dimensional $`H^0` and $`H^1`. Then for every line bundle {lean}`L`,
$`\deg (E \otimes L) = \deg E + r \cdot \deg L`. This is the case of rank-one $`V` of
$`\deg (E \otimes V) = r \cdot \deg V + \operatorname{rank} V \cdot \deg E` (Stacks, Lemma 0AYX).
The curve {lean}`X` may be singular. -/
theorem vectorBundleDegree_twist (E : FixedRank X r)
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 1)] (L : InvertibleSheaf X) :
    vectorBundleDegree k (E.twist L) = vectorBundleDegree k E + r * L.eulerDegree k :=
  (finiteDimensional_cohomology_twist_and_vectorBundleDegree_twist k E L).2

/-- *Twisting by an effective divisor.* On an integral scheme {lean}`X`, proper over {lean}`k` with
fibres of dimension at most one and with finite-dimensional $`H^0(X, \mathcal{O}_X)` and
$`H^1(X, \mathcal{O}_X)`, let {lean}`D` be an effective Cartier divisor and {lean}`E` a vector
bundle of constant rank {lean}`r` with finite-dimensional $`H^0` and $`H^1`. Then
$`\deg E(D) = \deg E + r \cdot \deg D`, where $`E(D) = E \otimes \mathcal{O}_X(D)` and $`\deg D` is
$`\dim_k \Gamma(D, \mathcal{O}_D)`, the rank of $`D \longrightarrow \operatorname{Spec} k` at the
point {lean}`s`. -/
theorem vectorBundleDegree_twist_of_isEffective {D : Scheme.CartierDivisor X} (hD : D.IsEffective)
    (E : FixedRank X r) [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 1)] {L : InvertibleSheaf X}
    (hL : LineBundleClass.mk L = D.toLineBundleClass) (s : Spec (.of k)) :
    vectorBundleDegree k (E.twist L) = vectorBundleDegree k E +
      r * (hD.sectionsIdealSheaf.subschemeι ≫ X ↘ Spec (.of k)).finrank s := by
  rw [vectorBundleDegree_twist, ← LineBundleClass.eulerDegree_mk, hL,
    hD.eulerDegree_toLineBundleClass k s]

end Curve

end Twist

section Tensor

open MonoidalCategory

/-- *The degree of a vector bundle tensored with a trivial bundle.* For a vector bundle {lean}`V` of
constant rank, $`\deg (V \otimes \mathcal{O}_X^r) = r \cdot \deg V`, with no hypothesis on
{lean}`X`: both sides are computed from $`V \otimes \mathcal{O}_X^r \cong V^{\oplus r}` and
$`\chi(X, V^{\oplus r}) = r \cdot \chi(X, V)`. -/
theorem vectorBundleDegree_tensor_free {s : ℕ} (V : FixedRank X s) :
    vectorBundleDegree k (V.tensor (free X r)) = r * vectorBundleDegree k V := by
  have : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  have : HasBiproduct (C := X.Modules) fun _ : ULift.{u} (Fin r) ↦ V.obj.obj :=
    HasBiproduct.of_hasCoproduct _
  let e : (V.tensor (free X r)).obj.obj ≅ ⨁ fun _ : Fin r ↦ V.obj.obj :=
    -- `X.ringCatSheaf` and `TauCeti.SheafOfModules.ringCatSheaf X.sheaf` are definitionally equal.
    eqToIso (by rw [tensor_obj_obj, free_obj, FiniteLocallyFreeSheaf.free_obj]; rfl) ≪≫
      (V.obj.obj.biproductConstIsoTensorFree (R := X.sheaf) (ULift.{u} (Fin r))).symm ≪≫
      biproduct.whiskerEquiv (f := fun _ : ULift.{u} (Fin r) ↦ V.obj.obj)
        (g := fun _ : Fin r ↦ V.obj.obj) Equiv.ulift fun _ ↦ Iso.refl _
  rw [vectorBundleDegree_def, vectorBundleDegree_def, eulerCharBelow_congr k e,
    eulerCharBelow_biproduct_const, Fintype.card_fin]
  push_cast
  ring

/-- *The degree of a tensor product of vector bundles* (Stacks, Lemma 0AYX). On a proper integral
curve over {lean}`k`, possibly singular, for vector bundles {lean}`V` and {lean}`E` of constant
ranks {lean}`s` and {lean}`r`, $`\deg (V \otimes E) = r \cdot \deg V + s \cdot \deg E`. A twist
$`E \otimes L` contains $`\mathcal{O}_X^r` with finitely supported quotient
({name}`FixedRank.exists_mono_free_twist_finite_support`), which reduces the formula to the trivial
bundle and to twisting by line bundles. -/
theorem vectorBundleDegree_tensor_of_isCurveOver [X.IsCurveOver k] {s : ℕ}
    (V : FixedRank X s) (E : FixedRank X r) :
    vectorBundleDegree k (V.tensor E) =
      r * vectorBundleDegree k V + s * vectorBundleDegree k E := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr
      (AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  obtain ⟨L, φ, _, hfin⟩ := E.exists_mono_free_twist_finite_support
    (coheight_le_of_relativeDimensionLE_of_field (d := 1) (X ↘ Spec (.of k)))
  have hS := TauCeti.cokernelSequence_shortExact φ
  -- The modification `0 ⟶ 𝒪_X^r ⟶ E ⊗ L ⟶ T ⟶ 0` gives `deg (V ⊗ (E ⊗ L)) = r · deg V + s · χ(T)`
  -- and `deg (E ⊗ L) = χ(T)`.
  have h₁ :=
  vectorBundleDegree_tensor_eq_add_mul_eulerCharBelow_of_shortExact_of_finite_support_of_isCurveOver
    k hS hfin V
  have h₂ := vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_isCurveOver k hS
  have := finite_cohomology_of_isProper k E.obj.obj 0
  have := finite_cohomology_of_isProper k E.obj.obj 1
  have := finite_cohomology_of_isProper k (V.tensor E).obj.obj 0
  have := finite_cohomology_of_isProper k (V.tensor E).obj.obj 1
  -- Twisting by `L` adds `r · deg L` to `deg E` and `s r · deg L` to `deg (V ⊗ E)`.
  have h₃ := vectorBundleDegree_twist k E L
  have h₄ : vectorBundleDegree k (V.tensor (E.twist L)) =
      vectorBundleDegree k ((V.tensor E).twist L) :=
    vectorBundleDegree_congr k (eqToIso (by rw [tensor_obj_obj, twist_obj_obj]) ≪≫
      (α_ V.obj.obj E.obj.obj L.obj).symm ≪≫ eqToIso (by rw [twist_obj_obj, tensor_obj_obj]))
  rw [vectorBundleDegree_twist k (V.tensor E) L] at h₄
  rw [vectorBundleDegree_tensor_free] at h₁
  rw [vectorBundleDegree_free, zero_add] at h₂
  push_cast at h₄
  linear_combination h₁ - h₄ - (s : ℤ) * h₂ + (s : ℤ) * h₃

end Tensor

section PullbackOfIsCurveOver

open MonoidalCategory

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] {f : X ⟶ Y} [f.IsOver (Spec (.of k))]
  [IsFinite f] [Y.IsCurveOver k]

/-- *The degree of a vector bundle under finite flat pullback* (Stacks, Lemma 0AYZ). Let {lean}`Y`
be a proper integral curve over {lean}`k`, possibly singular, and $`f : X \longrightarrow Y` a
finite flat morphism over {lean}`k` of constant rank {lean}`d`. Then $`\deg f^* E = d \cdot \deg E`
for every vector bundle {lean}`E` of constant rank on {lean}`Y`. The scheme {lean}`X` may be
singular, reducible or nonreduced. -/
theorem vectorBundleDegree_pullback_of_finrank_eq_of_isCurveOver [Flat f] {d : ℕ}
    (hf : ∀ y, f.finrank y = d) (E : FixedRank Y r) :
    vectorBundleDegree k ((pullback f).obj E) = d * vectorBundleDegree k E := by
  have : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  -- The direct image `V = f_* 𝒪_X` is a vector bundle of rank `d` on `Y`.
  let V : FixedRank Y d := ⟨(FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ _),
    (isConstantRank_iff _ _).mpr fun y ↦ (rank_pushforward_unit_apply f y).trans (hf y)⟩
  have hV : V.obj.obj = (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) :=
    FiniteLocallyFreeSheaf.pushforward_obj_obj f _
  -- `χ(X, f^* E) = χ(Y, E ⊗ V)` by the projection formula, and `χ(X, 𝒪_X) = χ(Y, V)`.
  have h₁ : eulerCharBelow k X ((pullback f).obj E).obj.obj 2 =
      eulerCharBelow k Y (E.tensor V).obj.obj 2 := by
    rw [tensor_obj_obj, pullback_obj_obj, hV]
    exact ((eulerCharBelow_congr k (tensorPushforwardUnitIso f E.obj) 2).trans
      (Scheme.Hom.eulerCharBelow_pushforward_of_isAffineHom f k _ 2)).symm
  have h₂ : eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 =
      eulerCharBelow k Y V.obj.obj 2 := by
    rw [eulerCharBelow_congr k (InvertibleSheaf.trivialObjIsoUnit X), hV]
    exact (Scheme.Hom.eulerCharBelow_pushforward_of_isAffineHom f k _ 2).symm
  -- `deg (E ⊗ V) = d · deg E + r · deg V` on the curve `Y`.
  have h₃ := vectorBundleDegree_tensor_of_isCurveOver k E V
  rw [vectorBundleDegree_def k (E.tensor V), vectorBundleDegree_def k V] at h₃
  rw [vectorBundleDegree_def k ((pullback f).obj E), h₁, h₂]
  push_cast at h₃ ⊢
  linear_combination h₃

/-- *The degree of a vector bundle under pullback along a nonconstant map of curves* (Stacks, Lemma
0AYZ). Let {lean}`Y` be a proper integral curve over {lean}`k` whose codimension-one local rings are
discrete valuation rings and $`f : X \longrightarrow Y` a finite dominant morphism over {lean}`k`
from an integral scheme. Then $`\deg f^* E = [K(X) : f^* K(Y)] \cdot \deg E` for every vector bundle
{lean}`E` of constant rank on {lean}`Y`, the degree of {lean}`f` being that of the function field of
{lean}`X` over the image of the function field of {lean}`Y`. Flatness of {lean}`f` is automatic, as
the local rings of {lean}`Y` are valuation rings. -/
theorem vectorBundleDegree_pullback_eq_finrank_functionField_mul_of_isCurveOver
    [∀ y : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (y : Y))] [IsIntegral X]
    [IsDominant f] (E : FixedRank Y r) :
    vectorBundleDegree k ((pullback f).obj E) =
      Module.finrank f.functionFieldMap.hom.fieldRange X.functionField * vectorBundleDegree k E :=
  have : ∀ y : Y, ValuationRing (Y.presheaf.stalk y) :=
    Scheme.valuationRing_stalk_of_topologicalKrullDim_le_one
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have := f.flat_of_isDominant_of_valuationRing
  vectorBundleDegree_pullback_of_finrank_eq_of_isCurveOver k
    f.finrank_eq_finrank_fieldRange_functionFieldMap E

end PullbackOfIsCurveOver

section PullbackOfModification

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (f : Y ⟶ X) [f.IsOver (Spec (.of k))]
  [IsFinite f] [IsModification f]

/-- *The degree is unchanged by pullback along a finite modification.* Let {lean}`X` be a scheme of
dimension at most one, proper over {lean}`k`, and $`f : Y \longrightarrow X` a finite
scheme-theoretically dominant modification over {lean}`k`. Then $`\deg f^* E = \deg E` for every
vector bundle {lean}`E` of constant rank on {lean}`X`. This is the case of a finite birational
morphism in Stacks, Lemma 0AYZ. The scheme {lean}`X` need not be irreducible. -/
theorem vectorBundleDegree_pullback_of_isModification [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) [IsSchemeTheoreticallyDominant f] (E : FixedRank X r) :
    vectorBundleDegree k ((pullback f).obj E) = vectorBundleDegree k E := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  -- `Y` is finite, hence proper, over `X`, so its coherent cohomology is finite-dimensional.
  have : IsProper (Y ↘ Spec (.of k)) := by
    rw [← HomIsOver.comp_over (f := f) (S := Spec (.of k))]
    infer_instance
  have := finite_cohomology_of_isProper k (InvertibleSheaf.trivial Y).obj 0
  have := finite_cohomology_of_isProper k (InvertibleSheaf.trivial Y).obj 1
  have := finite_cohomology_of_isProper k ((pullback f).obj E).obj.obj 0
  have := finite_cohomology_of_isProper k ((pullback f).obj E).obj.obj 1
  rw [vectorBundleDegree_def, vectorBundleDegree_def,
    eulerCharBelow_pullback_eq_add_of_isModification E hX f k,
    eulerCharBelow_trivial_eq_add_of_isModification k hX f]
  ring

/-- *The degree of a vector bundle on a curve is that of its pullback to the normalization.* Let
{lean}`X` be a proper integral curve over {lean}`k`, possibly singular, and
$`f : Y \longrightarrow X` a finite modification over {lean}`k`, for instance the normalization of
{lean}`X` in its function field. Then $`\deg f^* E = \deg E` for every vector bundle {lean}`E` of
constant rank on {lean}`X`. -/
theorem vectorBundleDegree_pullback_of_isModification_of_isCurveOver [X.IsCurveOver k]
    (E : FixedRank X r) :
    vectorBundleDegree k ((pullback f).obj E) = vectorBundleDegree k E :=
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  vectorBundleDegree_pullback_of_isModification k f
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le E

end PullbackOfModification

section PullbackOfCurve

open Scheme.Hom in
/-- *The degree of a vector bundle under pullback along a nonconstant morphism of curves* (Stacks,
Lemma 0AYZ). Let $`f : X \longrightarrow Y` be a dominant, equivalently nonconstant
({name}`AlgebraicGeometry.Scheme.Hom.isDominant_iff_nontrivial_range`), morphism over {lean}`k` of
proper integral curves over {lean}`k`. Then $`\deg f^* E = [K(X) : f^* K(Y)] \cdot \deg E` for every
vector bundle {lean}`E` of constant rank on {lean}`Y`. Both curves may be singular. -/
theorem vectorBundleDegree_pullback {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [X.IsCurveOver k]
    [Y.IsCurveOver k] (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsDominant f]
    (E : FixedRank Y r) :
    vectorBundleDegree k ((pullback f).obj E) =
      Module.finrank f.functionFieldMap.hom.fieldRange X.functionField *
        vectorBundleDegree k E := by
  have := f.isFinite_of_isDominant_of_isCurveOver (k := k)
  -- The normalizations `νX : X' ⟶ X` and `νY : Y' ⟶ Y` in the function fields are finite
  -- modifications from regular curves.
  let ηX := X.fromSpecStalk (genericPoint X)
  let ηY := Y.fromSpecStalk (genericPoint Y)
  let νX := ηX.fromNormalization
  let νY := ηY.fromNormalization
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (Y ↘ Spec (.of k))
  have : ηX.normalization.IsCurveOver k := Scheme.IsCurveOver.isCurveOver_normalization k
  have : ηY.normalization.IsCurveOver k := Scheme.IsCurveOver.isCurveOver_normalization k
  have : IsRegular ηY.normalization := Scheme.IsCurveOver.isRegular_normalization k
  have : IsNoetherian ηY.normalization := Scheme.IsCurveOver.isNoetherian k _
  have := Scheme.IsCurveOver.isDiscreteValuationRing_stalk_normalization k (X := Y)
  -- `f` lifts to `g : X' ⟶ Y'`, since `X'` is also the normalization of `Y` in `K(X)`.
  let g : ηX.normalization ⟶ ηY.normalization := ηX.normalizationCompIntegralHom f ≫
    (ηX ≫ f).normalizationMap ηY (Spec.map f.functionFieldMap)
      f.SpecMap_functionFieldMap_fromSpecStalk
  have hg : g ≫ νY = νX ≫ f := by simp [g, νX, νY]
  have : g.IsOver (Spec (.of k)) := ⟨by
    rw [← comp_over νY (Spec (.of k)), reassoc_of% hg, comp_over f, comp_over νX]⟩
  -- `g` is dominant: precomposed with `Spec K(X) ⟶ X'` it is the dominant
  -- `Spec K(X) ⟶ Spec K(Y) ⟶ Y'`.
  have : IsDominant g := by
    have : IsDominant (ηX.toNormalization ≫ g) := by
      simpa [g] using
        (inferInstance : IsDominant (Spec.map f.functionFieldMap ≫ ηY.toNormalization))
    exact .of_comp ηX.toNormalization g
  have := g.isFinite_of_isDominant_of_isCurveOver (k := k)
  -- The modifications `νX` and `νY` have degree one, so `f` and `g` have the same degree.
  have hdeg : g.toRationalMap.topologicalDegree = f.toRationalMap.topologicalDegree := by
    have h := topologicalDegree_comp g νY
    rw [Scheme.RationalMap.topologicalDegree_congr (congrArg toRationalMap hg),
      topologicalDegree_comp,
      IsModification.topologicalDegree_toRationalMap νX,
      IsModification.topologicalDegree_toRationalMap νY] at h
    simpa using h.symm
  rw [← vectorBundleDegree_pullback_of_isModification_of_isCurveOver k νX,
    ← vectorBundleDegree_pullback_comp, ← hg, vectorBundleDegree_pullback_comp,
    vectorBundleDegree_pullback_eq_finrank_functionField_mul_of_isCurveOver k,
    vectorBundleDegree_pullback_of_isModification_of_isCurveOver k νY,
    ← topologicalDegree_toRationalMap, ← topologicalDegree_toRationalMap, hdeg]

end PullbackOfCurve

end FiniteLocallyFreeSheaf.FixedRank

end

end AlgebraicGeometry

end TauCeti
