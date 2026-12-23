/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Space
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.IdealSheaf.Rank
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Intersection numbers of line bundles with curves

Let $`X` be a scheme, $`k` a field and $`\iota : C \longrightarrow X` a morphism from a scheme $`C`
over $`k`, typically the inclusion of a proper curve in $`X`, such as an irreducible component of
the special fibre of a model of a curve over a discrete valuation ring with residue field $`k`. The
intersection number of a line bundle $`L` on $`X` with $`C` is the degree of its restriction to
$`C`,

$`(L \cdot C) = \deg_k(\iota^* L) = \chi(C, \iota^* L) - \chi(C, \mathcal{O}_C)`,

where the degree is the Euler-characteristic degree
{name (full := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree)}`LineBundleClass.eulerDegree`.
For a Cartier divisor $`D` on an integral scheme the intersection number $`(D \cdot C)` is that of
the class
{name (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toLineBundleClass)}`Scheme.CartierDivisor.toLineBundleClass`
of $`\mathcal{O}_X(D)`, and for an effective Cartier divisor with ideal sheaf
$`I = \mathcal{O}_X(-D)` it is that of the inverse of the class of $`I`. Defining the
pairing through line bundles makes it compatible with pullback and invariant under linear
equivalence, with no hypothesis on $`X`: a principal Cartier divisor has trivial class
({name (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toLineBundleClass_principalCartierDivisor)}`Scheme.CartierDivisor.toLineBundleClass_principalCartierDivisor`),
and the trivial class has intersection number zero with every curve
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_one)}`LineBundleClass.intersectionNumber_one`).

When $`D` is an effective Cartier divisor whose inverse image $`D \cap C` on $`C` is again an
effective Cartier divisor, that is, when $`C` meets $`D` properly, the intersection number is
computed by the scheme-theoretic intersection: on a proper curve $`C` over $`k` with
finite-dimensional $`H^0` and $`H^1` of $`\mathcal{O}_C`, the subscheme $`D \cap C` is finite over
$`k` and

$`(-D \cdot C) = -\dim_k \Gamma(D \cap C, \mathcal{O}_{D \cap C})`.

The finite scheme $`D \cap C` has finitely many points, and its degree over $`k` is the sum of the
local intersection multiplicities of $`D` and $`C` at them, the lengths
$`\mathcal{l}(\mathcal{O}_{D \cap C, z})` of the Artinian local rings of the intersection, weighted
by the residue degrees $`[\kappa(z) : k]`:

$`(D \cdot C) = \Sigma_{z \in D \cap C} [\kappa(z) : k] \cdot \mathcal{l}(\mathcal{O}_{D \cap C, z})`.

When $`C` is a closed subscheme of $`X` with ideal sheaf $`I_C`, the local ring of $`D \cap C` at a
point $`x` is $`\mathcal{O}_{X,x} / (I_D + I_C)_x`, so that the local intersection multiplicity at
$`x` is the length of $`\mathcal{O}_{X,x} / (I_D + I_C)_x`, as in the classical definition for
divisors on a surface.

On such a curve, singular, reducible or nonreduced as it may be, twisting by $`D` is additive:
$`(L(-D) \cdot C) = (L \cdot C) + (-D \cdot C)` and $`(L(D) \cdot C) = (L \cdot C) + (D \cdot C)`
for every line bundle $`L` whose restriction to $`C` has finite-dimensional $`H^0` and $`H^1`, and
$`(D \cdot C) = \dim_k \Gamma(D \cap C, \mathcal{O}_{D \cap C}) \ge 0`, with $`(D \cdot C) > 0`
exactly when $`C` meets $`D`. On a regular model, this computes the intersection numbers of a
component $`C` of the special fibre with the other components, which are effective Cartier divisors
meeting $`C` properly. Full additivity of $`L \mapsto (L \cdot C)` on $`\operatorname{Pic} X` holds
on every proper integral curve $`C` over $`k`, possibly singular, such as an irreducible component
of the special fibre with its reduced structure.

Two effective Cartier divisors $`D` and $`E` on $`X` which are proper curves over $`k`, and which
meet properly in the sense that each cuts out an effective Cartier divisor on the other, have
$`(-D \cdot E) = (-E \cdot D)`, both being $`-\dim_k \Gamma(D \cap E, \mathcal{O}_{D \cap E})` for
the same intersection $`D \cap E = D \times_X E`, and so also $`(D \cdot E) = (E \cdot D)`. The
structures of $`D` and $`E` as schemes over $`k` need only agree on $`D \cap E`, as they do for
curves in the special fibre of a scheme over a discrete valuation ring with residue field $`k`. For
two distinct components of the special fibre of a regular model, which are effective Cartier
divisors meeting properly, these are the off-diagonal entries of the intersection matrix.

## Main declarations

* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber)}`LineBundleClass.intersectionNumber`:
  the intersection number $`(a \cdot C)` of a line-bundle class $`a` on $`X` with
  $`\iota : C \longrightarrow X`, equal to
  $`\chi(C, \iota^* L) - \chi(C, \iota^* \mathcal{O}_X)` for the class of $`L`
  ({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_mk_eq_eulerCharBelow_sub)}`LineBundleClass.intersectionNumber_mk_eq_eulerCharBelow_sub`);
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_pullback)}`LineBundleClass.intersectionNumber_pullback`:
  compatibility with pullback along a morphism $`g : X \longrightarrow Y`,
  $`(g^* a \cdot C) = (a \cdot (\iota \gg g))` with $`C` mapping to $`Y` by $`\iota \gg g`; when
  $`C` maps finitely and flatly onto a curve, the projection formula with the degree of $`C` over
  that curve is
  {name (scope := "TauCeti.AlgebraicGeometry.IntersectionNumber.ProjectionFormula")}`TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_pullback_of_finrank_eq`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_comp_of_isIso)}`LineBundleClass.intersectionNumber_comp_of_isIso`:
  invariance of the intersection number under precomposition with an isomorphism of curves over
  $`k`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_eq_zero_of_eq_comp)}`LineBundleClass.intersectionNumber_eq_zero_of_eq_comp`:
  every class has intersection number zero with a curve contracted to a point; combined with
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_pullback)}`intersectionNumber_pullback`
  applied to $`\iota \gg g`, so does every pullback along a morphism $`g` contracting the curve;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_eq_zero_of_isEmpty)}`LineBundleClass.intersectionNumber_eq_zero_of_isEmpty`:
  every class has intersection number zero with an empty scheme;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_mk_toInvertibleSheaf)}`LineBundleClass.intersectionNumber_mk_toInvertibleSheaf`:
  $`(-D \cdot C) = -\dim_k \Gamma(D \cap C)` for an effective Cartier divisor $`D` meeting a proper
  curve $`C` properly;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum)}`LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum`:
  $`(D \cdot C)` is the sum over $`y : C` of
  $`[\kappa(y) : k] \cdot \mathcal{l}(\mathcal{O}_{C,y} / I_{\iota(y)}\mathcal{O}_{C,y})`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_isClosedImmersion)}`LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_isClosedImmersion`:
  for a closed curve, the local lengths are computed as
  $`\mathcal{l}(\mathcal{O}_{X,\iota(y)} / (I_D + I_C)_{\iota(y)})`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_residueDegree_eq)}`LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_residueDegree_eq`:
  the ambient sum over $`x : X` with compatible residue degrees;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf)}`LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf`:
  $`(D \cdot C) = \dim_k \Gamma(D \cap C)` for an effective Cartier divisor $`D` meeting a proper
  curve $`C` properly, so that $`(D \cdot C) \ge 0`
  ({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_nonneg)}`LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_nonneg`),
  with equality exactly when $`C` does not meet $`D`
  ({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_pos_iff)}`LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_pos_iff`);
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_mk_mul_mk_toInvertibleSheaf)}`LineBundleClass.intersectionNumber_mk_mul_mk_toInvertibleSheaf`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_mk_mul_inv_mk_toInvertibleSheaf)}`LineBundleClass.intersectionNumber_mk_mul_inv_mk_toInvertibleSheaf`:
  additivity of twisting a line bundle by an effective Cartier divisor meeting a proper curve
  properly;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_mul_of_isIntegral)}`LineBundleClass.intersectionNumber_mul_of_isIntegral`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_inv_of_isIntegral)}`LineBundleClass.intersectionNumber_inv_of_isIntegral`:
  additivity on a proper integral curve, possibly singular, with
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_pow_of_isIntegral)}`LineBundleClass.intersectionNumber_pow_of_isIntegral`,
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_zpow_of_isIntegral)}`LineBundleClass.intersectionNumber_zpow_of_isIntegral`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_prod_of_isIntegral)}`LineBundleClass.intersectionNumber_prod_of_isIntegral`
  for powers and finite products;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_mul_of_isClosedImmersion)}`LineBundleClass.intersectionNumber_mul_of_isClosedImmersion`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_inv_of_isClosedImmersion)}`LineBundleClass.intersectionNumber_inv_of_isClosedImmersion`:
  additivity on an integral closed curve, possibly singular, of a proper scheme over $`k`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_eq_eulerDegree_of_isClosedImmersion)}`LineBundleClass.intersectionNumber_eq_eulerDegree_of_isClosedImmersion`:
  on an integral scheme of dimension at most one, the only integral closed curve is the scheme
  itself, so the intersection number with it is the degree;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumberHom)}`LineBundleClass.intersectionNumberHom`:
  the intersection number with a proper integral scheme of dimension at most one as an additive
  homomorphism $`\operatorname{Pic}(X) \to \mathbb{Z}`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_mk_toInvertibleSheaf_comm)}`LineBundleClass.intersectionNumber_mk_toInvertibleSheaf_comm`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_comm)}`LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_comm`:
  $`(-D \cdot E) = (-E \cdot D)` and $`(D \cdot E) = (E \cdot D)` for effective Cartier divisors
  $`D` and $`E` meeting properly;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_nonneg_of_ne)}`LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_nonneg_of_ne`:
  distinct prime divisors on a locally Noetherian scheme with factorial domain stalks have
  nonnegative intersection number when the tested divisor is a proper curve.

## References

* [The Stacks Project, Tag 0AYQ](https://stacks.math.columbia.edu/tag/0AYQ): degrees of invertible
  modules on proper curves, and [Section 55.9](https://stacks.math.columbia.edu/tag/0C9U), where the
  intersection numbers of the components of the special fibre of a regular model are the degrees
  $`\deg(\mathcal{O}_X(C_i)|_{C_j})`.
* Q. Liu, _Algebraic Geometry and Arithmetic Curves_, Section 9.1, on intersection numbers of
  divisors with vertical curves on arithmetic surfaces, defined there as sums over closed points of
  local intersection multiplicities weighted by residue degrees and compared with the degrees of
  restrictions of line bundles.
* The power formulas generalize statements from split 11 of the Tau Ceti lookahead branch
  [lookahead/StableReduction/relative-ampleness][TauCetiw2fresh-branch] of
  [roed-math/TauCeti-w2-fresh](https://github.com/roed-math/TauCeti-w2-fresh), at commit
  [efa6fc8][TauCetiw2fresh-efa6fc8]:
  {url}`https://github.com/roed-math/TauCeti-w2-fresh/tree/efa6fc8f3735429eb3c763c1304db4db05ff5394`.

[TauCetiw2fresh-efa6fc8]: https://github.com/roed-math/TauCeti-w2-fresh/tree/efa6fc8f3735429eb3c763c1304db4db05ff5394
[TauCetiw2fresh-branch]: https://github.com/roed-math/TauCeti-w2-fresh/tree/lookahead/StableReduction/relative-ampleness
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace LineBundleClass

variable (k : Type u) [Field k] {X Y C : Scheme.{u}} [C.Over (Spec (.of k))] (ι : C ⟶ X)

/-- The *intersection number* $`(a \cdot C)` of a line-bundle class {lean}`a` on {lean}`X` with a
scheme {lean}`C` over the field {lean}`k` mapping to {lean}`X` by {lean}`ι`: the
Euler-characteristic degree over {lean}`k` of the pullback of {lean}`a` to {lean}`C`. For a proper
curve {lean}`C` this is the degree of the restriction of {lean}`a` to {lean}`C`. -/
def intersectionNumber (a : LineBundleClass X) : ℤ :=
  eulerDegree k (pullback ι a)

/-- The intersection number is the degree of the pulled-back class. -/
lemma intersectionNumber_def (a : LineBundleClass X) :
    intersectionNumber k ι a = eulerDegree k (pullback ι a) :=
  (rfl)

/-- The intersection number of the class of {lean}`L` is the degree of the pullback of {lean}`L`. -/
lemma intersectionNumber_mk (L : InvertibleSheaf X) :
    intersectionNumber k ι (mk L) = ((InvertibleSheaf.pullback ι).obj L).eulerDegree k := by
  rw [intersectionNumber_def, pullback_mk, eulerDegree_mk]

/-- The trivial class has intersection number zero with every curve. -/
@[simp]
lemma intersectionNumber_one : intersectionNumber k ι (1 : LineBundleClass X) = 0 := by
  rw [intersectionNumber_def, pullback_one, eulerDegree_one]

/-- The intersection number of the class of {lean}`L` with $`\iota : C \longrightarrow X` is
$`\chi(C, \iota^* L) - \chi(C, \iota^* \mathcal{O}_X)`, with $`\chi = \dim H^0 - \dim H^1`. -/
lemma intersectionNumber_mk_eq_eulerCharBelow_sub (L : InvertibleSheaf X) :
    intersectionNumber k ι (mk L) =
      Scheme.Modules.eulerCharBelow k C ((InvertibleSheaf.pullback ι).obj L).obj 2 -
        Scheme.Modules.eulerCharBelow k C
          ((InvertibleSheaf.pullback ι).obj (InvertibleSheaf.trivial X)).obj 2 := by
  have h := intersectionNumber_one k ι
  rw [← mk_trivial, intersectionNumber_mk, InvertibleSheaf.eulerDegree_def] at h
  rw [intersectionNumber_mk, InvertibleSheaf.eulerDegree_def]
  linarith

/-- *Compatibility with pullback.* The intersection number of the pullback of a class {lean}`a`
along $`g : X \longrightarrow Y` with $`\iota : C \longrightarrow X` is the intersection number of
{lean}`a` with $`\iota \gg g`. -/
@[simp]
lemma intersectionNumber_pullback (g : X ⟶ Y) (a : LineBundleClass Y) :
    intersectionNumber k ι (pullback g a) = intersectionNumber k (ι ≫ g) a := by
  rw [intersectionNumber_def, intersectionNumber_def, pullback_comp]

variable {k ι} in
/-- *Invariance under isomorphism of the curve.* Precomposing $`\iota : C \longrightarrow X` with an
isomorphism $`e : C' \longrightarrow C` over {lean}`k` does not change the intersection number. -/
theorem intersectionNumber_comp_of_isIso {C' : Scheme.{u}} [C'.Over (Spec (.of k))] (e : C' ⟶ C)
    [IsIso e] (he : e ≫ (C ↘ Spec (.of k)) = C' ↘ Spec (.of k)) (a : LineBundleClass X) :
    intersectionNumber k (e ≫ ι) a = intersectionNumber k ι a := by
  rw [intersectionNumber_def, intersectionNumber_def, ← pullback_comp,
    eulerDegree_pullback_of_isIso e he]

/-- *Contracted curves.* If {lean}`ι` factors through a scheme {lean}`T` all of whose points
specialize to one point, for instance the spectrum of a local ring or of the residue field of a
point of {lean}`X`, then every class has intersection number zero with {lean}`C`. -/
theorem intersectionNumber_eq_zero_of_eq_comp {T : Scheme.{u}} (h : C ⟶ T) (j : T ⟶ X)
    (w : ι = h ≫ j) {t : T} (ht : ∀ y : T, y ⤳ t) (a : LineBundleClass X) :
    intersectionNumber k ι a = 0 := by
  rw [intersectionNumber_def, w, ← pullback_comp, eq_one_of_forall_specializes ht (pullback j a),
    pullback_one, eulerDegree_one]

/-- *Empty curves.* Every class has intersection number zero with an empty scheme, on which every
sheaf of modules has trivial cohomology. -/
@[simp]
theorem intersectionNumber_eq_zero_of_isEmpty [IsEmpty C] (a : LineBundleClass X) :
    intersectionNumber k ι a = 0 := by
  have (M : C.Modules) (j : ℕ) := M.subsingleton_cohomology_of_isEmpty j
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [intersectionNumber_mk, InvertibleSheaf.eulerDegree_eq_finrank_sub]
  simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, sub_self]

section Effective

variable [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1)]

/-- *Intersecting with an effective Cartier divisor.* Let $`D` be an effective Cartier divisor on
{lean}`X` with ideal sheaf $`I = \mathcal{O}_X(-D)`, and let {lean}`C` be a proper curve over
{lean}`k` with finite-dimensional $`H^0(C, \mathcal{O}_C)` and $`H^1(C, \mathcal{O}_C)`, on which
the inverse image $`D \cap C` of $`D` is an effective Cartier divisor. Then
$`(-D \cdot C) = -\dim_k \Gamma(D \cap C, \mathcal{O}_{D \cap C})`, the dimension being the rank of
the finite morphism $`D \cap C \longrightarrow \operatorname{Spec} k` at the point {lean}`s`. -/
theorem intersectionNumber_mk_toInvertibleSheaf {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) (s : Spec (.of k)) :
    intersectionNumber k ι (mk hI.toInvertibleSheaf) =
      -(((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)).finrank s : ℤ) := by
  -- Over a field every effective Cartier divisor is relative, hence finite on a proper curve.
  have : IsFinite ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  rw [intersectionNumber_def, hI.pullback_mk_toInvertibleSheaf hI', eulerDegree_mk]
  exact hI'.eulerDegree_toInvertibleSheaf k _ s

/-- *Intersecting with $`\mathcal{O}_X(D)`.* Let $`D` be an effective Cartier divisor on {lean}`X`
with ideal sheaf $`I = \mathcal{O}_X(-D)`, so that $`\mathcal{O}_X(D)` has class the inverse of that
of {lean}`I`. On a proper curve {lean}`C` over {lean}`k` with finite-dimensional
$`H^0(C, \mathcal{O}_C)` and $`H^1(C, \mathcal{O}_C)`, if {lean}`C` meets $`D` properly then
$`(D \cdot C) = \dim_k \Gamma(D \cap C, \mathcal{O}_{D \cap C})`. In particular
$`(D \cdot C) \ge 0`. The curve {lean}`C` may be singular, reducible or nonreduced. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) (s : Spec (.of k)) :
    intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ =
      ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)).finrank s := by
  have : IsFinite ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  rw [intersectionNumber_def, pullback_inv, hI.pullback_mk_toInvertibleSheaf hI']
  exact hI'.eulerDegree_inv_mk_toInvertibleSheaf k _ s

/-- *The intersection number is a sum of local intersection multiplicities.* For an effective
Cartier divisor $`D` with ideal sheaf {lean}`I` meeting the proper curve {lean}`C` properly,
$`(D \cdot C)` is
$`\Sigma_y [\kappa(y) : k] \cdot \mathcal{l}(\mathcal{O}_{C,y} / I_{\iota(y)}\mathcal{O}_{C,y})`.
Only the finitely many points of $`D \cap C` contribute to the sum over {lean}`C`. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ = ∑ᶠ y : C,
      ((C ↘ Spec (.of k)).residueDegree y : ℤ) *
        (Module.length (C.presheaf.stalk y)
          (C.presheaf.stalk y ⧸ (I.stalkIdeal (ι y)).map (ι.stalkMap y).hom)).toNat := by
  have : IsFinite ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  rw [intersectionNumber_def, pullback_inv, hI.pullback_mk_toInvertibleSheaf hI',
    hI'.eulerDegree_inv_mk_toInvertibleSheaf_eq_finsum k _]
  apply finsum_congr
  intro y
  rw [Scheme.IdealSheafData.stalkIdeal_comap]

/-- For a closed curve immersion {lean}`ι`, the local intersection multiplicity is the length of
$`\mathcal{O}_{X,\iota(y)} / (I_{\iota(y)} + \ker(\iota)_{\iota(y)})` over the ambient local ring.
-/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_isClosedImmersion
    [IsClosedImmersion ι] {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ = ∑ᶠ y : C,
      ((C ↘ Spec (.of k)).residueDegree y : ℤ) *
        (Module.length (X.presheaf.stalk (ι y))
          (X.presheaf.stalk (ι y) ⧸
            (I.stalkIdeal (ι y) ⊔ ι.ker.stalkIdeal (ι y)))).toNat := by
  rw [intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum k ι hI hI']
  apply finsum_congr
  intro y
  rw [← Scheme.Hom.ker_stalkMap_of_isClosedImmersion ι y]
  exact congrArg (fun L ↦ ((C ↘ Spec (.of k)).residueDegree y : ℤ) * (L.toNat : ℤ))
    (Ideal.length_quotient_map_of_surjective (I.stalkIdeal (ι y)) (ι.stalkMap_surjective y))

/-- The ambient-point formula for a closed curve: if {lean}`f` computes its residue degrees over
{lean}`k`, the intersection number is the sum over {lean}`X` of the ambient local quotient lengths
weighted by {lean}`f.residueDegree`. Points outside the curve contribute zero. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_residueDegree_eq
    [IsClosedImmersion ι] {S : Scheme.{u}} (f : X ⟶ S)
    (hf : ∀ y, (C ↘ Spec (.of k)).residueDegree y = f.residueDegree (ι y))
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hI' : (I.comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ = ∑ᶠ x : X,
      (f.residueDegree x : ℤ) * (Module.length (X.presheaf.stalk x)
        (X.presheaf.stalk x ⧸ (I.stalkIdeal x ⊔ ι.ker.stalkIdeal x))).toNat := by
  have : IsFinite ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  rw [intersectionNumber_inv_mk_toInvertibleSheaf k ι hI hI' default,
    Scheme.Hom.finrank_eq_finsum_of_isClosedImmersion _ ((I.comap ι).subschemeι ≫ ι) f
      (fun z ↦ by
        rw [Scheme.Hom.residueDegree_comp,
          Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks (I.comap ι).subschemeι z,
          mul_one, hf,
          Scheme.Hom.comp_apply])]
  rw [← Scheme.IdealSheafData.map, Scheme.IdealSheafData.map_comap_of_isClosedImmersion]
  refine ((Nat.castAddMonoidHom ℤ).map_finsum_of_injective Nat.cast_injective _).trans ?_
  apply finsum_congr
  intro x
  rw [Scheme.IdealSheafData.stalkIdeal_sup]
  exact Nat.cast_mul _ _

/-- *Effective Cartier divisors meeting a curve properly meet it nonnegatively.* Let $`D` be an
effective Cartier divisor on {lean}`X` with ideal sheaf $`I = \mathcal{O}_X(-D)`, and let {lean}`C`
be a proper curve over {lean}`k` with finite-dimensional $`H^0(C, \mathcal{O}_C)` and
$`H^1(C, \mathcal{O}_C)` meeting $`D` properly. Then $`(D \cdot C) \ge 0`. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_nonneg {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) :
    0 ≤ intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ := by
  rw [intersectionNumber_inv_mk_toInvertibleSheaf k ι hI hI' default]
  exact Nat.cast_nonneg _

/-- *Effective Cartier divisors meet a curve positively exactly when they meet it.* Let $`D` be an
effective Cartier divisor on {lean}`X` with ideal sheaf $`I = \mathcal{O}_X(-D)`, and let {lean}`C`
be a proper curve over {lean}`k` with finite-dimensional $`H^0(C, \mathcal{O}_C)` and
$`H^1(C, \mathcal{O}_C)` meeting $`D` properly. Then $`(D \cdot C) > 0` if and only if {lean}`C`
meets $`D`, that is, some point of {lean}`C` maps into the support of $`D`: the finite scheme
$`D \cap C` has positive length exactly when it is nonempty. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_pos_iff {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) :
    0 < intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ ↔ (ι ⁻¹' I.support).Nonempty := by
  have : IsFinite ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  rw [intersectionNumber_inv_mk_toInvertibleSheaf k ι hI hI' default, Nat.cast_pos,
    Nat.pos_iff_ne_zero, Ne, Scheme.Hom.finrank_eq_zero_iff_notMem_range, not_not]
  -- `Spec k` has a single point, so it lies in the range exactly when `D ∩ C` is nonempty.
  rw [← TopologicalSpace.Closeds.coe_preimage I.support ι.continuous,
    ← Scheme.IdealSheafData.support_comap, ← Scheme.IdealSheafData.range_subschemeι,
    Set.range_nonempty_iff_nonempty]
  exact ⟨fun ⟨x, _⟩ ↦ ⟨x⟩, fun ⟨x⟩ ↦ ⟨x, Subsingleton.elim _ _⟩⟩

variable {I : X.IdealSheafData} (L : InvertibleSheaf X)
  [FiniteDimensional k (Cohomology ((InvertibleSheaf.pullback ι).obj L).obj 0)]
  [FiniteDimensional k (Cohomology ((InvertibleSheaf.pullback ι).obj L).obj 1)]

/-- *Additivity along an effective Cartier divisor.* Let $`D` be an effective Cartier divisor on
{lean}`X` with ideal sheaf $`I = \mathcal{O}_X(-D)` meeting a proper curve {lean}`C` over {lean}`k`
properly, where {lean}`C` has finite-dimensional $`H^0` and $`H^1` of its structure sheaf. For a
line bundle {lean}`L` on {lean}`X` whose restriction to {lean}`C` has finite-dimensional $`H^0` and
$`H^1`, $`(L(-D) \cdot C) = (L \cdot C) + (-D \cdot C)`. The curve {lean}`C` may be singular,
reducible or nonreduced. -/
theorem intersectionNumber_mk_mul_mk_toInvertibleSheaf (hI : I.IsEffectiveCartier)
    (hI' : (I.comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk L * mk hI.toInvertibleSheaf) =
      intersectionNumber k ι (mk L) + intersectionNumber k ι (mk hI.toInvertibleSheaf) := by
  have : IsFinite ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  rw [intersectionNumber_def, pullback_mul, pullback_mk, hI.pullback_mk_toInvertibleSheaf hI',
    hI'.eulerDegree_mk_mul_mk_toInvertibleSheaf k, intersectionNumber_mk, intersectionNumber_def,
    hI.pullback_mk_toInvertibleSheaf hI', eulerDegree_mk]

/-- *Additivity along the inverse of an effective Cartier divisor.* Let $`D` be an effective Cartier
divisor on {lean}`X` with ideal sheaf $`I = \mathcal{O}_X(-D)` meeting a proper curve {lean}`C` over
{lean}`k` properly, where {lean}`C` has finite-dimensional $`H^0` and $`H^1` of its structure sheaf.
For a line bundle {lean}`L` on {lean}`X` whose restriction to {lean}`C` has finite-dimensional
$`H^0` and $`H^1`, $`(L(D) \cdot C) = (L \cdot C) + (D \cdot C)`. -/
theorem intersectionNumber_mk_mul_inv_mk_toInvertibleSheaf (hI : I.IsEffectiveCartier)
    (hI' : (I.comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk L * (mk hI.toInvertibleSheaf)⁻¹) =
      intersectionNumber k ι (mk L) + intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ := by
  have : IsFinite ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  rw [intersectionNumber_def, pullback_mul, pullback_mk, pullback_inv,
    hI.pullback_mk_toInvertibleSheaf hI', hI'.eulerDegree_mk_mul_inv_mk_toInvertibleSheaf k,
    hI'.eulerDegree_toInvertibleSheaf k _ default, intersectionNumber_mk,
    intersectionNumber_inv_mk_toInvertibleSheaf k ι hI hI' default, sub_neg_eq_add]

end Effective

section Integral

variable [IsIntegral C] [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]

/-- *Additivity of the intersection number* with a proper integral scheme {lean}`C` over {lean}`k`
of dimension at most one. This covers an irreducible component, with its reduced structure, of the
special fibre of a regular model. -/
@[simp]
theorem intersectionNumber_mul_of_isIntegral (a b : LineBundleClass X) :
    intersectionNumber k ι (a * b) = intersectionNumber k ι a + intersectionNumber k ι b := by
  have hC := (relativeDimensionLE_iff_of_field (C ↘ Spec (.of k))).mp
    (inferInstance : RelativeDimensionLE 1 (C ↘ Spec (.of k)))
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k hC
  simp only [intersectionNumber_def, pullback_mul]
  exact eulerDegree_mul_of_isIntegral k _ _

/-- The inverse class has the opposite intersection number with a proper integral scheme over
{lean}`k` of dimension at most one. -/
@[simp]
theorem intersectionNumber_inv_of_isIntegral (a : LineBundleClass X) :
    intersectionNumber k ι a⁻¹ = -intersectionNumber k ι a := by
  rw [eq_neg_iff_add_eq_zero, ← intersectionNumber_mul_of_isIntegral, inv_mul_cancel,
    intersectionNumber_one]

/-- The intersection number of a power of a class with a proper integral scheme over {lean}`k` of
dimension at most one is the corresponding multiple. -/
@[simp]
theorem intersectionNumber_pow_of_isIntegral (a : LineBundleClass X) (n : ℕ) :
    intersectionNumber k ι (a ^ n) = n * intersectionNumber k ι a := by
  simp only [intersectionNumber_def, pullback_pow, eulerDegree_pow_of_isIntegral]

/-- The intersection number of an integer power of a class with a proper integral scheme over
{lean}`k` of dimension at most one is the corresponding multiple. -/
@[simp]
theorem intersectionNumber_zpow_of_isIntegral (a : LineBundleClass X) (n : ℤ) :
    intersectionNumber k ι (a ^ n) = n * intersectionNumber k ι a := by
  simp only [intersectionNumber_def, pullback_zpow, eulerDegree_zpow_of_isIntegral]

/-- The intersection number of a finite product of classes with a proper integral scheme over
{lean}`k` of dimension at most one is the sum of their intersection numbers. -/
@[simp]
theorem intersectionNumber_prod_of_isIntegral {α : Type*} (s : Finset α)
    (a : α → LineBundleClass X) :
    intersectionNumber k ι (∏ i ∈ s, a i) = ∑ i ∈ s, intersectionNumber k ι (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, intersectionNumber_mul_of_isIntegral, ih]

/-- The intersection number with a proper integral scheme over {lean}`k` of dimension at most one,
as a homomorphism of additive groups from $`\operatorname{Pic} X` to $`\mathbb{Z}` on the additively
written Picard group. -/
def intersectionNumberHom : Additive (LineBundleClass X) →+ ℤ :=
  AddMonoidHom.mk' (fun a ↦ intersectionNumber k ι a.toMul)
    fun a b ↦ intersectionNumber_mul_of_isIntegral k ι a.toMul b.toMul

/-- The intersection-number homomorphism evaluates to the intersection number. -/
@[simp]
lemma intersectionNumberHom_apply (a : Additive (LineBundleClass X)) :
    intersectionNumberHom k ι a = intersectionNumber k ι a.toMul :=
  (rfl)

end Integral

section ClosedImmersion

variable [IsIntegral C] [IsClosedImmersion ι] {x : X ⟶ Spec (.of k)} [IsProper x]

/-- *Additivity on closed curves.* The intersection number with an integral closed curve {lean}`C`
of a proper {lean}`k`-scheme is additive; {lean}`C` may be singular. -/
theorem intersectionNumber_mul_of_isClosedImmersion (hι : C ↘ Spec (.of k) = ι ≫ x)
    (hC : topologicalKrullDim C = 1) (a b : LineBundleClass X) :
    intersectionNumber k ι (a * b) = intersectionNumber k ι a + intersectionNumber k ι b := by
  have : IsProper (C ↘ Spec (.of k)) := hι ▸ inferInstance
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).2 hC.le
  exact intersectionNumber_mul_of_isIntegral k ι a b

/-- The intersection number with an integral closed curve of a proper {lean}`k`-scheme changes sign
under inversion. -/
theorem intersectionNumber_inv_of_isClosedImmersion (hι : C ↘ Spec (.of k) = ι ≫ x)
    (hC : topologicalKrullDim C = 1) (a : LineBundleClass X) :
    intersectionNumber k ι a⁻¹ = -intersectionNumber k ι a := by
  have : IsProper (C ↘ Spec (.of k)) := hι ▸ inferInstance
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).2 hC.le
  exact intersectionNumber_inv_of_isIntegral k ι a

end ClosedImmersion

section Curve

variable [IrreducibleSpace C] [IsClosedImmersion ι] [X.Over (Spec (.of k))] [IsIntegral X]

/-- *Curves on a curve.* On an integral {lean}`k`-scheme {lean}`X` of dimension at most one, the
intersection number of a class with an irreducible closed curve {lean}`C` over {lean}`k` is the
degree of the class on {lean}`X`: the curve is all of {lean}`X`. -/
theorem intersectionNumber_eq_eulerDegree_of_isClosedImmersion
    (hX : topologicalKrullDim X ≤ 1) (hι : C ↘ Spec (.of k) = ι ≫ (X ↘ Spec (.of k)))
    (hC : topologicalKrullDim C = 1) (a : LineBundleClass X) :
    intersectionNumber k ι a = eulerDegree k a := by
  have : Nontrivial C := nontrivial_of_topologicalKrullDim_pos (by rw [hC]; decide)
  have := Scheme.surjective_of_isClosedImmersion hX ι
  have := isIso_of_isClosedImmersion_of_surjective ι
  rw [intersectionNumber_def, eulerDegree_pullback_of_isIso ι hι.symm]

end Curve

section Symmetric

variable {D E : X.IdealSheafData} [D.subscheme.Over (Spec (.of k))]
  [E.subscheme.Over (Spec (.of k))]

section Effective

variable [IsProper (D.subscheme ↘ Spec (.of k))]
  [RelativeDimensionLE 1 (D.subscheme ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial D.subscheme).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial D.subscheme).obj 1)]
  [IsProper (E.subscheme ↘ Spec (.of k))]
  [RelativeDimensionLE 1 (E.subscheme ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial E.subscheme).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial E.subscheme).obj 1)]

/-- *Symmetry of the intersection pairing of effective Cartier divisors.* Let {lean}`D` and
{lean}`E` be effective Cartier divisors on {lean}`X` which are proper curves over {lean}`k` with
finite-dimensional $`H^0` and $`H^1` of their structure sheaves, whose structure morphisms to
$`\operatorname{Spec} k` agree on $`D \times_X E`, and which meet properly: the inverse image of
each on the other is an effective Cartier divisor. Then $`(-D \cdot E) = (-E \cdot D)`, both sides
being $`-\dim_k \Gamma(D \cap E, \mathcal{O}_{D \cap E})`. -/
theorem intersectionNumber_mk_toInvertibleSheaf_comm (hD : D.IsEffectiveCartier)
    (hE : E.IsEffectiveCartier) (hDE : (D.comap E.subschemeι).IsEffectiveCartier)
    (hED : (E.comap D.subschemeι).IsEffectiveCartier)
    (w : pullback.fst E.subschemeι D.subschemeι ≫ E.subscheme ↘ Spec (.of k) =
      pullback.snd E.subschemeι D.subschemeι ≫ D.subscheme ↘ Spec (.of k)) :
    intersectionNumber k E.subschemeι (mk hD.toInvertibleSheaf) =
      intersectionNumber k D.subschemeι (mk hE.toInvertibleSheaf) := by
  -- Over a field every effective Cartier divisor is relative, hence finite on a proper curve.
  have : IsFinite ((E.comap D.subschemeι).subschemeι ≫ D.subscheme ↘ Spec (.of k)) :=
    hED.isFinite_subschemeι_comp
  rw [intersectionNumber_mk_toInvertibleSheaf k _ hD hDE default,
    intersectionNumber_mk_toInvertibleSheaf k _ hE hED default,
    Scheme.IdealSheafData.finrank_comap_subschemeι_comm _ _ w]

/-- *Symmetry of the intersection pairing on curves.* Let {lean}`D` and {lean}`E` be effective
Cartier divisors on {lean}`X` which are proper curves over {lean}`k` with finite-dimensional $`H^0`
and $`H^1` of their structure sheaves, whose structure morphisms to $`\operatorname{Spec} k` agree
on $`D \times_X E`, and which meet properly. Then $`(D \cdot E) = (E \cdot D)`, both sides being
$`\dim_k \Gamma(D \cap E, \mathcal{O}_{D \cap E})`. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_comm (hD : D.IsEffectiveCartier)
    (hE : E.IsEffectiveCartier) (hDE : (D.comap E.subschemeι).IsEffectiveCartier)
    (hED : (E.comap D.subschemeι).IsEffectiveCartier)
    (w : pullback.fst E.subschemeι D.subschemeι ≫ E.subscheme ↘ Spec (.of k) =
      pullback.snd E.subschemeι D.subschemeι ≫ D.subscheme ↘ Spec (.of k)) :
    intersectionNumber k E.subschemeι (mk hD.toInvertibleSheaf)⁻¹ =
      intersectionNumber k D.subschemeι (mk hE.toInvertibleSheaf)⁻¹ := by
  have : IsFinite ((E.comap D.subschemeι).subschemeι ≫ D.subscheme ↘ Spec (.of k)) :=
    hED.isFinite_subschemeι_comp
  rw [intersectionNumber_inv_mk_toInvertibleSheaf k _ hD hDE default,
    intersectionNumber_inv_mk_toInvertibleSheaf k _ hE hED default,
    Scheme.IdealSheafData.finrank_comap_subschemeι_comm _ _ w]

end Effective

end Symmetric

section PrimeDivisor

open Order
open _root_.AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal
  isEffectiveCartier_vanishingIdeal_closure_singleton
  isEffectiveCartier_comap_subschemeι_vanishingIdeal_closure_singleton)

/-- *Distinct prime divisors meet nonnegatively.* Let $`\eta \ne \eta'` be codimension-one points of
a locally Noetherian scheme {lean}`X` with factorial domain stalks, and suppose that the closure
$`C` of {lean}`η`, with its reduced structure, is a proper curve over a field {lean}`k`. Then the
intersection number of the prime divisor $`C'`, the closure of {lean}`η'`, with $`C` is nonnegative:
$`(C' \cdot C) = \dim_k \Gamma(C' \cap C) \ge 0`. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_nonneg_of_ne
    [IsLocallyNoetherian X] [∀ x : X, IsDomain (X.presheaf.stalk x)]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {η η' : CodimensionOnePoint X} (hne : η ≠ η')
    [(vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme.Over (Spec (.of k))]
    [IsProper ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘ Spec (.of k))]
    [RelativeDimensionLE 1
      ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘ Spec (.of k))] :
    0 ≤ intersectionNumber k (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subschemeι
      (mk (isEffectiveCartier_vanishingIdeal_closure_singleton
        η'.property).toInvertibleSheaf)⁻¹ := by
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    ((relativeDimensionLE_iff_of_field
      ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘ Spec (.of k))).mp
      inferInstance)
  exact intersectionNumber_inv_mk_toInvertibleSheaf_nonneg k _ _
    (isEffectiveCartier_comap_subschemeι_vanishingIdeal_closure_singleton hne)

end PrimeDivisor

end LineBundleClass

end

end TauCeti.AlgebraicGeometry
