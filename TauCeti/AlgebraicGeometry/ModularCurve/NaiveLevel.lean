/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveLevel
public import TauCeti.AlgebraicGeometry.ModularCurve.HomLevel
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import TauCeti.Data.ZMod.MonoidHomEquiv
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.MulBy.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Rigidity
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Locus
import TauCeti.AlgebraicGeometry.ResidueField
import scripts.DocRoles

set_option doc.verso true

/-!
# The naive moduli problems $`[\Gamma_1(N)]` and $`[\Gamma(N)]`

Let $`A` be a group. A _naive $`A`-structure_ on an elliptic curve $`E` over a scheme $`S` is a
homomorphism $`\varphi \colon A \to E(S)` to the group of $`S`-points of $`E` which is injective on
every fibre of $`E` over $`S`
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsFiberwiseInjective)}`EllipticCurveGeom.IsFiberwiseInjective`):
for $`a \ne 1` the section $`\varphi a` misses the zero section everywhere. The condition is
pointwise, so it is stable under base change
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsFiberwiseInjective.pointsPullback)}`EllipticCurveGeom.IsFiberwiseInjective.pointsPullback`),
and the naive $`A`-structures form a moduli problem over $`\operatorname{Ell}/B`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevel)}`ModuliProblem.naiveLevel`),
an instance of
{name (full := TauCeti.AlgebraicGeometry.ModuliProblem.homLevel)}`ModuliProblem.homLevel`.

For $`A = \mathbb{Z}/N\mathbb{Z}` this is the naive moduli problem $`[\Gamma_1(N)]`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneNaive)}`ModuliProblem.gammaOneNaive`):
for $`N \ne 0`, a naive $`[\Gamma_1(N)]`-structure is an $`S`-point $`P` of $`E[N]` none of whose
multiples $`P, \ldots, (N - 1)P` meets the zero section
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneNaiveEquiv)}`ModuliProblem.gammaOneNaiveEquiv`).
For $`A = (\mathbb{Z}/N\mathbb{Z})^2` it is the naive moduli problem $`[\Gamma(N)]`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaive)}`ModuliProblem.gammaNaive`):
a pair $`(P, Q)` of $`S`-points of $`E[N]` none of whose combinations $`aP + bQ` with
$`(a, b) \ne 0` meets the zero section
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveEquiv)}`ModuliProblem.gammaNaiveEquiv`),
which, when $`N` is invertible on $`S`, is a basis of the $`N`-torsion in every geometric fibre
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.isFiberwiseInjective_iff_range_eq_ker)}`EllipticCurveGeom.isFiberwiseInjective_iff_range_eq_ker`).
Restriction along an injective homomorphism $`A' \to A` is a morphism of moduli problems
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelMap)}`ModuliProblem.naiveLevelMap`);
keeping the second component $`Q` of a pair $`(P, Q)`, that is, restricting along
$`z \mapsto (0, z)`, gives the point projection $`[\Gamma(N)] \longrightarrow [\Gamma_1(N)]`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveToGammaOneNaive)}`ModuliProblem.gammaNaiveToGammaOneNaive`).

The automorphisms of $`A` act on the right on naive $`A`-structures,
$`\varphi \mapsto \varphi \circ \sigma`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelAction)}`ModuliProblem.naiveLevelAction`),
and the action is free over a nonempty base because naive structures are injective. The right action
of $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` on $`[\Gamma(N)]`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveAction)}`ModuliProblem.gammaNaiveAction`)
is the adjugate right action: a naive $`[\Gamma(N)]`-structure is read as the column frame
$`F = (P, Q)^T`, and {forward_lean}`g = !![a, b; c, d]` sends it to
$`F \cdot g = \operatorname{adj}(g) F = (dP - bQ, -cP + aQ)^T`. This is the action of the
automorphism of $`(\mathbb{Z}/N\mathbb{Z})^2` given by the adjugate transpose
$`\operatorname{adj}(g)^T` ({name}`Matrix.GeneralLinearGroup.adjugateTranspose`) under
$`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z}) \simeq_{*} \operatorname{Aut}((\mathbb{Z}/N\mathbb{Z})^2)`
({name}`TauCeti.zmodProdMulAutEquiv`), and $`(F \cdot g) \cdot h = F \cdot (g h)` because
$`g \mapsto \operatorname{adj}(g)^T` is multiplicative. The point projection
$`[\Gamma(N)] \longrightarrow [\Gamma_1(N)]` is invariant under the matrices with $`a = 1` and
$`c = 0`, the subgroup {name}`TauCeti.GL2Gamma1`, and over a nonempty base these are the only
matrices keeping the point $`Q` of a given structure. On the source coordinates, the row $`(Q, -P)`,
the action is the right action on row vectors used by Katz and Mazur:
$`(Q, -P) g = (aQ - cP, bQ - dP)`.

Naive $`[\Gamma(N)]`-structures rigidify for $`N \ge 3` (Katz–Mazur 2.7.2): an automorphism of an
elliptic curve $`E/S` fixing a naive $`[\Gamma(N)]`-structure is the identity
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_gammaNaive)}`ModuliProblem.isRigid_gammaNaive`),
with no hypothesis on $`S`; such a structure can only exist where $`N` is invertible. More generally
the naive $`A`-structures are rigid as soon as $`A` contains elements $`a` and $`b` with
$`a^2 \ne 1`, $`b \ne 1` and $`b \ne a^{\pm1}`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_naiveLevel)}`ModuliProblem.isRigid_naiveLevel`),
since an automorphism fixing $`\varphi a` and $`\varphi b` is trivial
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsFiberwiseInjective.eq_id_of_isPullback)}`EllipticCurveGeom.IsFiberwiseInjective.eq_id_of_isPullback`).
The bound $`N \ge 3` is sharp: for $`N = 1, 2`, the automorphism $`[-1]` fixes every point killed by
$`N`. Taking $`a = 1` and $`b = 2` in $`\mathbb{Z}/N\mathbb{Z}` shows that $`[\Gamma_1(N)]` is rigid
for $`N \ge 4`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_gammaOneNaive)}`ModuliProblem.isRigid_gammaOneNaive`).

The definitions make sense over every base $`B`, but they are the naive level structures of Katz and
Mazur only over a base on which $`N` is invertible, where $`E[N]` is finite étale. Over a general
base the level structures are Drinfeld's
({name (scope := "TauCeti.AlgebraicGeometry.ModularCurve.Gamma.One")}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOne`
for $`[\Gamma_1(N)]`,
{name (scope := "TauCeti.AlgebraicGeometry.ModularCurve.FullLevel")}`TauCeti.AlgebraicGeometry.ModuliProblem.gamma`
for $`[\Gamma(N)]`).

*Relative representability.* For a finite group $`A`, suppose that the homomorphisms $`A \to E(T)`,
for schemes $`T` over $`S`, are represented by a scheme $`H` over $`S` with a universal homomorphism
$`u \colon A \to E(H)`. Then the naive $`A`-structures on the base changes $`E_T` are represented by
the open subscheme of $`H` on which $`u` is injective on fibres, the naive locus of $`u`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelRepresentableBy)}`ModuliProblem.naiveLevelRepresentableBy`):
a $`T`-point of $`E_T` is the same as a point of $`E` with values in $`T`
({name (full := TauCeti.AlgebraicGeometry.EllObj.baseChangePointsEquiv)}`EllObj.baseChangePointsEquiv`),
and such a point meets the zero section of $`E_T` exactly where its image meets the zero section of
$`E`. For $`A = \mathbb{Z}/N\mathbb{Z}`, $`N \ne 0`, the $`N`-torsion $`E[N]` with its universal
point is such an $`H`
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.existsUnique_comp_torsionPointHom)}`EllipticCurveGeom.existsUnique_comp_torsionPointHom`),
so the naive problem $`[\Gamma_1(N)]` is relatively representable by the open subscheme of $`E[N]`
of points of exact order $`N` in every fibre
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneNaiveRelRepData)}`ModuliProblem.gammaOneNaiveRelRepData`);
when $`N` is invertible on $`B`, $`E[N]` is étale, so $`[\Gamma_1(N)]` is étale over
$`\operatorname{Ell}/B`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData)}`ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData`).
For $`A = (\mathbb{Z}/N\mathbb{Z})^2`, $`N \ne 0`, the fibre product $`E[N] \times_S E[N]` with the
universal pair of points of $`E[N]` is such an $`H`
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.existsUnique_comp_torsionPairHom)}`EllipticCurveGeom.existsUnique_comp_torsionPairHom`),
so the naive problem $`[\Gamma(N)]` is relatively representable over every base
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveRelRepData)}`ModuliProblem.gammaNaiveRelRepData`).
Its representing schemes are open subschemes of $`E[N] \times_S E[N]`, so they inherit from $`E[N]`
every property stable under base change and composition which open immersions have
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_gammaNaiveRelRepData)}`ModuliProblem.hasProperty_gammaNaiveRelRepData`),
for instance local finite presentation. Étaleness is not inherited this way, since $`E[N]` need not
be étale where $`N` is not invertible. Instead, for $`N \ne 0` the naive full-level locus lies over
the open set $`D(N)` of the base where $`N` is invertible, because a naive $`[\Gamma(N)]`-structure
forces $`N` to be nonzero in every residue field
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsFiberwiseInjective.natCast_residueField_ne_zero)}`EllipticCurveGeom.IsFiberwiseInjective.natCast_residueField_ne_zero`).
Over $`D(N)` the scheme $`E[N]` is étale, so $`[\Gamma(N)]` is étale over $`\operatorname{Ell}/B`
for every base $`B`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaNaiveRelRepData)}`ModuliProblem.hasProperty_etale_gammaNaiveRelRepData`).

*Finiteness and surjectivity where $`N` is invertible.* When $`N` is invertible on $`B`, the
representing schemes of $`[\Gamma_1(N)]` and $`[\Gamma(N)]` are also closed in $`E[N]` and
$`E[N] \times_S E[N]`, so both problems are finite over $`\operatorname{Ell}/B`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaOneNaiveRelRepData)}`ModuliProblem.hasProperty_isFinite_gammaOneNaiveRelRepData`,
{forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaNaiveRelRepData)}`ModuliProblem.hasProperty_isFinite_gammaNaiveRelRepData`).
They are also surjective over $`\operatorname{Ell}/B`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_surjective_gammaOneNaiveRelRepData)}`ModuliProblem.hasProperty_surjective_gammaOneNaiveRelRepData`,
{forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_surjective_gammaNaiveRelRepData)}`ModuliProblem.hasProperty_surjective_gammaNaiveRelRepData`):
over an algebraic closure of a residue field of the base, the $`N`-torsion of an elliptic curve is
$`(\mathbb{Z}/N\mathbb{Z})^2`, so every group embedding in $`(\mathbb{Z}/N\mathbb{Z})^2` gives a
naive structure there
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_surjective_naiveLevel)}`ModuliProblem.hasProperty_surjective_naiveLevel`).

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevel` $`B` $`A`: the moduli problem of
  naive $`A`-structures over $`\operatorname{Ell}/B`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelEquiv`: the naive $`A`-structures on
  an object $`(E/S)` of $`\operatorname{Ell}/B` are the homomorphisms $`A \to E(S)` injective on
  every fibre.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelMap`: restriction of naive structures
  along an injective homomorphism of groups.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelAction`: the right action of
  $`\operatorname{Aut} A` on naive $`A`-structures.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveAction`: the right action of
  $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` on the naive moduli problem $`[\Gamma(N)]`,
  $`F \cdot g = \operatorname{adj}(g) F` on column frames $`F = (P, Q)^T`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveToGammaOneNaive`: the point projection
  $`[\Gamma(N)] \longrightarrow [\Gamma_1(N)]`, keeping the second point $`Q`.
* {forward_lean}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneNaive B N` and
  {forward_lean}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaive B N`: the naive moduli problems
  $`[\Gamma_1(N)]` and $`[\Gamma(N)]`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneNaiveEquiv` and
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveEquiv`: for $`N \ne 0`, the naive
  $`[\Gamma_1(N)]`-structures are the $`S`-points of $`E[N]` of exact order $`N` in every fibre, and
  the naive $`[\Gamma(N)]`-structures are the pairs of $`S`-points of $`E[N]` independent in every
  fibre.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.naiveLocusEquiv`: for a universal homomorphism
  $`u`, the points of the naive locus of $`u` with values in $`T` are the naive structures on
  $`E_T`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelRepresentableBy`: the naive locus
  represents the fibre of the problem of naive $`A`-structures.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneNaiveRelRepData` and
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveRelRepData`: relative-representability
  data for the naive problems $`[\Gamma_1(N)]` and $`[\Gamma(N)]`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.EllObj.Hom.isFiberwiseInjective_pointsPullback`: naive
  structures pull back along arrows of $`\operatorname{Ell}/B`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelEquiv_map`: the pull-back of a naive
  structure along an arrow of $`\operatorname{Ell}/B` is its composite with base change of points.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelEquiv_gammaNaiveToGammaOneNaive_app_apply`:
  the point projection $`[\Gamma(N)] \longrightarrow [\Gamma_1(N)]` restricts a naive
  $`[\Gamma(N)]`-structure along $`z \mapsto (0, z)`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.eq_one_of_naiveLevelAction_hom_app_eq_self` and
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.eq_one_of_gammaNaiveAction_hom_app_eq_self`: the
  actions are free over a nonempty base.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelEquiv_gammaNaiveAction_hom_app_apply`:
  the structure $`(P, Q)^T \cdot g` sends $`(x, y)` to $`(dx - cy) P + (ay - bx) Q` for
  {forward_lean}`g = !![a, b; c, d]`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveEquiv_gammaNaiveAction_hom_app_fst_torsionι`
  and its analogue
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveEquiv_gammaNaiveAction_hom_app_snd_torsionι`
  for the second point: $`(P, Q)^T \cdot g = (dP - bQ, -cP + aQ)^T`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_naiveLevel`,
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_gammaNaive` and
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_gammaOneNaive`: naive $`A`-structures
  are rigid when $`A` contains a suitable pair of elements, the naive moduli problem $`[\Gamma(N)]`
  is rigid for $`N \ge 3`, and $`[\Gamma_1(N)]` is rigid for $`N \ge 4`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveAction_hom_comp_gammaNaiveToGammaOneNaive`:
  the point projection, keeping $`Q`, is invariant under {name}`TauCeti.GL2Gamma1`, the matrices
  with $`a = 1` and $`c = 0`.
* {forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveToGammaOneNaive_app_gammaNaiveAction_hom_app_eq_iff)}`ModuliProblem.gammaNaiveToGammaOneNaive_app_gammaNaiveAction_hom_app_eq_iff`:
  over a nonempty base, a matrix keeps the point $`Q` of a structure exactly when it lies in
  {name}`TauCeti.GL2Gamma1`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneNaiveEquiv_map_torsionι` and
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveEquiv_map_fst_torsionι`: the points of
  $`E[N]` of a pulled-back naive structure are the base changes of the original points.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.isFiberwiseInjective_baseChange_iff`:
  injectivity on the fibres of a base change $`E_T`, read on the points of $`E` with values in $`T`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_gammaOneNaiveRelRepData` and
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_gammaNaiveRelRepData`: the
  representing morphisms of $`[\Gamma_1(N)]` and $`[\Gamma(N)]` inherit the properties of $`E[N]`
  stable under base change and composition and holding for open immersions.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData` and
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaNaiveRelRepData`: the
  naive problem $`[\Gamma_1(N)]` is étale over $`\operatorname{Ell}/B` if $`N` is invertible on
  $`B`, and, for $`N \ne 0`, $`[\Gamma(N)]` is étale over every $`B`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaOneNaiveRelRepData`
  and {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaNaiveRelRepData`:
  if $`N` is invertible on $`B`, the naive problems $`[\Gamma_1(N)]` and $`[\Gamma(N)]` are finite
  over $`\operatorname{Ell}/B`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_surjective_naiveLevel`,
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_surjective_gammaOneNaiveRelRepData`
  and
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_surjective_gammaNaiveRelRepData`: if
  $`N` is invertible on $`B`, naive structures by a group embedding in
  $`(\mathbb{Z}/N\mathbb{Z})^2`, in particular the naive problems $`[\Gamma_1(N)]` and
  $`[\Gamma(N)]`, are surjective over $`\operatorname{Ell}/B`.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, §3.7 (naive level structures
  where $`N` is invertible), 3.7.1 (relative representability of naive full level $`N`), Chapter 4,
  and §7.1 (the action of $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` on $`[\Gamma(N)]`).
* D. Loeffler, _Modular curves_, lecture notes, Proposition 3.8.2 (naive level structures are
  relatively representable and étale over $`\operatorname{Ell}/\mathbb{Z}[1/N]`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  MonObj

universe u

namespace TauCeti.AlgebraicGeometry

variable {B : Scheme.{u}}

/-- *Naive {lean}`A`-structures pull back along arrows of $`\operatorname{Ell}/B`*: an arrow
$`f : X \longrightarrow Y` exhibits {lean}`X` as a base change of {lean}`Y`, and a homomorphism
$`A \to E(S)` injective on every fibre stays so after composing with base change of points along
{lean}`f`. -/
theorem EllObj.Hom.isFiberwiseInjective_pointsPullback {X Y : EllObj B} {A : Type*} [Group A]
    {φ : A →* (𝟙_ (Over Y.base) ⟶ Over.mk Y.curve.structureMap)} (f : X ⟶ Y)
    (h : Y.curve.IsFiberwiseInjective φ) :
    X.curve.IsFiberwiseInjective
      ((EllipticCurveGeom.pointsPullback f.isPullback f.zero_total).comp φ) :=
  h.pointsPullback f.isPullback f.zero_total

namespace ModuliProblem

variable (B) (A : Type) [Group A]

/-- *The moduli problem of naive {lean}`A`-structures* over $`\operatorname{Ell}/B`. A naive
{lean}`A`-structure on an object $`(E/S)` of $`\operatorname{Ell}/B` is a homomorphism $`A \to E(S)`
injective on every fibre of $`E` over $`S` ({forward}`naiveLevelEquiv`), and it pulls back along an
arrow of $`\operatorname{Ell}/B` by base change of points ({forward}`naiveLevelEquiv_map`). The
group {lean}`A` lies in {lean}`Type`, as the groups $`(\mathbb{Z}/N\mathbb{Z})^r` of level
structures do, so that the naive structures lie in the universe {lean}`Type (u + 1)` of moduli
problems. -/
noncomputable def naiveLevel : ModuliProblem B :=
  homLevel B A (fun X φ ↦ X.curve.IsFiberwiseInjective φ)
    EllObj.Hom.isFiberwiseInjective_pointsPullback

variable {B A}

/-- The naive {lean}`A`-structures on an object $`(E/S)` of $`\operatorname{Ell}/B` are the
homomorphisms $`A \to E(S)` injective on every fibre of $`E` over $`S`. -/
noncomputable def naiveLevelEquiv (X : EllObj B) :
    (naiveLevel B A).obj (op X) ≃
      {φ : A →* (𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) //
        X.curve.IsFiberwiseInjective φ} :=
  homLevelEquiv (hp := EllObj.Hom.isFiberwiseInjective_pointsPullback) X

/-- The pull-back of a naive {lean}`A`-structure along an arrow {lean}`φ` of $`\operatorname{Ell}/B`
is its composite with base change of points along {lean}`φ`. -/
@[simp]
theorem naiveLevelEquiv_map {X Y : EllObj B} (φ : X ⟶ Y) (α : (naiveLevel B A).obj (op Y)) :
    (naiveLevelEquiv X ((naiveLevel B A).map φ.op α)).val =
      (EllipticCurveGeom.pointsPullback φ.isPullback φ.zero_total).comp (naiveLevelEquiv Y α).val :=
  homLevelEquiv_map φ α

variable (B) in
/-- *Restriction of naive structures.* An injective homomorphism {lean}`ψ : A' →* A` restricts naive
{lean}`A`-structures to naive {lean}`A'`-structures, $`\varphi \mapsto \varphi \circ \psi`. -/
noncomputable def naiveLevelMap {A' : Type} [Group A'] (ψ : A' →* A)
    (hψ : Function.Injective ψ) : naiveLevel B A ⟶ naiveLevel B A' :=
  homLevelMap (hp := EllObj.Hom.isFiberwiseInjective_pointsPullback)
    (hp' := EllObj.Hom.isFiberwiseInjective_pointsPullback) B ψ fun _ _ h ↦ h.comp hψ

/-- Restriction along {lean}`ψ` composes a naive structure with {lean}`ψ`. -/
@[simp]
theorem naiveLevelEquiv_naiveLevelMap_app {A' : Type} [Group A'] (ψ : A' →* A)
    (hψ : Function.Injective ψ) (X : EllObj B) (α : (naiveLevel B A).obj (op X)) :
    (naiveLevelEquiv X ((naiveLevelMap B ψ hψ).app (op X) α)).val = (naiveLevelEquiv X α).val.comp ψ
        :=
  homLevelEquiv_homLevelMap_app (hp := EllObj.Hom.isFiberwiseInjective_pointsPullback)
    (hp' := EllObj.Hom.isFiberwiseInjective_pointsPullback) ψ (fun _ _ h ↦ h.comp hψ) X α

/-- Two morphisms of moduli problems into the naive {lean}`A`-structures agree once they assign the
same homomorphism $`A \to E(S)` to every structure. -/
@[ext]
theorem naiveLevel_hom_ext {P : ModuliProblem B} {f g : P ⟶ naiveLevel B A}
    (h : ∀ (X : EllObj B) (α : P.obj (op X)),
      (naiveLevelEquiv X (f.app (op X) α)).val = (naiveLevelEquiv X (g.app (op X) α)).val) :
    f = g :=
  homLevel_hom_ext h

/-! ### The action of the automorphisms of $`A` -/

variable (B A) in
/-- *The right action of the automorphisms of {lean}`A` on naive {lean}`A`-structures.* An
automorphism $`\sigma` of {lean}`A` sends a naive {lean}`A`-structure $`\varphi \colon A \to E(S)`
to $`\varphi \circ \sigma` ({forward}`naiveLevelEquiv_naiveLevelAction_hom_app`). Since
$`\varphi \circ (\sigma \circ \tau) = (\varphi \circ \sigma) \circ \tau`, this is a right action,
that is, a homomorphism from the opposite group {lean}`(Aut A)ᵐᵒᵖ` to the automorphisms of the
moduli problem. -/
noncomputable def naiveLevelAction : (MulAut A)ᵐᵒᵖ →* Aut (naiveLevel B A) :=
  homLevelAction (hp := EllObj.Hom.isFiberwiseInjective_pointsPullback) B A
    fun _ _ σ h ↦ h.comp σ.injective

/-- An automorphism {lean}`σ` of {lean}`A` sends a naive {lean}`A`-structure $`\varphi` to
$`\varphi \circ \sigma`. -/
@[simp]
theorem naiveLevelEquiv_naiveLevelAction_hom_app (σ : (MulAut A)ᵐᵒᵖ) (X : EllObj B)
    (α : (naiveLevel B A).obj (op X)) :
    (naiveLevelEquiv X ((naiveLevelAction B A σ).asIso.hom.app (op X) α)).val =
      (naiveLevelEquiv X α).val.comp σ.unop.toMonoidHom :=
  homLevelEquiv_homLevelAction_hom_app _ σ X α

/-- The inverse of the automorphism of the moduli problem given by {lean}`σ` sends a naive
{lean}`A`-structure $`\varphi` to $`\varphi \circ \sigma^{-1}`. -/
@[simp]
theorem naiveLevelEquiv_naiveLevelAction_inv_app (σ : (MulAut A)ᵐᵒᵖ) (X : EllObj B)
    (α : (naiveLevel B A).obj (op X)) :
    (naiveLevelEquiv X ((naiveLevelAction B A σ).asIso.inv.app (op X) α)).val =
      (naiveLevelEquiv X α).val.comp σ.unop.symm.toMonoidHom :=
  homLevelEquiv_homLevelAction_inv_app _ σ X α

/-- *The action of the automorphisms of {lean}`A` on naive {lean}`A`-structures is free.* Over a
nonempty base, an automorphism of {lean}`A` fixing a naive {lean}`A`-structure is the identity,
because a naive structure is injective. Over the empty base every automorphism fixes the unique
structure. -/
theorem eq_one_of_naiveLevelAction_hom_app_eq_self {X : EllObj B} [Nonempty X.base]
    {σ : (MulAut A)ᵐᵒᵖ} {α : (naiveLevel B A).obj (op X)}
    (h : (naiveLevelAction B A σ).asIso.hom.app (op X) α = α) : σ = 1 := by
  have h' := congrArg (fun α ↦ (naiveLevelEquiv X α).val) h
  simp only [naiveLevelEquiv_naiveLevelAction_hom_app] at h'
  refine MulOpposite.unop_injective (MulEquiv.ext fun a ↦ (naiveLevelEquiv X α).property.injective
      ?_)
  simpa using DFunLike.congr_fun h' a

/-! ### Rigidity -/

variable (B) in
/-- *Naive {lean}`A`-structures are rigid when {lean}`A` contains a full level pair.* If {lean}`A`
contains {lean}`a` and {lean}`b` with $`a^2 \ne 1`, $`b \ne 1`, $`b \ne a` and $`b \ne a^{-1}`, then
an automorphism of an elliptic curve $`E/S` over the identity of $`S` fixing a naive
{lean}`A`-structure is the identity. No hypothesis is made on the base. -/
theorem isRigid_naiveLevel {a b : A} (ha : a * a ≠ 1) (hb : b ≠ 1) (hba : b ≠ a)
    (hba' : b ≠ a⁻¹) : (naiveLevel B A).IsRigid := by
  refine (isRigid_iff _).mpr fun X σ hσ α hα ↦ ?_
  have hfix (c : A) :
      ((naiveLevelEquiv X α).val c).left ≫ σ.total = ((naiveLevelEquiv X α).val c).left := by
    have h := DFunLike.congr_fun (naiveLevelEquiv_map σ α) c
    rw [hα, MonoidHom.comp_apply, EllipticCurveGeom.eq_pointsPullback_iff] at h
    rw [h, hσ, Category.id_comp]
  refine EllObj.hom_ext ?_
  rw [EllObj.id_total]
  exact (naiveLevelEquiv X α).property.eq_id_of_isPullback ha hb hba hba' (hσ ▸ σ.isPullback)
    (by rw [σ.zero_total, hσ, Category.id_comp]) (hfix a) (hfix b)

variable (B) (N : ℕ)

/-- *The naive moduli problem $`[\Gamma_1(N)]`* over $`\operatorname{Ell}/B`: a naive
$`[\Gamma_1(N)]`-structure on $`(E/S)` is a homomorphism $`\mathbb{Z}/N\mathbb{Z} \to E(S)`
injective on every fibre, that is, for $`N \ne 0`, an $`S`-point $`P` of $`E[N]` none of whose
multiples $`P, \ldots, (N - 1)P` meets the zero section
({name}`EllipticCurveGeom.isFiberwiseInjective_zmod_iff`). It is the naive level structure of Katz
and Mazur over a base on which {lean}`N` is invertible. -/
noncomputable abbrev gammaOneNaive : ModuliProblem B :=
  naiveLevel B (Multiplicative (ZMod N))

/-- *The naive moduli problem $`[\Gamma(N)]`* over $`\operatorname{Ell}/B`: a naive
$`[\Gamma(N)]`-structure on $`(E/S)` is a homomorphism $`(\mathbb{Z}/N\mathbb{Z})^2 \to E(S)`
injective on every fibre. Over a base on which {lean}`N` is invertible, it is a pair of $`S`-points
of $`E[N]` forming a basis of the {lean}`N`-torsion in every geometric fibre
({name}`EllipticCurveGeom.isFiberwiseInjective_iff_range_eq_ker`). -/
noncomputable abbrev gammaNaive : ModuliProblem B :=
  naiveLevel B (Multiplicative (ZMod N × ZMod N))

/-- *Full level structures rigidify for $`N \ge 3`* (Katz–Mazur 2.7.2). An automorphism of an
elliptic curve $`E/S` over the identity of $`S` fixing a naive $`[\Gamma(N)]`-structure $`(P, Q)` is
the identity, because it fixes $`P`, $`Q` and $`-P`, which are distinct in every fibre. No
hypothesis is made on the base, which may be nonreduced or non-affine. -/
theorem isRigid_gammaNaive (hN : 3 ≤ N) : (gammaNaive B N).IsRigid := by
  have : Fact (1 < N) := ⟨by omega⟩
  have h2 : (2 : ZMod N) ≠ 0 := fun h ↦
    Nat.not_dvd_of_pos_of_lt two_pos (by omega : 2 < N) ((ZMod.natCast_eq_zero_iff 2 N).mp h)
  refine isRigid_naiveLevel B (a := .ofAdd (1, 0)) (b := .ofAdd (0, 1)) ?_ ?_ ?_ ?_
  · rw [← ofAdd_add, Ne, ofAdd_eq_one, Prod.ext_iff]
    simp [one_add_one_eq_two, h2]
  · simp [Prod.ext_iff]
  · simp [Prod.ext_iff]
  · rw [← ofAdd_neg, Ne, Multiplicative.ofAdd.injective.eq_iff]
    simp [Prod.ext_iff]

/-- *Naive $`[\Gamma_1(N)]`-structures rigidify for $`N \ge 4`.* An automorphism of an elliptic
curve $`E/S` over the identity of $`S` fixing a naive $`[\Gamma_1(N)]`-structure $`P` is the
identity, because it fixes $`P`, $`2P` and $`-P`, which are distinct in every fibre. No hypothesis
is made on the base. The bound is sharp: on $`Y^2 + Y = X^3` over a field containing a primitive
cube root of unity $`\zeta`, the automorphism $`(X, Y) \mapsto (\zeta X, Y)` fixes the point
$`(0, 0)` of order $`3`. -/
theorem isRigid_gammaOneNaive (hN : 4 ≤ N) : (gammaOneNaive B N).IsRigid := by
  have h (k : ℕ) (h0 : 0 < k) (hk : k < N) : (k : ZMod N) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h0 hk
  refine isRigid_naiveLevel B (a := .ofAdd 1) (b := .ofAdd 2) ?_ ?_ ?_ ?_
  · rw [← ofAdd_add, Ne, ofAdd_eq_one, one_add_one_eq_two]
    exact_mod_cast h 2 (by omega) (by omega)
  · rw [Ne, ofAdd_eq_one]
    exact_mod_cast h 2 (by omega) (by omega)
  · rw [Ne, Multiplicative.ofAdd.injective.eq_iff, ← sub_eq_zero]
    norm_num
    exact_mod_cast h 1 (by omega) (by omega)
  · rw [← ofAdd_neg, Ne, Multiplicative.ofAdd.injective.eq_iff, ← sub_eq_zero, sub_neg_eq_add]
    exact_mod_cast h 3 (by omega) (by omega)

/-- *The point projection $`[\Gamma(N)] \longrightarrow [\Gamma_1(N)]`* of naive moduli problems,
which keeps the second point $`Q = \varphi (0, 1)` of a naive $`[\Gamma(N)]`-structure $`\varphi`
with column frame $`(P, Q)^T`, that is, restricts $`\varphi` along $`z \mapsto (0, z)`, the
second-generator projection. It is invariant under the matrices {forward_lean}`!![a, b; c, d]` with
$`a = 1` and $`c = 0` for the adjugate action {forward}`gammaNaiveAction`
({forward}`gammaNaiveAction_hom_comp_gammaNaiveToGammaOneNaive`). When {lean}`N` is invertible, $`Q`
is the second vector of the basis $`(P, Q)` of the {lean}`N`-torsion. -/
noncomputable def gammaNaiveToGammaOneNaive : gammaNaive B N ⟶ gammaOneNaive B N :=
  naiveLevelMap B (AddMonoidHom.toMultiplicative (AddMonoidHom.inr (ZMod N) (ZMod N)))
    (Multiplicative.ofAdd.injective.comp (Prod.mk_right_injective 0))

/-- The point projection $`[\Gamma(N)] \longrightarrow [\Gamma_1(N)]` restricts a naive
$`[\Gamma(N)]`-structure along $`z \mapsto (0, z)`. -/
@[simp]
theorem naiveLevelEquiv_gammaNaiveToGammaOneNaive_app_apply (X : EllObj B)
    (α : (gammaNaive B N).obj (op X)) (z : Multiplicative (ZMod N)) :
    (naiveLevelEquiv X ((gammaNaiveToGammaOneNaive B N).app (op X) α)).val z =
      (naiveLevelEquiv X α).val (.ofAdd (0, z.toAdd)) :=
  DFunLike.congr_fun (naiveLevelEquiv_naiveLevelMap_app _ _ X α) z

/-! ### Naive level structures as points of $`E[N]` -/

section Points

variable {B N} [NeZero N]

/-- *Naive $`[\Gamma_1(N)]`-structures are points of $`E[N]`.* For $`N \ne 0`, a naive
$`[\Gamma_1(N)]`-structure $`\varphi` on $`(E/S)` is determined by the $`S`-point $`P = \varphi 1`
of $`E[N]`, and the $`S`-points of $`E[N]` arising this way are those of exact order {lean}`N` in
every fibre: none of $`P, 2P, \ldots, (N - 1)P` meets the zero section
({name}`EllipticCurveGeom.isFiberwiseInjective_zmod_iff`). -/
noncomputable def gammaOneNaiveEquiv (X : EllObj B) :
    (gammaOneNaive B N).obj (op X) ≃
      {P : 𝟙_ (Over X.base) ⟶ (X.curve.torsion N).X //
        ∀ k : ℕ, 0 < k → k < N → ∀ s, ((P ≫ X.curve.torsionι N) ^ k).left s ≠ X.curve.zero s} :=
  (naiveLevelEquiv X).trans <|
    ((zmodMonoidHomEquiv N _).trans <| (Equiv.subtypeEquivRight fun _ ↦ by
      rw [zpow_natCast]).trans (X.curve.torsionPointsEquiv N _)).subtypeEquiv fun φ ↦ by
      rw [EllipticCurveGeom.isFiberwiseInjective_zmod_iff]
      simp

/-- The $`S`-point of $`E[N]` of a naive $`[\Gamma_1(N)]`-structure $`\varphi` is $`\varphi 1`. -/
@[simp]
theorem gammaOneNaiveEquiv_apply_torsionι (X : EllObj B) (α : (gammaOneNaive B N).obj (op X)) :
    (gammaOneNaiveEquiv X α).val ≫ X.curve.torsionι N = (naiveLevelEquiv X α).val (.ofAdd 1) :=
  (X.curve.torsionPointsEquiv_apply_torsionι _ _ _).trans (coe_zmodMonoidHomEquiv_apply _)

/-- The naive $`[\Gamma_1(N)]`-structure of an $`S`-point {lean}`P` of $`E[N]` sends {lean}`a` to
$`aP`. -/
@[simp]
theorem naiveLevelEquiv_gammaOneNaiveEquiv_symm_apply (X : EllObj B)
    (P : {P : 𝟙_ (Over X.base) ⟶ (X.curve.torsion N).X //
      ∀ k : ℕ, 0 < k → k < N → ∀ s, ((P ≫ X.curve.torsionι N) ^ k).left s ≠ X.curve.zero s})
    (a : ZMod N) :
    (naiveLevelEquiv X ((gammaOneNaiveEquiv X).symm P)).val (.ofAdd a) =
      (P.val ≫ X.curve.torsionι N) ^ a.val := by
  simp [gammaOneNaiveEquiv]

/-- The $`S`-point of $`E[N]` of the pull-back of a naive $`[\Gamma_1(N)]`-structure along an arrow
{lean}`φ` of $`\operatorname{Ell}/B` is the base change along {lean}`φ` of its $`S`-point of
$`E[N]`. -/
theorem gammaOneNaiveEquiv_map_torsionι {X Y : EllObj B} (φ : X ⟶ Y)
    (α : (gammaOneNaive B N).obj (op Y)) :
    (gammaOneNaiveEquiv X ((gammaOneNaive B N).map φ.op α)).val ≫ X.curve.torsionι N =
      EllipticCurveGeom.pointsPullback φ.isPullback φ.zero_total
        ((gammaOneNaiveEquiv Y α).val ≫ Y.curve.torsionι N) := by
  simp

/-- *Naive $`[\Gamma(N)]`-structures are pairs of points of $`E[N]`.* For $`N \ne 0`, a naive
$`[\Gamma(N)]`-structure $`\varphi` on $`(E/S)` is determined by the pair
$`(P, Q) = (\varphi (1, 0), \varphi (0, 1))` of $`S`-points of $`E[N]`, and the pairs arising this
way are those none of whose combinations $`aP + bQ` with $`(a, b) \ne 0` meets the zero section
({name}`EllipticCurveGeom.isFiberwiseInjective_zmod_prod_iff`). When {lean}`N` is invertible on
$`S`, these are the pairs forming a basis of the {lean}`N`-torsion in every geometric fibre. -/
noncomputable def gammaNaiveEquiv (X : EllObj B) :
    (gammaNaive B N).obj (op X) ≃
      {PQ : (𝟙_ (Over X.base) ⟶ (X.curve.torsion N).X) ×
          (𝟙_ (Over X.base) ⟶ (X.curve.torsion N).X) //
        ∀ a b : ZMod N, (a, b) ≠ 0 → ∀ s, ((PQ.1 ≫ X.curve.torsionι N) ^ a.val *
          (PQ.2 ≫ X.curve.torsionι N) ^ b.val).left s ≠ X.curve.zero s} :=
  (naiveLevelEquiv X).trans <| ((zmodProdMonoidHomEquiv N _).trans <|
    ((Equiv.subtypeEquivRight fun _ ↦ by rw [zpow_natCast]).trans
      (X.curve.torsionPointsEquiv N _)).prodCongr
    ((Equiv.subtypeEquivRight fun _ ↦ by rw [zpow_natCast]).trans
      (X.curve.torsionPointsEquiv N _))).subtypeEquiv fun φ ↦ by
      rw [EllipticCurveGeom.isFiberwiseInjective_zmod_prod_iff]
      simp

/-- The first $`S`-point $`P` of $`E[N]` of a naive $`[\Gamma(N)]`-structure $`\varphi` is
$`\varphi (1, 0)`. -/
@[simp]
theorem gammaNaiveEquiv_apply_fst_torsionι (X : EllObj B) (α : (gammaNaive B N).obj (op X)) :
    (gammaNaiveEquiv X α).val.1 ≫ X.curve.torsionι N = (naiveLevelEquiv X α).val (.ofAdd (1, 0)) :=
  (X.curve.torsionPointsEquiv_apply_torsionι _ _ _).trans (coe_zmodProdMonoidHomEquiv_apply_fst _)

/-- The second $`S`-point $`Q` of $`E[N]` of a naive $`[\Gamma(N)]`-structure $`\varphi` is
$`\varphi (0, 1)`. -/
@[simp]
theorem gammaNaiveEquiv_apply_snd_torsionι (X : EllObj B) (α : (gammaNaive B N).obj (op X)) :
    (gammaNaiveEquiv X α).val.2 ≫ X.curve.torsionι N = (naiveLevelEquiv X α).val (.ofAdd (0, 1)) :=
  (X.curve.torsionPointsEquiv_apply_torsionι _ _ _).trans (coe_zmodProdMonoidHomEquiv_apply_snd _)

/-- The naive $`[\Gamma(N)]`-structure of a pair $`(P, Q)` of $`S`-points of $`E[N]` sends $`(a, b)`
to $`aP + bQ`. -/
@[simp]
theorem naiveLevelEquiv_gammaNaiveEquiv_symm_apply (X : EllObj B)
    (PQ : {PQ : (𝟙_ (Over X.base) ⟶ (X.curve.torsion N).X) ×
        (𝟙_ (Over X.base) ⟶ (X.curve.torsion N).X) //
      ∀ a b : ZMod N, (a, b) ≠ 0 → ∀ s, ((PQ.1 ≫ X.curve.torsionι N) ^ a.val *
        (PQ.2 ≫ X.curve.torsionι N) ^ b.val).left s ≠ X.curve.zero s})
    (a b : ZMod N) :
    (naiveLevelEquiv X ((gammaNaiveEquiv X).symm PQ)).val (.ofAdd (a, b)) =
      (PQ.val.1 ≫ X.curve.torsionι N) ^ a.val * (PQ.val.2 ≫ X.curve.torsionι N) ^ b.val := by
  simp [gammaNaiveEquiv]

/-- The first $`S`-point of $`E[N]` of the pull-back of a naive $`[\Gamma(N)]`-structure along an
arrow {lean}`φ` of $`\operatorname{Ell}/B` is the base change along {lean}`φ` of its first
$`S`-point of $`E[N]`. -/
theorem gammaNaiveEquiv_map_fst_torsionι {X Y : EllObj B} (φ : X ⟶ Y)
    (α : (gammaNaive B N).obj (op Y)) :
    (gammaNaiveEquiv X ((gammaNaive B N).map φ.op α)).val.1 ≫ X.curve.torsionι N =
      EllipticCurveGeom.pointsPullback φ.isPullback φ.zero_total
        ((gammaNaiveEquiv Y α).val.1 ≫ Y.curve.torsionι N) := by
  simp

/-- The second $`S`-point of $`E[N]` of the pull-back of a naive $`[\Gamma(N)]`-structure along an
arrow {lean}`φ` of $`\operatorname{Ell}/B` is the base change along {lean}`φ` of its second
$`S`-point of $`E[N]`.
-/
theorem gammaNaiveEquiv_map_snd_torsionι {X Y : EllObj B} (φ : X ⟶ Y)
    (α : (gammaNaive B N).obj (op Y)) :
    (gammaNaiveEquiv X ((gammaNaive B N).map φ.op α)).val.2 ≫ X.curve.torsionι N =
      EllipticCurveGeom.pointsPullback φ.isPullback φ.zero_total
        ((gammaNaiveEquiv Y α).val.2 ≫ Y.curve.torsionι N) := by
  simp

end Points

/-! ### The action of $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` on naive
$`[\Gamma(N)]`-structures -/

section GeneralLinear

open Matrix.GeneralLinearGroup (adjugateTranspose adjugateTranspose_adjugateTranspose)

variable {B N}

variable (B N) in
/-- *The adjugate right action of $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` on the naive moduli
problem $`[\Gamma(N)]`.* A naive $`[\Gamma(N)]`-structure
$`\varphi \colon (\mathbb{Z}/N\mathbb{Z})^2 \to E(S)` is read as the column frame $`F = (P, Q)^T`
with $`P = \varphi (1, 0)` and $`Q = \varphi (0, 1)`, and a matrix
{forward_lean}`g = !![a, b; c, d]` sends it to $`\varphi \circ \operatorname{adj}(g)^T`, where
$`\operatorname{adj}(g)^T` ({name}`Matrix.GeneralLinearGroup.adjugateTranspose`) acts on
$`(\mathbb{Z}/N\mathbb{Z})^2` by multiplication of column vectors
({name}`TauCeti.zmodProdMulAutEquiv`). The new frame is
$`F \cdot g = \operatorname{adj}(g) F = (dP - bQ, -cP + aQ)^T`
({forward}`naiveLevelEquiv_gammaNaiveAction_hom_app_apply`). Since
$`\operatorname{adj}(g h)^T = \operatorname{adj}(g)^T \operatorname{adj}(h)^T`,
$`(F \cdot g) \cdot h = F \cdot (g h)`: this is a right action, a homomorphism from
$`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})^{\mathrm{op}}`. The composition and identity laws are
{name}`map_mul` and {name}`map_one` of this homomorphism: as
{lean}`∀ g h : GL (Fin 2) (ZMod N), MulOpposite.op (g * h) = .op h * .op g` and
{name}`Aut.mul_asIso`, the automorphism of $`g \cdot h` is that of $`g` followed by that of $`h`.
Each automorphism is a natural transformation, and its naturality
({name}`CategoryTheory.NatTrans.naturality_apply`) is the compatibility of the action with pull-back
along arrows of $`\operatorname{Ell}/B`. On the source coordinates, the row $`(Q, -P)`, it is the
right action on row vectors used by Katz and Mazur: $`(Q, -P) g = (aQ - cP, bQ - dP)`. -/
noncomputable def gammaNaiveAction : (GL (Fin 2) (ZMod N))ᵐᵒᵖ →* Aut (gammaNaive B N) :=
  (naiveLevelAction B _).comp (MonoidHom.op
    ((zmodProdMulAutEquiv N).toMonoidHom.comp adjugateTranspose))

/-- The adjugate action of a matrix {lean}`g` is the action of the automorphism
$`\operatorname{adj}(g)^T` of $`(\mathbb{Z}/N\mathbb{Z})^2` on naive structures. -/
theorem gammaNaiveAction_apply (g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ) :
    gammaNaiveAction B N g =
      naiveLevelAction B _ (.op (zmodProdMulAutEquiv N (adjugateTranspose g.unop))) :=
  (rfl)

/-- A matrix {lean}`g` sends a naive $`[\Gamma(N)]`-structure
$`\varphi \colon (\mathbb{Z}/N\mathbb{Z})^2 \to E(S)` to $`\varphi \circ \operatorname{adj}(g)^T`.
-/
@[simp]
theorem naiveLevelEquiv_gammaNaiveAction_hom_app (g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ) (X : EllObj B)
    (α : (gammaNaive B N).obj (op X)) :
    (naiveLevelEquiv X ((gammaNaiveAction B N g).asIso.hom.app (op X) α)).val =
      (naiveLevelEquiv X α).val.comp
        (zmodProdMulAutEquiv N (adjugateTranspose g.unop)).toMonoidHom :=
  naiveLevelEquiv_naiveLevelAction_hom_app _ X α

/-- The inverse of the automorphism of $`[\Gamma(N)]` given by a matrix {lean}`g` sends a naive
$`[\Gamma(N)]`-structure $`\varphi \colon (\mathbb{Z}/N\mathbb{Z})^2 \to E(S)` to
$`\varphi \circ (\operatorname{adj}(g)^T)^{-1}`. -/
@[simp]
theorem naiveLevelEquiv_gammaNaiveAction_inv_app (g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ) (X : EllObj B)
    (α : (gammaNaive B N).obj (op X)) :
    (naiveLevelEquiv X ((gammaNaiveAction B N g).asIso.inv.app (op X) α)).val =
      (naiveLevelEquiv X α).val.comp
        (zmodProdMulAutEquiv N (adjugateTranspose g.unop)).symm.toMonoidHom :=
  naiveLevelEquiv_naiveLevelAction_inv_app _ X α

/-- The naive $`[\Gamma(N)]`-structures are acted on freely by
$`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` over a nonempty base. -/
theorem eq_one_of_gammaNaiveAction_hom_app_eq_self {X : EllObj B} [Nonempty X.base]
    {g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ} {α : (gammaNaive B N).obj (op X)}
    (h : (gammaNaiveAction B N g).asIso.hom.app (op X) α = α) : g = 1 := by
  rw [gammaNaiveAction_apply] at h
  -- the automorphisms of `(ℤ/Nℤ)²` act freely, so `adj(g)ᵀ = 1`
  have hρ : adjugateTranspose g.unop = 1 :=
    (zmodProdMulAutEquiv N).map_eq_one_iff.mp
      ((MulOpposite.op_eq_one_iff _).mp (eq_one_of_naiveLevelAction_hom_app_eq_self h))
  -- and the adjugate transpose is an involution in size two
  rw [← MulOpposite.unop_eq_one_iff,
    ← adjugateTranspose_adjugateTranspose (Fintype.card_fin 2) g.unop, hρ, map_one]

variable (B) in
/-- *The point projection is invariant under $`\Gamma_1`.* A matrix
{forward_lean}`g = !![a, b; c, d]` of {name}`TauCeti.GL2Gamma1`, that is, with $`a = 1` and
$`c = 0`, sends the column frame $`(P, Q)^T` to $`(dP - bQ, Q)^T`, keeping the second point $`Q`, so
the point projection $`[\Gamma(N)] \longrightarrow [\Gamma_1(N)]` is invariant under it. -/
theorem gammaNaiveAction_hom_comp_gammaNaiveToGammaOneNaive {g : GL (Fin 2) (ZMod N)}
    (hg : g ∈ GL2Gamma1 (ZMod N)) :
    (gammaNaiveAction B N (.op g)).asIso.hom ≫ gammaNaiveToGammaOneNaive B N =
      gammaNaiveToGammaOneNaive B N := by
  obtain ⟨h₀₀, h₁₀⟩ := GL2Gamma1.mem_iff.mp hg
  ext X α z
  simp [Matrix.adjugate_fin_two, h₀₀, h₁₀]

/-- *The stabiliser of the retained point is $`\Gamma_1`.* Over a nonempty base, the adjugate action
of {forward_lean}`g = !![a, b; c, d]` keeps the second point $`Q` of a naive
$`[\Gamma(N)]`-structure exactly when {lean}`g` lies in {name}`TauCeti.GL2Gamma1`, that is, $`a = 1`
and $`c = 0`: the new second point is $`-cP + aQ`, and a naive structure over a nonempty base is
injective. Over the empty base the unique structure is fixed by every matrix, so the base must be
nonempty. -/
theorem gammaNaiveToGammaOneNaive_app_gammaNaiveAction_hom_app_eq_iff {X : EllObj B}
    [Nonempty X.base] {g : GL (Fin 2) (ZMod N)} {α : (gammaNaive B N).obj (op X)} :
    (gammaNaiveToGammaOneNaive B N).app (op X)
        ((gammaNaiveAction B N (.op g)).asIso.hom.app (op X) α) =
      (gammaNaiveToGammaOneNaive B N).app (op X) α ↔ g ∈ GL2Gamma1 (ZMod N) := by
  rw [GL2Gamma1.mem_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h₀₀, h₁₀⟩ ↦ ?_⟩
  · have hQ : (naiveLevelEquiv X α).val (.ofAdd (-g 1 0, g 0 0)) =
        (naiveLevelEquiv X α).val (.ofAdd (0, 1)) := by
      simpa [Matrix.adjugate_fin_two] using
        congrArg (fun β ↦ (naiveLevelEquiv X β).val (.ofAdd 1)) h
    obtain ⟨hc, ha⟩ := Prod.ext_iff.mp
      (Multiplicative.ofAdd.injective ((naiveLevelEquiv X α).property.injective hQ))
    exact ⟨ha, neg_eq_zero.mp hc⟩
  · refine (naiveLevelEquiv X).injective (Subtype.ext (MonoidHom.ext fun z ↦ ?_))
    simp [Matrix.adjugate_fin_two, h₀₀, h₁₀]

variable [NeZero N]

/-- *The adjugate action in coordinates.* Let $`P` and $`Q` be the two points of $`E[N]` of a naive
$`[\Gamma(N)]`-structure $`\varphi`. For {forward_lean}`g = !![a, b; c, d]`, the structure
$`\varphi \cdot g` sends $`(x, y)` to $`(dx - cy) P + (ay - bx) Q`. -/
theorem naiveLevelEquiv_gammaNaiveAction_hom_app_apply (g : GL (Fin 2) (ZMod N)) (X : EllObj B)
    (α : (gammaNaive B N).obj (op X)) (x y : ZMod N) :
    (naiveLevelEquiv X ((gammaNaiveAction B N (.op g)).asIso.hom.app (op X) α)).val
        (.ofAdd (x, y)) =
      ((gammaNaiveEquiv X α).val.1 ≫ X.curve.torsionι N) ^ (g 1 1 * x - g 1 0 * y).val *
        ((gammaNaiveEquiv X α).val.2 ≫ X.curve.torsionι N) ^ (g 0 0 * y - g 0 1 * x).val := by
  rw [← naiveLevelEquiv_gammaNaiveEquiv_symm_apply, Equiv.symm_apply_apply]
  simp [Matrix.adjugate_fin_two, sub_eq_add_neg, add_comm]

/-- *The adjugate action, first point.* The first point of $`E[N]` of the naive
$`[\Gamma(N)]`-structure $`(P, Q)^T \cdot g` is $`dP - bQ`, for {forward_lean}`g = !![a, b; c, d]`.
-/
theorem gammaNaiveEquiv_gammaNaiveAction_hom_app_fst_torsionι (g : GL (Fin 2) (ZMod N))
    (X : EllObj B) (α : (gammaNaive B N).obj (op X)) :
    (gammaNaiveEquiv X ((gammaNaiveAction B N (.op g)).asIso.hom.app (op X) α)).val.1 ≫
        X.curve.torsionι N =
      ((gammaNaiveEquiv X α).val.1 ≫ X.curve.torsionι N) ^ (g 1 1).val *
        ((gammaNaiveEquiv X α).val.2 ≫ X.curve.torsionι N) ^ (-g 0 1).val := by
  simpa using naiveLevelEquiv_gammaNaiveAction_hom_app_apply g X α 1 0

/-- *The adjugate action, second point.* The second point of $`E[N]` of the naive
$`[\Gamma(N)]`-structure $`(P, Q)^T \cdot g` is $`-cP + aQ`, for {forward_lean}`g = !![a, b; c, d]`.
-/
theorem gammaNaiveEquiv_gammaNaiveAction_hom_app_snd_torsionι (g : GL (Fin 2) (ZMod N))
    (X : EllObj B) (α : (gammaNaive B N).obj (op X)) :
    (gammaNaiveEquiv X ((gammaNaiveAction B N (.op g)).asIso.hom.app (op X) α)).val.2 ≫
        X.curve.torsionι N =
      ((gammaNaiveEquiv X α).val.1 ≫ X.curve.torsionι N) ^ (-g 1 0).val *
        ((gammaNaiveEquiv X α).val.2 ≫ X.curve.torsionι N) ^ (g 0 0).val := by
  simpa using naiveLevelEquiv_gammaNaiveAction_hom_app_apply g X α 0 1

end GeneralLinear

/-! ### Relative representability -/

section Representable

open EllipticCurveGeom

variable {B} {X : EllObj B}

/-- *Injectivity on fibres of a base change, read on the original curve.* For an object $`X = (E/S)`
of $`\operatorname{Ell}/B` and a scheme {lean}`T` over $`S`, a homomorphism
$`\varphi \colon A \to E_T(T)` is injective on every fibre of the base change $`E_T` exactly when,
for every $`a \ne 1`, the point of $`E` with values in {lean}`T` given by $`\varphi a`
({name}`EllObj.baseChangePointsEquiv`) misses the zero section of $`E` at every point of {lean}`T`.
-/
theorem isFiberwiseInjective_baseChange_iff {A : Type*} [Group A] {T : Over X.base}
    {φ : A →* (𝟙_ (Over (X.baseChangeFunctor.obj T).base) ⟶
      Over.mk (X.baseChangeFunctor.obj T).curve.structureMap)} :
    (X.baseChangeFunctor.obj T).curve.IsFiberwiseInjective φ ↔
      ∀ a, a ≠ 1 → ∀ t, (X.baseChangePointsEquiv T (φ a)).left t ≠ X.curve.zero (T.hom t) := by
  rw [EllipticCurveGeom.isFiberwiseInjective_iff]
  refine forall₂_congr fun a _ ↦ forall_congr' fun t ↦ Iff.not ?_
  refine (EllipticCurveGeom.left_apply_eq_zero_iff_of_isPullback
    (X.baseChangeFunctorHom T).isPullback (X.baseChangeFunctorHom T).zero_total (φ a) t).trans ?_
  rw [← Scheme.Hom.comp_apply, ← EllObj.baseChangePointsEquiv_apply_left,
    EllObj.baseChangeFunctorHom_base]
  -- the two sides differ only in the type of `t`: the base `(X.baseChangeFunctor.obj T).base` of
  -- the base change is `T.left` by definition
  exact Iff.rfl

section NaiveLocusHom

variable {A : Type*} [Group A] {H : Over X.base} (u : A →* (H ⟶ Over.mk X.curve.structureMap))
  [Finite A]

/-- *The naive structure of a point of the naive locus.* For a point {lean}`y` of the naive locus of
{lean}`u` with values in a scheme {lean}`T` over $`S`, the homomorphism $`A \to E_T(T)` sending $`a`
to the {lean}`T`-point of the base change $`E_T` given by the point $`y \gg u a` of $`E` with values
in {lean}`T`. It is injective on every fibre ({forward}`isFiberwiseInjective_naiveLocusHom`). -/
noncomputable def naiveLocusHom {T : Over X.base} (y : T ⟶ naiveLocusOver u) :
    A →* (𝟙_ (Over (X.baseChangeFunctor.obj T).base) ⟶
      Over.mk (X.baseChangeFunctor.obj T).curve.structureMap) :=
  { toFun a := (X.baseChangePointsEquiv T).symm (y ≫ naiveLocusι u ≫ u a)
    map_one' := by simp
    map_mul' a b := by simp [MonObj.comp_mul] }

/-- Under
{name (full := TauCeti.AlgebraicGeometry.EllObj.baseChangePointsEquiv)}`baseChangePointsEquiv`, the
point {lean}`naiveLocusHom u y a` of the base change $`E_T` is the point
{lean}`y ≫ naiveLocusι u ≫ u a` of $`E` with values in {lean}`T`. -/
@[simp]
theorem baseChangePointsEquiv_naiveLocusHom {T : Over X.base} (y : T ⟶ naiveLocusOver u) (a : A) :
    X.baseChangePointsEquiv T (naiveLocusHom u y a) = y ≫ naiveLocusι u ≫ u a :=
  MulEquiv.apply_symm_apply _ _

/-- The naive structure of a point of the naive locus is injective on every fibre. -/
theorem isFiberwiseInjective_naiveLocusHom {T : Over X.base} (y : T ⟶ naiveLocusOver u) :
    (X.baseChangeFunctor.obj T).curve.IsFiberwiseInjective (naiveLocusHom u y) := by
  rw [isFiberwiseInjective_baseChange_iff]
  simp_rw [baseChangePointsEquiv_naiveLocusHom, ← Category.assoc]
  refine (range_left_subset_naiveLocus_iff u _).mp ?_
  rintro _ ⟨t, rfl⟩
  rw [Over.comp_left, Scheme.Hom.comp_apply, naiveLocusι_left, ← coe_naiveLocusOpens u,
    ← Scheme.Opens.range_ι]
  exact ⟨_, rfl⟩

end NaiveLocusHom

variable {A : Type} [Group A] {H : Over X.base} (u : A →* (H ⟶ Over.mk X.curve.structureMap))
  [Finite A]

variable (hu : ∀ (T : Over X.base) (φ : A →* (T ⟶ Over.mk X.curve.structureMap)),
  ∃! x : T ⟶ H, ∀ a, x ≫ u a = φ a)

include hu in
private theorem bijective_naiveLocusHom (T : Over X.base) :
    Function.Bijective fun y : T ⟶ naiveLocusOver u ↦ (naiveLevelEquiv _).symm
      ⟨naiveLocusHom u y, isFiberwiseInjective_naiveLocusHom u y⟩ := by
  refine ⟨fun y y' h ↦ ?_, fun α ↦ ?_⟩
  · have h' := congrArg (fun α ↦ (naiveLevelEquiv _ α).val) h
    simp only [Equiv.apply_symm_apply] at h'
    have hyy' : ∀ a, (y' ≫ naiveLocusι u) ≫ u a = (y ≫ naiveLocusι u) ≫ u a := fun a ↦ by
      simpa using (congrArg (X.baseChangePointsEquiv T) (DFunLike.congr_fun h' a)).symm
    rw [← cancel_mono (naiveLocusι u)]
    exact (hu T ((X.baseChangePointsEquiv T).toMonoidHom.comp (naiveLocusHom u y))).unique
      (fun a ↦ by simp) (fun a ↦ by simpa using hyy' a)
  · obtain ⟨⟨ψ, hψ⟩, rfl⟩ := (naiveLevelEquiv _).symm.surjective α
    obtain ⟨x, hx, -⟩ := hu T ((X.baseChangePointsEquiv T).toMonoidHom.comp ψ)
    have hrange : Set.range x.left ⊆ naiveLocus u := by
      rw [range_left_subset_naiveLocus_iff]
      simpa [hx] using isFiberwiseInjective_baseChange_iff.mp hψ
    let y : T ⟶ naiveLocusOver u := Over.homMk (IsOpenImmersion.lift (naiveLocusOpens u).ι
      x.left (by rwa [Scheme.Opens.range_ι, coe_naiveLocusOpens])) (by simp)
    have hy : y ≫ naiveLocusι u = x := by
      ext1
      simp [y]
    refine ⟨y, congrArg _ (Subtype.ext (MonoidHom.ext fun a ↦ ?_))⟩
    apply (X.baseChangePointsEquiv T).injective
    simpa [reassoc_of% hy] using hx a

/-- *The naive structures given by the naive locus.* For a universal homomorphism {lean}`u`, the
points of the naive locus of {lean}`u` with values in a scheme {lean}`T` over $`S` correspond to the
naive {lean}`A`-structures on the base change $`E_T`, a point $`y` corresponding to its image
under {name}`naiveLocusHom`. -/
noncomputable def naiveLocusEquiv (T : Over X.base) :
    (T ⟶ naiveLocusOver u) ≃ (naiveLevel B A).obj (op (X.baseChangeFunctor.obj T)) :=
  Equiv.ofBijective _ (bijective_naiveLocusHom u hu T)

/-- The naive structure corresponding to a point {lean}`y` of the naive locus is
{lean}`naiveLocusHom u y`. -/
@[simp]
theorem naiveLevelEquiv_naiveLocusEquiv {T : Over X.base} (y : T ⟶ naiveLocusOver u) :
    (naiveLevelEquiv _ (naiveLocusEquiv u hu T y)).val = naiveLocusHom u y := by
  simp [naiveLocusEquiv]

/-- The correspondence {name}`naiveLocusEquiv` is natural in the scheme {lean}`T` over $`S`. -/
theorem naiveLocusEquiv_comp {T' T : Over X.base} (f : T' ⟶ T) (y : T ⟶ naiveLocusOver u) :
    naiveLocusEquiv u hu T' (f ≫ y) =
      (naiveLevel B A).map (X.baseChangeFunctor.map f).op (naiveLocusEquiv u hu T y) := by
  refine (naiveLevelEquiv _).injective (Subtype.ext (MonoidHom.ext fun a ↦ ?_))
  apply (X.baseChangePointsEquiv T').injective
  simp only [naiveLevelEquiv_map, naiveLevelEquiv_naiveLocusEquiv, MonoidHom.coe_comp,
    Function.comp_apply]
  rw [EllObj.baseChangePointsEquiv_pointsPullback]
  simp

/-- *Naive structures are represented by the naive locus.* Let $`X = (E/S)` be an object of
$`\operatorname{Ell}/B`, {lean}`A` a finite group, and $`u \colon A \to E(H)` a universal
homomorphism to the points of $`E` with values in a scheme {lean}`H` over $`S`: every homomorphism
$`\varphi \colon A \to E(T)`, for $`T` over $`S`, is $`a \mapsto x \gg u a` for a unique point $`x`
of {lean}`H` with values in $`T`. Then the naive {lean}`A`-structures on the base changes $`E_T` are
represented by the open subscheme of {lean}`H` on which {lean}`u` is injective on fibres
({name}`naiveLocusEquiv`). -/
noncomputable def naiveLevelRepresentableBy :
    ((naiveLevel B A).fibre X).RepresentableBy (naiveLocusOver u) where
  homEquiv {T} := naiveLocusEquiv u hu T
  homEquiv_comp f y := naiveLocusEquiv_comp u hu f y

end Representable

/-! ### Surjectivity where $`N` is invertible -/

section Surjective

variable {B} {A : Type} [Group A]

/-- *Naive structures exist over geometric points.* Let {lean}`A` be a group embedding in
$`(\mathbb{Z}/N\mathbb{Z})^2`, where {lean}`N` is invertible in every residue field of {lean}`B`.
Then every relatively representable problem of naive {lean}`A`-structures is surjective over
$`\operatorname{Ell}/B`: an elliptic curve acquires a naive {lean}`A`-structure over an algebraic
closure of each residue field of its base, since there its {lean}`N`-torsion is
$`(\mathbb{Z}/N\mathbb{Z})^2` ({name}`EllipticCurveGeom.exists_isFiberwiseInjective`). -/
theorem hasProperty_surjective_naiveLevel (D : (naiveLevel B A).RelRepData) {N : ℕ}
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) {ψ : A →* Multiplicative (ZMod N × ZMod N)}
    (hψ : Function.Injective ψ) : D.HasProperty @Surjective := by
  refine (RelRepData.hasProperty_surjective_iff _).mpr fun X s ↦ ?_
  let L := AlgebraicClosure (X.base.residueField s)
  let t : Spec (.of L) ⟶ X.base := X.base.fromSpecAlgebraicClosure s
  have hNL : (N : L) ≠ 0 :=
    ((X.structureMap.natCast_residueField_ne_zero_iff (x := s)).mpr
      (hN _)).isUnit.natCast_ne_zero_of_algebra
  obtain ⟨φ, hφ⟩ := (X.curve.baseChange t).exists_isFiberwiseInjective hNL
  obtain ⟨p⟩ : Nonempty (Spec (.of L)) := inferInstance
  exact ⟨Over.mk t, ⟨p, Scheme.fromSpecAlgebraicClosure_apply _ _ p⟩,
    ⟨(naiveLevelEquiv _).symm ⟨φ.comp ψ, hφ.comp hψ⟩⟩⟩

end Surjective

/-! ### Relative representability of the naive problem $`[\Gamma_1(N)]` -/

section GammaOneNaive

variable {B N} [NeZero N]

/-- *The naive moduli problem $`[\Gamma_1(N)]` is relatively representable.* For an object
$`X = (E/S)` of $`\operatorname{Ell}/B`, the naive $`[\Gamma_1(N)]`-structures on the base changes
$`E_T` of $`E` are represented by the open subscheme of $`E[N]` of points $`P` none of whose
multiples $`aP` with $`a \ne 0` meets the zero section, the points of exact order {lean}`N` in every
fibre: the naive locus of the universal point of $`E[N]`
({name}`EllipticCurveGeom.torsionPointHom`). -/
noncomputable def gammaOneNaiveRelRepData : (gammaOneNaive B N).RelRepData where
  rep X := EllipticCurveGeom.naiveLocusOver (X.curve.torsionPointHom N)
  representableBy X :=
    naiveLevelRepresentableBy _ fun _ ↦ X.curve.existsUnique_comp_torsionPointHom N

/-- The object representing the naive problem $`[\Gamma_1(N)]` over $`X = (E/S)` is the naive locus
of the universal point
{name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.torsionPointHom)}`torsionPointHom` of
$`E[N]`. -/
@[simp]
theorem gammaOneNaiveRelRepData_rep (X : EllObj B) :
    (gammaOneNaiveRelRepData (B := B) (N := N)).rep X =
      EllipticCurveGeom.naiveLocusOver (X.curve.torsionPointHom N) :=
  (rfl)

/-- The representing morphisms of the naive problem $`[\Gamma_1(N)]` have every property of
morphisms of schemes which is stable under composition, holds for open immersions, and holds for the
{lean}`N`-torsion of every elliptic curve: each representing scheme is an open subscheme of $`E[N]`.
-/
theorem hasProperty_gammaOneNaiveRelRepData {W : MorphismProperty Scheme.{u}}
    [W.IsStableUnderComposition] (hW : @IsOpenImmersion ≤ W)
    (h : ∀ X : EllObj B, W (X.curve.torsion N).X.hom) :
    (gammaOneNaiveRelRepData (B := B) (N := N)).HasProperty W :=
  (RelRepData.hasProperty_iff _).mpr fun X ↦ EllipticCurveGeom.naiveLocusOver_hom_mem _ hW (h X)

/-- *The naive moduli problem $`[\Gamma_1(N)]` is étale over $`\operatorname{Ell}/B` when {lean}`N`
is invertible on {lean}`B`*: if {lean}`N` is invertible in every residue field of {lean}`B`, every
representing scheme is étale over its base, as an open subscheme of the étale {lean}`N`-torsion. -/
theorem hasProperty_etale_gammaOneNaiveRelRepData (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaOneNaiveRelRepData (B := B) (N := N)).HasProperty @Etale :=
  hasProperty_gammaOneNaiveRelRepData (fun _ _ _ _ ↦ inferInstance) fun X ↦
    X.curve.etale_torsion_hom_of_forall_intCast_ne_zero (n := N) fun _ ↦ by
      simpa using X.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)

/-- *The naive moduli problem $`[\Gamma_1(N)]` is finite over $`\operatorname{Ell}/B` when {lean}`N`
is invertible on {lean}`B`*: if {lean}`N` is invertible in every residue field of {lean}`B`, every
representing scheme is finite over its base, as a closed subscheme of the finite {lean}`N`-torsion.
-/
theorem hasProperty_isFinite_gammaOneNaiveRelRepData (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaOneNaiveRelRepData (B := B) (N := N)).HasProperty @IsFinite := by
  refine (RelRepData.hasProperty_iff _).mpr fun X ↦ ?_
  have := X.curve.isFinite_torsion_hom (n := (N : ℤ)) (by exact_mod_cast NeZero.ne N)
  refine EllipticCurveGeom.isFinite_naiveLocusOver_hom _
    (fun s ↦ X.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)) fun a ↦ ?_
  have ha : a ^ N = 1 := Multiplicative.toAdd.injective (by simp)
  rw [← map_pow, ha, map_one]

/-- *The naive moduli problem $`[\Gamma_1(N)]` is surjective over $`\operatorname{Ell}/B` when
{lean}`N` is invertible on {lean}`B`*: every elliptic curve acquires a point of exact order
{lean}`N` in every fibre over an algebraic closure of each residue field of its base. -/
theorem hasProperty_surjective_gammaOneNaiveRelRepData
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaOneNaiveRelRepData (B := B) (N := N)).HasProperty @Surjective :=
  hasProperty_surjective_naiveLevel _ hN
    (ψ := (AddMonoidHom.inl (ZMod N) (ZMod N)).toMultiplicative) fun _ _ h ↦
      Multiplicative.toAdd.injective (congrArg Prod.fst (congrArg Multiplicative.toAdd h))

end GammaOneNaive

/-! ### Relative representability of the naive problem $`[\Gamma(N)]` -/

section GammaNaive

variable {B N} [NeZero N]

/-- *The naive moduli problem $`[\Gamma(N)]` is relatively representable.* For an object
$`X = (E/S)` of $`\operatorname{Ell}/B`, the naive $`[\Gamma(N)]`-structures on the base changes
$`E_T` of $`E` are represented by the open subscheme of $`E[N] \times_S E[N]` of pairs $`(P, Q)`
none of whose combinations $`aP + bQ` with $`(a, b) \ne 0` meets the zero section: the naive locus
of the universal pair of points of $`E[N]` ({name}`EllipticCurveGeom.torsionPairHom`). This holds
over every base {lean}`B`; over a base on which {lean}`N` is invertible these are the naive full
level {lean}`N` structures of Katz and Mazur. -/
noncomputable def gammaNaiveRelRepData : (gammaNaive B N).RelRepData where
  rep X := EllipticCurveGeom.naiveLocusOver (X.curve.torsionPairHom N)
  representableBy X :=
    naiveLevelRepresentableBy _ fun _ ↦ X.curve.existsUnique_comp_torsionPairHom N

/-- The object representing the naive problem $`[\Gamma(N)]` over $`X = (E/S)` is the naive locus of
the universal pair
{name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.torsionPairHom)}`torsionPairHom` of
points of $`E[N]`. -/
@[simp]
theorem gammaNaiveRelRepData_rep (X : EllObj B) :
    (gammaNaiveRelRepData (B := B) (N := N)).rep X =
      EllipticCurveGeom.naiveLocusOver (X.curve.torsionPairHom N) :=
  (rfl)

/-- The representing morphisms of the naive problem $`[\Gamma(N)]` have every property of morphisms
of schemes which is stable under base change and composition, holds for open immersions, and holds
for the {lean}`N`-torsion of every elliptic curve: each representing scheme is an open subscheme of
$`E[N] \times_S E[N]`, whose structure morphism is the composite of that open immersion with the
morphism from $`E[N] \times_S E[N]` to the base. -/
theorem hasProperty_gammaNaiveRelRepData {W : MorphismProperty Scheme.{u}}
    [W.IsStableUnderBaseChange] [W.IsStableUnderComposition] (hW : @IsOpenImmersion ≤ W)
    (h : ∀ X : EllObj B, W (X.curve.torsion N).X.hom) :
    (gammaNaiveRelRepData (B := B) (N := N)).HasProperty W :=
  (RelRepData.hasProperty_iff _).mpr fun X ↦
    EllipticCurveGeom.naiveLocusOver_hom_mem _ hW
      (W.comp_mem _ _ (W.pullback_fst _ _ (h X)) (h X))

/-- The naive problem $`[\Gamma(N)]` is locally of finite presentation over $`\operatorname{Ell}/B`.
-/
theorem hasProperty_locallyOfFinitePresentation_gammaNaiveRelRepData :
    (gammaNaiveRelRepData (B := B) (N := N)).HasProperty @LocallyOfFinitePresentation :=
  hasProperty_gammaNaiveRelRepData (fun _ _ _ _ ↦ inferInstance) fun _ ↦ inferInstance

/-- *The naive moduli problem $`[\Gamma(N)]` is étale over $`\operatorname{Ell}/B`* for $`N \ne 0`,
over every base {lean}`B`: a naive $`[\Gamma(N)]`-structure forces {lean}`N` to be invertible
({name}`EllipticCurveGeom.IsFiberwiseInjective.natCast_residueField_ne_zero`), so each representing
scheme lies over the open set where {lean}`N` is invertible, where it is étale as an open subscheme
of $`E[N] \times_S E[N]`. -/
theorem hasProperty_etale_gammaNaiveRelRepData :
    (gammaNaiveRelRepData (B := B) (N := N)).HasProperty @Etale := by
  refine (RelRepData.hasProperty_iff _).mpr fun X ↦ ?_
  let D := gammaNaiveRelRepData (B := B) (N := N)
  -- the open set `U` of the base where `N` is invertible
  let U : X.base.Opens := X.base.basicOpen (N : Γ(X.base, ⊤))
  have hU (s : X.base) : s ∈ U ↔ (N : X.base.residueField s) ≠ 0 := by
    rw [← X.base.evaluation_ne_zero_iff_mem_basicOpen s trivial, map_natCast]
  -- over `U`, `E[N]` is étale, and so is the representing scheme
  let T : Over X.base := Over.mk U.ι
  have hT : Etale (D.rep (X.baseChangeFunctor.obj T)).hom := by
    have h : Etale ((X.baseChangeFunctor.obj T).curve.torsion N).X.hom :=
      (X.baseChangeFunctor.obj T).curve.etale_torsion_hom_of_forall_intCast_ne_zero (n := N)
        fun u ↦ by
          exact_mod_cast (U.ι.natCast_residueField_ne_zero_iff (x := u) (N := N)).mpr
            ((hU _).mp u.property)
    exact EllipticCurveGeom.naiveLocusOver_hom_mem _ (fun _ _ _ _ ↦ inferInstance)
      (MorphismProperty.comp_mem _ _ _ (MorphismProperty.pullback_fst _ _ h) h)
  -- the representing scheme lies over `U`, since its tautological structure forces `N ≠ 0`
  have hrange : Set.range (D.rep X).hom ⊆ Set.range U.ι := by
    rintro _ ⟨r, rfl⟩
    rw [Scheme.Opens.range_ι, SetLike.mem_coe, hU,
      ← (D.rep X).hom.natCast_residueField_ne_zero_iff]
    have hφ := isFiberwiseInjective_naiveLocusHom (X.curve.torsionPairHom N) (𝟙 _)
    exact hφ.natCast_residueField_ne_zero r
  -- so it factors through `U`, by the base change to `U`, which is the representing scheme over `T`
  have hlift : IsPullback (𝟙 _) (IsOpenImmersion.lift U.ι (D.rep X).hom hrange) (D.rep X).hom
      (X.baseChangeFunctorHom T).base := by
    rw [EllObj.baseChangeFunctorHom_base]
    exact (IsOpenImmersion.isPullback_lift_id (D.rep X).hom U.ι hrange).flip
  have : Etale (IsOpenImmersion.lift U.ι (D.rep X).hom hrange) := by
    rw [← (D.isPullback (X.baseChangeFunctorHom T)).isoIsPullback_inv_snd _ _ hlift]
    exact MorphismProperty.comp_mem _ _ _ inferInstance hT
  rw [← IsOpenImmersion.lift_fac U.ι (D.rep X).hom hrange]
  infer_instance

/-- *The naive moduli problem $`[\Gamma(N)]` is finite over $`\operatorname{Ell}/B` when {lean}`N`
is invertible on {lean}`B`*: if {lean}`N` is invertible in every residue field of {lean}`B`, every
representing scheme is finite over its base, as a closed subscheme of the finite scheme
$`E[N] \times_S E[N]`. -/
theorem hasProperty_isFinite_gammaNaiveRelRepData (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaNaiveRelRepData (B := B) (N := N)).HasProperty @IsFinite := by
  refine (RelRepData.hasProperty_iff _).mpr fun X ↦ ?_
  have := X.curve.isFinite_torsion_hom (n := (N : ℤ)) (by exact_mod_cast NeZero.ne N)
  have : IsFinite ((X.curve.torsion N).X ⊗ (X.curve.torsion N).X).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  refine EllipticCurveGeom.isFinite_naiveLocusOver_hom _
    (fun s ↦ X.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)) fun a ↦ ?_
  have ha : a ^ N = 1 := Multiplicative.toAdd.injective (by ext <;> simp)
  rw [← map_pow, ha, map_one]

/-- *The naive moduli problem $`[\Gamma(N)]` is surjective over $`\operatorname{Ell}/B` when
{lean}`N` is invertible on {lean}`B`*: every elliptic curve acquires a basis of its
{lean}`N`-torsion over an algebraic closure of each residue field of its base. -/
theorem hasProperty_surjective_gammaNaiveRelRepData (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaNaiveRelRepData (B := B) (N := N)).HasProperty @Surjective :=
  hasProperty_surjective_naiveLevel _ hN (ψ := MonoidHom.id _) Function.injective_id

end GammaNaive

end ModuliProblem

end TauCeti.AlgebraicGeometry
