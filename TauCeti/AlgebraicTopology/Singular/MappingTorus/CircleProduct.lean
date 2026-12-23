/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.BaseCircle
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.FirstCohomology
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.SecondCohomology
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import scripts.DocRoles

set_option doc.verso true

/-!
# The first and second cohomology of $`(\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}`

Let $`F` be a closed connected oriented surface and $`\varphi : F \simeq_{t} F` an
orientation-preserving homeomorphism with $`\det(1 - \varphi_*) \neq 0` on $`H_1(F; \mathbb{Z})`, so
that the mapping torus $`Y_{\varphi}` has $`b_1(Y_{\varphi}) = 1`. The symplectic suspension of an
area-preserving $`\varphi` is $`X = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}`, and Taubes's
line labels on $`X` are written in two classes: the pullback $`\operatorname{pr}_2^* v` of a class
$`v \in H^2(Y_{\varphi}; \mathbb{Z})` pairing to one with the fibre class, and the class
$`t = [ds] \smile \operatorname{pr}_2^* a`, where $`[ds]` is the angular class of the circle factor
and $`a` generates $`H^1(Y_{\varphi}; \mathbb{Z}) \cong \mathbb{Z}`; when $`a` is the class $`[dt]`
of the base circle of $`Y_{\varphi}`, $`t = [ds \land dt]`. This file proves that these two classes
are a basis of $`H^2(X; \mathbb{Z})` modulo torsion, keeping every torsion label:

* every class of $`H^2((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` differs from
  $`m \cdot \operatorname{pr}_2^* v + c \cdot t` by an element of finite order, for some integers
  $`m` and $`c`
  ({forward}`TauCeti.MappingTorus.exists_isOfFinAddOrder_sub_smul_add_smul_addCircleProd`);
* $`m \cdot \operatorname{pr}_2^* v + c \cdot t` has finite order only for $`m = c = 0`
  ({forward}`TauCeti.MappingTorus.isOfFinAddOrder_smul_add_smul_addCircleProd_iff`), so $`m` and
  $`c` are unique;
* as for every space $`Y`, the classes of finite order of
  $`H^2((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` are exactly the pullbacks of the
  classes of finite order of $`H^2(Y_{\varphi}; \mathbb{Z})`
  ({name}`TopCat.isOfFinAddOrder_iff_exists_singularCohomologyMap_snd_addCircle` with $`n = 1`,
  since $`H^1(Y_{\varphi}; \mathbb{Z})` is torsion-free by
  {name}`TopCat.isAddTorsionFree_singularCohomology_one`).

The first statement is the spanning hypothesis hspan of the intersection-form results for the pair
$`v, t` in {module -checked}`TauCeti.LinearAlgebra.BilinearForm.HyperbolicPair` and
{module -checked}`TauCeti.Geometry.Symplectic.Manifold.Suspension.Chamber`, such as
{name}`LinearMap.BilinForm.even_apply_self_of_isOfFinAddOrder_span` and
{name (scope := "TauCeti.LinearAlgebra.BilinearForm.HyperbolicPair")}`LinearMap.BilinForm.sigPos_toQuadraticMap_baseChange_eq_one_of_isOfFinAddOrder_span`,
applied to $`H = H^2(X; \mathbb{Z})` with its cohomology $`\mathbb{Z}`-module structure.

The proof combines three computations. The cohomology of a product with a circle splits as
$`H^2((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z}) \cong H^2(Y; \mathbb{Z}) \times H^1(Y; \mathbb{Z})`
by slant products ({name}`TopCat.singularCohomologyAddCircleProdSlantEquiv`), so a basis modulo
torsion of each factor gives one of the product
({name}`TopCat.exists_isOfFinAddOrder_sub_smul_add_smul_addCircle`,
{name}`TopCat.isOfFinAddOrder_smul_add_smul_addCircle_iff`). The factor
$`H^1(Y_{\varphi}; \mathbb{Z})` is $`\mathbb{Z}` ({name}`TauCeti.MappingTorus.cohomologyOneEquiv`)
and torsion-free ({name}`TopCat.isAddTorsionFree_singularCohomology_one`), so a generator has
infinite order. The factor $`H^2(Y_{\varphi}; \mathbb{Z})` is $`\mathbb{Z}` modulo torsion, detected
by evaluation on the fibre class
({name}`TauCeti.MappingTorus.isOfFinAddOrder_sub_evalFundamentalClass_smul`). The fibre class is
built from singular chains with coefficients in {lean}`ULift ℤ`, so the class $`v` is read there
through the change of chain coefficients {name}`TopCat.singularCohomologyChainCoefficientMap` along
{name}`TauCeti.uliftIntIso`, an isomorphism
({name}`TauCeti.MappingTorus.isOfFinAddOrder_sub_evalFundamentalClass_chainCoefficientMap_smul`).

For the generator $`a` one may take the base class $`[dt] = \operatorname{proj}^* \theta_1` of the
mapping torus ({name}`TauCeti.MappingTorus.baseClass`), which generates
$`H^1(Y_{\varphi}; \mathbb{Z})` by {name}`TauCeti.MappingTorus.exists_eq_zsmul_baseClass`; then
$`t = \operatorname{pr}_1^* \theta_p \smile \operatorname{pr}_2^* [dt]`.

Against the homology cross product $`[\mathbb{R} / p\mathbb{Z}] \times y` of the circuit class with
a class $`y \in H_3(Y_{\varphi}; \mathbb{Z})`, the cup pairings of the two classes are
$`v \cdot v = t \cdot t = 0` and $`v \cdot t = t \cdot v = \langle v \smile a, y \rangle`
({name}`TopCat.singularCupPairing_snd_snd_addCircle_singularHomologyCross`,
{name}`TopCat.singularCupPairing_fst_snd_fst_snd_addCircle_singularHomologyCross`,
{name}`TopCat.singularCupPairing_snd_fst_snd_addCircle_singularHomologyCross` and
{name}`TopCat.singularCupPairing_fst_snd_snd_addCircle_singularHomologyCross`). For $`a = [dt]`
there is a class $`y` with $`\langle v \smile [dt], y \rangle = \langle v, i_*[F] \rangle = 1`, one
whose image under the Wang connecting morphism is $`\pm[F]`
({name (scope := "TauCeti.AlgebraicTopology.Singular.MappingTorus.Cap")}`TauCeti.MappingTorus.exists_singularCupPairing_baseClass_eq_evalFundamentalClass`),
so $`v, t` is a hyperbolic pair of the cup pairing against $`[\mathbb{R} / p\mathbb{Z}] \times y`.
For the fundamental class $`[Y_{\varphi}]` itself, that
$`\langle v \smile a, [Y_{\varphi}] \rangle = 1` for a suitable generator $`a`, which makes $`v, t`
a hyperbolic pair of the intersection form, follows from Poincaré duality on $`Y_{\varphi}`
({name (scope := "TauCeti.AlgebraicTopology.Singular.MappingTorus.IntersectionForm")}`TauCeti.MappingTorus.exists_forall_eq_zsmul_and_singularCupPairing_eq_one`).

*The first cohomology.* For a path-connected $`Y`, the same slant decomposition in degree one,
$`H^1((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z}) \simeq H^1(Y; \mathbb{Z}) \times H^0(Y; \mathbb{Z})`,
together with $`H^0(Y; \mathbb{Z}) \cong \mathbb{Z}`
({name}`TauCeti.singularCohomologyZeroEvalEquiv`), extends a basis of $`H^1(Y; \mathbb{Z})` by
$`\operatorname{pr}_1^* \theta_p` to a basis of
$`H^1((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z})`
({name}`TopCat.singularCohomologyOneAddCircleProdBasis`). Since $`H^1(Y_{\varphi}; \mathbb{Z})` has
the basis $`[dt]` ({name}`TauCeti.MappingTorus.basisBaseClass`), the angular class
$`\operatorname{pr}_1^* \theta_p` of the circle factor and the base class
$`\operatorname{pr}_2^* [dt]` form a basis of
$`H^1((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})`
({forward}`TauCeti.MappingTorus.basisAddCircleProd`). This only needs a path-connected fibre with
$`H_1(F; \mathbb{Z})` free of finite rank and $`\det(1 - \varphi_*) \neq 0`. For $`p = 1` the basis
is $`([ds], [dt])`, in the order of the product homology orientation
$`e_0 \land i[ds] \land i[dt] \land e_+`. It gives the coordinates $`\nu_s, \nu_t` in which the
Seiberg–Witten wall class of the suspension is $`q \nu_s \nu_t`
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Suspension.WallClass")}`TauCeti.SmoothMappingTorus.halfCupInsertionForm_two_smul_sub_eq_smul_det`).

*Integral cohomology.* That theorem, and the cup pairing it is computed with, are stated in the
model {name}`TopCat.integralCohomology` of integral cohomology, with chains in {lean}`ULift ℤ`.
Through the comparison {name}`TopCat.integralCohomologyEquiv`, which carries integral cup products
to cup products with unit coefficients ({name}`TopCat.integralCohomologyEquiv_integralCup`), the
basis reads there as {forward}`TauCeti.MappingTorus.integralBasisAddCircleProd`, and the integral
cup product of its two vectors is the class
$`t = \operatorname{pr}_1^* \theta_p \smile \operatorname{pr}_2^* [dt]`
({forward}`TauCeti.MappingTorus.integralCohomologyEquiv_integralCup_integralBasisAddCircleProd`).
For an integral class $`v \in H^2(Y_{\varphi}; \mathbb{Z})` pairing to one with the fibre,
$`\operatorname{pr}_2^* v` and this cup product form a basis of the integral
$`H^2((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` modulo torsion
({forward (full := TauCeti.MappingTorus.exists_isOfFinAddOrder_sub_smul_add_smul_integralCup_integralBasisAddCircleProd)}`exists_isOfFinAddOrder_sub_smul_add_smul_integralCup_integralBasisAddCircleProd`,
{forward (full := TauCeti.MappingTorus.isOfFinAddOrder_smul_add_smul_integralCup_integralBasisAddCircleProd_iff)}`isOfFinAddOrder_smul_add_smul_integralCup_integralBasisAddCircleProd_iff`,
in the namespace {name}`TauCeti.MappingTorus`): these are the basis $`(a_s, a_t)` with
$`a_s \smile a_t = t` of the wall class and the spanning hypothesis hspan of the chamber results, in
the model where the cup pairing is defined.

## Main results

* {forward}`TauCeti.MappingTorus.exists_isOfFinAddOrder_sub_smul_add_smul_addCircleProd`:
  $`\operatorname{pr}_2^* v` and $`t` span
  $`H^2((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` modulo torsion.
* {forward}`TauCeti.MappingTorus.isOfFinAddOrder_smul_add_smul_addCircleProd_iff`: they are
  independent modulo torsion.
* {forward}`TauCeti.MappingTorus.basisAddCircleProd`: the basis
  $`(\operatorname{pr}_1^* \theta_p, \operatorname{pr}_2^* [dt])` of
  $`H^1((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})`.
* {forward}`TauCeti.MappingTorus.integralBasisAddCircleProd`: the same basis in integral cohomology,
  with
  {forward}`TauCeti.MappingTorus.integralCohomologyEquiv_integralCup_integralBasisAddCircleProd` its
  cup product.
* {forward (full := TauCeti.MappingTorus.exists_isOfFinAddOrder_sub_smul_add_smul_integralCup_integralBasisAddCircleProd)}`exists_isOfFinAddOrder_sub_smul_add_smul_integralCup_integralBasisAddCircleProd`
  and
  {forward (full := TauCeti.MappingTorus.isOfFinAddOrder_smul_add_smul_integralCup_integralBasisAddCircleProd_iff)}`isOfFinAddOrder_smul_add_smul_integralCup_integralBasisAddCircleProd_iff`,
  in the namespace {name}`TauCeti.MappingTorus`: $`\operatorname{pr}_2^* v` and that cup product
  span the integral $`H^2` modulo torsion, independently.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 3.15 (the Künneth formula) and Example 2.48 (the Wang sequence of a mapping torus).
* C. H. Taubes, _The Seiberg–Witten and Gromov invariants_, Math. Res. Lett. 2 (1995), 221–238.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex Module

attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.MappingTorus

variable {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F)

/-! ### The first cohomology of $`(\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}` -/

section FirstCohomology

variable (p : ℝ) [Fact (0 < p)]

variable [PathConnectedSpace F]
  [Module.Free ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)).homology 1)]
  [Module.Finite ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)).homology 1)]

/-- *The basis $`([ds], [dt])` of
$`H^1((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})`.* If {lean}`F` is path-connected,
$`H_1(F; \mathbb{Z})` is free of finite rank and $`\det(1 - \varphi_*) \neq 0` on it, the angular
class $`\operatorname{pr}_1^* \theta_p` of the circle factor and the base class
$`\operatorname{pr}_2^* [dt]` of the mapping torus form a basis, in this order: the basis
{name}`TopCat.singularCohomologyOneAddCircleProdBasis` built from the basis $`[dt]` of
$`H^1(Y_{\varphi}; \mathbb{Z})` ({name}`TauCeti.MappingTorus.basisBaseClass`). For $`p = 1` these
are the classes $`[ds]` and $`[dt]` of the symplectic suspension
$`(\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}`. The basis lives in the cohomology computed from
chains with coefficients in $`\mathbb{Z}`;
{forward}`TauCeti.MappingTorus.integralBasisAddCircleProd` is the same basis in
{name}`TopCat.integralCohomology`, where the wall class
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.Suspension.WallClass")}`TauCeti.SmoothMappingTorus.halfCupInsertionForm_two_smul_sub_eq_smul_det`
is stated. -/
def basisAddCircleProd
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0) :
    Module.Basis (Fin 2) ℤ
      ((TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1) :=
  -- `basisBaseClass` is a basis of the cohomology with coefficients `ModuleCat.of ℤ ℤ`, used here
  -- for the coefficients `𝟙_ (ModuleCat ℤ)`: the two objects agree by definition.
  (TopCat.singularCohomologyOneAddCircleProdBasis _ (basisBaseClass φ hdet)).reindex
    (finSuccEquiv 1).symm

/-- The first vector of {name}`basisAddCircleProd` is the angular class
$`[ds] = \operatorname{pr}_1^* \theta_p`. -/
@[simp]
lemma basisAddCircleProd_zero
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0) :
    basisAddCircleProd φ p hdet 0 = TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst
      (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))) 1 (AddCircle.angularClass p) := by
  simp [basisAddCircleProd]

/-- The second vector of {name}`basisAddCircleProd` is the base class
$`[dt] = \operatorname{pr}_2^* [dt]`. -/
@[simp]
lemma basisAddCircleProd_one
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0) :
    basisAddCircleProd φ p hdet 1 = TopCat.singularCohomologyMap (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))) 1
      (baseClass φ) := by
  simp only [basisAddCircleProd, Module.Basis.reindex_apply, Equiv.symm_symm,
    show finSuccEquiv 1 1 = some 0 from rfl, TopCat.singularCohomologyOneAddCircleProdBasis_some]
  -- `baseClass` has coefficients `ModuleCat.of ℤ ℤ`, read here as `𝟙_ (ModuleCat ℤ)`: the two
  -- objects agree by definition but not syntactically, so `simp` cannot use
  -- `basisBaseClass_apply`.
  exact congrArg _ (basisBaseClass_apply φ hdet 0)

/-- The first coordinate of {lean}`x` in {name}`basisAddCircleProd`, the coefficient of $`[ds]`, is
the value at any point {lean}`y` of the slant product
$`x / [\mathbb{R} / p\mathbb{Z}] \in H^0(Y_{\varphi}; \mathbb{Z})` by the circuit class. -/
lemma basisAddCircleProd_repr_zero
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
    (x : (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1) (y : MappingTorus φ) :
    (basisAddCircleProd φ p hdet).repr x 0 =
      singularCohomologyZeroEval (X := TopCat.of (MappingTorus φ)) y
        (TopCat.singularSlant ℤ (𝟙_ (ModuleCat.{0} ℤ)) _ (TopCat.of (MappingTorus φ))
          (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 1 0 1 (add_comm 1 0) (AddCircle.fundamentalClass p)
          x) := by
  rw [basisAddCircleProd, Module.Basis.repr_reindex_apply, Equiv.symm_symm, finSuccEquiv_zero,
    TopCat.singularCohomologyOneAddCircleProdBasis_repr_none _ _ _ y]

/-- The second coordinate of {lean}`x` in {name}`basisAddCircleProd`, the coefficient of $`[dt]`, is
the coordinate in {name}`basisBaseClass` of the slant product $`x / [0]` by the class of $`0`. -/
@[simp]
lemma basisAddCircleProd_repr_one
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
    (x : (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1) :
    (basisAddCircleProd φ p hdet).repr x 1 =
      (basisBaseClass φ hdet).repr
        (TopCat.singularSlant ℤ (𝟙_ (ModuleCat.{0} ℤ)) _ (TopCat.of (MappingTorus φ))
          (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 0 1 1 (zero_add _)
          (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{0} ℤ)) (0 : AddCircle p) (1 : ℤ)) x)
        0 := by
  rw [basisAddCircleProd, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
    show finSuccEquiv 1 1 = some 0 from rfl,
    TopCat.singularCohomologyOneAddCircleProdBasis_repr_some]

/-- *The basis $`([ds], [dt])` of $`H^1((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})`
in integral cohomology*: the basis {name}`TauCeti.MappingTorus.basisAddCircleProd` read in
{name}`TopCat.integralCohomology`, the model of the cup pairing and of the Seiberg–Witten wall
class, through {name}`TopCat.integralCohomologyEquiv`. -/
def integralBasisAddCircleProd
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0) :
    Module.Basis (Fin 2) ℤ
      ((TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCohomology 1) :=
  (basisAddCircleProd φ p hdet).map
    ((TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCohomologyEquiv 1).symm

/-- The vectors of {name}`integralBasisAddCircleProd` correspond to those of
{name}`basisAddCircleProd`, the classes $`[ds]` and $`[dt]`. -/
@[simp]
lemma integralCohomologyEquiv_integralBasisAddCircleProd
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0) (i : Fin 2) :
    (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCohomologyEquiv 1
        (integralBasisAddCircleProd φ p hdet i) = basisAddCircleProd φ p hdet i := by
  simp [integralBasisAddCircleProd]

/-- The coordinates of an integral class {lean}`x` in {name}`integralBasisAddCircleProd` are those
of its unit-coefficient image in {name}`basisAddCircleProd`, computed by
{name}`basisAddCircleProd_repr_zero` and {name}`basisAddCircleProd_repr_one`. -/
@[simp]
lemma integralBasisAddCircleProd_repr
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
    (x : (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCohomology 1) :
    (integralBasisAddCircleProd φ p hdet).repr x = (basisAddCircleProd φ p hdet).repr
      ((TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCohomologyEquiv 1 x) := by
  rw [integralBasisAddCircleProd, Module.Basis.map_repr, LinearEquiv.symm_symm]
  rfl

/-- *The cup product of the basis is $`[ds] \smile [dt]`.* The integral cup product of the two
vectors of {name}`integralBasisAddCircleProd` is, in unit coefficients, the class
$`t = \operatorname{pr}_1^* \theta_p \smile \operatorname{pr}_2^* [dt]` of
{forward}`TauCeti.MappingTorus.exists_isOfFinAddOrder_sub_smul_add_smul_addCircleProd`; for $`p = 1`
it is the class $`[ds \land dt]`. -/
theorem integralCohomologyEquiv_integralCup_integralBasisAddCircleProd
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0) :
    (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCohomologyEquiv 2
        ((TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCup 1 1 2 rfl
          (integralBasisAddCircleProd φ p hdet 0) (integralBasisAddCircleProd φ p hdet 1)) =
      (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCup ℤ
        (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 1 1 2 rfl
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst (TopCat.of (AddCircle p))
          (TopCat.of (MappingTorus φ))) 1 (AddCircle.angularClass p))
        (TopCat.singularCohomologyMap (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd
          (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))) 1 (baseClass φ)) := by
  rw [TopCat.integralCohomologyEquiv_integralCup,
    integralCohomologyEquiv_integralBasisAddCircleProd,
    integralCohomologyEquiv_integralBasisAddCircleProd, basisAddCircleProd_zero,
    basisAddCircleProd_one]

end FirstCohomology

variable [Module.Free ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)).homology 1)]
  [Module.Finite ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)).homology 1)]

variable {E : Type} [T2Space F] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E F] [CompactSpace F] [ConnectedSpace F]
  (o : HomologicalOrientation F E 2) (hn : finrank ℝ E = 2)

/-! ### The second cohomology of $`(\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}` modulo torsion -/

variable {p : ℝ} [Fact (0 < p)]

/-- *$`H^2((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` is spanned modulo torsion by
$`\operatorname{pr}_2^* v` and $`\theta_p \smile \operatorname{pr}_2^* a`.* Let {lean}`φ` be an
orientation-preserving homeomorphism of a closed connected oriented surface {lean}`F` with
$`\det(1 - \varphi_*) \neq 0` on $`H_1(F; \mathbb{Z})`, let $`v \in H^2(Y_{\varphi}; \mathbb{Z})`
pair to one with the fibre class and let {lean}`a` generate $`H^1(Y_{\varphi}; \mathbb{Z})`. Then
every class $`x \in H^2((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` differs from
$`m \cdot \operatorname{pr}_2^* v + c \cdot (\operatorname{pr}_1^* \theta_p \smile \operatorname{pr}_2^* a)`
by an element of finite order, for some integers $`m` and $`c`, where $`\theta_p` is the angular
class of the circle. For $`p = 1`, $`\theta_1 = [ds]`, and when {lean}`a` is the class $`[dt]` of
the base circle of $`Y_{\varphi}` the second class is $`t = [ds \land dt]`. -/
theorem exists_isOfFinAddOrder_sub_smul_add_smul_addCircleProd
    (hφ : o.mapFundamentalClass hn ⟨φ, φ.continuous⟩ = o.fundamentalClass hn)
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
    {v : (TopCat.of (MappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (ModuleCat.of ℤ ℤ) 2}
    (hv : o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) (incl φ)
      ((TopCat.of (MappingTorus φ)).singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ)
        uliftIntIso.hom 2 v) = 1)
    {a : (TopCat.of (MappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (ModuleCat.of ℤ ℤ) 1} (ha : ∀ c, ∃ m : ℤ, c = m • a)
    (x : (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℤ) 2) :
    ∃ m c : ℤ, IsOfFinAddOrder (x -
      (m • TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
          (TopCat.of (MappingTorus φ))) 2 v +
        c • (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCup ℤ
          (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (ModuleCat.of ℤ ℤ)).hom 1 1 2 rfl
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst (TopCat.of (AddCircle p))
            (TopCat.of (MappingTorus φ))) 1 (AddCircle.angularClass p))
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
            (TopCat.of (MappingTorus φ))) 1 a))) :=
  TopCat.exists_isOfFinAddOrder_sub_smul_add_smul_addCircle (n := 1) _ _
    (fun b ↦ ⟨_, isOfFinAddOrder_sub_evalFundamentalClass_chainCoefficientMap_smul φ o hn hφ hdet
      hv b⟩)
    (fun c ↦ (ha c).imp fun m hm ↦ by rw [hm, sub_self]; exact IsOfFinAddOrder.zero) x

/-- *$`\operatorname{pr}_2^* v` and $`\theta_p \smile \operatorname{pr}_2^* a` are independent
modulo torsion.* Under the hypotheses of
{name}`TauCeti.MappingTorus.exists_isOfFinAddOrder_sub_smul_add_smul_addCircleProd`, the class
$`m \cdot \operatorname{pr}_2^* v + c \cdot (\operatorname{pr}_1^* \theta_p \smile \operatorname{pr}_2^* a)`
of $`H^2((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` has finite order only for
$`m = c = 0`. So the two classes form a basis of
$`H^2((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` modulo torsion, and the integers
{lean}`m` and {lean}`c` of the decomposition are unique. -/
theorem isOfFinAddOrder_smul_add_smul_addCircleProd_iff
    (hφ : o.mapFundamentalClass hn ⟨φ, φ.continuous⟩ = o.fundamentalClass hn)
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
    {v : (TopCat.of (MappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (ModuleCat.of ℤ ℤ) 2}
    (hv : o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) (incl φ)
      ((TopCat.of (MappingTorus φ)).singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ)
        uliftIntIso.hom 2 v) = 1)
    {a : (TopCat.of (MappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (ModuleCat.of ℤ ℤ) 1} (ha : ∀ c, ∃ m : ℤ, c = m • a) (m c : ℤ) :
    IsOfFinAddOrder
      (m • TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
          (TopCat.of (MappingTorus φ))) 2 v +
        c • (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCup ℤ
          (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (ModuleCat.of ℤ ℤ)).hom 1 1 2 rfl
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst (TopCat.of (AddCircle p))
            (TopCat.of (MappingTorus φ))) 1 (AddCircle.angularClass p))
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
            (TopCat.of (MappingTorus φ))) 1 a)) ↔
      m = 0 ∧ c = 0 := by
  have := ChartedSpace.locallyPathConnectedSpace E F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- The generator `a` of `H¹(Y_φ; ℤ) ≅ ℤ` is nonzero, and `H¹(Y_φ; ℤ)` is torsion-free.
  obtain ⟨k, hk⟩ := ha ((cohomologyOneEquiv φ (ModuleCat.of ℤ ℤ) hdet).symm 1)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact one_ne_zero ((cohomologyOneEquiv φ (ModuleCat.of ℤ ℤ) hdet).symm.map_eq_zero_iff.1
      (hk.trans (zsmul_zero k)))
  have ha' : ∀ m : ℤ, IsOfFinAddOrder (m • a) → m = 0 := fun _ hm ↦
    (IsAddTorsionFree.zsmul_eq_zero_iff_left ha0).1 ((isOfFinAddOrder_iff_eq_zero _).1 hm)
  exact TopCat.isOfFinAddOrder_smul_add_smul_addCircle_iff (n := 1) _ _
    (fun _ hm ↦ eq_zero_of_isOfFinAddOrder_smul_of_evalFundamentalClass_eq_one φ o hn hφ hdet hv hm)
    ha' m c

/-! ### The second cohomology of $`(\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}` in integral
cohomology -/

section IntegralCohomology

/- The statements below are about `TopCat.integralCohomology`, which carries the `ℤ`-linear
structure `CategoryTheory.Linear.preadditiveIntLinear`; it takes precedence here over the local
instance `ModuleCat.instLinear` of the unit-coefficient statements above, so that pullbacks of
integral classes are elaborated in integral cohomology. -/
attribute [local instance 1200] Linear.preadditiveIntLinear

/-- Every class of $`H^2(Y_{\varphi}; \mathbb{Z})`, read with unit coefficients, differs from a
multiple of a class {lean}`v` pairing to one with the fibre by an element of finite order. -/
private theorem exists_isOfFinAddOrder_sub_smul_integralCohomologyEquiv
    (hφ : o.mapFundamentalClass hn ⟨φ, φ.continuous⟩ = o.fundamentalClass hn)
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
    {v : (TopCat.of (MappingTorus φ)).integralCohomology 2}
    (hv : o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) (incl φ) v = 1) (b) :
    ∃ m : ℤ,
      IsOfFinAddOrder (b - m • (TopCat.of (MappingTorus φ)).integralCohomologyEquiv 2 v) := by
  set e := (TopCat.of (MappingTorus φ)).integralCohomologyEquiv 2
  refine ⟨o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) (incl φ) (e.symm b), ?_⟩
  simpa using e.toLinearMap.toAddMonoidHom.isOfFinAddOrder
    (isOfFinAddOrder_sub_evalFundamentalClass_smul φ o hn hφ hdet hv (e.symm b))

variable [PathConnectedSpace F]

/-- *$`H^2((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` is spanned modulo torsion by
$`\operatorname{pr}_2^* v` and $`[ds] \smile [dt]`.* Let {lean}`φ` be an orientation-preserving
homeomorphism of a closed connected oriented surface {lean}`F` with $`\det(1 - \varphi_*) \neq 0` on
$`H_1(F; \mathbb{Z})`, and let $`v \in H^2(Y_{\varphi}; \mathbb{Z})` pair to one with the fibre
class. Then every integral class
$`x \in H^2((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` differs from
$`m \cdot \operatorname{pr}_2^* v + c \cdot (b_0 \smile b_1)` by an element of finite order, for
some integers $`m` and $`c`, where $`(b_0, b_1)` is the basis
{name}`TauCeti.MappingTorus.integralBasisAddCircleProd` of $`H^1`. This is the integral form of
{name}`TauCeti.MappingTorus.exists_isOfFinAddOrder_sub_smul_add_smul_addCircleProd`, in the model of
the cup pairing. -/
theorem exists_isOfFinAddOrder_sub_smul_add_smul_integralCup_integralBasisAddCircleProd
    (hφ : o.mapFundamentalClass hn ⟨φ, φ.continuous⟩ = o.fundamentalClass hn)
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
    {v : (TopCat.of (MappingTorus φ)).integralCohomology 2}
    (hv : o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) (incl φ) v = 1)
    (x : (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCohomology 2) :
    ∃ m c : ℤ, IsOfFinAddOrder (x -
      (m • TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
          (TopCat.of (MappingTorus φ))) 2 v +
        c • (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCup 1 1 2 rfl
          (integralBasisAddCircleProd φ p hdet 0) (integralBasisAddCircleProd φ p hdet 1))) := by
  set e := (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCohomologyEquiv 2
  obtain ⟨m, c, h⟩ := TopCat.exists_isOfFinAddOrder_sub_smul_add_smul_addCircle (p := p) (n := 1)
    _ _ (exists_isOfFinAddOrder_sub_smul_integralCohomologyEquiv φ o hn hφ hdet hv)
    (fun c ↦ (exists_eq_zsmul_baseClass φ hdet c).imp fun m hm ↦ by
      rw [hm, sub_self]; exact IsOfFinAddOrder.zero) (e x)
  refine ⟨m, c, ?_⟩
  have h' := e.symm.toLinearMap.toAddMonoidHom.isOfFinAddOrder h
  rw [← TopCat.integralCohomologyEquiv_naturality,
    ← integralCohomologyEquiv_integralCup_integralBasisAddCircleProd φ p hdet] at h'
  simpa [e] using h'

/-- *$`\operatorname{pr}_2^* v` and $`[ds] \smile [dt]` are independent modulo torsion.* Under the
hypotheses of
{name}`exists_isOfFinAddOrder_sub_smul_add_smul_integralCup_integralBasisAddCircleProd`, the
integral class $`m \cdot \operatorname{pr}_2^* v + c \cdot (b_0 \smile b_1)` has finite order only
for $`m = c = 0`. So the two classes form a basis of
$`H^2((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` modulo torsion. -/
theorem isOfFinAddOrder_smul_add_smul_integralCup_integralBasisAddCircleProd_iff
    (hφ : o.mapFundamentalClass hn ⟨φ, φ.continuous⟩ = o.fundamentalClass hn)
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
    {v : (TopCat.of (MappingTorus φ)).integralCohomology 2}
    (hv : o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) (incl φ) v = 1) (m c : ℤ) :
    IsOfFinAddOrder
      (m • TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
          (TopCat.of (MappingTorus φ))) 2 v +
        c • (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCup 1 1 2 rfl
          (integralBasisAddCircleProd φ p hdet 0) (integralBasisAddCircleProd φ p hdet 1)) ↔
      m = 0 ∧ c = 0 := by
  set e := (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).integralCohomologyEquiv 2
  set eY := (TopCat.of (MappingTorus φ)).integralCohomologyEquiv 2
  -- No nonzero multiple of `v` has finite order: it pairs to `m` with the fibre class.
  have hv' : ∀ m : ℤ, IsOfFinAddOrder (m • eY v) → m = 0 := fun m hm ↦ by
    have h := (isOfFinAddOrder_iff_evalFundamentalClass_eq_zero φ o hn hφ hdet _ (m • v)).1
      (by simpa [eY] using eY.symm.toLinearMap.toAddMonoidHom.isOfFinAddOrder hm)
    simpa [hv] using h
  -- No nonzero multiple of the base class has finite order: it is a basis vector.
  have ha' : ∀ m : ℤ, IsOfFinAddOrder (m • baseClass φ) → m = 0 := fun m hm ↦
    (IsAddTorsionFree.zsmul_eq_zero_iff_left (by simpa using (basisBaseClass φ hdet).ne_zero 0)).1
      ((isOfFinAddOrder_iff_eq_zero _).1 hm)
  rw [← (TopCat.isOfFinAddOrder_smul_add_smul_addCircle_iff (p := p) (n := 1) _ _ hv' ha' m c),
    ← (show Function.Injective e.toLinearMap.toAddMonoidHom from e.injective).isOfFinAddOrder_iff]
  simp [e, eY, TopCat.integralCohomologyEquiv_naturality,
    integralCohomologyEquiv_integralCup_integralBasisAddCircleProd]

end IntegralCohomology

end TauCeti.MappingTorus
