/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Orbit
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LeftToRight
import scripts.DocRoles

set_option doc.verso true

/-!
# The coadjoint orbit as a right space: the opposite sign convention for generators

Let $`G` be a real Lie group with Lie algebra
$`\mathfrak{g} = \operatorname{GroupLieAlgebra}(I, G)`, let $`\nu \in \mathfrak{g}^*`, and let
$`O = G / G_{\nu}` be its coadjoint orbit with the Kirillov–Kostant–Souriau form $`\omega`
({name}`Module.Dual.coadjointOrbitForm`) and the orbit map $`\mu : O \to \mathfrak{g}^*`,
$`[g] \mapsto \operatorname{Ad}^*_g \nu`. Tau Ceti's conventions are those of a left action:
$`\operatorname{Ad}^*_g \nu = \nu \circ \operatorname{Ad}_{g^{-1}}`, the generator $`\xi_O` of
$`\xi \in \mathfrak{g}` is the derivative of $`g \mapsto g \cdot x` at the identity, and $`\mu` is a
moment map, $`d\langle\mu, \xi\rangle = \iota_{\xi_O} \omega`
({name}`Module.Dual.isEquivariantMomentMap_coadjointOrbitForm`). Differentiating the coadjoint
action gives $`\langle d\mu(\xi_O), \eta\rangle = \langle \mu, [\eta, \xi]\rangle`.

Much of the literature instead lets $`\mathfrak{g}` act on $`\mathfrak{g}^*` by
$`\langle \xi \cdot \nu, \eta\rangle = \langle \nu, [\xi, \eta]\rangle`. This is the infinitesimal
form of the _right_ action
$`\nu \cdot g = \nu \circ \operatorname{Ad}_g = \operatorname{Ad}^*_{g^{-1}} \nu`, so its generators
are the opposite vectors. This file makes that comparison on the orbit itself. The right space is
{forward_lean}`TauCeti.LeftToRightAction G O`, a copy of $`O` on which $`G` acts by
$`y \cdot g = g^{-1} \cdot y`, and the comparison is the identity map
{name}`TauCeti.LeftToRightAction.equiv`, which carries $`\omega` to the form $`\omega'`
({forward}`Module.Dual.rightCoadjointOrbitForm`) and $`\mu` to
$`\mu' = \mu \circ \operatorname{equiv}^{-1}`. Writing $`\xi^\sharp` for the generator of the right
action ({name}`TauCeti.rightFundamentalVectorField`):

* the identity comparison preserves the form, $`\operatorname{equiv}^* \omega' = \omega`
  ({forward}`Module.Dual.mpullback_equiv_rightCoadjointOrbitForm`), so $`\omega'` is again
  symplectic ({forward}`Module.Dual.isSymplectic_rightCoadjointOrbitForm`);
* $`\mu'` is equivariant for the right actions,
  $`\mu'(y \cdot g) = \mu'(y) \circ \operatorname{Ad}_g`
  ({forward}`Module.Dual.orbitMap_equiv_symm_op_smul_apply`);
* the generators are opposite, $`\xi^\sharp = -\xi_O`
  ({name}`TauCeti.LeftToRightAction.rightFundamentalVectorField_apply_eq_neg`), and they
  differentiate $`\mu'` by the literature's rule
  $`\langle d\mu'(\xi^\sharp), \eta\rangle = \langle \mu', [\xi, \eta]\rangle`
  ({forward}`Module.Dual.mvfderiv_orbitMap_equiv_symm_apply_rightFundamentalVectorField`);
* with neither the form nor the moment map negated, the contraction equation changes sign:
  $`\iota_{\xi^\sharp} \omega' = -d\langle\mu', \xi\rangle`, that is, $`\xi^\sharp` is the
  Hamiltonian vector field of $`-\langle\mu', \xi\rangle`
  ({forward}`Module.Dual.isHamiltonianVectorField_rightCoadjointOrbitForm_rightFundamentalVectorField`);
* the KKS values on generators are unchanged,
  $`\omega'(\xi^\sharp, \eta^\sharp) = \langle \mu', [\xi, \eta]\rangle`
  ({forward}`Module.Dual.eval₂_rightCoadjointOrbitForm_rightFundamentalVectorField`), because both
  generators change sign.

These are the orbit cases of facts about any form and any (equivariant) moment map of a left action
carried to {forward_lean (ns := TauCeti)}`LeftToRightAction G M`, proved in
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LeftToRight`; for instance
{name}`TauCeti.SmoothTwoForm.IsMomentMap.isHamiltonianVectorField_rightFundamentalVectorField` is
the general contraction equation.

In this convention $`\xi \mapsto \xi^\sharp` is a homomorphism of Lie algebras,
$`[\xi^\sharp, \eta^\sharp] = [\xi, \eta]^\sharp`
({name}`TauCeti.mlieBracket_rightFundamentalVectorField`), whereas $`\xi \mapsto \xi_O` is an
antihomomorphism. In particular, the critical points of a height $`f_X = \langle\mu, X\rangle` are
the zeros of $`X^\sharp` as well as of $`X_O`, and a moment-map statement transferred from a source
using the right-action convention changes the sign of its contraction equation, not of $`\omega` or
of $`\mu`.

## Main definitions

* $`\operatorname{rightCoadjointOrbitForm}(\nu)`: the KKS form on the right space
  $`\operatorname{LeftToRightAction}(G, G / G_{\nu})`.

## Main results

* {forward}`Module.Dual.mpullback_equiv_rightCoadjointOrbitForm`: the identity comparison preserves
  the KKS form.
* {forward}`Module.Dual.orbitMap_equiv_symm_op_smul_apply`:
  $`\mu'(y \cdot g) = \mu'(y) \circ \operatorname{Ad}_g`.
* {forward}`Module.Dual.mvfderiv_orbitMap_equiv_symm_apply_rightFundamentalVectorField`:
  $`\langle d\mu'(\xi^\sharp), \eta\rangle = \langle \mu', [\xi, \eta]\rangle`.
* {forward}`Module.Dual.isHamiltonianVectorField_rightCoadjointOrbitForm_rightFundamentalVectorField`:
  $`\iota_{\xi^\sharp} \omega' = -d\langle\mu', \xi\rangle`.
* {forward}`Module.Dual.eval₂_rightCoadjointOrbitForm_rightFundamentalVectorField`:
  $`\omega'(\xi^\sharp, \eta^\sharp) = \langle \mu', [\xi, \eta]\rangle`.

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 9.3 and 14.2 (left and right infinitesimal generators
  and the coadjoint action).
-/

public section

noncomputable section

open Function Module Manifold MulOpposite TauCeti TauCeti.Lie
open scoped Manifold ContDiff

namespace Module.Dual

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (ν : Module.Dual ℝ (GroupLieAlgebra I G))

/-- The *Kirillov–Kostant–Souriau form on the right space*
$`\operatorname{LeftToRightAction}(G, G / G_{\nu})`, on which {lean}`G` acts by
$`y \cdot g = g^{-1} \cdot y`: the KKS form $`\omega` carried along the identity map
{name}`LeftToRightAction.equiv`. -/
def rightCoadjointOrbitForm :
    SmoothTwoForm
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (LeftToRightAction G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)) :=
  SmoothForm.mpullback (LeftToRightAction.equiv G _).symm LeftToRightAction.contMDiff_equiv_symm
    ν.coadjointOrbitForm

/-- The form $`\omega'` evaluates as $`\omega` at the corresponding point of the orbit. -/
theorem eval₂_rightCoadjointOrbitForm
    (y : LeftToRightAction G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν))
    (v w : TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) y) :
    SmoothBundleForm.eval₂ ν.rightCoadjointOrbitForm y v w =
      SmoothBundleForm.eval₂ ν.coadjointOrbitForm ((LeftToRightAction.equiv G _).symm y) v w :=
  LeftToRightAction.eval₂_mpullback_equiv_symm _ y v w

/-- *The identity comparison preserves the KKS form*: pulled back along
{name}`LeftToRightAction.equiv`, the form $`\omega'` is $`\omega`. -/
@[simp]
theorem mpullback_equiv_rightCoadjointOrbitForm :
    SmoothForm.mpullback (LeftToRightAction.equiv G _) LeftToRightAction.contMDiff_equiv
        ν.rightCoadjointOrbitForm = ν.coadjointOrbitForm := by
  simpa [rightCoadjointOrbitForm] using
    SmoothForm.mpullback_mpullback_symm (LeftToRightAction.diffeomorph _ ∞ G _) ν.coadjointOrbitForm

/-- The KKS form on the right space is symplectic. -/
theorem isSymplectic_rightCoadjointOrbitForm : ν.rightCoadjointOrbitForm.IsSymplectic := by
  simpa [rightCoadjointOrbitForm] using
    ((LeftToRightAction.diffeomorph _ ∞ G _).symm.isLocalDiffeomorph.isSymplectic_mpullback_iff
      (LeftToRightAction.diffeomorph _ ∞ G _).symm.surjective).2 ν.isSymplectic_coadjointOrbitForm

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- *The orbit map is equivariant for the right actions*: for the right action
$`y \cdot g = g^{-1} \cdot y` on the orbit, $`\mu'(y \cdot g) = \mu'(y) \circ \operatorname{Ad}_g`,
the right coadjoint action $`\nu \cdot g = \nu \circ \operatorname{Ad}_g` of the literature
convention. This is {name}`TauCeti.LeftToRightAction.apply_equiv_symm_op_smul_apply` for the orbit
map, which needs only the equivariance of the orbit map, not the hypotheses on {lean}`E` and
{lean}`I` which make it a moment map. -/
theorem orbitMap_equiv_symm_op_smul_apply (g : G)
    (y : LeftToRightAction G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν))
    (η : GroupLieAlgebra I G) :
    (coadjointRepresentation ℝ I G).orbitMap ν ((LeftToRightAction.equiv G _).symm (op g • y)) η =
      (coadjointRepresentation ℝ I G).orbitMap ν ((LeftToRightAction.equiv G _).symm y)
        (adjointContinuousLinearMap (I := I) g η) :=
  LeftToRightAction.apply_equiv_symm_op_smul_apply (Representation.orbitMap_smul _ _) g y η

/-- *The literature's infinitesimal coadjoint action.* Along the generator $`\xi^\sharp` of the
right action, the component $`\langle\mu', \eta\rangle` of the orbit map changes at the rate
$`\langle \mu', [\xi, \eta]\rangle`: the generators $`\xi^\sharp` realize the action
$`\langle \xi \cdot \nu, \eta\rangle = \langle \nu, [\xi, \eta]\rangle` on the orbit. -/
theorem mvfderiv_orbitMap_equiv_symm_apply_rightFundamentalVectorField
    (y : LeftToRightAction G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν))
    (ξ η : GroupLieAlgebra I G) :
    mvfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y' ↦ (coadjointRepresentation ℝ I G).orbitMap ν
          ((LeftToRightAction.equiv G _).symm y') η) y
        (rightFundamentalVectorField
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          ξ y) =
      (coadjointRepresentation ℝ I G).orbitMap ν ((LeftToRightAction.equiv G _).symm y)
        ⁅ξ, η⁆ :=
  ν.isEquivariantMomentMap_coadjointOrbitForm.mvfderiv_apply_equiv_symm_rightFundamentalVectorField
    y ξ η

/-- *The contraction equation in the right-action convention.* With the KKS form and the orbit map
both unchanged, the generator $`\xi^\sharp` of the right action is the Hamiltonian vector field of
$`-\langle\mu', \xi\rangle`: $`\iota_{\xi^\sharp} \omega' = -d\langle\mu', \xi\rangle`. -/
theorem isHamiltonianVectorField_rightCoadjointOrbitForm_rightFundamentalVectorField
    (ξ : GroupLieAlgebra I G) :
    ν.rightCoadjointOrbitForm.IsHamiltonianVectorField
      (fun y ↦ -(coadjointRepresentation ℝ I G).orbitMap ν
        ((LeftToRightAction.equiv G _).symm y) ξ)
      (rightFundamentalVectorField
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ξ) :=
  ν.isEquivariantMomentMap_coadjointOrbitForm.toIsMomentMap
    |>.isHamiltonianVectorField_rightFundamentalVectorField ξ

/-- *The KKS values on generators are convention independent.* The form $`\omega'` pairs the
generators $`\xi^\sharp` and $`\eta^\sharp` of the right action to
$`\langle \mu', [\xi, \eta]\rangle`, as $`\omega` pairs $`\xi_O` and $`\eta_O`. -/
theorem eval₂_rightCoadjointOrbitForm_rightFundamentalVectorField
    (y : LeftToRightAction G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν))
    (ξ η : GroupLieAlgebra I G) :
    SmoothBundleForm.eval₂ ν.rightCoadjointOrbitForm y
        (rightFundamentalVectorField
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ξ y)
        (rightFundamentalVectorField
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) η y) =
      (coadjointRepresentation ℝ I G).orbitMap ν ((LeftToRightAction.equiv G _).symm y)
        ⁅ξ, η⁆ :=
  ν.isEquivariantMomentMap_coadjointOrbitForm.eval₂_mpullback_equiv_symm_rightFundamentalVectorField
    y ξ η

end Module.Dual
