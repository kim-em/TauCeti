/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Coadjoint
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.LeftAction
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.Quotient.Form
import scripts.DocRoles

set_option doc.verso true

/-!
# Connection forms of free proper quotients

Let a finite-dimensional real Lie group $`G` act smoothly, freely and properly on the left on a
finite-dimensional boundaryless manifold $`M`. The orbit projection $`M \to M / G` is a smooth
principal $`G`-bundle for the right action $`x \cdot g = g^{-1} \cdot x`
({name}`ProperSMul.principalBundle_orbitRelFiber`), whose charted total space is identified with
$`M` by the diffeomorphism $`\varphi` = {name}`ProperSMul.orbitRelFiberDiffeomorph`. This file reads
the connection forms of that principal bundle on $`M` itself.

Since $`\varphi(x \cdot g) = g^{-1} \cdot \varphi(x)`, the differential of $`\varphi` carries the
fundamental vector field $`\xi^\sharp` of the right action to the *negative* of the fundamental
vector field $`\xi_M` of the left action
({forward}`ProperSMul.mfderiv_orbitRelFiberDiffeomorph_rightFundamentalVectorField`). So a
connection form $`A` of the bundle of orbits, transported to the $`\mathfrak{g}`-valued one-form
$`A_M = (\varphi^{-1})^* A` on $`M` ({forward}`ProperSMul.orbitConnectionForm`), satisfies

* $`A_M(\xi_M) = -\xi`
  ({forward}`ProperSMul.orbitConnectionForm_apply_fundamentalVectorField`), and
* $`(g \cdot)^* A_M = \operatorname{Ad}(g) \circ A_M`
  ({forward}`ProperSMul.mpullback_smul_orbitConnectionForm`),

the left-action form of the two laws $`A(\xi^\sharp) = \xi` and
$`R_g^* A = \operatorname{Ad}(g^{-1}) \circ A` of a connection form.

Pairing with a covector $`\nu \in \mathfrak{g}^*` gives the real one-form $`\langle\nu, A_M\rangle`
({name}`TauCeti.SmoothForm.mapCoeff`), with $`\langle\nu, A_M\rangle(\xi_M) = -\nu(\xi)`
({forward}`ProperSMul.mapCoeff_orbitConnectionForm_apply_fundamentalVectorField`). The action of
$`g` pulls it back to the pairing $`\langle \operatorname{Ad}^*_{g^{-1}} \nu, A_M\rangle` with the
moved covector
({forward}`ProperSMul.mpullback_smul_mapCoeff_orbitConnectionForm_eq_coadjointRepresentation`), so
it is invariant under every $`g` with $`\operatorname{Ad}^*_g \nu = \nu`
({forward}`ProperSMul.mpullback_smul_mapCoeff_orbitConnectionForm`); for $`\nu` fixed by the
coadjoint action it is $`G`-invariant. These are the two properties asked of the one-form that
shifts the level $`\mu^{-1}(\nu)` of the cotangent moment map to its zero level in magnetic
cotangent reduction at a coadjoint-fixed value. Since connection forms exist when $`M` is σ-compact,
so does, for every $`\nu`, a one-form invariant under the coadjoint stabilizer of $`\nu` and pairing
every $`\xi_M` with $`-\nu(\xi)`
({forward}`ProperSMul.exists_mpullback_smul_eq_and_apply_fundamentalVectorField_eq_neg`).

The curvature $`F_A = dA + \tfrac{1}{2} [A \wedge A]` of $`A` is read on $`M` as the curvature of
$`A_M` ({name}`TauCeti.gaugeCurvature`, which commutes with the pullback along $`\varphi^{-1}` by
{name}`TauCeti.mpullback_gaugeCurvature`). For $`\nu` fixed by the coadjoint action, $`\nu` vanishes
on all brackets ({name}`TauCeti.apply_lie_eq_zero_of_lieAnnihilator_eq_top`), so the real two-form
$`\langle\nu, F_{A_M}\rangle` is the exact form $`d\langle\nu, A_M\rangle`
({name}`TauCeti.Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ`). As $`\langle\nu, A_M\rangle` is
invariant and pairs the fundamental vector fields with constants, $`\langle\nu, F_{A_M}\rangle` is
the pullback along the orbit projection of a unique two-form on $`M / G`, which is closed
({forward}`ProperSMul.existsUnique_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature`,
{forward}`ProperSMul.isClosed_of_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature`). This two-form is
the magnetic term of cotangent reduction at $`\nu` for the connection $`A`.

## Main definitions

* {forward}`ProperSMul.orbitConnectionForm` applied to $`A`: a connection form $`A` of the bundle of
  orbits, read on $`M`.

## Main results

* {forward}`ProperSMul.mfderiv_orbitRelFiberDiffeomorph_rightFundamentalVectorField`: the
  identification of the total space with $`M` negates fundamental vector fields.
* {forward}`ProperSMul.orbitConnectionForm_apply_fundamentalVectorField`: $`A_M(\xi_M) = -\xi`.
* {forward}`ProperSMul.mpullback_smul_orbitConnectionForm`:
  $`(g \cdot)^* A_M = \operatorname{Ad}(g) \circ A_M`.
* {forward}`ProperSMul.mapCoeff_orbitConnectionForm_apply_fundamentalVectorField`:
  $`\langle\nu, A_M\rangle(\xi_M) = -\nu(\xi)`.
* {forward}`ProperSMul.mpullback_smul_mapCoeff_orbitConnectionForm_eq_coadjointRepresentation`:
  $`(g \cdot)^* \langle\nu, A_M\rangle = \langle \operatorname{Ad}^*_{g^{-1}} \nu, A_M\rangle`.
* {forward}`ProperSMul.mpullback_smul_mapCoeff_orbitConnectionForm`: the one-form
  $`\langle\nu, A_M\rangle` is invariant under every $`g` fixing $`\nu`.
* {forward}`ProperSMul.exists_mpullback_smul_eq_and_apply_fundamentalVectorField_eq_neg`: on a
  σ-compact $`M`, a one-form invariant under the coadjoint stabilizer of $`\nu` and pairing every
  fundamental vector field with $`-\nu` exists.
* {forward}`ProperSMul.existsUnique_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature`,
  {forward}`ProperSMul.isClosed_of_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature`: the curvature
  pairing $`\langle\nu, F_{A_M}\rangle` descends to a unique two-form on $`M / G`, which is closed.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, §1 (connection forms) and §5 (curvature forms and the structure equation).
* Juan-Pablo Ortega and Tudor S. Ratiu, _Cotangent bundle reduction_, in *Encyclopedia of
  Mathematical Physics*, Elsevier, 2006 (principal connections of free actions and their pairings
  with coadjoint-fixed values).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite TauCeti
open scoped ContDiff Manifold

namespace ProperSMul

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] [IsCancelSMul G M]

/-- *The identification of the bundle of orbits with {lean}`M` negates fundamental vector fields.*
The diffeomorphism $`\varphi` from the charted total space of the bundle of orbits onto {lean}`M`
carries the fundamental vector field $`\xi^\sharp` of the right action $`x \cdot g = g^{-1} \cdot x`
to the negative of the fundamental vector field $`\xi_M` of the left action. -/
theorem mfderiv_orbitRelFiberDiffeomorph_rightFundamentalVectorField (ξ : GroupLieAlgebra I G)
    (x : letI := orbitRelQuotientChartedSpace I G I' M
      letI := orbitRelFiberBundle I G I' M
      ManifoldTotalSpace G (orbitRelFiber G M)) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelFiberBundle I G I' M
    mfderiv (𝓘(ℝ, QuotientModelSpace E E').prod I) I' (orbitRelFiberDiffeomorph I G I' M) x
        (rightFundamentalVectorField (𝓘(ℝ, QuotientModelSpace E E').prod I) ξ x) =
      -fundamentalVectorField I' ξ (orbitRelFiberDiffeomorph I G I' M x) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelFiberBundle I G I' M
  have := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  -- `φ (x · g) = g⁻¹ • φ x`.
  exact PrincipalBundle.mfderiv_rightFundamentalVectorField_of_apply_op_smul_eq_inv_smul
    ((orbitRelFiberDiffeomorph I G I' M).mdifferentiable (by simp) x)
    ((ContMDiffSMul.contMDiff_smul_const (n := ∞) (I := I) _ _).mdifferentiableAt (by simp))
    (fun g ↦ orbitRelFiberDiffeomorph_op_smul g x) ξ

/-- The inverse of the identification of the bundle of orbits with {lean}`M` carries the fundamental
vector field $`\xi_M` of the left action to the negative of the fundamental vector field
$`\xi^\sharp` of the right action $`x \cdot g = g^{-1} \cdot x`. -/
theorem mfderiv_orbitRelFiberDiffeomorph_symm_fundamentalVectorField (ξ : GroupLieAlgebra I G)
    (x : M) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelFiberBundle I G I' M
    mfderiv I' (𝓘(ℝ, QuotientModelSpace E E').prod I) (orbitRelFiberDiffeomorph I G I' M).symm x
        (fundamentalVectorField I' ξ x) =
      -rightFundamentalVectorField (𝓘(ℝ, QuotientModelSpace E E').prod I) ξ
        ((orbitRelFiberDiffeomorph I G I' M).symm x) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelFiberBundle I G I' M
  -- Write `x = φ y`, so that `ξ_M x = -dφ (ξ♯ y)`, and apply `dφ⁻¹`.
  obtain ⟨y, rfl⟩ : ∃ y, orbitRelFiberDiffeomorph I G I' M y = x :=
    ⟨_, Diffeomorph.apply_symm_apply _ x⟩
  rw [← neg_neg (fundamentalVectorField I' ξ _),
    ← mfderiv_orbitRelFiberDiffeomorph_rightFundamentalVectorField, map_neg,
    Diffeomorph.mfderiv_symm_apply_mfderiv_apply _ (by simp)]
  -- The two sides are the same vector of the model space, at `y = φ⁻¹ (φ y)`.
  exact congrArg (fun z ↦ (-rightFundamentalVectorField (𝓘(ℝ, QuotientModelSpace E E').prod I) ξ z :
    QuotientModelSpace E E' × E)) (Diffeomorph.symm_apply_apply _ y).symm

/-! ### Connection forms read on $`M` -/

/-- A connection form {lean}`A` of the bundle of orbits of a free proper action, read on {lean}`M`:
the $`\mathfrak{g}`-valued one-form $`(\varphi^{-1})^* A` for the identification $`\varphi` of the
charted total space with {lean}`M` ({name}`ProperSMul.orbitRelFiberDiffeomorph`). When {lean}`A` is
a connection form, it takes the value $`-\xi` on the fundamental vector field $`\xi_M`
({forward}`ProperSMul.orbitConnectionForm_apply_fundamentalVectorField`) and is transformed by
$`\operatorname{Ad}(g)` under the action of $`g`
({forward}`ProperSMul.mpullback_smul_orbitConnectionForm`). -/
def orbitConnectionForm
    (A : letI := orbitRelQuotientChartedSpace I G I' M
      letI := orbitRelFiberBundle I G I' M
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
      SmoothForm (𝓘(ℝ, QuotientModelSpace E E').prod I) (ManifoldTotalSpace G (orbitRelFiber G M))
        E 1) :
    SmoothForm I' M E 1 :=
  letI := orbitRelQuotientChartedSpace I G I' M
  letI := orbitRelFiberBundle I G I' M
  haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  SmoothForm.mpullback (orbitRelFiberDiffeomorph I G I' M).symm
    (orbitRelFiberDiffeomorph I G I' M).symm.contMDiff A

section ConnectionForm

variable {A : letI := orbitRelQuotientChartedSpace I G I' M
  letI := orbitRelFiberBundle I G I' M
  haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  SmoothForm (𝓘(ℝ, QuotientModelSpace E E').prod I) (ManifoldTotalSpace G (orbitRelFiber G M)) E 1}

/-- The value of a connection form read on {lean}`M` on a tangent vector {lean}`v` at {lean}`x` is
the value of the connection form on the image of {lean}`v` in the total space of the bundle of
orbits. -/
theorem orbitConnectionForm_apply (x : M) (v : TangentSpace I' x) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelFiberBundle I G I' M
    haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
    (orbitConnectionForm A).val x ![v] =
      A.val ((orbitRelFiberDiffeomorph I G I' M).symm x)
        ![mfderiv I' (𝓘(ℝ, QuotientModelSpace E E').prod I)
          (orbitRelFiberDiffeomorph I G I' M).symm x v] := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelFiberBundle I G I' M
  have := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  exact SmoothForm.mpullback_apply_one _ _ A x v

/-- *A connection form read on {lean}`M` takes the value $`-\xi` on the fundamental vector field
$`\xi_M`* of the left action, since the identification of the bundle of orbits with {lean}`M`
carries the fundamental vector field $`\xi^\sharp` of the right action, on which a connection form
takes the value {lean}`ξ`, to $`-\xi_M`. -/
theorem orbitConnectionForm_apply_fundamentalVectorField
    (hA : letI := orbitRelQuotientChartedSpace I G I' M
      letI := orbitRelFiberBundle I G I' M
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
      PrincipalBundle.IsConnectionForm A)
    (x : M) (ξ : GroupLieAlgebra I G) :
    (orbitConnectionForm A).val x ![fundamentalVectorField I' ξ x] = -ξ := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelFiberBundle I G I' M
  have := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  rw [orbitConnectionForm_apply, mfderiv_orbitRelFiberDiffeomorph_symm_fundamentalVectorField,
    ← neg_one_smul ℝ (rightFundamentalVectorField _ ξ _), ContinuousAlternatingMap.vecCons_smul,
    hA.apply_rightFundamentalVectorField]
  -- The value `-ξ` is read in the model space `E`, which is the Lie algebra.
  exact neg_one_smul ℝ (ξ : E)

/-- *A connection form read on {lean}`M` is transformed by $`\operatorname{Ad}(g)` under the action
of {lean}`g`*: $`(g \cdot)^* A_M = \operatorname{Ad}(g) \circ A_M`. This is the equivariance
$`R_g^* A = \operatorname{Ad}(g^{-1}) \circ A` of the connection form, since the action of {lean}`g`
on {lean}`M` is the right action of $`g^{-1}` on the bundle of orbits. -/
theorem mpullback_smul_orbitConnectionForm
    (hA : letI := orbitRelQuotientChartedSpace I G I' M
      letI := orbitRelFiberBundle I G I' M
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
      PrincipalBundle.IsConnectionForm A)
    (g : G) :
    SmoothForm.mpullback (fun x : M ↦ g • x) (ContMDiffSMul.contMDiff_const_smul (I := I) g)
        (orbitConnectionForm A) =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g)
        (orbitConnectionForm A) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelFiberBundle I G I' M
  have := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  have := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  set φ := orbitRelFiberDiffeomorph I G I' M
  -- The action of `g` on `M` is the right action of `g⁻¹` on the bundle of orbits.
  have hcomp : (φ.symm ∘ fun x : M ↦ g • x) = (fun y ↦ op g⁻¹ • y) ∘ φ.symm :=
    funext fun x ↦ by
      have h := orbitRelFiberDiffeomorph_op_smul (I := I) (I' := I') g⁻¹ (φ.symm x)
      rw [inv_inv, φ.apply_symm_apply] at h
      rw [comp_apply, comp_apply, ← h, φ.symm_apply_apply]
  rw [orbitConnectionForm, SmoothForm.mpullback_mpullback_of_comp_eq _ φ.symm.contMDiff
    φ.symm.contMDiff (contMDiff_const_smul (op g⁻¹)) hcomp, hA.mpullback_op_smul, inv_inv,
    SmoothForm.mpullback_mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g)]

/-- *Pairing a connection form read on {lean}`M` with a covector.* For $`\nu \in \mathfrak{g}^*`,
the real one-form $`\langle\nu, A_M\rangle` takes the value $`-\nu(\xi)` on the fundamental vector
field $`\xi_M`. -/
theorem mapCoeff_orbitConnectionForm_apply_fundamentalVectorField
    (hA : letI := orbitRelQuotientChartedSpace I G I' M
      letI := orbitRelFiberBundle I G I' M
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
      PrincipalBundle.IsConnectionForm A)
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) (x : M) (ξ : GroupLieAlgebra I G) :
    (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν)
        (orbitConnectionForm A)).val x ![fundamentalVectorField I' ξ x] = -ν ξ :=
  Lie.mapCoeff_apply_eq_neg_of_apply_eq_neg
    (orbitConnectionForm_apply_fundamentalVectorField hA x ξ) ν

/-- *The action moves the covector paired with a connection form read on {lean}`M`.* Since
$`(g \cdot)^* A_M = \operatorname{Ad}(g) \circ A_M`, the action of {lean}`g` pulls the real one-form
$`\langle\nu, A_M\rangle` back to
$`\langle \nu \circ \operatorname{Ad}(g), A_M\rangle = \langle \operatorname{Ad}^*_{g^{-1}} \nu, A_M\rangle`.
-/
theorem mpullback_smul_mapCoeff_orbitConnectionForm_eq_coadjointRepresentation
    (hA : letI := orbitRelQuotientChartedSpace I G I' M
      letI := orbitRelFiberBundle I G I' M
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
      PrincipalBundle.IsConnectionForm A)
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) (g : G) :
    SmoothForm.mpullback (fun x : M ↦ g • x) (ContMDiffSMul.contMDiff_const_smul (I := I) g)
        (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν)
          (orbitConnectionForm A)) =
      SmoothForm.mapCoeff (F := E)
        (LinearMap.toContinuousLinearMap (Lie.coadjointRepresentation ℝ I G g⁻¹ ν))
        (orbitConnectionForm A) :=
  Lie.mpullback_mapCoeff_eq_coadjointRepresentation (mpullback_smul_orbitConnectionForm hA g) ν

/-- *The pairing $`\langle\nu, A_M\rangle` is invariant under every {lean}`g` fixing the covector
{lean}`ν`.* Since $`(g \cdot)^* A_M = \operatorname{Ad}(g) \circ A_M` and
$`\nu \circ \operatorname{Ad}(g) = \nu` when $`\operatorname{Ad}^*_g \nu = \nu`, the action of
{lean}`g` preserves the real one-form $`\langle\nu, A_M\rangle`. In particular, for a
coadjoint-fixed {lean}`ν` this one-form is {lean}`G`-invariant. -/
theorem mpullback_smul_mapCoeff_orbitConnectionForm
    (hA : letI := orbitRelQuotientChartedSpace I G I' M
      letI := orbitRelFiberBundle I G I' M
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
      PrincipalBundle.IsConnectionForm A)
    {ν : Module.Dual ℝ (GroupLieAlgebra I G)} {g : G}
    (hν : Lie.coadjointRepresentation ℝ I G g ν = ν) :
    SmoothForm.mpullback (fun x : M ↦ g • x) (ContMDiffSMul.contMDiff_const_smul (I := I) g)
        (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν)
          (orbitConnectionForm A)) =
      SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) (orbitConnectionForm A) :=
  Lie.mpullback_mapCoeff_eq_self_of_coadjointRepresentation_eq
    (mpullback_smul_orbitConnectionForm hA g) hν

/-- *A stabilizer-invariant one-form pairing the fundamental vector fields with $`-\nu` exists.* On
a σ-compact manifold {lean}`M` and for any $`\nu \in \mathfrak{g}^*`, some one-form $`\alpha` on
{lean}`M` is invariant under the coadjoint stabilizer $`G_{\nu}` of {lean}`ν` and pairs every
fundamental vector field with $`-\nu`. It is the pairing $`\alpha = \langle\nu, A_M\rangle` with a
connection form $`A` of the bundle of orbits, read on {lean}`M`
({name}`ProperSMul.orbitConnectionForm`), which exists by
{name}`TauCeti.PrincipalBundle.exists_isConnectionForm`. -/
theorem exists_mpullback_smul_eq_and_apply_fundamentalVectorField_eq_neg [SigmaCompactSpace M]
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    ∃ α : SmoothForm I' M ℝ 1,
      (∀ g ∈ (Lie.coadjointRepresentation ℝ I G).stabilizer ν,
        SmoothForm.mpullback (fun x : M ↦ g • x) (ContMDiffSMul.contMDiff_const_smul (I := I) g)
          α = α) ∧
      ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = -ν ξ := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelFiberBundle I G I' M
  have := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  have := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
  -- The orbit space is Hausdorff and σ-compact, so the bundle of orbits has a connection form.
  have : SigmaCompactSpace (MulAction.orbitRel.Quotient G M) :=
    isSigmaCompact_univ_iff.1 ((Quotient.mk_surjective (s := MulAction.orbitRel G M)).range_eq ▸
      isSigmaCompact_range continuous_quotient_mk')
  obtain ⟨A, hA⟩ := PrincipalBundle.exists_isConnectionForm (B := MulAction.orbitRel.Quotient G M)
    (G := G) (IB := 𝓘(ℝ, QuotientModelSpace E E')) (IG := I) (P := orbitRelFiber G M)
  exact ⟨_, fun g hg ↦ mpullback_smul_mapCoeff_orbitConnectionForm hA
    (Representation.mem_stabilizer.1 hg),
    mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA ν⟩

/-! ### The curvature pairing with a coadjoint-fixed covector -/

variable {β : E →L[ℝ] E →L[ℝ] E} {ν : Module.Dual ℝ (GroupLieAlgebra I G)}

/-- *The curvature pairing descends to the orbit space.* For a connection form {lean}`A` of the
bundle of orbits, read on {lean}`M` as $`A_M`, and a covector $`\nu \in \mathfrak{g}^*` fixed by the
coadjoint action, the real two-form $`\langle\nu, F\rangle`, the pairing of {lean}`ν` with the
curvature $`F` of $`A_M`, is the pullback along the orbit projection $`M \to M / G` of a unique
two-form on $`M / G`. -/
theorem existsUnique_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature
    (hA : letI := orbitRelQuotientChartedSpace I G I' M
      letI := orbitRelFiberBundle I G I' M
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := M)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν) :
    letI := orbitRelQuotientChartedSpace I G I' M
    ∃! b : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) ℝ 2,
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) b =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν)
          (gaugeCurvature β (orbitConnectionForm A)) := by
  rw [Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hν]
  exact existsUnique_mpullback_quotientMk_eq_mextDerivₗ
    (fun g ↦ mpullback_smul_mapCoeff_orbitConnectionForm hA (hν g)) (c := -ν)
    (mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA ν)

/-- *The descended curvature pairing is closed.* A two-form on $`M / G` whose pullback along the
orbit projection is the pairing $`\langle\nu, F_{\alpha}\rangle` of a coadjoint-fixed {lean}`ν` with
the curvature $`F_{\alpha}` of a $`\mathfrak{g}`-valued one-form {lean}`α` on {lean}`M` is closed.
-/
theorem isClosed_of_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν) {α : SmoothForm I' M E 1} :
    letI := orbitRelQuotientChartedSpace I G I' M
    ∀ {b : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) b =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) (gaugeCurvature β α) →
      b.IsClosed := by
  rw [Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hν]
  exact isClosed_of_mpullback_quotientMk_eq_mextDerivₗ

end ConnectionForm

end ProperSMul
