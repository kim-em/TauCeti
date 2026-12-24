/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm
public import TauCeti.Geometry.Manifold.FiberBundle.Submersion
import scripts.DocRoles

set_option doc.verso true

/-!
# The affine space of connection forms

Let $`P` be a smooth principal $`G`-bundle over $`B`, with charted total space
{forward_lean}`TauCeti.ManifoldTotalSpace G P` and Lie algebra $`\mathfrak{g}` of $`G`. This file
shows that the connection forms ({name}`TauCeti.PrincipalBundle.IsConnectionForm`) form an affine
space over the tensorial one-forms of type {name}`TauCeti.Lie.Ad`
({name}`TauCeti.PrincipalBundle.IsAdTensorialForm`, from
{module}`TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm`): the horizontal
$`\mathfrak{g}`-valued one-forms $`\eta` on the total space with
$`R_g^* \eta = \operatorname{Ad}(g^{-1}) \circ \eta`. When $`G` is commutative, these are identified
with the one-forms on $`B`.

*The affine action.* Two connection forms take the same value $`\xi` on $`\xi^\sharp` and are
equivariant in the same way, so their difference is tensorial
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_sub`). Conversely, adding a
tensorial one-form to a connection form changes neither its values on fundamental vectors nor its
equivariance, so $`A + \eta` is a connection form
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.add_isAdTensorialForm`). Hence, once one
connection form $`A` is fixed, a one-form $`A'` is a connection form exactly when $`A' - A` is
tensorial
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.isConnectionForm_iff_isAdTensorialForm_sub`).
The sum of two connection forms is not a connection form: it takes the value $`2 \xi` on
$`\xi^\sharp`.

*Curvature.* The curvature $`F_A = dA + \tfrac{1}{2} [A \wedge A]` of a connection form is a
tensorial two-form of type {name}`TauCeti.Lie.Ad`
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCurvature`), which
restates the horizontality and equivariance of $`F_A` proved in
{module}`TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature`.

*Commutative structure groups.* When $`G` is commutative, tensorial forms are basic for the bundle
projection $`\pi` ({name}`TauCeti.PrincipalBundle.IsAdTensorialForm.isBasic`), and the pullback
$`\pi^* a` of every $`\mathfrak{g}`-valued form $`a` on the base is tensorial
({name}`TauCeti.PrincipalBundle.isAdTensorialForm_mpullback_proj`). So, over a boundaryless base and
for a boundaryless group, two connection forms differ by the pullback of exactly one one-form on the
base ({forward}`TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_eq_add_mpullback_proj`), and
every such sum is a connection form
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.add_mpullback_proj`). For the circle,
$`\mathfrak{g} = i\mathbb{R}`, this is the familiar description of the connections on a Hermitian
line bundle as $`A_0 + a` for a fixed connection $`A_0` and imaginary one-forms $`a` on the base.

## Main results

* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_sub`: the difference of two
  connection forms is tensorial of type {name}`TauCeti.Lie.Ad`.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.add_isAdTensorialForm`: a connection form plus
  a tensorial one-form is a connection form.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.isConnectionForm_iff_isAdTensorialForm_sub`:
  the connection forms are the translates of a fixed one by the tensorial one-forms.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.add_mpullback_proj_of_forall_adjoint`: a
  connection form plus the pullback of a one-form on the base with {name}`TauCeti.Lie.Ad`-invariant
  values is a connection form.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCurvature`: the
  curvature of a connection form is tensorial of type {name}`TauCeti.Lie.Ad`.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_eq_add_mpullback_proj`: for a
  commutative structure group, two connection forms differ by the pullback of a unique one-form on
  the base.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, §2 (the difference of two connections).
* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer, 1993,
  §11.1 and Lemma 11.3 (the affine space of principal connections).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### Connection forms as an affine space -/

namespace IsConnectionForm

variable {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- *The difference of two connection forms is tensorial of type {name}`TauCeti.Lie.Ad`*: it
vanishes on vertical vectors, as both forms take the value $`\xi` on $`\xi^\sharp`, and it is
equivariant. -/
theorem isAdTensorialForm_sub (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    IsAdTensorialForm (A - A') := by
  refine isAdTensorialForm_one_iff.2 ⟨hA.sub_apply_rightFundamentalVectorField_eq_zero hA',
    fun g x v ↦ ?_⟩
  simp only [Submodule.coe_sub, Pi.sub_apply, sub_apply,
    hA.apply_mfderiv_op_smul, hA'.apply_mfderiv_op_smul]
  -- The adjoint action is read as a linear map of the model space.
  exact (map_sub (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG) _ _).symm

/-- *Translating a connection form by a tensorial one-form.* If {lean}`A` is a connection form and
{lean}`η` is tensorial of type {name}`TauCeti.Lie.Ad`, then $`A + \eta` is a connection form. -/
theorem add_isAdTensorialForm (hA : IsConnectionForm A) (hη : IsAdTensorialForm η) :
    IsConnectionForm (A + η) where
  apply_rightFundamentalVectorField x ξ := by
    simp only [Submodule.coe_add, Pi.add_apply, add_apply,
      hA.apply_rightFundamentalVectorField, (isAdTensorialForm_one_iff.1 hη).1]
    -- The value `ξ` is read in the model space.
    exact add_zero (ξ : EG)
  apply_mfderiv_op_smul g x v := by
    simp only [Submodule.coe_add, Pi.add_apply, add_apply,
      hA.apply_mfderiv_op_smul, (isAdTensorialForm_one_iff.1 hη).2]
    -- The adjoint action is read as a linear map of the model space.
    exact (map_add (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG) _ _).symm

/-- *The connection forms form an affine space over the tensorial one-forms.* Given a connection
form {lean}`A`, a one-form {lean}`A'` is a connection form exactly when $`A' - A` is tensorial of
type {name}`TauCeti.Lie.Ad`. -/
theorem isConnectionForm_iff_isAdTensorialForm_sub (hA : IsConnectionForm A) :
    IsConnectionForm A' ↔ IsAdTensorialForm (A' - A) :=
  ⟨fun hA' ↦ hA'.isAdTensorialForm_sub hA,
    fun h ↦ add_sub_cancel A A' ▸ hA.add_isAdTensorialForm h⟩

/-- *Translating a connection form by a central form on the base.* If {lean}`A` is a connection form
and {lean}`a` is a $`\mathfrak{g}`-valued one-form on the base whose values are fixed by the adjoint
action, such as a form with values in the Lie algebra of a central subgroup, then $`A + \pi^* a` is
a connection form. -/
theorem add_mpullback_proj_of_forall_adjoint [PrincipalBundle G P] (hA : IsConnectionForm A)
    (a : SmoothForm IB B EG 1)
    (ha : ∀ (g : G) (x : B) (v : Fin 1 → TangentSpace IB x),
      Lie.adjointContinuousLinearMap (I := IG) g (a.val x v) = a.val x v) :
    IsConnectionForm
      (A + SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a) :=
  hA.add_isAdTensorialForm (isAdTensorialForm_mpullback_proj_of_forall_adjoint a ha)

/-- *The curvature of a connection form is tensorial of type {name}`TauCeti.Lie.Ad`*: it is
horizontal and equivariant. -/
theorem isAdTensorialForm_gaugeCurvature [PrincipalBundle G P] [IB.Boundaryless]
    [IG.Boundaryless] [FiniteDimensional ℝ EG] {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A) :
    IsAdTensorialForm (gaugeCurvature β A) :=
  have := FiniteDimensional.completeSpace ℝ EG
  .of_mpullback_op_smul
    (fun x v i ξ ↦ hA.gaugeCurvature_apply_eq_zero_of_mfderiv_proj_eq_zero hβ _ (j := i) <| by
      rw [update_self]
      exact mfderiv_proj_rightFundamentalVectorField x ξ)
    (hA.mpullback_op_smul_gaugeCurvature hβ)

end IsConnectionForm

/-! ### Commutative structure groups -/

section Commutative

variable [PrincipalBundle G P] [IsMulCommutative G]

namespace IsConnectionForm

variable {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- For a commutative structure group, a connection form plus the pullback of a
$`\mathfrak{g}`-valued one-form on the base is a connection form. -/
theorem add_mpullback_proj (hA : IsConnectionForm A) (a : SmoothForm IB B EG 1) :
    IsConnectionForm
      (A + SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a) :=
  hA.add_isAdTensorialForm (isAdTensorialForm_mpullback_proj a)

/-- *Connection forms for a commutative structure group.* Over a boundaryless base and for a
boundaryless commutative group, two connection forms {lean}`A` and {lean}`A'` differ by the pullback
of exactly one $`\mathfrak{g}`-valued one-form $`a` on the base: $`A' = A + \pi^* a`. -/
theorem existsUnique_eq_add_mpullback_proj [IB.Boundaryless] [IG.Boundaryless]
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    ∃! a : SmoothForm IB B EG 1,
      A' = A +
        SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a := by
  have hsub := ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG
  have hsurj := ManifoldTotalSpace.proj_surjective G P
  obtain ⟨a, ha⟩ := (hsub.exists_smoothForm_mpullback_eq_iff hsurj).2
    (hA'.isAdTensorialForm_sub hA).isBasic
  refine ⟨a, (add_sub_cancel A A').symm.trans (congrArg (A + ·) ha.symm), fun a' ha' ↦ ?_⟩
  refine SmoothForm.mpullback_injective_of_surjective hsub.contMDiff hsurj
    (hsub.surjective_mfderiv (by simp)) (Eq.trans ?_ ha.symm)
  rw [ha', add_sub_cancel_left]

end IsConnectionForm

end Commutative

end TauCeti.PrincipalBundle
