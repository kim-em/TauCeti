/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Topology.Algebra.MulAction.LeftToRight
import scripts.DocRoles

set_option doc.verso true

/-!
# Manifold structure and smooth actions on left-to-right group action conversions

When $`M` is a charted space (or a $`C^n` manifold), the type copy
{forward_lean}`TauCeti.LeftToRightAction G M` inherits the charted-space and $`C^n` manifold
structures of $`M` and is canonically $`C^n` diffeomorphic to $`M` via
{forward}`TauCeti.LeftToRightAction.diffeomorph`.

When a group $`G` acts on $`M` by $`C^n` maps ({name}`ContMDiffConstSMul`), the converted right
action $`\operatorname{op}(g) \cdot y = g^{-1} \cdot y` on
{forward_lean (ns := TauCeti.LeftToRightAction)}`LeftToRightAction G M` is also pointwise $`C^n`.
When $`G` is a $`C^n` Lie group acting jointly $`C^n`-smoothly on $`M` ({name}`ContMDiffSMul`), the
converted right action $`(y, g) \mapsto \operatorname{op}(g) \cdot y` and its orbit maps
$`g \mapsto \operatorname{op}(g) \cdot y` are $`C^n`.

## Main definitions

* {forward}`TauCeti.LeftToRightAction.diffeomorph` applied to $`I'`, $`n`, $`G` and $`M`: the
  canonical $`C^n` diffeomorphism from $`M` to
  {forward_lean (ns := TauCeti.LeftToRightAction)}`LeftToRightAction G M`, with model $`I'` on both
  sides.

## Main results

* {forward}`TauCeti.LeftToRightAction.instChartedSpace`,
  {forward}`TauCeti.LeftToRightAction.instIsManifold`:
  {forward_lean (ns := TauCeti.LeftToRightAction)}`LeftToRightAction G M` inherits the charted-space
  and $`C^n` manifold structures of $`M`.
* {forward}`TauCeti.LeftToRightAction.inverse_mfderiv_equiv`: the inverse of
  $`\operatorname{mfderiv}(I', I', \operatorname{equiv}(G, M), x)` is
  $`\operatorname{mfderiv}(I', I', \operatorname{equiv}(G, M)^{-1}, \operatorname{equiv}(G, M, x))`.
* {forward}`TauCeti.LeftToRightAction.mfderiv_equiv_apply`,
  {forward}`TauCeti.LeftToRightAction.mfderiv_equiv_symm_apply`: both differentials are the
  identity.
* {forward}`TauCeti.LeftToRightAction.mvfderiv_comp_equiv_symm`: composing a vector-valued function
  with {forward_lean (ns := TauCeti.LeftToRightAction)}`(equiv G M).symm` does not change its
  derivative.
* {forward}`TauCeti.LeftToRightAction.instContMDiffConstSMul`: converting a pointwise $`C^n` left
  action yields a pointwise $`C^n` right action on
  {forward_lean (ns := TauCeti.LeftToRightAction)}`LeftToRightAction G M`.
* {forward}`TauCeti.LeftToRightAction.contMDiff_op_smul`,
  {forward}`TauCeti.LeftToRightAction.contMDiff_orbit`: converting a jointly $`C^n` left action of a
  $`C^n` Lie group yields a jointly $`C^n` right action and $`C^n` orbit maps on
  {forward_lean (ns := TauCeti.LeftToRightAction)}`LeftToRightAction G M`.

## Implementation notes

We do not register a $`\operatorname{ChartedSpace}(H, G^{mop})` instance on $`G^{mop}` (which would
conflict with the instance {name}`chartedSpaceSelf` of
$`\operatorname{ChartedSpace}(E^{mop}, E^{mop})` on normed opposite algebras), so joint
smoothness of the converted right action is stated directly on
$`p \mapsto \operatorname{op}(p_2) \cdot p_1` for
$`p \in \operatorname{LeftToRightAction}(G, M) \times G` rather than via {name}`ContMDiffSMul` on
$`G^{mop}`. Pointwise smoothness uses {name}`ContMDiffConstSMul`, which requires no manifold
structure on $`G^{mop}`.

## References

* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer, 1993,
  §10.2 and §10.6 (conversion between left and right principal actions via inversion).
-/

public section

open MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.LeftToRightAction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [chartsM : ChartedSpace H' M]

/-- {lean}`LeftToRightAction G M` inherits the charted-space structure of {lean}`M`. -/
instance instChartedSpace : ChartedSpace H' (LeftToRightAction G M) := chartsM

/-- {lean}`LeftToRightAction G M` inherits the $`C^n` manifold structure of {lean}`M`. -/
instance instIsManifold {n : ℕ∞ω} [IsManifold I' n M] :
    IsManifold I' n (LeftToRightAction G M) := ‹_›

variable (I') in
/-- The canonical $`C^n` diffeomorphism between {lean}`M` and {lean}`LeftToRightAction G M`. -/
def diffeomorph (n : ℕ∞ω) (G M : Type*) [TopologicalSpace M] [ChartedSpace H' M] :
    M ≃ₘ^n⟮I', I'⟯ LeftToRightAction G M where
  toEquiv := equiv G M
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

@[simp]
theorem diffeomorph_toEquiv (n : ℕ∞ω) :
    (diffeomorph I' n G M).toEquiv = equiv G M :=
  (rfl)

@[simp]
theorem coe_diffeomorph (n : ℕ∞ω) :
    ⇑(diffeomorph I' n G M) = equiv G M :=
  (rfl)

@[simp]
theorem coe_diffeomorph_symm (n : ℕ∞ω) :
    ⇑(diffeomorph I' n G M).symm = (equiv G M).symm :=
  (rfl)

/-- {lean}`equiv G M` is $`C^n` for every {lean}`n`. -/
theorem contMDiff_equiv {n : ℕ∞ω} :
    ContMDiff I' I' n (equiv G M) :=
  (diffeomorph I' n G M).contMDiff

/-- {lean}`(equiv G M).symm` is $`C^n` for every {lean}`n`. -/
theorem contMDiff_equiv_symm {n : ℕ∞ω} :
    ContMDiff I' I' n (equiv G M).symm :=
  (diffeomorph I' n G M).symm.contMDiff

/-- The inverse of {lean}`mfderiv I' I' (equiv G M) x` is
{lean}`mfderiv I' I' (equiv G M).symm (equiv G M x)`. -/
@[simp]
theorem inverse_mfderiv_equiv (x : M) :
    (mfderiv I' I' (equiv G M) x).inverse =
      mfderiv I' I' (equiv G M).symm (equiv G M x) := by
  have h1 : mfderiv I' I' ((equiv G M).symm ∘ equiv G M) x = ContinuousLinearMap.id 𝕜 _ := by
    rw [Equiv.symm_comp_self, mfderiv_id]
  rw [mfderiv_comp x ((contMDiff_equiv_symm (n := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_equiv (n := 1)).mdifferentiableAt one_ne_zero)] at h1
  have h2 : mfderiv I' I' (equiv G M ∘ (equiv G M).symm) (equiv G M x) =
      ContinuousLinearMap.id 𝕜 _ := by
    rw [Equiv.self_comp_symm, mfderiv_id]
  rw [mfderiv_comp (equiv G M x) ((contMDiff_equiv (n := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_equiv_symm (n := 1)).mdifferentiableAt one_ne_zero),
    Equiv.symm_apply_apply] at h2
  exact ContinuousLinearMap.inverse_eq h2 h1

/-- The differential of {lean}`equiv G M` is the identity, since {lean}`LeftToRightAction G M`
carries the charts of {lean}`M`. -/
@[simp]
theorem mfderiv_equiv_apply (x : M) (v : TangentSpace I' x) :
    mfderiv I' I' (equiv G M) x v = v :=
  -- `equiv G M` is the identity map, and both sides carry the charts of `M`.
  DFunLike.congr_fun (hasMFDerivAt_id (I := I') x).mfderiv v

/-- The differential of {lean}`(equiv G M).symm` is the identity, since
{lean}`LeftToRightAction G M` carries the charts of {lean}`M`. -/
theorem mfderiv_equiv_symm_apply (y : LeftToRightAction G M) (v : TangentSpace I' y) :
    mfderiv I' I' (equiv G M).symm y v = v :=
  -- `(equiv G M).symm` is the identity map, and both sides carry the charts of `M`.
  DFunLike.congr_fun (hasMFDerivAt_id (I := I') ((equiv G M).symm y)).mfderiv v

/-- Composing with {lean}`(equiv G M).symm` does not change the derivative of a vector-valued
function: the derivative of {lean}`f ∘ (equiv G M).symm` at {lean}`y` is that of {lean}`f` at
{lean}`(equiv G M).symm y`. No differentiability is needed. -/
theorem mvfderiv_comp_equiv_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : M → F)
    (y : LeftToRightAction G M) :
    mvfderiv I' (fun y' ↦ f ((equiv G M).symm y')) y = mvfderiv I' f ((equiv G M).symm y) :=
  -- `(equiv G M).symm` is the identity map, and both sides carry the charts of `M`.
  (rfl)

variable [Group G]

/-- If {lean}`G` acts on {lean}`M` by $`C^n` maps ({name}`ContMDiffConstSMul`), then $`G^{mop}` acts
on {lean}`LeftToRightAction G M` by $`C^n` maps via $`op g \cdot p = g^{-1} \cdot p`. -/
instance instContMDiffConstSMul {n : ℕ∞ω} [MulAction G M] [ContMDiffConstSMul I' n G M] :
    ContMDiffConstSMul I' n Gᵐᵒᵖ (LeftToRightAction G M) where
  contMDiff_const_smul γ := by
    have hfun : (fun y : LeftToRightAction G M => γ • y) =
        fun y : LeftToRightAction G M => equiv G M ((unop γ)⁻¹ • (equiv G M).symm y) := by
      funext y
      obtain ⟨x, rfl⟩ := (equiv G M).surjective y
      conv_lhs => rw [← op_unop γ]
      rw [op_smul_equiv, Equiv.symm_apply_apply]
    rw [hfun]
    exact contMDiff_equiv.comp ((contMDiff_const_smul (unop γ)⁻¹).comp contMDiff_equiv_symm)

section LieGroup

variable [TopologicalSpace G] [ChartedSpace H G]

/-- Converting a jointly $`C^n` left action of a $`C^n` Lie group {lean}`G` on {lean}`M` produces a
jointly $`C^n` right action $`(p, g) \mapsto op g \cdot p = g^{-1} \cdot p` on
{lean}`LeftToRightAction G M`. -/
theorem contMDiff_op_smul {n : ℕ∞ω} [LieGroup I n G] [MulAction G M]
    [ContMDiffSMul I I' n G M] :
    ContMDiff (I'.prod I) I' n (fun p : LeftToRightAction G M × G => op p.2 • p.1) := by
  have hfun : (fun p : LeftToRightAction G M × G => op p.2 • p.1) =
      fun p : LeftToRightAction G M × G =>
        equiv G M (p.2⁻¹ • (equiv G M).symm p.1) := by
    funext ⟨y, g⟩
    obtain ⟨x, rfl⟩ := (equiv G M).surjective y
    simp
  rw [hfun]
  exact contMDiff_equiv.comp
    (contMDiff_snd.inv.smul (contMDiff_equiv_symm.comp contMDiff_fst))

/-- Each right orbit map $`g \mapsto op g \cdot y` on {lean}`LeftToRightAction G M` is $`C^n` when
{lean}`G` is a $`C^n` Lie group acting $`C^n`-smoothly on {lean}`M`. -/
theorem contMDiff_orbit {n : ℕ∞ω} [LieGroup I n G] [MulAction G M]
    [ContMDiffSMul I I' n G M] (y : LeftToRightAction G M) :
    ContMDiff I I' n (fun g : G => op g • y) :=
  contMDiff_op_smul.comp (contMDiff_const.prodMk contMDiff_id)

end LieGroup

end TauCeti.LeftToRightAction
