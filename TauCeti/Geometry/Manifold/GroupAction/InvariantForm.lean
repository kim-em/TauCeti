/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.LinearAlgebra.Multilinear.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Forms invariant under a Lie group action

Let a Lie group $`G` act smoothly on the left on a finite-dimensional Hausdorff manifold $`M`
without boundary. The fundamental vector field $`\xi_M` of an element $`\xi` of the Lie algebra of
$`G` is complete, and its flow is the action of the one-parameter subgroup $`t \mapsto \exp(t \xi)`
({forward}`TauCeti.globalFlow_fundamentalVectorField`). Consequently, a differential form $`\alpha`
on $`M` which is invariant under every element of $`G`, $`g^* \alpha = \alpha`, is annihilated by
the Lie derivative along every fundamental vector field:

$`L_{\xi_M} \alpha = 0` ({forward}`TauCeti.mlieDerivForm_fundamentalVectorField_eq_zero`).

This is the infinitesimal form of invariance. For instance, it turns an action preserving a
primitive $`\lambda` of a symplectic form $`\omega = -d\lambda` into the moment map identity
$`d(\lambda(\xi_M)) = \iota_{\xi_M} \omega`, through Cartan's formula
$`L_{\xi_M} \lambda = \iota_{\xi_M} d\lambda + d(\lambda(\xi_M))`.

An invariant form that moreover vanishes as soon as one of its arguments is an orbit direction
$`\xi_M(x)` does not see the group coordinate of a map at all. If two maps $`f_1, f_2 : P \to M` are
related by a varying group element, $`f_2 z = \gamma z \cdot f_1 z` near $`z_0`, then the
differential of $`f_2` at $`z_0` is the translate by $`\gamma z_0` of that of $`f_1`, up to orbit
directions coming from the derivative of $`\gamma`. So $`f_1` and $`f_2` pull such a form back to
the same value at $`z_0` ({forward}`TauCeti.RoughForm.mpullback_eq_of_eventually_smul_eq`); only the
invariance under $`\gamma z_0` at $`f_1 z_0` and the vanishing at $`\gamma z_0 \cdot f_1 z_0` are
used. For smooth maps and a smooth form this gives an equality of smooth forms
({forward}`TauCeti.SmoothForm.mpullback_smul_eq_mpullback`). Such forms are those that descend to
the orbit space of a free proper action
({name (scope := "TauCeti.Geometry.Manifold.GroupAction.Quotient.Form")}`TauCeti.ProperSMul.existsUnique_mpullback_quotientMk_eq`),
but neither freeness nor properness is assumed here. This is what makes the restriction of a
symplectic form to a level of a moment map compatible with the transitions between local slices of
the level, whose group elements vary from point to point.

Conversely, a form pulled back to the same form along the projection $`G \times M \to M` and along
the action map is invariant and vanishes on orbit directions. So these are exactly the forms with
equal pullbacks along the two maps
({forward}`TauCeti.SmoothForm.mpullback_snd_eq_mpullback_smul_iff`).

## Main results

* {forward}`TauCeti.isCompleteVectorField_fundamentalVectorField`: fundamental vector fields are
  complete.
* {forward}`TauCeti.globalFlow_fundamentalVectorField`: the flow of $`\xi_M` is
  $`(t, x) \mapsto \exp(t \xi) \cdot x`.
* {forward}`TauCeti.mlieDerivForm_fundamentalVectorField_eq_zero`: invariant forms have vanishing
  Lie derivative along fundamental vector fields.
* {forward}`TauCeti.mextDerivₗ_apply_fundamentalVectorField_eq_zero`: the exterior derivative of an
  invariant one-form pairing fundamental vector fields with constants vanishes on them.
* {forward}`TauCeti.SmoothForm.apply_smul_eq_apply_mfderiv_of_mpullback_inv_smul_eq`: pointwise form
  of the invariance of a one-form under a group element.
* {forward}`TauCeti.RoughForm.apply_smul_eq_zero_of_mpullback_inv_smul_eq`: a form invariant under
  the inverse of $`g` vanishes at $`g \cdot x` whenever it vanishes at $`x`.
* {forward}`TauCeti.SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq`: pointwise form of the
  invariance of a two-form under the action.
* {forward}`TauCeti.SmoothForm.eval₂_mfderiv_smul_eq_of_eval₂_mfderiv_eq`: an equivariant map
  pulling one invariant two-form back to another at a point does so along its orbit.
* {forward}`TauCeti.SmoothForm.mpullback_smul_mpullback_of_map_smul`: an equivariant smooth map
  pulls an invariant form back to an invariant form.
* {forward}`TauCeti.RoughForm.mpullback_eq_of_eventually_smul_eq`: maps related by a varying group
  element pull an invariant form vanishing on orbit directions back to the same form.
* {forward}`TauCeti.SmoothForm.mpullback_smul_eq_mpullback`: the same for smooth maps and a smooth
  form, as an equality of smooth forms.
* {forward}`TauCeti.SmoothForm.mpullback_snd_eq_mpullback_smul_iff`: a form is invariant and
  vanishes on orbit directions exactly when the projection $`G \times M \to M` and the action map
  pull it back to the same form.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Chapter 20 (infinitesimal
  generators) and Proposition 12.36 (Lie derivatives of forms along flows).
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

section Pointwise

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- *Pointwise invariance of a one-form.* If a one-form {lean}`α` is invariant under $`g^{-1}`, its
value at $`g \cdot x` on a tangent vector {lean}`w` is its value at {lean}`x` on the image of
{lean}`w` under the differential of $`y \mapsto g^{-1} \cdot y`:
$`\alpha_{g x}(w) = \alpha_x(d(g^{-1})_{g x} w)`. -/
theorem SmoothForm.apply_smul_eq_apply_mfderiv_of_mpullback_inv_smul_eq {g : G}
    {α : SmoothForm I M F 1}
    (hα : SmoothForm.mpullback (fun y : M ↦ g⁻¹ • y) (contMDiff_const_smul g⁻¹) α = α) (x : M)
    (w : TangentSpace I (g • x)) :
    α.val (g • x) ![w] = α.val x ![mfderiv I I (fun y : M ↦ g⁻¹ • y) (g • x) w] := by
  -- The differential lands in the tangent space at `g⁻¹ • g • x`, which is only definitionally
  -- that at `x`, so the base points are identified on the form itself rather than by `rw`.
  rw [← congrArg (fun φ : SmoothForm I M F 1 ↦ φ.val (g • x) ![w]) hα,
    SmoothForm.mpullback_apply_one]
  exact congrArg (fun A : E [⋀^Fin 1]→L[ℝ] F ↦ A _)
    (show α.val (g⁻¹ • g • x) = α.val x by rw [inv_smul_smul])

omit [IsManifold I 1 M] [ContMDiffConstSMul I ∞ G M] in
/-- A form invariant under the inverse of a group element {lean}`g` vanishes at $`g \cdot x`
whenever it vanishes at {lean}`x`. -/
theorem RoughForm.apply_smul_eq_zero_of_mpullback_inv_smul_eq {k : ℕ} {γ : RoughForm I M F k}
    {g : G} (hγ : mpullback I I (g⁻¹ • ·) γ = γ) {x : M} (hx : γ x = 0) : γ (g • x) = 0 := by
  rw [← hγ]
  exact mpullback_apply_eq_zero (by rwa [inv_smul_smul])

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
  [MulAction G N] [ContMDiffConstSMul I' ∞ G N]

/-- *Pulling back an invariant form along an equivariant map.* If a smooth map $`f : M \to N`
commutes with the action of {lean}`g`, it pulls a form on {lean}`N` invariant under {lean}`g` back
to a form on {lean}`M` invariant under {lean}`g`. -/
theorem SmoothForm.mpullback_smul_mpullback_of_map_smul {k : ℕ} {f : M → N}
    (hf : ContMDiff I I' ∞ f) {g : G} (hfg : ∀ x, f (g • x) = g • f x)
    {σ : SmoothForm I' N F k}
    (hσ : TauCeti.mpullback (F := F) (k := k) I' I' (g • ·) σ.val = σ.val) :
    TauCeti.mpullback (F := F) (k := k) I I (g • ·) (SmoothForm.mpullback f hf σ).val =
      (SmoothForm.mpullback f hf σ).val := by
  have hd : MDifferentiable I I' f := hf.mdifferentiable (by simp)
  have hdM := ContMDiffConstSMul.mdifferentiable_const_smul (I := I) (M := M) (n := ∞) (by simp) g
  have hdN := ContMDiffConstSMul.mdifferentiable_const_smul (I := I') (M := N) (n := ∞) (by simp) g
  rw [SmoothForm.coe_mpullback, ← TauCeti.mpullback_comp hdM hd,
    show f ∘ (g • ·) = (g • ·) ∘ f from funext hfg, TauCeti.mpullback_comp hd hdN, hσ]

end Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  [T2Space G] [BoundarylessManifold I G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]

omit [CompleteSpace E] [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]
  [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space M] in
/-- *Pointwise invariance of a two-form.* If $`(g \cdot \cdot)^* \sigma = \sigma` for every $`g`,
then {lean}`σ` is preserved by the differentials of the action:
$`\sigma_{a \cdot x}(d(a \cdot \cdot) u, d(a \cdot \cdot) v) = \sigma_x(u, v)`. -/
theorem SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {σ : SmoothForm I' M F 2}
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (a : G) (x : M) (u v : TangentSpace I' x) :
    σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v := by
  rw [← SmoothForm.eval₂_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I) a), hG a]

omit [CompleteSpace E] [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]
  [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space M] in
/-- *Equivariant maps match invariant two-forms along orbits.* Let $`f : M \to N` be
{lean}`G`-equivariant, and let {lean}`σ` on {lean}`N` and {lean}`τ` on {lean}`M` be
{lean}`G`-invariant two-forms. If {lean}`f` pulls {lean}`σ` back to {lean}`τ` at {lean}`x`, as
tensors on $`T_x M`, and is differentiable at {lean}`x`, then it does so at every point $`a \cdot x`
of the orbit. -/
theorem SmoothForm.eval₂_mfderiv_smul_eq_of_eval₂_mfderiv_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H'' N] [IsManifold J ∞ N] [MulAction G N] [ContMDiffSMul I J ∞ G N]
    {σ : SmoothForm J N F 2} {τ : SmoothForm I' M F 2}
    (hσ : ∀ g : G, SmoothForm.mpullback (fun y : N ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hτ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) τ = τ)
    {f : M → N} (hf : ∀ (g : G) x, f (g • x) = g • f x) {x : M} (a : G)
    (hfx : MDifferentiableAt I' J f x)
    (h : ∀ u v : TangentSpace I' x,
      σ.eval₂ (f x) (mfderiv I' J f x u) (mfderiv I' J f x v) = τ.eval₂ x u v)
    (u v : TangentSpace I' (a • x)) :
    σ.eval₂ (f (a • x)) (mfderiv I' J f (a • x) u) (mfderiv I' J f (a • x) v) =
      τ.eval₂ (a • x) u v := by
  -- Translate back to `x` by `a⁻¹`; `f` intertwines the two translations, hence so do their
  -- differentials.
  have hx : a⁻¹ • a • x = x := inv_smul_smul a x
  have hinv : MDifferentiableAt I' I' (a⁻¹ • ·) (a • x) :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) a⁻¹ (a • x)).mdifferentiableAt
      (by simp)
  -- `f = (a • ·) ∘ f ∘ (a⁻¹ • ·)` by equivariance, so `f` is differentiable at `a • x`.
  have hfax : MDifferentiableAt I' J f (a • x) := by
    have hcomp := ((ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) a
      (f (a⁻¹ • a • x))).mdifferentiableAt (by simp)).comp (a • x)
      (((by rwa [hx]) : MDifferentiableAt I' J f (a⁻¹ • a • x)).comp (a • x) hinv)
    convert hcomp using 1
    funext y
    simp [hf]
  have hd (w : TangentSpace I' (a • x)) :
      mfderiv I' J f (a⁻¹ • a • x) (mfderiv I' I' (a⁻¹ • ·) (a • x) w) =
        mfderiv J J (a⁻¹ • ·) (f (a • x)) (mfderiv I' J f (a • x) w) := by
    have h₁ := mfderiv_comp_apply (f := (a⁻¹ • ·)) (x := a • x) (hx ▸ hfx) hinv w
    have h₂ := mfderiv_comp_apply (g := (a⁻¹ • ·)) (x := a • x)
      ((ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) a⁻¹ (f (a • x))).mdifferentiableAt
        (by simp)) hfax w
    rw [show f ∘ (a⁻¹ • ·) = (a⁻¹ • ·) ∘ f from funext (hf a⁻¹)] at h₁
    exact h₁.symm.trans h₂
  -- The hypothesis at `x`, stated at any point equal to `x`.
  have h' (y : M) (hy : y = x) (u' v' : TangentSpace I' y) :
      σ.eval₂ (f y) (mfderiv I' J f y u') (mfderiv I' J f y v') = τ.eval₂ y u' v' := by
    subst hy
    exact h u' v'
  rw [← SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq (I := I) hσ a⁻¹, ← hd, ← hd,
    ← SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq (I := I) hτ a⁻¹ (a • x), ← hf]
  exact h' _ hx _ _

omit [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [T2Space M] in
/-- *Invariant forms vanishing on orbit directions do not see the group coordinate.* Let
$`f_1, f_2 : P \to M` satisfy $`f_2 z = \gamma z \cdot f_1 z` for $`z` near {lean}`z₀`, with
$`\gamma : P \to G` and {lean}`f₁` differentiable at {lean}`z₀`. If the form {lean}`α` on {lean}`M`
is invariant at {lean}`f₁ z₀` under {lean}`γ z₀`, and at {lean}`γ z₀ • f₁ z₀` vanishes as soon as
one of its arguments is an orbit direction, then {lean}`f₁` and {lean}`f₂` pull {lean}`α` back to
the same form at {lean}`z₀`. This holds for instance when {lean}`α` is invariant under every element
of {lean}`G` and vanishes on all orbit directions. No differentiability of {lean}`f₂` is needed: it
follows from the relation. -/
theorem RoughForm.mpullback_eq_of_eventually_smul_eq [CompleteSpace E'] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : RoughForm I' M F k}
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {J : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    {f₁ f₂ : P → M} {γ : P → G} {z₀ : P}
    (hinv : TauCeti.mpullback I' I' (fun x : M ↦ γ z₀ • x) α (f₁ z₀) = α (f₁ z₀))
    (hvert : ∀ (v : Fin k → TangentSpace I' (γ z₀ • f₁ z₀)) j,
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent (γ z₀ • f₁ z₀) →
        α (γ z₀ • f₁ z₀) v = 0)
    (hγ : MDifferentiableAt J I γ z₀)
    (hf₁ : MDifferentiableAt J I' f₁ z₀) (h : ∀ᶠ z in 𝓝 z₀, γ z • f₁ z = f₂ z) :
    TauCeti.mpullback J I' f₂ α z₀ = TauCeti.mpullback J I' f₁ α z₀ := by
  set g := γ z₀
  set y := f₁ z₀
  have hA : MDifferentiableAt (I.prod I') I' (fun p : G × M ↦ p.1 • p.2) (g, y) :=
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).mdifferentiableAt (by simp)
  -- Replace `f₂` by `z ↦ γ z • f₁ z`, which agrees with it near `z₀`.
  have h' : (fun z ↦ γ z • f₁ z) =ᶠ[𝓝 z₀] f₂ := h
  rw [← h'.mpullback_eq (I := J) (I' := I') α]
  ext v
  rw [TauCeti.mpullback_apply, TauCeti.mpullback_apply]
  -- By the chain rule, the differential of `z ↦ γ z • f₁ z` is the orbit direction
  -- `d(· • y)_g (dγ w)` plus the translate `d(g • ·)_y (df₁ w)`.
  have hd (w : TangentSpace J z₀) : mfderiv J I' (fun z ↦ γ z • f₁ z) z₀ w =
      mfderiv I I' (fun a : G ↦ a • y) g (mfderiv J I γ z₀ w) +
        mfderiv I' I' (fun x : M ↦ g • x) y (mfderiv J I' f₁ z₀ w) := by
    rw [show (fun z ↦ γ z • f₁ z) = (fun p : G × M ↦ p.1 • p.2) ∘ fun z ↦ (γ z, f₁ z) from rfl,
      mfderiv_comp_apply z₀ hA (hγ.prodMk hf₁), mfderiv_prodMk hγ hf₁,
      mfderiv_prod_eq_add_apply hA]
    -- The two sides now differ only by projections of the explicit pairs `(dγ w, df₁ w)` and
    -- `(g, y)`, as in `TauCeti.mfderiv_smul_slice_apply`.
    rfl
  -- The orbit directions do not contribute, and the translate is undone by invariance under `g`.
  calc α (g • y) (fun j ↦ mfderiv J I' (fun z ↦ γ z • f₁ z) z₀ (v j))
      = α (g • y) (fun j ↦ mfderiv I' I' (fun x : M ↦ g • x) y (mfderiv J I' f₁ z₀ (v j))) :=
        (α (g • y)).toMultilinearMap.apply_eq_of_mkQ_eq
          (fun _ ↦ (InfinitesimalAction.fundamental I G I' M).orbitTangent (g • y))
          (fun u j t ht ↦ hvert _ j (by simpa using ht)) fun j ↦ by
            refine (Submodule.Quotient.eq _).2 ?_
            rw [hd, add_sub_cancel_right, ← range_mfderiv_smul_const]
            exact LinearMap.mem_range_self _ _
    _ = TauCeti.mpullback I' I' (fun x : M ↦ g • x) α y (fun j ↦ mfderiv J I' f₁ z₀ (v j)) :=
        (TauCeti.mpullback_apply _ _ _ _).symm
    _ = α y (fun j ↦ mfderiv J I' f₁ z₀ (v j)) := by rw [hinv]

omit [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [T2Space M] in
/-- *Pullbacks along maps related by a group-valued map.* Let {lean}`α` be a smooth form on
{lean}`M` invariant under every element of {lean}`G` and vanishing as soon as one of its arguments
is an orbit direction. Then for smooth maps $`\gamma : P \to G` and $`f : P \to M`, the pullbacks of
{lean}`α` along $`q \mapsto \gamma q \cdot f q` and along {lean}`f` agree. -/
theorem SmoothForm.mpullback_smul_eq_mpullback [CompleteSpace E'] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : SmoothForm I' M F k}
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {J : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold J 1 P]
    {γ : P → G} {f : P → M} (hγ : ContMDiff J I ∞ γ) (hf : ContMDiff J I' ∞ f)
    (hinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hvert : ∀ x (v : Fin k → TangentSpace I' x) j,
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x → α.val x v = 0) :
    SmoothForm.mpullback (fun q ↦ γ q • f q)
      ((ContMDiffSMul.contMDiff_smul (I := I) (I' := I')).comp (hγ.prodMk hf)) α =
      SmoothForm.mpullback f hf α :=
  Subtype.ext <| funext fun p ↦ by
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
    exact RoughForm.mpullback_eq_of_eventually_smul_eq (I := I)
      (by rw [← SmoothForm.coe_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I) _), hinv])
      (fun v j ↦ hvert _ v j) (hγ.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun _ ↦ rfl)

omit [CompleteSpace E] [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [T2Space M] in
/-- The pullback of a form {lean}`α` on {lean}`M` along the action map $`(h, y) \mapsto h \cdot y`,
at $`(g, x)`, is the pullback of {lean}`α` along $`g \cdot \cdot` evaluated on the vectors
$`\xi_M(x) + u`, for each argument with components $`(v, u)` and $`\xi = d(L_{g^{-1}})_g v`. -/
private theorem SmoothForm.mpullback_smul_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (α : SmoothForm I' M F k) (g : G) (x : M)
    (w : Fin k → TangentSpace (I.prod I') (g, x)) :
    (SmoothForm.mpullback (fun q : G × M ↦ q.1 • q.2) ContMDiffSMul.contMDiff_smul α).val (g, x) w =
      (SmoothForm.mpullback (fun y : M ↦ g • y) (ContMDiffSMul.contMDiff_const_smul (I := I) g)
          α).val x fun i ↦
        fundamentalVectorField (I := I) (G := G) I'
            (mfderiv I I (g⁻¹ * ·) g (mfderiv (I.prod I') I Prod.fst (g, x) (w i))) x +
          mfderiv (I.prod I') I' Prod.snd (g, x) (w i) := by
  have : LieGroup I 1 G := lieGroupOne
  have : ContMDiffSMul I I' 1 G M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  rw [SmoothForm.mpullback_apply, SmoothForm.mpullback_apply]
  congr 1
  funext i
  rw [mfderiv_smul_apply, map_add, mfderiv_fst_apply, mfderiv_snd_apply]

omit [CompleteSpace E] [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [T2Space M] in
/-- If the pullbacks of {lean}`α` along the projection $`G \times M \to M` and along the action map
agree, then every $`g \in G` preserves {lean}`α`: pull both back along $`y \mapsto (g, y)`, whose
composites with the projection and the action map are the identity and $`g \cdot \cdot`. -/
private theorem SmoothForm.mpullback_smul_eq_of_mpullback_snd_eq {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : SmoothForm I' M F k}
    (h : SmoothForm.mpullback (Prod.snd : G × M → M) (contMDiff_snd (I := I) (J := I')) α =
      SmoothForm.mpullback (fun q : G × M ↦ q.1 • q.2) ContMDiffSMul.contMDiff_smul α) (g : G) :
    SmoothForm.mpullback (fun y : M ↦ g • y) (ContMDiffSMul.contMDiff_const_smul (I := I) g) α =
      α := by
  have hι : ContMDiff I' (I.prod I') ∞ fun y : M ↦ (g, y) := contMDiff_const.prodMk contMDiff_id
  have hg := congrArg (SmoothForm.mpullback _ hι) h
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback] at hg
  have hid := (SmoothForm.mpullback_congr (f := (Prod.snd : G × M → M) ∘ fun y : M ↦ (g, y))
    ((contMDiff_snd (I := I) (J := I')).comp hι) contMDiff_id (funext fun _ ↦ rfl) α).trans
      (LinearMap.congr_fun SmoothForm.mpullback_id α)
  exact hg.symm.trans hid

omit [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [T2Space M] in
/-- If the pullbacks of {lean}`α` along the projection $`G \times M \to M` and along the action map
agree, then {lean}`α` vanishes at {lean}`x` as soon as one of its arguments is an orbit direction
$`\xi_M(x)`: test both pullbacks at $`(1, x)` on $`(\xi, 0)` in that slot and $`(0, v(i))` in the
others. -/
private theorem SmoothForm.apply_eq_zero_of_mpullback_snd_eq [CompleteSpace E'] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : SmoothForm I' M F k}
    (h : SmoothForm.mpullback (Prod.snd : G × M → M) (contMDiff_snd (I := I) (J := I')) α =
      SmoothForm.mpullback (fun q : G × M ↦ q.1 • q.2) ContMDiffSMul.contMDiff_smul α)
    (x : M) (v : Fin k → TangentSpace I' x) (j : Fin k)
    (hj : v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x) : α.val x v = 0 := by
  classical
  obtain ⟨ξ, hξ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ x).1 hj
  rw [InfinitesimalAction.fundamental_apply] at hξ
  let w : Fin k → TangentSpace (I.prod I') ((1 : G), x) := fun i ↦
    if i = j then ((ξ : TangentSpace I (1 : G)), (0 : TangentSpace I' x))
    else ((0 : TangentSpace I (1 : G)), v i)
  have hw := congrArg (fun φ : SmoothForm (I.prod I') (G × M) F k ↦ φ.val (1, x) w) h
  rw [SmoothForm.mpullback_smul_apply, SmoothForm.mpullback_smul_eq_of_mpullback_snd_eq h,
    SmoothForm.mpullback_apply] at hw
  -- The components of the test vectors.
  have hfst (i : Fin k) : mfderiv (I.prod I') I Prod.fst ((1 : G), x) (w i) =
      (if i = j then ξ else 0 : TangentSpace I (1 : G)) := by
    rw [mfderiv_fst_apply]
    by_cases hi : i = j <;> simp only [w, hi, ↓reduceIte]
  have hsnd (i : Fin k) : mfderiv (I.prod I') I' Prod.snd ((1 : G), x) (w i) =
      (if i = j then 0 else v i : TangentSpace I' x) := by
    rw [mfderiv_snd_apply]
    by_cases hi : i = j <;> simp only [w, hi, ↓reduceIte]
  have h0 : fundamentalVectorField (I := I) (G := G) I' (0 : TangentSpace I (1 : G)) x = 0 := by
    simp
  -- The pullback along the action map sees the arguments `v`, the pullback along the projection
  -- sees `0` in the slot `j`.
  have hv : (fun i ↦ fundamentalVectorField (I := I) (G := G) I'
        (mfderiv I I (fun g' : G ↦ (1 : G)⁻¹ * g') 1
          (mfderiv (I.prod I') I Prod.fst ((1 : G), x) (w i))) x +
      mfderiv (I.prod I') I' Prod.snd ((1 : G), x) (w i)) = v := by
    funext i
    rw [hfst, hsnd]
    split_ifs with hi
    · subst hi
      rw [mfderiv_one_inv_mul_apply, add_zero, hξ]
    · rw [mfderiv_one_inv_mul_apply, h0, zero_add]
  have hzero : mfderiv (I.prod I') I' Prod.snd ((1 : G), x) (w j) = 0 := by
    rw [hsnd]
    simp
  exact (congrArg (α.val x) hv).symm.trans (hw.symm.trans ((α.val x).map_coord_zero j hzero))

omit [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [T2Space M] in
/-- *Basic forms by pullbacks to $`G \times M`.* The pullbacks of a form {lean}`α` on {lean}`M`
along the projection $`(g, x) \mapsto x` and along the action map $`(g, x) \mapsto g \cdot x` agree
exactly when {lean}`α` is invariant under every element of {lean}`G` and vanishes at each point $`x`
as soon as one of its arguments lies in the orbit tangent space at $`x`. The converse direction is
{name}`TauCeti.SmoothForm.mpullback_smul_eq_mpullback`. -/
theorem SmoothForm.mpullback_snd_eq_mpullback_smul_iff [CompleteSpace E'] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : SmoothForm I' M F k} :
    SmoothForm.mpullback (Prod.snd : G × M → M) (contMDiff_snd (I := I) (J := I')) α =
        SmoothForm.mpullback (fun q : G × M ↦ q.1 • q.2) ContMDiffSMul.contMDiff_smul α ↔
      (∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
          (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α) ∧
        ∀ (x : M) (v : Fin k → TangentSpace I' x) (j : Fin k),
          v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x → α.val x v = 0 :=
  ⟨fun h ↦ ⟨SmoothForm.mpullback_smul_eq_of_mpullback_snd_eq h,
      SmoothForm.apply_eq_zero_of_mpullback_snd_eq h⟩,
    fun ⟨hG, hξ⟩ ↦ (SmoothForm.mpullback_smul_eq_mpullback contMDiff_fst contMDiff_snd hG hξ).symm⟩

omit [CompleteSpace E] [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [T2Space M] in
/-- The fundamental vector field of a smooth action is a $`C^2` section of the tangent bundle. -/
private theorem contMDiff_two_fundamentalVectorField (ξ : GroupLieAlgebra I G) :
    ContMDiff I' I'.tangent 2
      (fun x ↦ (⟨x, fundamentalVectorField I' ξ x⟩ : TangentBundle I' M)) :=
  contMDiff_fundamentalVectorField (m := 2) (n := ∞) (by simp) ξ

omit [FiniteDimensional ℝ E'] in
/-- *Fundamental vector fields are complete*: the integral curve of $`\xi_M` through $`x` is
$`t \mapsto \exp(t \xi) \cdot x`, defined for all times. -/
theorem isCompleteVectorField_fundamentalVectorField (ξ : GroupLieAlgebra I G) :
    IsCompleteVectorField (fundamentalVectorField I' (M := M) ξ) :=
  (isCompleteVectorField_iff_exists_isMIntegralCurve
    ((contMDiff_two_fundamentalVectorField ξ).of_le one_le_two)).2 fun x ↦
      ⟨_, by simp, isMIntegralCurve_mulInvariantExp_smul_smul ξ x⟩

omit [FiniteDimensional ℝ E'] in
/-- *The flow of a fundamental vector field* is the action of the one-parameter subgroup
generated by {lean}`ξ`: $`\psi_t(x) = \exp(t \xi) \cdot x`. -/
theorem globalFlow_fundamentalVectorField [FiniteDimensional ℝ E'] (ξ : GroupLieAlgebra I G)
    (hv : ContMDiff I' I'.tangent 1
      (fun x ↦ (⟨x, fundamentalVectorField I' ξ x⟩ : TangentBundle I' M)))
    (hc : IsCompleteVectorField (fundamentalVectorField I' (M := M) ξ)) (t : ℝ) (x : M) :
    globalFlow (fundamentalVectorField I' ξ) hv hc t x = mulInvariantExp (t • ξ) • x := by
  simpa using globalFlow_eq_of_isMIntegralCurve hv hc
    (isMIntegralCurve_mulInvariantExp_smul_smul ξ x) t

/-- *Invariant forms are infinitesimally invariant.* If a smooth form {lean}`α` is invariant under
the action of every element of {lean}`G`, then its Lie derivative along every fundamental vector
field vanishes: $`L_{\xi_M} \alpha = 0`. -/
theorem mlieDerivForm_fundamentalVectorField_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {α : SmoothForm I' M F k}
    (hα : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (ξ : GroupLieAlgebra I G) :
    mlieDerivForm (fundamentalVectorField I' ξ) α.val = 0 := by
  funext x
  have hZ := contMDiff_two_fundamentalVectorField (I' := I') (M := M) ξ
  have hc := isCompleteVectorField_fundamentalVectorField (I' := I') (M := M) ξ
  -- Along the flow `ψ_t = exp(t ξ) • ·` the pulled-back form is constant, equal to `α`.
  have hconst : (fun s ↦ mpullback I' I' (globalFlow _ (hZ.of_le one_le_two) hc s) α.val x) =
      fun _ ↦ α.val x := by
    funext s
    have hψ : globalFlow _ (hZ.of_le one_le_two) hc s = fun y : M ↦ mulInvariantExp (s • ξ) • y :=
      funext (globalFlow_fundamentalVectorField ξ _ hc s)
    rw [hψ, ← SmoothForm.coe_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') _),
      hα]
  have h := hasDerivAt_mpullback_globalFlow_zero hc (hZ.of_le one_le_two) x (α.mdifferentiable x)
  rw [hconst] at h
  exact h.unique (hasDerivAt_const 0 _)

/-- *Horizontality of the exterior derivative.* If a one-form {lean}`α` is invariant under the
action of every element of {lean}`G` and pairs every fundamental vector field with a constant
$`c(\xi)`, its exterior derivative vanishes on every fundamental vector field:
$`d\alpha(\xi_M, v) = 0`. -/
theorem mextDerivₗ_apply_fundamentalVectorField_eq_zero {α : SmoothForm I' M ℝ 1}
    {c : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ) (ξ : GroupLieAlgebra I G) (x : M)
    (v : TangentSpace I' x) :
    (mextDerivₗ I' 1 α).val x ![fundamentalVectorField I' ξ x, v] = 0 := by
  have hX : MDifferentiableAt I' I'.tangent
      (fun y ↦ (⟨y, fundamentalVectorField I' ξ y⟩ : TangentBundle I' M)) x :=
    ((contMDiff_two_fundamentalVectorField ξ).mdifferentiable two_ne_zero) x
  -- Cartan's formula: `0 = L_{ξ_M} α = ι_{ξ_M} dα + d(α(ξ_M))`, with `α(ξ_M) = c(ξ)` constant.
  have h := mlieDerivForm_apply_eq_mextDeriv_add (f := fun _ ↦ c ξ) (fun y ↦ hα y ξ)
    (α.mdifferentiableAt x) hX v
  rw [mlieDerivForm_fundamentalVectorField_eq_zero hinv ξ, mvfderiv_const] at h
  rw [mextDerivₗ_apply]
  simpa [eq_comm] using h

end TauCeti
