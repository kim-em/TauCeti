/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.WithAbs
public import TauCeti.Analysis.Normed.Ring.WithAbs
import scripts.DocRoles

set_option doc.verso true

/-!
# Completion maps along extensions and isomorphisms of absolute values

The image of a field $`K` in its completion {name}`AbsoluteValue.Completion` of $`v` at a real
absolute value $`v` is dense ({forward}`AbsoluteValue.Completion.denseRange_algebraMap`), and the
norm restricts to $`v` on it ({forward}`AbsoluteValue.Completion.norm_algebraMap`). So a ring
homomorphism $`\psi` from $`K` to $`L` into a complete normed field with $`\|\psi x\| = v x` extends
uniquely to a continuous ring homomorphism {forward}`AbsoluteValue.Completion.lift` from
{name}`AbsoluteValue.Completion` of $`v` to $`L`, which is an isometry.

If $`w` is an absolute value on $`L` lying over an absolute value $`v` on $`K`, the completion map
{name}`AbsoluteValue.Completion.map` of $`v` and $`w`, a ring homomorphism from
{name}`AbsoluteValue.Completion` of $`v` to that of $`w` is an isometry, so it preserves the norm
({forward}`AbsoluteValue.Completion.norm_map`).

In addition, a field isomorphism $`\sigma \colon K \simeq_{+*} L` carrying a real absolute value
$`v` on $`K` to a real absolute value $`w` on $`L` ($`w(\sigma(x)) = v(x)`) is an isometry from
{name}`WithAbs` $`v` to {name}`WithAbs` $`w`, so it extends by continuity to an isometric ring
isomorphism of completions {forward}`AbsoluteValue.Completion.congr` from
{name}`AbsoluteValue.Completion` of $`v` to that of $`w`.
This is the real-valued counterpart of
{name (scope := "TauCeti.Topology.Algebra.Valued.WithVal")}`Valuation.Completion.congr`, and
supplies both the action of field automorphisms on archimedean completions and the transport of
archimedean completions along field isomorphisms across universes.

## Main definitions

* {forward}`AbsoluteValue.Completion.lift`: the isometric extension to
  $`\operatorname{Completion}(v)` of a ring homomorphism $`\psi` from $`K` to $`L` into a complete
  normed field with $`\|\psi x\| = v x`.
* {forward}`AbsoluteValue.Completion.normedAlgebraOfLiesOver`: the normed
  {name}`AbsoluteValue.Completion` of $`v`-algebra structure on {name}`AbsoluteValue.Completion` of
  $`w` when $`w` lies over $`v`.
* {forward}`AbsoluteValue.Completion.congr`: the ring isomorphism from
  {name}`AbsoluteValue.Completion` of $`v` to that of $`w` extending
  $`\sigma \colon K \simeq_{+*} L` when $`\forall x,\ w(\sigma(x)) = v(x)`.
* {forward}`AbsoluteValue.Completion.isometryEquivCongr`: the same map bundled as an isometric
  equivalence from {name}`AbsoluteValue.Completion` of $`v` to that of $`w`.

## Main results

* {forward}`AbsoluteValue.Completion.lift_algebraMap`,
  {forward}`AbsoluteValue.Completion.isometry_lift`, {forward}`AbsoluteValue.Completion.norm_lift`,
  {forward}`AbsoluteValue.Completion.eq_lift`: {forward}`AbsoluteValue.Completion.lift` extends
  $`\psi`, is an isometry, and is the only continuous ring homomorphism extending $`\psi`.
* {forward}`AbsoluteValue.Completion.norm_map`: {name}`AbsoluteValue.Completion.map` preserves the
  norm.
* {forward}`AbsoluteValue.Completion.congr_coe`,
  {forward}`AbsoluteValue.Completion.congr_algebraMap`: {forward}`AbsoluteValue.Completion.congr`
  extends $`\sigma` on {name}`WithAbs` $`v` and on $`K`.
* {forward}`AbsoluteValue.Completion.isometry_congr`,
  {forward}`AbsoluteValue.Completion.norm_congr`,
  {forward}`AbsoluteValue.Completion.continuous_congr`,
  {forward}`AbsoluteValue.Completion.continuous_congr_symm`: {name}`congr` is an isometry, preserves
  the norm, and is continuous in both directions.
* {forward}`AbsoluteValue.Completion.eq_congr_of_continuous`: {name}`congr` is the unique continuous
  map from {name}`AbsoluteValue.Completion` of $`v` to that of $`w` extending $`\sigma`.
* {forward}`AbsoluteValue.Completion.congr_refl`, {forward}`AbsoluteValue.Completion.congr_trans`,
  {forward}`AbsoluteValue.Completion.congr_trans_apply`,
  {forward}`AbsoluteValue.Completion.congr_symm`,
  {forward}`AbsoluteValue.Completion.isometryEquivCongr_refl`,
  {forward}`AbsoluteValue.Completion.isometryEquivCongr_trans`,
  {forward}`AbsoluteValue.Completion.isometryEquivCongr_symm`: functoriality.
-/

public section

namespace AbsoluteValue.Completion

section Lift

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ)

/-- The canonical map {lean}`K → v.Completion` sends {lean}`WithAbs.ofAbs w` to the image of
{lean}`w`. -/
theorem algebraMap_ofAbs (w : WithAbs v) :
    algebraMap K v.Completion w.ofAbs = (w : v.Completion) := by
  rw [algebraMap_def, WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply,
    WithAbs.toAbs_ofAbs]

/-- The norm of the image of $`x : K` in {lean}`v.Completion` is {lean}`v x`. -/
@[simp]
theorem norm_algebraMap (x : K) : ‖algebraMap K v.Completion x‖ = v x := by
  rw [← WithAbs.ofAbs_toAbs v x, algebraMap_ofAbs, norm_coe, WithAbs.ofAbs_toAbs]

/-- The image of {lean}`K` is dense in {lean}`v.Completion`. -/
theorem denseRange_algebraMap : DenseRange (algebraMap K v.Completion) :=
  Dense.mono (by rintro _ ⟨w, rfl⟩; exact ⟨_, algebraMap_ofAbs v w⟩) (denseRange_coe v)

variable {v} {L : Type*} [NormedField L] (ψ : K →+* L) (hψ : ∀ x, ‖ψ x‖ = v x)

include hψ in
private theorem isometry_comp_equiv : Isometry (ψ.comp (WithAbs.equiv v).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ fun w ↦ by
    rw [RingHom.comp_apply, RingEquiv.coe_toRingHom,
      WithAbs.equiv_apply, hψ, WithAbs.norm_eq_apply_ofAbs]

variable [CompleteSpace L]

/-- A ring homomorphism {lean}`ψ : K →+* L` into a complete normed field with $`\|\psi x\| = v x`
extends to a ring homomorphism {lean}`v.Completion →+* L`
({forward}`AbsoluteValue.Completion.lift_algebraMap`). The extension is isometric
({forward}`AbsoluteValue.Completion.isometry_lift`), and it is the only continuous ring homomorphism
extending {lean}`ψ` ({forward}`AbsoluteValue.Completion.eq_lift`). -/
noncomputable def lift : v.Completion →+* L :=
  (UniformSpace.Completion.extensionHom (ψ.comp (WithAbs.equiv v).toRingHom)
    (isometry_comp_equiv ψ hψ).continuous).comp toCompletion

@[simp]
theorem lift_coe (w : WithAbs v) : lift ψ hψ w = ψ w.ofAbs := by
  rw [lift, RingHom.comp_apply, toCompletion_coe, UniformSpace.Completion.extensionHom_coe,
    RingHom.comp_apply, RingEquiv.coe_toRingHom, WithAbs.equiv_apply]

@[simp]
theorem lift_algebraMap (x : K) : lift ψ hψ (algebraMap K v.Completion x) = ψ x := by
  rw [← WithAbs.ofAbs_toAbs v x, algebraMap_ofAbs, lift_coe]

theorem isometry_lift : Isometry (lift ψ hψ) :=
  (isometry_comp_equiv ψ hψ).completion_extension.comp (isometry_toCompletion v)

@[simp]
theorem norm_lift (x : v.Completion) : ‖lift ψ hψ x‖ = ‖x‖ :=
  (isometry_lift ψ hψ).norm_map_of_map_zero (map_zero _) x

/-- A continuous ring homomorphism {lean}`v.Completion →+* L` extending {lean}`ψ` is
{lean}`AbsoluteValue.Completion.lift ψ hψ`. -/
theorem eq_lift {g : v.Completion →+* L} (hg : Continuous g)
    (h : ∀ x, g (algebraMap K v.Completion x) = ψ x) : g = lift ψ hψ :=
  RingHom.ext <| congrFun <| (denseRange_algebraMap v).equalizer hg (isometry_lift ψ hψ).continuous
    (funext fun x ↦ by simp [h])

end Lift

/-- For a commutative ring {lean}`R` and an {lean}`R`-algebra {lean}`L`, the algebra structures of
the completion {lean}`w.Completion` over {lean}`R` and over {lean}`L` form a scalar tower. -/
instance {R L : Type*} [CommRing R] [Field L] [Algebra R L] {w : AbsoluteValue L ℝ} :
    IsScalarTower R L w.Completion :=
  .of_algebraMap_eq fun _ ↦ by simp [algebraMap_def, WithAbs.algebraMap_right_apply]

section LiesOver

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ} [w.LiesOver v]

/-- The completion map along an extension of absolute values preserves the norm. -/
@[simp]
theorem norm_map (x : v.Completion) : ‖map v w x‖ = ‖x‖ :=
  (isometry_map v w).norm_map_of_map_zero (map_zero _) x

variable (v w) in
/-- The normed algebra structure on {lean}`w.Completion` over {lean}`v.Completion` given by
{name}`AbsoluteValue.Completion.algebraOfLiesOver`, for {lean}`w` lying over {lean}`v`. -/
@[expose, instance_reducible]
noncomputable def normedAlgebraOfLiesOver : NormedAlgebra v.Completion w.Completion :=
  { algebraOfLiesOver v w with
    norm_smul_le c x := by
      let := algebraOfLiesOver v w
      rw [Algebra.smul_def, norm_mul, algebraMap_apply_of_liesOver, norm_map] }

end LiesOver

section Congr

variable {K L M : Type*} [Field K] [Field L] [Field M]
  {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ} {u : AbsoluteValue M ℝ}

/-- The ring isomorphism of completions {lean}`v.Completion ≃+* w.Completion` extending a field
isomorphism {lean}`σ : K ≃+* L` that carries {lean}`v` to {lean}`w`. -/
noncomputable def congr (σ : K ≃+* L) (hσ : ∀ x, w (σ x) = v x) :
    v.Completion ≃+* w.Completion :=
  (equiv v).trans <|
    (UniformSpace.Completion.mapRingEquiv (WithAbs.congr v w σ)
      (WithAbs.isometry_congr σ hσ).continuous
      (WithAbs.congr_symm v w σ ▸ (WithAbs.isometry_congr σ.symm
        fun y ↦ by rw [← hσ, σ.apply_symm_apply]).continuous)).trans
      (equiv w).symm

variable {σ : K ≃+* L} (hσ : ∀ x, w (σ x) = v x)

/-- On the underlying uniform-space completions, {name}`AbsoluteValue.Completion.congr` is
{lean}`UniformSpace.Completion.map (WithAbs.congr v w σ)`. -/
@[simp]
theorem toCompletion_congr (x : v.Completion) :
    (congr σ hσ x).toCompletion =
      UniformSpace.Completion.map (WithAbs.congr v w σ) x.toCompletion := by
  rw [congr, RingEquiv.trans_apply, RingEquiv.trans_apply, equiv_apply, equiv_symm_apply,
    toCompletion_ofCompletion, UniformSpace.Completion.mapRingEquiv_apply]

/-- {name}`AbsoluteValue.Completion.congr` extends {lean}`WithAbs.congr v w σ` on {lean}`WithAbs v`.
-/
@[simp]
theorem congr_coe (x : WithAbs v) :
    congr σ hσ (x : v.Completion) = (WithAbs.congr v w σ x : w.Completion) := by
  apply toCompletion_injective w
  rw [toCompletion_congr, toCompletion_coe, toCompletion_coe,
    UniformSpace.Completion.map_coe (WithAbs.isometry_congr σ hσ).uniformContinuous]

/-- {name}`AbsoluteValue.Completion.congr` intertwines the canonical algebra maps from {lean}`K` and
{lean}`L`. -/
@[simp]
theorem congr_algebraMap (x : K) :
    congr σ hσ (algebraMap K v.Completion x) = algebraMap L w.Completion (σ x) := by
  rw [algebraMap_def, algebraMap_def, congr_coe, WithAbs.algebraMap_right_apply,
    WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply,
    WithAbs.congr_apply, WithAbs.ofAbs_toAbs]

/-- {name}`AbsoluteValue.Completion.congr` is an isometry. -/
theorem isometry_congr : Isometry (congr σ hσ) :=
  AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
    rw [← norm_toCompletion, toCompletion_congr, ← norm_toCompletion]
    exact (UniformSpace.Completion.isometry_mapRingHom (f := (WithAbs.congr v w σ).toRingHom)
      (WithAbs.isometry_congr σ hσ)).norm_map_of_map_zero (map_zero _) x.toCompletion

/-- {name}`AbsoluteValue.Completion.congr` bundled as an isometric equivalence
{lean}`v.Completion ≃ᵢ w.Completion`. -/
noncomputable def isometryEquivCongr (σ : K ≃+* L) (hσ : ∀ x, w (σ x) = v x) :
    v.Completion ≃ᵢ w.Completion where
  toEquiv := (congr σ hσ).toEquiv
  isometry_toFun := isometry_congr hσ

/-- The underlying map of {lean}`isometryEquivCongr σ hσ` is {lean}`congr σ hσ`. -/
@[simp]
theorem coe_isometryEquivCongr : ⇑(isometryEquivCongr σ hσ) = congr σ hσ :=
  (rfl)

/-- The bijection underlying {lean}`isometryEquivCongr σ hσ` is {lean}`(congr σ hσ).toEquiv`. -/
@[simp]
theorem toEquiv_isometryEquivCongr :
    (isometryEquivCongr σ hσ).toEquiv = (congr σ hσ).toEquiv :=
  (rfl)

/-- {name}`AbsoluteValue.Completion.congr` preserves the norm. -/
@[simp]
theorem norm_congr (x : v.Completion) : ‖congr σ hσ x‖ = ‖x‖ :=
  (isometry_congr hσ).norm_map_of_map_zero (map_zero _) x

/-- {name}`AbsoluteValue.Completion.congr` is continuous. -/
@[continuity, fun_prop]
theorem continuous_congr : Continuous (congr σ hσ) :=
  (isometry_congr hσ).continuous

/-- The inverse of {name}`AbsoluteValue.Completion.congr` is continuous. -/
@[continuity, fun_prop]
theorem continuous_congr_symm : Continuous (congr σ hσ).symm :=
  (isometryEquivCongr σ hσ).symm.continuous

/-- {name}`AbsoluteValue.Completion.congr` is the only continuous map
{lean}`v.Completion → w.Completion` extending {lean}`σ`. -/
theorem eq_congr_of_continuous {f : v.Completion → w.Completion} (hf : Continuous f)
    (hfK : ∀ x : K, f (algebraMap K v.Completion x) = algebraMap L w.Completion (σ x)) :
    f = congr σ hσ :=
  ext hf (continuous_congr hσ) fun x ↦ by
    have hx : (x : v.Completion) = algebraMap K v.Completion x.ofAbs := by
      rw [algebraMap_def, WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply,
        WithAbs.toAbs_ofAbs]
    rw [hx, hfK, congr_algebraMap]

/-- {name}`AbsoluteValue.Completion.congr` of the identity is the identity. -/
@[simp]
theorem congr_refl (h : ∀ x, v (RingEquiv.refl K x) = v x := fun _ ↦ rfl) :
    congr (RingEquiv.refl K) h = RingEquiv.refl v.Completion :=
  DFunLike.coe_injective (eq_congr_of_continuous h continuous_id fun _ ↦ rfl).symm

/-- {name}`AbsoluteValue.Completion.congr` is compatible with composition of field isomorphisms. -/
@[simp]
theorem congr_trans {τ : L ≃+* M} (hτ : ∀ y, u (τ y) = w y) :
    (congr σ hσ).trans (congr τ hτ) =
      congr (σ.trans τ) (fun x ↦ by rw [RingEquiv.trans_apply, hτ, hσ]) :=
  DFunLike.coe_injective <| eq_congr_of_continuous _
    ((continuous_congr hτ).comp (continuous_congr hσ)) fun x ↦ by
      rw [RingEquiv.coe_trans, Function.comp_apply, congr_algebraMap, congr_algebraMap,
        RingEquiv.trans_apply]

/-- Pointwise composition of {name}`AbsoluteValue.Completion.congr`. -/
@[simp]
theorem congr_trans_apply {τ : L ≃+* M} (hτ : ∀ y, u (τ y) = w y) (x : v.Completion) :
    congr τ hτ (congr σ hσ x) =
      congr (σ.trans τ) (fun a ↦ by rw [RingEquiv.trans_apply, hτ, hσ]) x :=
  DFunLike.congr_fun (congr_trans hσ hτ) x

/-- The inverse of {name}`AbsoluteValue.Completion.congr` is {name}`AbsoluteValue.Completion.congr`
of the inverse isomorphism. -/
@[simp]
theorem congr_symm :
    (congr σ hσ).symm = congr σ.symm (fun y ↦ by rw [← hσ, σ.apply_symm_apply]) :=
  DFunLike.coe_injective <| eq_congr_of_continuous _
    (continuous_congr_symm hσ) fun y ↦ by
      rw [RingEquiv.symm_apply_eq, congr_algebraMap, σ.apply_symm_apply]

/-- {name}`AbsoluteValue.Completion.isometryEquivCongr` of the identity is the identity. -/
@[simp]
theorem isometryEquivCongr_refl (h : ∀ x, v (RingEquiv.refl K x) = v x := fun _ ↦ rfl) :
    isometryEquivCongr (RingEquiv.refl K) h = IsometryEquiv.refl v.Completion :=
  IsometryEquiv.ext fun x ↦ by
    rw [coe_isometryEquivCongr, congr_refl]
    rfl

/-- {name}`AbsoluteValue.Completion.isometryEquivCongr` is compatible with composition of field
isomorphisms. -/
@[simp]
theorem isometryEquivCongr_trans {τ : L ≃+* M} (hτ : ∀ y, u (τ y) = w y) :
    (isometryEquivCongr σ hσ).trans (isometryEquivCongr τ hτ) =
      isometryEquivCongr (σ.trans τ) (fun x ↦ by rw [RingEquiv.trans_apply, hτ, hσ]) :=
  IsometryEquiv.ext fun x ↦ by
    rw [IsometryEquiv.trans_apply, coe_isometryEquivCongr, coe_isometryEquivCongr,
      coe_isometryEquivCongr, congr_trans_apply]

/-- The inverse of {lean}`isometryEquivCongr σ hσ` is {name}`isometryEquivCongr` of {lean}`σ.symm`.
-/
@[simp]
theorem isometryEquivCongr_symm :
    (isometryEquivCongr σ hσ).symm =
      isometryEquivCongr σ.symm (fun y ↦ by rw [← hσ, σ.apply_symm_apply]) :=
  IsometryEquiv.ext fun x ↦ by
    rw [IsometryEquiv.symm_apply_eq, coe_isometryEquivCongr, coe_isometryEquivCongr,
      ← RingEquiv.symm_apply_eq, congr_symm]

end Congr

end AbsoluteValue.Completion
