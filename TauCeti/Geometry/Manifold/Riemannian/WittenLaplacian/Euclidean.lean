/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.WittenLaplacian.DifferentialForm
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Euclidean
import scripts.DocRoles

set_option doc.verso true

/-!
# The Witten Laplacian of a Euclidean space

Let $`V` be a finite-dimensional real inner product space of dimension $`n`, regarded as a manifold
with its standard Riemannian metric ({name}`riemannianMetricVectorSpace`) and the constant
orientation ({name (full := TauCeti.Manifold.Orientation.model)}`Manifold.Orientation.model`) given
by an orientation $`o` of $`V`. Its Hodge star and
codifferential are those of the oriented inner product space $`V`
({name}`TauCeti.RoughForm.hodgeStar_model`, {name}`TauCeti.SmoothForm.codifferential_model_apply`).
This file shows that so are its Witten operators, defined from the tangent spaces with their
Riemannian inner products, acting on forms: maps from $`V` to the continuous alternating maps
$`V^k \to \mathbb{R}` indexed by $`\mathrm{Fin}\,k` ({name}`ContinuousAlternatingMap`):

* the Witten differential $`d_t = e^{-t f} d e^{t f}` is {name}`TauCeti.wittenExtDeriv`
  ({forward}`TauCeti.wittenExtDerivₗ_modelSpace_val`), and the Witten codifferential
  $`d_t^* = e^{t f} d^* e^{-t f}` is {name}`Orientation.wittenCodifferential`
  ({forward}`TauCeti.wittenCodifferential_model_val`);
* the Witten Laplacian $`\Delta_t = d_t^* d_t + d_t d_t^*` is $`\delta_t d_t + d_t \delta_t` for
  these operators ({forward}`TauCeti.wittenLaplacian_model_add_one_add_one_apply`), with only
  $`\delta_t d_t` in degree $`0` and only $`d_t \delta_t` in the top degree.

So Witten's frame formula of {module}`TauCeti.Analysis.Calculus.WittenLaplacian.DifferentialForm`
computes the Witten Laplacian of $`V`. This is the local model of the Witten Laplacian near a
critical point where the metric is Euclidean. The Hessian term $`K_f(x)` of the Witten Laplacian,
the coefficient of $`t` in $`\Delta_t = \Delta + t K_f + t^2 |df|^2`
({name}`TauCeti.wittenHessianEnd`), is given in every orthonormal basis by Witten's frame formula on
every oriented Riemannian manifold, in particular on $`V`
({name (scope := "TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Frame")}`TauCeti.wittenHessianEnd_apply`).

## Main results

* {forward}`TauCeti.wittenExtDerivₗ_modelSpace_val`,
  {forward}`TauCeti.wittenCodifferential_model_val`: the Witten differential and Witten
  codifferential of $`V` as a Riemannian manifold are those of the inner product space $`V`, with
  pointwise versions {forward}`TauCeti.wittenExtDerivₗ_modelSpace_apply` and
  {forward}`TauCeti.wittenCodifferential_model_apply`.
* {forward}`TauCeti.wittenLaplacian_model_add_one_add_one_apply`,
  {forward}`TauCeti.wittenLaplacian_model_zero_add_one_apply`,
  {forward}`TauCeti.wittenLaplacian_model_add_one_zero_apply`: so is its Witten Laplacian, in
  intermediate degrees, in degree $`0` and in the top degree.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations *10* (1985), 245–340, §2.
-/

public section

noncomputable section

open Bundle Module Set Laplacian InnerProductSpace
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n)] (o : _root_.Orientation ℝ V (Fin n)) {k l : ℕ}

/-- The Witten differential of a form on {lean}`V` is the Witten differential
{name}`TauCeti.wittenExtDeriv` of the inner product space {lean}`V`. -/
theorem wittenExtDerivₗ_modelSpace_apply (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ)
    (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) (x : V) :
    (wittenExtDerivₗ f t k φ).val x = wittenExtDeriv f t φ.val x := by
  refine Eq.trans ?_ (wittenExtDeriv_apply_eq_exp_smul
    (f.contMDiff.contDiff.differentiable (by simp) x)
    ((isSmoothForm_modelSpace_iff.1 φ.isSmoothForm).differentiable (by simp) x) t).symm
  simp only [wittenExtDerivₗ_def, coe_expSMulEquiv, mextDerivₗ_apply, neg_mul]
  exact congrArg (Real.exp (-(t * f x)) • ·) (mextDeriv_eq_extDeriv _ x)

/-- The Witten differential of forms on {lean}`V` is the Witten differential
{name}`TauCeti.wittenExtDeriv` of the inner product space {lean}`V`, as an equality of forms
{lean}`V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ`. -/
theorem wittenExtDerivₗ_modelSpace_val (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ)
    (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    ((wittenExtDerivₗ f t k φ).val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) =
      wittenExtDeriv f t (φ.val : V → V [⋀^Fin k]→L[ℝ] ℝ) :=
  funext (wittenExtDerivₗ_modelSpace_apply f t φ)

/-- The Witten codifferential of a form on {lean}`V`, for the constant orientation {lean}`o` and the
standard Riemannian metric, is the Witten codifferential {name}`Orientation.wittenCodifferential` of
the oriented inner product space {lean}`V`. -/
theorem wittenCodifferential_model_apply (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = n)
    (β : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1)) (x : V) :
    (wittenCodifferential (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl β).val x =
      o.wittenCodifferential (hkl.trans (Fact.out : finrank ℝ V = n).symm) f t β.val x := by
  refine Eq.trans ?_ (o.wittenCodifferential_apply_eq_exp_smul _
    (f.contMDiff.contDiff.differentiable (by simp) x)
    ((isSmoothForm_modelSpace_iff.1 β.isSmoothForm).differentiable (by simp) x) t).symm
  simp only [wittenCodifferential_def, coe_expSMulEquiv]
  rw [SmoothForm.codifferential_model_apply]
  congr 2
  funext y
  simp only [coe_expSMulEquiv, neg_mul]
  -- The two sides agree up to reading the value `β y`, a form on `TangentSpace 𝓘(ℝ, V) y`, as a
  -- form on `V`, which is definitional since `TangentSpace 𝓘(ℝ, V) y` is `V`.
  rfl

/-- The Witten codifferential of forms on {lean}`V`, for the constant orientation {lean}`o` and the
standard Riemannian metric, is the Witten codifferential {name}`Orientation.wittenCodifferential` of
the oriented inner product space {lean}`V`, as an equality of forms {lean}`V → V [⋀^Fin k]→L[ℝ] ℝ`.
-/
theorem wittenCodifferential_model_val (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = n)
    (β : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1)) :
    ((wittenCodifferential (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl β).val :
        V → V [⋀^Fin k]→L[ℝ] ℝ) =
      o.wittenCodifferential (hkl.trans (Fact.out : finrank ℝ V = n).symm) f t
        (β.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :=
  funext (wittenCodifferential_model_apply o f t hkl β)

/-- *The Witten Laplacian of a Euclidean space.* Strictly between degree $`0` and the top degree,
the Witten Laplacian $`\Delta_t = d_t^* d_t + d_t d_t^*` of a form on {lean}`V`, for the constant
orientation {lean}`o` and the standard Riemannian metric, is computed by the Witten differential
{name}`TauCeti.wittenExtDeriv` and the Witten codifferential
{name}`Orientation.wittenCodifferential` of the oriented inner product space {lean}`V`. -/
theorem wittenLaplacian_model_add_one_add_one_apply (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ)
    (hkl : k + 1 + (l + 1) = n) (α : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1)) (x : V) :
    (wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl α).val x =
      o.wittenCodifferential
          (show k + 1 + 1 + l = finrank ℝ V by rw [(Fact.out : finrank ℝ V = n)]; omega)
          f t (wittenExtDeriv f t (α.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ)) x +
        wittenExtDeriv f t (o.wittenCodifferential (hkl.trans (Fact.out : finrank ℝ V = n).symm)
          f t (α.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ)) x := by
  rw [wittenLaplacian_def, SmoothForm.laplacian_add_one_add_one _ _ hkl (by omega)]
  simp only [Submodule.coe_add, Pi.add_apply]
  rw [wittenCodifferential_model_apply, wittenExtDerivₗ_modelSpace_apply,
    wittenExtDerivₗ_modelSpace_val, wittenCodifferential_model_val]
  -- The two sides agree up to reading forms on the tangent spaces `TangentSpace 𝓘(ℝ, V) y` as
  -- forms on `V`, which is definitional since `TangentSpace 𝓘(ℝ, V) y` is `V`.
  rfl

/-- In degree $`0` the Witten Laplacian $`\Delta_t = d_t^* d_t` of a function on {lean}`V`, for the
constant orientation {lean}`o` and the standard Riemannian metric, is $`\delta_t d_t` for the Witten
operators of the oriented inner product space {lean}`V`. -/
theorem wittenLaplacian_model_zero_add_one_apply (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ)
    (hl : 0 + (l + 1) = n) (α : SmoothForm 𝓘(ℝ, V) V ℝ 0) (x : V) :
    (wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hl α).val x =
      o.wittenCodifferential
          (show 0 + 1 + l = finrank ℝ V by rw [(Fact.out : finrank ℝ V = n)]; omega)
          f t (wittenExtDeriv f t (α.val : V → V [⋀^Fin 0]→L[ℝ] ℝ)) x := by
  rw [wittenLaplacian_def, SmoothForm.laplacian_zero_add_one _ _ hl (by omega),
    wittenCodifferential_model_apply, wittenExtDerivₗ_modelSpace_val]

/-- In the top degree the Witten Laplacian $`\Delta_t = d_t d_t^*` of a form on {lean}`V`, for the
constant orientation {lean}`o` and the standard Riemannian metric, is $`d_t \delta_t` for the Witten
operators of the oriented inner product space {lean}`V`. -/
theorem wittenLaplacian_model_add_one_zero_apply (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ)
    (hk : k + 1 + 0 = n) (α : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1)) (x : V) :
    (wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hk α).val x =
      wittenExtDeriv f t (o.wittenCodifferential (hk.trans (Fact.out : finrank ℝ V = n).symm)
        f t (α.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ)) x := by
  rw [wittenLaplacian_def, SmoothForm.laplacian_add_one_zero _ _ hk,
    wittenExtDerivₗ_modelSpace_apply, wittenCodifferential_model_val]

end TauCeti
