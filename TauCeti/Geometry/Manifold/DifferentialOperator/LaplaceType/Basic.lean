/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.Restrict.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Laplace-type operators on smooth functions

Let $`M` be a finite-dimensional Hausdorff manifold with a Riemannian metric. A differential
operator $`D` of order at most two on the smooth functions $`C^{\infty}(M)`, in Grothendieck's sense
({name}`TauCeti.differentialOperators`), is of _Laplace type_ with constant $`c > 0` if its
principal symbol in the Fourier convention is $`\xi \mapsto c \|\xi\|^2`, where $`\|\xi\|` is the
norm the metric induces on the cotangent space. Since $`\partial_j` has Fourier symbol $`i \xi_j`,
for a second-order operator this is the condition $`\sigma_{\mathrm{geom}}(D)(\xi) = -(c \|\xi\|^2)`
on the geometric principal symbol {name}`TauCeti.smoothPrincipalSymbol`, defined by iterated
commutators with multiplication operators. These are the second-order operators whose heat kernel
and elliptic theory is modelled on that of the Laplacian.

The model example is the Laplace–Beltrami operator
$`\Delta = \operatorname{div} \circ \operatorname{grad}` ({name}`TauCeti.Manifold.laplaceBeltrami`).
Its Leibniz rule
$`\Delta (f h) = f \Delta h + 2 \langle \operatorname{grad} f, \operatorname{grad} h \rangle + h \Delta f`
shows that its commutator with multiplication by $`f` is
$`h \mapsto h \Delta f + 2 \langle \operatorname{grad} f, \operatorname{grad} h \rangle` and that
its double commutators are multiplication by
$`2 \langle \operatorname{grad} f, \operatorname{grad} g \rangle`. Hence it has order at most two
and principal symbol $`\xi \mapsto \|\xi\|^2`, so that $`-\Delta` is of Laplace type with constant
$`1`. No continuity of operators is assumed anywhere.

## Main definitions

* {forward}`TauCeti.smoothDivergence` $`I` $`M`: the divergence of smooth vector fields of a smooth
  metric, as a real-linear map to $`C^{\infty}(M)`.
* {forward}`TauCeti.smoothGradient` $`I` $`M`: the gradient of smooth functions for a smooth metric,
  as a real-linear map to smooth vector fields.
* {forward}`TauCeti.smoothLaplaceBeltrami` $`I` $`M`: the Laplace–Beltrami operator of a smooth
  metric as a real-linear endomorphism of $`C^{\infty}(M)`, equal to the composite of
  {forward}`TauCeti.smoothDivergence` $`I` $`M` with {forward}`TauCeti.smoothGradient` $`I` $`M`.
* {forward}`TauCeti.IsLaplaceType` $`D` $`c`: $`D` is of Laplace type with constant $`c`.

## Main results

* {forward}`TauCeti.mem_eigenspace_smoothLaplaceBeltrami_iff`: $`u` is a $`\mu`-eigenfunction of
  $`\Delta` exactly when $`\Delta u = \mu u` everywhere.
* {forward}`TauCeti.smulCommutator_smulCommutator_smoothLaplaceBeltrami_apply`: the double
  commutators
  $`[[\Delta, f], g] h = 2 \langle \operatorname{grad} f, \operatorname{grad} g \rangle h`.
* {forward}`TauCeti.smoothLaplaceBeltrami_mem_differentialOperators_two`: $`\Delta` has order at
  most two.
* {forward}`TauCeti.smoothPrincipalSymbol_smoothLaplaceBeltrami`:
  $`\sigma_{\mathrm{geom}}(\Delta)(\xi) = \|\xi\|^2`.
* {forward}`TauCeti.isLaplaceType_neg_smoothLaplaceBeltrami`: $`-\Delta` is of Laplace type with
  constant $`1`, whereas $`\Delta` itself is not of Laplace type in positive dimension
  ({forward}`TauCeti.not_isLaplaceType_smoothLaplaceBeltrami`).
* {forward}`TauCeti.IsLaplaceType.smul`: positive rescaling multiplies the constant.
* {forward}`TauCeti.IsLaplaceType.add_of_mem_differentialOperators_one`: perturbations of order at
  most one, such as potentials $`-\Delta + V`, keep the Laplace type.
* {forward}`TauCeti.IsLaplaceType.unique`: in positive dimension the constant is determined by the
  operator.
* {forward}`TauCeti.IsLaplaceType.conjDifferentialOperators`: the Laplace type is invariant under
  transport along diffeomorphisms which are Riemannian isometries.
* {forward}`TauCeti.IsLocalRiemannianIsometry.smoothLaplaceBeltrami_comp`: a smooth local Riemannian
  isometry $`\varphi` intertwines the Laplace–Beltrami operators,
  $`\Delta (u \circ \varphi) = (\Delta u) \circ \varphi`.
* {forward}`TauCeti.IsLaplaceType.restrictDifferentialOperators`: the restriction of an operator of
  Laplace type to an open subset, with the inherited metric, is of Laplace type with the same
  constant.

## References

* N. Berline, E. Getzler, M. Vergne, _Heat Kernels and Dirac Operators_, Springer, 1992, §2.1
  (generalized Laplacians, Definition 2.2).
* P. B. Gilkey, _The spectral geometry of operators of Dirac and Laplace type_, in Handbook of
  Global Analysis, Elsevier, 2008, §2 (operators of Laplace type).
-/

public section

open Bundle TauCeti.Manifold TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-! ### Laplace-type operators -/

section IsLaplaceType

variable [T2Space M]

/-- A differential operator {lean}`D` of order at most two on the smooth functions of a Riemannian
manifold is of *Laplace type* with constant {lean}`c` if $`0 < c` and, at every interior point $`x`,
its principal symbol in the Fourier convention is $`\xi \mapsto c \|\xi\|^2`, the norm being the one
the metric induces on $`T_x\cdot M`. The Fourier symbol of $`\partial_j` is $`i \xi_j`, so for
operators of order two the Fourier principal symbol is $`-1` times the geometric one
{name}`TauCeti.smoothPrincipalSymbol`, and the condition reads
$`\sigma_{\mathrm{geom}}(D)(\xi) = -(c \|\xi\|^2)`. For example $`-\Delta` is of Laplace type with
constant $`1` ({forward}`TauCeti.isLaplaceType_neg_smoothLaplaceBeltrami`). -/
def IsLaplaceType (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ 2)
    (c : ℝ) : Prop :=
  0 < c ∧ ∀ (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ),
    smoothPrincipalSymbol I hx D ξ = -(c * ‖ξ‖ ^ 2)

variable {D Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ 2} {c c' : ℝ}

theorem isLaplaceType_iff : IsLaplaceType D c ↔ 0 < c ∧ ∀ (x : M) (hx : I.IsInteriorPoint x)
    (ξ : TangentSpace I x →L[ℝ] ℝ), smoothPrincipalSymbol I hx D ξ = -(c * ‖ξ‖ ^ 2) :=
  Iff.rfl

/-- The constant of an operator of Laplace type is positive. -/
theorem IsLaplaceType.pos (hD : IsLaplaceType D c) : 0 < c :=
  hD.1

/-- The geometric principal symbol of an operator of Laplace type with constant {lean}`c` is
$`\xi \mapsto -(c \|\xi\|^2)` at every interior point. -/
theorem IsLaplaceType.smoothPrincipalSymbol_eq (hD : IsLaplaceType D c) {x : M}
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    smoothPrincipalSymbol I hx D ξ = -(c * ‖ξ‖ ^ 2) :=
  hD.2 x hx ξ

/-- The geometric principal symbol of an operator of Laplace type is negative definite:
$`\sigma_{\mathrm{geom}}(D)(\xi) < 0` at every nonzero covector {lean}`ξ` at an interior point. -/
theorem IsLaplaceType.smoothPrincipalSymbol_lt_zero (hD : IsLaplaceType D c) {x : M}
    (hx : I.IsInteriorPoint x) {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    smoothPrincipalSymbol I hx D ξ < 0 := by
  have hξ' := (norm_pos_iff (E := TangentSpace I x →L[ℝ] ℝ)).2 hξ
  rw [hD.smoothPrincipalSymbol_eq]
  exact neg_neg_of_pos (mul_pos hD.pos (pow_pos hξ' 2))

/-- A positive multiple of an operator of Laplace type is of Laplace type, with the constant
multiplied accordingly. -/
theorem IsLaplaceType.smul (hD : IsLaplaceType D c) {t : ℝ} (ht : 0 < t) :
    IsLaplaceType (t • D) (t * c) :=
  ⟨mul_pos ht hD.pos, fun x hx ξ ↦ by
    rw [smoothPrincipalSymbol_smul, hD.smoothPrincipalSymbol_eq]
    ring⟩

/-- Adding an operator of order at most one does not change the Laplace type. -/
theorem IsLaplaceType.add_of_mem_differentialOperators_one (hD : IsLaplaceType D c)
    (hQ : (Q : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯) ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ 1) :
    IsLaplaceType (D + Q) c :=
  ⟨hD.pos, fun x hx ξ ↦ by
    rw [smoothPrincipalSymbol_add, hD.smoothPrincipalSymbol_eq,
      smoothPrincipalSymbol_eq_zero_of_mem_differentialOperators hx Q hQ, add_zero]⟩

/-- On a manifold of positive dimension the constant of an operator of Laplace type is unique,
as soon as there is an interior point. -/
theorem IsLaplaceType.unique [Nontrivial E] {x : M} (hx : I.IsInteriorPoint x)
    (hD : IsLaplaceType D c) (hD' : IsLaplaceType D c') : c = c' := by
  -- `TangentSpace I x` is `E`, so it is nontrivial and carries a nonzero covector.
  have : Nontrivial (TangentSpace I x) := inferInstanceAs (Nontrivial E)
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : TangentSpace I x →L[ℝ] ℝ)
  have hξ := (norm_pos_iff (E := TangentSpace I x →L[ℝ] ℝ)).2 hξ
  have h := (hD.smoothPrincipalSymbol_eq hx ξ).symm.trans (hD'.smoothPrincipalSymbol_eq hx ξ)
  exact mul_right_cancel₀ (pow_pos hξ 2).ne' (neg_inj.1 h)

section Isometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- *Invariance under isometries.* Transporting an operator of Laplace type along a diffeomorphism
$`\varphi : N \to M` which is a Riemannian isometry, by conjugation with the pullback
$`f \mapsto f \circ \varphi` of functions, gives an operator of Laplace type with the same constant.
-/
theorem IsLaplaceType.conjDifferentialOperators (hD : IsLaplaceType D c) (φ : N ≃ₘ⟮J, I⟯ M)
    (hφ : IsLocalRiemannianIsometry J I φ) :
    IsLaplaceType ((φ.compRightAlgEquiv ℝ ℝ).conjDifferentialOperators 2 D) c := by
  refine ⟨hD.pos, fun y hy η ↦ ?_⟩
  have hx : I.IsInteriorPoint (φ y) :=
    ((φ.isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).1 hy
  -- Write `η` as the pullback `η' ∘ dφ_y` of the covector `η' = η ∘ (dφ_y)⁻¹`, which has the same
  -- norm since `dφ_y` is a linear isometric equivalence.
  obtain ⟨e, he⟩ := hφ.exists_linearIsometryEquiv_eq_mfderiv y
  have hη : η = (η.comp (e.symm : TangentSpace I (φ y) →L[ℝ] TangentSpace J y)).comp
      (mfderiv J I φ y) := by
    ext v
    simp [← he v]
  conv_lhs => rw [hη]
  rw [smoothPrincipalSymbol_conjDifferentialOperators φ hy hx, hD.smoothPrincipalSymbol_eq hx,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

end Isometry

/-- *Restriction to open subsets.* For the Riemannian metric that an open subset {lean}`U` inherits
from {lean}`M`, the restriction to {lean}`U` of an operator of Laplace type with constant {lean}`c`
is of Laplace type with constant {lean}`c`. -/
theorem IsLaplaceType.restrictDifferentialOperators (hD : IsLaplaceType D c) (U : Opens M) :
    IsLaplaceType (U.restrictDifferentialOperators 2 D) c := by
  refine ⟨hD.pos, fun x hx ξ ↦ ?_⟩
  have hx' : I.IsInteriorPoint (x : M) := I.isInteriorPoint_iff_isInteriorPoint_val.mp hx
  -- Write `ξ` as `η ∘ ι` for the identification `ι : T_x U ≃ T_x M` of the tangent spaces, which
  -- is a linear isometric equivalence for the inherited metric, so `η` has the norm of `ξ`.
  conv_lhs => rw [← comp_tangentSpaceOpenEquiv_symm_comp x ξ]
  rw [smoothPrincipalSymbol_restrictDifferentialOperators hx', hD.smoothPrincipalSymbol_eq hx',
    opNorm_comp_tangentSpaceOpenEquiv_symm]

end IsLaplaceType

/-! ### The divergence and the Laplace–Beltrami operator on smooth functions -/

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The Riemannian divergence $`X \mapsto \operatorname{div} X`
({name}`TauCeti.Manifold.divergence`) of a smooth metric, as a real-linear map from smooth vector
fields to smooth functions. -/
def smoothDivergence :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun X := ⟨divergence I X,
    contMDiff_divergence (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) X.contMDiff⟩
  map_add' X Y := ContMDiffMap.ext fun x ↦
    divergence_add I X Y x (X.contMDiff.mdifferentiableAt (by simp))
      (Y.contMDiff.mdifferentiableAt (by simp))
  map_smul' c X := ContMDiffMap.ext fun x ↦
    divergence_smul I c X x (X.contMDiff.mdifferentiableAt (by simp))

@[simp]
theorem smoothDivergence_apply (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    smoothDivergence I M X x = divergence I X x :=
  (rfl)

variable (I M) in
/-- The Riemannian gradient $`f \mapsto \operatorname{grad} f` ({name}`TauCeti.Manifold.mgradient`)
of a smooth metric, as a real-linear map from smooth functions to smooth vector fields. -/
def smoothGradient :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun f := ⟨mgradient I f, by simpa using contMDiff_mgradient_infty f.contMDiff⟩
  map_add' f g := ContMDiffSection.ext fun x ↦ by
    simp [mgradient_add (f.contMDiff.mdifferentiable (by simp))
      (g.contMDiff.mdifferentiable (by simp))]
  map_smul' c f := ContMDiffSection.ext fun x ↦ by simp

@[simp]
theorem coe_smoothGradient (f : C^∞⟮I, M; ℝ⟯) : ⇑(smoothGradient I M f) = mgradient I f :=
  (rfl)

theorem smoothGradient_apply (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    smoothGradient I M f x = mgradient I f x :=
  (rfl)

variable (I M) in
/-- The Laplace–Beltrami operator $`\Delta = \operatorname{div} \circ \operatorname{grad}`
({name}`TauCeti.Manifold.laplaceBeltrami`) of a smooth Riemannian metric, as a real-linear
endomorphism of the smooth functions. -/
def smoothLaplaceBeltrami : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun f := ⟨laplaceBeltrami I f,
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) f.contMDiff⟩
  map_add' f g := ContMDiffMap.ext fun x ↦
    laplaceBeltrami_add I (f.contMDiff.of_le (by simp)) (g.contMDiff.of_le (by simp)) x
  map_smul' c f := ContMDiffMap.ext fun x ↦
    laplaceBeltrami_smul I c (f.contMDiff.of_le (by simp)) x

@[simp]
theorem smoothLaplaceBeltrami_apply (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    smoothLaplaceBeltrami I M f x = laplaceBeltrami I f x :=
  (rfl)

/-- The Laplace–Beltrami operator is the divergence of the gradient,
$`\Delta = \operatorname{div} \circ \operatorname{grad}`. -/
theorem smoothDivergence_comp_smoothGradient :
    smoothDivergence I M ∘ₗ smoothGradient I M = smoothLaplaceBeltrami I M :=
  LinearMap.ext fun f ↦ ContMDiffMap.ext fun x ↦ (laplaceBeltrami_def I f x).symm

/-- A smooth function {lean}`u` is a {lean}`μ`-eigenfunction of the Laplace–Beltrami operator
$`\Delta = \operatorname{div} \operatorname{grad}` exactly when $`\Delta u = \mu u` everywhere. -/
theorem mem_eigenspace_smoothLaplaceBeltrami_iff {μ : ℝ} {u : C^∞⟮I, M; ℝ⟯} :
    u ∈ Module.End.eigenspace (smoothLaplaceBeltrami I M) μ ↔
      ∀ x, laplaceBeltrami I u x = μ * u x := by
  simp only [Module.End.mem_eigenspace_iff, ContMDiffMap.ext_iff, smoothLaplaceBeltrami_apply,
    ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- The commutator of the Laplace–Beltrami operator with multiplication by {lean}`f`:
$`[\Delta, f] h = h \Delta f + 2 \langle \operatorname{grad} f, \operatorname{grad} h \rangle`. -/
theorem smulCommutator_smoothLaplaceBeltrami_apply (f h : C^∞⟮I, M; ℝ⟯) (x : M) :
    smulCommutator ℝ f (smoothLaplaceBeltrami I M) h x =
      h x * laplaceBeltrami I f x + 2 * inner ℝ (mgradient I f x) (mgradient I h x) := by
  have hf : ContMDiff I 𝓘(ℝ) 2 f := f.contMDiff.of_le (by simp)
  have hh : ContMDiff I 𝓘(ℝ) 2 h := h.contMDiff.of_le (by simp)
  simp only [smulCommutator_apply_apply, smul_eq_mul, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
    Pi.sub_apply, Pi.mul_apply, smoothLaplaceBeltrami_apply, laplaceBeltrami_mul I hf hh]
  ring

/-- The double commutator of the Laplace–Beltrami operator is multiplication by twice the inner
product of the gradients:
$`[[\Delta, f], g] h = 2 \langle \operatorname{grad} f, \operatorname{grad} g \rangle h`. -/
theorem smulCommutator_smulCommutator_smoothLaplaceBeltrami_apply (f g h : C^∞⟮I, M; ℝ⟯)
    (x : M) :
    smulCommutator ℝ g (smulCommutator ℝ f (smoothLaplaceBeltrami I M)) h x =
      2 * inner ℝ (mgradient I f x) (mgradient I g x) * h x := by
  have hg : MDifferentiable I 𝓘(ℝ) g := g.contMDiff.mdifferentiable (by simp)
  have hh : MDifferentiable I 𝓘(ℝ) h := h.contMDiff.mdifferentiable (by simp)
  simp only [smulCommutator_apply_apply (a := g), ContMDiffMap.coe_sub, Pi.sub_apply, smul_eq_mul,
    ContMDiffMap.coe_mul, Pi.mul_apply, smulCommutator_smoothLaplaceBeltrami_apply,
    mgradient_mul hg hh, inner_add_right, real_inner_smul_right]
  ring

/-- The Laplace–Beltrami operator is a differential operator of order at most two. -/
theorem smoothLaplaceBeltrami_mem_differentialOperators_two :
    smoothLaplaceBeltrami I M ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ 2 := by
  refine mem_differentialOperators_succ_iff.2 fun f ↦ mem_differentialOperators_succ_iff.2
    fun g ↦ mem_differentialOperators_zero_iff.2 fun a h ↦ ContMDiffMap.ext fun x ↦ ?_
  simp only [smulCommutator_smulCommutator_smoothLaplaceBeltrami_apply, smul_eq_mul,
    ContMDiffMap.coe_mul, Pi.mul_apply]
  ring

/-- The principal symbol of the Laplace–Beltrami operator
$`\Delta = \operatorname{div} \circ \operatorname{grad}` is the squared norm
$`\xi \mapsto \|\xi\|^2` of covectors. -/
@[simp]
theorem smoothPrincipalSymbol_smoothLaplaceBeltrami [T2Space M] {x : M}
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    smoothPrincipalSymbol I hx
      ⟨smoothLaplaceBeltrami I M, smoothLaplaceBeltrami_mem_differentialOperators_two⟩ ξ =
        ‖ξ‖ ^ 2 := by
  obtain ⟨f, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) ξ
  rw [smoothPrincipalSymbol_mvfderiv, pow_two (smulCommutator ℝ f), mul_apply_eq_comp,
    smulCommutator_smulCommutator_smoothLaplaceBeltrami_apply, real_inner_self_eq_norm_sq,
    norm_mgradient_eq_norm_mvfderiv]
  simp [Nat.factorial]

/-- The negative $`-\Delta` of the Laplace–Beltrami operator is of Laplace type with constant $`1`.
-/
theorem isLaplaceType_neg_smoothLaplaceBeltrami [T2Space M] :
    IsLaplaceType
      (-⟨smoothLaplaceBeltrami I M, smoothLaplaceBeltrami_mem_differentialOperators_two⟩) 1 :=
  ⟨one_pos, fun x hx ξ ↦ by
    rw [← neg_one_smul ℝ (⟨_, _⟩ : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ 2),
      smoothPrincipalSymbol_smul, smoothPrincipalSymbol_smoothLaplaceBeltrami]
    ring⟩

/-- On a manifold of positive dimension with an interior point, the Laplace–Beltrami operator
$`\Delta = \operatorname{div} \circ \operatorname{grad}` itself is not of Laplace type: its Fourier
principal symbol is $`-\|\xi\|^2`. -/
theorem not_isLaplaceType_smoothLaplaceBeltrami [T2Space M] [Nontrivial E] {x : M}
    (hx : I.IsInteriorPoint x) (c : ℝ) :
    ¬IsLaplaceType ⟨smoothLaplaceBeltrami I M, smoothLaplaceBeltrami_mem_differentialOperators_two⟩
      c := by
  intro hD
  -- `TangentSpace I x` is `E`, so it is nontrivial and carries a nonzero covector.
  have : Nontrivial (TangentSpace I x) := inferInstanceAs (Nontrivial E)
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : TangentSpace I x →L[ℝ] ℝ)
  have hξ := (norm_pos_iff (E := TangentSpace I x →L[ℝ] ℝ)).2 hξ
  have h := hD.smoothPrincipalSymbol_eq hx ξ
  rw [smoothPrincipalSymbol_smoothLaplaceBeltrami] at h
  nlinarith [hD.pos, pow_pos hξ 2]

section LocalIsometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- A smooth local Riemannian isometry $`\varphi : M \to N` intertwines the Laplace–Beltrami
operators on smooth functions: $`\Delta_M (u \circ \varphi) = (\Delta_N u) \circ \varphi`. Examples
are the isometries of {lean}`M`, and the projection of {lean}`M` onto its quotient by a free,
properly discontinuous isometric group action, for the quotient metric. -/
theorem IsLocalRiemannianIsometry.smoothLaplaceBeltrami_comp {φ : C^∞⟮I, M; J, N⟯}
    (hφ : IsLocalRiemannianIsometry I J φ) (u : C^∞⟮J, N; ℝ⟯) :
    smoothLaplaceBeltrami I M (u.comp φ) = (smoothLaplaceBeltrami J N u).comp φ :=
  ContMDiffMap.ext fun _ ↦ hφ.laplaceBeltrami_comp (u.contMDiff.contMDiffAt.of_le (by simp))

end LocalIsometry

end TauCeti
