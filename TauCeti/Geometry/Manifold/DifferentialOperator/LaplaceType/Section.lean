/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Section
public import TauCeti.Geometry.Manifold.DifferentialOperator.Restrict.Section
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Laplace-type operators between sections of a vector bundle

Let $`V` be a smooth real vector bundle of finite rank over a finite-dimensional Hausdorff manifold
$`M` with a Riemannian metric. A differential operator $`P : \Gamma(V) \to \Gamma(V)` of order at
most two, in Grothendieck's sense ({name}`TauCeti.differentialOperators`), is of _Laplace type_ with
constant $`c > 0` if its principal symbol in the Fourier convention is
$`\xi \mapsto c \|\xi\|^2 \operatorname{Id}`, where $`\|\xi\|` is the norm the metric induces on the
cotangent space. Since $`\partial_j` has Fourier symbol $`i \xi_j`, for an operator of order two
this is the condition $`\sigma_{\operatorname{geom}}(P)(\xi) = -(c \|\xi\|^2) \operatorname{Id}` on
the geometric principal symbol {name}`TauCeti.sectionPrincipalSymbol`, defined by iterated
commutators with multiplication operators. This is the vector bundle version of
{name (scope := "TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic")}`TauCeti.IsLaplaceType`,
which treats operators on the smooth functions. The products $`D^* D` of operators of Dirac type
with their formal adjoints are of Laplace type with constant $`1`
({name (scope := "TauCeti.Geometry.Manifold.DifferentialOperator.DiracType")}`TauCeti.IsDiracType.isSectionLaplaceType_comp`).
Connection Laplacians $`\nabla^*\nabla` have the same principal symbol: their double commutators
with multiplication by $`f` are $`-2 \|df\|^2`
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian")}`CovariantDerivative.roughLaplacian_smul_smul_sub_self`).

An operator of Laplace type is elliptic: its principal symbol is invertible at every nonzero
covector.

## Main definitions

* {forward}`TauCeti.IsSectionLaplaceType` $`P` $`c`: $`P` is of Laplace type with constant $`c`.

## Main results

* {forward}`TauCeti.IsSectionLaplaceType.smul`: positive rescaling multiplies the constant.
* {forward}`TauCeti.IsSectionLaplaceType.add_of_mem_differentialOperators_one`: perturbations of
  order at most one keep the Laplace type.
* {forward}`TauCeti.IsSectionLaplaceType.unique`: over a manifold of positive dimension, the
  constant is determined by the operator as soon as some fibre over an interior point is nonzero.
* {forward}`TauCeti.IsSectionLaplaceType.sectionPrincipalSymbol_bijective`: operators of Laplace
  type are elliptic.
* {forward}`TauCeti.IsSectionLaplaceType.sectionPrincipalSymbol_injective_of_comp`,
  {forward}`TauCeti.IsSectionLaplaceType.sectionPrincipalSymbol_surjective_of_comp`: if $`Q \circ P`
  is of Laplace type, for operators $`P` and $`Q` of order at most one, then the principal symbols
  of $`P` and $`Q` are injective and surjective at every nonzero covector.
* {forward}`TauCeti.IsSectionLaplaceType.lie_mem_differentialOperators`: on a boundaryless manifold,
  the commutator of an operator of Laplace type with an operator of order at most $`k` has order at
  most $`k + 1`.
* {forward}`TauCeti.IsSectionLaplaceType.restrictSectionDifferentialOperators`: the restriction of
  an operator of Laplace type to an open subset, with the inherited metric, is of Laplace type with
  the same constant.
* {forward}`TauCeti.isSectionLaplaceType_of_smulCommutator_smulCommutator`: an operator whose double
  commutators with multiplication by $`f` and $`g` are multiplication by
  $`-2 \langle \operatorname{grad} f, \operatorname{grad} g \rangle` is of Laplace type with
  constant $`1`, of order at most two
  ({forward}`TauCeti.mem_differentialOperators_two_of_smulCommutator_smulCommutator`) and with
  geometric principal symbol $`-\|\xi\|^2 \operatorname{Id}`
  ({forward}`TauCeti.sectionPrincipalSymbol_of_smulCommutator_smulCommutator`).

## References

* N. Berline, E. Getzler, M. Vergne, _Heat Kernels and Dirac Operators_, Springer, 1992, §2.1
  (generalized Laplacians, Definition 2.2).
* P. B. Gilkey, _The spectral geometry of operators of Dirac and Laplace type_, in Handbook of
  Global Analysis, Elsevier, 2008, §2 (operators of Laplace type).
-/

public section

open Bundle TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- A differential operator $`P : \Gamma(V) \to \Gamma(V)` of order at most two between the smooth
sections of a vector bundle over a Riemannian manifold is of *Laplace type* with constant {lean}`c`
if $`0 < c` and, at every interior point $`x`, its principal symbol in the Fourier convention is
$`\xi \mapsto c \|\xi\|^2 \operatorname{Id}`, the norm being the one the metric induces on
$`T_x\cdot M`. The Fourier symbol of $`\partial_j` is $`i \xi_j`, so for operators of order two the
Fourier principal symbol is $`-1` times the geometric one {name}`TauCeti.sectionPrincipalSymbol`,
and the condition reads $`\sigma_{\operatorname{geom}}(P)(\xi) = -(c \|\xi\|^2) \operatorname{Id}`.
-/
def IsSectionLaplaceType
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ 2) (c : ℝ) : Prop :=
  0 < c ∧ ∀ (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ),
    sectionPrincipalSymbol I hx P ξ = -(c * ‖ξ‖ ^ 2) • LinearMap.id

variable {P Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ 2} {c c' : ℝ}

theorem isSectionLaplaceType_iff : IsSectionLaplaceType P c ↔
    0 < c ∧ ∀ (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ),
      sectionPrincipalSymbol I hx P ξ = -(c * ‖ξ‖ ^ 2) • LinearMap.id :=
  Iff.rfl

/-- The constant of an operator of Laplace type is positive. -/
theorem IsSectionLaplaceType.pos (hP : IsSectionLaplaceType P c) : 0 < c :=
  hP.1

/-- The geometric principal symbol of an operator of Laplace type with constant {lean}`c` is
$`\xi \mapsto -(c \|\xi\|^2) \operatorname{Id}` at every interior point. -/
theorem IsSectionLaplaceType.sectionPrincipalSymbol_eq (hP : IsSectionLaplaceType P c) {x : M}
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    sectionPrincipalSymbol I hx P ξ = -(c * ‖ξ‖ ^ 2) • LinearMap.id :=
  hP.2 x hx ξ

/-- The geometric principal symbol of an operator of Laplace type is a negative multiple of the
identity at every nonzero covector at an interior point. -/
theorem IsSectionLaplaceType.exists_neg_sectionPrincipalSymbol_eq_smul_id
    (hP : IsSectionLaplaceType P c) {x : M} (hx : I.IsInteriorPoint x)
    {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol I hx P ξ = q • LinearMap.id :=
  ⟨-(c * ‖ξ‖ ^ 2), neg_neg_of_pos (mul_pos hP.pos
    (pow_pos ((norm_pos_iff (E := TangentSpace I x →L[ℝ] ℝ)).2 hξ) 2)),
    hP.sectionPrincipalSymbol_eq hx ξ⟩

/-- The geometric principal symbol of an operator of Laplace type with constant {lean}`c` multiplies
every vector by $`-(c \|\xi\|^2)`. -/
theorem IsSectionLaplaceType.sectionPrincipalSymbol_apply (hP : IsSectionLaplaceType P c) {x : M}
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    sectionPrincipalSymbol I hx P ξ v = -(c * ‖ξ‖ ^ 2) • v := by
  rw [hP.sectionPrincipalSymbol_eq hx, LinearMap.smul_apply, LinearMap.id_apply]

/-- A positive multiple of an operator of Laplace type is of Laplace type, with the constant
multiplied accordingly. -/
theorem IsSectionLaplaceType.smul (hP : IsSectionLaplaceType P c) {t : ℝ} (ht : 0 < t) :
    IsSectionLaplaceType (t • P) (t * c) :=
  ⟨mul_pos ht hP.pos, fun x hx ξ ↦ by
    rw [sectionPrincipalSymbol_smul, hP.sectionPrincipalSymbol_eq, smul_smul]
    congr 1
    ring⟩

/-- Adding an operator of order at most one does not change the Laplace type. -/
theorem IsSectionLaplaceType.add_of_mem_differentialOperators_one (hP : IsSectionLaplaceType P c)
    (hQ : (Q : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ 1) :
    IsSectionLaplaceType (P + Q) c :=
  ⟨hP.pos, fun x hx ξ ↦ by
    rw [sectionPrincipalSymbol_add, hP.sectionPrincipalSymbol_eq,
      sectionPrincipalSymbol_eq_zero_of_mem_differentialOperators hx Q hQ, add_zero]⟩

/-- *Uniqueness of the constant.* On a manifold of positive dimension, the constant of an
operator of Laplace type is determined by the operator as soon as the fibre over some interior
point is nonzero. Over a zero fibre every principal symbol vanishes, and the constant is not
determined. -/
theorem IsSectionLaplaceType.unique [Nontrivial E] {x : M} (hx : I.IsInteriorPoint x) {v : V x}
    (hv : v ≠ 0) (hP : IsSectionLaplaceType P c) (hP' : IsSectionLaplaceType P c') : c = c' := by
  -- `TangentSpace I x` is `E`, so it is nontrivial and carries a nonzero covector.
  have : Nontrivial (TangentSpace I x) := inferInstanceAs (Nontrivial E)
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : TangentSpace I x →L[ℝ] ℝ)
  have hξ := (norm_pos_iff (E := TangentSpace I x →L[ℝ] ℝ)).2 hξ
  have h := (hP.sectionPrincipalSymbol_apply hx ξ v).symm.trans
    (hP'.sectionPrincipalSymbol_apply hx ξ v)
  exact mul_right_cancel₀ (pow_pos hξ 2).ne' (neg_inj.1 (smul_left_injective ℝ hv h))

/-- *Operators of Laplace type are elliptic*: at every nonzero covector {lean}`ξ` at an interior
point, the principal symbol $`-(c \|\xi\|^2) \operatorname{Id}` is bijective. -/
theorem IsSectionLaplaceType.sectionPrincipalSymbol_bijective (hP : IsSectionLaplaceType P c)
    {x : M} (hx : I.IsInteriorPoint x) {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Bijective (sectionPrincipalSymbol I hx P ξ) := by
  have hξ := (norm_pos_iff (E := TangentSpace I x →L[ℝ] ℝ)).2 hξ
  have hc : -(c * ‖ξ‖ ^ 2) ≠ 0 := neg_ne_zero.2 (mul_pos hP.pos (pow_pos hξ 2)).ne'
  rw [hP.sectionPrincipalSymbol_eq hx]
  exact ⟨fun v w h ↦ smul_right_injective (V x) hc h, fun v ↦ ⟨(-(c * ‖ξ‖ ^ 2))⁻¹ • v, by
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩⟩

section Comp

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W I]

/-- If $`Q \circ P` is of Laplace type, for operators $`P : \Gamma(V) \to \Gamma(W)` and
$`Q : \Gamma(W) \to \Gamma(V)` of order at most one, then the principal symbol of {lean}`P` is
injective at every nonzero covector: composed with that of {lean}`Q` it is the bijection
$`-(c \|\xi\|^2) \operatorname{Id}`. -/
theorem IsSectionLaplaceType.sectionPrincipalSymbol_injective_of_comp
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯} {Q : Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ 1)
    (hQ : Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ 1)
    (hQP : IsSectionLaplaceType ⟨Q ∘ₗ P, comp_mem_differentialOperators hQ hP⟩ c)
    {x : M} (hx : I.IsInteriorPoint x) {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Injective (sectionPrincipalSymbol I hx ⟨P, hP⟩ ξ) := by
  have h := hQP.sectionPrincipalSymbol_bijective hx hξ
  rw [sectionPrincipalSymbol_comp hx ⟨Q, hQ⟩ ⟨P, hP⟩, LinearMap.coe_comp] at h
  exact h.injective.of_comp

/-- If $`Q \circ P` is of Laplace type, for operators $`P : \Gamma(V) \to \Gamma(W)` and
$`Q : \Gamma(W) \to \Gamma(V)` of order at most one, then the principal symbol of {lean}`Q` is
surjective at every nonzero covector: composed with that of {lean}`P` it is the bijection
$`-(c \|\xi\|^2) \operatorname{Id}`. -/
theorem IsSectionLaplaceType.sectionPrincipalSymbol_surjective_of_comp
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯} {Q : Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ 1)
    (hQ : Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ 1)
    (hQP : IsSectionLaplaceType ⟨Q ∘ₗ P, comp_mem_differentialOperators hQ hP⟩ c)
    {x : M} (hx : I.IsInteriorPoint x) {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Surjective (sectionPrincipalSymbol I hx ⟨Q, hQ⟩ ξ) := by
  have h := hQP.sectionPrincipalSymbol_bijective hx hξ
  rw [sectionPrincipalSymbol_comp hx ⟨Q, hQ⟩ ⟨P, hP⟩, LinearMap.coe_comp] at h
  exact h.surjective.of_comp

end Comp

/-- *Commutators with an operator of Laplace type lose one order.* On a boundaryless manifold, if
{lean}`P` is of Laplace type, then for every operator {lean}`D` of order at most {lean}`k` on the
smooth sections of {lean}`V`, the commutator
{lean}`⁅(P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯), (D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)⁆` has order
at most $`k + 1` rather than $`k + 2`, since the principal symbol
$`-(c \|\xi\|^2) \operatorname{Id}` of {lean}`P` commutes with every endomorphism.
-/
theorem IsSectionLaplaceType.lie_mem_differentialOperators [BoundarylessManifold I M]
    (hP : IsSectionLaplaceType P c) {k : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ k) :
    ⁅(P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯), (D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)⁆ ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (k + 1) :=
  lie_mem_differentialOperators_of_forall_sectionPrincipalSymbol_eq_smul_id (by omega)
    (fun _ ξ ↦ ⟨_, hP.sectionPrincipalSymbol_eq _ ξ⟩) D

/-- *Restriction to open subsets.* For the Riemannian metric that an open subset {lean}`U` inherits
from {lean}`M`, the restriction to {lean}`U` of an operator of Laplace type with constant {lean}`c`
is of Laplace type with constant {lean}`c`. -/
theorem IsSectionLaplaceType.restrictSectionDifferentialOperators (hP : IsSectionLaplaceType P c)
    (U : Opens M) : IsSectionLaplaceType (U.restrictSectionDifferentialOperators 2 P) c := by
  refine ⟨hP.pos, fun x hx ξ ↦ ?_⟩
  have hx' : I.IsInteriorPoint (x : M) := I.isInteriorPoint_iff_isInteriorPoint_val.mp hx
  -- Write `ξ` as `η ∘ ι` for the identification `ι : T_x U ≃ T_x M` of the tangent spaces, which
  -- is a linear isometric equivalence for the inherited metric, so `η` has the norm of `ξ`.
  conv_lhs => rw [← Manifold.comp_tangentSpaceOpenEquiv_symm_comp x ξ]
  rw [sectionPrincipalSymbol_restrictSectionDifferentialOperators hx',
    hP.sectionPrincipalSymbol_eq hx', Manifold.opNorm_comp_tangentSpaceOpenEquiv_symm]
  -- The identity of the fibre of `V` over `x` is that of the fibre of `V|_U`.
  rfl

/-! ### Operators with the double commutators of a Laplacian -/

section DoubleCommutator

variable {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- An operator whose double commutators with multiplication by smooth functions $`f` and $`g` are
multiplication by $`-2 \langle \operatorname{grad} f, \operatorname{grad} g \rangle` is a
differential operator of order at most two. -/
theorem mem_differentialOperators_two_of_smulCommutator_smulCommutator
    (hP : ∀ (f g : C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F, V⟯) (x : M),
      smulCommutator ℝ g (smulCommutator ℝ f P) s x =
        -(2 * ⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫) • s x) :
    P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ 2 := by
  refine mem_differentialOperators_succ_iff.2 fun f ↦ mem_differentialOperators_succ_iff.2
    fun g ↦ mem_differentialOperators_zero_iff.2 fun a s ↦ ContMDiffSection.ext fun x ↦ ?_
  simp only [hP, ContMDiffSection.smul_apply, smul_comm (a x)]

/-- An operator whose double commutators with multiplication by smooth functions $`f` and $`g` are
multiplication by $`-2 \langle \operatorname{grad} f, \operatorname{grad} g \rangle` has geometric
principal symbol $`\xi \mapsto -\|\xi\|^2 \operatorname{Id}`, the norm being the one the metric
induces on $`T_x\cdot M`. -/
theorem sectionPrincipalSymbol_of_smulCommutator_smulCommutator
    (hP : ∀ (f g : C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F, V⟯) (x : M),
      smulCommutator ℝ g (smulCommutator ℝ f P) s x =
        -(2 * ⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫) • s x)
    {x : M} (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    sectionPrincipalSymbol I hx
        ⟨P, mem_differentialOperators_two_of_smulCommutator_smulCommutator hP⟩ ξ =
      -(‖ξ‖ ^ 2) • LinearMap.id := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := F) (V := V) ∞ x v
  rw [ContMDiffSection.evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv, pow_two,
    mul_apply_eq_comp, hP, real_inner_self_eq_norm_sq, Manifold.norm_mgradient_eq_norm_mvfderiv,
    Nat.factorial_two, LinearMap.smul_apply, LinearMap.id_apply]
  module

/-- An operator whose double commutators with multiplication by smooth functions $`f` and $`g` are
multiplication by $`-2 \langle \operatorname{grad} f, \operatorname{grad} g \rangle` is of Laplace
type with constant $`1`. -/
theorem isSectionLaplaceType_of_smulCommutator_smulCommutator
    (hP : ∀ (f g : C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F, V⟯) (x : M),
      smulCommutator ℝ g (smulCommutator ℝ f P) s x =
        -(2 * ⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫) • s x) :
    IsSectionLaplaceType ⟨P, mem_differentialOperators_two_of_smulCommutator_smulCommutator hP⟩ 1 :=
  isSectionLaplaceType_iff.2 ⟨one_pos, fun _ hx ξ ↦ by
    rw [sectionPrincipalSymbol_of_smulCommutator_smulCommutator hP hx, one_mul]⟩

end DoubleCommutator

end TauCeti
