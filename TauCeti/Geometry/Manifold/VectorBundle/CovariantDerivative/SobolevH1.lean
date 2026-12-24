/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
public import TauCeti.MeasureTheory.Function.LpSection.Dense
public import TauCeti.MeasureTheory.Function.LpSection.RestrictScalars
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.MeasureTheory.Integral.ContinuousMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The Sobolev space $`H^1` of sections of a vector bundle with a connection

Let $`V` be a smooth real vector bundle of finite rank with a smooth fibre metric over a compact
manifold $`M` with a smooth Riemannian metric and its Riemannian volume $`dV`, and let $`\nabla` be
a smooth connection on $`V`. The Sobolev space $`H^1(V)` ({forward}`CovariantDerivative.SobolevH1`
of the connection ∇) is the completion of the smooth sections of $`V` for the inner product

$`\langle \sigma, \tau \rangle_{H^1} = \int \langle \sigma, \tau \rangle \, dV + \int \langle \nabla\sigma, \nabla\tau \rangle \, dV`,

where $`\langle \nabla\sigma, \nabla\tau \rangle` is the pointwise Hilbert–Schmidt inner product of
the covariant derivatives ({name}`CovariantDerivative.innerCovariantDerivative`). It is a real
Hilbert space in which the smooth sections are dense
({forward}`CovariantDerivative.SobolevH1.denseRange_ofSmooth`) and embed injectively
({forward}`CovariantDerivative.SobolevH1.ofSmooth_injective`). It is the analogue for sections of a
bundle of the space
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1")}`TauCeti.Manifold.SobolevH1` of
functions.

A linear map $`L` from the smooth sections to a Banach space with
$`\|L \sigma\| \le C \|\sigma\|_{H^1}` extends uniquely to a continuous linear map on $`H^1(V)`: it
is Mathlib's {name}`LinearMap.extendOfNorm` applied to $`L` along the dense inclusion
{forward}`CovariantDerivative.SobolevH1.ofSmooth` of the connection ∇, with
{name}`LinearMap.extendOfNorm_eq`, {name}`LinearMap.extendOfNorm_unique` and
{name}`LinearMap.norm_extendOfNorm_apply_le`. In particular the inclusion of the smooth sections
into the space $`L^2(V)` of square-integrable sections ({name}`TauCeti.LpSection`) does not increase
norms, so it extends to a continuous linear map
{forward}`CovariantDerivative.SobolevH1.toLp` $`: H^1(V) \to L^2(V)`, the value of an element of
$`H^1(V)`. Its
range is dense, since the smooth sections are dense in $`L^2(V)`
({forward}`CovariantDerivative.SobolevH1.denseRange_toLp`).

The *energy form* {forward}`CovariantDerivative.SobolevH1.energyForm` is the continuous bilinear
form $`\langle w, v \rangle_{H^1} - \langle w, v \rangle_{L^2}` on $`H^1(V)`, the shift by $`-1` of
the $`H^1` inner product along {forward (full := CovariantDerivative.SobolevH1.toLp)}`toLp`
({name}`ContinuousLinearMap.shiftedForm`). It extends
$`\int \langle \nabla\sigma, \nabla\tau \rangle \, dV` from smooth sections, and it is symmetric and
nonnegative, so that $`H^1(V)` with its value map and its energy form is the setting in which the
rough Laplacian $`\nabla^*\nabla` is realized as a self-adjoint operator on $`L^2(V)`.

When $`M` has no boundary and $`\nabla` is compatible with the metric, the energy identity
$`\int \langle \nabla^*\nabla \varphi, \sigma \rangle \, dV = \int \langle \nabla\varphi, \nabla\sigma \rangle \, dV`
for smooth sections ({name}`CovariantDerivative.IsMetricCompatible.integral_inner_roughLaplacian`)
extends by continuity to *Green's identity* on $`H^1(V)`: for $`w \in H^1(V)` and a smooth section
$`\varphi`,

$`\langle w, \varphi \rangle_{H^1} = \langle w, \varphi + \nabla^*\nabla \varphi \rangle_{L^2}`

({forward}`CovariantDerivative.SobolevH1.inner_ofSmooth_right`), where $`\nabla^*\nabla` is the
rough Laplacian built with the Levi-Civita connection
({name}`CovariantDerivative.smoothRoughLaplacian`). Consequently an element of $`H^1(V)` with value
zero is orthogonal to the dense set of smooth sections, so
{forward (full := CovariantDerivative.SobolevH1.toLp)}`toLp` is injective
({forward}`CovariantDerivative.SobolevH1.toLp_injective`), and $`H^1(V)` is a subspace of $`L^2(V)`.

## Main definitions

* {forward}`CovariantDerivative.SobolevH1` of the connection ∇: the Sobolev space $`H^1(V)`, with
  {forward}`CovariantDerivative.SobolevH1.ofSmooth` the inclusion of the smooth sections.
* {forward}`CovariantDerivative.SobolevH1.toLp`: the value map $`H^1(V) \to L^2(V)`.
* {forward}`CovariantDerivative.SobolevH1.energyForm`: the energy form
  $`\int \langle \nabla w, \nabla v \rangle \, dV`.

## Main results

* {forward}`CovariantDerivative.SobolevH1.inner_ofSmooth`: the $`H^1` inner product of smooth
  sections.
* {forward}`CovariantDerivative.SobolevH1.ofSmooth_injective`: smooth sections embed into $`H^1(V)`.
* {forward}`CovariantDerivative.SobolevH1.inner_toLp_ofSmooth`: the $`L^2` inner product of their
  values.
* {forward}`CovariantDerivative.SobolevH1.energyForm_ofSmooth`: the energy form of smooth sections
  is $`\int \langle \nabla\sigma, \nabla\tau \rangle \, dV`; it is symmetric
  ({forward}`CovariantDerivative.SobolevH1.energyForm_comm`) and nonnegative
  ({forward}`CovariantDerivative.SobolevH1.energyForm_self_nonneg`).
* {forward}`CovariantDerivative.SobolevH1.denseRange_toLp`: the values of $`H^1(V)` are dense in
  $`L^2(V)`.
* {forward}`CovariantDerivative.SobolevH1.inner_ofSmooth_right`: Green's identity.
* {forward}`CovariantDerivative.SobolevH1.energyForm_ofSmooth_right`: the energy form against a
  smooth section $`\varphi` is the $`L^2` pairing with $`\nabla\cdot\nabla \varphi`.
* {forward}`CovariantDerivative.SobolevH1.toLp_injective`: the value map is injective.
* {forward}`CovariantDerivative.SobolevH1.toLp_ofSmooth_eq_complexToReal`: for a complex bundle, the
  value in the real $`L^2(V)` of a smooth section is its class in the complex $`L^2(V)`.

## Implementation notes

The pre-completion inner product space {forward}`CovariantDerivative.PreSobolevH1` of the connection
∇, a type synonym of the smooth sections carrying the $`H^1` inner product of $`\nabla` before
taking the completion, follows the pattern of
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1")}`TauCeti.Manifold.PreSobolevH1`
and of Mathlib's
{name (scope := "Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal")}`PositiveLinearMap.PreGNS`.

## References

* H. B. Lawson, Jr. and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter III, §2 (Sobolev spaces of sections defined through a connection).
* E. Hebey, _Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities_, Courant Lecture
  Notes 5 (1999), §2.1.
-/

public section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- The smooth sections of {lean}`V`, as the space on which the $`H^1` inner product of the
connection $`\nabla` is defined before completion. -/
def PreSobolevH1 (_cov : CovariantDerivative I F V) : Type _ := Cₛ^∞⟮I; F, V⟯

variable (cov : CovariantDerivative I F V)

instance : AddCommGroup cov.PreSobolevH1 := inferInstanceAs (AddCommGroup Cₛ^∞⟮I; F, V⟯)

instance : Module ℝ cov.PreSobolevH1 := inferInstanceAs (Module ℝ Cₛ^∞⟮I; F, V⟯)

namespace PreSobolevH1

/-- A smooth section, as an element of {name}`PreSobolevH1`. -/
def toPreSobolevH1 : Cₛ^∞⟮I; F, V⟯ ≃ₗ[ℝ] cov.PreSobolevH1 := LinearEquiv.refl ℝ _

/-- An element of {name}`PreSobolevH1`, as a smooth section. -/
def ofPreSobolevH1 : cov.PreSobolevH1 ≃ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ := (toPreSobolevH1 cov).symm

@[simp]
theorem toPreSobolevH1_ofPreSobolevH1 (u : cov.PreSobolevH1) :
    toPreSobolevH1 cov (ofPreSobolevH1 cov u) = u :=
  (rfl)

@[simp]
theorem ofPreSobolevH1_toPreSobolevH1 (u : Cₛ^∞⟮I; F, V⟯) :
    ofPreSobolevH1 cov (toPreSobolevH1 cov u) = u :=
  (rfl)

end PreSobolevH1

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V]

/-- A smooth metric on the tangent bundle is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceSobolevH1 :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

namespace PreSobolevH1

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [ContMDiffCovariantDerivative cov ∞]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ContMDiffCovariantDerivative cov ∞] in
/-- The fibre inner product of two smooth sections is continuous. -/
private theorem continuous_inner (u v : Cₛ^∞⟮I; F, V⟯) : Continuous fun x ↦ ⟪u x, v x⟫_ℝ :=
  u.contMDiff.continuous.inner_bundle v.contMDiff.continuous

omit [IsContinuousRiemannianBundle F V] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The pointwise inner product $`\langle \nabla u, \nabla v \rangle` of two smooth sections is
continuous. -/
private theorem continuous_innerCovariantDerivative (u v : Cₛ^∞⟮I; F, V⟯) :
    Continuous (cov.innerCovariantDerivative u v) :=
  (cov.contMDiff_innerCovariantDerivative u.contMDiff v.contMDiff).continuous

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The integral $`\int \langle u, w \rangle \, dV` of two smooth sections is additive in {lean}`u`.
-/
private theorem integral_inner_add_left (u v w : Cₛ^∞⟮I; F, V⟯) :
    ∫ x, ⟪(u + v : Cₛ^∞⟮I; F, V⟯) x, w x⟫_ℝ ∂riemannianVolume I M =
      ∫ x, ⟪u x, w x⟫_ℝ ∂riemannianVolume I M + ∫ x, ⟪v x, w x⟫_ℝ ∂riemannianVolume I M := by
  simp only [ContMDiffSection.coe_add, Pi.add_apply, inner_add_left]
  exact integral_add (continuous_inner u w).integrable_of_compactSpace
    (continuous_inner v w).integrable_of_compactSpace

omit [IsContinuousRiemannianBundle F V] in
/-- The integral $`\int \langle \nabla u, \nabla w \rangle \, dV` of two smooth sections is additive
in {lean}`u`. -/
private theorem integral_innerCovariantDerivative_add_left (u v w : Cₛ^∞⟮I; F, V⟯) :
    ∫ x, cov.innerCovariantDerivative ⇑(u + v : Cₛ^∞⟮I; F, V⟯) w x ∂riemannianVolume I M =
      ∫ x, cov.innerCovariantDerivative u w x ∂riemannianVolume I M +
        ∫ x, cov.innerCovariantDerivative v w x ∂riemannianVolume I M := by
  rw [← integral_add (continuous_innerCovariantDerivative cov u w).integrable_of_compactSpace
    (continuous_innerCovariantDerivative cov v w).integrable_of_compactSpace]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  rw [ContMDiffSection.coe_add]
  exact cov.innerCovariantDerivative_add_left ((u.contMDiff x).mdifferentiableAt (by simp))
    ((v.contMDiff x).mdifferentiableAt (by simp))

/-- The $`H^1` pre-inner product
$`\int \langle u, v \rangle \, dV + \int \langle \nabla u, \nabla v \rangle \, dV` on smooth
sections. -/
abbrev preInner : PreInnerProductSpace.Core ℝ cov.PreSobolevH1 where
  inner u v := ∫ x, ⟪ofPreSobolevH1 cov u x, ofPreSobolevH1 cov v x⟫_ℝ ∂riemannianVolume I M +
    ∫ x, cov.innerCovariantDerivative (ofPreSobolevH1 cov u) (ofPreSobolevH1 cov v) x
      ∂riemannianVolume I M
  conj_inner_symm u v := by
    simp only [conj_trivial, real_inner_comm (ofPreSobolevH1 cov u _),
      cov.innerCovariantDerivative_comm (ofPreSobolevH1 cov u)]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact add_nonneg (integral_nonneg fun x ↦ real_inner_self_nonneg)
      (cov.integral_innerCovariantDerivative_self_nonneg _ _)
  add_left u v w := by
    simp only [map_add, integral_inner_add_left, integral_innerCovariantDerivative_add_left]
    ring
  smul_left u v r := by
    have h (x : M) : cov.innerCovariantDerivative (r • ⇑(ofPreSobolevH1 cov u))
        (ofPreSobolevH1 cov v) x =
        r * cov.innerCovariantDerivative (ofPreSobolevH1 cov u) (ofPreSobolevH1 cov v) x :=
      cov.innerCovariantDerivative_const_smul_left r
        (((ofPreSobolevH1 cov u).contMDiff x).mdifferentiableAt (by simp))
    simp only [map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, real_inner_smul_left, h,
      conj_trivial, integral_const_mul]
    ring

instance : SeminormedAddCommGroup cov.PreSobolevH1 :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preInner cov)

instance : InnerProductSpace ℝ cov.PreSobolevH1 :=
  InnerProductSpace.ofCore (preInner cov)

/-- The $`H^1` inner product of two smooth sections. -/
theorem inner_toPreSobolevH1 (u v : Cₛ^∞⟮I; F, V⟯) :
    ⟪toPreSobolevH1 cov u, toPreSobolevH1 cov v⟫_ℝ =
      ∫ x, ⟪u x, v x⟫_ℝ ∂riemannianVolume I M +
        ∫ x, cov.innerCovariantDerivative u v x ∂riemannianVolume I M :=
  (rfl)

end PreSobolevH1

open PreSobolevH1

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [ContMDiffCovariantDerivative cov ∞]

/-- The *Sobolev space* $`H^1(V)` of a smooth connection $`\nabla` on a vector bundle with a fibre
metric over a compact Riemannian manifold: the completion of the smooth sections of {lean}`V` for
the inner product
$`\langle \sigma, \tau \rangle_{H^1} = \int \langle \sigma, \tau \rangle \, dV + \int \langle \nabla\sigma, \nabla\tau \rangle \, dV`.
-/
abbrev SobolevH1 := UniformSpace.Completion cov.PreSobolevH1

namespace SobolevH1

/-- The inclusion of the smooth sections into $`H^1(V)`. -/
def ofSmooth : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] cov.SobolevH1 :=
  UniformSpace.Completion.toComplL.toLinearMap ∘ₗ (toPreSobolevH1 cov).toLinearMap

/-- A smooth section in $`H^1(V)` is the image of its copy in the pre-completion space. -/
theorem ofSmooth_apply (u : Cₛ^∞⟮I; F, V⟯) :
    ofSmooth cov u = ((toPreSobolevH1 cov u : cov.PreSobolevH1) : cov.SobolevH1) :=
  (rfl)

/-- *The $`H^1` inner product of smooth sections.* -/
@[simp]
theorem inner_ofSmooth (u v : Cₛ^∞⟮I; F, V⟯) :
    ⟪ofSmooth cov u, ofSmooth cov v⟫_ℝ =
      ∫ x, ⟪u x, v x⟫_ℝ ∂riemannianVolume I M +
        ∫ x, cov.innerCovariantDerivative u v x ∂riemannianVolume I M := by
  rw [ofSmooth_apply, ofSmooth_apply, UniformSpace.Completion.inner_coe, inner_toPreSobolevH1]

/-- The squared $`H^1` norm of a smooth section is $`\int |u|^2 \, dV + \int |\nabla u|^2 \, dV`. -/
theorem norm_ofSmooth_sq (u : Cₛ^∞⟮I; F, V⟯) :
    ‖ofSmooth cov u‖ ^ 2 =
      ∫ x, ‖u x‖ ^ 2 ∂riemannianVolume I M +
        ∫ x, cov.innerCovariantDerivative u u x ∂riemannianVolume I M := by
  rw [← real_inner_self_eq_norm_sq, inner_ofSmooth]
  simp only [real_inner_self_eq_norm_sq]

/-- The smooth sections are dense in $`H^1(V)`. -/
theorem denseRange_ofSmooth : DenseRange (ofSmooth cov) :=
  UniformSpace.Completion.denseRange_coe.comp (toPreSobolevH1 cov).surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

variable {cov}

/-- *Induction principle for $`H^1(V)`.* A closed property of elements of $`H^1(V)` that holds for
all smooth sections holds everywhere. -/
@[elab_as_elim]
theorem induction_on {p : cov.SobolevH1 → Prop} (w : cov.SobolevH1) (hp : IsClosed {w | p w})
    (h : ∀ u : Cₛ^∞⟮I; F, V⟯, p (ofSmooth cov u)) : p w :=
  (denseRange_ofSmooth cov).induction_on w hp h

/-! ### The value in $`L^2` -/

variable [SecondCountableTopology M] [FiniteDimensional ℝ F]

/-- The class in $`L^2(V)` of a smooth section. -/
private def smoothToLp : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] LpSection ℝ F V 2 (riemannianVolume I M) where
  toFun u := LpSection.ofCompactlySupported ℝ I 2 (riemannianVolume I M)
    ⟨u, by simp⟩
  map_add' u v := map_add (LpSection.ofCompactlySupported ℝ I 2 (riemannianVolume I M))
    ⟨u, by simp⟩ ⟨v, by simp⟩
  map_smul' c u := by
    simpa using LpSection.ofCompactlySupported_smul (𝕜 := ℝ) (p := 2) (μ := riemannianVolume I M) c
      ⟨u, by simp⟩

omit [IsContMDiffRiemannianBundle I ∞ F V] [FiniteDimensional ℝ F] in
private theorem smoothToLp_apply (u : Cₛ^∞⟮I; F, V⟯) :
    smoothToLp u = LpSection.ofCompactlySupported ℝ I 2 (riemannianVolume I M)
      ⟨u, by simp⟩ :=
  (rfl)

omit [FiniteDimensional ℝ F] in
variable (cov) in
/-- The class in $`L^2(V)` of a smooth section has norm at most its $`H^1` norm. -/
private theorem norm_smoothToLp_le (u : Cₛ^∞⟮I; F, V⟯) : ‖smoothToLp u‖ ≤ 1 * ‖ofSmooth cov u‖ := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_ofSmooth, smoothToLp_apply,
    LpSection.inner_ofCompactlySupported]
  exact le_add_of_nonneg_right (cov.integral_innerCovariantDerivative_self_nonneg _ _)

variable (cov) in
/-- The *value* of an element of $`H^1(V)` in $`L^2(V)`: the continuous extension
({name}`LinearMap.extendOfNorm`) of the inclusion of the smooth sections into $`L^2(V)` along the
dense inclusion {name}`ofSmooth`. -/
def toLp : cov.SobolevH1 →L[ℝ] LpSection ℝ F V 2 (riemannianVolume I M) :=
  smoothToLp.extendOfNorm (ofSmooth cov)

/-- The value of a smooth section in $`L^2(V)` is its class. -/
theorem toLp_ofSmooth (u : Cₛ^∞⟮I; F, V⟯) :
    toLp cov (ofSmooth cov u) = LpSection.ofCompactlySupported ℝ I 2 (riemannianVolume I M)
      ⟨u, by simp⟩ :=
  (LinearMap.extendOfNorm_eq (denseRange_ofSmooth cov) ⟨1, norm_smoothToLp_le cov⟩ u).trans
    (smoothToLp_apply u)

/-- The value of a smooth section in $`L^2(V)` is almost everywhere equal to the section. -/
theorem toLp_ofSmooth_ae_eq (u : Cₛ^∞⟮I; F, V⟯) :
    ∀ᵐ x ∂riemannianVolume I M, toLp cov (ofSmooth cov u) x = u x := by
  rw [toLp_ofSmooth]
  exact LpSection.coeFn_ofCompactlySupported _

/-- The $`L^2` inner product of the values of two smooth sections is
$`\int \langle u, v \rangle \, dV`. -/
@[simp]
theorem inner_toLp_ofSmooth (u v : Cₛ^∞⟮I; F, V⟯) :
    ⟪toLp cov (ofSmooth cov u), toLp cov (ofSmooth cov v)⟫_ℝ =
      ∫ x, ⟪u x, v x⟫_ℝ ∂riemannianVolume I M := by
  rw [toLp_ofSmooth, toLp_ofSmooth, LpSection.inner_ofCompactlySupported]

/-- *Smooth sections embed into $`H^1(V)`.* Two smooth sections with the same image in $`H^1(V)`
have the same class in $`L^2(V)`, hence agree, since the Riemannian volume charges every nonempty
open set. -/
theorem ofSmooth_injective : Function.Injective (ofSmooth cov) := fun u v huv ↦ by
  have h := congrArg (toLp cov) huv
  rw [toLp_ofSmooth, toLp_ofSmooth] at h
  exact congrArg Subtype.val (LpSection.ofCompactlySupported_injective h)

/-- A smooth section is zero in $`H^1(V)` if and only if it is zero. -/
@[simp]
theorem ofSmooth_eq_zero_iff {u : Cₛ^∞⟮I; F, V⟯} : ofSmooth cov u = 0 ↔ u = 0 :=
  map_eq_zero_iff _ ofSmooth_injective

/-- The value map does not increase norms: $`\|w\|_{L^2} \le \|w\|_{H^1}`. -/
theorem norm_toLp_le (w : cov.SobolevH1) : ‖toLp cov w‖ ≤ ‖w‖ := by
  simpa only [one_mul, toLp] using
    LinearMap.norm_extendOfNorm_apply_le (denseRange_ofSmooth cov) 1 (norm_smoothToLp_le cov) w

/-- *The values of $`H^1(V)` are dense in $`L^2(V)`*, since the smooth sections are. -/
theorem denseRange_toLp [T2Space M] [ContMDiffVectorBundle ∞ F V I] : DenseRange (toLp cov) := by
  refine (LpSection.denseRange_ofCompactlySupported (𝕜 := ℝ) (I := I) (F := F) (E := V)
    (p := 2) (μ := riemannianVolume I M) ENNReal.ofNat_ne_top).mono ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨ofSmooth cov u, toLp_ofSmooth (u : Cₛ^∞⟮I; F, V⟯)⟩

/-! ### The energy form -/

/-- The *energy form* $`Q(w, v) = \langle w, v \rangle_{H^1} - \langle w, v \rangle_{L^2}` on
$`H^1(V)`, the shift by $`-1` of the $`H^1` inner product along the value map
({name}`ContinuousLinearMap.shiftedForm`): the continuous extension of
$`\int \langle \nabla\sigma, \nabla\tau \rangle \, dV` from smooth sections
({forward}`CovariantDerivative.SobolevH1.energyForm_ofSmooth`). -/
def energyForm : cov.SobolevH1 →L[ℝ] cov.SobolevH1 →L[ℝ] ℝ :=
  (toLp cov).shiftedForm (innerSL ℝ) (-1)

/-- Unfolding lemma for {name}`CovariantDerivative.SobolevH1.energyForm`. -/
theorem energyForm_apply (w v : cov.SobolevH1) :
    energyForm w v = ⟪w, v⟫_ℝ - ⟪toLp cov w, toLp cov v⟫_ℝ := by
  rw [energyForm, ContinuousLinearMap.shiftedForm_apply, innerSL_apply_apply,
    RCLike.ofReal_real_eq_id, id, neg_one_mul, sub_eq_add_neg]

/-- The energy form of two smooth sections is
$`\int \langle \nabla\sigma, \nabla\tau \rangle \, dV`. -/
@[simp]
theorem energyForm_ofSmooth (u v : Cₛ^∞⟮I; F, V⟯) :
    energyForm (ofSmooth cov u) (ofSmooth cov v) =
      ∫ x, cov.innerCovariantDerivative u v x ∂riemannianVolume I M := by
  rw [energyForm_apply, inner_ofSmooth, inner_toLp_ofSmooth, add_sub_cancel_left]

/-- The energy form is symmetric. -/
theorem energyForm_comm (w v : cov.SobolevH1) : energyForm w v = energyForm v w := by
  rw [energyForm_apply, energyForm_apply, real_inner_comm, real_inner_comm (toLp cov w)]

/-- The energy form is nonnegative on the diagonal. -/
theorem energyForm_self_nonneg (w : cov.SobolevH1) : 0 ≤ energyForm w w := by
  induction w using induction_on with
  | hp => exact isClosed_le continuous_const (by fun_prop)
  | h u =>
    exact (energyForm_ofSmooth u u).ge.trans'
      (cov.integral_innerCovariantDerivative_self_nonneg _ _)

/-- The squared $`H^1` norm is the energy plus the squared $`L^2` norm. -/
theorem norm_sq_eq_energyForm_add (w : cov.SobolevH1) :
    ‖w‖ ^ 2 = energyForm w w + ‖toLp cov w‖ ^ 2 := by
  rw [energyForm_apply, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    sub_add_cancel]

/-! ### Green's identity -/

section Green

variable [I.Boundaryless] [T2Space M] [ContMDiffVectorBundle ∞ F V I]

/-- *Green's identity on $`H^1(V)`.* For a metric connection $`\nabla` on a bundle over a closed
manifold, $`w \in H^1(V)` and a smooth section {lean}`φ`,
$`\langle w, \varphi \rangle_{H^1} = \langle w, \varphi + \nabla^*\nabla \varphi \rangle_{L^2}`,
where $`\nabla^*\nabla` is the rough Laplacian built with the Levi-Civita connection. -/
theorem inner_ofSmooth_right (hcov : cov.IsMetricCompatible) (w : cov.SobolevH1)
    (φ : Cₛ^∞⟮I; F, V⟯) :
    ⟪w, ofSmooth cov φ⟫_ℝ = ⟪toLp cov w,
      toLp cov (ofSmooth cov (φ + cov.smoothRoughLaplacian (leviCivitaConnection I M) φ))⟫_ℝ := by
  refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  rw [inner_ofSmooth, map_add, map_add, inner_add_right, inner_toLp_ofSmooth,
    inner_toLp_ofSmooth, add_right_inj]
  -- The energy identity `∫ ⟪∇*∇ φ, u⟫ dV = ∫ ⟪∇φ, ∇u⟫ dV`, read with both pairings swapped.
  have h := hcov.integral_inner_roughLaplacian φ.contMDiff u.contMDiff
    isClosed_closure.isCompact
  simp only [smoothRoughLaplacian_apply]
  rw [integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _), h]
  exact integral_congr_ae (.of_forall fun x ↦ cov.innerCovariantDerivative_comm _ _ x)

/-- *The energy form against a smooth section.* For a metric connection $`\nabla` on a bundle over a
closed manifold, $`Q(w, \varphi) = \langle w, \nabla^*\nabla \varphi \rangle_{L^2}` for
$`w \in H^1(V)` and a smooth section {lean}`φ`. -/
theorem energyForm_ofSmooth_right (hcov : cov.IsMetricCompatible) (w : cov.SobolevH1)
    (φ : Cₛ^∞⟮I; F, V⟯) :
    energyForm w (ofSmooth cov φ) = ⟪toLp cov w,
      toLp cov (ofSmooth cov (cov.smoothRoughLaplacian (leviCivitaConnection I M) φ))⟫_ℝ := by
  rw [energyForm_apply, inner_ofSmooth_right hcov, map_add, map_add, inner_add_right,
    add_sub_cancel_left]

/-- *The value map is injective.* For a metric connection on a bundle over a closed manifold,
an element of $`H^1(V)` whose value in $`L^2(V)` vanishes is zero, so $`H^1(V)` is a subspace of
$`L^2(V)`. -/
theorem toLp_injective (hcov : cov.IsMetricCompatible) : Function.Injective (toLp cov) := by
  refine (injective_iff_map_eq_zero (toLp cov)).2 fun w hw ↦ ?_
  -- By Green's identity `w` is orthogonal to the dense set of smooth sections.
  refine (denseRange_ofSmooth cov).eq_zero_of_inner_left ℝ fun φ ↦ ?_
  rw [inner_ofSmooth_right hcov, hw, inner_zero_left]

/-- The value of $`w \in H^1(V)` in $`L^2(V)` vanishes exactly when {lean}`w` does. -/
theorem toLp_eq_zero_iff (hcov : cov.IsMetricCompatible) {w : cov.SobolevH1} :
    toLp cov w = 0 ↔ w = 0 :=
  (toLp_injective hcov).eq_iff' (map_zero _)

end Green

end SobolevH1

end CovariantDerivative

/-! ### Complex bundles -/

namespace CovariantDerivative.SobolevH1

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContinuousFiberNorm F V] {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

/-- A smooth metric on the tangent bundle is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceSobolevH1Complex :
    IsContinuousRiemannianBundle EM (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := EM) (V := fun x : M ↦ TangentSpace I x)

/-- The value in the real space $`L^2(V)` of a smooth section of a complex bundle {lean}`V`, read in
$`H^1(V)`, is its class in the complex space $`L^2(V)`. -/
theorem toLp_ofSmooth_eq_complexToReal
    (hV : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V x)
      IsContMDiffRiemannianBundle I ∞ F V)
    (u : Cₛ^∞⟮I; F, V⟯) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V x)
    haveI := hV
    haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := F) (V := V)
    toLp cov (ofSmooth cov u) = LpSection.complexToReal
      (ContMDiffSection.toLp 2 (riemannianVolume I M) u) := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V x)
  have := hV
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := F) (V := V)
  rw [toLp_ofSmooth, ContMDiffSection.toLp_apply, LpSection.complexToReal_ofCompactlySupported]

end CovariantDerivative.SobolevH1
