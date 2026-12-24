/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.L2
public import TauCeti.Geometry.Manifold.ContMDiffMap.L2
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.CompLp
import TauCeti.MeasureTheory.Function.Lp.RCLike
import scripts.DocRoles

set_option doc.verso true

/-!
# The domain of the Laplacian of a closed manifold is $`H^2`

Let $`M` be a closed manifold modelled on $`\mathbb{R}^n`, $`n \ne 0`, with a smooth Riemannian
metric and its Riemannian volume $`dV`. The nonnegative Laplacian
$`\Delta^+ = -\operatorname{div} \operatorname{grad}` has two self-adjoint realizations on
$`L^2(M)`:

* the *form realization* {name}`TauCeti.Manifold.SobolevH1.negLaplacian` on real $`L^2(M)`, the
  operator of the Dirichlet form $`D(u, v) = \int \langle \nabla u, \nabla v \rangle \, dV` on
  $`H^1(M)`, whose domain is the maximal weak domain
  $`\{u \in H^1(M) \mid v \mapsto D(u, v) \text{ is } L^2\text{-bounded}\}`;
* the *$`H^2` realization* {name}`TauCeti.chartSobolevRealization` of the complexified operator
  $`-\Delta`, an elliptic classical pseudodifferential operator of order $`2`, on complex $`L^2(M)`,
  whose domain is the Sobolev space $`H^2(M)` of a chart partition
  ({name}`TauCeti.chartSobolevSpace`).

This file shows that they are the same operator: a pair $`(f, g)` of real functions lies on the
graph of the form realization exactly when the pair of their complexifications lies on the graph of
the $`H^2` realization
({forward}`TauCeti.Manifold.SobolevH1.mem_graph_negLaplacian_iff_mem_graph_chartSobolevRealization`).
In particular the domain of $`\Delta^+` is exactly the set of real functions lying in $`H^2(M)`
({forward}`TauCeti.Manifold.SobolevH1.mem_domain_negLaplacian_iff_exists_chartSobolevToLp_eq`). On
complex functions, the $`H^2` realization is the complexification of the form realization: a pair
$`(u, w)` of complex functions lies on its graph exactly when the pairs of their real parts and of
their imaginary parts lie on the graph of the form realization
({forward}`TauCeti.Manifold.SobolevH1.mem_graph_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp`),
and a complex function lies in $`H^2(M)` exactly when its real and imaginary parts lie in the domain
of the form realization
({forward}`TauCeti.Manifold.SobolevH1.mem_domain_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp`).
Since composition with a Riemannian isometry commutes with taking real and imaginary parts
({name}`ContinuousLinearMap.compLp_compMeasurePreserving`), the naturality of $`\Delta^+` under
isometries transfers to the $`H^2` realization
({forward}`TauCeti.Manifold.SobolevH1.mem_graph_chartSobolevRealization_compMeasurePreserving_iff`,
{forward}`TauCeti.Manifold.SobolevH1.compMeasurePreserving_mem_domain_chartSobolevRealization_iff`).

## The argument

Both inclusions come from self-adjointness, together with elliptic regularity.

* If $`\Delta^+ f = g`, then $`f` is a weak solution of $`-\Delta f = g`: since $`\Delta^+` is
  symmetric and agrees with $`-\Delta` on smooth functions,
  $`\langle f, -\Delta v \rangle = \langle g, v \rangle` for every smooth $`v`. The same identity
  holds for the complexifications against complex smooth test functions, by splitting them into real
  and imaginary parts. Elliptic regularity for weak $`L^2` solutions
  ({name}`TauCeti.IsClassicalElliptic.exists_chartSobolevToLp_eq_of_forall_inner_eq`) puts $`f` in
  $`H^2(M)`, and since the $`H^2` realization is symmetric its value at $`f` is $`g`.
* Conversely let a complex function $`u` lie in $`H^2(M)`, with $`w` the value of the $`H^2`
  realization at $`u`. For every $`h` in the domain of $`\Delta^+`, the first step and the symmetry
  of the $`H^2` realization give $`\langle \Delta^+ h, u \rangle = \langle h, w \rangle`, whose real
  and imaginary parts read
  $`\langle \Delta^+ h, \operatorname{Re} u \rangle = \langle h, \operatorname{Re} w \rangle` and
  $`\langle \Delta^+ h, \operatorname{Im} u \rangle = \langle h, \operatorname{Im} w \rangle`. So
  $`\operatorname{Re} u` and $`\operatorname{Im} u` lie in the domain of the adjoint of $`\Delta^+`,
  with values $`\operatorname{Re} w` and $`\operatorname{Im} w`, and $`\Delta^+` is self-adjoint.

## Main results

* {forward}`TauCeti.Manifold.SobolevH1.mem_graph_negLaplacian_iff_mem_graph_chartSobolevRealization`:
  the form realization of $`\Delta^+` is the $`H^2` realization of $`-\Delta`, on real functions.
* {forward}`TauCeti.Manifold.SobolevH1.mem_domain_negLaplacian_iff_exists_chartSobolevToLp_eq`: the
  domain of $`\Delta^+` is $`H^2(M)`.
* {forward}`TauCeti.Manifold.SobolevH1.ofRealCLM_compLp_negLaplacian`: on its domain, the
  complexification of $`\Delta^+ f` is the value of the $`H^2` realization at the complexification
  of $`f`.
* {forward}`TauCeti.Manifold.SobolevH1.mem_graph_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp`,
  {forward}`TauCeti.Manifold.SobolevH1.mem_domain_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp`:
  the $`H^2` realization is the complexification of $`\Delta^+`, with its domain.
* {forward}`TauCeti.Manifold.SobolevH1.mem_graph_chartSobolevRealization_compMeasurePreserving_iff`,
  {forward}`TauCeti.Manifold.SobolevH1.compMeasurePreserving_mem_domain_chartSobolevRealization_iff`:
  a Riemannian isometry $`\Phi : M \to N` transports the $`H^2` realization on $`N` to that on $`M`,
  with its domain.

Along the way, the complexification of $`-\Delta`, an elliptic classical pseudodifferential operator
of order $`2`
({name}`TauCeti.complexifyLinearMap_neg_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators`,
{name}`TauCeti.isClassicalElliptic_complexifyLinearMap_neg_smoothLaplaceBeltrami`), is shown to be
formally self-adjoint for $`dV`
({forward}`TauCeti.integral_inner_complexifyLinearMap_neg_smoothLaplaceBeltrami`), so that its
$`H^2` realization is symmetric
({forward}`TauCeti.isFormalAdjoint_chartSobolevRealization_neg_smoothLaplaceBeltrami`), and in fact
self-adjoint ({forward}`TauCeti.isSelfAdjoint_chartSobolevRealization_neg_smoothLaplaceBeltrami`).
The same holds for the complexification of $`1 - \Delta`
({forward}`TauCeti.integral_inner_complexifyLinearMap_id_sub_smoothLaplaceBeltrami`,
{forward}`TauCeti.isSelfAdjoint_chartSobolevRealization_id_sub_smoothLaplaceBeltrami`).

## References

* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter I, §8 (elliptic operators on a compact manifold as self-adjoint operators in $`L^2`).
* T. Kato, _Perturbation Theory for Linear Operators_, Chapter VI, §2 (the operator of a closed
  form).
-/

public section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace Distributions

noncomputable section

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

namespace Manifold.SobolevH1

/-! ### Smooth functions -/

omit [T2Space M] in
/-- The complexification of the value in $`L^2` of a real smooth function {lean}`a` is the class of
the complex smooth function {lean}`a`. -/
theorem ofRealCLM_compLp_toLp_ofSmooth (a : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) :
    (RCLike.ofRealCLM (K := ℂ)).compLp (toLp (ofSmooth a)) =
      ContMDiffMap.toL2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) (ContMDiffMap.ofReal a) := by
  refine Lp.ext ?_
  rw [toLp_ofSmooth, ContMDiffMap.toL2_apply]
  filter_upwards [(RCLike.ofRealCLM (K := ℂ)).coeFn_compLp (p := 2)
      (ContinuousMap.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) ℝ
        (ContinuousMap.ofClass a)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
      (ContinuousMap.ofClass a),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
      (ContinuousMap.ofClass
        (ContMDiffMap.ofReal a : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯))]
    with x h₁ h₂ h₃
  rw [h₁, h₃, h₂]
  simp

omit [T2Space M] in
/-- The real part of the class in $`L^2(M)` of a complex smooth function {lean}`v` is the value of
the real part of {lean}`v`. -/
theorem reCLM_compLp_toL2 (v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (RCLike.reCLM (K := ℂ)).compLp
        (ContMDiffMap.toL2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) v) =
      toLp (ofSmooth (ContMDiffMap.re v)) := by
  refine Lp.ext ?_
  rw [toLp_ofSmooth, ContMDiffMap.toL2_apply]
  filter_upwards [(RCLike.reCLM (K := ℂ)).coeFn_compLp (p := 2)
      (ContinuousMap.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) ℂ
        (ContinuousMap.ofClass v)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
      (ContinuousMap.ofClass (ContMDiffMap.re v)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
      (ContinuousMap.ofClass v)]
    with x h₁ h₂ h₃
  rw [h₁, h₃, h₂]
  simp

omit [T2Space M] in
/-- The class of a complex smooth function {lean}`u` is the complexification of the value of its
real part plus $`i` times the complexification of the value of its imaginary part. -/
theorem toL2_eq_ofRealCLM_compLp_add
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContMDiffMap.toL2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) u =
      (RCLike.ofRealCLM (K := ℂ)).compLp (toLp (ofSmooth (ContMDiffMap.re u))) +
        Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLp (toLp (ofSmooth (ContMDiffMap.im u))) := by
  conv_lhs => rw [← ContMDiffMap.ofReal_re_add_I_smul_im u]
  rw [map_add, map_smul, ofRealCLM_compLp_toLp_ofSmooth, ofRealCLM_compLp_toLp_ofSmooth]

/-- The value of $`-\Delta a` in $`L^2`, for a real smooth {lean}`a`, is $`\Delta^+` applied to the
value of {lean}`a`. -/
theorem toLp_ofSmooth_neg_smoothLaplaceBeltrami
    (a : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) :
    toLp (ofSmooth ((-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) a)) =
      negLaplacian 𝓘(ℝ, CoordinateSpace n) M
        ⟨toLp (ofSmooth a), toLp_ofSmooth_mem_domain_negLaplacian a⟩ := by
  rw [negLaplacian_toLp_ofSmooth, LinearMap.neg_apply, map_neg, map_neg]

/-- *$`-\Delta` is symmetric on real smooth functions*, for the $`L^2` inner product of the
Riemannian volume. -/
private theorem inner_toLp_ofSmooth_neg_smoothLaplaceBeltrami
    (a b : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) :
    ⟪toLp (ofSmooth ((-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) a)),
        toLp (ofSmooth b)⟫_ℝ =
      ⟪toLp (ofSmooth a),
        toLp (ofSmooth ((-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) b))⟫_ℝ := by
  rw [toLp_ofSmooth_neg_smoothLaplaceBeltrami, toLp_ofSmooth_neg_smoothLaplaceBeltrami]
  exact (isSelfAdjoint_negLaplacian (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)).isFormalAdjoint
    _ ⟨_, toLp_ofSmooth_mem_domain_negLaplacian (I := 𝓘(ℝ, CoordinateSpace n)) b⟩

omit [T2Space M] in
/-- The class of the complexification of a real operator {lean}`D` applied to a complex smooth
function {lean}`u`, through the real and imaginary parts of {lean}`u`. -/
theorem toL2_complexifyLinearMap
    (D : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContMDiffMap.toL2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
        (ContMDiffMap.complexifyLinearMap D u) =
      (RCLike.ofRealCLM (K := ℂ)).compLp (toLp (ofSmooth (D (ContMDiffMap.re u)))) +
        Complex.I •
          (RCLike.ofRealCLM (K := ℂ)).compLp (toLp (ofSmooth (D (ContMDiffMap.im u)))) := by
  rw [ContMDiffMap.complexifyLinearMap_apply, map_add, map_smul,
    ofRealCLM_compLp_toLp_ofSmooth, ofRealCLM_compLp_toLp_ofSmooth]

omit [T2Space M] in
/-- *A real weak solution of $`-\Delta f = g` is a complex one.* If
$`\langle f, -\Delta a \rangle = \langle g, a \rangle` for every real smooth $`a`, then the
complexifications satisfy the same identity against every complex smooth function. -/
private theorem inner_ofRealCLM_compLp_toL2_complexifyLinearMap
    {f g : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)}
    (hfg : ∀ a, ⟪f, toLp (ofSmooth ((-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) a))⟫_ℝ =
      ⟪g, toLp (ofSmooth a)⟫_ℝ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⟪(RCLike.ofRealCLM (K := ℂ)).compLp f,
      ContMDiffMap.toL2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) u)⟫_ℂ =
      ⟪(RCLike.ofRealCLM (K := ℂ)).compLp g,
        ContMDiffMap.toL2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) u⟫_ℂ := by
  rw [toL2_complexifyLinearMap, toL2_eq_ofRealCLM_compLp_add u]
  simp only [inner_add_right, inner_smul_right, Lp.inner_ofRealCLM_compLp, hfg]

end Manifold.SobolevH1

/-! ### The complexified Laplace–Beltrami operator -/

open Manifold.SobolevH1 in
/-- *The complexification of $`-\Delta` is formally self-adjoint* for the Riemannian volume. -/
theorem integral_inner_complexifyLinearMap_neg_smoothLaplaceBeltrami
    (u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∫ x, ⟪ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) u x,
        v x⟫_ℂ ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M =
      ∫ x, ⟪u x,
        ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) v x⟫_ℂ
          ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M := by
  rw [← ContMDiffMap.inner_toL2, ← ContMDiffMap.inner_toL2,
    toL2_complexifyLinearMap, toL2_complexifyLinearMap, toL2_eq_ofRealCLM_compLp_add u,
    toL2_eq_ofRealCLM_compLp_add v]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Lp.inner_ofRealCLM_compLp, inner_toLp_ofSmooth_neg_smoothLaplaceBeltrami]

/-- *The complexification of $`1 - \Delta` is formally self-adjoint* for the Riemannian volume. -/
theorem integral_inner_complexifyLinearMap_id_sub_smoothLaplaceBeltrami
    (u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∫ x, ⟪ContMDiffMap.complexifyLinearMap
        (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) u x, v x⟫_ℂ
        ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M =
      ∫ x, ⟪u x, ContMDiffMap.complexifyLinearMap
        (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) v x⟫_ℂ
        ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M := by
  have h := integral_inner_complexifyLinearMap_neg_smoothLaplaceBeltrami (M := M) u v
  rw [← ContMDiffMap.inner_toL2, ← ContMDiffMap.inner_toL2] at h ⊢
  rw [sub_eq_add_neg, map_add, ContMDiffMap.complexifyLinearMap_id, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.id_apply, LinearMap.id_apply, map_add, map_add, inner_add_left,
    inner_add_right, h]

variable [NeZero n] {ι : Type*} [Fintype ι] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)

omit [NeZero n] in
/-- The $`H^2` realization of the complexification of $`-\Delta` is formally self-adjoint. -/
theorem isFormalAdjoint_chartSobolevRealization_neg_smoothLaplaceBeltrami :
    (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).IsFormalAdjoint
      (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two) :=
  isFormalAdjoint_chartSobolevRealization _ hc ψ hψ _ _
    complexifyLinearMap_neg_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators
    complexifyLinearMap_neg_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators
    integral_inner_complexifyLinearMap_neg_smoothLaplaceBeltrami

/-- *The $`H^2` realization of the complexification of $`-\Delta` is self-adjoint.* -/
theorem isSelfAdjoint_chartSobolevRealization_neg_smoothLaplaceBeltrami :
    IsSelfAdjoint (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
      (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
      zero_le_two) :=
  IsClassicalElliptic.isSelfAdjoint_chartSobolevRealization _ hc ψ hψ _
    isClassicalElliptic_complexifyLinearMap_neg_smoothLaplaceBeltrami
    integral_inner_complexifyLinearMap_neg_smoothLaplaceBeltrami

/-- *The $`H^2` realization of the complexification of $`1 - \Delta` is self-adjoint.* -/
theorem isSelfAdjoint_chartSobolevRealization_id_sub_smoothLaplaceBeltrami :
    IsSelfAdjoint (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
      (ContMDiffMap.complexifyLinearMap
        (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M)) zero_le_two) :=
  IsClassicalElliptic.isSelfAdjoint_chartSobolevRealization _ hc ψ hψ _
    isClassicalElliptic_complexifyLinearMap_id_sub_smoothLaplaceBeltrami
    integral_inner_complexifyLinearMap_id_sub_smoothLaplaceBeltrami

/-! ### The two realizations of the Laplacian -/

namespace Manifold.SobolevH1

/-- *The form realization lies in the $`H^2` realization.* If $`\Delta^+ f = g`, then the
complexification of {lean}`f` lies in $`H^2(M)` and the $`H^2` realization of $`-\Delta` sends it to
the complexification of {lean}`g`. -/
private theorem mem_graph_chartSobolevRealization_of_mem_graph_negLaplacian
    {f g : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)}
    (h : (f, g) ∈ (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).graph) :
    ((RCLike.ofRealCLM (K := ℂ)).compLp f, (RCLike.ofRealCLM (K := ℂ)).compLp g) ∈
      (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).graph := by
  obtain ⟨⟨f, hf⟩, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 h
  -- `f` is a weak solution of `-Δ f = Δ⁺ f`, also against complex test functions.
  have hweak := inner_ofRealCLM_compLp_toL2_complexifyLinearMap (n := n) (M := M) fun a ↦ by
    rw [toLp_ofSmooth_neg_smoothLaplaceBeltrami]
    exact ((isSelfAdjoint_negLaplacian (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)).isFormalAdjoint
      ⟨f, hf⟩ ⟨_, toLp_ofSmooth_mem_domain_negLaplacian a⟩).symm
  -- By elliptic regularity, the complexification of `f` lies in `H²(M)`.
  obtain ⟨x, hx⟩ := IsClassicalElliptic.exists_chartSobolevToLp_eq_of_forall_inner_eq
    hasSmoothPositiveDensity_riemannianVolume hc ψ hψ zero_le_two
    isClassicalElliptic_complexifyLinearMap_neg_smoothLaplaceBeltrami
    (by simpa only [ContMDiffMap.toL2_apply] using hweak)
  have hdom := (mem_domain_chartSobolevRealization_iff hasSmoothPositiveDensity_riemannianVolume hc
    ψ hψ (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
    zero_le_two).2 ⟨x, hx⟩
  refine (LinearPMap.mem_graph_iff _).2 ⟨⟨_, hdom⟩, rfl, ext_inner_right ℂ fun w ↦ ?_⟩
  -- Both sides have the same inner products with the classes of smooth functions, which are dense.
  refine (ContMDiffMap.denseRange_toL2 (I := 𝓘(ℝ, CoordinateSpace n))
    (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  have hsymm := isFormalAdjoint_chartSobolevRealization_neg_smoothLaplaceBeltrami hc ψ hψ
    ⟨_, hdom⟩ ⟨_, toLp_mem_domain_chartSobolevRealization _ hc ψ hψ _ _ u⟩
  rw [chartSobolevRealization_toLp _ hc ψ hψ _ _
    complexifyLinearMap_neg_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators u]
    at hsymm
  simp only [ContMDiffMap.toL2_apply] at hweak ⊢
  exact hsymm.trans (hweak u)

/-- *The $`H^2` realization is the complexification of the form realization.* A pair $`(u, w)` of
complex $`L^2` functions lies on the graph of the $`H^2` realization of the complexification of
$`-\Delta` exactly when the pairs of their real parts and of their imaginary parts lie on the graph
of $`\Delta^+`, the operator of the Dirichlet form. -/
theorem mem_graph_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp
    {u w : Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)} :
    (u, w) ∈ (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).graph ↔
      ((RCLike.reCLM (K := ℂ)).compLp u, (RCLike.reCLM (K := ℂ)).compLp w) ∈
          (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).graph ∧
        ((RCLike.imCLM (K := ℂ)).compLp u, (RCLike.imCLM (K := ℂ)).compLp w) ∈
          (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).graph := by
  set T := chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
    (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
    zero_le_two
  refine ⟨fun h ↦ ?_, fun ⟨hre, him⟩ ↦ ?_⟩
  · obtain ⟨⟨u, hu⟩, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 h
    -- For `h` in the domain of `Δ⁺`, `⟪Δ⁺ h, u⟫ = ⟪h, T u⟫` after complexifying `h` and `Δ⁺ h`, by
    -- the symmetry of `T`; its real and imaginary parts show that the real and imaginary parts of
    -- `u` lie in the domain of the adjoint of `Δ⁺`, which is `Δ⁺`.
    have hsymm (h : (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).domain) :
        ⟪(RCLike.ofRealCLM (K := ℂ)).compLp (negLaplacian 𝓘(ℝ, CoordinateSpace n) M h), u⟫_ℂ =
          ⟪(RCLike.ofRealCLM (K := ℂ)).compLp (h : Lp ℝ 2 _), T ⟨u, hu⟩⟫_ℂ := by
      obtain ⟨⟨_, hh⟩, hh₁, hh₂⟩ := (LinearPMap.mem_graph_iff _).1
        (mem_graph_chartSobolevRealization_of_mem_graph_negLaplacian hc ψ hψ
          ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).mem_graph h))
      simp only at hh₁ hh₂
      subst hh₁
      rw [← hh₂]
      exact isFormalAdjoint_chartSobolevRealization_neg_smoothLaplaceBeltrami hc ψ hψ ⟨_, hh⟩
        ⟨u, hu⟩
    refine ⟨isSelfAdjoint_negLaplacian.mem_graph_iff_forall_inner_eq.2 fun h ↦ ?_,
      isSelfAdjoint_negLaplacian.mem_graph_iff_forall_inner_eq.2 fun h ↦ ?_⟩
    · rw [real_inner_comm, ← Lp.re_inner_ofRealCLM_compLp, ← hsymm, Lp.re_inner_ofRealCLM_compLp,
        real_inner_comm]
    · rw [real_inner_comm, ← Lp.im_inner_ofRealCLM_compLp, ← hsymm, Lp.im_inner_ofRealCLM_compLp,
        real_inner_comm]
  · -- `u` and `w` are the complexifications of their real parts plus `i` times those of their
    -- imaginary parts, and the graph of `T` contains the complexification of the graph of `Δ⁺`.
    have h := add_mem (mem_graph_chartSobolevRealization_of_mem_graph_negLaplacian hc ψ hψ hre)
      (T.graph.smul_mem (RCLike.I : ℂ)
        (mem_graph_chartSobolevRealization_of_mem_graph_negLaplacian hc ψ hψ him))
    rwa [Prod.smul_mk, Prod.mk_add_mk, Lp.ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM,
      Lp.ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM] at h

/-- *The form realization of the Laplacian is its $`H^2` realization.* On a closed manifold modelled
on $`\mathbb{R}^n`, $`n \ne 0`, with a smooth Riemannian metric, a pair $`(f, g)` of real $`L^2`
functions lies on the graph of $`\Delta^+`, the operator of the Dirichlet form, exactly when the
pair of their complexifications lies on the graph of the realization of the complexified operator
$`-\Delta` with domain the Sobolev space $`H^2(M)` of a chart partition. -/
theorem mem_graph_negLaplacian_iff_mem_graph_chartSobolevRealization
    {f g : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)} :
    (f, g) ∈ (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).graph ↔
      ((RCLike.ofRealCLM (K := ℂ)).compLp f, (RCLike.ofRealCLM (K := ℂ)).compLp g) ∈
        (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
          (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
          zero_le_two).graph := by
  refine ⟨mem_graph_chartSobolevRealization_of_mem_graph_negLaplacian hc ψ hψ, fun h ↦ ?_⟩
  simpa using ((mem_graph_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp hc ψ hψ).1 h).1

/-- *The domain of the Laplacian is $`H^2`.* On a closed manifold modelled on $`\mathbb{R}^n`,
$`n \ne 0`, with a smooth Riemannian metric, a real $`L^2` function lies in the domain of
$`\Delta^+`, the operator of the Dirichlet form, exactly when its complexification lies in the
Sobolev space $`H^2(M)` of a chart partition. -/
theorem mem_domain_negLaplacian_iff_exists_chartSobolevToLp_eq
    {f : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)} :
    f ∈ (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).domain ↔
      ∃ x : chartSobolevSpace hc ψ 2, chartSobolevToLp (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
        hc ψ hasSmoothPositiveDensity_riemannianVolume hψ zero_le_two x =
          (RCLike.ofRealCLM (K := ℂ)).compLp f := by
  rw [← mem_domain_chartSobolevRealization_iff hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
    (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
    zero_le_two]
  refine ⟨fun hf ↦ LinearPMap.mem_domain_of_mem_graph
    (mem_graph_chartSobolevRealization_of_mem_graph_negLaplacian hc ψ hψ
      ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).mem_graph ⟨f, hf⟩)), fun hf ↦ ?_⟩
  have h := ((mem_graph_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp hc ψ hψ).1
    (LinearPMap.mem_graph _ ⟨_, hf⟩)).1
  simp only [ContinuousLinearMap.compLp_comp_linear, RCLike.reCLM_comp_ofRealCLM,
    ContinuousLinearMap.id_compLp] at h
  exact LinearPMap.mem_domain_of_mem_graph h

/-- *A complex function lies in $`H^2` exactly when its real and imaginary parts do.* A complex
$`L^2` function lies in the domain $`H^2(M)` of the $`H^2` realization of the complexification of
$`-\Delta` exactly when its real and imaginary parts lie in the domain of $`\Delta^+`, the operator
of the Dirichlet form. -/
theorem mem_domain_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp
    {u : Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)} :
    u ∈ (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).domain ↔
      (RCLike.reCLM (K := ℂ)).compLp u ∈ (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).domain ∧
        (RCLike.imCLM (K := ℂ)).compLp u ∈ (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).domain := by
  set T := chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
    (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
    zero_le_two
  refine ⟨fun hu ↦ ?_, fun ⟨hre, him⟩ ↦ ?_⟩
  · have h := (mem_graph_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp hc ψ hψ).1
      (T.mem_graph ⟨u, hu⟩)
    exact ⟨LinearPMap.mem_domain_of_mem_graph h.1, LinearPMap.mem_domain_of_mem_graph h.2⟩
  -- The complexifications of the real and imaginary parts of `u` lie in the domain of `T`.
  have hdom {f : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)}
      (hf : f ∈ (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).domain) :
      (RCLike.ofRealCLM (K := ℂ)).compLp f ∈ T.domain :=
    (mem_domain_chartSobolevRealization_iff _ hc ψ hψ _ _).2
      ((mem_domain_negLaplacian_iff_exists_chartSobolevToLp_eq hc ψ hψ).1 hf)
  rw [← Lp.ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM u]
  exact add_mem (hdom hre) (T.domain.smul_mem _ (hdom him))

/-- *The Laplacian on its domain is the $`H^2` realization.* For {lean}`f` in the domain of
$`\Delta^+`, the complexification of $`\Delta^+ f` is the value at the complexification of {lean}`f`
of the realization of the complexified operator $`-\Delta` with domain $`H^2(M)`. -/
theorem ofRealCLM_compLp_negLaplacian (f : (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).domain) :
    (RCLike.ofRealCLM (K := ℂ)).compLp (negLaplacian 𝓘(ℝ, CoordinateSpace n) M f) =
      chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two ⟨(RCLike.ofRealCLM (K := ℂ)).compLp f,
          (mem_domain_chartSobolevRealization_iff _ hc ψ hψ _ _).2
            ((mem_domain_negLaplacian_iff_exists_chartSobolevToLp_eq hc ψ hψ).1 f.property)⟩ :=
  (LinearPMap.mem_graph_snd_inj _
    (mem_graph_chartSobolevRealization_of_mem_graph_negLaplacian hc ψ hψ
      ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).mem_graph f))
    (LinearPMap.mem_graph _ _) rfl)

section Isometry

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N] [T2Space N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) y)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun y : N ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) y)]
  {ι' : Type*} [Fintype ι'] {c' : ι' → OpenPartialHomeomorph N (CoordinateSpace n)}
  (hc' : ∀ i, c' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N)
  (ψ' : ∀ i, 𝓓(⟨(c' i).target, (c' i).open_target⟩, ℝ))
  (hψ' : ∀ y, ∑ i, (c' i).cutoffPullback (hc' i) (ψ' i) 1 y = 1)

/-- *Isometries transport the $`H^2` realization of the Laplacian.* For a Riemannian isometry
$`\Phi : M \to N` and complex $`f, g \in L^2(N)`, the pair $`(f \circ \Phi, g \circ \Phi)` lies on
the graph of the $`H^2` realization $`\Delta_M` of the complexified operator $`-\Delta` exactly when
$`(f, g)` lies on the graph of $`\Delta_N`. -/
theorem mem_graph_chartSobolevRealization_compMeasurePreserving_iff
    (Φ : RiemannianIsometry 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) M N)
    {f g : Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) N)} :
    (Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f,
        Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume g) ∈
          (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
            (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
            zero_le_two).graph ↔
      (f, g) ∈ (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc' ψ' hψ'
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) N))
        zero_le_two).graph := by
  simp only [mem_graph_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp,
    ContinuousLinearMap.compLp_compMeasurePreserving,
    mem_graph_negLaplacian_compMeasurePreserving_iff]

/-- *Isometries preserve $`H^2`.* For a Riemannian isometry $`\Phi : M \to N` and complex
$`f \in L^2(N)`, $`f \circ \Phi` lies in the domain $`H^2(M)` of the $`H^2` realization of the
complexified operator $`-\Delta` on {lean}`M` exactly when {lean}`f` lies in $`H^2(N)`. -/
theorem compMeasurePreserving_mem_domain_chartSobolevRealization_iff
    (Φ : RiemannianIsometry 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) M N)
    {f : Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) N)} :
    Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f ∈
        (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
          (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
          zero_le_two).domain ↔
      f ∈ (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc' ψ' hψ'
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) N))
        zero_le_two).domain := by
  simp only [mem_domain_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp,
    ContinuousLinearMap.compLp_compMeasurePreserving,
    compMeasurePreserving_mem_domain_negLaplacian_iff]

end Isometry

end Manifold.SobolevH1

end TauCeti
