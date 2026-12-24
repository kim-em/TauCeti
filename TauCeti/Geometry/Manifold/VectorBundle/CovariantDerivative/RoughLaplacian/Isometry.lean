/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the rough Laplacian under local isometries and invariant connections

Let $`f : M \to N` be a local Riemannian isometry and $`A(x) : V'(f(x)) \to V(x)` fibrewise linear
maps intertwining smooth connections $`\nabla` on $`V \to M` and $`\nabla'` on $`V' \to N`, in the
sense that $`\nabla(f^* \tau)(x) = A(x) \circ \nabla' \tau(f(x)) \circ df_x` for the pullbacks
$`f^* \tau = (x \mapsto A(x)(\tau(f(x))))` of smooth sections. Then the rough Laplacians built with
the Levi-Civita connections are intertwined
({forward}`TauCeti.IsLocalRiemannianIsometry.roughLaplacian_comp`):

$`\nabla^*\nabla (f^* \sigma) = f^* (\nabla'^*\nabla' \sigma)`.

Taking traces in orthonormal bases, this follows from the naturality of the second covariant
derivative ({name}`TauCeti.IsLocalRiemannianIsometry.secondCovariantDerivative_comp`), since $`df_x`
maps an orthonormal basis of $`T_x M` to one of $`T_{f x} N`.

The main application is to a group $`G` acting on $`M` by isometries and on a complex bundle $`E` by
fibrewise continuous complex-linear maps $`\Phi g y : E (g^{-1} \cdot y) \to E y` (for instance a
{name (scope := "TauCeti.Topology.VectorBundle.IsometricAction")}`TauCeti.IsometricBundleAction` or
a {name (scope := "TauCeti.Topology.VectorBundle.LinearAction")}`TauCeti.LinearBundleAction`), with
a complex-linear connection $`\nabla` that is invariant:
$`\nabla (g \cdot \sigma) y = \Phi g y \circ \nabla \sigma (g^{-1} \cdot y) \circ d(g^{-1} \cdot)_y`,
where $`g \cdot \sigma = (y \mapsto \Phi g y (\sigma (g^{-1} \cdot y)))`. Then the rough Laplacian
$`\nabla^*\nabla` and the positive connection Laplacian $`1 + \nabla\cdot\nabla` commute with the
action on smooth sections ({forward}`CovariantDerivative.complexSmoothRoughLaplacian_smul_section`,
{forward}`CovariantDerivative.id_add_complexSmoothRoughLaplacian_smul_section`). This is the form in
which an operator commuting with the action enters the equivariant spectral theory of elliptic
operators, for instance the invariance of the spectral powers of $`1 + \nabla\cdot\nabla`.

## Main results

* {forward}`TauCeti.IsLocalRiemannianIsometry.roughLaplacian_comp`: the rough Laplacian of a
  pulled-back section is the pullback of the rough Laplacian.
* {forward}`CovariantDerivative.complexSmoothRoughLaplacian_smul_section`: the rough Laplacian of an
  invariant complex-linear connection commutes with the action.
* {forward}`CovariantDerivative.id_add_complexSmoothRoughLaplacian_smul_section`: so does
  $`1 + \nabla\cdot\nabla`.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018),
  Proposition 5.13 (naturality of the Levi-Civita connection).
* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §6 ($`G`-invariant elliptic operators).
-/

public section

open Bundle FiberBundle Manifold CovariantDerivative
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.IsLocalRiemannianIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 E' (fun y : N ↦ TangentSpace J y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {V' : N → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ y, AddCommGroup (V' y)] [∀ y, Module ℝ (V' y)]
  [∀ y, TopologicalSpace (V' y)] [∀ y, IsTopologicalAddGroup (V' y)]
  [∀ y, ContinuousSMul ℝ (V' y)] [FiberBundle F' V'] [VectorBundle ℝ F' V']
  (cov' : _root_.CovariantDerivative J F' V') [ContMDiffCovariantDerivative cov' ∞]
  {f : M → N}

/-- *The rough Laplacian is natural under local Riemannian isometries.* Let $`f : M \to N` be a
local Riemannian isometry and {lean}`A x : V' (f x) → V x` fibrewise linear maps intertwining smooth
connections $`\nabla` on {lean}`V` and $`\nabla'` on {lean}`V'`: on every smooth section $`\tau` of
{lean}`V'`, $`\nabla(x \mapsto A(x)(\tau(f(x))))(x) = A(x) \circ \nabla' \tau(f(x)) \circ df_x`.
Then for a smooth section {lean}`σ` of {lean}`V'` whose pullback
$`f^* \sigma = (x \mapsto A(x)(\sigma(f(x))))` is smooth, the rough Laplacians built with the
Levi-Civita connections satisfy
$`\nabla^*\nabla (f^* \sigma)(x) = A(x)(\nabla'^*\nabla' \sigma(f(x)))`. -/
theorem roughLaplacian_comp (hf : IsLocalRiemannianIsometry I J f)
    (A : ∀ x, V' (f x) →L[ℝ] V x)
    (hA : ∀ τ : Π y : N, V' y, CMDiff ∞ (T% τ) → ∀ x,
      cov (fun z ↦ A z (τ (f z))) x = A x ∘L cov' τ (f x) ∘L mfderiv I J f x)
    {σ : Π y : N, V' y} (hσ : CMDiff ∞ (T% σ)) (hAσ : CMDiff ∞ (T% fun x ↦ A x (σ (f x))))
    (x : M) :
    cov.roughLaplacian (leviCivitaConnection I M) (fun z ↦ A z (σ (f z))) x =
      A x (cov'.roughLaplacian (leviCivitaConnection J N) σ (f x)) := by
  -- `df_x` maps an orthonormal basis `b` of `T_x M` to an orthonormal basis of `T_{f x} N`.
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [roughLaplacian_eq_sum _ _ _ x b, roughLaplacian_eq_sum _ _ _ (f x) (b.map e)]
  simp only [OrthonormalBasis.map_apply, he,
    hf.secondCovariantDerivative_comp cov cov' A hA hσ hAσ, map_neg, map_sum]

end TauCeti.IsLocalRiemannianIsometry

namespace CovariantDerivative

open TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E I]
  (cov : _root_.CovariantDerivative I V E) [ContMDiffCovariantDerivative cov ∞]
  (hJ : ∀ (σ : Cₛ^∞⟮I; V, E⟯) (x : M) (v : TangentSpace I x),
    cov (Complex.I • ⇑σ) x v = Complex.I • cov σ x v)
  {G : Type*} [Group G] [MulAction G M] (Φ : ∀ (g : G) (y : M), E (g⁻¹ • y) →L[ℂ] E y)

local instance : IsContMDiffRiemannianBundle I 1 EM (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- *The rough Laplacian of an invariant connection commutes with the action.* Let a group {lean}`G`
act on a Riemannian manifold {lean}`M` by isometries and on a complex bundle {lean}`E` by fibrewise
continuous complex-linear maps {lean}`Φ g y : E (g⁻¹ • y) → E y`, moving a section {lean}`u` to
$`g \cdot u = (y \mapsto \Phi g y (u (g^{-1} \cdot y)))`. If a complex-linear connection $`\nabla`
is invariant,
$`\nabla (g \cdot \sigma) y = \Phi g y \circ \nabla \sigma (g^{-1} \cdot y) \circ d(g^{-1} \cdot)_y`
on smooth sections $`\sigma`, then its rough Laplacian $`\nabla^*\nabla` commutes with the action:
whenever the smooth section {lean}`v` is $`g \cdot u`,
$`\nabla\cdot\nabla v = g \cdot \nabla\cdot\nabla u`. -/
theorem complexSmoothRoughLaplacian_smul_section
    (hG : ∀ g : G, IsLocalRiemannianIsometry I I (fun x : M ↦ g • x))
    (hcov : ∀ (g : G) (σ : Π x : M, E x),
      ContMDiff I (I.prod 𝓘(ℝ, V)) ∞ (fun x ↦ TotalSpace.mk' V x (σ x)) → ∀ y,
      cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y =
        ((Φ g y).restrictScalars ℝ : E (g⁻¹ • y) →L[ℝ] E y) ∘L
          cov σ (g⁻¹ • y) ∘L mfderiv I I (fun z : M ↦ g⁻¹ • z) y)
    (g : G) (u v : Cₛ^∞⟮I; V, E⟯) (huv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) (y : M) :
    cov.complexSmoothRoughLaplacian (leviCivitaConnection I M) hJ v y =
      Φ g y (cov.complexSmoothRoughLaplacian (leviCivitaConnection I M) hJ u (g⁻¹ • y)) := by
  have hv : ⇑v = fun z ↦ Φ g z (u (g⁻¹ • z)) := funext huv
  have hvd : ContMDiff I (I.prod 𝓘(ℝ, V)) ∞
      (fun z ↦ TotalSpace.mk' V z (Φ g z (u (g⁻¹ • z)))) := by
    simpa only [hv] using v.contMDiff
  simp only [complexSmoothRoughLaplacian_apply, hv]
  exact (hG g⁻¹).roughLaplacian_comp cov cov
    (fun z ↦ (Φ g z).restrictScalars ℝ) (hcov g) u.contMDiff hvd y

/-- *The positive connection Laplacian of an invariant connection commutes with the action.* Under
the hypotheses of {name}`CovariantDerivative.complexSmoothRoughLaplacian_smul_section`, whenever the
smooth section {lean}`v` is $`g \cdot u = (y \mapsto \Phi g y (u (g^{-1} \cdot y)))`, the operator
$`L = 1 + \nabla\cdot\nabla` satisfies $`L v = g \cdot L u`. -/
theorem id_add_complexSmoothRoughLaplacian_smul_section
    (hG : ∀ g : G, IsLocalRiemannianIsometry I I (fun x : M ↦ g • x))
    (hcov : ∀ (g : G) (σ : Π x : M, E x),
      ContMDiff I (I.prod 𝓘(ℝ, V)) ∞ (fun x ↦ TotalSpace.mk' V x (σ x)) → ∀ y,
      cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y =
        ((Φ g y).restrictScalars ℝ : E (g⁻¹ • y) →L[ℝ] E y) ∘L
          cov σ (g⁻¹ • y) ∘L mfderiv I I (fun z : M ↦ g⁻¹ • z) y)
    (g : G) (u v : Cₛ^∞⟮I; V, E⟯) (huv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) (y : M) :
    (LinearMap.id + cov.complexSmoothRoughLaplacian (leviCivitaConnection I M) hJ :
      Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; V, E⟯) v y =
      Φ g y ((LinearMap.id + cov.complexSmoothRoughLaplacian (leviCivitaConnection I M) hJ :
        Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; V, E⟯) u (g⁻¹ • y)) := by
  simp only [LinearMap.add_apply, LinearMap.id_apply, ContMDiffSection.coe_add, Pi.add_apply,
    map_add, huv, cov.complexSmoothRoughLaplacian_smul_section hJ Φ hG hcov g u v huv]

end CovariantDerivative
