/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
public import TauCeti.Geometry.Lie.MaurerCartan.Circle
public import TauCeti.Geometry.Lie.Subgroup.Commutative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Trivial
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central
public import TauCeti.Geometry.Symplectic.Prequantization.Transport
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact prequantum circle bundle

Let $`\theta` be a real one-form on a manifold $`M` and {forward_lean}`ℏ` a real number; for an
exact symplectic manifold, $`\sigma = -d\theta` is the symplectic form and {forward_lean}`0 < ℏ`. On
the trivial principal circle bundle $`M \times U(1)`, with $`U(1)` acting by right multiplication,
this file constructs the prequantum connection

$`a = dt - \pi^* \theta / \hbar`

({forward}`TauCeti.exactPrequantumConnectionForm`). Here the Lie algebra of the circle is identified
with $`\mathbb{R}` through the generator $`\xi = d(\exp)_0(1)` of $`t \mapsto \exp(i t)`. Its
fundamental vector field $`V` for the right action of $`U(1)` is the vertical generator of the
bundle. Here $`dt` is the trivial connection $`\operatorname{pr}_2^* \theta_{MC}`, the pullback of
the Maurer–Cartan form along the fibre coordinate, and $`\pi^* \theta / \hbar` stands for the
pullback of $`(\theta / \hbar) \xi`. Thus $`a` is the trivial connection translated by a form from
the base, and it is a connection form
({forward}`TauCeti.isConnectionForm_exactPrequantumConnectionForm`): $`a(V) = 1` in this
normalization.

* *Local potentials.* Along the section $`x \mapsto (x, g x)` of a smooth map $`g : M \to U(1)`, the
  connection pulls back to $`(\lambda_g - \theta / \hbar) \xi`, where $`g^{-1} dg = i \lambda_g`
  ({forward}`TauCeti.mpullback_graph_exactPrequantumConnectionForm`). Along the unit section it is
  $`-(\theta / \hbar) \xi`: the principal potential is {forward_lean}`A = -θ / ℏ`
  ({forward}`TauCeti.mpullback_graph_one_exactPrequantumConnectionForm`).
* *Curvature.* The Lie algebra of the circle is abelian, so the curvature of $`a` is $`da`. When
  $`d\theta = -\sigma` it is $`\pi^* (\sigma / \hbar) \xi`
  ({forward}`TauCeti.gaugeCurvature_exactPrequantumConnectionForm`), and the real curvature form on
  the base, read with a functional taking the value $`1` on $`\xi`, is $`\sigma / \hbar`
  ({forward}`TauCeti.curvaturePairing_exactPrequantumConnectionForm`). This is
  $`da = \pi^* (\sigma / \hbar)`.
* *Change of primitive.* Replacing $`\theta` by $`\theta + \beta` translates $`a` by
  $`-\pi^* \beta / \hbar` ({forward}`TauCeti.exactPrequantumConnectionForm_add`).
* *Parallel transport and holonomy.* The horizontal lift of a $`C^2` path $`\gamma` through
  $`(\gamma s, z)` is $`t \mapsto (\gamma(t), z \exp(i \int_s^t \theta / \hbar))`
  ({forward}`TauCeti.horizontalLift_exactPrequantumConnectionForm`). Its fibre coordinate is $`z`
  times the inverse of the transport phase $`\exp(-i \int_s^t \theta / \hbar)` of the exact
  prequantum line ({name}`TauCeti.exactPrequantumTransport`). Hence on a loop the principal holonomy
  is the inverse of the line holonomy ({forward}`TauCeti.holonomy_exactPrequantumConnectionForm`).

The proof of the horizontal lift checks that the explicit curve is horizontal: along
$`u \mapsto z \exp(i \varphi(u))` the Maurer–Cartan form is $`\varphi' \xi`, and with
$`\varphi = \int_s^{\cdot} \theta / \hbar` this cancels the term $`(\theta(\gamma') / \hbar) \xi`
from the base. Uniqueness of horizontal lifts
({name}`TauCeti.PrincipalBundle.IsConnectionForm.eq_horizontalLift`) identifies it with the
horizontal lift.

This is the circle-bundle form of the exact prequantum line of Schottenloher, *Lecture Notes on
Geometric Quantization*, version 15.6, Example 7.3 and Remark 7.4, pp. 96–97, with the conjugate
line convention and curvature scale {forward_lean}`1/ℏ` of
{name}`TauCeti.exactPrequantumConnection`.

## Main definitions

* {forward}`TauCeti.exactPrequantumConnectionForm` θ ℏ: the connection $`dt - \pi^* \theta / \hbar`
  on $`M \times U(1)`.

## Main results

* {forward}`TauCeti.isConnectionForm_exactPrequantumConnectionForm`: it is a connection form.
* {forward}`TauCeti.mpullback_graph_exactPrequantumConnectionForm`: its local potentials.
* {forward}`TauCeti.gaugeCurvature_exactPrequantumConnectionForm`,
  {forward}`TauCeti.curvaturePairing_exactPrequantumConnectionForm`: its curvature is
  $`\sigma / \hbar`.
* {forward}`TauCeti.horizontalLift_exactPrequantumConnectionForm`: its horizontal lifts.
* {forward}`TauCeti.holonomy_exactPrequantumConnectionForm`: its holonomy is the inverse of the
  transport phase of the exact prequantum line.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The model space of the Lie algebra of the circle. -/
local notation "𝔲₁" => EuclideanSpace ℝ (Fin 1)

/-- The total space of the trivial circle bundle over `M`. -/
local notation "P" => ManifoldTotalSpace Circle (Bundle.Trivial M Circle)

/-- The real line read in the Lie algebra of the circle: `t ↦ t ξ` for the generator `ξ` of
`t ↦ exp (i t)`. -/
local notation "ι₁" => (circleGroupLieAlgebraEquiv.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))

/-- The identification of the trivial circle bundle with the product `M × U(1)`. -/
local notation "D" => ManifoldTotalSpace.diffeomorphProd ∞ M Circle I (𝓡 1)

variable (θ : SmoothForm I M ℝ 1) (ℏ : ℝ)

/-- The *exact prequantum connection* $`a = dt - \pi^* \theta / \hbar` on the trivial circle bundle
$`M \times U(1)`: the trivial connection, translated by the pullback of $`-(\theta / \hbar) \xi`,
where $`\xi` is the generator of $`t \mapsto \exp(i t)`. For $`\sigma = -d\theta` its curvature is
$`\pi^* (\sigma / \hbar) \xi` ({forward}`TauCeti.gaugeCurvature_exactPrequantumConnectionForm`). The
formula is defined at all real scales, with Lean's totalized inverse. -/
def exactPrequantumConnectionForm : SmoothForm (I.prod (𝓡 1)) P 𝔲₁ 1 :=
  PrincipalBundle.trivialConnectionForm M Circle I (𝓡 1) -
    SmoothForm.mpullback (ManifoldTotalSpace.proj Circle (Bundle.Trivial M Circle))
      (ManifoldTotalSpace.contMDiff_proj ∞ Circle (Bundle.Trivial M Circle) I (𝓡 1))
      (SmoothForm.mapCoeff ι₁ (ℏ⁻¹ • θ))

/-- The exact prequantum connection is the trivial connection minus the pullback of
$`(\theta / \hbar) \xi`. -/
theorem exactPrequantumConnectionForm_def :
    exactPrequantumConnectionForm θ ℏ =
      PrincipalBundle.trivialConnectionForm M Circle I (𝓡 1) -
        SmoothForm.mpullback (ManifoldTotalSpace.proj Circle (Bundle.Trivial M Circle))
          (ManifoldTotalSpace.contMDiff_proj ∞ Circle (Bundle.Trivial M Circle) I (𝓡 1))
          (SmoothForm.mapCoeff ι₁ (ℏ⁻¹ • θ)) :=
  (rfl)

/-- The exact prequantum connection is a connection form. -/
theorem isConnectionForm_exactPrequantumConnectionForm :
    PrincipalBundle.IsConnectionForm (exactPrequantumConnectionForm θ ℏ) := by
  rw [exactPrequantumConnectionForm_def, sub_eq_add_neg, ← map_neg]
  exact PrincipalBundle.isConnectionForm_trivialConnectionForm.add_mpullback_proj _

/-- *Change of primitive.* Adding {lean}`β` to the primitive translates the exact prequantum
connection by $`-\pi^* \beta / \hbar`. -/
theorem exactPrequantumConnectionForm_add (β : SmoothForm I M ℝ 1) :
    exactPrequantumConnectionForm (θ + β) ℏ =
      exactPrequantumConnectionForm θ ℏ -
        SmoothForm.mpullback (ManifoldTotalSpace.proj Circle (Bundle.Trivial M Circle))
          (ManifoldTotalSpace.contMDiff_proj ∞ Circle (Bundle.Trivial M Circle) I (𝓡 1))
          (SmoothForm.mapCoeff ι₁ (ℏ⁻¹ • β)) := by
  rw [exactPrequantumConnectionForm_def, exactPrequantumConnectionForm_def, smul_add, map_add,
    map_add, sub_add_eq_sub_sub]

variable {θ ℏ} in
/-- *Local potentials.* Along the section $`x \mapsto (x, g x)` of a smooth map $`g : M \to U(1)`,
the exact prequantum connection pulls back to $`(\lambda_g - \theta / \hbar) \xi`, where
$`\lambda_g` is the real logarithmic derivative of {lean}`g`, $`g^{-1} dg = i \lambda_g`. -/
theorem mpullback_graph_exactPrequantumConnectionForm (g : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    SmoothForm.mpullback (fun x ↦ (D).symm (x, g x))
        ((D).symm.contMDiff.comp (contMDiff_id.prodMk g.contMDiff))
        (exactPrequantumConnectionForm θ ℏ) =
      SmoothForm.mapCoeff ι₁ (g.circleLogDeriv - ℏ⁻¹ • θ) := by
  have h₁ : ManifoldTotalSpace.trivialFiberCoord M Circle ∘ (fun x ↦ (D).symm (x, g x)) = g :=
    funext fun x ↦ by
      simp only [Function.comp_apply, ManifoldTotalSpace.diffeomorphProd_symm_apply,
        ManifoldTotalSpace.trivialFiberCoord_homeomorph]
  have h₂ : ManifoldTotalSpace.proj Circle (Bundle.Trivial M Circle) ∘
      (fun x ↦ (D).symm (x, g x)) = id :=
    funext fun x ↦ ManifoldTotalSpace.proj_diffeomorphProd_symm ∞ I (𝓡 1) (x, g x)
  rw [exactPrequantumConnectionForm_def, PrincipalBundle.trivialConnectionForm_def, map_sub,
    map_sub, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ g.contMDiff h₁, SmoothForm.mpullback_congr _ contMDiff_id h₂,
    SmoothForm.mpullback_id, LinearMap.id_apply]
  congr 1
  -- On `dt`, this is the Maurer–Cartan form of the circle along `g`.
  exact g.mpullback_leftMaurerCartanForm_circle

variable {θ ℏ} in
/-- *The principal potential.* Along the unit section $`x \mapsto (x, 1)`, the exact prequantum
connection pulls back to $`-(\theta / \hbar) \xi`. -/
theorem mpullback_graph_one_exactPrequantumConnectionForm :
    SmoothForm.mpullback (fun x ↦ (D).symm (x, 1))
        ((D).symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
        (exactPrequantumConnectionForm θ ℏ) =
      -SmoothForm.mapCoeff ι₁ (ℏ⁻¹ • θ) := by
  have h := mpullback_graph_exactPrequantumConnectionForm (θ := θ) (ℏ := ℏ)
    (ContMDiffMap.const (1 : Circle))
  rw [ContMDiffMap.circleLogDeriv_const, zero_sub, map_neg] at h
  exact h

variable {θ ℏ} in
/-- *The curvature of the exact prequantum connection.* If $`d\theta = -\sigma`, the curvature of
$`a` is $`\pi^* (\sigma / \hbar) \xi`. The bracket {lean}`β` of the Lie algebra of the circle
vanishes, so the curvature is $`da`, and the trivial connection is flat. -/
theorem gaugeCurvature_exactPrequantumConnectionForm {β : 𝔲₁ →L[ℝ] 𝔲₁ →L[ℝ] 𝔲₁}
    (hβ : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β a b = ⁅a, b⁆) {σ : SmoothForm I M ℝ 2}
    (hθ : mextDerivₗ I 1 θ = -σ) :
    gaugeCurvature β (exactPrequantumConnectionForm θ ℏ) =
      SmoothForm.mpullback (ManifoldTotalSpace.proj Circle (Bundle.Trivial M Circle))
        (ManifoldTotalSpace.contMDiff_proj ∞ Circle (Bundle.Trivial M Circle) I (𝓡 1))
        (SmoothForm.mapCoeff ι₁ (ℏ⁻¹ • σ)) := by
  obtain rfl := Lie.eq_zero_of_forall_eq_lie_of_isMulCommutative hβ
  have htriv := PrincipalBundle.gaugeCurvature_trivialConnectionForm (B := M) (IB := I) hβ
  rw [gaugeCurvature_zero_bracket] at htriv
  rw [gaugeCurvature_zero_bracket, exactPrequantumConnectionForm_def, map_sub, htriv,
    SmoothForm.mextDerivₗ_mpullback, SmoothForm.mextDerivₗ_mapCoeff, map_smul, hθ, smul_neg,
    map_neg, map_neg, zero_sub, neg_neg]

variable {θ ℏ} in
/-- *The curvature on the base.* If $`d\theta = -\sigma`, the real curvature form on the base of the
exact prequantum connection, read with a functional {lean}`L` on the Lie algebra taking the value
$`1` on the generator $`\xi` of $`t \mapsto \exp(i t)`, is $`\sigma / \hbar`: in the real
normalization $`a(V) = 1`, this is $`da = \pi^* (\sigma / \hbar)`. -/
theorem curvaturePairing_exactPrequantumConnectionForm [I.Boundaryless]
    {β : 𝔲₁ →L[ℝ] 𝔲₁ →L[ℝ] 𝔲₁}
    (hβ : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β a b = ⁅a, b⁆) {σ : SmoothForm I M ℝ 2}
    (hθ : mextDerivₗ I 1 θ = -σ) {L : 𝔲₁ →L[ℝ] ℝ}
    (hL : L (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)) = 1) :
    (isConnectionForm_exactPrequantumConnectionForm θ ℏ).curvaturePairing hβ (L := L)
        (fun g X ↦ by
          -- The adjoint action of the commutative circle is the identity.
          rw [Lie.adjointContinuousLinearMap_eq_id]
          rfl) =
      ℏ⁻¹ • σ := by
  rw [eq_comm, PrincipalBundle.IsConnectionForm.eq_curvaturePairing_iff,
    gaugeCurvature_exactPrequantumConnectionForm hβ hθ, SmoothForm.mpullback_mapCoeff,
    SmoothForm.mapCoeff_mapCoeff]
  have hL' : L.comp ι₁ = ContinuousLinearMap.id ℝ ℝ := ContinuousLinearMap.ext_ring <|
    (congrArg L (circleGroupLieAlgebraEquiv_symm_apply 1)).trans hL
  rw [hL', SmoothForm.mapCoeff_id, LinearMap.id_apply]

/-! ### Horizontal lifts and holonomy -/

/-- Along a curve {lean}`γ`, the form $`(\theta / \hbar) \xi` on the velocity is
$`\theta(\gamma') / \hbar` times the generator. The point {lean}`x` and the vector {lean}`w` are
abstracted, because the tangent spaces at equal points are only definitionally equal. -/
private theorem mapCoeff_smul_apply_mfderiv {γ : ℝ → M} {u : ℝ} (v : TangentSpace 𝓘(ℝ, ℝ) u)
    (x : M) (w : TangentSpace I x) (hx : x = γ u) (hw : w = mfderiv 𝓘(ℝ, ℝ) I γ u v) :
    (SmoothForm.mapCoeff ι₁ (ℏ⁻¹ • θ)).val x ![w] =
      ι₁ ((1 : ℝ →L[ℝ] ℝ).smulRight (θ.val (γ u) ![Manifold.curveVelocity I γ u] / ℏ) v) := by
  subst hx hw
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  refine congrArg ι₁ ?_
  -- `v` is a tangent vector of `ℝ`; `show ℝ from v` reads it as the scalar it is, so that the
  -- scalar multiplication below has the type `map_smul` expects.
  have hv : mfderiv 𝓘(ℝ, ℝ) I γ u v = (show ℝ from v) • Manifold.curveVelocity I γ u :=
    Manifold.mfderiv_apply_eq_smul_curveVelocity (𝕜 := ℝ) v
  rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, hv, map_smul,
    SmoothForm.degreeOneEquiv_apply_apply_vec]
  refine Eq.trans ?_ (ContinuousLinearMap.smulRight_apply (c := (1 : ℝ →L[ℝ] ℝ)) (x := v)).symm
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
  rw [div_eq_inv_mul, ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id']
  exact smul_eq_mul _ _

/-- The curve $`t \mapsto (\gamma(t), z \exp(i \varphi(t)))` with
$`\varphi' = \theta(\gamma') / \hbar` is horizontal for the exact prequantum connection: the
Maurer–Cartan term of its fibre coordinate cancels the term from the base. -/
private theorem isHorizontalMap_exactPrequantumConnectionForm {γ : ℝ → M} {φ : ℝ → ℝ}
    (hφ : ∀ u, HasDerivAt φ (θ.val (γ u) ![Manifold.curveVelocity I γ u] / ℏ) u) (z : Circle)
    (hp : MDifferentiable 𝓘(ℝ, ℝ) (I.prod (𝓡 1)) fun t ↦ (D).symm (γ t, z * Circle.exp (φ t))) :
    IsHorizontalMap 𝓘(ℝ, ℝ)
      (PrincipalBundle.horizontalDistribution (exactPrequantumConnectionForm θ ℏ))
      fun t ↦ (D).symm (γ t, z * Circle.exp (φ t)) := by
  refine isHorizontalMap_iff.2 fun u v ↦ PrincipalBundle.mem_horizontalDistribution.2 ?_
  have hsnd : ManifoldTotalSpace.trivialFiberCoord M Circle ∘
      (fun t ↦ (D).symm (γ t, z * Circle.exp (φ t))) = fun t ↦ z * Circle.exp (φ t) :=
    funext fun t ↦ by
      simp only [Function.comp_apply, ManifoldTotalSpace.diffeomorphProd_symm_apply,
        ManifoldTotalSpace.trivialFiberCoord_homeomorph]
  have hproj : ManifoldTotalSpace.proj Circle (Bundle.Trivial M Circle) ∘
      (fun t ↦ (D).symm (γ t, z * Circle.exp (φ t))) = γ :=
    funext fun t ↦ ManifoldTotalSpace.proj_diffeomorphProd_symm ∞ I (𝓡 1) _
  have hsndD : MDifferentiableAt (I.prod (𝓡 1)) (𝓡 1)
      (ManifoldTotalSpace.trivialFiberCoord M Circle) ((D).symm (γ u, z * Circle.exp (φ u))) :=
    (ManifoldTotalSpace.contMDiff_trivialFiberCoord (n := ∞) _).mdifferentiableAt (by simp)
  rw [exactPrequantumConnectionForm_def, PrincipalBundle.trivialConnectionForm_def]
  simp only [Submodule.coe_sub, Pi.sub_apply, sub_apply]
  rw [SmoothForm.mpullback_apply_one, SmoothForm.mpullback_apply_one,
    ← mfderiv_comp_apply u hsndD (hp u),
    ← mfderiv_comp_apply u (ManifoldTotalSpace.mdifferentiableAt_proj _) (hp u), hsnd, hproj,
    sub_eq_zero]
  -- The Maurer–Cartan term at the abstracted point `(D (D.symm (γ u, c u))).2 = c u`.
  have hMC (g : Circle) (w : TangentSpace (𝓡 1) g) (hg : g = z * Circle.exp (φ u))
      (hw : w = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t ↦ z * Circle.exp (φ t)) u v) :
      (leftMaurerCartanForm (𝓡 1) Circle).val g ![w] =
        ι₁ ((1 : ℝ →L[ℝ] ℝ).smulRight (θ.val (γ u) ![Manifold.curveVelocity I γ u] / ℏ) v) := by
    subst hg hw
    rw [leftMaurerCartanForm_apply_mfderiv_mul_circleExp (hφ u).differentiableAt z v,
      (hφ u).hasFDerivAt.fderiv]
    exact (DFunLike.congr_fun coe_circleGroupLieAlgebraEquiv_symm _).symm
  exact (hMC _ _ (congrFun hsnd u) rfl).trans
    (mapCoeff_smul_apply_mfderiv θ ℏ v _ _ (congrFun hproj u) rfl).symm

variable {θ ℏ} in
/-- *Horizontal lifts on the exact prequantum circle bundle.* The horizontal lift of a $`C^2` path
{lean}`γ` through {lean}`(γ s, z)` is $`t \mapsto (\gamma(t), z \exp(i \int_s^t \theta / \hbar))`:
the fibre coordinate is multiplied by the inverse of the transport phase of the exact prequantum
line. -/
theorem horizontalLift_exactPrequantumConnectionForm {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ) (s : ℝ) (z : Circle) (t : ℝ) :
    PrincipalBundle.horizontalLift (exactPrequantumConnectionForm θ ℏ) γ s ((D).symm (γ s, z)) t =
      (D).symm (γ t, z * (exactPrequantumTransport θ ℏ γ s t)⁻¹) := by
  set φ : ℝ → ℝ := fun u ↦ pathIntegral θ.val γ s u / ℏ
  have hγ1 : ContMDiff 𝓘(ℝ, ℝ) I 1 γ := hγ.of_le (by norm_num)
  have hφ (u : ℝ) : HasDerivAt φ (θ.val (γ u) ![Manifold.curveVelocity I γ u] / ℏ) u := by
    have h := (θ.isSmoothForm.of_le (m := 0) bot_le).continuous_apply_curveVelocity hγ1
    simpa only [φ, pathIntegral_def, Matrix.vec_single_eq_const] using
      (h.integral_hasStrictDerivAt s u).hasDerivAt.div_const ℏ
  have hp : MDifferentiable 𝓘(ℝ, ℝ) (I.prod (𝓡 1))
      fun u ↦ (D).symm (γ u, z * Circle.exp (φ u)) := fun u ↦
    ((D).symm.contMDiff.mdifferentiableAt (by simp)).comp u
      (((hγ1 u).mdifferentiableAt one_ne_zero).prodMk
        ((mdifferentiable_mul_left (I := 𝓡 1) _).comp u
          (((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).comp u
            (hφ u).differentiableAt.mdifferentiableAt)))
  have hproj (u : ℝ) : ManifoldTotalSpace.proj Circle (Bundle.Trivial M Circle)
      ((D).symm (γ u, z * Circle.exp (φ u))) = γ u :=
    ManifoldTotalSpace.proj_diffeomorphProd_symm ∞ I (𝓡 1) _
  have hlift := (isConnectionForm_exactPrequantumConnectionForm θ ℏ).eq_horizontalLift hγ hp
    (isHorizontalMap_exactPrequantumConnectionForm θ ℏ hφ z hp) hproj s
  have hs : z * Circle.exp (φ s) = z := by simp [φ]
  rw [hs] at hlift
  rw [← hlift, exactPrequantumTransport_def, Circle.exp_neg, inv_inv]

variable {θ ℏ} in
/-- *Holonomy of the exact prequantum connection.* On a loop, the holonomy of the principal
connection is the inverse $`\exp(i \oint \theta / \hbar)` of the line holonomy
$`\exp(-i \oint \theta / \hbar)` of the exact prequantum line. -/
theorem holonomy_exactPrequantumConnectionForm {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ)
    {s t : ℝ} (hts : γ t = γ s) (z : Circle) :
    PrincipalBundle.holonomy (exactPrequantumConnectionForm θ ℏ) γ s t ((D).symm (γ s, z)) =
      (exactPrequantumTransport θ ℏ γ s t)⁻¹ := by
  refine PrincipalBundle.holonomy_eq_of_horizontalLift_eq ?_
  rw [horizontalLift_exactPrequantumConnectionForm hγ, hts,
    ManifoldTotalSpace.diffeomorphProd_symm_apply, ManifoldTotalSpace.diffeomorphProd_symm_apply,
    ManifoldTotalSpace.smul_homeomorph, op_smul_eq_mul]

end TauCeti
