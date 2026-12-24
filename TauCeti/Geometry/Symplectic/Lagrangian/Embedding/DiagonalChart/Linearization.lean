/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weinstein chart of the diagonal to first order at the identity

Let $`\sigma` be a two-form on a manifold $`M` and let $`\varphi : U \simeq V` be a chart from an
open set $`U` of $`M \times M` to an open set $`V` of $`T\cdot M` which sends each diagonal point
$`(x, x)` to the zero covector at $`x`, with normal identification
$`(u, v) \mapsto \sigma(\cdot, v - u)` at $`(x, x)`: the vertical part of $`d\varphi(u, v)` in the
splitting $`T_{0_x}(T^*M) \cong T_x M \times T^*_x M` is the covector $`\sigma(\cdot, v - u)`. The
Weinstein chart of the diagonal of a symplectic manifold, compact or not, is such a chart
({name}`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal`). In it, a
map $`k` of $`M` close to the identity is read as the one-form $`\theta` whose graph $`\varphi`
carries onto the graph of $`k` ({name}`Diffeomorph.exists_contMDiff_symm_section_eq_graph`).

This file computes that reading to first order at the identity. Let $`k_p` be a family of maps of
$`M`, differentiable in $`(p, x)`, with $`k_{p_0} = id`, and let $`\theta_p` be covectors at $`x`,
with $`\theta_{p_0} = 0`, whose images $`\varphi^{-1}(\theta_p)` lie on the graphs of the $`k_p`.
Then the curve $`\theta` in $`T\cdot M` has vertical velocity at $`p_0`, and

$`\frac{d\theta}{dp}(p_0) = -\sigma^\flat\left(\frac{dk}{dp}(p_0)(x)\right) = \sigma\left(\cdot, \frac{dk}{dp}(p_0)(x)\right)`

({forward}`Diffeomorph.zeroSectionTangentEquiv_mfderiv_eq_neg_flat_of_symm_mem_graph`): the chart
linearizes at the identity to its normal identification, applied to the infinitesimal motion of
$`x`. Indeed the point $`\varphi^{-1}(\theta_p) = (a_p, k_p a_p)` of the graph of $`k_p` moves at
$`p_0` with velocity $`(da, \operatorname{dk}(x) + da)`, since $`k_{p_0}` is the identity, and the
normal identification reads the difference $`\operatorname{dk}(x)` of its two components.

For the time-$`\varepsilon` maps $`\psi_{\varepsilon}` of a smooth vector field $`X`, the
infinitesimal motion is $`X`, so the covectors $`\theta_{\varepsilon}` at $`x` reading the graphs of
the $`\psi_{\varepsilon}` have velocity $`-(\iota_X \sigma)_x` at $`\varepsilon = 0`, that is, to
first order in $`\varepsilon`,

$`\theta_{\varepsilon} = -\varepsilon (\iota_X \sigma)_x + o(\varepsilon)`

({forward}`Diffeomorph.zeroSectionTangentEquiv_mfderiv_eq_neg_degreeOneEquiv_interiorₗ`), and the
chart coordinate $`\eta_{\varepsilon} = -\theta_{\varepsilon}` is
$`\varepsilon \iota_X \sigma + o(\varepsilon)`. The normal identification alone does not relate this
to the flux. When $`\varphi` is moreover symplectic, pulling the canonical form of $`T\cdot M` back
to $`-\sigma \oplus \sigma`
($`\varphi^* \omega_{\mathrm{can}} = \operatorname{pr}_2^* \sigma - \operatorname{pr}_1^* \sigma`),
as the Weinstein chart is, and $`\sigma` is closed, then for a closed one-form
$`\theta_{\varepsilon}` whose multiples $`t \theta_{\varepsilon}`, $`t \in [0, 1]`, have graphs
carried by $`\varphi^{-1}` onto the sets $`\{(F_t(y), G_t(F_t(y)))\}` for diffeotopies $`F` and $`G`
with $`G_1` preserving $`\sigma`, the path $`G` has flux
$`-[\theta_{\varepsilon}] = [\eta_{\varepsilon}]`
({name (scope := "TauCeti.Geometry.Symplectic.Flux.DiagonalChart")}`Diffeomorph.flux_eq_neg_of_symm_section_smul_eq_graph`),
while for a complete symplectic vector field $`X` the path $`t \mapsto \psi_{t \varepsilon}` has
flux $`\varepsilon [\iota_X \sigma]`
({name (scope := "TauCeti.Geometry.Symplectic.Flux.Flow")}`TauCeti.Diffeotopy.flux_globalFlowDiffeotopy`):
the first-order term $`\varepsilon \iota_X \sigma` of the chart coordinate represents the flux of
the flow. The sign is fixed by the order $`v - u` of the normal identification. A chart whose normal
identification is $`\sigma(\cdot, u - v)` has normal identification $`(-\sigma)(\cdot, v - u)`, so
the results apply to it with $`-\sigma` in place of $`\sigma`, and the first-order term changes
sign.

## Main results

* {forward}`Diffeomorph.zeroSectionTangentEquiv_mfderiv_eq_neg_flat_of_symm_mem_graph`: the
  covectors reading a family of maps through the identity have velocity $`-\sigma^\flat` of the
  infinitesimal motion.
* {forward}`Diffeomorph.zeroSectionTangentEquiv_mfderiv_eq_neg_degreeOneEquiv_interiorₗ`: the
  covectors reading the time-$`\varepsilon` maps of a vector field $`X` have velocity
  $`-\iota_X \sigma` at $`\varepsilon = 0`.

## References

* A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Commentarii Mathematici Helvetici 53 (1978), 174–227, Section II.
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 10.2 (the Weinstein chart of the diagonal and the flux homomorphism).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {U : Opens (M × M)} {V : Opens (CotangentBundle I M)}
  (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V)
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]

/-- At a diagonal point where {lean}`φ` has normal identification
$`(u, v) \mapsto \sigma(\cdot, v - u)`, the vertical part of $`d\varphi(w)` is
$`-\sigma^\flat(w_2 - w_1)`. -/
private theorem snd_zeroSectionTangentEquiv_mfderiv_eq_neg_flat {x : M} (hU : (x, x) ∈ U)
    (hφd : ∀ u v w : TangentSpace I x,
      (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
        (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (mfderiv (I.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ ⟨(x, x), hU⟩
          ((Manifold.tangentSpaceProdEquiv (x, x)).symm (u, v)))).2 w =
        SmoothBundleForm.eval₂ σ x w (v - u))
    {y : U} (hy : y = ⟨(x, x), hU⟩) (w : TangentSpace (I.prod I) (y : M × M))
    {v : TangentSpace I x} (hv : w.2 - w.1 = v) :
    (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
      (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
      (mfderiv (I.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ y w)).2 = -σ.flat x v := by
  subst hy hv
  refine ContinuousLinearMap.ext fun w' ↦ ?_
  have h := hφd w.1 w.2 w'
  rw [Manifold.tangentSpaceProdEquiv_symm_apply] at h
  exact h.trans ((SmoothBundleForm.eval₂_swap σ x w' _).trans
    (congrArg Neg.neg (SmoothTwoForm.flat_apply σ x _ w').symm))

/-- *The Weinstein chart of the diagonal linearizes at the identity to its normal identification.*
Let $`\varphi : U \simeq V` be a chart from an open set of $`M \times M` to an open set of
$`T\cdot M` sending $`(x, x)` to the zero covector at {lean}`x`, whose differential at $`(x, x)` has
vertical part $`(u, v) \mapsto \sigma(\cdot, v - u)`. Let $`k_p` be a family of maps of {lean}`M`,
differentiable in $`(p, x)` at $`(p_0, x)`, with $`k_{p_0} = id`, and let $`\theta_p` be covectors
at {lean}`x`, a curve in $`T\cdot M` differentiable at {lean}`p₀` with $`\theta_{p_0} = 0`, such
that $`\varphi^{-1}(\theta_p)` lies on the graph of $`k_p` for every $`p`. Then the velocity of
{lean}`θ` at {lean}`p₀` is the vertical vector $`-\sigma^\flat` of the infinitesimal motion of
{lean}`x`: in the splitting $`T_{0_x}(T^*M) \cong T_x M \times T^*_x M` it is
$`(0, -\sigma^\flat(\operatorname{dk}(\xi)(x))) = (0, \sigma(\cdot, \operatorname{dk}(\xi)(x)))`. -/
theorem zeroSectionTangentEquiv_mfderiv_eq_neg_flat_of_symm_mem_graph {x : M} (hU : (x, x) ∈ U)
    (hφx : (φ ⟨(x, x), hU⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφd : ∀ u v w : TangentSpace I x,
      (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
        (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (mfderiv (I.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ ⟨(x, x), hU⟩
          ((Manifold.tangentSpaceProdEquiv (x, x)).symm (u, v)))).2 w =
        SmoothBundleForm.eval₂ σ x w (v - u))
    {θ : P → TangentSpace I x →L[ℝ] ℝ} {p₀ : P}
    (hθ : MDifferentiableAt IP (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun p ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (θ p)) p₀)
    (hθ₀ : θ p₀ = 0)
    (hθV : ∀ p, TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (θ p) ∈ V)
    {k : P → M → M} (hk : MDifferentiableAt (IP.prod I) I (fun q : P × M ↦ k q.1 q.2) (p₀, x))
    (hk₀ : ∀ y, k p₀ y = y)
    (hθk : ∀ p, (φ.symm ⟨_, hθV p⟩ : M × M).2 = k p (φ.symm ⟨_, hθV p⟩ : M × M).1)
    (ξ : TangentSpace IP p₀) :
    TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
        (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (mfderiv IP (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (fun p ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
            (θ p)) p₀ ξ) =
      (0, -σ.flat x (mfderiv IP I (fun p ↦ k p x) p₀ ξ)) := by
  set c := fun p ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
    (θ p)
  -- The curve stays in the fibre over `x`, so its velocity has no base component.
  have hbase : (mfderiv IP (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) c p₀ ξ).1 = 0 := by
    have h := (TauCeti.Manifold.hasMFDerivAt_totalSpace_iff.1 hθ.hasMFDerivAt).1
    exact DFunLike.congr_fun (h.mfderiv.symm.trans (hasMFDerivAt_const x p₀).mfderiv) ξ
  -- The point `g p = φ⁻¹(θ_p)` of the graph of `k_p`, as a point of `U`.
  set g : P → U := fun p ↦ φ.symm ⟨_, hθV p⟩
  have hgd : MDifferentiableAt IP (I.prod I) g p₀ :=
    MDifferentiableAt.comp p₀ ((φ.symm.contMDiff _).mdifferentiableAt (by simp))
      (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff.1 hθ)
  have hg₀ : g p₀ = ⟨(x, x), hU⟩ := by
    have hV₀ : (⟨_, hθV p₀⟩ : V) = φ ⟨(x, x), hU⟩ :=
      Subtype.ext <| (congrArg (TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) hθ₀).trans hφx.symm
    exact (congrArg φ.symm hV₀).trans (φ.symm_apply_apply _)
  -- The curve of covectors is `φ ∘ g`, so its velocity is `dφ` of the velocity of `g`.
  have hcg : c = (Subtype.val : V → CotangentBundle I M) ∘ (φ ∘ g) :=
    funext fun p ↦ by simp [c, g]
  have hdc : mfderiv IP (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) c p₀ ξ =
      mfderiv (I.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ (g p₀)
        (mfderiv IP (I.prod I) g p₀ ξ) := by
    rw [hcg]
    exact (TauCeti.Manifold.mfderiv_subtype_val_comp_apply (f := φ ∘ g) ξ).trans
      (mfderiv_comp_apply p₀ (φ.contMDiff.mdifferentiableAt (by simp)) hgd ξ)
  -- The two components of the velocity of `g` differ by the infinitesimal motion of `x`.
  set w := mfderiv IP (I.prod I) g p₀ ξ
  have hdiff : w.2 - w.1 = mfderiv IP I (fun p ↦ k p x) p₀ ξ :=
    MDifferentiableAt.mfderiv_snd_sub_fst_eq_mfderiv_of_mem_graph (G := Subtype.val ∘ g)
      (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff.2 hgd)
      (by simp only [Function.comp_apply, hg₀]) hk hk₀ hθk
      (TauCeti.Manifold.mfderiv_subtype_val_comp_apply ξ)
  refine Prod.ext ((congrArg Prod.fst
    (TauCeti.Bundle.zeroSectionTangentEquiv_apply (I := I) x _)).trans hbase) ?_
  rw [hdc]
  exact snd_zeroSectionTangentEquiv_mfderiv_eq_neg_flat φ hU hφd hg₀ w hdiff

/-- *The Weinstein chart of the diagonal to first order along a flow.* Let $`\varphi : U \simeq V`
be a chart from an open set of $`M \times M` to an open set of $`T\cdot M` sending $`(x, x)` to the
zero covector at {lean}`x`, with normal identification $`(u, v) \mapsto \sigma(\cdot, v - u)` at
$`(x, x)`, as the Weinstein chart of the diagonal is. Let {lean}`X` be a smooth vector field with
time-$`\varepsilon` maps $`\psi_{\varepsilon}`, and let $`\theta_{\varepsilon}`, for $`\varepsilon`
in an open neighbourhood {lean}`W` of $`0`, be covectors at {lean}`x`, a curve in $`T\cdot M`
differentiable at $`0` with $`\theta_0 = 0`, such that $`\varphi^{-1}(\theta_{\varepsilon})` lies on
the graph of $`\psi_{\varepsilon}` for every $`\varepsilon`. Then at $`\varepsilon = 0` the curve
{lean}`θ` has velocity the vertical vector $`-(\iota_X \sigma)_x`, that is,
$`\theta_{\varepsilon} = -\varepsilon (\iota_X \sigma)_x + o(\varepsilon)`. The one-forms reading
the graphs of the $`\psi_{\varepsilon}` in the chart
({name}`Diffeomorph.exists_contMDiff_symm_section_eq_graph`) give such curves at every {lean}`x`. -/
theorem zeroSectionTangentEquiv_mfderiv_eq_neg_degreeOneEquiv_interiorₗ [CompleteSpace E]
    [T2Space M] [BoundarylessManifold I M] {x : M} (hU : (x, x) ∈ U)
    (hφx : (φ ⟨(x, x), hU⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφd : ∀ u v w : TangentSpace I x,
      (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
        (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (mfderiv (I.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ ⟨(x, x), hU⟩
          ((Manifold.tangentSpaceProdEquiv (x, x)).symm (u, v)))).2 w =
        SmoothBundleForm.eval₂ σ x w (v - u))
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) {W : Opens ℝ} (h0 : (0 : ℝ) ∈ W)
    {θ : W → TangentSpace I x →L[ℝ] ℝ}
    (hθ : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun ε ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (θ ε))
      ⟨0, h0⟩)
    (hθ₀ : θ ⟨0, h0⟩ = 0)
    (hθV : ∀ ε, TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (θ ε) ∈ V)
    (hθψ : ∀ ε, (φ.symm ⟨_, hθV ε⟩ : M × M).2 = flowOf X ε (φ.symm ⟨_, hθV ε⟩ : M × M).1) :
    TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
        (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (fun ε ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
            (θ ε)) ⟨0, h0⟩ (1 : ℝ)) =
      (0, -SmoothForm.degreeOneEquiv (σ.interiorₗ X) x) := by
  have hv : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 fun y ↦ (⟨y, X y⟩ : TangentBundle I M) :=
    X.contMDiff.of_le (by simp)
  -- The time-`ε` maps form a family through the identity, differentiable at `(0, x)`.
  have hk : MDifferentiableAt (𝓘(ℝ).prod I) I (fun q : W × M ↦ flowOf X (q.1 : ℝ) q.2)
      (⟨0, h0⟩, x) :=
    (mdifferentiableAt_flowOf_prod hv (mem_flowDomain_zero (hv x))).comp (⟨0, h0⟩, x)
      (((contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd).mdifferentiableAt
        one_ne_zero)
  -- The infinitesimal motion of `x` is `X x`.
  have hX : mfderiv 𝓘(ℝ) I (fun ε : W ↦ flowOf X (ε : ℝ) x) ⟨0, h0⟩ (1 : ℝ) = X x :=
    (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (f := fun t : ℝ ↦ flowOf X t x)
      (x := ⟨0, h0⟩) (1 : ℝ)).trans ((mfderiv_flowOf_trajectory_zero_apply hv x 1).trans
        (one_smul ℝ _))
  refine (zeroSectionTangentEquiv_mfderiv_eq_neg_flat_of_symm_mem_graph φ hU hφx hφd hθ hθ₀ hθV
    hk (flowOf_zero X) hθψ (1 : ℝ)).trans ?_
  rw [SmoothTwoForm.degreeOneEquiv_interiorₗ]
  exact congrArg (fun v : TangentSpace I x ↦ ((0 : TangentSpace I x), -σ.flat x v)) hX

end Diffeomorph
