/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.AlmostExistence
public import TauCeti.Geometry.Symplectic.Liouville.CylindricalEnd
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Geometry.Symplectic.Manifold.Rescale
import TauCeti.Geometry.Symplectic.Liouville.Scaling
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed characteristics swept by a Liouville flow

Let $`Z` be a complete smooth Liouville vector field of a nondegenerate two-form $`\sigma`,
$`L_Z \sigma = \sigma`, with flow $`\psi`. The flow is conformally symplectic,
$`\psi_t^* \sigma = e^t \sigma`
({name}`TauCeti.IsLiouvilleVectorField.mpullback_globalFlow_eq_exp_smul`), so it carries the
characteristic foliation of a hypersurface $`\Sigma` to that of $`\psi_t(\Sigma)`: the level $`c` of
$`F` carries a closed characteristic contractible in $`W` exactly when the level $`c` of
$`F \circ \psi_{-t}`, which is $`\psi_t(F^{-1}(c))`, carries one contractible in $`\psi_t(W)`
({forward}`TauCeti.IsLiouvilleVectorField.hasContractibleClosedCharacteristic_image_flowOf_iff`).

This is the Liouville-flow argument that turns almost existence into existence for hypersurfaces of
contact type. Suppose that near the level $`F^{-1}(c)` the flow translates $`F`,
$`F(\psi_t x) = F(x) + t`, so that the nearby levels $`F^{-1}(c + t) = \psi_t(F^{-1}(c))` are swept
out of $`F^{-1}(c)` by the flow. Then every nearby value is regular, since
$`\operatorname{dF}(Z) = 1`. If $`F^{-1}(c)` has the contractible almost existence property in $`W`,
some nearby level $`F^{-1}(c')` carries a closed characteristic contractible in $`W`, and flowing it
back for time $`c - c'` gives a closed characteristic of $`F^{-1}(c)` itself, contractible in
$`\psi_{c - c'}(W)`
({forward}`TauCeti.IsLiouvilleVectorField.exists_hasContractibleClosedCharacteristic_image_flowOf`).
When $`W` is the whole manifold, the closed characteristic is contractible in it
({forward}`TauCeti.IsLiouvilleVectorField.hasContractibleClosedCharacteristic_univ`).

None of this needs $`Z` to be complete. The maximal flow $`\varphi` of a Liouville field that is not
complete is still conformally symplectic wherever it is defined
({name}`TauCeti.IsLiouvilleVectorField.mpullback_flowOf_apply_eq_exp_smul`). So where the time-$`t`
map translates $`F` by $`t`, its differential carries the Hamiltonian vector field of $`F` to $`e^t`
times itself
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_flowOf_hamiltonianVectorField_of_mlieDerivForm_eq`),
and carries closed characteristics of $`F^{-1}(c')` to closed characteristics of $`F^{-1}(c' + t)`.
If $`\varphi` translates $`F` across a band around $`c`, and the motions of the band preserve $`W`,
almost existence for the level $`c` in $`W` gives a closed characteristic of $`F^{-1}(c)`
contractible in $`W`
({forward}`TauCeti.IsLiouvilleVectorField.hasContractibleClosedCharacteristic`): the times between
$`0` and $`c - c'` move the nearby closed characteristic to the new one inside $`W`. For $`W` the
whole manifold this is the contact-type step from almost existence to existence; for a complete
field it gives {forward}`TauCeti.IsLiouvilleVectorField.hasContractibleClosedCharacteristic_univ`.

Nor does the argument need $`Z` to be a Liouville field away from the band, as for the Liouville
field of a hypersurface of contact type, which is defined only near it: the flow only runs inside
the band, so $`L_Z \sigma = \sigma` there suffices
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_flowOf_hamiltonianVectorField_of_mlieDerivForm_eq`,
{forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasContractibleClosedCharacteristic_of_mlieDerivForm_eq`).

On the completion $`M` of a Liouville domain $`W`, the function translated by the Liouville flow is
the time coordinate $`\log r` of the cylindrical end, where $`r` is the radial coordinate
({name}`TauCeti.IsLiouvilleCompletion.log_liouvilleRadialCoordinate_flowOf`); it is smooth outside
$`W`. So each level $`\{\log r = T\}`, $`T > 0`, which is the hypersurface $`\psi_T(\partial W)`,
carries a closed characteristic contractible in $`M` as soon as it has the contractible almost
existence property in $`M`
({forward}`TauCeti.IsLiouvilleCompletion.hasContractibleClosedCharacteristic_univ`).

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isMIntegralCurve_flowOf_comp_of_mlieDerivForm_eq`:
  the flow of a field that is a Liouville field on a band of levels carries characteristics of one
  level to characteristics of another.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasContractibleClosedCharacteristic_of_mlieDerivForm_eq`:
  almost existence gives existence for a level whose neighbours are swept out by the flow of a field
  that is a Liouville field on the band of neighbouring levels.
* {forward}`TauCeti.IsLiouvilleVectorField.hasContractibleClosedCharacteristic`:
  almost existence gives existence for a level whose neighbours are swept out by the local
  Liouville flow, with no completeness assumption.
* {forward}`TauCeti.IsLiouvilleVectorField.hasContractibleClosedCharacteristic_image_flowOf_iff`:
  the Liouville flow conjugates closed characteristics of levels.
* {forward}`TauCeti.IsLiouvilleVectorField.exists_hasContractibleClosedCharacteristic_image_flowOf`:
  almost existence gives existence for a level whose neighbours are swept out by the Liouville
  flow.
* {forward}`TauCeti.IsLiouvilleCompletion.exists_hasContractibleClosedCharacteristic_image_flowOf`:
  the same for the levels of the time coordinate of the cylindrical end of a completion.

## References

* H. Hofer, E. Zehnder, _Symplectic Invariants and Hamiltonian Dynamics_, Birkhäuser, 1994,
  Section 4.2 (existence of closed characteristics on hypersurfaces of contact type from the
  almost existence theorem).
* C. Viterbo, _A proof of Weinstein's conjecture in ℝ²ⁿ_, Ann. Inst. H. Poincaré Anal. Non
  Linéaire 4 (1987), 337–356.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Corollary E.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {σ : SmoothTwoForm I M} {Z : (x : M) → TangentSpace I x} {W : Set M} {F : M → ℝ} {c : ℝ}

namespace SmoothTwoForm.IsNondegenerate

/-! ### A field that is a Liouville field near a level -/

section Band

variable (hσ : σ.IsNondegenerate) (hZ : ContMDiff I I.tangent 1 (T% Z))
include hσ hZ

/-- *A field that is Liouville along a trajectory rescales Hamiltonian vector fields.* Let {lean}`Z`
be a $`C^1` vector field of a manifold with a nondegenerate two-form {lean}`σ`, with maximal flow
$`\varphi`, and let $`\varphi_t` be defined at {lean}`x` and translate {lean}`F` near {lean}`x`:
$`F(\varphi_t y) = F(y) + t` for $`y` near {lean}`x`. If $`L_Z \sigma = \sigma` along the trajectory
from {lean}`x` to $`\varphi_t x` and {lean}`F` is differentiable at $`\varphi_t x`, then
$`d\varphi_t(X_F(x)) = e^t X_F(\varphi_t x)`, since $`\varphi_t^* \sigma = e^t \sigma` at {lean}`x`.
Neither completeness of {lean}`Z` nor the Liouville condition away from this trajectory is needed.
-/
theorem mfderiv_flowOf_hamiltonianVectorField_of_mlieDerivForm_eq {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain Z)
    (hZσ : ∀ s ∈ uIcc 0 t, mlieDerivForm Z σ.val (flowOf Z s x) = σ.val (flowOf Z s x))
    (hFtx : MDifferentiableAt I 𝓘(ℝ) F (flowOf Z t x))
    (hFt : ∀ᶠ y in 𝓝 x, F (flowOf Z t y) = F y + t) :
    mfderiv I I (flowOf Z t) x (σ.hamiltonianVectorField F x) =
      Real.exp t • σ.hamiltonianVectorField F (flowOf Z t x) := by
  have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have hφ : MDifferentiableAt I I (flowOf Z t) x :=
    (contMDiffAt_flowOf_comp le_rfl hZ contMDiffAt_const contMDiffAt_id hx).mdifferentiableAt
      one_ne_zero
  -- `dφₜ` is onto: the differential of `φ_{-t}` at `φₜ x` is a right inverse.
  have hrange : σ.hamiltonianVectorField F (flowOf Z t x) ∈
      (mfderiv I I (flowOf Z t) x).range :=
    ⟨_, mfderiv_flowOf_mfderiv_flowOf_neg_apply hZ hx _⟩
  -- `dφₜ` pulls `σ` back to `eᵗ σ` at `x`.
  have hD (u v : TangentSpace I x) : SmoothBundleForm.eval₂ σ (flowOf Z t x)
      (mfderiv I I (flowOf Z t) x u) (mfderiv I I (flowOf Z t) x v) =
        SmoothBundleForm.eval₂ (Real.exp t • σ) x u v := by
    rw [SmoothBundleForm.eval₂_apply, ← mpullback_apply_pair,
      mpullback_flowOf_apply_eq_exp_smul_of_forall_mem_uIcc hZ hx
        (fun _ _ ↦ σ.mdifferentiable _) hZσ, SmoothForm.eval₂_smul,
      SmoothBundleForm.eval₂_apply, _root_.smul_apply]
  -- `dF ∘ dφₜ = dF` at `x`, since `F ∘ φₜ = F + t` near `x`.
  have hF : mvfderiv I (F ∘ flowOf Z t) x = mvfderiv I (fun y ↦ F y + t) x :=
    Filter.EventuallyEq.mvfderiv_eq hFt
  have hmap := (hσ.smul _ hexp).map_hamiltonianVectorField_of_eval₂ (f := F) (g := F) hσ hrange hD
    fun u ↦ by
      rw [← mvfderiv_comp_apply x hFtx hφ, hF, mvfderiv_add_const]
  rw [hσ.hamiltonianVectorField_smul hexp, Pi.smul_apply, map_smul] at hmap
  rw [← hmap, smul_inv_smul₀ hexp]

/-- *A field that is Liouville near the levels carries characteristics to characteristics.* Let the
maximal flow $`\varphi` of {lean}`Z` translate {lean}`F` across the band
$`c - \varepsilon < F < c + \varepsilon`, on which {lean}`Z` is a Liouville field of {lean}`σ`,
$`L_Z \sigma = \sigma`, and {lean}`F` is differentiable: whenever $`F(x)` and $`F(x) + t` lie in the
band, $`\varphi_t x` is defined and $`F(\varphi_t x) = F(x) + t`. If {lean}`δ` is an integral curve
of $`X_F` on the level $`F^{-1}(c')` of the band and $`c' + t` lies in the band, then
$`\varphi_t \circ \delta` is an integral curve of $`e^t X_F`, on the level $`F^{-1}(c' + t)`. -/
theorem isMIntegralCurve_flowOf_comp_of_mlieDerivForm_eq {ε c' t : ℝ}
    (hZσ : ∀ x, F x ∈ Ioo (c - ε) (c + ε) → mlieDerivForm Z σ.val x = σ.val x)
    (hF : ∀ x, F x ∈ Ioo (c - ε) (c + ε) → MDifferentiableAt I 𝓘(ℝ) F x)
    (hFZ : ∀ x t, F x ∈ Ioo (c - ε) (c + ε) → F x + t ∈ Ioo (c - ε) (c + ε) →
      (t, x) ∈ flowDomain Z ∧ F (flowOf Z t x) = F x + t)
    {δ : ℝ → M} (hδ : IsMIntegralCurve δ (σ.hamiltonianVectorField F)) (hδF : ∀ s, F (δ s) = c')
    (hc' : c' ∈ Ioo (c - ε) (c + ε)) (hct : c' + t ∈ Ioo (c - ε) (c + ε)) :
    IsMIntegralCurve (flowOf Z t ∘ δ) (Real.exp t • σ.hamiltonianVectorField F) := by
  have hδJ (s : ℝ) : F (δ s) ∈ Ioo (c - ε) (c + ε) := by rw [hδF]; exact hc'
  have hδtJ (s : ℝ) : F (δ s) + t ∈ Ioo (c - ε) (c + ε) := by rw [hδF]; exact hct
  -- Near each point of `δ`, the time-`t` map translates `F` by `t`.
  have hloc (s : ℝ) : ∀ᶠ y in 𝓝 (δ s), F (flowOf Z t y) = F y + t := by
    have hband : IsOpen {y : ℝ | y ∈ Ioo (c - ε) (c + ε) ∧ y + t ∈ Ioo (c - ε) (c + ε)} :=
      isOpen_Ioo.inter (isOpen_Ioo.preimage (by fun_prop))
    filter_upwards [(hF _ (hδJ s)).continuousAt.preimage_mem_nhds
      (hband.mem_nhds ⟨hδJ s, hδtJ s⟩)] with y hy
    exact (hFZ y t hy.1 hy.2).2
  -- The trajectories from the points of `δ` for the times between `0` and `t` stay in the band,
  -- where `Z` is a Liouville field.
  have hLiou (s u : ℝ) (hu : u ∈ uIcc 0 t) :
      mlieDerivForm Z σ.val (flowOf Z u (δ s)) = σ.val (flowOf Z u (δ s)) := by
    have hu' : c' + u ∈ Ioo (c - ε) (c + ε) := by
      obtain ⟨h₁, h₂⟩ := hc'
      obtain ⟨h₃, h₄⟩ := hct
      rcases Set.mem_uIcc.1 hu with ⟨hu₁, hu₂⟩ | ⟨hu₁, hu₂⟩ <;> constructor <;> linarith
    have he := (hFZ (δ s) u (hδJ s) (by rwa [hδF])).2
    exact hZσ _ (by rwa [he, hδF])
  have hdom (s : ℝ) := hFZ (δ s) t (hδJ s) (hδtJ s)
  rw [isMIntegralCurve_iff_isMIntegralCurveOn] at hδ ⊢
  refine hδ.map_of_mfderiv_eq (fun s _ ↦ (contMDiffAt_flowOf_comp le_rfl hZ contMDiffAt_const
    contMDiffAt_id (hdom s).1).mdifferentiableAt one_ne_zero) fun s _ ↦ ?_
  rw [Pi.smul_apply]
  exact hσ.mfderiv_flowOf_hamiltonianVectorField_of_mlieDerivForm_eq hZ (hdom s).1 (hLiou s)
    (hF _ (by rw [(hdom s).2, hδF]; exact hct)) (hloc s)

/-- *Almost existence gives existence along a field that is Liouville near the level.* Let {lean}`Z`
be a $`C^1` vector field, not necessarily complete, with maximal flow $`\varphi`, on a manifold with
a nondegenerate two-form {lean}`σ`. Let {lean}`F` be differentiable on the band
$`c - \varepsilon < F < c + \varepsilon`, let {lean}`Z` be a Liouville field of {lean}`σ` there,
$`L_Z \sigma = \sigma`, and let the flow translate {lean}`F` across the band: whenever $`F(x)` and
$`F(x) + t` lie in the band, $`\varphi_t x` is defined and $`F(\varphi_t x) = F(x) + t`. Let these
motions preserve {lean}`W`, as they do when {lean}`W` is the whole manifold. If the level
$`F^{-1}(c)` has the contractible almost existence property in {lean}`W`, then it carries a closed
characteristic contractible in {lean}`W`.

Some nearby level $`F^{-1}(c')` carries a closed characteristic contractible in {lean}`W`, and
$`\varphi_{c - c'}` carries it to one of $`F^{-1}(c)`; the times between $`0` and $`c - c'` move the
first loop to the second inside {lean}`W`. -/
theorem hasContractibleClosedCharacteristic_of_mlieDerivForm_eq {ε : ℝ} (hε : 0 < ε)
    (hZσ : ∀ x, F x ∈ Ioo (c - ε) (c + ε) → mlieDerivForm Z σ.val x = σ.val x)
    (hF : ∀ x, F x ∈ Ioo (c - ε) (c + ε) → MDifferentiableAt I 𝓘(ℝ) F x)
    (hFZ : ∀ x t, F x ∈ Ioo (c - ε) (c + ε) → F x + t ∈ Ioo (c - ε) (c + ε) →
      (t, x) ∈ flowDomain Z ∧ F (flowOf Z t x) = F x + t)
    (hW : ∀ x t, x ∈ W → F x ∈ Ioo (c - ε) (c + ε) → F x + t ∈ Ioo (c - ε) (c + ε) →
      flowOf Z t x ∈ W)
    (h : σ.HasContractibleAlmostExistence W F c) :
    σ.HasContractibleClosedCharacteristic W F c := by
  -- Some nearby level `F⁻¹(c')` carries a closed characteristic `γ` contractible in `W`.
  obtain ⟨c', hc', hcc⟩ := h.exists_hasContractibleClosedCharacteristic hε fun _ ↦
    isRegularValue_of_apply_flowOf_eq_add hZ hF fun x t hx hxt ↦ (hFZ x t hx hxt).2
  obtain ⟨T, γ, hT, hγ, -, ⟨s₀, hs₀⟩, hlev, g, hg, hgγ⟩ :=
    SmoothTwoForm.hasContractibleClosedCharacteristic_iff.1 hcc
  -- It is flowed to the level `c` for the time `t = c - c'`; the times `u t`, `u ∈ [0, 1]`, keep
  -- `F` in the band.
  set t := c - c'
  have hcJ : c ∈ Ioo (c - ε) (c + ε) := ⟨by linarith, by linarith⟩
  have hJ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : c' + u * t ∈ Ioo (c - ε) (c + ε) :=
    (convex_Ioo _ _).add_smul_sub_mem hc' hcJ hu
  have hγJ (s : ℝ) : F (γ s) ∈ Ioo (c - ε) (c + ε) := by rw [hlev]; exact hc'
  have hγtJ (s : ℝ) : F (γ s) + t ∈ Ioo (c - ε) (c + ε) := by
    rw [hlev, add_sub_cancel]; exact hcJ
  have hdom (s : ℝ) : (t, γ s) ∈ flowDomain Z ∧ F (flowOf Z t (γ s)) = c := by
    obtain ⟨hd, he⟩ := hFZ (γ s) t (hγJ s) (hγtJ s)
    rw [hlev, add_sub_cancel] at he
    exact ⟨hd, he⟩
  -- So `φₜ ∘ γ` is an integral curve of `eᵗ X_F`.
  have hγt : IsMIntegralCurve (flowOf Z t ∘ γ)
      ((Real.exp (-t))⁻¹ • σ.hamiltonianVectorField F) := by
    rw [Real.exp_neg, inv_inv]
    exact hσ.isMIntegralCurve_flowOf_comp_of_mlieDerivForm_eq hZ hZσ hF hFZ hγ hlev hc'
      (by rw [add_sub_cancel]; exact hcJ)
  -- Its loop is contractible in `W`.
  have hgF (z : AddCircle T) : F (g z) = c' := by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact (congrArg F (hgγ s)).trans (hlev s)
  obtain ⟨g', hg', hgg'⟩ := exists_nullhomotopic_flowOf_comp hZ hg
    (fun z ↦ (hFZ _ t (by rw [hgF]; exact hc') (by simpa [hgF] using hJ 1 ⟨zero_le_one, le_rfl⟩)).1)
    (fun z u hu ↦ hW _ _ (g z).property (by rw [hgF]; exact hc') (by rw [hgF]; exact hJ u hu))
  refine (SmoothTwoForm.hasContractibleClosedCharacteristicOfPeriodLE_of_isMIntegralCurve_smul hT
    (Real.exp_pos (-t)).ne' hγt ⟨s₀, fun h ↦ hs₀ ?_⟩ (fun s ↦ (hdom s).2)
    ⟨g', hg', fun s ↦ by rw [hgg', hgγ, Function.comp_apply]⟩).hasContractibleClosedCharacteristic
  -- `φₜ` is injective along `γ`, since `φ_{-t}` undoes it.
  rw [← flowOf_neg_flowOf hZ (hdom s₀).1, ← flowOf_neg_flowOf hZ (hdom 0).1]
  exact congrArg (flowOf Z (-t)) h

end Band

end SmoothTwoForm.IsNondegenerate

namespace IsLiouvilleVectorField

/-! ### The local Liouville flow -/

section Local

variable (hZσ : IsLiouvilleVectorField σ.val Z) (hσ : σ.IsNondegenerate)
  (hZ : ContMDiff I I.tangent 1 (T% Z))
include hZσ hσ hZ

/-- *Almost existence gives existence along a local Liouville flow.* Let {lean}`Z` be a $`C^1`
Liouville vector field of a nondegenerate two-form {lean}`σ`, not necessarily complete, with maximal
flow $`\varphi`. Let {lean}`F` be differentiable on the band
$`c - \varepsilon < F < c + \varepsilon`, and let the flow translate {lean}`F` across the band:
whenever $`F(x)` and $`F(x) + t` lie in the band, $`\varphi_t x` is defined and
$`F(\varphi_t x) = F(x) + t`. Let these motions preserve {lean}`W`, as they do when {lean}`W` is the
whole manifold. If the level $`F^{-1}(c)` has the contractible almost existence property in
{lean}`W`, then it carries a closed characteristic contractible in {lean}`W`. -/
theorem hasContractibleClosedCharacteristic {ε : ℝ}
    (hε : 0 < ε) (hF : ∀ x, F x ∈ Ioo (c - ε) (c + ε) → MDifferentiableAt I 𝓘(ℝ) F x)
    (hFZ : ∀ x t, F x ∈ Ioo (c - ε) (c + ε) → F x + t ∈ Ioo (c - ε) (c + ε) →
      (t, x) ∈ flowDomain Z ∧ F (flowOf Z t x) = F x + t)
    (hW : ∀ x t, x ∈ W → F x ∈ Ioo (c - ε) (c + ε) → F x + t ∈ Ioo (c - ε) (c + ε) →
      flowOf Z t x ∈ W)
    (h : σ.HasContractibleAlmostExistence W F c) :
    σ.HasContractibleClosedCharacteristic W F c :=
  hσ.hasContractibleClosedCharacteristic_of_mlieDerivForm_eq hZ hε
    (fun _ _ ↦ congrFun (isLiouvilleVectorField_iff.1 hZσ) _) hF hFZ hW h

end Local

/-! ### The complete Liouville flow -/

section Complete

variable (hZσ : IsLiouvilleVectorField σ.val Z) (hσ : σ.IsNondegenerate)
  (hc : IsCompleteVectorField Z) (hZ : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z))
include hZσ hσ hc hZ

/-- *The Liouville flow conjugates closed characteristics.* Let {lean}`Z` be a complete smooth
Liouville vector field of a nondegenerate two-form {lean}`σ`, with flow $`\psi`, and let {lean}`F`
be differentiable along its level $`F^{-1}(c)`. Then the level {lean}`c` of $`F \circ \psi_{-t}`,
the image $`\psi_t(F^{-1}(c))`, carries a closed characteristic contractible in $`\psi_t(W)` exactly
when $`F^{-1}(c)` carries one contractible in {lean}`W`. -/
theorem hasContractibleClosedCharacteristic_image_flowOf_iff (t : ℝ)
    (hF : ∀ x, F x = c → MDifferentiableAt I 𝓘(ℝ) F x) :
    σ.HasContractibleClosedCharacteristic (flowOf Z t '' W) (F ∘ flowOf Z (-t)) c ↔
      σ.HasContractibleClosedCharacteristic W F c := by
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZ.of_le (by simp)
  set ψ := globalFlowDiffeomorph hc le_top hZ t
  have hψ : ⇑ψ = flowOf Z t := funext fun x ↦ by
    rw [globalFlowDiffeomorph_apply, flowOf_eq_globalFlow hZ1 hc]
  have hψs : ⇑ψ.symm = flowOf Z (-t) := funext fun x ↦ by
    rw [globalFlowDiffeomorph_symm_apply, flowOf_eq_globalFlow hZ1 hc]
  -- The time-`t` map is conformally symplectic, `ψ_t^* σ = e^t σ`.
  have hpull : SmoothForm.mpullback ψ ψ.contMDiff σ = Real.exp t • σ := Subtype.ext <| by
    rw [SmoothForm.coe_mpullback, hψ, flowOf_eq_globalFlow hZ1 hc]
    exact hZσ.mpullback_globalFlow_eq_exp_smul hc (hZ.of_le (by simp)) σ.mdifferentiable t
  rw [← hψ, ← hψs]
  exact hσ.hasContractibleClosedCharacteristic_image_iff_of_mpullback_eq_smul ψ
    (Real.exp_pos t).ne' hpull hF

/-- *Almost existence gives existence along a Liouville flow.* Let {lean}`Z` be a complete smooth
Liouville vector field of a nondegenerate two-form {lean}`σ`, with flow $`\psi`, and let {lean}`F`
be differentiable on the band $`c - \varepsilon < F < c + \varepsilon` and translated by the flow
there: $`F(\psi_t x) = F(x) + t` whenever both values lie in the band. If the level $`F^{-1}(c)` has
the contractible almost existence property in {lean}`W`, then it carries a closed characteristic
contractible in $`\psi_t(W)` for some $`|t| < \varepsilon`. -/
theorem exists_hasContractibleClosedCharacteristic_image_flowOf {ε : ℝ} (hε : 0 < ε)
    (hF : ∀ x, F x ∈ Ioo (c - ε) (c + ε) → MDifferentiableAt I 𝓘(ℝ) F x)
    (hFZ : ∀ x t, F x ∈ Ioo (c - ε) (c + ε) → F x + t ∈ Ioo (c - ε) (c + ε) →
      F (flowOf Z t x) = F x + t)
    (h : σ.HasContractibleAlmostExistence W F c) :
    ∃ t ∈ Ioo (-ε) ε, σ.HasContractibleClosedCharacteristic (flowOf Z t '' W) F c := by
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZ.of_le (by simp)
  have hψ := flowOf_eq_globalFlow hZ1 hc
  -- Every value in the band is regular: `F` grows at unit speed along the flow, so `dF(Z) = 1`.
  have hreg : ∀ c' ∈ Ioo (c - ε) (c + ε), IsRegularValue I 𝓘(ℝ) F c' :=
    fun _ ↦ isRegularValue_of_apply_flowOf_eq_add hZ1 hF hFZ
  -- Some nearby level `F⁻¹(c')` carries a closed characteristic contractible in `W`.
  obtain ⟨c', hc'ε, hcc'⟩ := h.exists_hasContractibleClosedCharacteristic hε hreg
  -- Flow it back to the level `c`, for time `t = c - c'`.
  set t := c - c'
  refine ⟨t, ⟨by linarith [hc'ε.2], by linarith [hc'ε.1]⟩, ?_⟩
  have hct : c' + t ∈ Ioo (c - ε) (c + ε) := by
    rw [add_sub_cancel]
    exact ⟨by linarith, by linarith⟩
  have hinv (y : M) : flowOf Z t (flowOf Z (-t) y) = y := flowOf_flowOf_neg hZ1 hc t y
  have h1 := (hZσ.hasContractibleClosedCharacteristic_image_flowOf_iff hσ hc hZ t
    fun x hx ↦ hF x (hx ▸ hc'ε)).2 hcc'
  refine h1.of_hamiltonianVectorField_eq_smul one_ne_zero (fun x hx ↦ ?_) fun x hx ↦ ?_
  · -- The level `c'` of `F ∘ ψ_{-t}` is the level `c` of `F`.
    rw [Function.comp_apply] at hx
    rw [← hinv x, hFZ _ t (hx ▸ hc'ε) (hx ▸ hct), hx, add_sub_cancel]
  · -- Near this level, `F = F ∘ ψ_{-t} + t`, so the two functions have the same Hamiltonian
    -- vector field there.
    rw [Function.comp_apply] at hx
    have hG : MDifferentiableAt I 𝓘(ℝ) (F ∘ flowOf Z (-t)) x := by
      refine (hF _ (hx ▸ hc'ε)).comp x ?_
      rw [hψ]
      exact (contMDiff_globalFlow_apply hc (n := 1) le_rfl hZ1 (-t) x).mdifferentiableAt
        one_ne_zero
    have heq : F =ᶠ[𝓝 x] (fun z ↦ z + t) ∘ (F ∘ flowOf Z (-t)) := by
      filter_upwards [hG.continuousAt.preimage_mem_nhds ((isOpen_Ioo.inter
        (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : ℝ ↦ z + t))).mem_nhds
          (by rw [Function.comp_apply, hx]; exact ⟨hc'ε, hct⟩))] with y hy
      rw [Function.comp_apply, Function.comp_apply, ← hFZ _ t hy.1 hy.2, hinv]
    rw [one_smul, SmoothTwoForm.hamiltonianVectorField_def, heq.mvfderiv_eq,
      ← SmoothTwoForm.hamiltonianVectorField_def,
      SmoothTwoForm.hamiltonianVectorField_comp (by fun_prop) hG]
    simp

omit hZ in
/-- *Almost existence gives existence along a Liouville flow*, for contractibility in the whole
manifold. Under the hypotheses of
{name}`TauCeti.IsLiouvilleVectorField.exists_hasContractibleClosedCharacteristic_image_flowOf`, with
{lean}`Z` only $`C^1`, if the level $`F^{-1}(c)` has the contractible almost existence property in
{lean}`M`, then it carries a closed characteristic contractible in {lean}`M`. -/
theorem hasContractibleClosedCharacteristic_univ (hZ : ContMDiff I I.tangent 1 (T% Z)) {ε : ℝ}
    (hε : 0 < ε) (hF : ∀ x, F x ∈ Ioo (c - ε) (c + ε) → MDifferentiableAt I 𝓘(ℝ) F x)
    (hFZ : ∀ x t, F x ∈ Ioo (c - ε) (c + ε) → F x + t ∈ Ioo (c - ε) (c + ε) →
      F (flowOf Z t x) = F x + t)
    (h : σ.HasContractibleAlmostExistence univ F c) :
    σ.HasContractibleClosedCharacteristic univ F c :=
  hZσ.hasContractibleClosedCharacteristic hσ hZ hε hF
    (fun x t hx hxt ↦ ⟨hc.mem_flowDomain t x, hFZ x t hx hxt⟩) (fun _ _ _ _ _ ↦ mem_univ _) h

end Complete

end IsLiouvilleVectorField

namespace IsLiouvilleCompletion

variable {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {U : Set M} {T : ℝ}

/-- *Almost existence gives existence on the cylindrical end of a completion.* Let {lean}`M` be a
completion of the Liouville domain {lean}`W`, with Liouville field {lean}`Z`, Liouville flow $`\psi`
and radial coordinate $`r`, and let $`T > 0`. If the level {lean}`T` of the time coordinate
$`\log r`, the hypersurface $`\psi_T(\partial W)`, has the contractible almost existence property in
{lean}`U`, then it carries a closed characteristic contractible in $`\psi_t(U)` for some $`|t| < T`.
-/
theorem exists_hasContractibleClosedCharacteristic_image_flowOf (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hT : 0 < T)
    (hae : ω.HasContractibleAlmostExistence U
      (fun x ↦ Real.log (liouvilleRadialCoordinate Z W x)) T) :
    ∃ t ∈ Ioo (-T) T, ω.HasContractibleClosedCharacteristic (flowOf Z t '' U)
      (fun x ↦ Real.log (liouvilleRadialCoordinate Z W x)) T := by
  have hZs := h.contMDiff_of_interior_eq hZ
  have hZσ : IsLiouvilleVectorField ω.val Z := by
    have := isLiouvilleVectorField_mextDeriv_of_interior_eq (α.isSmoothForm.of_le (by simp))
      (hZs.mdifferentiable (by simp)) (by rw [h.mextDeriv_eq, hZ])
    rwa [h.mextDeriv_eq] at this
  -- The band `0 < log r < 2T` lies outside `W`, where `log r` is smooth.
  have hband (x : M) (hx : Real.log (liouvilleRadialCoordinate Z W x) ∈ Ioo (T - T) (T + T)) :
      x ∉ W := by
    rw [sub_self] at hx
    exact (h.one_lt_liouvilleRadialCoordinate_iff hZ).1 ((Real.log_pos_iff
      (zero_le_one.trans (one_le_liouvilleRadialCoordinate Z W x))).1 hx.1)
  refine hZσ.exists_hasContractibleClosedCharacteristic_image_flowOf h.isNondegenerate
    (h.isCompleteVectorField hZ) hZs hT (fun x hx ↦ ?_) (fun x t hx hxt ↦ ?_) hae
  · exact (h.contMDiffAt_log_liouvilleRadialCoordinate hZ (hband x hx)).mdifferentiableAt
      (by simp)
  · rw [sub_self] at hxt
    exact h.log_liouvilleRadialCoordinate_flowOf hZ (fun hi ↦ hband x hx (interior_subset hi))
      hxt.1.le

/-- *Almost existence gives existence on the cylindrical end of a completion*, for contractibility
in the completion. Let {lean}`M` be a completion of the Liouville domain {lean}`W`, with radial
coordinate $`r`, and let $`T > 0`. If the level {lean}`T` of $`\log r`, the hypersurface
$`\psi_T(\partial W)`, has the contractible almost existence property in {lean}`M`, then it carries
a closed characteristic contractible in {lean}`M`. -/
theorem hasContractibleClosedCharacteristic_univ
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hT : 0 < T)
    (hae : ω.HasContractibleAlmostExistence univ
      (fun x ↦ Real.log (liouvilleRadialCoordinate Z W x)) T) :
    ω.HasContractibleClosedCharacteristic univ
      (fun x ↦ Real.log (liouvilleRadialCoordinate Z W x)) T := by
  obtain ⟨t, -, ht⟩ := h.exists_hasContractibleClosedCharacteristic_image_flowOf hZ hT hae
  rwa [image_univ_of_surjective (flowOf_surjective ((h.contMDiff_of_interior_eq hZ).of_le
    (by simp)) (h.isCompleteVectorField hZ) t)] at ht

end IsLiouvilleCompletion

end TauCeti
