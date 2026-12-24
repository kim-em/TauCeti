/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
import TauCeti.Geometry.Symplectic.ConleyZehnder.Lagrangian
import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
import TauCeti.Geometry.Symplectic.WittExtension
import TauCeti.Topology.VectorBundle.Contractible
import scripts.DocRoles

set_option doc.verso true

/-!
# The Conley–Zehnder index in frames adapted to a Lagrangian distribution

Let $`\sigma` be a smooth two-form on a manifold $`M`, $`\gamma : [0, 1] \to M` a path and
$`\Phi(t)` a family of linear isomorphisms along $`\gamma` preserving $`\sigma`, such as the
linearized flow along a periodic orbit of a Hamiltonian. Its Conley–Zehnder index read in a
symplectic frame $`\chi` along $`\gamma` ({name}`TauCeti.SmoothTwoForm.frameConleyZehnderIndex`)
depends on the frame: changing the frame by a loop $`g` of linear symplectic maps of the model adds
$`2 \mu(g)` ({name}`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_add_maslovIndex`).

Fix a Lagrangian subspace $`L_0` of the model $`(W, \omega_0)`, and suppose that the frames carry
$`L_0` onto prescribed subspaces $`\Lambda(t)` of the tangent spaces along $`\gamma`, for instance
the vertical tangent spaces of a cotangent bundle. Two such frames differ by a loop preserving
$`L_0`, whose Maslov index vanishes ({name}`TauCeti.SymplecticForm.maslovIndex_eq_zero_of_mapsTo`).
So all frames adapted to $`\Lambda` give the same index:

* for frames with the same model whose change of frame is a loop
  ({forward}`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_of_map_eq`);
* for frames with arbitrary models $`(W, \omega_0, L_0)` and $`(W', \omega', L_0')` whose change of
  frame is a loop ({forward}`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_of_map_eq_of_map_eq`):
  a linear symplectomorphism $`W \simeq W'` carrying $`L_0` onto $`L_0'`
  ({name}`TauCeti.SymplecticForm.exists_isSymplectomorphism_map_eq`) moves both frames to one model.

So the Conley–Zehnder index of a periodic orbit in a cotangent bundle, read in frames that send
the vertical tangent spaces to a fixed Lagrangian of the model, does not depend on the choice among
such frames whose change of frame is a loop. This file constructs no such frame. Without the
Lagrangian condition the index does depend on the frame: along the constant loop at a point, a
frame rotating once in a symplectic plane of the model changes the index by $`2`.

Along a loop whose pulled-back tangent bundle is not orientable, frames adapted to the vertical
distribution are not periodic but _twisted_: $`\chi 1 = \chi 0 \circ T` for an involution $`T` of
the model preserving $`L_0`. Correcting all of them by one path $`B` of linear symplectic maps from
the identity to $`T` makes them periodic, and the corrected frames still give the same index
({forward}`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_of_map_eq_of_monodromy`): their change
of frame is conjugate by $`B` to the twisted change of frame of the original frames, which preserves
$`L_0` ({name}`TauCeti.SymplecticForm.maslovIndex_eq_zero_of_mul_eq_mul`).

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsSymplecticFrame.isLagrangian_map_iff`: a symplectic frame
  carries a subspace of the model onto a Lagrangian subspace exactly when the subspace is
  Lagrangian.
* {forward}`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_of_map_eq`: two symplectic frames with
  the same model whose change of frame is a loop, carrying a Lagrangian of the model to the same
  subspaces along $`\gamma`, give the same index.
* {forward}`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_of_map_eq_of_map_eq`: two symplectic
  frames, with any models and with a loop as change of frame, adapted to the same subspaces along
  $`\gamma` through Lagrangians of their models, give the same index.
* {forward}`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_of_map_eq_of_monodromy`: two frames
  adapted to a Lagrangian and twisted by the same involution give the same index once corrected by a
  common path from the identity to the twist.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.2 (the canonical grading of Floer
  homology of cotangent bundles).
* M. Abouzaid, _Symplectic cohomology and Viterbo's theorem_, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. *24*, EMS, 2015, §1.4 (gradings from trivializations
  of the vertical distribution).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}
  {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  {ω₀ : SymplecticForm W} {ω' : SymplecticForm W'} {L₀ : Submodule ℝ W} {L₀' : Submodule ℝ W'}
  {γ : unitInterval → M} {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- *Symplectic frames match Lagrangian subspaces.* For a symplectic frame {lean}`φ` along {lean}`f`
and a point {lean}`y`, a subspace {lean}`L₀` of the model is Lagrangian exactly when its image under
$`\varphi(y)` is a Lagrangian subspace of the tangent space at {lean}`f y`, for the symplectic form
that the nondegenerate two-form {lean}`σ` induces there. -/
theorem IsSymplecticFrame.isLagrangian_map_iff {Y : Type*} [TopologicalSpace Y] {f : Y → M}
    {φ : ∀ y, W ≃L[ℝ] TangentSpace I (f y)} (hφ : IsSymplecticFrame σ ω₀ f φ)
    (h : σ.IsNondegenerate) (y : Y) :
    (h.symplecticFormAt (f y)).IsLagrangian (L₀.map (φ y : W →ₗ[ℝ] TangentSpace I (f y))) ↔
      ω₀.IsLagrangian L₀ :=
  SymplecticForm.IsSymplectomorphism.isLagrangian_map_iff (e := (φ y).toLinearEquiv) <|
    SymplecticForm.isSymplectomorphism_iff.2 fun v w ↦
      (h.symplecticFormAt_apply (f y) _ _).trans (hφ.apply_apply y v w)

/-- *Frames adapted to a Lagrangian give the same Conley–Zehnder index.* Let {lean}`χ` and
{lean}`χ'` be symplectic frames along {lean}`γ` with model $`(W, \omega_0)` whose change of frame
$`t \mapsto \chi(t)^{-1} \circ \chi'(t)` is a loop, for instance periodic frames along a loop. If
they carry a Lagrangian subspace {lean}`L₀` of the model to the same subspaces of the tangent spaces
along {lean}`γ`, then the Conley–Zehnder index of {lean}`Φ` read in {lean}`χ'` equals its index read
in {lean}`χ`. -/
theorem frameConleyZehnderIndex_eq_of_map_eq {χ χ' : ∀ t, W ≃L[ℝ] TangentSpace I (γ t)}
    (hχ : IsSymplecticFrame σ ω₀ γ χ) (hχ' : IsSymplecticFrame σ ω₀ γ χ')
    (hper : (χ' 0).trans (χ 0).symm = (χ' 1).trans (χ 1).symm) (hL₀ : ω₀.IsLagrangian L₀)
    (hL : ∀ t, L₀.map (χ' t : W →ₗ[ℝ] TangentSpace I (γ t)) =
      L₀.map (χ t : W →ₗ[ℝ] TangentSpace I (γ t)))
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex ω₀ hχ' hΦ hΦσ = frameConleyZehnderIndex ω₀ hχ hΦ hΦσ := by
  -- The change of frame `χ(t)⁻¹ ∘ χ'(t)` maps `L₀` into itself, so its Maslov index vanishes.
  rw [frameConleyZehnderIndex_eq_add_maslovIndex hχ hχ' hper hΦ hΦσ,
    SymplecticForm.maslovIndex_eq_zero_of_mapsTo hL₀ _ _ fun t v hv ↦ ?_, Int.cast_zero,
    mul_zero, add_zero]
  obtain ⟨w, hw, hwv⟩ : χ' t v ∈ L₀.map (χ t : W →ₗ[ℝ] TangentSpace I (γ t)) :=
    hL t ▸ Submodule.mem_map_of_mem hv
  rw [transitionLoop_apply, ← hwv]
  simpa using hw

/-- *The Conley–Zehnder index in frames adapted to a distribution of subspaces.* Let $`\Lambda(t)`
be subspaces of the tangent spaces along {lean}`γ`, and let {lean}`χ` and {lean}`χ'` be symplectic
frames along {lean}`γ`, with models $`(W, \omega_0)` and $`(W', \omega')`, whose change of frame
$`t \mapsto \chi(t)^{-1} \circ \chi'(t)` is a loop, for instance periodic frames along a loop. If
{lean}`χ` carries a Lagrangian subspace {lean}`L₀` of {lean}`W` onto {lean}`Λ`, and {lean}`χ'` a
subspace {lean}`L₀'` of {lean}`W'` onto {lean}`Λ`, then the Conley–Zehnder index of {lean}`Φ` is the
same in both frames. (Then {lean}`L₀'` is Lagrangian too.) -/
theorem frameConleyZehnderIndex_eq_of_map_eq_of_map_eq
    {χ : ∀ t, W ≃L[ℝ] TangentSpace I (γ t)} {χ' : ∀ t, W' ≃L[ℝ] TangentSpace I (γ t)}
    (hχ : IsSymplecticFrame σ ω₀ γ χ) (hχ' : IsSymplecticFrame σ ω' γ χ')
    (hper : (χ' 0).trans (χ 0).symm = (χ' 1).trans (χ 1).symm) (hL₀ : ω₀.IsLagrangian L₀)
    {Λ : ∀ t, Submodule ℝ (TangentSpace I (γ t))}
    (hL : ∀ t, L₀.map (χ t : W →ₗ[ℝ] TangentSpace I (γ t)) = Λ t)
    (hL' : ∀ t, L₀'.map (χ' t : W' →ₗ[ℝ] TangentSpace I (γ t)) = Λ t)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex ω' hχ' hΦ hΦσ = frameConleyZehnderIndex ω₀ hχ hΦ hΦσ := by
  -- At time `0` the frames differ by the linear symplectomorphism `χ'(0)⁻¹ ∘ χ(0)`, which carries
  -- `L₀` onto `L₀'`; so `L₀'` is Lagrangian.
  have hL₀' : ω'.IsLagrangian L₀' := by
    have hψ : SymplecticForm.IsSymplectomorphism ω₀ ω'
        ((χ 0).toLinearEquiv.trans (χ' 0).toLinearEquiv.symm) :=
      SymplecticForm.isSymplectomorphism_iff.2 fun u v ↦ by
        rw [← hχ'.apply_apply 0, ← hχ.apply_apply 0]
        simp
    have hψL : L₀.map ((χ 0).toLinearEquiv.trans (χ' 0).toLinearEquiv.symm).toLinearMap = L₀' := by
      rw [LinearEquiv.coe_trans, Submodule.map_comp, Submodule.map_symm_eq_iff]
      exact (hL' 0).trans (hL 0).symm
    exact hψL ▸ hψ.isLagrangian_map_iff.2 hL₀
  -- Move the model of `χ'` to `(W, ω₀)` by a linear symplectomorphism carrying `L₀` onto `L₀'`.
  have hdim : finrank ℝ W = finrank ℝ W' :=
    ((χ 0).toLinearEquiv.finrank_eq).trans (χ' 0).toLinearEquiv.finrank_eq.symm
  obtain ⟨e, he, heL⟩ := SymplecticForm.exists_isSymplectomorphism_map_eq ω₀ ω' hdim hL₀ hL₀'
  have he' : ∀ v w, ω' (e.toContinuousLinearEquiv v) (e.toContinuousLinearEquiv w) = ω₀ v w :=
    he.apply
  rw [← frameConleyZehnderIndex_trans hχ' e.toContinuousLinearEquiv he' hΦ hΦσ]
  -- Composing with `e` keeps the change of frame a loop.
  have hper_e : ((e.toContinuousLinearEquiv.trans (χ' 0)).trans (χ 0).symm) =
      ((e.toContinuousLinearEquiv.trans (χ' 1)).trans (χ 1).symm) :=
    ContinuousLinearEquiv.ext <| funext fun v ↦ DFunLike.congr_fun hper (e v)
  refine frameConleyZehnderIndex_eq_of_map_eq hχ (hχ'.trans _ he') hper_e hL₀ (fun t ↦ ?_) hΦ hΦσ
  -- Both sides are the image of `L₀` under `v ↦ χ'(t) (e v)`.
  rw [hL, ← hL', ← heL, ← Submodule.map_comp]
  exact congrArg L₀.map (LinearMap.ext fun v ↦ ContinuousLinearEquiv.trans_apply _ _ v)

/-- *Twisted frames adapted to a Lagrangian, made periodic by a common path, give the same index.*
Let {lean}`χ` and {lean}`χ'` be symplectic frames along {lean}`γ` with model $`(W, \omega_0)`,
carrying a Lagrangian subspace {lean}`L₀` of the model to the same subspaces of the tangent spaces
along {lean}`γ`, and twisted by the same involution {lean}`T` of the model mapping {lean}`L₀` into
itself: $`\chi 1 = \chi 0 \circ T` and $`\chi' 1 = \chi' 0 \circ T`. Let {lean}`B` be a continuous
path of linear symplectic automorphisms of the model from the identity to {lean}`T`, so that the
frames $`\chi \circ B` and $`\chi' \circ B` take the same values at the two ends. Then the
Conley–Zehnder index of {lean}`Φ` read in $`\chi' \circ B` equals its index read in $`\chi \circ B`.

The change of frame $`B^{-1} g B` of the corrected frames, with
$`g(t) = \chi(t)^{-1} \circ \chi'(t)`, is a loop of Maslov index zero
({name}`TauCeti.SymplecticForm.maslovIndex_eq_zero_of_mul_eq_mul`): $`g` maps {lean}`L₀` into itself
and runs from $`g(0)` to $`T \circ g 0 \circ T`. -/
theorem frameConleyZehnderIndex_eq_of_map_eq_of_monodromy
    {χ χ' : ∀ t, W ≃L[ℝ] TangentSpace I (γ t)} (hχ : IsSymplecticFrame σ ω₀ γ χ)
    (hχ' : IsSymplecticFrame σ ω₀ γ χ') {T : W ≃L[ℝ] W} (hT : ∀ v, T (T v) = v)
    (hχT : ∀ v, χ 1 v = χ 0 (T v)) (hχ'T : ∀ v, χ' 1 v = χ' 0 (T v))
    (hL₀ : ω₀.IsLagrangian L₀) (hTL : ∀ v ∈ L₀, T v ∈ L₀)
    (hL : ∀ t, L₀.map (χ' t : W →ₗ[ℝ] TangentSpace I (γ t)) =
      L₀.map (χ t : W →ₗ[ℝ] TangentSpace I (γ t)))
    {B : unitInterval → W ≃L[ℝ] W} (hB : Continuous fun t ↦ (B t : W →L[ℝ] W))
    (hBω : ∀ t v w, ω₀ (B t v) (B t w) = ω₀ v w) (hB₀ : ∀ v, B 0 v = v)
    (hB₁ : ∀ v, B 1 v = T v)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex ω₀ (hχ'.trans_of_continuous hB hBω) hΦ hΦσ =
      frameConleyZehnderIndex ω₀ (hχ.trans_of_continuous hB hBω) hΦ hΦσ := by
  have hχs (v : W) : (χ 1).symm (χ' 0 v) = T ((χ 0).symm (χ' 0 v)) :=
    (χ 1).symm_apply_eq.2 (by rw [hχT, hT]; exact ((χ 0).apply_symm_apply _).symm)
  have hB₀s (v : W) : (B 0).symm v = v := (B 0).symm_apply_eq.2 (hB₀ v).symm
  have hB₁s (v : W) : (B 1).symm v = T v := (B 1).symm_apply_eq.2 (by rw [hB₁, hT])
  -- The frames `χ ∘ B` and `χ' ∘ B` take the same values at the two ends.
  have hper : ((B 0).trans (χ' 0)).trans ((B 0).trans (χ 0)).symm =
      ((B 1).trans (χ' 1)).trans ((B 1).trans (χ 1)).symm := by
    ext v
    -- Unfold the composites pointwise; their middle factors are only definitionally typed.
    change (B 0).symm ((χ 0).symm (χ' 0 (B 0 v))) = (B 1).symm ((χ 1).symm (χ' 1 (B 1 v)))
    rw [hB₀, hB₀s, hB₁, hB₁s, hχ'T, hT, hχs, hT]
  rw [frameConleyZehnderIndex_eq_add_maslovIndex (hχ.trans_of_continuous hB hBω)
      (hχ'.trans_of_continuous hB hBω) hper hΦ hΦσ, add_eq_left, mul_eq_zero,
    Int.cast_eq_zero]
  refine Or.inr ?_
  -- The change of frame `g(t) = χ(t)⁻¹ ∘ χ'(t)` of the twisted frames, from `g 0` to `T g 0 T`.
  let gP : Path (((χ' 0).trans (χ 0).symm : W ≃L[ℝ] W) : W →L[ℝ] W)
      (((χ' 1).trans (χ 1).symm : W ≃L[ℝ] W) : W →L[ℝ] W) :=
    { toFun t := ((χ' t).trans (χ t).symm : W ≃L[ℝ] W)
      continuous_toFun := continuous_trans_symm_of_continuous_frame hχ'.continuous hχ.continuous
      source' := rfl
      target' := rfl }
  let bP : Path (B 0 : W →L[ℝ] W) (B 1) :=
    { toFun t := B t
      continuous_toFun := hB
      source' := rfl
      target' := rfl }
  have hgL (t : unitInterval) : Set.MapsTo (gP t) L₀ L₀ := fun v hv ↦ by
    obtain ⟨w, hw, hwv⟩ : χ' t v ∈ L₀.map (χ t : W →ₗ[ℝ] TangentSpace I (γ t)) :=
      hL t ▸ Submodule.mem_map_of_mem hv
    -- `gP t` is `χ(t)⁻¹ ∘ χ'(t)` by definition.
    change (χ t).symm (χ' t v) ∈ L₀
    rw [← hwv]
    simpa using hw
  -- The change of frame `B(t)⁻¹ g(t) B(t)` of the corrected frames is conjugate to `g` by `B`.
  refine SymplecticForm.maslovIndex_eq_zero_of_mul_eq_mul hL₀ (T := (T : W →L[ℝ] W))
    (ContinuousLinearMap.ext fun v ↦ hT v)
    (fun v w ↦ by simpa only [ContinuousLinearEquiv.coe_coe, hB₁] using hBω 1 v w)
    (fun v hv ↦ hTL v hv) bP (ContinuousLinearMap.ext fun v ↦ by simp [hB₀, hB₁]) hBω gP
    (ContinuousLinearMap.ext fun v ↦ by
      -- Unfold the composites pointwise, as above.
      change (χ 1).symm (χ' 1 v) = T ((χ 0).symm (χ' 0 (T v)))
      rw [hχ'T, hχs])
    (fun t ↦ hχ'.apply_trans_symm_apply hχ t) hgL _ _ fun t ↦ ?_
  ext v
  simp [bP, gP]

end TauCeti.SmoothTwoForm
