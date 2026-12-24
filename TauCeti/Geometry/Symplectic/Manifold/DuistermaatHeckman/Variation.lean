/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The Duistermaat–Heckman variation of reduced forms along a homotopy of levels

Let $`\sigma` be a closed two-form on a manifold $`M` and let $`\mu : M \to \mathfrak{g}^*` be a
moment map of an infinitesimal action $`Z \mapsto Z_M` of a Lie algebra $`\mathfrak{g}`, so that
$`\iota_{Z_M} \sigma = d \mu_Z`. Duistermaat and Heckman compare the reduced forms at two values
$`c_0` and $`c_1` by moving the level $`\mu^{-1}(c_0)` to the level $`\mu^{-1}(c_1)`. This file
proves the form-level identity behind that comparison.

Let $`\Phi : P \times [0, 1] \to M` be a smooth homotopy along which $`\mu` moves linearly from
$`c_0` to $`c_1`,

$`\mu (\Phi (p, t)) = c_0 + t (c_1 - c_0)`,

so that each slice $`\Phi_t = \Phi (\cdot, t)` maps $`P` into the level
$`\mu^{-1}(c_0 + t (c_1 - c_0))`, and let $`Y` be a vector field on $`P` that $`\Phi` carries to
$`Z_M` at every time, $`d\Phi(Y(p), 0) = Z_M(\Phi(p, t))`. In the application, $`P` is the level
$`\mu^{-1}(c_0)` of a free action, $`Y` is the fundamental vector field of $`Z` on it, and $`\Phi`
identifies the levels with $`P` equivariantly. The one-form

$`\eta = h(\Phi^* \sigma) = \int_0^1 \iota_t^* (\iota_{\partial_t} \Phi^* \sigma) \, dt`

on $`P`, the homotopy operator ({name}`TauCeti.homotopyOperator`) of $`\Phi^* \sigma`, then has the
following properties.

* *Normalization.* On the vector field $`Y` it takes the constant value
  $`\eta (Y) = -(c_1 - c_0)(Z)`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.homotopyOperator_mpullback_apply_eq_neg`, stated at
  one point $`p` for any tangent vector that $`\Phi` carries to $`Z_M` at every time). Indeed the
  integrand is $`\sigma(d\Phi(\partial_t), Z_M) = -d \mu_Z(d\Phi(\partial_t)) = -(c_1 - c_0)(Z)` at
  every time. The underlying statement for a single Hamiltonian function $`f` with
  $`f \circ \Phi = a + t b` is
  {forward}`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.homotopyOperator_mpullback_apply_eq_neg`.
* *Variation.* Its exterior derivative is the difference of the forms induced on $`P` by the two end
  slices, $`d \eta = \Phi_1^* \sigma - \Phi_0^* \sigma`, by the homotopy formula for closed forms
  ({name}`TauCeti.mextDeriv_homotopyOperator_mpullback`). So if a map $`\pi : P \to B` identifies
  the reduced spaces of both levels with $`B`, with reduced forms $`\omega_0` and $`\omega_1`
  characterized by $`\pi^* \omega_i = \Phi_i^* \sigma`, then $`\pi^* (\omega_1 - \omega_0) = d \eta`
  ({forward}`TauCeti.SmoothForm.mpullback_sub_eq_mextDeriv_homotopyOperator`, stated for closed
  forms of any positive degree).
* *Invariance.* If $`\Phi` intertwines maps $`g` of $`P` and $`\psi` of $`M` with
  $`\psi^* \sigma = \sigma`, so $`\Phi(g(p), t) = \psi(\Phi(p, t))`, then $`g^* \eta = \eta`
  ({name}`TauCeti.mpullback_homotopyOperator_mpullback_of_comp_eq`, a naturality property of the
  homotopy operator proved with it). For an equivariant $`\Phi` and a group acting by
  symplectomorphisms, $`\eta` is invariant.

For a circle ($`\mathfrak{g} = \mathbb{R}`) and $`c_1 \ne c_0`, the rescaled form
$`\alpha = \eta / (c_1 - c_0)` is thus an invariant one-form with $`\alpha (\xi_P) = -1` on the left
fundamental field of the generator, that is, a connection for the right action
$`z \cdot g = g^{-1} z` with $`\alpha(\xi^{\mathrm{right}}) = 1`, and the variation reads
$`\omega_1 - \omega_0 = (c_1 - c_0) F` for its curvature $`F`, with $`\pi^* F = d \alpha`. For a
torus the same normalization makes $`\eta` the pairing $`\langle c_1 - c_0, \alpha\rangle` with a
$`\mathfrak{t}`-valued connection on the vertical vectors. This is the form-level identity behind
the Duistermaat–Heckman variation
$`[\omega_{c_1}] = [\omega_{c_0}] + \langle c_1 - c_0, [F]\rangle`, with the sign fixed by the
convention $`\iota_{Z_M} \sigma = d \mu_Z`. The homotopy $`\Phi` is an input here: its construction
from horizontal transport over a chamber of regular values, and the identification of $`[F]` with a
Chern class independent of the connection, are not part of this file. Neither nondegeneracy of
$`\sigma` nor compactness of $`P` is used.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.homotopyOperator_mpullback_apply_eq_neg`:
  for a Hamiltonian $`f` growing linearly with slope $`b` along $`\Phi`, $`h(\Phi^* \sigma)(v) = -b`
  on a tangent vector $`v` carried to the Hamiltonian vector field.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.homotopyOperator_mpullback_apply_eq_neg`: for a moment
  map moving linearly from $`c_0` to $`c_1`, $`h(\Phi^* \sigma)(v) = -(c_1 - c_0)(Z)` on a tangent
  vector $`v` carried to $`Z_M`.
* {forward}`TauCeti.SmoothForm.mpullback_sub_eq_mextDeriv_homotopyOperator`: the variation
  $`\pi^* (\omega_1 - \omega_0) = d(h(\Phi^* \sigma))` of forms induced through $`\pi` by the end
  slices.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7 and Theorem 30.8).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  [IsManifold J ∞ P]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ∞ M]
  {Φ : P × Icc (0 : ℝ) 1 → M}

namespace SmoothTwoForm

variable {σ : SmoothTwoForm I M}

namespace IsHamiltonianVectorField

/-- *The homotopy operator on a Hamiltonian vector field.* Let {lean}`X` be a Hamiltonian vector
field of a function {lean}`f` for a two-form {lean}`σ`, $`\iota_X \sigma = d f`, and let
$`\Phi : P \times [0, 1] \to M` be a smooth homotopy along which {lean}`f` grows linearly,
$`f (\Phi (p, t)) = a + t b`. If {lean}`f` is differentiable along the path $`t \mapsto \Phi (p, t)`
and {lean}`Φ` carries a tangent vector {lean}`v` at {lean}`p` to {lean}`X` at every time, then the
one-form $`h(\Phi^* \sigma)` takes the value $`-b` on {lean}`v`: its integrand
$`\sigma(d\Phi(\partial_t), X) = -d f(d\Phi(\partial_t))` is $`-b` at every time. -/
theorem homotopyOperator_mpullback_apply_eq_neg {f : M → ℝ} {X : (x : M) → TangentSpace I x}
    (hX : σ.IsHamiltonianVectorField f X) (hΦ : ContMDiff (J.prod (𝓡∂ 1)) I ∞ Φ) {a b : ℝ}
    (hfΦ : ∀ p t, f (Φ (p, t)) = a + (t : ℝ) * b) {p : P}
    (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) f (Φ (p, t))) {v : TangentSpace J p}
    (hv : ∀ t, mfderiv (J.prod (𝓡∂ 1)) I Φ (p, t) (v, 0) = X (Φ (p, t))) :
    homotopyOperator (SmoothForm.mpullback Φ hΦ σ).val p ![v] = -b := by
  refine (homotopyOperator_apply_apply
    ((SmoothForm.mpullback Φ hΦ σ).isSmoothForm.of_le (by simp)) p ![v]).trans ?_
  -- The integrand is `-b` at every time.
  have key (t : Icc (0 : ℝ) 1) :
      (SmoothForm.mpullback Φ hΦ σ).val (p, t)
          (Matrix.vecCons ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))
            fun i ↦ ((![v] i : E), (0 : EuclideanSpace ℝ (Fin 1)))) = -b := by
    set w : TangentSpace (J.prod (𝓡∂ 1)) (p, t) := ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))
    have hΦd : MDifferentiableAt (J.prod (𝓡∂ 1)) I Φ (p, t) :=
      (hΦ.mdifferentiable (by simp)) (p, t)
    -- The derivative of `f` along the velocity `dΦ ∂_t` is the slope `b`.
    have hslope : mvfderiv I f (Φ (p, t)) (mfderiv (J.prod (𝓡∂ 1)) I Φ (p, t) w) = b := by
      have haff : HasDerivAt (fun s : ℝ ↦ a + s * b) b (t : ℝ) := by
        simpa using ((hasDerivAt_id (t : ℝ)).mul_const b).const_add a
      -- Along `Φ`, `f` is an affine function of the time coordinate, and the time component of
      -- `w` is the unit tangent vector `1` of `[0, 1]`.
      have hfΦ' : f ∘ Φ = ((fun s : ℝ ↦ a + s * b) ∘ Subtype.val) ∘ Prod.snd :=
        funext fun q ↦ hfΦ q.1 q.2
      rw [← mvfderiv_comp_apply (p, t) (hf t) hΦd, hfΦ', mvfderiv_comp_snd_apply]
      exact haff.mvfderiv_comp_subtypeVal_Icc_one
    rw [SmoothForm.mpullback_apply]
    -- The integrand is `σ (dΦ ∂_t, X) = -σ (X, dΦ ∂_t) = -d f (dΦ ∂_t)`.
    have hvec : (fun i ↦ mfderiv (J.prod (𝓡∂ 1)) I Φ (p, t)
        (Matrix.vecCons w (fun i ↦ ((![v] i : E), (0 : EuclideanSpace ℝ (Fin 1)))) i)) =
          ![mfderiv (J.prod (𝓡∂ 1)) I Φ (p, t) w, X (Φ (p, t))] := by
      ext i
      fin_cases i
      · rfl
      · exact hv t
    rw [hvec, ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_swap,
      isHamiltonianVectorField_iff.1 hX, hslope]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ -b) fun t _ ↦ key _).trans ?_
  simp

end IsHamiltonianVectorField

namespace IsMomentMap

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {a : InfinitesimalAction 𝔤 I M}
  {μ : M → Module.Dual ℝ 𝔤}

/-- *The homotopy operator on the fundamental vector field of a level homotopy.* Let {lean}`μ` be a
moment map for {lean}`σ`, and let $`\Phi : P \times [0, 1] \to M` be a smooth homotopy along which
{lean}`μ` moves linearly from {lean}`c₀` to {lean}`c₁`, $`\mu (\Phi (p, t)) = c_0 + t (c_1 - c_0)`.
If {lean}`Φ` carries a tangent vector {lean}`v` at {lean}`p` to the fundamental vector field $`Z_M`
at every time, then the one-form $`h(\Phi^* \sigma)` takes the value $`-(c_1 - c_0)(Z)` on
{lean}`v`. For a free action, with {lean}`v` the value at {lean}`p` of the fundamental vector field
of {lean}`Z` on {lean}`P`, this is the normalization $`\alpha (Z_P) = -Z` of a connection $`\alpha`
with $`h(\Phi^* \sigma) = \langle c_1 - c_0, \alpha \rangle` on vertical vectors. -/
theorem homotopyOperator_mpullback_apply_eq_neg (h : σ.IsMomentMap a μ)
    (hΦ : ContMDiff (J.prod (𝓡∂ 1)) I ∞ Φ) {c₀ c₁ : Module.Dual ℝ 𝔤}
    (hμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀)) {Z : 𝔤} {p : P} {v : TangentSpace J p}
    (hv : ∀ t, mfderiv (J.prod (𝓡∂ 1)) I Φ (p, t) (v, 0) = a Z (Φ (p, t))) :
    homotopyOperator (SmoothForm.mpullback Φ hΦ σ).val p ![v] = -(c₁ - c₀) Z :=
  (h.isHamiltonianVectorField Z).homotopyOperator_mpullback_apply_eq_neg hΦ (a := c₀ Z)
    (fun p t ↦ by simp [hμ p t]) (fun t ↦ h.mdifferentiableAt Z _) hv

end IsMomentMap

end SmoothTwoForm

namespace SmoothForm

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {B : Type*} [TopologicalSpace B] [ChartedSpace H'' B]
  [IsManifold K ∞ B]

/-- *The variation of the reduced forms along a homotopy of levels.* Let {lean}`σ` be a closed
$`(k + 1)`-form on {lean}`M`, $`\Phi : P \times [0, 1] \to M` a smooth homotopy and $`\pi : P \to B`
a smooth map, and let {lean}`ω₀` and {lean}`ω₁` be $`(k + 1)`-forms on {lean}`B` with
$`\pi^* \omega_0 = \Phi_0^* \sigma` and $`\pi^* \omega_1 = \Phi_1^* \sigma`, as for the reduced
forms of two levels identified with {lean}`B` through the end slices $`\Phi_0` and $`\Phi_1`. Then
the pullback of their difference is the exterior derivative of the homotopy operator of
$`\Phi^* \sigma`: $`\pi^* (\omega_1 - \omega_0) = d(h(\Phi^* \sigma))`. For the reduced symplectic
forms, $`k = 1`, the one-form $`h(\Phi^* \sigma)` is normalized on the fundamental vector fields by
{name}`TauCeti.SmoothTwoForm.IsMomentMap.homotopyOperator_mpullback_apply_eq_neg`.
-/
theorem mpullback_sub_eq_mextDeriv_homotopyOperator {k : ℕ} {σ : SmoothForm I M ℝ (k + 1)}
    (hσ : σ.IsClosed) (hΦ : ContMDiff (J.prod (𝓡∂ 1)) I ∞ Φ) {π : P → B} (hπ : ContMDiff J K ∞ π)
    {ω₀ ω₁ : SmoothForm K B ℝ (k + 1)}
    (h₀ : mpullback π hπ ω₀ =
      mpullback (fun p ↦ Φ (p, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ)
    (h₁ : mpullback π hπ ω₁ =
      mpullback (fun p ↦ Φ (p, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ) :
    (mpullback π hπ (ω₁ - ω₀)).val = mextDeriv (homotopyOperator (mpullback Φ hΦ σ).val) := by
  have : IsManifold J 2 P := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [coe_mpullback Φ hΦ σ, mextDeriv_homotopyOperator_mpullback (hΦ.of_le (by simp))
    (σ.isSmoothForm.of_le (by simp)) ((isClosed_def σ).1 hσ), map_sub, h₀, h₁, Submodule.coe_sub,
    coe_mpullback, coe_mpullback]

end SmoothForm

end TauCeti
