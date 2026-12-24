/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Fibration
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Translate
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.IntegralAffine
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import scripts.DocRoles

set_option doc.verso true

/-!
# Changes of action–angle coordinates

Let $`\sigma` be a symplectic form on a boundaryless manifold $`M`, let $`\pi : M \to B` be a
regular Lagrangian torus fibration
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`) and let $`p > 0`.
Action–angle coordinates on $`B \times T^n` are a local diffeomorphism
$`\Phi : M \to T^*(\iota \to \mathbb{R}/p\mathbb{Z})` pulling the canonical form
$`\omega = \sum_j d\theta_j \wedge dI_j` back to $`\sigma`, with actions
$`I \circ \Phi = a \circ \pi`, injective on each fibre of $`\pi`. Global action–angle coordinates
are injective on all of $`M`. Over a preconnected base, two such charts differ by an integral affine
change of the actions and an angle gauge $`g`, smooth modulo $`p \mathbb{Z}^{\iota}` and closed in
the new actions, $`(\theta, I) \mapsto (\theta P^{-1} + g, P I + b_0)` with
$`P \in \operatorname{GL}(\iota, \mathbb{Z})` by the uniqueness theorem in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.GlobalActionAngle`. This
file proves the converse: every such change of a chart is again a chart, so these changes preserve
both fibrewise and global injectivity. This direction only needs a Lagrangian fibration with compact
fibres, and it uses the gauge only on the image of the fibration.

* *Angle gauges.* If $`G : B \to T^n` is smooth and closed in the actions,
  $`dG(v) \cdot da(w) = dG(w) \cdot da(v)`, then translating the angles of $`\Phi` by
  $`G \circ \pi`, $`x \mapsto T(G(\pi x), \Phi x)`
  ({name}`TauCeti.CotangentBundle.translateAngles`), is a local diffeomorphism
  ({name}`Manifold.IsSubmersion.isLocalDiffeomorph_translateAngles_of_actionAngle`) pulling
  $`\omega` back to $`\sigma`
  ({name}`Manifold.IsSubmersion.mpullback_translateAngles_symplecticForm_of_actionAngle`), with the
  same actions, and it is injective when $`\Phi` is
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.injective_translateAngles_of_actionAngle)}`IsLagrangianFibration.injective_translateAngles_of_actionAngle`).
  The closedness condition is necessary: the translated chart pulls $`\omega` back to
  $`\sigma + \sum_j d(G_j \circ \pi) \wedge d(a_j \circ \pi)`
  ({name}`TauCeti.CotangentBundle.eval₂_mpullback_translateAngles_symplecticForm`). The class
  $`G = [\nabla S \circ a]` of the gradient of a smooth function $`S` of the actions is closed, by
  the symmetry of the Hessian.
* *Integral affine changes.* The integral affine change
  {name}`TauCeti.CotangentBundle.integralAffineDiffeomorph` is a symplectomorphism of $`T\cdot T^n`,
  so composing with it gives a chart with actions changed by the corresponding integral affine map.

Together
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.exists_actionAngle_and_apply_eq_actionAngleCover_of_actionAngle)}`IsLagrangianFibration.exists_actionAngle_and_apply_eq_actionAngleCover_of_actionAngle`):
for $`P \in \operatorname{GL}(\iota, \mathbb{Z})`, $`b_0 : \iota \to \mathbb{R}` and a gauge
$`g : B \to \mathbb{R}^{\iota}`, smooth modulo $`p \mathbb{Z}^{\iota}` and closed in the actions
$`a' = P a + b_0`, there are action–angle coordinates $`\Phi'` with actions $`a' \circ \pi` which,
at every point with $`\Phi x = \kappa(\theta, a(\pi x))`, are
$`\Phi' x = \kappa(\theta P^{-1} + g(\pi x), a'(\pi x))`. With the uniqueness theorem, the
action–angle coordinates of a fibration over a preconnected base, once one exists, are exactly the
charts obtained from one of them in this way.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.injective_translateAngles_of_actionAngle)}`IsLagrangianFibration.injective_translateAngles_of_actionAngle`:
  translating the angles of a global chart preserves injectivity.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.exists_actionAngle_and_apply_eq_actionAngleCover_of_actionAngle)}`IsLagrangianFibration.exists_actionAngle_and_apply_eq_actionAngleCover_of_actionAngle`:
  an integral affine change with a closed gauge sends charts on $`B \times T^n` to charts on
  $`B \times T^n` and global charts to global charts.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the ambiguity of action-angle coordinates).
* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 50 (action-angle variables).
-/

public section

noncomputable section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration

open CotangentBundle Matrix
open Matrix.GeneralLinearGroup (inverseTranspose)

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)] {a : B → ι → ℝ}
  {Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}
  {G : B → ι → AddCircle p}

variable (h : hσ.IsLagrangianFibration J π) (hc : ∀ b, IsCompact (π ⁻¹' {b}))
  (hΦ : IsLocalDiffeomorph I
    ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ)
  (hΦσ : SmoothForm.mpullback Φ hΦ.contMDiff
    (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) =
      σ)
  (hΦa : ∀ y, torusActions p (Φ y) = a (π y))

include h hc hΦ hΦa in
/-- *Translating angles preserves injectivity.* For a Lagrangian fibration with compact fibres, the
actions of an injective local diffeomorphism determine the base point in the image of {lean}`π`.
Thus we can undo the translation $`G(\pi x)`. This needs neither smoothness of {lean}`G` nor
preservation of the symplectic form by {lean}`Φ`. -/
theorem injective_translateAngles_of_actionAngle (hΦi : Injective Φ) :
    Injective fun x ↦ translateAngles p (G (π x)) (Φ x) := by
  intro x x' hxx'
  have hπ : π x = π x' := h.injOn_of_actionAngle p hΦ hΦa hc hΦi
      (mem_range_self x) (mem_range_self x') <| by
    simpa only [torusActions_translateAngles, hΦa] using congrArg (torusActions p) hxx'
  exact injOn_translateAngles_of_injOn p G (f := π) (b := π x') hΦi.injOn hπ rfl hxx'

/-! ### Integral affine changes and angle gauges together -/

/-- With $`A = (P^{-1})^T`, the integral affine change $`\Phi_{A, b_0}` of action–angle coordinates
sends $`\kappa(\theta, I)` to $`\kappa(\theta P^{-1}, P I + b_0)`. -/
private theorem integralAffineDiffeomorph_inverseTranspose_actionAngleCover (P : GL ι ℤ)
    (b₀ : ι → ℝ) (x : (ι → ℝ) × (ι → ℝ)) :
    integralAffineDiffeomorph p (inverseTranspose P) b₀ (actionAngleCover p x) =
      actionAngleCover p (x.1 ᵥ* ((P⁻¹ : GL ι ℤ) : Matrix ι ι ℤ).map (↑),
        (P : Matrix ι ι ℤ).map (↑) *ᵥ x.2 + b₀) := by
  rw [integralAffineDiffeomorph_actionAngleCover, ← map_inv,
    GeneralLinearGroup.coe_inverseTranspose, GeneralLinearGroup.coe_inverseTranspose, inv_inv]
  simp only [transpose_map, transpose_transpose, mulVec_transpose]

/-- The integral affine change $`\Phi_{(P^{-1})^T, b_0}` multiplies the actions by {lean}`P` and
shifts them by {lean}`b₀`. -/
private theorem torusActions_integralAffineDiffeomorph_inverseTranspose (P : GL ι ℤ)
    (b₀ : ι → ℝ)
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    torusActions p (integralAffineDiffeomorph p (inverseTranspose P) b₀ z) =
      (P : Matrix ι ι ℤ).map (↑) *ᵥ torusActions p z + b₀ := by
  obtain ⟨x, rfl⟩ := surjective_actionAngleCover p z
  rw [integralAffineDiffeomorph_inverseTranspose_actionAngleCover, torusActions_actionAngleCover,
    torusActions_actionAngleCover]

include h hc hΦσ hΦa in
/-- *Every integral affine change with a closed angle gauge is a change of action–angle
coordinates.* Let {lean}`π` be a Lagrangian fibration with compact fibres and {lean}`Φ` a fibrewise
injective chart with period {lean}`p` and actions $`a \circ \pi`. Let
$`P \in \operatorname{GL}(\iota, \mathbb{Z})` and $`b_0 : \iota \to \mathbb{R}`, and let
$`g : B \to \mathbb{R}^{\iota}` be a gauge, smooth modulo $`p \mathbb{Z}^{\iota}` and closed in the
actions $`a' = P a + b_0` on the image of {lean}`π`. One example is the gradient
$`g = \nabla S \circ a'` of a smooth function $`S` of the actions. Then there is a fibrewise
injective chart $`\Phi'` with period {lean}`p` and actions $`a' \circ \pi`. It is globally injective
whenever {lean}`Φ` is. At every point with coordinates $`\Phi x = \kappa(\theta, a(\pi x))`,

$`\Phi' x = \kappa(\theta P^{-1} + g(\pi x), a'(\pi x))`,

that is, $`(\theta, I) \mapsto (P^{-T} \theta + g, P I + b_0)` in action–angle coordinates. This is
the converse of the uniqueness theorem for a regular Lagrangian torus fibration over a preconnected
base. -/
theorem exists_actionAngle_and_apply_eq_actionAngleCover_of_actionAngle
    (hΦi : ∀ b, InjOn Φ (π ⁻¹' {b}))
    (P : GL ι ℤ) (b₀ : ι → ℝ) {g : B → ι → ℝ}
    (hg : ContMDiffOn J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞
      (fun b i ↦ (g b i : AddCircle p)) (range π))
    (hgs : ∀ b ∈ range π, ∀ v w,
      mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (fun b i ↦ (g b i : AddCircle p)) b v ⬝ᵥ
          mfderiv J 𝓘(ℝ, ι → ℝ) (fun b ↦ (P : Matrix ι ι ℤ).map (↑) *ᵥ a b + b₀) b w =
        mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (fun b i ↦ (g b i : AddCircle p)) b w ⬝ᵥ
          mfderiv J 𝓘(ℝ, ι → ℝ) (fun b ↦ (P : Matrix ι ι ℤ).map (↑) *ᵥ a b + b₀) b v) :
    ∃ (Φ' : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
      (hΦ' : IsLocalDiffeomorph I
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ'),
      (∀ b, InjOn Φ' (π ⁻¹' {b})) ∧ (Injective Φ → Injective Φ') ∧
        SmoothForm.mpullback Φ' hΦ'.contMDiff (CotangentBundle.symplecticForm
          (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) = σ ∧
        (∀ y, torusActions p (Φ' y) = (P : Matrix ι ι ℤ).map (↑) *ᵥ a (π y) + b₀) ∧
        ∀ x θ, Φ x = actionAngleCover p (θ, a (π x)) →
          Φ' x = actionAngleCover p (θ ᵥ* ((P⁻¹ : GL ι ℤ) : Matrix ι ι ℤ).map (↑) + g (π x),
            (P : Matrix ι ι ℤ).map (↑) *ᵥ a (π x) + b₀) := by
  -- First change the chart by the integral affine change `Φ_((P⁻¹)ᵀ, b₀)`.
  set Ψ := integralAffineDiffeomorph p (inverseTranspose P) b₀
  have hΨΦ : IsLocalDiffeomorph I
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ (Ψ ∘ Φ) :=
    fun y ↦ (hΦ y).comp (hg := Ψ.isLocalDiffeomorph (Φ y))
  have hΨΦσ : SmoothForm.mpullback (Ψ ∘ Φ) hΨΦ.contMDiff (CotangentBundle.symplecticForm
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) = σ := by
    rw [← SmoothForm.mpullback_mpullback _ _ hΦ.contMDiff Ψ.contMDiff,
      mpullback_integralAffineDiffeomorph_symplecticForm, hΦσ]
  have hΨΦa (y : M) : torusActions p ((Ψ ∘ Φ) y) =
      (P : Matrix ι ι ℤ).map (↑) *ᵥ a (π y) + b₀ := by
    rw [Function.comp_apply, torusActions_integralAffineDiffeomorph_inverseTranspose, hΦa]
  -- Then translate its angles by the closed gauge `g ∘ π`.
  refine ⟨fun x ↦ translateAngles p (fun i ↦ (g (π x) i : AddCircle p)) ((Ψ ∘ Φ) x),
    h.isSubmersion.isLocalDiffeomorph_translateAngles_of_actionAngle p hΨΦ hΨΦa
      hg hgs,
    fun b ↦ injOn_translateAngles_of_injOn p (fun b i ↦ (g b i : AddCircle p))
      (Ψ.injective.comp_injOn (hΦi b)),
    fun hi ↦ h.injective_translateAngles_of_actionAngle p (Φ := Ψ ∘ Φ)
      (G := fun b i ↦ (g b i : AddCircle p)) (a := fun b ↦ (P : Matrix ι ι ℤ).map (↑) *ᵥ a b + b₀)
      hc hΨΦ hΨΦa (Ψ.injective.comp hi),
    (h.isSubmersion.mpullback_translateAngles_symplecticForm_of_actionAngle p hΨΦa
      hΨΦ.contMDiff hg hgs).trans hΨΦσ,
    fun y ↦ by rw [torusActions_translateAngles]; exact hΨΦa y, fun x θ hx ↦ ?_⟩
  simp only [Ψ, Function.comp_apply, hx,
    integralAffineDiffeomorph_inverseTranspose_actionAngleCover, translateAngles_actionAngleCover]

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration
