/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenspace
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The resolvent of the Laplacian on a closed manifold

Let $`M` be a closed manifold with a continuous Riemannian metric, its Riemannian volume $`dV` and
the Sobolev space $`H^1(M)` ({name}`TauCeti.Manifold.SobolevH1`) with its Dirichlet form $`D`. For
$`t > 0` and $`f \in L^2(M)`, the weak form of the equation $`(\Delta^+ + t) u = f` for the
nonnegative Laplacian $`\Delta^+ = -\operatorname{div} \operatorname{grad}` asks for $`u \in H^1(M)`
with

$`D(u, v) + t \langle u, v\rangle_{L^2} = \langle f, v\rangle_{L^2}` for every $`v \in H^1(M)`.

The shifted form $`D + t \langle \cdot, \cdot\rangle_{L^2}`
({name}`ContinuousLinearMap.shiftedForm`) is coercive on $`H^1(M)`, with constant
{forward_lean}`min 1 t`, since the squared $`H^1` norm is $`D(u, u) + \|u\|^2_{L^2}`
({name}`TauCeti.Manifold.SobolevH1.norm_sq_eq_dirichletForm_add`). So by the Lax–Milgram theorem the
equation has exactly one solution, which depends continuously on $`f`. This is the *resolvent*
$`(\Delta^+ + t)^{-1} : L^2(M) \to H^1(M)` ({forward}`TauCeti.Manifold.SobolevH1.resolvent`),
characterized by the variational equation
({forward}`TauCeti.Manifold.SobolevH1.dirichletForm_resolvent_add`,
{forward}`TauCeti.Manifold.SobolevH1.eq_resolvent`). On the values of a weak $`\mu`-eigenfunction it
is multiplication by $`(\mu + t)^{-1}`
({forward}`TauCeti.Manifold.SobolevH1.resolvent_toLp_of_mem_weakEigenspace`).

## Main definitions

* {forward}`TauCeti.Manifold.SobolevH1.resolvent`: the resolvent $`(\Delta^+ + t)^{-1}`, a
  continuous $`\mathbb{R}`-linear map from $`L^2(M)` to $`H^1(M)` for $`t > 0`.

## Main results

* {forward}`TauCeti.Manifold.SobolevH1.isCoercive_shiftedForm_dirichletForm`:
  $`D + t \langle \cdot, \cdot\rangle_{L^2}` is coercive for $`t > 0`.
* {forward}`TauCeti.Manifold.SobolevH1.dirichletForm_resolvent_add`: the resolvent solves the weak
  equation.
* {forward}`TauCeti.Manifold.SobolevH1.eq_resolvent`: the solution of the weak equation is unique.
* {forward}`TauCeti.Manifold.SobolevH1.resolvent_toLp_of_mem_weakEigenspace`: the resolvent on weak
  eigenfunctions.

For a smooth metric, the shifted operator $`t - \Delta` maps smooth functions onto smooth functions
for $`t > 0`
({forward (full := TauCeti.Manifold.SobolevH1.exists_smooth_sub_laplaceBeltrami_eq)}`SobolevH1.exists_smooth_sub_laplaceBeltrami_eq`).

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §6.2.2 (the Lax–Milgram theorem and
  weak solutions of $`Lu + t u = f`).
-/

public section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TauCeti.Manifold.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- For $`t > 0` the shifted form $`D + t \langle \cdot, \cdot\rangle_{L^2}` is coercive, with
constant {lean}`min 1 t`. -/
theorem isCoercive_shiftedForm_dirichletForm {t : ℝ} (ht : 0 < t) :
    IsCoercive ((toLp (I := I) (M := M)).shiftedForm dirichletForm t) := by
  refine ⟨min 1 t, lt_min one_pos ht, fun u ↦ ?_⟩
  have hD := dirichletForm_self_nonneg u
  rw [mul_assoc, ← sq, norm_sq_eq_dirichletForm_add, shiftedForm_dirichletForm_apply,
    real_inner_self_eq_norm_sq]
  nlinarith [min_le_left 1 t, min_le_right 1 t, sq_nonneg ‖toLp u‖]

variable (I M) in
/-- The *resolvent* $`(\Delta^+ + t)^{-1} : L^2(M) \to H^1(M)` of the nonnegative Laplacian
$`\Delta^+ = -\operatorname{div} \operatorname{grad}` for $`t > 0`: it sends $`f \in L^2(M)` to the
unique $`u \in H^1(M)` with $`D(u, v) + t \langle u, v\rangle_{L^2} = \langle f, v\rangle_{L^2}` for
every $`v \in H^1(M)` ({forward}`TauCeti.Manifold.SobolevH1.dirichletForm_resolvent_add`,
{forward}`TauCeti.Manifold.SobolevH1.eq_resolvent`). In the convention
$`R(\lambda) = (\lambda - A)^{-1}` it is the resolvent of the Laplace–Beltrami operator
$`\Delta = \operatorname{div} \operatorname{grad} = -\Delta^+` at $`\lambda = t`. -/
def resolvent {t : ℝ} (ht : 0 < t) : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] SobolevH1 I M :=
  (isCoercive_shiftedForm_dirichletForm ht).formSolutionMap toLp

/-- *The resolvent solves the weak equation* $`(\Delta^+ + t) u = f`:
$`D(u, v) + t \langle u, v\rangle_{L^2} = \langle f, v\rangle_{L^2}` for
$`u = (\Delta^+ + t)^{-1} f` and every $`v \in H^1(M)`.
-/
theorem dirichletForm_resolvent_add {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (riemannianVolume I M))
    (v : SobolevH1 I M) :
    dirichletForm (resolvent I M ht f) v + t * ⟪toLp (resolvent I M ht f), toLp v⟫_ℝ =
      ⟪f, toLp v⟫_ℝ := by
  have h := (isCoercive_shiftedForm_dirichletForm ht).apply_formSolutionMap toLp f v
  rwa [shiftedForm_dirichletForm_apply] at h

/-- *Uniqueness of weak solutions.* If $`u \in H^1(M)` satisfies
$`D(u, v) + t \langle u, v\rangle_{L^2} = \langle f, v\rangle_{L^2}` for every $`v \in H^1(M)`, then
$`u = (\Delta^+ + t)^{-1} f`. -/
theorem eq_resolvent {t : ℝ} (ht : 0 < t) {f : Lp ℝ 2 (riemannianVolume I M)} {u : SobolevH1 I M}
    (hu : ∀ v, dirichletForm u v + t * ⟪toLp u, toLp v⟫_ℝ = ⟪f, toLp v⟫_ℝ) :
    u = resolvent I M ht f :=
  (isCoercive_shiftedForm_dirichletForm ht).eq_formSolutionMap toLp fun v ↦ by
    rw [shiftedForm_dirichletForm_apply, hu]

/-- $`u = (\Delta^+ + t)^{-1} f` exactly when {lean}`u` solves the weak equation
$`D(u, v) + t \langle u, v\rangle_{L^2} = \langle f, v\rangle_{L^2}` for every $`v \in H^1(M)`. -/
theorem eq_resolvent_iff {t : ℝ} (ht : 0 < t) {f : Lp ℝ 2 (riemannianVolume I M)}
    {u : SobolevH1 I M} :
    u = resolvent I M ht f ↔
      ∀ v, dirichletForm u v + t * ⟪toLp u, toLp v⟫_ℝ = ⟪f, toLp v⟫_ℝ :=
  ⟨fun hu ↦ hu ▸ dirichletForm_resolvent_add ht f, eq_resolvent ht⟩

/-- *The resolvent on eigenfunctions.* For a weak {lean}`μ`-eigenfunction {lean}`w` of $`\Delta^+`
and $`t > 0`, $`(\Delta^+ + t)^{-1}` sends the value of {lean}`w` in $`L^2(M)` to
$`(\mu + t)^{-1} w`. -/
theorem resolvent_toLp_of_mem_weakEigenspace {t : ℝ} (ht : 0 < t) {μ : ℝ} {w : SobolevH1 I M}
    (hw : w ∈ weakEigenspace I M μ) : resolvent I M ht (toLp w) = (μ + t)⁻¹ • w := by
  by_cases hw₀ : toLp w = 0
  · -- then `D(w, w) = μ ‖w‖²_{L²} = 0`, so `w` has `H¹` norm zero
    have hD := mem_weakEigenspace_iff.1 hw w
    rw [hw₀, inner_zero_left, mul_zero] at hD
    have hw' : w = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_eq_dirichletForm_add, hD, hw₀, norm_zero]
      simp
    simp [hw']
  refine (eq_resolvent ht fun v ↦ ?_).symm
  have hμt : μ + t ≠ 0 :=
    (add_pos_of_nonneg_of_pos (nonneg_of_mem_weakEigenspace_of_toLp_ne_zero hw hw₀) ht).ne'
  rw [map_smul, map_smul, smul_apply, inner_smul_left, mem_weakEigenspace_iff.1 hw v, smul_eq_mul,
    RCLike.conj_to_real]
  field_simp

end TauCeti.Manifold.SobolevH1

namespace TauCeti.Manifold.SobolevH1

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "ν" => riemannianVolume I M

/-- The smooth shifted Laplacian $`t - \Delta` is onto the smooth functions when $`t > 0`. -/
theorem exists_smooth_sub_laplaceBeltrami_eq {t : ℝ} (ht : 0 < t) (f : C^∞⟮I, M; ℝ⟯) :
    ∃ v : C^∞⟮I, M; ℝ⟯, ∀ x, t * v x - laplaceBeltrami I v x = f x := by
  let w := resolvent I M ht (toLp (ofSmooth f))
  have hw (φ : C^∞⟮I, M; ℝ⟯) : dirichletForm w (ofSmooth φ) +
      ∫ x, t * toLp w x * φ x ∂ν = ∫ x, f x * φ x ∂ν := by
    have h := dirichletForm_resolvent_add ht (toLp (ofSmooth f)) (ofSmooth φ)
    rw [inner_toLp_ofSmooth_right, inner_toLp_ofSmooth] at h
    simpa only [mul_assoc t, integral_const_mul] using h
  obtain ⟨v, _, hv⟩ := exists_eq_ofSmooth_and_neg_laplaceBeltrami_add_mul_eq_of_dirichletForm_add_eq
    (V := fun _ ↦ t) contMDiff_const f.contMDiff hw
  exact ⟨v, fun x ↦ by linarith [hv x]⟩

end TauCeti.Manifold.SobolevH1
