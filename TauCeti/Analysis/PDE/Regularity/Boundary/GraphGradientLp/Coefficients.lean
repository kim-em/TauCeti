/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.GraphFlattening.Direction
public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.Bilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback of elliptic coefficients and mean oscillation under a flattening shear

Let $`\nu` be a vector of $`\mathbb{R}^{n+1}` with $`\|\nu\| \le 1` (usually a unit vector) and let
$`\gamma : \mathbb{R}^{n+1} \to \mathbb{R}` be differentiable, invariant under translation along
$`\nu`, with $`\|D\gamma\| \le K`. The flattening shear $`\Phi = ` {name}`TauCeti.shearAlong`
$`\gamma\ \nu`, $`\Phi y = y + \gamma y \nu`, has inverse the shear $`\Psi` by $`-\gamma`, Jacobian
determinant one ({name}`TauCeti.abs_det_fderiv_shearAlong`), and derivatives $`D\Phi`, $`D\Psi`
bounded in operator norm by $`1 + K`. Under $`\Phi`, a divergence-form principal coefficient $`a`
pulls back to $`a'(y) = D\Psi(\Phi y)\, a(\Phi y)\, D\Psi(\Phi y)^T`
({name}`TauCeti.PDE.pullbackPrincipal`).

This file collects the coefficient-level properties of
$`\operatorname{pullbackPrincipal}(\operatorname{shearAlong}(\gamma, \nu), a)` used to transfer
$`W^{1,p}` estimates from a flat boundary to a differentiable graph:

* {forward}`TauCeti.PDE.aestronglyMeasurable_pullbackPrincipal_shearAlong`: measurability of $`a'`
  on a set mapped measure-preservingly to $`\Omega` by $`\Phi`.
* {forward}`TauCeti.PDE.uniformlyEllipticOn_pullbackPrincipal_shearAlong_const`: uniform ellipticity
  of a constant coefficient matrix transformed at a point $`z`, with constants
  $`\lambda / (1 + K)^2` and $`(1 + K)^{n + 1} (1 + K)^2 \Lambda`.
* {forward}`TauCeti.PDE.norm_matrixBilinearForm_pullbackPrincipal_sub_le`: pointwise operator-norm
  comparison between $`a'(y)` and the transform of a constant matrix $`A` at $`\Psi x_0`, controlled
  by $`\|a(\Phi y) - A\|` and $`\|D\gamma(\Phi y) - D\gamma(x_0)\|`.
* {forward}`TauCeti.PDE.exists_eqOn_pullbackPrincipal_and_norm_sub_le`: modifying $`a'` off
  $`\Phi^{-1}(s)` by freezing $`D\Psi` at $`x_0` produces a measurable, bounded coefficient $`b`
  agreeing with $`a'` on $`\Phi^{-1}(s)` whose distance from every frozen constant matrix is
  controlled globally.
* {forward}`TauCeti.PDE.uniformlyEllipticOn_pullbackPrincipal_and_setAverage_le_of_shearAlong`:
  transfer of small mean oscillation on balls or half-balls through $`\Phi`, using that $`\Phi`
  preserves volume and carries $`B(c, r) \cap H` into $`B(\Phi c, (1 + K) r) \cap \Omega`.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 6.2 (flattening the boundary).
* N. V. Krylov, _Lectures on Elliptic and Parabolic Equations in Sobolev Spaces_, Graduate Studies
  in Mathematics 96, American Mathematical Society, 2008.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

section ShearCoefficients

variable {γ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {ν : EuclideanSpace ℝ (Fin (n + 1))} {K : ℝ≥0}

/-- The principal coefficient transformed by the shear
$`\Phi = \operatorname{shearAlong}(\gamma, \nu)` is measurable on a set {lean}`H` mapped
measure-preservingly to {lean}`Ω` by $`\Phi` when the coefficient is measurable on {lean}`Ω`. -/
theorem aestronglyMeasurable_pullbackPrincipal_shearAlong (hγ : Differentiable ℝ γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) {Ω H : Set E}
    (hmp : MeasurePreserving (shearAlong γ ν) (volume.restrict H) (volume.restrict Ω))
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict Ω)) :
    AEStronglyMeasurable (pullbackPrincipal (shearAlong γ ν) a) (volume.restrict H) := by
  have hΦd := differentiable_shearAlong (ν := ν) hγ
  have hΨd := differentiable_shearAlong (ν := ν) hγ.neg
  set S : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun y =>
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν y))
  have hS : AEStronglyMeasurable S (volume.restrict H) :=
    Matrix.continuous_toEuclideanCLM_symm.comp_aestronglyMeasurable ((measurable_fderiv ℝ _).comp
      hΦd.continuous.measurable).aestronglyMeasurable
  -- Since `|det DΦ| = 1`, the transformed coefficient is `S (a ∘ Φ) Sᵀ`.
  refine ((hS.mul (ha.comp_measurePreserving hmp)).mul
    ((Continuous.matrix_transpose continuous_id).comp_aestronglyMeasurable hS)).congr
    (Filter.Eventually.of_forall fun y => ?_)
  -- The inverse Jacobian matrix of `Φ` at `y` is the Jacobian matrix of `Ψ` at `Φ y`.
  have hinv : ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ (shearAlong γ ν) y))⁻¹ = S y := by
    simp only [S]
    rw [← toEuclideanCLM_inv_fderiv_of_invOn (U := ⊤) (V := ⊤) hΦd.differentiableOn
      (mapsTo_univ _ _) hΨd.differentiableOn (fun x _ => shearAlong_shearAlong_neg hγν x)
      (fun x _ => shearAlong_neg_shearAlong hγν x) (mem_univ y), StarAlgEquiv.symm_apply_apply]
  simp only [pullbackPrincipal_apply, abs_det_fderiv_shearAlong hγ hγν y, one_smul, hinv,
    Function.comp_apply, Pi.mul_apply, id_eq]

/-- *The flattened constant coefficient is elliptic.* For a constant matrix {lean}`A`, uniformly
elliptic with constants $`\lambda, \Lambda`, and a shear
$`\Phi = \operatorname{shearAlong}(\gamma, \nu)` with $`\|\nu\| \le 1` by a function with derivative
bounded by {lean}`K`, the constant matrix $`A' = D\Phi(z)^{-1} A\, D\Phi(z)^{-T}` is uniformly
elliptic with constants $`\lambda / (1 + K)^2` and $`(1 + K)^{n + 1} (1 + K)^2 \Lambda`. -/
theorem uniformlyEllipticOn_pullbackPrincipal_shearAlong_const (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (hA : UniformlyEllipticOn univ (fun _ : E => A) lam Lam) (z : E) :
    UniformlyEllipticOn univ (fun _ : E => pullbackPrincipal (shearAlong γ ν) (fun _ => A) z)
      (1 * lam / (1 + K) ^ 2) ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam) := by
  have h := hA.pullbackPrincipal (Φ := shearAlong γ ν) (L' := 1 + K) (s := {z}) (mapsTo_univ _ _)
    (singleton_nonempty z) (fun y _ => norm_fderiv_shearAlong_le hν (hγ y) (hK y))
    (fun y _ w => ?_) one_pos (fun y _ => (abs_det_fderiv_shearAlong hγ hγν y).ge)
  · obtain ⟨h1, h2, h3⟩ := uniformlyEllipticOn_iff.1 h
    exact uniformlyEllipticOn_iff.2 ⟨h1, h2, fun _ _ => h3 (mem_singleton z)⟩
  · -- `w = DΨ(Φ y) (DΦ(y) w)` with `‖DΨ‖ ≤ 1 + K`.
    calc ‖w‖ = ‖fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν y)
          (fderiv ℝ (shearAlong γ ν) y w)‖ := by
          rw [← ContinuousLinearMap.comp_apply, fderiv_shearAlong_neg_comp_fderiv hγν (hγ _) (hγ _),
            ContinuousLinearMap.id_apply]
      _ ≤ (1 + K) * ‖fderiv ℝ (shearAlong γ ν) y w‖ :=
          ContinuousLinearMap.le_of_opNorm_le _
            (norm_fderiv_shearAlong_neg_le hν (hγ _) (hK _)) _

/-- *Flattened constant coefficients.* Let $`\Phi = \operatorname{shearAlong}(\gamma, \nu)` and
$`\Psi = \operatorname{shearAlong}(-\gamma, \nu)`, with $`\|\nu\| \le 1` and $`\|D\gamma\| \le K`.
The constant coefficients {lean}`B` and {lean}`A`, transformed by $`\Phi` at the points {lean}`y`
and {lean}`z`, have bilinear forms $`B(D\Psi(\Phi y)^T \cdot, D\Psi(\Phi y)^T \cdot)` and
$`A(D\Psi(\Phi z)^T \cdot, D\Psi(\Phi z)^T \cdot)`, which differ in operator norm by at most
$`(1 + K)^2 \|B - A\| + 2 M (1 + K) \|D\gamma(\Phi y) - D\gamma(\Phi z)\|`, where {lean}`M` bounds
the form of {lean}`A`. -/
private theorem norm_matrixBilinearForm_pullbackPrincipal_const_sub_le (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {M : ℝ}
    (hA : ‖matrixBilinearForm A‖ ≤ M) (y z : E) :
    ‖matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => B) y) -
        matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => A) z)‖ ≤
      (1 + K) ^ 2 * ‖matrixBilinearForm B - matrixBilinearForm A‖ +
        2 * M * (1 + K) * ‖fderiv ℝ γ (shearAlong γ ν y) - fderiv ℝ γ (shearAlong γ ν z)‖ := by
  set T := fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν y)
  set T₀ := fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν z)
  set d := ‖fderiv ℝ γ (shearAlong γ ν y) - fderiv ℝ γ (shearAlong γ ν z)‖
  rw [matrixBilinearForm_pullbackPrincipal_eq_bilinearComp (fun _ => B)
      (fderiv_shearAlong_neg_comp_fderiv hγν (hγ y) (hγ _)),
    matrixBilinearForm_pullbackPrincipal_eq_bilinearComp (fun _ => A)
      (fderiv_shearAlong_neg_comp_fderiv hγν (hγ z) (hγ _)),
    abs_det_fderiv_shearAlong hγ hγν, abs_det_fderiv_shearAlong hγ hγν, one_smul, one_smul]
  -- `T - T₀ = (Dγ(Φ z) - Dγ(Φ y)) ν`, of norm at most `d`.
  have hdiff : T - T₀ =
      (fderiv ℝ γ (shearAlong γ ν z) - fderiv ℝ γ (shearAlong γ ν y)).smulRight ν := by
    ext w
    simp only [T, T₀, fderiv_shearAlong (hγ.neg _), fderiv_neg, add_sub_add_left_eq_sub, sub_apply,
      ContinuousLinearMap.smulRight_apply, neg_apply, neg_smul, sub_neg_eq_add, PiLp.add_apply,
      PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, sub_smul, PiLp.sub_apply]
    abel
  have hTT : ‖T.adjoint - T₀.adjoint‖ ≤ d := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, hdiff, ContinuousLinearMap.norm_smulRight_apply,
      norm_sub_rev]
    exact mul_le_of_le_one_right (norm_nonneg _) hν
  have hT (w : E) : ‖(fderiv ℝ (shearAlong (-γ) ν) w).adjoint‖ ≤ 1 + K :=
    (LinearIsometryEquiv.norm_map _ _).trans_le (norm_fderiv_shearAlong_neg_le hν (hγ _) (hK _))
  have hM : 0 ≤ M := (norm_nonneg (matrixBilinearForm A)).trans hA
  -- Split the difference into three terms, each bounded by
  -- `ContinuousLinearMap.norm_bilinearComp_le`.
  set B₁ := matrixBilinearForm B
  set B₀ := matrixBilinearForm A
  have hsplit : B₁.bilinearComp T.adjoint T.adjoint - B₀.bilinearComp T₀.adjoint T₀.adjoint =
      (B₁ - B₀).bilinearComp T.adjoint T.adjoint +
        B₀.bilinearComp (T.adjoint - T₀.adjoint) T.adjoint +
        B₀.bilinearComp T₀.adjoint (T.adjoint - T₀.adjoint) := by
    ext ξ η
    simp [map_sub]
  rw [hsplit]
  refine le_trans (@norm_add₃_le (E →L[ℝ] E →L[ℝ] ℝ) _ _ _ _) (le_trans
    (add_le_add_three (ContinuousLinearMap.norm_bilinearComp_le _ _ _)
      (ContinuousLinearMap.norm_bilinearComp_le _ _ _)
      (ContinuousLinearMap.norm_bilinearComp_le _ _ _)) ?_)
  calc _ ≤ ‖B₁ - B₀‖ * (1 + K) * (1 + K) + M * d * (1 + K) + M * (1 + K) * d := by
        gcongr <;> exact hT _
    _ = (1 + K) ^ 2 * ‖B₁ - B₀‖ + 2 * M * (1 + K) * d := by ring

/-- *Flattened constant coefficients are bounded.* For the shear
$`\Phi = \operatorname{shearAlong}(\gamma, \nu)` with $`\|\nu\| \le 1` and $`\|D\gamma\| \le K`, the
constant coefficient {lean}`B` transformed by $`\Phi` at any point has a bilinear form of norm at
most $`(1 + K)^2 \|B\|`. -/
private theorem norm_matrixBilinearForm_pullbackPrincipal_const_le (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (y : E) :
    ‖matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => B) y)‖ ≤
      (1 + K) ^ 2 * ‖matrixBilinearForm B‖ := by
  have hT : ‖(fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν y)).adjoint‖ ≤ 1 + K :=
    (LinearIsometryEquiv.norm_map _ _).trans_le (norm_fderiv_shearAlong_neg_le hν (hγ _) (hK _))
  rw [matrixBilinearForm_pullbackPrincipal_eq_bilinearComp (fun _ => B)
      (fderiv_shearAlong_neg_comp_fderiv hγν (hγ y) (hγ _)), abs_det_fderiv_shearAlong hγ hγν,
    one_smul]
  refine (ContinuousLinearMap.norm_bilinearComp_le _ _ _).trans ?_
  calc _ ≤ ‖matrixBilinearForm B‖ * (1 + K) * (1 + K) := by gcongr
    _ = (1 + K) ^ 2 * ‖matrixBilinearForm B‖ := by ring

/-- *The flattened coefficient is close to the flattened constant.* Let
$`\Phi = \operatorname{shearAlong}(\gamma, \nu)` and
$`\Psi = \operatorname{shearAlong}(-\gamma, \nu)`, with $`\|\nu\| \le 1` and $`\|D\gamma\| \le K`.
If at the point $`\Phi y` the coefficient {lean}`a` is within {lean}`δ` of the constant {lean}`A`,
whose bilinear form has norm at most {lean}`M`, and $`D\gamma` is within {lean}`δ` of
$`D\gamma(x_0)`, then the transformed coefficient $`a'(y)` is within
$`\delta ((1 + K)^2 + 2 M (1 + K))` of the constant $`A' = D\Psi(x_0)\, A\, D\Psi(x_0)^T`. -/
theorem norm_matrixBilinearForm_pullbackPrincipal_sub_le (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {M δ : ℝ} {x₀ y : E}
    (hA : ‖matrixBilinearForm A‖ ≤ M)
    (ha : ‖matrixBilinearForm (a (shearAlong γ ν y)) - matrixBilinearForm A‖ ≤ δ)
    (hγx₀ : ‖fderiv ℝ γ (shearAlong γ ν y) - fderiv ℝ γ x₀‖ ≤ δ) :
    ‖matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) a y) -
        matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => A)
          (shearAlong (-γ) ν x₀))‖ ≤ δ * ((1 + K) ^ 2 + 2 * M * (1 + K)) := by
  have hM : 0 ≤ M := (norm_nonneg (matrixBilinearForm A)).trans hA
  -- At `y` the transformed coefficient only sees the value `a (Φ y)`.
  have hpp : pullbackPrincipal (shearAlong γ ν) a y =
      pullbackPrincipal (shearAlong γ ν) (fun _ => a (shearAlong γ ν y)) y := by
    simp only [pullbackPrincipal_apply]
  have h := norm_matrixBilinearForm_pullbackPrincipal_const_sub_le hν hγ hγν hK
    (B := a (shearAlong γ ν y)) hA y (shearAlong (-γ) ν x₀)
  rw [shearAlong_shearAlong_neg hγν, ← hpp] at h
  refine h.trans ?_
  calc _ ≤ (1 + K) ^ 2 * δ + 2 * M * (1 + K) * δ := by gcongr
    _ = δ * ((1 + K) ^ 2 + 2 * M * (1 + K)) := by ring

/-- *The frozen flattened coefficient.* Let $`\Phi = \operatorname{shearAlong}(\gamma, \nu)` (with
$`\|\nu\| \le 1`) carry $`H \subseteq \Phi^{-1}(\Omega)` into {lean}`Ω`, with inverse
$`\Psi = \operatorname{shearAlong}(-\gamma, \nu)`, and
$`a' = \operatorname{pullbackPrincipal}(\Phi, a)` for {lean}`a` measurable on {lean}`Ω` with
$`\|a\| \le \mathrm{Lam}`. If $`\|D\gamma\| \le K` and $`D\gamma` is within {lean}`ε` of
$`D\gamma(x_0)` on a measurable {lean}`s`, some $`b` equal to $`a'` on $`\Phi^{-1}(s)` is measurable
and bounded by $`(1 + K)^{n+1} (1 + K)^2 \mathrm{Lam}` on {lean}`H`, within
$`(1 + K)^2 \|a \circ \Phi - A\| + 2 M (1 + K) \varepsilon` of the transform at $`\Psi x_0` of each
$`A` with $`\|A\| \le M`. -/
theorem exists_eqOn_pullbackPrincipal_and_norm_sub_le (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω H : Set E} (hpre : H ⊆ shearAlong γ ν ⁻¹' Ω)
    (hmpH : MeasurePreserving (shearAlong γ ν) (volume.restrict H) (volume.restrict Ω))
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict Ω))
    {Lam : ℝ} (hbd : ∀ x ∈ Ω, ‖matrixBilinearForm (a x)‖ ≤ Lam) {s : Set E} (hs : MeasurableSet s)
    {x₀ : E} {ε : ℝ} (hε : 0 ≤ ε) (hγs : ∀ x ∈ s, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ ε) :
    ∃ b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      EqOn b (pullbackPrincipal (shearAlong γ ν) a) (shearAlong γ ν ⁻¹' s) ∧
      AEStronglyMeasurable b (volume.restrict H) ∧
      (∀ y ∈ H, ‖matrixBilinearForm (b y)‖ ≤
        (1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam) ∧
      ∀ {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {M : ℝ}, ‖matrixBilinearForm A‖ ≤ M → ∀ y,
        ‖matrixBilinearForm (b y) - matrixBilinearForm
            (pullbackPrincipal (shearAlong γ ν) (fun _ => A) (shearAlong (-γ) ν x₀))‖ ≤
          (1 + K) ^ 2 * ‖matrixBilinearForm (a (shearAlong γ ν y)) - matrixBilinearForm A‖ +
            2 * M * (1 + K) * ε := by
  classical
  set z₀ := shearAlong (-γ) ν x₀
  have hz₀ : shearAlong γ ν z₀ = x₀ := shearAlong_shearAlong_neg hγν x₀
  set b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (shearAlong γ ν ⁻¹' s).piecewise
    (pullbackPrincipal (shearAlong γ ν) a)
    (fun y => pullbackPrincipal (shearAlong γ ν) (fun _ => a (shearAlong γ ν y)) z₀) with hbdef
  -- Each `b y` is `a (Φ y)` transformed at a point `w` with `Dγ(Φ w)` within `ε` of `Dγ(x₀)`.
  have hbform (y : E) : ∃ w, b y = pullbackPrincipal (shearAlong γ ν)
      (fun _ => a (shearAlong γ ν y)) w ∧
        ‖fderiv ℝ γ (shearAlong γ ν w) - fderiv ℝ γ x₀‖ ≤ ε := by
    by_cases hy : y ∈ shearAlong γ ν ⁻¹' s
    · refine ⟨y, ?_, hγs _ hy⟩
      rw [hbdef, piecewise_eq_of_mem _ _ _ hy]
      simp only [pullbackPrincipal_apply]
    · refine ⟨z₀, by rw [hbdef, piecewise_eq_of_notMem _ _ _ hy], ?_⟩
      rwa [hz₀, sub_self, norm_zero]
  have hcont : Continuous fun B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ =>
      pullbackPrincipal (shearAlong γ ν) (fun _ => B) z₀ := by
    simp only [pullbackPrincipal_apply]
    fun_prop
  refine ⟨b, fun y hy => by rw [hbdef, piecewise_eq_of_mem _ _ _ hy],
    (aestronglyMeasurable_pullbackPrincipal_shearAlong hγ hγν hmpH ha).restrict.piecewise
      (hs.preimage (differentiable_shearAlong hγ).continuous.measurable).nullMeasurableSet
      (hcont.comp_aestronglyMeasurable (ha.comp_measurePreserving hmpH)).restrict,
    fun y hy => ?_, fun {A M} hA y => ?_⟩
  · -- The bound: `‖b y‖ ≤ (1 + K)² ‖a (Φ y)‖`, with `Φ y ∈ Ω`.
    have hyΩ : shearAlong γ ν y ∈ Ω := hpre hy
    have hL : 0 ≤ Lam :=
      (norm_nonneg (matrixBilinearForm (a (shearAlong γ ν y)))).trans (hbd _ hyΩ)
    obtain ⟨w, hw, -⟩ := hbform y
    rw [hw]
    calc _ ≤ (1 + K) ^ 2 * ‖matrixBilinearForm (a (shearAlong γ ν y))‖ :=
          norm_matrixBilinearForm_pullbackPrincipal_const_le hν hγ hγν hK _ w
      _ ≤ (1 + K) ^ 2 * Lam := by gcongr; exact hbd _ hyΩ
      _ ≤ (1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity)
          (one_le_pow₀ (le_add_of_nonneg_right K.coe_nonneg))
  · -- The comparison with the transformed constant.
    have hM : 0 ≤ M := (norm_nonneg (matrixBilinearForm A)).trans hA
    obtain ⟨w, hw, hwε⟩ := hbform y
    rw [hw]
    refine (norm_matrixBilinearForm_pullbackPrincipal_const_sub_le hν hγ hγν hK hA w z₀).trans ?_
    rw [hz₀]
    gcongr

open Metric in
/-- *Small mean oscillation after flattening.* Let the shear
$`\Phi = \operatorname{shearAlong}(\gamma, \nu)`, with $`\|\nu\| \le 1` and $`\|D\gamma\| \le K`,
carry $`H \subseteq \Phi^{-1}(\Omega)` into {lean}`Ω`, and let $`B(c, r) \cap H` have at least half
the measure of $`B(c, r)`. If {lean}`A` is uniformly elliptic with constants $`\lambda, \Lambda` and
{lean}`a` has mean deviation at most {lean}`δ` from {lean}`A` on
$`B(\Phi c, (1 + K) r) \cap \Omega`, and {lean}`b` is within
$`(1 + K)^2 \|a \circ \Phi - A\| + 2 M (1 + K) \varepsilon` of every constant {lean}`A` with
$`\|A\| \le M` transformed at {lean}`z₀`, then {lean}`b` has mean deviation at most
$`2 (1 + K)^{n+3} \delta + 2 |\Lambda| (1 + K) \varepsilon` on $`B(c, r) \cap H` from the transform
of {lean}`A` at {lean}`z₀`, which is uniformly elliptic with constants $`\lambda / (1 + K)^2` and
$`(1 + K)^{n+3} \Lambda`. -/
theorem uniformlyEllipticOn_pullbackPrincipal_and_setAverage_le_of_shearAlong (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω H : Set E} (hpre : H ⊆ shearAlong γ ν ⁻¹' Ω)
    (hΩ : MeasurableSet Ω) {a b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict Ω)) {lam Lam : ℝ}
    (hbd : ∀ x ∈ Ω, ‖matrixBilinearForm (a x)‖ ≤ Lam) {z₀ : E} {ε δ : ℝ}
    (hbA : ∀ {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {M : ℝ}, ‖matrixBilinearForm A‖ ≤ M →
      ∀ y, ‖matrixBilinearForm (b y) -
          matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => A) z₀)‖ ≤
        (1 + K) ^ 2 * ‖matrixBilinearForm (a (shearAlong γ ν y)) - matrixBilinearForm A‖ +
          2 * M * (1 + K) * ε)
    {c : E} {r : ℝ} (hr : 0 < r) (hhalf : volume.real (ball c r) ≤ 2 * volume.real (ball c r ∩ H))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : UniformlyEllipticOn (ball (shearAlong γ ν c) ((1 + K) * r)) (fun _ => A) lam Lam)
    (havg : ⨍ x in ball (shearAlong γ ν c) ((1 + K) * r) ∩ Ω,
      ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) :
    UniformlyEllipticOn (ball c r)
        (fun _ => pullbackPrincipal (shearAlong γ ν) (fun _ => A) z₀) (1 * lam / (1 + K) ^ 2)
        ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam) ∧
      ⨍ y in ball c r ∩ H, ‖matrixBilinearForm (b y) -
          matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => A) z₀)‖ ≤
        2 * (1 + K) ^ 2 * (1 + K) ^ (n + 1) * δ + 2 * |Lam| * (1 + K) * ε := by
  obtain ⟨hlam, hlL, hAx⟩ := uniformlyEllipticOn_iff.1 hA
  have hAu : UniformlyEllipticOn univ (fun _ : E => A) lam Lam :=
    uniformlyEllipticOn_iff.2 ⟨hlam, hlL, fun _ _ => hAx (mem_ball_self (by positivity))⟩
  have hAM : ‖matrixBilinearForm A‖ ≤ |Lam| :=
    (hAu.opNorm_matrixBilinearForm_le (mem_univ c)).trans (le_abs_self _)
  refine ⟨(uniformlyEllipticOn_pullbackPrincipal_shearAlong_const hν hγ hγν hK hAu
    z₀).mono_set (subset_univ _), ?_⟩
  have hfi : IntegrableOn (fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖)
      (ball (shearAlong γ ν c) ((1 + K) * r) ∩ Ω) :=
    IntegrableOn.of_bound ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top)
      (aestronglyMeasurable_norm_matrixBilinearForm_sub
        (ha.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) A) (Lam + |Lam|)
      ((ae_restrict_iff' (measurableSet_ball.inter hΩ)).2
        (Filter.Eventually.of_forall fun x hx => by
          rw [norm_norm (matrixBilinearForm (a x) - matrixBilinearForm A)]
          exact (norm_sub_le (matrixBilinearForm (a x)) (matrixBilinearForm A)).trans
            (add_le_add (hbd x hx.2) hAM)))
  have hLip : LipschitzWith K γ :=
    lipschitzWith_of_norm_hasFDerivAt_le (fun x ↦ (hγ x).hasFDerivAt) hK
  have hset := setAverage_le_of_le_mul_comp_shearAlong_add hν hLip hγν hpre hr hhalf
    (f := fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖)
    (g := fun y => ‖matrixBilinearForm (b y) -
      matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => A) z₀)‖)
    (α := (1 + K) ^ 2) (κ := 2 * |Lam| * (1 + K) * ε)
    (Filter.Eventually.of_forall fun x =>
      norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)) hfi
    (Filter.Eventually.of_forall fun y => norm_nonneg (matrixBilinearForm (b y) -
      matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => A) z₀)))
    (by positivity) (Filter.Eventually.of_forall fun y => hbA hAM y)
  rw [finrank_euclideanSpace_fin] at hset
  refine hset.trans ?_
  gcongr

end ShearCoefficients

end PDE

end TauCeti
