/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.PDE.CompressibleEuler.Solution
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Algebra.GroupWithZero.Action.Basic
import TauCeti.Analysis.Calculus.FDeriv.Const
import TauCeti.Analysis.Calculus.Gradient.Prod
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.ODE.BoundedSlab
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Acoustical functions: the propagation equation for $`\kappa` and uniqueness on slabs

A sound-cone field on the Galilean spacetime $`\mathbb{R} \times E` is a pair $`(c, v)` of a sound
speed and a velocity at each point. Its acoustical metric has inverse
$`g^{-1} = -c^{-2} B \otimes B + \sum_i \partial_i \otimes \partial_i`, with
$`B = \partial_t + v \cdot \nabla` the material derivative. An acoustical function of the field is a
$`C^1` function $`u` with nonzero spatial gradient whose differential is future null for this
metric:

    ∂ₜ u + v · ∇u = c |∇u|.

Its level sets are sound fronts. With $`\kappa = 1 / |\nabla u|`, $`\hat{T} = \kappa \nabla u`,
$`T = \kappa \hat{T}` and $`L = B - c \hat{T}`, one has $`L u = 0` and $`T u = 1`: $`L` is the
generator of the level sets normalised by $`L t = 1`, and $`\kappa` measures the spacing of the
fronts. The main result is the propagation equation

    L κ = T̂ʲ T(vʲ) − T(c)

for a $`C^2` acoustical function of a differentiable field, obtained by differentiating the eikonal
equation along $`\hat{T}` and using the symmetry of the second derivative of $`u`.

An acoustical function is nondecreasing along every curve whose velocity lies in the sound cone, and
constant along the integral curves of $`L`. Let $`E` be finite-dimensional and let $`(c, v)` be a
$`C^1` field with $`c \ge 0` on a slab $`[t_0, t_1) \times E`, with $`c` and $`\|v\|` bounded on
each closed subslab $`[t_0, t_2] \times E`, $`t_2 < t_1`. Then every point of the slab is the
endpoint of a null curve from the initial slice along which a given $`C^2` acoustical function is
constant; comparing a second acoustical function along it shows that a $`C^2` acoustical function on
the slab is determined among $`C^2` ones by its values on $`\{t_0\} \times E`.

The main declarations are:

* {forward}`TauCeti.CompressibleEuler.IsAcousticalFunction`: acoustical functions of a sound-cone
  field on a set of spacetime;
* {forward}`TauCeti.CompressibleEuler.IsAcousticalFunction.fderivWithin_apply_generator_eq_zero`:
  $`L u = 0`;
* {forward}`TauCeti.CompressibleEuler.IsAcousticalFunction.transport_kappa`: the propagation
  equation for $`\kappa`;
* {forward}`TauCeti.CompressibleEuler.IsAcousticalFunction.transport_kappa_polytropic`: its form
  $`L \kappa = m' + e' \kappa` for a polytropic gas, with
  $`m' = -((\gamma + 1) / (\gamma - 1)) T(c)` and $`e' = -c^{-1} \hat{T}^j L(v^j)`;
* {forward}`TauCeti.CompressibleEuler.IsAcousticalFunction.monotoneOn_of_norm_sub_le`: acoustical
  functions are nondecreasing along future causal curves;
* {forward}`TauCeti.CompressibleEuler.IsAcousticalFunction.exists_null_curve_of_mem_slab`: on a
  slab, every point is the endpoint of a null curve from the initial slice along which $`u` is
  constant;
* {forward}`TauCeti.CompressibleEuler.IsAcousticalFunction.le_of_mem_slab` and
  {forward}`TauCeti.CompressibleEuler.IsAcousticalFunction.eqOn_slab`: comparison and uniqueness of
  acoustical functions on a slab with given values on the initial slice;
* {forward}`TauCeti.CompressibleEuler.isAcousticalFunction_const`: the plane sound fronts of a
  constant field.

See Demetrios Christodoulou and Shuang Miao, _Compressible Flow and Euler's Equations_, §2.1,
and Tian-Wen Luo and Pin Yu, *On the stability of multi-dimensional rarefaction waves I: the
energy estimates*, §§2.1–2.2.
-/

public section

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An acoustical function on $`W \subseteq \mathbb{R} \times E` for the sound-cone field $`(c, v)`,
given as a map $`\kappa : \mathbb{R} \times E \to \mathbb{R} \times E` with
$`\kappa p = (c p, v p)`: {lean}`u` is $`C^1` on {lean}`W`, its spatial differential is nonzero, and
$`\partial_t u + v \cdot \nabla u = c |\nabla u|`, so that $`du` is future null for the acoustical
metric of $`(c, v)`. Derivatives are taken within {lean}`W`; the derivative of {lean}`u` applied to
$`(1, v)` is $`\partial_t u + v \cdot \nabla u`, and the norm of its restriction to {lean}`E` is
$`|\nabla u|`. -/
structure IsAcousticalFunction (κ : ℝ × E → ℝ × E) (W : Set (ℝ × E)) (u : ℝ × E → ℝ) :
    Prop where
  /-- The function is continuously differentiable on {lean}`W`. -/
  contDiffOn : ContDiffOn ℝ 1 u W
  /-- The spatial differential $`\nabla u` vanishes nowhere on {lean}`W`. -/
  fderivWithin_comp_inr_ne_zero :
    ∀ p ∈ W, (fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0
  /-- The eikonal equation with the future sign, $`\partial_t u + v \cdot \nabla u = c |\nabla u|`.
-/
  fderivWithin_apply_eq : ∀ p ∈ W, fderivWithin ℝ u W p (1, (κ p).2) =
    (κ p).1 * ‖(fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)‖

variable {κ : ℝ × E → ℝ × E} {W : Set (ℝ × E)} {u : ℝ × E → ℝ}

/-- The spatial gradient $`(\operatorname{toDual}_{\mathbb{R}, E})^{-1}(du \circ \iota)` of an
acoustical function is nonzero. -/
private theorem IsAcousticalFunction.toDual_symm_ne_zero [CompleteSpace E]
    (hu : IsAcousticalFunction κ W u) {p : ℝ × E} (hp : p ∈ W) :
    (toDual ℝ E).symm ((fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)) ≠ 0 := by
  rw [← norm_ne_zero_iff, LinearIsometryEquiv.norm_map, norm_ne_zero_iff]
  exact hu.fderivWithin_comp_inr_ne_zero p hp

/-- The generator $`L = B - c \hat{T} = (1, v - c |\nabla u|^{-1} \nabla u)` of the level sets of an
acoustical function is tangent to them: $`L u = 0`. Here $`\nabla u` is the gradient of the spatial
differential $`du \circ \iota` of {lean}`u`, written as
$`(\operatorname{toDual}_{\mathbb{R}, E})^{-1}(du \circ \iota)`. At an interior point where
{lean}`u` is differentiable, {name}`fderivWithin_of_mem_nhds` and
{name}`TauCeti.gradient_slice_right` identify it with the gradient of $`x \mapsto u (t, x)` used in
{forward}`IsAcousticalFunction.transport_kappa`. -/
theorem IsAcousticalFunction.fderivWithin_apply_generator_eq_zero [CompleteSpace E]
    (hu : IsAcousticalFunction κ W u) {p : ℝ × E} (hp : p ∈ W) :
    let du := fderivWithin ℝ u W p
    let grad : E := (toDual ℝ E).symm (du.comp (ContinuousLinearMap.inr ℝ ℝ E))
    du (1, (κ p).2 - ((κ p).1 * ‖grad‖⁻¹) • grad) = 0 := by
  intro du grad
  have hgrad : du (0, grad) = ‖grad‖ ^ 2 := by
    rw [← inner_toDual_symm_comp_inr, real_inner_self_eq_norm_sq]
  have hnorm : ‖grad‖ = ‖du.comp (ContinuousLinearMap.inr ℝ ℝ E)‖ :=
    LinearIsometryEquiv.norm_map _ _
  have : ‖grad‖ ≠ 0 := norm_ne_zero_iff.2 (hu.toDual_symm_ne_zero hp)
  rw [Prod.mk_sub_smul, map_sub, map_smul, hgrad, hu.fderivWithin_apply_eq p hp, ← hnorm,
    smul_eq_mul]
  field_simp
  ring

section Transport

variable [CompleteSpace E]

/-- Differentiating the eikonal equation $`du(1, v) = c |\nabla u|` at an interior point {lean}`p`
in the direction {lean}`X`, where {lean}`N` is the derivative of $`|\nabla u|` at {lean}`p`:
$`d^2u(X)(1, v) + du(0, dv(X)) = dc(X) |\nabla u| + c N(X)`. -/
private theorem fderiv_eikonal {c : ℝ × E → ℝ} {v : ℝ × E → E}
    (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) W u) {p : ℝ × E} (hW : W ∈ 𝓝 p)
    (hc : DifferentiableAt ℝ c p) (hv : DifferentiableAt ℝ v p) (hu₂ : ContDiffAt ℝ 2 u p)
    {N : ℝ × E →L[ℝ] ℝ} (hN : HasFDerivAt (fun q ↦ ‖gradient (fun x ↦ u (q.1, x)) q.2‖) N p)
    (X : ℝ × E) :
    fderiv ℝ (fderiv ℝ u) p X (1, v p) + fderiv ℝ u p (0, fderiv ℝ v p X) =
      fderiv ℝ c p X * ‖gradient (fun x ↦ u (p.1, x)) p.2‖ + c p * N X := by
  have heik : ∀ᶠ q in 𝓝 p,
      fderiv ℝ u q (1, v q) - c q * ‖gradient (fun x ↦ u (q.1, x)) q.2‖ = 0 := by
    filter_upwards [eventually_eventually_nhds.2 hW, hu₂.eventually (by simp)] with q hq hq₂
    rw [gradient_slice_right (a := q.1) (b := q.2) (hq₂.differentiableAt (by simp)),
      LinearIsometryEquiv.norm_map, Prod.mk.eta, ← fderivWithin_of_mem_nhds hq, sub_eq_zero]
    exact hu.fderivWithin_apply_eq q (mem_of_mem_nhds hq)
  have hF := ((hu₂.hasFDerivAt_fderiv le_rfl).clm_apply
    ((hasFDerivAt_const 1 p).prodMk hv.hasFDerivAt)).sub (hc.hasFDerivAt.mul hN)
  have key := congrArg (fun φ : ℝ × E →L[ℝ] ℝ ↦ φ X)
    (HasFDerivAt.eq_zero_of_eventually_const hF heik)
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul] at key
  linear_combination key

/-- *The propagation equation for $`\kappa`.* Let {lean}`u` be an acoustical function on {lean}`W`
for the field $`(c, v)`, $`C^2` at a point {lean}`p` of the interior of {lean}`W` where {lean}`c`
and {lean}`v` are differentiable. With $`\nabla u` the spatial gradient, $`\kappa = 1/|\nabla u|`,
$`\hat{T} = \kappa \nabla u`, $`T = \kappa \hat{T}` and $`L = \partial_t + v - c \hat{T}`, at
{lean}`p`

    L κ = T̂ʲ T(vʲ) − T(c). -/
theorem IsAcousticalFunction.transport_kappa {c : ℝ × E → ℝ} {v : ℝ × E → E}
    (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) W u) {p : ℝ × E} (hW : W ∈ 𝓝 p)
    (hc : DifferentiableAt ℝ c p) (hv : DifferentiableAt ℝ v p) (hu₂ : ContDiffAt ℝ 2 u p) :
    let grad : ℝ × E → E := fun q ↦ gradient (fun x ↦ u (q.1, x)) q.2
    let kappa : ℝ × E → ℝ := fun q ↦ ‖grad q‖⁻¹
    let That : E := kappa p • grad p
    let T : ℝ × E := (0, kappa p • That)
    fderiv ℝ kappa p (1, v p - c p • That) = ⟪That, fderiv ℝ v p T⟫ - fderiv ℝ c p T := by
  intro grad kappa That T
  have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u q :=
    (hu₂.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
  -- The second derivative of `u` at `p` and its symmetry.
  have hD := hu₂.hasFDerivAt_fderiv le_rfl
  have hsymm := second_derivative_symmetric_of_eventually
    (hdiff.mono fun q hq ↦ hq.hasFDerivAt) hD
  have hgp : grad p = (toDual ℝ E).symm ((fderiv ℝ u p).comp (ContinuousLinearMap.inr ℝ ℝ E)) :=
    gradient_slice_right hdiff.self_of_nhds
  have hinner (w : E) : ⟪grad p, w⟫ = fderiv ℝ u p (0, w) := by
    rw [hgp, inner_toDual_symm_comp_inr]
  have hg : grad p ≠ 0 := by
    rw [hgp, ← fderivWithin_of_mem_nhds hW]
    exact hu.toDual_symm_ne_zero (mem_of_mem_nhds hW)
  -- The derivatives `X ↦ |∇u|⁻¹ d²u(X)(0, ∇u)` of `|∇u|` and `X ↦ −|∇u|⁻² N(X)` of `κ` at `p`.
  have hN := hasFDerivAt_norm_gradient_slice_right hdiff hD hg
  have hK : HasFDerivAt kappa (-(‖grad p‖ ^ 2)⁻¹ • ‖grad p‖⁻¹ •
      (fderiv ℝ (fderiv ℝ u) p).flip (0, grad p)) p :=
    (hasDerivAt_inv (norm_ne_zero_iff.2 hg)).comp_hasFDerivAt p hN
  have key := fderiv_eikonal hu hW hc hv hu₂ hN (0, grad p)
  rw [hK.fderiv]
  simp only [That, T, kappa, grad] at hg hinner key ⊢
  generalize gradient (fun x ↦ u (p.1, x)) p.2 = g at hg hinner key ⊢
  simp only [smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul] at key ⊢
  have hL : ((1 : ℝ), v p - c p • ‖g‖⁻¹ • g) = (1, v p) - (c p * ‖g‖⁻¹) • ((0 : ℝ), g) := by
    rw [smul_smul, Prod.mk_sub_smul]
  have hT : ((0 : ℝ), ‖g‖⁻¹ • ‖g‖⁻¹ • g) = (‖g‖⁻¹ ^ 2) • ((0 : ℝ), g) := by
    ext <;> simp [smul_smul, sq]
  rw [← hinner] at key
  rw [hsymm, hL, hT]
  simp only [map_sub, map_smul, smul_eq_mul, real_inner_smul_left, real_inner_smul_right]
  have hgne : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg
  field_simp at key ⊢
  linear_combination -key

end Transport

/-- *The propagation equation for $`\kappa` in a polytropic gas.* Let $`U = (\rho, v, s)` be a
classical solution on {lean}`W` for the polytropic law $`P = k \rho^{\gamma}`, $`\gamma \ne 1`, with
sound speed $`c`, and {lean}`u` an acoustical function on {lean}`W` of its acoustical field
$`(c, v)`, $`C^2` at an interior point {lean}`p` of {lean}`W`. With $`\kappa`, $`\hat{T}`, $`T` and
$`L` as in {name}`IsAcousticalFunction.transport_kappa`, at {lean}`p`

    L κ = m′ + e′ κ,   m′ = −((γ + 1) / (γ − 1)) T(c),   e′ = −c⁻¹ T̂ʲ L(vʲ).

This is the general propagation equation rewritten with the momentum equation $`Bv = -\nabla h`,
where $`h = c^2 / (\gamma - 1)` is the enthalpy. -/
theorem IsAcousticalFunction.transport_kappa_polytropic {n : ℕ} {k γ : ℝ} (hk : 0 < k)
    (hγ : 0 < γ) (hγ1 : γ ≠ 1)
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {W : Set (ℝ × EuclideanSpace ℝ (Fin n))} {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : (BarotropicEquationOfState.polytropic k γ hk hγ).toEquationOfState.IsSolution W U)
    (hu : IsAcousticalFunction (fun q ↦
      ((BarotropicEquationOfState.polytropic k γ hk hγ).soundSpeed (U q).1,
        (U q).2.1)) W u)
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hW : W ∈ 𝓝 p) (hu₂ : ContDiffAt ℝ 2 u p) :
    let c : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
      (BarotropicEquationOfState.polytropic k γ hk hγ).soundSpeed (U q).1
    let v : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun q ↦ (U q).2.1
    let grad : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun q ↦
      gradient (fun x ↦ u (q.1, x)) q.2
    let kappa : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ ‖grad q‖⁻¹
    let That : EuclideanSpace ℝ (Fin n) := kappa p • grad p
    let T : ℝ × EuclideanSpace ℝ (Fin n) := (0, kappa p • That)
    let L : ℝ × EuclideanSpace ℝ (Fin n) := (1, v p - c p • That)
    fderiv ℝ kappa p L = -((γ + 1) / (γ - 1)) * fderiv ℝ c p T +
      (-(c p)⁻¹ * ⟪That, fderiv ℝ v p L⟫) * kappa p := by
  intro c v grad kappa That T L
  set P := BarotropicEquationOfState.polytropic k γ hk hγ
  have hp := mem_of_mem_nhds hW
  have hρp : (U p).1 ∈ P.domain := by simpa [P] using hU.density_pos hp
  have hdU : HasFDerivAt U (fderiv ℝ U p) p :=
    ((hU.contDiffOn.contDiffAt hW).differentiableAt one_ne_zero).hasFDerivAt
  have hv : HasFDerivAt v ((ContinuousLinearMap.fst ℝ _ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (fderiv ℝ U p))) p := hdU.snd.fst
  have hc : DifferentiableAt ℝ c p :=
    ((P.contDiffOn_soundSpeed.contDiffAt (P.isOpen_domain.mem_nhds hρp)).differentiableAt
      (by simp)).comp p hdU.fst.differentiableAt
  have hcp : 0 < c p := P.soundSpeed_pos hρp
  have key : fderiv ℝ kappa p (1, v p - c p • That) =
      ⟪That, fderiv ℝ v p T⟫ - fderiv ℝ c p T :=
    hu.transport_kappa hW hc hv.differentiableAt hu₂
  -- The momentum equation along `T̂`: `⟪Bv, T̂⟫ = −(2 / (γ − 1)) c T̂(c)`.
  have hmom : ⟪fderiv ℝ v p (1, v p), That⟫ = -(2 / (γ - 1)) * c p * fderiv ℝ c p (0, That) := by
    have h := hU.inner_fderivWithin_velocity_polytropic hk hγ hγ1 hp That
    rw [fderivWithin_of_mem_nhds hW, fderivWithin_of_mem_nhds hW] at h
    rw [hv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    simpa only [c, v, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] using h
  have hT : T = kappa p • ((0 : ℝ), That) := by ext <;> simp [T]
  have hL : L = (1, v p) - c p • ((0 : ℝ), That) := Prod.mk_sub_smul _ _ _ _
  -- `key` is stated for the unfolded value of the local definition `L`.
  rw [show fderiv ℝ kappa p L = ⟪That, fderiv ℝ v p T⟫ - fderiv ℝ c p T from key, hT, hL]
  simp only [map_sub, map_smul, inner_sub_right, real_inner_smul_right, smul_eq_mul]
  rw [real_inner_comm (fderiv ℝ v p (1, v p)) That, hmom]
  have hγ1' : γ - 1 ≠ 0 := sub_ne_zero.2 hγ1
  field_simp
  ring

section Slab

/-- *Acoustical functions are nondecreasing along future causal curves.* Let {lean}`u` be an
acoustical function on {lean}`W` of the field $`(c, v)`, and $`t \mapsto (t, x t)` a curve in
{lean}`W` over a convex set $`D \subseteq \mathbb{R}` whose velocity lies in the sound cone,
$`\|x' - v\| \le c`. Then {lean}`fun t ↦ u (t, x t)` is monotone on {lean}`D`. -/
theorem IsAcousticalFunction.monotoneOn_of_norm_sub_le {c : ℝ × E → ℝ} {v : ℝ × E → E}
    (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) W u) {D : Set ℝ} (hD : Convex ℝ D)
    {x x' : ℝ → E} (hxW : ∀ t ∈ D, (t, x t) ∈ W) (hx : ∀ t ∈ D, HasDerivWithinAt x (x' t) D t)
    (hcausal : ∀ t ∈ D, ‖x' t - v (t, x t)‖ ≤ c (t, x t)) :
    MonotoneOn (fun t ↦ u (t, x t)) D := by
  -- The derivative of `t ↦ u (t, x t)` is `du(1, x′)`.
  have hdu (t : ℝ) (ht : t ∈ D) : HasDerivWithinAt (fun s ↦ u (s, x s))
      (fderivWithin ℝ u W (t, x t) (1, x' t)) D t :=
    (hu.contDiffOn.differentiableOn one_ne_zero _ (hxW t ht)).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t D).prodMk (hx t ht)) hxW
  refine monotoneOn_of_hasDerivWithinAt_nonneg hD (fun t ht ↦ (hdu t ht).continuousWithinAt)
    (fun t ht ↦ (hdu t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
  replace ht := interior_subset ht
  set du := fderivWithin ℝ u W (t, x t)
  set φ := du.comp (ContinuousLinearMap.inr ℝ ℝ E)
  -- `du(1, x′) = du(1, v) + ∇u · (x′ − v) ≥ c |∇u| − |∇u| ‖x′ − v‖ ≥ 0`.
  have hsplit : du (1, x' t) = du (1, v (t, x t)) + φ (x' t - v (t, x t)) := by
    rw [ContinuousLinearMap.comp_apply, ← map_add]
    congr 1
    ext <;> simp
  have hφ := (abs_le.1 (by simpa only [Real.norm_eq_abs] using φ.le_opNorm (x' t - v (t, x t)))).1
  rw [hsplit, hu.fderivWithin_apply_eq _ (hxW t ht)]
  nlinarith [mul_nonneg (norm_nonneg φ) (sub_nonneg.2 (hcausal t ht))]

variable [FiniteDimensional ℝ E]

/-- *Null curves of constant {lean}`u` on a slab reach the initial slice.* Let {lean}`u` be a $`C^2`
acoustical function on the slab $`[t_0, t_1) \times E` of a $`C^1` field $`(c, v)` with $`c \ge 0`,
such that {lean}`c` and $`\|v\|` are bounded on $`[t_0, t_2] \times E` for every $`t_2 < t_1`.
Through every point {lean}`p` of the slab runs a curve $`t \mapsto (t, x t)`, $`t_0 \le t \le p_1`,
ending at {lean}`p`, which is null for the acoustical metric ($`\|x' - v\| = c`) and along which
{lean}`u` is constant. -/
theorem IsAcousticalFunction.exists_null_curve_of_mem_slab {c : ℝ × E → ℝ} {v : ℝ × E → E}
    {t₀ t₁ : ℝ} (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) (Ico t₀ t₁ ×ˢ univ) u)
    (hu₂ : ContDiffOn ℝ 2 u (Ico t₀ t₁ ×ˢ univ)) (hc : ContDiffOn ℝ 1 c (Ico t₀ t₁ ×ˢ univ))
    (hv : ContDiffOn ℝ 1 v (Ico t₀ t₁ ×ˢ univ)) (hc₀ : ∀ q ∈ Ico t₀ t₁ ×ˢ univ, 0 ≤ c q)
    (hbdd : ∀ t₂ < t₁, ∃ M, ∀ q ∈ Icc t₀ t₂ ×ˢ (univ : Set E), c q ≤ M ∧ ‖v q‖ ≤ M)
    {p : ℝ × E} (hp : p ∈ Ico t₀ t₁ ×ˢ univ) :
    ∃ x x' : ℝ → E, x p.1 = p.2 ∧ ∀ t ∈ Icc t₀ p.1, HasDerivWithinAt x (x' t) (Icc t₀ p.1) t ∧
      ‖x' t - v (t, x t)‖ = c (t, x t) ∧ u (t, x t) = u p := by
  set S := Ico t₀ t₁ ×ˢ (univ : Set E)
  have hp₀ := hp.1.1
  have hp₁ := hp.1.2
  have hsub : Icc t₀ p.1 ×ˢ (univ : Set E) ⊆ S := prod_mono (Icc_subset_Ico_right hp₁) le_rfl
  -- The gradient `∇u` and the spatial part `w = v − c T̂` of the generator `L` are `C¹`.
  set g : ℝ × E → E := fun q ↦
    (toDual ℝ E).symm ((fderivWithin ℝ u S q).comp (ContinuousLinearMap.inr ℝ ℝ E))
  have hg₀ (q : ℝ × E) (hq : q ∈ S) : g q ≠ 0 := hu.toDual_symm_ne_zero hq
  have hg : ContDiffOn ℝ 1 g S :=
    (toDual ℝ E).symm.contDiff.comp_contDiffOn
      ((hu₂.fderivWithin ((uniqueDiffOn_Ico t₀ t₁).prod uniqueDiffOn_univ) (by norm_num)).clm_comp
        contDiffOn_const)
  set w : ℝ × E → E := fun q ↦ v q - (c q * ‖g q‖⁻¹) • g q
  have hw : ContDiffOn ℝ 1 w S :=
    hv.sub ((hc.mul ((hg.norm ℝ hg₀).inv fun q hq ↦ norm_ne_zero_iff.2 (hg₀ q hq))).smul hg)
  have hnorm (q : ℝ × E) (hq : q ∈ S) : ‖w q - v q‖ = c q := by
    simp [w, norm_smul, abs_of_nonneg (hc₀ q hq), norm_ne_zero_iff.2 (hg₀ q hq)]
  -- The curve is the integral curve of the generator `L = B − c T̂`, run back from `p`.
  -- `w` is bounded on `[t₀, p.1] × E`, so its integral curve through `p` reaches `t₀`.
  obtain ⟨M, hM⟩ := hbdd p.1 hp₁
  have hwM (t : ℝ) (ht : t ∈ Icc t₀ p.1) (y : E) : ‖w (t, y)‖ ≤ (2 * M).toNNReal := by
    have hq : (t, y) ∈ S := hsub ⟨ht, mem_univ y⟩
    obtain ⟨hcM, hvM⟩ := hM (t, y) ⟨ht, mem_univ y⟩
    calc ‖w (t, y)‖ ≤ ‖v (t, y)‖ + ‖w (t, y) - v (t, y)‖ := norm_le_insert' _ _
      _ ≤ (2 * M).toNNReal := by
        rw [hnorm _ hq, Real.coe_toNNReal']
        exact (by linarith : ‖v (t, y)‖ + c (t, y) ≤ 2 * M).trans (le_max_left _ _)
  obtain ⟨x, hx₀, hx⟩ := LocallyLipschitzOn.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_bounded
    ((hw.mono hsub).locallyLipschitzOn ((convex_Icc t₀ p.1).prod convex_univ)) ⟨hp₀, le_rfl⟩ _
    hwM p.2
  have hxS (t : ℝ) (ht : t ∈ Icc t₀ p.1) : (t, x t) ∈ S := hsub ⟨ht, mem_univ _⟩
  -- Along the curve the derivative of `u` is `L u = 0`, so `u` is constant on it.
  have hdu (t : ℝ) (ht : t ∈ Ico t₀ p.1) :
      HasDerivWithinAt (fun s ↦ u (s, x s)) 0 (Ici t) t := by
    have hxt := hxS t (Ico_subset_Icc_self ht)
    have h := (hu.contDiffOn.differentiableOn one_ne_zero _ hxt).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t _).prodMk
        (hx t (Ico_subset_Icc_self ht))) hxS
    have hL : fderivWithin ℝ u S (t, x t) (1, w (t, x t)) = 0 :=
      hu.fderivWithin_apply_generator_eq_zero hxt
    rw [hL] at h
    exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hconst := constant_of_has_deriv_right_zero
    (fun t ht ↦ ContinuousWithinAt.comp (f := fun s ↦ (s, x s))
      (hu.contDiffOn.continuousOn _ (hxS t ht))
      (continuousWithinAt_id.prodMk (hx t ht).continuousWithinAt) hxS) hdu
  refine ⟨x, fun t ↦ w (t, x t), hx₀, fun t ht ↦ ⟨hx t ht, hnorm _ (hxS t ht), ?_⟩⟩
  have h := (hconst t ht).trans (hconst p.1 ⟨hp₀, le_rfl⟩).symm
  simpa only [Function.comp_apply, hx₀] using h

/-- *Comparison of acoustical functions on a slab.* Let $`(c, v)` be a $`C^1` field with $`c \ge 0`
on the slab $`[t_0, t_1) \times E`, with {lean}`c` and $`\|v\|` bounded on $`[t_0, t_2] \times E`
for every $`t_2 < t_1`. If {lean}`u` is a $`C^2` acoustical function and $`u'` an acoustical
function of this field on the slab, and $`u \le u'` on the initial slice $`\{t_0\} \times E`, then
$`u \le u'` on the slab. -/
theorem IsAcousticalFunction.le_of_mem_slab {c : ℝ × E → ℝ} {v : ℝ × E → E} {t₀ t₁ : ℝ}
    {u' : ℝ × E → ℝ} (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) (Ico t₀ t₁ ×ˢ univ) u)
    (hu₂ : ContDiffOn ℝ 2 u (Ico t₀ t₁ ×ˢ univ))
    (hu' : IsAcousticalFunction (fun q ↦ (c q, v q)) (Ico t₀ t₁ ×ˢ univ) u')
    (hc : ContDiffOn ℝ 1 c (Ico t₀ t₁ ×ˢ univ)) (hv : ContDiffOn ℝ 1 v (Ico t₀ t₁ ×ˢ univ))
    (hc₀ : ∀ q ∈ Ico t₀ t₁ ×ˢ univ, 0 ≤ c q)
    (hbdd : ∀ t₂ < t₁, ∃ M, ∀ q ∈ Icc t₀ t₂ ×ˢ (univ : Set E), c q ≤ M ∧ ‖v q‖ ≤ M)
    (h₀ : ∀ y, u (t₀, y) ≤ u' (t₀, y)) {p : ℝ × E} (hp : p ∈ Ico t₀ t₁ ×ˢ univ) :
    u p ≤ u' p := by
  obtain ⟨x, x', hx₀, hx⟩ := hu.exists_null_curve_of_mem_slab hu₂ hc hv hc₀ hbdd hp
  have hxS (t : ℝ) (ht : t ∈ Icc t₀ p.1) : (t, x t) ∈ Ico t₀ t₁ ×ˢ (univ : Set E) :=
    ⟨⟨ht.1, ht.2.trans_lt hp.1.2⟩, mem_univ _⟩
  have hmono := hu'.monotoneOn_of_norm_sub_le (convex_Icc t₀ p.1) hxS (fun t ht ↦ (hx t ht).1)
    fun t ht ↦ (hx t ht).2.1.le
  have hstart : t₀ ∈ Icc t₀ p.1 := ⟨le_rfl, hp.1.1⟩
  have hend : p.1 ∈ Icc t₀ p.1 := ⟨hp.1.1, le_rfl⟩
  calc u p = u (t₀, x t₀) := ((hx t₀ hstart).2.2).symm
    _ ≤ u' (t₀, x t₀) := h₀ _
    _ ≤ u' (p.1, x p.1) := hmono hstart hend hp.1.1
    _ = u' p := by rw [hx₀]

/-- *Uniqueness of acoustical functions on a slab.* Let $`(c, v)` be a $`C^1` field with $`c \ge 0`
on the slab $`[t_0, t_1) \times E`, with {lean}`c` and $`\|v\|` bounded on $`[t_0, t_2] \times E`
for every $`t_2 < t_1`. Two $`C^2` acoustical functions of this field on the slab with the same
values on the initial slice $`\{t_0\} \times E` agree on the slab. -/
theorem IsAcousticalFunction.eqOn_slab {c : ℝ × E → ℝ} {v : ℝ × E → E} {t₀ t₁ : ℝ}
    {u' : ℝ × E → ℝ} (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) (Ico t₀ t₁ ×ˢ univ) u)
    (hu₂ : ContDiffOn ℝ 2 u (Ico t₀ t₁ ×ˢ univ))
    (hu' : IsAcousticalFunction (fun q ↦ (c q, v q)) (Ico t₀ t₁ ×ˢ univ) u')
    (hu'₂ : ContDiffOn ℝ 2 u' (Ico t₀ t₁ ×ˢ univ))
    (hc : ContDiffOn ℝ 1 c (Ico t₀ t₁ ×ˢ univ)) (hv : ContDiffOn ℝ 1 v (Ico t₀ t₁ ×ˢ univ))
    (hc₀ : ∀ q ∈ Ico t₀ t₁ ×ˢ univ, 0 ≤ c q)
    (hbdd : ∀ t₂ < t₁, ∃ M, ∀ q ∈ Icc t₀ t₂ ×ˢ (univ : Set E), c q ≤ M ∧ ‖v q‖ ≤ M)
    (h₀ : ∀ y, u (t₀, y) = u' (t₀, y)) : EqOn u u' (Ico t₀ t₁ ×ˢ univ) := fun _ hp ↦
  le_antisymm (hu.le_of_mem_slab hu₂ hu' hc hv hc₀ hbdd (fun y ↦ (h₀ y).le) hp)
    (hu'.le_of_mem_slab hu'₂ hu hc hv hc₀ hbdd (fun y ↦ (h₀ y).ge) hp)

end Slab

/-- *Plane sound fronts.* For the constant field $`(c_0, v_0)` and a unit vector {lean}`e`, the
function $`u(t, x) = (\langle v_0, e \rangle + c_0) (t - t_0) - \langle e, x \rangle` is an
acoustical function on every set of unique differentiability. Its level sets are the hyperplanes
$`\langle e, x \rangle = (\langle v_0, e \rangle + c_0) (t - t_0) + \mathrm{const}`, moving in the
direction {lean}`e` with speed {lean}`⟪v₀, e⟫ + c₀`. -/
theorem isAcousticalFunction_const (hW : UniqueDiffOn ℝ W) (c₀ : ℝ) (v₀ : E) {e : E}
    (he : ‖e‖ = 1) (t₀ : ℝ) :
    IsAcousticalFunction (fun _ ↦ (c₀, v₀)) W
      (fun q ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫) := by
  set φ : ℝ × E →L[ℝ] ℝ := (⟪v₀, e⟫ + c₀) • ContinuousLinearMap.fst ℝ ℝ E -
    (innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hφ : ∀ q, HasFDerivAt (fun q : ℝ × E ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫) φ q := by
    intro q
    have h := (φ.hasFDerivAt (x := q)).add_const (-((⟪v₀, e⟫ + c₀) * t₀))
    convert h using 1
    ext q'
    simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', coe_innerSL_apply, φ]
    ring
  have hd : ∀ q ∈ W, fderivWithin ℝ (fun q : ℝ × E ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫)
      W q = φ := fun q hq ↦ (hφ q).hasFDerivWithinAt.fderivWithin (hW q hq)
  have hcomp : φ.comp (ContinuousLinearMap.inr ℝ ℝ E) = -innerSL ℝ e := by
    ext x
    simp [φ]
  have hcd : ContDiff ℝ 1 (fun q : ℝ × E ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫) :=
    (contDiff_const.mul (contDiff_fst.sub contDiff_const)).sub (contDiff_const.inner ℝ contDiff_snd)
  refine ⟨hcd.contDiffOn, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hd q hq, hcomp, neg_ne_zero, ← norm_ne_zero_iff, innerSL_apply_norm, he]
    exact one_ne_zero
  · rw [hd q hq, hcomp, norm_neg, innerSL_apply_norm, he]
    simp [φ, real_inner_comm]

end TauCeti.CompressibleEuler
