/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Submersion
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Complex.Circle.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Submersion.Split
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hopf projection is a smooth submersion

Complex projective space $`CP^n` is the orbit space of the unit sphere $`S^{2n+1}` of
$`\mathbb{C}^{n+1}` under scalar multiplication by unit complex numbers
({name}`TauCeti.ComplexProjectiveSpace`), and its projection
{name}`TauCeti.ComplexProjectiveSpace.mk` is the Hopf fibration. This file shows that
{forward_lean (ns := TauCeti.ComplexProjectiveSpace)}`mk` is a smooth submersion for the real smooth
structure underlying the homogeneous-ratio atlas of $`CP^n`
({name}`TauCeti.ComplexProjectiveSpace.instIsManifoldReal`) and the stereographic structure of the
sphere.

On the part of the sphere where the coordinate $`w_k` is nonzero,
{forward_lean (ns := TauCeti.ComplexProjectiveSpace)}`mk` read in the chart $`X_k \ne 0` is the
smooth map $`w \mapsto (w_j / w_k)_{j \ne k}`. Its derivative is onto because
{forward_lean (ns := TauCeti.ComplexProjectiveSpace)}`mk` has smooth local sections through every
point: the unit representative $`w / \|w\|` of the homogeneous coordinate vector
$`w = (z_0, \ldots, 1, \ldots, z_{n-1})` ({name}`TauCeti.ComplexProjectiveSpace.affineUnitVector`),
rotated by a unit complex number so that it passes through the given point, composes with
{forward_lean (ns := TauCeti.ComplexProjectiveSpace)}`mk` to the inverse of the chart.

The circle {name}`Circle` acts smoothly, freely and properly on the sphere with the fibres of
{forward_lean (ns := TauCeti.ComplexProjectiveSpace)}`mk` as its orbits, so the quotient manifold
theorem gives the orbit space of {name}`Circle` on $`S^{2n+1}`
({name}`MulAction.orbitRel.Quotient`) a smooth structure of its own
({name}`ProperSMul.orbitRelQuotientChartedSpace`). As
{forward_lean (ns := TauCeti.ComplexProjectiveSpace)}`mk` is a smooth submersion with these fibres,
the identity on orbits is a diffeomorphism between the quotient structure and the homogeneous-ratio
structure ({forward}`TauCeti.ComplexProjectiveSpace.orbitRelQuotientDiffeomorph`): the two smooth
structures on $`CP^n` agree.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.contMDiff_affineUnitVector`: the unit representative of
  an affine point is a smooth map into the sphere.
* {forward}`TauCeti.ComplexProjectiveSpace.contMDiff_mk`: the Hopf projection is smooth, of every
  order.
* {forward}`TauCeti.ComplexProjectiveSpace.surjective_mfderiv_mk`: its derivative is onto at every
  point.
* {forward}`TauCeti.ComplexProjectiveSpace.isSubmersion_mk`: it is a submersion.
* {forward}`TauCeti.ComplexProjectiveSpace.ker_mfderiv_mk`: its vertical vectors at $`x` are those
  read in $`\mathbb{C}^{n+1}` as real multiples of $`i x`, the velocity of the circle orbit
  $`t \mapsto e^{it} x`.
* {forward}`TauCeti.ComplexProjectiveSpace.orbitRelQuotientDiffeomorph`: the diffeomorphism from the
  quotient manifold of the circle action onto $`CP^n`, sending the orbit of $`x` to
  {forward_lean (ns := TauCeti.ComplexProjectiveSpace)}`mk n x`
  ({forward}`TauCeti.ComplexProjectiveSpace.orbitRelQuotientDiffeomorph_mk`).

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer GTM 218 (2013), Theorem 4.31
  (uniqueness of smooth quotients) and Theorem 21.10 (the quotient manifold theorem).
* E. Meinrenken, _Group actions on manifolds_, lecture notes, University of Toronto (2003),
  Theorem 1.21.
-/

public section

noncomputable section

open Function Metric Set
open scoped ContDiff Manifold

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-! ### Smooth local sections over the affine charts -/

/-- The homogeneous coordinate vector $`(z_0, \ldots, 1, \ldots, z_{n-1})` of an affine point is a
smooth function of the affine coordinates. -/
theorem contDiff_affineVector (k : Fin (n + 1)) {r : ℕ∞ω} :
    ContDiff ℝ r (affineVector (n := n) k) := by
  refine (contDiff_piLp 2).2 fun i ↦ ?_
  induction i using k.succAboveCases with
  | x => simpa only [affineVector_apply_self] using contDiff_const
  | p j => simpa only [affineVector_apply_succAbove] using contDiff_apply ℝ (fun _ ↦ ℂ) j

/-- The unit representative $`w / \|w\|` of the point with affine coordinates $`z` in the chart
$`X_k \ne 0` is a smooth map into the unit sphere $`S^{2n+1}`. -/
theorem contMDiff_affineUnitVector (k : Fin (n + 1)) {r : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) (𝓡 (2 * n + 1)) r (affineUnitVector (n := n) k) := by
  have hv := contDiff_affineVector (n := n) k (r := r)
  have h : ContDiff ℝ r fun z ↦ ‖affineVector k z‖⁻¹ • affineVector k z :=
    ((hv.norm ℂ fun z ↦ affineVector_ne_zero k z).inv
      fun z ↦ norm_ne_zero_iff.2 (affineVector_ne_zero k z)).smul hv
  exact (h.contMDiff.codRestrict_sphere fun z ↦ coe_affineUnitVector_apply k z ▸
    (affineUnitVector k z).property).congr fun z ↦
      Subtype.ext (coe_affineUnitVector_apply k z)

/-! ### The Hopf projection -/

/-- *The Hopf projection is smooth*, of every order, from the unit sphere $`S^{2n+1}` to complex
projective space with the real structure of its homogeneous-ratio atlas. In the chart $`X_k \ne 0`
it reads $`w \mapsto (w_j / w_k)_{j \ne k}`. -/
theorem contMDiff_mk (r : ℕ∞ω) :
    ContMDiff (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) r (mk n) := by
  intro w
  obtain ⟨k, hk⟩ := exists_mem_affineOpen (mk n w)
  have hwk : (w : EuclideanSpace ℂ (Fin (n + 1))) k ≠ 0 := (mk_mem_affineOpen_iff k w).1 hk
  -- The homogeneous ratios are holomorphic, hence real smooth, where `w_k ≠ 0`.
  have hG : ContDiffAt ℂ r (fun v : EuclideanSpace ℂ (Fin (n + 1)) ↦
      fun j : Fin n ↦ v (k.succAbove j) / v k) (w : EuclideanSpace ℂ (Fin (n + 1))) :=
    contDiffAt_pi.2 fun j ↦ (contDiffAt_piLp_apply (𝕜 := ℂ) 2).div
      (contDiffAt_piLp_apply (𝕜 := ℂ) 2) hwk
  refine ((contMDiff_affineParam_real k r).contMDiffAt.comp w
    ((hG.restrict_scalars ℝ).comp_contMDiffAt contMDiff_coe_sphere.contMDiffAt))
    |>.congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_affineOpen k).preimage (continuous_mk n)).mem_nhds hk] with v hv
  rw [comp_apply, ← affineParam_ratio k hv]
  simp only [comp_apply, ratio_mk]

/-- *The derivative of the Hopf projection is onto* at every point of $`S^{2n+1}`. -/
theorem surjective_mfderiv_mk (w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    Surjective (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) w) := by
  obtain ⟨k, hk⟩ := exists_mem_affineOpen (mk n w)
  set z₀ := affineChart k (mk n w)
  have hw : mk n w = mk n (affineUnitVector k z₀) := by
    rw [← affineParam_def, ← affineChart_symm_apply,
      (affineChart k).left_inv (by rwa [affineChart_source])]
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff_exists_circle_smul n w (affineUnitVector k z₀)).1 hw
  -- A smooth section `z ↦ c • w(z) / ‖w(z)‖` of `mk n` over the chart `X_k ≠ 0`, passing
  -- through `w` at `z₀`, for a suitable unit complex number `c`. Its composite with `mk n` is
  -- the inverse of that chart.
  set s : (Fin n → ℂ) → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
    fun z ↦ c • affineUnitVector k z
  have hs : ContMDiff 𝓘(ℝ, Fin n → ℂ) (𝓡 (2 * n + 1)) 1 s :=
    (contMDiff_smul (I := 𝓡 1)).comp (contMDiff_const.prodMk (contMDiff_affineUnitVector k))
  have hsz : s z₀ = w := hc
  have hcomp : mk n ∘ s = (affineChart k).symm := by
    funext z
    rw [comp_apply, affineChart_symm_apply, affineParam_def]
    exact mk_circle_smul n c _
  -- The derivative of the inverse of a chart of the maximal atlas is invertible.
  have hchart := (isInvertible_mfderivWithin_extend_symm
    (affineChart_mem_maximalAtlas (I := 𝓘(ℝ, Fin n → ℂ)) (r := 1) k) (y := z₀)
    (by simp)).surjective
  simp only [OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm, comp_id,
    modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hchart
  have key : Surjective (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (mk n ∘ s) z₀) := by
    rwa [hcomp]
  rw [mfderiv_comp_of_eq ((contMDiff_mk 1 w).mdifferentiableAt one_ne_zero)
    ((hs z₀).mdifferentiableAt one_ne_zero) hsz, ContinuousLinearMap.coe_comp] at key
  have h := key.of_comp
  rwa [hsz] at h

/-- *The Hopf projection is a submersion*, of every order, from $`S^{2n+1}` onto complex projective
space with the real structure of its homogeneous-ratio atlas. -/
theorem isSubmersion_mk (r : ℕ∞ω) :
    Manifold.IsSubmersion (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) r (mk n) :=
  ((contMDiff_mk (n := n) ω).isSubmersionOfComplement_of_surjective_mfderiv le_top
    surjective_mfderiv_mk).isSubmersion.of_le le_top

/-! ### The vertical directions of the Hopf projection -/

/-- The circle orbit $`t \mapsto e^{it} x` through a point {lean}`x` of $`S^{2n+1}` has a velocity
at $`t = 0` which the inclusion carries to $`i x`. -/
private theorem mvfderiv_coe_mfderiv_circle_smul
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    mvfderiv (𝓡 (2 * n + 1))
        ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1))) x
        (mfderiv 𝓘(ℝ) (𝓡 (2 * n + 1)) (fun t : ℝ ↦ Circle.exp t • x) 0 (1 : ℝ)) =
      Complex.I • (x : EuclideanSpace ℂ (Fin (n + 1))) := by
  set γ : ℝ → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 := fun t ↦ Circle.exp t • x
  have hγ : ContMDiff 𝓘(ℝ) (𝓡 (2 * n + 1)) ∞ γ :=
    (contMDiff_smul (I := 𝓡 1)).comp (contMDiff_circleExp.prodMk contMDiff_const)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγd : MDifferentiableAt 𝓘(ℝ) (𝓡 (2 * n + 1)) γ 0 := (hγ 0).mdifferentiableAt (by simp)
  -- Read in `ℂⁿ⁺¹`, the orbit is `t ↦ e^{it} x`, of velocity `i x` at `0`.
  have hcomp : ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → _) ∘ γ =
      fun t : ℝ ↦ ((Circle.exp t : Circle) : ℂ) • (x : EuclideanSpace ℂ (Fin (n + 1))) :=
    funext fun t ↦ Circle.coe_smul_sphere _ x
  have h := mvfderiv_comp_apply_of_eq 0
    ((contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero) hγd hγ0 (1 : ℝ)
  have hd := ((hasDerivAt_coe_circleExp 0).smul_const
    (x : EuclideanSpace ℂ (Fin (n + 1)))).hasFDerivAt
  rw [← h, hcomp]
  -- The coercion `Circle → ℂ` blocks rewriting, so the derivative is read off by transitivity.
  refine ((mvfderiv_eq_fderiv_apply _ 0 (1 : ℝ)).trans
    (congrArg (fun L ↦ L (1 : ℝ)) hd.fderiv)).trans ?_
  simp

/-- *The vertical vectors of the Hopf projection.* At a point {lean}`x` of $`S^{2n+1}`, a tangent
vector is killed by the derivative of {name}`mk` exactly when the inclusion carries it to a real
multiple of $`i x`, the generator of the circle action: the kernel of the derivative is the tangent
line of the fibre through {lean}`x`. -/
theorem ker_mfderiv_mk (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x).ker =
      (ℝ ∙ (Complex.I • (x : EuclideanSpace ℂ (Fin (n + 1))))).comap
        (mvfderiv (𝓡 (2 * n + 1))
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
          x).toLinearMap := by
  set γ : ℝ → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 := fun t ↦ Circle.exp t • x
  have hax := mvfderiv_coe_mfderiv_circle_smul x
  set a : TangentSpace (𝓡 (2 * n + 1)) x := mfderiv 𝓘(ℝ) (𝓡 (2 * n + 1)) γ 0 (1 : ℝ)
  set D := mvfderiv (𝓡 (2 * n + 1))
    ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1))) x
  have hD : Injective D := injective_mvfderiv_subtypeVal_sphere x
  -- The pulled-back line is the line spanned by the velocity `a` of the orbit.
  have hline : (ℝ ∙ (Complex.I • (x : EuclideanSpace ℂ (Fin (n + 1))))).comap D.toLinearMap =
      ℝ ∙ a := by
    ext u
    simp only [Submodule.mem_comap, Submodule.mem_span_singleton, ContinuousLinearMap.coe_coe]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, hD ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩⟩
    · rw [map_smul, hax, ht]
    · rw [← ht, map_smul, hax]
  rw [hline]
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, map_zero, eq_comm, smul_eq_zero] at hax
    exact (ne_zero_of_mem_unit_sphere x) (hax.resolve_left Complex.I_ne_zero)
  -- The derivative of the orbit is `t ↦ t • a`, which is injective with range `ℝ ∙ a`.
  have hγ' (t : ℝ) : mfderiv 𝓘(ℝ) (𝓡 (2 * n + 1)) γ 0 t = t • a :=
    (congrArg (mfderiv 𝓘(ℝ) (𝓡 (2 * n + 1)) γ 0) (mul_one t).symm).trans
      ((mfderiv 𝓘(ℝ) (𝓡 (2 * n + 1)) γ 0).map_smul t (1 : ℝ))
  -- `mk` is a submersion constant on the orbit, whose dimension is the difference of dimensions.
  have h := IsRegularPoint.range_mfderiv_eq_ker_mfderiv (K := 𝓘(ℝ)) (g := γ) (p := 0)
    (y := mk n x) (.of_forall fun t ↦ mk_circle_smul n _ x)
    (isRegularPoint_iff.2 (surjective_mfderiv_mk _))
    (fun (s t : ℝ) hst ↦ by
      rw [hγ', hγ'] at hst
      exact smul_left_injective ℝ ha0 hst)
    (by simp [Module.finrank_pi_fintype]; omega)
  have hγ0 : γ 0 = x := by simp [γ]
  rw [hγ0] at h
  rw [← h]
  ext u
  simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
  exact exists_congr fun t ↦ iff_of_eq (congrArg (· = u) (hγ' t))

/-! ### Comparison with the quotient manifold of the circle action -/

variable (n) in
/-- *The quotient smooth structure on $`CP^n` is the homogeneous-ratio structure.* The circle acts
smoothly, freely and properly on $`S^{2n+1}`, so its orbit space carries the smooth structure of the
quotient manifold theorem ({name}`ProperSMul.orbitRelQuotientChartedSpace`). The identity on orbits
is a $`C^m` diffeomorphism from it onto complex projective space with the real structure of its
homogeneous-ratio atlas, sending the orbit of $`x` to {forward_lean}`mk n x`. -/
def orbitRelQuotientDiffeomorph {m : ℕ∞ω} (hm : m ≤ ∞) :
    letI := ProperSMul.orbitRelQuotientChartedSpace (𝓡 1) Circle (𝓡 (2 * n + 1))
      (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    MulAction.orbitRel.Quotient Circle (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) ≃ₘ^m⟮
      𝓘(ℝ, ProperSMul.QuotientModelSpace (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin (2 * n + 1)))), 𝓘(ℝ, Fin n → ℂ)⟯ ComplexProjectiveSpace n :=
  ProperSMul.diffeomorphOfOrbitSubmersion (𝓡 1) hm (mk n) (isSubmersion_mk m) (mk_surjective n)
    (mk_eq_mk_iff_exists_circle_smul n)

/-- {name}`orbitRelQuotientDiffeomorph` sends the orbit of {lean}`x` to the point {lean}`mk n x`. -/
@[simp]
theorem orbitRelQuotientDiffeomorph_mk {m : ℕ∞ω} (hm : m ≤ ∞)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    letI := ProperSMul.orbitRelQuotientChartedSpace (𝓡 1) Circle (𝓡 (2 * n + 1))
      (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    orbitRelQuotientDiffeomorph n hm (Quotient.mk _ x) = mk n x :=
  ProperSMul.diffeomorphOfOrbitSubmersion_mk (𝓡 1) hm _ _ _ _ x

/-- The inverse of {name}`orbitRelQuotientDiffeomorph` sends {lean}`mk n x` to the orbit of
{lean}`x`. -/
@[simp]
theorem orbitRelQuotientDiffeomorph_symm_mk {m : ℕ∞ω} (hm : m ≤ ∞)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    letI := ProperSMul.orbitRelQuotientChartedSpace (𝓡 1) Circle (𝓡 (2 * n + 1))
      (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (orbitRelQuotientDiffeomorph n hm).symm (mk n x) = Quotient.mk _ x :=
  ProperSMul.diffeomorphOfOrbitSubmersion_symm_apply (𝓡 1) hm _ _ _ _ x

end TauCeti.ComplexProjectiveSpace
