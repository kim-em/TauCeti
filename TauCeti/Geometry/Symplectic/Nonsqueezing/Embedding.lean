/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.AreaDisc
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Prod
public import TauCeti.Geometry.Symplectic.Manifold.Torus.Basic
public import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Symplectic.Manifold.Rescale
import scripts.DocRoles

set_option doc.verso true

/-!
# Embedding a bounded piece of the cylinder into $`S^2(a) \times T`

Gromov's proof of the nonsqueezing theorem embeds a bounded part of the cylinder
$`\{z \in \mathbb{C}^n \mid |z_0| < R\}` symplectically into the closed symplectic manifold
$`S^2(a) \times T^{2n-2}`, for $`a > \pi R^2`, and counts holomorphic spheres there. This file
constructs that embedding.

The target is the product of the sphere $`S^2(a)` = ({lean}`OnePoint ℂ`, $`a \cdot \omega_{FS}`) of
area $`a` with a torus $`T = \prod_{i : \iota \oplus \iota} \operatorname{AddCircle}(p(i))` carrying
its standard symplectic form $`\omega_T` ({name}`TauCeti.torusSymplecticForm`), with the product
form $`\operatorname{pr}_1^*(a \cdot \omega_{FS}) + \operatorname{pr}_2^* \omega_T`
({name}`TauCeti.SmoothTwoForm.prod`); it is closed for every $`a`
({forward}`TauCeti.isClosed_smul_fubiniStudyForm_prod_torusSymplecticForm`) and symplectic for
$`a \ne 0` ({forward}`TauCeti.isSymplectic_smul_fubiniStudyForm_prod_torusSymplecticForm`).

* {forward}`TauCeti.sphereTorusChart` of $`a`, $`p`, $`c` and hr is the product of the inverse of
  the disc chart {forward_lean}`OnePoint.areaDiscChart a`, which maps the open disc of radius
  $`\sqrt{a / \pi}` onto the sphere minus $`\infty`, with the torus chart
  {name}`TauCeti.complexPiTorusChart` of $`p`, $`c` and hr on the ball of radius $`r` about $`c` in
  $`\iota \to \mathbb{C}`. For $`a > 0` it is a partial diffeomorphism from
  $`\operatorname{ball}(0, \sqrt{a / \pi}) \times \operatorname{ball}(c, r)` into $`S^2(a) \times T`
  pulling the product form back to the standard form $`dx \land dy \oplus \omega_0` of
  $`\mathbb{C} \times (\iota \to \mathbb{C})` ({forward}`TauCeti.eval₂_mfderiv_sphereTorusChart`).
* {forward}`TauCeti.euclideanSphereTorusChart` of $`a`, $`p`, $`c` and hr reads the first chart on
  complex Euclidean space $`\mathbb{C}^{m+1}` =
  {forward_lean (ns := TauCeti)}`EuclideanSpace ℂ (Fin (m + 1))`, splitting off the first
  coordinate: $`x \mapsto (x 0, (x (i + 1))_i)`. For $`a > 0` it pulls the product form back to the
  standard symplectic form $`\operatorname{Im} \langle v, w \rangle` of $`\mathbb{C}^{m+1}`
  ({forward}`TauCeti.eval₂_mfderiv_euclideanSphereTorusChart`).

Every bounded set $`s \subseteq \mathbb{C}^{m+1}` whose first coordinates satisfy $`|x_0| < R`, with
$`\pi R^2 \le a`, lies in the source of {forward}`TauCeti.euclideanSphereTorusChart` with centre
$`c = 0` for one radius $`r` and all periods $`p i \ge 2 r`
({forward}`TauCeti.exists_forall_subset_euclideanSphereTorusChart_source`). In particular this
applies to the image of a compact ball under a continuous map into the cylinder of radius $`R`, and
composing a symplectic embedding of the ball into the cylinder with the chart gives a symplectic
embedding into $`S^2(a) \times T`.

## Main definitions

* {forward}`TauCeti.sphereTorusChart`: for $`a > 0`, the symplectic embedding of
  $`\operatorname{ball}(0, \sqrt{a / \pi}) \times \operatorname{ball}(c, r)` in
  $`\mathbb{C} \times (\iota \to \mathbb{C})` into $`S^2(a) \times T`.
* {forward}`TauCeti.euclideanSphereTorusChart`: the same embedding read on
  {forward_lean}`EuclideanSpace ℂ (Fin (m + 1))`.

## Main results

* {forward}`TauCeti.isClosed_smul_fubiniStudyForm_prod_torusSymplecticForm`: the product form on
  $`S^2(a) \times T` is closed for every $`a`.
* {forward}`TauCeti.isSymplectic_smul_fubiniStudyForm_prod_torusSymplecticForm`: $`S^2(a) \times T`
  is symplectic.
* {forward}`TauCeti.eval₂_mfderiv_sphereTorusChart`: for $`a > 0`, the first chart pulls the product
  form back to $`dx \land dy \oplus \omega_0`.
* {forward}`TauCeti.eval₂_mfderiv_euclideanSphereTorusChart`: for $`a > 0`, the second chart pulls
  the product form back to $`\operatorname{Im} \langle v, w \rangle`.
* {forward}`TauCeti.exists_forall_subset_euclideanSphereTorusChart_source`: bounded pieces of the
  cylinder lie in its source once the periods are large.

## References

* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Inventiones Mathematicae 82
  (1985), 307–347, §0.3.A (the nonsqueezing theorem, proved through $`S^2 \times T^{2n-2}`).
* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS, 2012,
  Section 9.3.
-/

public section

noncomputable section

open Set Metric
open scoped Manifold ContDiff InnerProductSpace TauCeti.ComplexManifold

namespace TauCeti

/-! ### The symplectic manifold $`S^2(a) \times T` -/

section Product

variable {ι : Type*} [Fintype ι] (a : ℝ) (p : ι ⊕ ι → ℝ) [∀ i, Fact (0 < p i)]

/-- The product form $`\operatorname{pr}_1^*(a \cdot \omega_{FS}) + \operatorname{pr}_2^* \omega_T`
on $`S^2(a) \times T` is closed, for every {lean}`a`: a two-form on the real surface
{lean}`OnePoint ℂ` is closed for degree reasons. -/
theorem isClosed_smul_fubiniStudyForm_prod_torusSymplecticForm :
    ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).IsClosed :=
  SmoothTwoForm.isClosed_prod
    (SmoothForm.isClosed_of_finrank_le (by simp [Complex.finrank_real_complex]) _)
    (isSymplectic_torusSymplecticForm p).isClosed

/-- *The product $`S^2(a) \times T` is symplectic.* For $`a \ne 0`, the product of the sphere of
area {lean}`a`, ({lean}`OnePoint ℂ`, $`a \cdot \omega_{FS}`), with the standard symplectic torus is
a symplectic manifold. -/
theorem isSymplectic_smul_fubiniStudyForm_prod_torusSymplecticForm (ha : a ≠ 0) :
    ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).IsSymplectic :=
  (OnePoint.isSymplectic_fubiniStudyForm.smul a ha).prod (isSymplectic_torusSymplecticForm p)

/-- *The symplectic embedding of a polydisc into $`S^2(a) \times T`.* The product of the inverse of
the disc chart of the sphere of area {lean}`a` with the torus chart on the ball of radius {lean}`r`
about {lean}`c`, when {lean}`2 * r` is at most every period. For $`a > 0` its source is
$`\operatorname{ball}(0, \sqrt{a / \pi}) \times \operatorname{ball}(c, r)`
({forward}`TauCeti.sphereTorusChart_source`), and it pulls the product form
$`a \cdot \omega_{FS} \oplus \omega_T` back to the standard form $`dx \land dy \oplus \omega_0`
({forward}`TauCeti.eval₂_mfderiv_sphereTorusChart`). -/
def sphereTorusChart (c : ι → ℂ) {r : ℝ} (hr : ∀ i, 2 * r ≤ p i) :
    PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ι → ℂ))
      (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) (ℂ × (ι → ℂ))
      (OnePoint ℂ × ∀ i, AddCircle (p i)) ∞ :=
  (OnePoint.areaDiscChart a).symm.prod (complexPiTorusChart p c hr)

variable {a p} (c : ι → ℂ) {r : ℝ} (hr : ∀ i, 2 * r ≤ p i)

/-- The chart is the inverse of the disc chart on the first factor and the covering map of the
torus on the second. -/
@[simp]
theorem sphereTorusChart_apply (z : ℂ × (ι → ℂ)) :
    sphereTorusChart a p c hr z =
      ((OnePoint.areaDiscChart a).symm z.1, complexPiTorusCover p z.2) := by
  simp [sphereTorusChart]

/-- For $`a > 0`, the source of the chart is the polydisc
$`\operatorname{ball}(0, \sqrt{a / \pi}) \times \operatorname{ball}(c, r)`. -/
@[simp]
theorem sphereTorusChart_source (ha : 0 < a) :
    (sphereTorusChart a p c hr).source = ball 0 √(a / Real.pi) ×ˢ ball c r := by
  simp [sphereTorusChart, OnePoint.areaDiscChart_target ha]

/-- The target of the chart is the product of the sphere minus $`\infty` with the image of the ball
under the covering map of the torus. -/
@[simp]
theorem sphereTorusChart_target :
    (sphereTorusChart a p c hr).target =
      {(OnePoint.infty : OnePoint ℂ)}ᶜ ×ˢ (complexPiTorusCover p '' ball c r) := by
  simp [sphereTorusChart]

/-- *The chart is symplectic.* For $`a > 0`, at every point of its source the chart pulls the
product form $`a \cdot \omega_{FS} \oplus \omega_T` of $`S^2(a) \times T` back to the standard form
$`dx \land dy \oplus \omega_0` of $`\mathbb{C} \times (\iota \to \mathbb{C})`. -/
theorem eval₂_mfderiv_sphereTorusChart (ha : 0 < a) {z : ℂ × (ι → ℂ)}
    (hz : z ∈ (sphereTorusChart a p c hr).source) (v w : ℂ × (ι → ℂ)) :
    ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).eval₂
        (sphereTorusChart a p c hr z)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ι → ℂ))
          (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)))
          (sphereTorusChart a p c hr) z v)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ι → ℂ))
          (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)))
          (sphereTorusChart a p c hr) z w) =
      stdComplexSymplecticForm.prod (stdComplexPiSymplecticForm ι) v w := by
  rw [sphereTorusChart_source c hr ha] at hz
  have hz₁ : z.1 ∈ (OnePoint.areaDiscChart a).target := by
    rw [OnePoint.areaDiscChart_target ha]
    exact hz.1
  -- The chart is the product map of its two factors, so its derivative acts componentwise.
  have hmap : ⇑(sphereTorusChart a p c hr) =
      Prod.map (OnePoint.areaDiscChart a).symm (complexPiTorusCover p) :=
    funext (sphereTorusChart_apply c hr)
  have hd₁ := (OnePoint.areaDiscChart a).symm.mdifferentiableAt (by simp) hz₁
  have hd₂ := (contMDiff_complexPiTorusCover p (n := 1)).mdifferentiable one_ne_zero z.2
  rw [hmap, mfderiv_prodMap hd₁ hd₂, SmoothTwoForm.eval₂_prod, SymplecticForm.prod_apply]
  rw [Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply]
  -- The derivative of the product map acts on each component by the factor derivatives.
  exact congrArg₂ (· + ·)
    (OnePoint.eval₂_smul_fubiniStudyForm_mfderiv_areaDiscChart_symm ha
      ((OnePoint.mem_areaDiscChart_target ha).1 hz₁) v.1 w.1)
    (eval₂_torusSymplecticForm_mfderiv_complexPiTorusCover p z.2 v.2 w.2)

end Product

/-! ### The embedding on complex Euclidean space -/

section Euclidean

variable {m : ℕ}

variable (a : ℝ) (p : Fin m ⊕ Fin m → ℝ) [∀ i, Fact (0 < p i)]

/-- *The symplectic embedding of a piece of the cylinder into $`S^2(a) \times T`.* On complex
Euclidean space $`\mathbb{C}^{m+1}`, the map $`x \mapsto (\varphi^{-1} (x 0), \rho (x (i + 1))_i)`,
where $`\varphi` is the disc chart of the sphere of area {lean}`a` and $`\rho` =
{lean}`TauCeti.complexPiTorusCover p` the covering map of the torus, as a partial diffeomorphism.
For $`a > 0` it is defined where $`|x 0| < \sqrt{a / \pi}` and $`(x (i + 1))_i` lies in the ball of
radius {lean}`r` about {lean}`c` ({forward}`TauCeti.mem_euclideanSphereTorusChart_source`), and it
pulls the product form $`a \cdot \omega_{FS} \oplus \omega_T` back to the standard symplectic form
$`\operatorname{Im} \langle v, w \rangle`
({forward}`TauCeti.eval₂_mfderiv_euclideanSphereTorusChart`). It is the splitting
{name}`EuclideanSpace.consPiEquivL` of $`\mathbb{C}^{m+1}` into $`\mathbb{C} \times \mathbb{C}^m`
followed by {name}`TauCeti.sphereTorusChart`. -/
def euclideanSphereTorusChart (c : Fin m → ℂ) {r : ℝ} (hr : ∀ i, 2 * r ≤ p i) :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin (m + 1)))
      (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : Fin m ⊕ Fin m ↦ 𝓘(ℝ)))
      (EuclideanSpace ℂ (Fin (m + 1))) (OnePoint ℂ × ∀ i, AddCircle (p i)) ∞ :=
  (EuclideanSpace.consPiEquivL ℂ ℝ m).symm.toPartialDiffeomorphProd.trans
    (sphereTorusChart a p c hr)

variable {a p} (c : Fin m → ℂ) {r : ℝ} (hr : ∀ i, 2 * r ≤ p i)

/-- The chart sends {lean}`x` to $`(\varphi^{-1} (x 0), \rho (x (i + 1))_i)`, where $`\varphi` is
the disc chart of the sphere and $`\rho` the covering map of the torus. -/
@[simp]
theorem euclideanSphereTorusChart_apply (x : EuclideanSpace ℂ (Fin (m + 1))) :
    euclideanSphereTorusChart a p c hr x =
      ((OnePoint.areaDiscChart a).symm (x 0), complexPiTorusCover p fun i ↦ x i.succ) := by
  simp [euclideanSphereTorusChart]

/-- For $`a > 0`, a point {lean}`x` lies in the source of the chart exactly when
$`|x 0| < \sqrt{a / \pi}` and $`(x (i + 1))_i` lies in the ball of radius {lean}`r` about {lean}`c`.
-/
theorem mem_euclideanSphereTorusChart_source (ha : 0 < a) {x : EuclideanSpace ℂ (Fin (m + 1))} :
    x ∈ (euclideanSphereTorusChart a p c hr).source ↔
      ‖x 0‖ < √(a / Real.pi) ∧ (fun i ↦ x i.succ) ∈ ball c r := by
  simp [euclideanSphereTorusChart, sphereTorusChart_source c hr ha]

/-- The target of the chart is the product of the sphere minus $`\infty` with the image of the ball
under the covering map of the torus. -/
@[simp]
theorem euclideanSphereTorusChart_target :
    (euclideanSphereTorusChart a p c hr).target =
      {(OnePoint.infty : OnePoint ℂ)}ᶜ ×ˢ (complexPiTorusCover p '' ball c r) := by
  simp [euclideanSphereTorusChart]

/-- *The chart is symplectic.* For $`a > 0`, at every point of its source the chart pulls the
product form $`a \cdot \omega_{FS} \oplus \omega_T` of $`S^2(a) \times T` back to the standard
symplectic form $`\operatorname{Im} \langle v, w \rangle` of $`\mathbb{C}^{m+1}`. -/
theorem eval₂_mfderiv_euclideanSphereTorusChart (ha : 0 < a) {x : EuclideanSpace ℂ (Fin (m + 1))}
    (hx : x ∈ (euclideanSphereTorusChart a p c hr).source) (v w : EuclideanSpace ℂ (Fin (m + 1))) :
    ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).eval₂
        (euclideanSphereTorusChart a p c hr x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin (m + 1)))
          (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : Fin m ⊕ Fin m ↦ 𝓘(ℝ)))
          (euclideanSphereTorusChart a p c hr) x v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin (m + 1)))
          (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : Fin m ⊕ Fin m ↦ 𝓘(ℝ)))
          (euclideanSphereTorusChart a p c hr) x w) =
      (⟪v, w⟫_ℂ).im := by
  -- The splitting `ℂᵐ⁺¹ ≅ ℂ × ℂᵐ` underlying the chart.
  set L := (EuclideanSpace.consPiEquivL ℂ ℝ m).symm
  have hL (u : EuclideanSpace ℂ (Fin (m + 1))) : L u = (u 0, fun i ↦ u i.succ) :=
    EuclideanSpace.consPiEquivL_symm_apply u
  have hchart : euclideanSphereTorusChart a p c hr =
      L.toPartialDiffeomorphProd.trans (sphereTorusChart a p c hr) :=
    rfl
  have hLd := L.hasMFDerivAt_toPartialDiffeomorphProd (n := ∞) x
  rw [ContinuousLinearEquiv.coe_toPartialDiffeomorphProd] at hLd
  have hx' : L x ∈ (sphereTorusChart a p c hr).source := by
    rw [hchart, PartialDiffeomorph.trans_source,
      ContinuousLinearEquiv.coe_toPartialDiffeomorphProd] at hx
    exact hx.2
  -- The chain rule through the splitting.
  have hcomp (u : EuclideanSpace ℂ (Fin (m + 1))) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin (m + 1)))
          (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : Fin m ⊕ Fin m ↦ 𝓘(ℝ)))
          (euclideanSphereTorusChart a p c hr) x u =
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin m → ℂ))
          (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : Fin m ⊕ Fin m ↦ 𝓘(ℝ)))
          (sphereTorusChart a p c hr) (L x) (L u) := by
    rw [hchart, PartialDiffeomorph.coe_trans, ContinuousLinearEquiv.coe_toPartialDiffeomorphProd,
      mfderiv_comp x ((sphereTorusChart a p c hr).mdifferentiableAt (by simp) hx')
        hLd.mdifferentiableAt, hLd.mfderiv]
    -- `rw` cannot use this lemma: the tangent spaces of the intermediate manifold `ℂ × ℂᵐ` and the
    -- model space `ℂ × ℂᵐ` are only definitionally equal.
    exact ContinuousLinearMap.comp_apply _ _ _
  have hpt : euclideanSphereTorusChart a p c hr x = sphereTorusChart a p c hr (L x) := by
    rw [hchart, PartialDiffeomorph.coe_trans, ContinuousLinearEquiv.coe_toPartialDiffeomorphProd,
      Function.comp_apply]
  rw [hcomp, hcomp, hpt]
  refine (eval₂_mfderiv_sphereTorusChart c hr ha hx' _ _).trans ?_
  simp only [SymplecticForm.prod_apply, hL, stdComplexSymplecticForm_apply,
    stdComplexPiSymplecticForm_apply, PiLp.inner_apply, Fin.sum_univ_succ, Complex.add_im,
    Complex.im_sum]
  congr 1
  · simp [Complex.mul_im]
    ring
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.mul_im]; ring

/-- *Bounded pieces of the cylinder lie in the source for large periods.* If
$`s \subseteq \mathbb{C}^{m+1}` is bounded and $`|x(0)| < R` for every $`x \in s`, with
$`\pi R^2 \le a`, then there is a radius $`r` such that {lean}`s` lies in the source of
{name}`TauCeti.euclideanSphereTorusChart` with centre $`c = 0` for all periods $`p i \ge 2 r`. -/
theorem exists_forall_subset_euclideanSphereTorusChart_source
    {s : Set (EuclideanSpace ℂ (Fin (m + 1)))} (hs : Bornology.IsBounded s) {R : ℝ}
    (hR : Real.pi * R ^ 2 ≤ a) (hsR : ∀ x ∈ s, ‖x 0‖ < R) :
    ∃ r : ℝ, ∀ (p : Fin m ⊕ Fin m → ℝ) [∀ i, Fact (0 < p i)] (hr : ∀ i, 2 * r ≤ p i),
      s ⊆ (euclideanSphereTorusChart a p 0 hr).source := by
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  refine ⟨max C 0 + 1, fun p _ hr x hx ↦ ?_⟩
  have hR₀ : 0 < R := (norm_nonneg _).trans_lt (hsR x hx)
  have ha : 0 < a := (by positivity : 0 < Real.pi * R ^ 2).trans_le hR
  refine (mem_euclideanSphereTorusChart_source 0 hr ha).2 ⟨(hsR x hx).trans_le ?_, ?_⟩
  · exact Real.le_sqrt_of_sq_le ((le_div_iff₀' Real.pi_pos).2 hR)
  · rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
      fun i ↦ PiLp.norm_apply_le x i.succ) ?_
    linarith [hC x hx, le_max_left C 0]

end Euclidean

end TauCeti
