/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Gluing.PartialDiffeomorph
public import TauCeti.Geometry.Manifold.Instances.OnePoint.AreaDisc
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Gluing
public import TauCeti.Geometry.Symplectic.Manifold.Opens
public import TauCeti.Geometry.Symplectic.Manifold.Prod
public import TauCeti.Geometry.Symplectic.Manifold.Rescale
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Topology.ContinuousOn.ClosedGraph
import scripts.DocRoles

set_option doc.verso true

/-!
# Capping a standard end of a four-manifold by $`S^2 \times S^2`

Let $`X` be a manifold modelled on $`\mathbb{C} \times \mathbb{C} = \mathbb{R}^4` which is standard
at infinity: a partial diffeomorphism $`\varphi : \mathbb{C} \times \mathbb{C} \rightharpoonup X`
has image a neighbourhood of infinity of $`X`, and $`\varphi` and its inverse send infinity to
infinity ({forward}`TauCeti.IsStandardEnd`). Precisely, the part of $`X` outside the image of
$`\varphi` is compact, and $`\varphi` and its inverse both send points near infinity to points near
infinity. The last two conditions are not implied by the first: the inverse stereographic chart
$`\mathbb{C} \times \mathbb{C} \to S^4` satisfies it but sends infinity to the north pole, and so
does a radial diffeomorphism of $`\mathbb{C} \times \mathbb{C}` minus a closed ball onto itself
exchanging the sphere with infinity. None of the conditions asks $`\varphi` to be defined near
infinity of $`\mathbb{C} \times \mathbb{C}`; the constructions below assume this separately.

This file compactifies $`X` by cutting off its end and capping it with $`S^2(a) \times S^2(a)`, the
product of two spheres of area $`a`, as in Gromov's recognition of the standard symplectic
$`\mathbb{R}^4`. The norm of $`\mathbb{C} \times \mathbb{C}` is the maximum of the norms of the
coordinates, so its balls are polydiscs. The *polydisc chart*
{forward_lean}`TauCeti.areaPolydiscChart a` of $`S^2(a) \times S^2(a)`, the product of two disc
charts {forward_lean}`OnePoint.areaDiscChart a`, maps
$`(S^2 \setminus \infty) \times (S^2 \setminus \infty)` onto the polydisc of radius
$`\sqrt{a / \pi}`. It pulls the standard form $`dx_1 \land dy_1 + dx_2 \land dy_2` back to the
product form $`a \cdot \omega_{FS} \oplus a \cdot \omega_{FS}`
({forward}`TauCeti.eval₂_prod_smul_fubiniStudyForm_eq_mfderiv_areaPolydiscChart`).

Choose radii $`r < R` with $`R > 0` such that $`\varphi` is defined at every point of norm greater
than $`r`, and an area $`a` with $`R < \sqrt{a / \pi}`, that is $`\pi R^2 < a`. The two pieces are
open:

* the *core* {forward}`TauCeti.IsStandardEnd.core`: the points of $`X` which are not of the form
  $`\varphi z` with $`\|z\| \ge R`. The image under $`\varphi` of $`\{\|z\| \ge R\}` is closed in
  $`X` ({forward}`TauCeti.IsStandardEnd.isClosed_image`), because $`\varphi` sends infinity to
  infinity;
* the *cap* {forward}`TauCeti.polydiscCap`: the points of $`S^2(a) \times S^2(a)` outside the closed
  polydisc of radius $`r`. It contains the two spheres $`\{\infty\} \times S^2` and
  $`S^2 \times \{\infty\}`.

They are glued along the annulus $`r < \|z\| < R`, identifying the point of the cap with polydisc
coordinate $`z` with the point $`\varphi z` of the core
({forward}`TauCeti.IsStandardEnd.capGlueMap`). The result is the *capped manifold*
{forward}`TauCeti.IsStandardEnd.CapCompactification`. It is a smooth manifold, by the gluing of
manifolds along a partial diffeomorphism. It is Hausdorff: the overlap is cut along the closed
polydisc of radius $`r` on the cap side and along the sphere of radius $`R` on the core side, so the
gluing map extends continuously to the cap points with $`\|z\| \le R`, and the extension sends the
sphere $`\|z\| = R` outside the core ({name}`TauCeti.isClosed_graphOn_of_continuousOn`). Gluing the
open pieces along their common open annulus without these cuts would not be Hausdorff. It is
compact, being covered by the part $`\|\varphi^{-1} x\| \le \rho` of the core and the part
$`\|z\| \ge \rho` of the cap, for any $`r < \rho < R`. The first is compact because the complement
of the end is compact and $`\varphi^{-1}` sends infinity to infinity, the second because it is
closed in $`S^2(a) \times S^2(a)`.

If $`\varphi` pulls a two-form $`\sigma` on $`X` back to the standard form, then on the overlap the
gluing map pulls the restriction of $`\sigma` to the core back to the restriction of the product
form to the cap ({forward}`TauCeti.IsStandardEnd.mpullback_capGlueMap_apply`). The two restrictions
therefore glue to a two-form {forward}`TauCeti.IsStandardEnd.capCompactificationForm` on the capped
manifold, symplectic when $`\sigma` is
({forward}`TauCeti.IsStandardEnd.isSymplectic_capCompactificationForm`). This is the closed
symplectic manifold $`X'` of the relative form of Gromov's theorem, whose two spheres at infinity
seed the rulings by holomorphic spheres.

## Main definitions

* {forward}`TauCeti.areaPolydiscChart`: the polydisc chart of $`S^2(a) \times S^2(a)`.
* {forward}`TauCeti.IsStandardEnd`: the image of $`\varphi` is a neighbourhood of infinity of $`X`,
  and $`\varphi` and its inverse send infinity to infinity.
* {forward}`TauCeti.IsStandardEnd.core`, {forward}`TauCeti.polydiscCap`: the two open pieces.
* {forward}`TauCeti.IsStandardEnd.capGlueMap`: the partial diffeomorphism along which they are
  glued.
* {forward}`TauCeti.IsStandardEnd.CapCompactification`: the capped manifold, a compact Hausdorff
  smooth manifold.
* {forward}`TauCeti.IsStandardEnd.capCompactificationForm`: the glued two-form.

## Main results

* {forward}`TauCeti.eval₂_prod_smul_fubiniStudyForm_eq_mfderiv_areaPolydiscChart`: the polydisc
  chart is symplectic.
* {forward}`TauCeti.prodMk_mem_polydiscCap_of_snd`,
  {forward}`TauCeti.prodMk_mem_polydiscCap_of_fst`: the leaves of $`S^2 \times S^2` near infinity
  lie in the cap.
* {forward}`TauCeti.IsStandardEnd.isClosed_image`: the part of the end beyond any radius is closed.
* {forward}`TauCeti.IsStandardEnd.mem_capGlueMap_source`,
  {forward}`TauCeti.IsStandardEnd.coe_capGlueMap_apply`: the overlap is the annulus, and the gluing
  map is $`\varphi` in polydisc coordinates.
* {forward}`TauCeti.IsStandardEnd.isClosed_graphOn_capGlueMap`: the gluing map has closed graph, so
  the capped manifold is Hausdorff.
* {forward}`TauCeti.IsStandardEnd.exists_isCompact_union_eq_univ`: the capped manifold is covered by
  two compact pieces, so it is compact.
* {forward}`TauCeti.IsStandardEnd.mpullback_capGlueMap_apply`: the gluing map is symplectic.
* {forward}`TauCeti.IsStandardEnd.isNondegenerate_capCompactificationForm`,
  {forward}`TauCeti.IsStandardEnd.isSymplectic_capCompactificationForm`: the glued form is
  nondegenerate, respectively symplectic, when the form of $`X` is.

## References

* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Inventiones Mathematicae 82
  (1985), 307–347 (the recognition of the standard symplectic $`\mathbb{R}^4`).
* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition, AMS
  Colloquium Publications 52, 2012, proof of Theorem 9.4.7.
-/

public section

noncomputable section

open Set Metric Filter Topology TopologicalSpace OpenPartialHomeomorph
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

/-! ### The polydisc chart of $`S^2(a) \times S^2(a)` -/

section Cap

variable (a : ℝ)

/-- *The polydisc chart of $`S^2(a) \times S^2(a)`*: the product of two copies of the disc chart
{lean}`OnePoint.areaDiscChart a` of the sphere of area {lean}`a`. For $`a > 0` it maps
$`(S^2 \setminus \infty) \times (S^2 \setminus \infty)` onto the polydisc
{forward_lean}`ball 0 √(a / π)` of $`\mathbb{C} \times \mathbb{C}`
({forward}`TauCeti.areaPolydiscChart_target`), whose norm is the maximum of the norms of the
coordinates, and it pulls the standard form $`dx_1 \land dy_1 + dx_2 \land dy_2` back to the product
form $`a \cdot \omega_{FS} \oplus a \cdot \omega_{FS}`
({forward}`TauCeti.eval₂_prod_smul_fubiniStudyForm_eq_mfderiv_areaPolydiscChart`). -/
def areaPolydiscChart :
    PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (OnePoint ℂ × OnePoint ℂ) (ℂ × ℂ) ∞ :=
  (OnePoint.areaDiscChart a).prod (OnePoint.areaDiscChart a)

variable {a}

/-- The polydisc chart is the disc chart on each factor. -/
@[simp]
theorem areaPolydiscChart_apply (y : OnePoint ℂ × OnePoint ℂ) :
    areaPolydiscChart a y = (OnePoint.areaDiscChart a y.1, OnePoint.areaDiscChart a y.2) :=
  PartialDiffeomorph.prod_apply _ _ y

/-- The inverse of the polydisc chart is the inverse of the disc chart on each factor. It is stated
for {lean}`(areaPolydiscChart a).toPartialEquiv.symm`, the form to which {tactic}`simp` rewrites
{lean}`(areaPolydiscChart a).symm` by {name}`PartialDiffeomorph.symm_toPartialEquiv`. -/
@[simp]
theorem areaPolydiscChart_toPartialEquiv_symm_apply (z : ℂ × ℂ) :
    (areaPolydiscChart a).toPartialEquiv.symm z =
      ((OnePoint.areaDiscChart a).symm z.1, (OnePoint.areaDiscChart a).symm z.2) := by
  rw [← PartialDiffeomorph.symm_toPartialEquiv, areaPolydiscChart, PartialDiffeomorph.prod_symm,
    PartialDiffeomorph.prod_apply]

/-- The source of the polydisc chart is the product of two spheres minus $`\infty`. -/
@[simp]
theorem areaPolydiscChart_source :
    (areaPolydiscChart a).source =
      ({OnePoint.infty}ᶜ : Set (OnePoint ℂ)) ×ˢ ({OnePoint.infty}ᶜ : Set (OnePoint ℂ)) := by
  rw [areaPolydiscChart, PartialDiffeomorph.prod_source, OnePoint.areaDiscChart_source]

/-- A point lies in the source of the polydisc chart exactly when both of its coordinates lie in
the source of the disc chart. -/
theorem mem_areaPolydiscChart_source_iff {y : OnePoint ℂ × OnePoint ℂ} :
    y ∈ (areaPolydiscChart a).source ↔
      y.1 ∈ (OnePoint.areaDiscChart a).source ∧ y.2 ∈ (OnePoint.areaDiscChart a).source := by
  rw [areaPolydiscChart, PartialDiffeomorph.prod_source, mem_prod]

/-- For $`a > 0`, the target of the polydisc chart is the polydisc of radius $`\sqrt{a / \pi}`. -/
theorem areaPolydiscChart_target (ha : 0 < a) :
    (areaPolydiscChart a).target = ball 0 √(a / Real.pi) := by
  rw [areaPolydiscChart, PartialDiffeomorph.prod_target, OnePoint.areaDiscChart_target ha,
    ball_prod_same, Prod.mk_zero_zero]

/-- For $`a > 0`, a point lies in the target of the polydisc chart exactly when its norm, the
maximum of the norms of its coordinates, is less than $`\sqrt{a / \pi}`. -/
theorem mem_areaPolydiscChart_target (ha : 0 < a) {z : ℂ × ℂ} :
    z ∈ (areaPolydiscChart a).target ↔ ‖z‖ < √(a / Real.pi) := by
  rw [areaPolydiscChart_target ha, mem_ball_zero_iff]

/-- *The polydisc chart is symplectic.* For $`a > 0`, at every point of its source the polydisc
chart pulls the standard form $`dx_1 \land dy_1 + dx_2 \land dy_2` of
$`\mathbb{C} \times \mathbb{C}` back to the product form
$`a \cdot \omega_{FS} \oplus a \cdot \omega_{FS}` of $`S^2(a) \times S^2(a)`. -/
theorem eval₂_prod_smul_fubiniStudyForm_eq_mfderiv_areaPolydiscChart (ha : 0 < a)
    {y : OnePoint ℂ × OnePoint ℂ} (hy : y ∈ (areaPolydiscChart a).source)
    (v w : TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) y) :
    ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).eval₂ y v w =
      stdComplexSymplecticForm.prod stdComplexSymplecticForm
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (areaPolydiscChart a) y v)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (areaPolydiscChart a) y w) := by
  rw [areaPolydiscChart_source] at hy
  have hy₁ : y.1 ∈ (OnePoint.areaDiscChart a).source := by
    rw [OnePoint.areaDiscChart_source]
    exact hy.1
  have hy₂ : y.2 ∈ (OnePoint.areaDiscChart a).source := by
    rw [OnePoint.areaDiscChart_source]
    exact hy.2
  -- The chart is the product map of its two factors, so its derivative acts componentwise.
  have hmap : ⇑(areaPolydiscChart a) =
      Prod.map (OnePoint.areaDiscChart a) (OnePoint.areaDiscChart a) :=
    funext areaPolydiscChart_apply
  have hd₁ := (OnePoint.areaDiscChart a).mdifferentiableAt (by simp) hy₁
  have hd₂ := (OnePoint.areaDiscChart a).mdifferentiableAt (by simp) hy₂
  rw [hmap, mfderiv_prodMap hd₁ hd₂, SmoothTwoForm.eval₂_prod, Manifold.tangentSpaceProdEquiv_apply,
    Manifold.tangentSpaceProdEquiv_apply]
  -- The standard form of `ℂ × ℂ` is the sum of the standard forms of the two components.
  exact congrArg₂ (· + ·)
    (OnePoint.eval₂_smul_fubiniStudyForm_eq_mvfderiv_areaDiscChart ha y.1 hy₁ _ _)
    (OnePoint.eval₂_smul_fubiniStudyForm_eq_mvfderiv_areaDiscChart ha y.2 hy₂ _ _)

/-- The product form $`a \cdot \omega_{FS} \oplus a \cdot \omega_{FS}` on $`S^2(a) \times S^2(a)` is
symplectic for $`a \ne 0`.
-/
theorem isSymplectic_prod_smul_fubiniStudyForm (ha : a ≠ 0) :
    ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).IsSymplectic :=
  (OnePoint.isSymplectic_fubiniStudyForm.smul a ha).prod
    (OnePoint.isSymplectic_fubiniStudyForm.smul a ha)

/-- For $`\rho < \sqrt{a / \pi}`, the points of $`S^2(a) \times S^2(a)` with polydisc coordinate of
norm at most {lean}`ρ` form the image of the closed polydisc of radius {lean}`ρ` under the inverse
of the polydisc chart, a compact set. -/
private theorem isCompact_setOf_mem_source_and_norm_le {ρ : ℝ} (hρ : ρ < √(a / Real.pi)) :
    IsCompact {y | y ∈ (areaPolydiscChart a).source ∧ ‖areaPolydiscChart a y‖ ≤ ρ} := by
  have hsub : closedBall (0 : ℂ × ℂ) ρ ⊆ (areaPolydiscChart a).target := fun z hz ↦ by
    have hz' := (mem_closedBall_zero_iff.1 hz).trans_lt hρ
    exact (mem_areaPolydiscChart_target
      (Real.pos_of_lt_sqrt_div Real.pi_pos (norm_nonneg z) hz')).2 hz'
  have h := (areaPolydiscChart a).toPartialEquiv.symm_image_eq_source_inter_preimage hsub
  have hK : IsCompact ((areaPolydiscChart a).source ∩ areaPolydiscChart a ⁻¹' closedBall 0 ρ) := by
    rw [← h]
    exact (isCompact_closedBall 0 ρ).image_of_continuousOn
      ((areaPolydiscChart a).symm.contMDiffOn.continuousOn.mono hsub)
  convert hK using 1
  ext y
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_closedBall_zero_iff]

/-- The points of $`S^2(a) \times S^2(a)` outside the source of the polydisc chart or with polydisc
coordinate of norm at least {lean}`ρ` form a compact set: its complement is open. This set is
$`(U \times S^2) \cup (S^2 \times U)`, where $`U` is the set of points of the sphere outside the
source of the disc chart or with disc coordinate of norm at least {lean}`ρ`. -/
theorem isCompact_setOf_imp_le_norm_areaPolydiscChart (ρ : ℝ) :
    IsCompact {y | y ∈ (areaPolydiscChart a).source → ρ ≤ ‖areaPolydiscChart a y‖} := by
  have ho : IsOpen ((areaPolydiscChart a).source ∩
      areaPolydiscChart a ⁻¹' {z : ℂ × ℂ | ‖z‖ < ρ}) :=
    (areaPolydiscChart a).contMDiffOn.continuousOn.isOpen_inter_preimage
      (areaPolydiscChart a).open_source (isOpen_lt continuous_norm continuous_const)
  have heq : {y | y ∈ (areaPolydiscChart a).source → ρ ≤ ‖areaPolydiscChart a y‖} =
      ((areaPolydiscChart a).source ∩ areaPolydiscChart a ⁻¹' {z : ℂ × ℂ | ‖z‖ < ρ})ᶜ := by
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_preimage, not_and, not_lt]
  exact (heq ▸ ho.isClosed_compl).isCompact

/-- *The cap $`S^2(a) \times S^2(a)` minus the closed polydisc of radius {lean}`r`*: the points
outside the source of the polydisc chart, which form the two spheres $`\{\infty\} \times S^2` and
$`S^2 \times \{\infty\}`, together with the points whose polydisc coordinate has norm greater than
{lean}`r`. It is open when $`r < \sqrt{a / \pi}`, the closed polydisc of radius {lean}`r` then being
a compact subset of the target of the chart. -/
def polydiscCap {r : ℝ} (hr : r < √(a / Real.pi)) : Opens (OnePoint ℂ × OnePoint ℂ) where
  carrier := {y | y ∈ (areaPolydiscChart a).source → r < ‖areaPolydiscChart a y‖}
  is_open' := by
    convert (isCompact_setOf_mem_source_and_norm_le hr).isClosed.isOpen_compl using 1
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, not_and, not_le]

/-- A point lies in the cap exactly when it is outside the source of the polydisc chart or its
polydisc coordinate has norm greater than {lean}`r`. -/
@[simp]
theorem mem_polydiscCap {r : ℝ} (hr : r < √(a / Real.pi)) {y : OnePoint ℂ × OnePoint ℂ} :
    y ∈ polydiscCap hr ↔ (y ∈ (areaPolydiscChart a).source → r < ‖areaPolydiscChart a y‖) :=
  Iff.rfl

/-- The two spheres $`\{\infty\} \times S^2` and $`S^2 \times \{\infty\}` at infinity lie in the
cap. -/
theorem mem_polydiscCap_of_notMem_source {r : ℝ} (hr : r < √(a / Real.pi))
    {y : OnePoint ℂ × OnePoint ℂ} (hy : y ∉ (areaPolydiscChart a).source) :
    y ∈ polydiscCap hr :=
  fun h ↦ (hy h).elim

/-- The cap is nonempty: it contains the point $`(\infty, \infty)`. -/
instance {r : ℝ} (hr : r < √(a / Real.pi)) : Nonempty (polydiscCap hr) :=
  ⟨⟨(OnePoint.infty, OnePoint.infty), mem_polydiscCap_of_notMem_source hr fun h ↦ by
    rw [areaPolydiscChart_source] at h
    exact h.1 rfl⟩⟩

/-! ### Leaves of $`S^2(a) \times S^2(a)` in the cap -/

/-- Let {lean}`p` be an upward closed condition on norms. If {lean}`w` is outside the source of the
disc chart or its disc coordinate has norm satisfying {lean}`p`, then every point of the horizontal
leaf $`S^2 \times \{w\}` is outside the source of the polydisc chart or its polydisc coordinate has
norm satisfying {lean}`p`. -/
theorem prodMk_imp_norm_areaPolydiscChart_of_snd {p : ℝ → Prop} (hp : Monotone p)
    {w : OnePoint ℂ}
    (hw : w ∈ (OnePoint.areaDiscChart a).source → p ‖OnePoint.areaDiscChart a w‖)
    (z : OnePoint ℂ) :
    (z, w) ∈ (areaPolydiscChart a).source → p ‖areaPolydiscChart a (z, w)‖ := fun h ↦
  hp (areaPolydiscChart_apply (z, w) ▸
    norm_snd_le (OnePoint.areaDiscChart a z, OnePoint.areaDiscChart a w))
    (hw (mem_areaPolydiscChart_source_iff.1 h).2)

/-- Let {lean}`p` be an upward closed condition on norms. If {lean}`w` is outside the source of the
disc chart or its disc coordinate has norm satisfying {lean}`p`, then every point of the vertical
leaf $`\{w\} \times S^2` is outside the source of the polydisc chart or its polydisc coordinate has
norm satisfying {lean}`p`. -/
theorem prodMk_imp_norm_areaPolydiscChart_of_fst {p : ℝ → Prop} (hp : Monotone p)
    {w : OnePoint ℂ}
    (hw : w ∈ (OnePoint.areaDiscChart a).source → p ‖OnePoint.areaDiscChart a w‖)
    (z : OnePoint ℂ) :
    (w, z) ∈ (areaPolydiscChart a).source → p ‖areaPolydiscChart a (w, z)‖ := fun h ↦
  hp (areaPolydiscChart_apply (w, z) ▸
    norm_fst_le (OnePoint.areaDiscChart a w, OnePoint.areaDiscChart a z))
    (hw (mem_areaPolydiscChart_source_iff.1 h).1)

variable {r : ℝ} (hr : r < √(a / Real.pi)) {w : OnePoint ℂ}
  (hw : w ∈ (OnePoint.areaDiscChart a).source → r < ‖OnePoint.areaDiscChart a w‖)

include hw in
/-- *The horizontal leaves near infinity lie in the cap*: if {lean}`w` is outside the closed disc of
radius {lean}`r` of the disc chart, the leaf $`S^2 \times \{w\}` lies in the cap. -/
theorem prodMk_mem_polydiscCap_of_snd (z : OnePoint ℂ) : (z, w) ∈ polydiscCap hr :=
  (mem_polydiscCap hr).2 <|
    prodMk_imp_norm_areaPolydiscChart_of_snd (fun _ _ h hs ↦ hs.trans_le h) hw z

include hw in
/-- *The vertical leaves near infinity lie in the cap*: if {lean}`w` is outside the closed disc of
radius {lean}`r` of the disc chart, the leaf $`\{w\} \times S^2` lies in the cap. -/
theorem prodMk_mem_polydiscCap_of_fst (z : OnePoint ℂ) : (w, z) ∈ polydiscCap hr :=
  (mem_polydiscCap hr).2 <|
    prodMk_imp_norm_areaPolydiscChart_of_fst (fun _ _ h hs ↦ hs.trans_le h) hw z

end Cap

/-! ### Standard ends -/

section StandardEnd

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (ModelProd ℂ ℂ) X]

/-- *{lean}`φ` is a standard end of {lean}`X`*: the part of {lean}`X` outside the target of
{lean}`φ` is compact, so the image of {lean}`φ` is a neighbourhood of infinity of {lean}`X`, and
{lean}`φ` and its inverse send points near infinity to points near infinity. The last two conditions
exclude the inverse stereographic chart $`\mathbb{C} \times \mathbb{C} \to S^4`, which sends
infinity to the north pole, and a radial diffeomorphism of $`\mathbb{C} \times \mathbb{C}` minus a
closed ball onto itself exchanging the sphere with infinity. The source of {lean}`φ` need not
contain a neighbourhood of infinity of $`\mathbb{C} \times \mathbb{C}`: the constructions on a
standard end assume separately that {lean}`φ` is defined at every point of norm greater than some
radius. -/
structure IsStandardEnd
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × ℂ) X ∞) :
    Prop where
  /-- The part of {lean}`X` outside the end is compact. -/
  isCompact_compl_target : IsCompact φ.targetᶜ
  /-- {lean}`φ` sends infinity to infinity. -/
  tendsto_cocompact : Tendsto φ (cocompact (ℂ × ℂ)) (cocompact X)
  /-- The inverse of {lean}`φ` sends infinity to infinity. -/
  tendsto_symm_cocompact : Tendsto φ.symm (cocompact X) (cocompact (ℂ × ℂ))

/-- The identity of $`\mathbb{C} \times \mathbb{C}` is a standard end. -/
theorem isStandardEnd_refl :
    IsStandardEnd (Diffeomorph.refl (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × ℂ) ∞).toPartialDiffeomorph where
  isCompact_compl_target := by simp
  tendsto_cocompact := by simpa [Diffeomorph.coe_toPartialDiffeomorph] using tendsto_id
  tendsto_symm_cocompact := by simpa [Diffeomorph.coe_toPartialDiffeomorph] using tendsto_id

variable {φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × ℂ) X ∞}

namespace IsStandardEnd

/-- *The part of a standard end beyond a radius is closed.* If {lean}`φ` is defined at every point
of norm at least {lean}`R`, the image under {lean}`φ` of $`\{\|z\| \ge R\}` is closed in {lean}`X`:
since {lean}`φ` sends infinity to infinity, near any point of {lean}`X` only a compact part of
$`\{\|z\| \ge R\}` is seen. -/
theorem isClosed_image [T2Space X] (hφ : IsStandardEnd φ) {R : ℝ}
    (hR : ∀ z : ℂ × ℂ, R ≤ ‖z‖ → z ∈ φ.source) : IsClosed (φ '' {z | R ≤ ‖z‖}) := by
  have : LocallyCompactSpace (ModelProd ℂ ℂ) := inferInstanceAs (LocallyCompactSpace (ℂ × ℂ))
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (ModelProd ℂ ℂ) X
  -- Restricted to the closed set `{‖z‖ ≥ R}`, `φ` is continuous and sends infinity to infinity, so
  -- it is a proper map, and its range is closed.
  have hA : IsClosed {z : ℂ × ℂ | R ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have hP : IsProperMap ({z : ℂ × ℂ | R ≤ ‖z‖}.domRestrict φ) :=
    isProperMap_iff_tendsto_cocompact.2
      ⟨(φ.contMDiffOn.continuousOn.mono (t := {z | R ≤ ‖z‖}) hR).domRestrict,
        hφ.tendsto_cocompact.comp hA.isClosedEmbedding_subtypeVal.tendsto_cocompact⟩
  simpa only [range_domRestrict] using hP.isClosed_range

/-- *The core of {lean}`X` below radius {lean}`R`*: the points of {lean}`X` which are not of the
form $`\varphi z` with $`\|z\| \ge R`, that is, the points outside the end together with the points
of the end whose coordinate has norm less than {lean}`R`. It is open when {lean}`φ` is defined at
every point of norm at least {lean}`R` ({name}`TauCeti.IsStandardEnd.isClosed_image`). -/
def core [T2Space X] (hφ : IsStandardEnd φ) {R : ℝ}
    (hR : ∀ z : ℂ × ℂ, R ≤ ‖z‖ → z ∈ φ.source) : Opens X where
  carrier := {x | x ∈ φ.target → ‖φ.symm x‖ < R}
  is_open' := by
    convert (hφ.isClosed_image hR).isOpen_compl using 1
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_image, not_exists, not_and]
    refine ⟨fun h z hz hzx ↦ ?_, fun h hx ↦ lt_of_not_ge fun hle ↦
      h _ hle (φ.right_inv hx)⟩
    subst hzx
    have hinv : φ.symm (φ z) = z := φ.left_inv (hR z hz)
    have := h (φ.map_source (hR z hz))
    rw [hinv] at this
    exact (lt_irrefl _ (this.trans_le hz)).elim

variable [T2Space X] (hφ : IsStandardEnd φ)

/-- A point lies in the core exactly when it is outside the end or its coordinate has norm less
than {lean}`R`. -/
@[simp]
theorem mem_core {R : ℝ} {hR : ∀ z : ℂ × ℂ, R ≤ ‖z‖ → z ∈ φ.source} {x : X} :
    x ∈ hφ.core hR ↔ (x ∈ φ.target → ‖φ.symm x‖ < R) :=
  Iff.rfl

/-- A point {lean}`φ z` of the end lies in the core exactly when $`\|z\| < R`. -/
theorem apply_mem_core_iff {R : ℝ} {hR : ∀ z : ℂ × ℂ, R ≤ ‖z‖ → z ∈ φ.source} {z : ℂ × ℂ}
    (hz : z ∈ φ.source) : φ z ∈ hφ.core hR ↔ ‖z‖ < R := by
  have hinv : φ.symm (φ z) = z := φ.left_inv hz
  rw [mem_core, hinv]
  exact ⟨fun h ↦ h (φ.map_source hz), fun h _ ↦ h⟩

omit [T2Space X] in
include hφ in
/-- The points of {lean}`X` outside the end or with coordinate of norm at most {lean}`ρ` form a
compact set: it is closed, and lies in the compact complement of the end together with a compact set
outside which $`\varphi^{-1}` has norm greater than {lean}`ρ`. -/
private theorem isCompact_setOf_imp_norm_symm_le (ρ : ℝ) :
    IsCompact {x | x ∈ φ.target → ‖φ.symm x‖ ≤ ρ} := by
  have ho : IsOpen (φ.target ∩ φ.symm ⁻¹' {z : ℂ × ℂ | ρ < ‖z‖}) :=
    φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage φ.open_target
      (isOpen_lt continuous_const continuous_norm)
  have heq : {x | x ∈ φ.target → ‖φ.symm x‖ ≤ ρ} =
      (φ.target ∩ φ.symm ⁻¹' {z : ℂ × ℂ | ρ < ‖z‖})ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_preimage, not_and, not_lt]
  obtain ⟨L, hL, hLs⟩ := mem_cocompact.1 (hφ.tendsto_symm_cocompact
    (isCompact_closedBall (0 : ℂ × ℂ) ρ).compl_mem_cocompact)
  refine (hφ.isCompact_compl_target.union hL).of_isClosed_subset
    (heq ▸ ho.isClosed_compl) fun x hx ↦ ?_
  by_cases hxt : x ∈ φ.target
  · exact Or.inr (by_contra fun h ↦ hLs h (mem_closedBall_zero_iff.2 (hx hxt)))
  · exact Or.inl hxt

/-! ### The gluing map -/

variable {r R a : ℝ} (hr : ∀ z : ℂ × ℂ, r < ‖z‖ → z ∈ φ.source) (hR₀ : 0 < R) (hrR : r < R)
  (hRa : R < √(a / Real.pi))

include hR₀ in
private theorem nonempty_core :
    Nonempty (hφ.core fun z hz ↦ hr z (hrR.trans_le hz)) := by
  -- The point `φ (s, 0)`, with `max r 0 < s < R`.
  obtain ⟨s, hrs, hsR⟩ := exists_between (max_lt hrR hR₀)
  have hs₀ : 0 ≤ s := (le_max_right r 0).trans hrs.le
  have hs : ‖((s : ℂ), (0 : ℂ))‖ = s := by simp [Prod.norm_def, abs_of_nonneg hs₀, hs₀]
  have hsrc : ((s : ℂ), (0 : ℂ)) ∈ φ.source :=
    hr _ (by rw [hs]; exact (le_max_left r 0).trans_lt hrs)
  exact ⟨⟨φ (s, 0), (hφ.apply_mem_core_iff hsrc).2 (by rwa [hs])⟩⟩

include hR₀ in
/-- *The gluing map* from the cap of $`S^2(a) \times S^2(a)` outside the closed polydisc of radius
{lean}`r` to the core of {lean}`X` below radius {lean}`R`: the point of the cap with polydisc
coordinate $`z` goes to $`\varphi z`. It is defined on the annulus $`r < \|z\| < R`
({forward}`TauCeti.IsStandardEnd.mem_capGlueMap_source`). -/
def capGlueMap :
    PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (polydiscCap (hrR.trans hRa)) (hφ.core fun z hz ↦ hr z (hrR.trans_le hz)) ∞ :=
  ((PartialDiffeomorph.subtypeVal _ ∞ _ inferInstance).trans
    ((areaPolydiscChart a).trans φ)).trans
      (PartialDiffeomorph.subtypeVal _ ∞ _ (nonempty_core hφ hr hR₀ hrR)).symm

/-- *The overlap is the annulus $`r < \|z\| < R`.* A point of the cap lies in the source of the
gluing map exactly when it lies in the source of the polydisc chart and its polydisc coordinate has
norm less than {lean}`R`; its norm is then greater than {lean}`r`, the point being in the cap. -/
@[simp]
theorem mem_capGlueMap_source {y : polydiscCap (hrR.trans hRa)} :
    y ∈ (hφ.capGlueMap hr hR₀ hrR hRa).source ↔
      (y : OnePoint ℂ × OnePoint ℂ) ∈ (areaPolydiscChart a).source ∧
        ‖areaPolydiscChart a y‖ < R := by
  simp only [capGlueMap, PartialDiffeomorph.trans_source, PartialDiffeomorph.coe_trans,
    PartialDiffeomorph.coe_subtypeVal, PartialDiffeomorph.subtypeVal_source,
    PartialDiffeomorph.symm_toPartialEquiv, PartialEquiv.symm_source,
    PartialDiffeomorph.subtypeVal_target, Function.comp_apply, mem_inter_iff, mem_preimage,
    mem_univ, true_and, SetLike.mem_coe]
  refine ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨h₁, (hφ.apply_mem_core_iff h₂).1 h₃⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have h₂' : areaPolydiscChart a y ∈ φ.source := hr _ (y.property h₁)
  exact ⟨⟨h₁, h₂'⟩, (hφ.apply_mem_core_iff h₂').2 h₂⟩

/-- The gluing map sends the point with polydisc coordinate $`z` to $`\varphi z`. -/
theorem coe_capGlueMap_apply {y : polydiscCap (hrR.trans hRa)}
    (hy : y ∈ (hφ.capGlueMap hr hR₀ hrR hRa).source) :
    (hφ.capGlueMap hr hR₀ hrR hRa y : X) = φ (areaPolydiscChart a y) := by
  obtain ⟨h₁, h₂⟩ := (hφ.mem_capGlueMap_source hr hR₀ hrR hRa).1 hy
  have hmem : φ (areaPolydiscChart a y) ∈ hφ.core fun z hz ↦ hr z (hrR.trans_le hz) :=
    (hφ.apply_mem_core_iff (hr _ (y.property h₁))).2 h₂
  simp only [capGlueMap, PartialDiffeomorph.coe_trans, Function.comp_apply,
    PartialDiffeomorph.coe_subtypeVal, PartialDiffeomorph.symm_toPartialEquiv]
  rw [PartialDiffeomorph.subtypeVal_symm_apply _ _ hmem]

/-- *The gluing map has closed graph.* It extends continuously to the points of the cap with
polydisc coordinate of norm at most {lean}`R`, by $`z \mapsto \varphi z`, and the points of norm
exactly {lean}`R` go outside the core. Hence the capped manifold is Hausdorff. -/
theorem isClosed_graphOn_capGlueMap :
    IsClosed ((hφ.capGlueMap hr hR₀ hrR hRa).source.graphOn (hφ.capGlueMap hr hR₀ hrR hRa)) := by
  set F : Set (polydiscCap (hrR.trans hRa)) :=
    Subtype.val ⁻¹' {y | y ∈ (areaPolydiscChart a).source ∧ ‖areaPolydiscChart a y‖ ≤ R}
  have hF : IsClosed F :=
    (isCompact_setOf_mem_source_and_norm_le hRa).isClosed.preimage continuous_subtypeVal
  refine isClosed_graphOn_of_continuousOn (j := Subtype.val) continuous_subtypeVal
    Subtype.val_injective (c := fun y ↦ φ (areaPolydiscChart a y)) hF ?_ ?_ ?_ ?_
  · -- On `F` the extension is a composite of `φ`, the polydisc chart and the inclusion.
    refine φ.contMDiffOn.continuousOn.comp ((areaPolydiscChart a).contMDiffOn.continuousOn.comp
      continuous_subtypeVal.continuousOn fun y hy ↦ hy.1) fun y hy ↦ hr _ (y.property hy.1)
  · intro y hy
    obtain ⟨h₁, h₂⟩ := (hφ.mem_capGlueMap_source hr hR₀ hrR hRa).1 hy
    exact ⟨h₁, h₂.le⟩
  · intro y hy
    exact (hφ.coe_capGlueMap_apply hr hR₀ hrR hRa hy).symm
  · rintro y ⟨⟨h₁, h₂⟩, hy⟩
    rw [Subtype.range_coe]
    -- The polydisc coordinate has norm exactly `R`, so `φ` of it is outside the core.
    have hR : ‖areaPolydiscChart a y‖ = R :=
      le_antisymm h₂ (not_lt.1 fun h ↦ hy ((hφ.mem_capGlueMap_source hr hR₀ hrR hRa).2 ⟨h₁, h⟩))
    rw [SetLike.mem_coe, hφ.apply_mem_core_iff (hr _ (y.property h₁)), hR]
    exact lt_irrefl R

/-- *The derivative of the gluing map* at a point of the overlap with polydisc coordinate $`z` is
the derivative of {lean}`φ` at $`z` after the derivative of the polydisc chart: near the point, the
gluing map is {lean}`φ` after the polydisc chart. -/
theorem mfderiv_capGlueMap_apply {y : polydiscCap (hrR.trans hRa)}
    (hy : y ∈ (hφ.capGlueMap hr hR₀ hrR hRa).source)
    (v : TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) y) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (hφ.capGlueMap hr hR₀ hrR hRa) y v =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ (areaPolydiscChart a y)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (areaPolydiscChart a) y v) := by
  obtain ⟨h₁, -⟩ := (hφ.mem_capGlueMap_source hr hR₀ hrR hRa).1 hy
  have hκ := (areaPolydiscChart a).mdifferentiableAt (by simp) h₁
  have hφd := φ.mdifferentiableAt (by simp) (hr _ (y.property h₁))
  have hA : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      ((φ ∘ areaPolydiscChart a) ∘ Subtype.val) y :=
    (hφd.comp _ hκ).comp _ (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
  -- On the open source of the gluing map, it is `φ` after the polydisc chart.
  have hev : Subtype.val ∘ hφ.capGlueMap hr hR₀ hrR hRa =ᶠ[𝓝 y]
      (φ ∘ areaPolydiscChart a) ∘ Subtype.val :=
    Filter.eventuallyEq_of_mem ((hφ.capGlueMap hr hR₀ hrR hRa).open_source.mem_nhds hy)
      fun y' hy' ↦ hφ.coe_capGlueMap_apply hr hR₀ hrR hRa hy'
  rw [← Manifold.mfderiv_subtype_val_comp_apply,
    (hA.hasMFDerivAt.congr_of_eventuallyEq_abuse hev).mfderiv]
  refine (Manifold.mfderiv_comp_subtype_val_apply v).trans ?_
  rw [mfderiv_comp _ hφd hκ]
  -- `rw` cannot use this lemma: the tangent spaces of `ℂ × ℂ` and of the model space `ℂ × ℂ` are
  -- only definitionally equal.
  exact ContinuousLinearMap.comp_apply _ _ _

/-- *The gluing map is symplectic.* If {lean}`φ` pulls a two-form {lean}`σ` on {lean}`X` back to the
standard form of $`\mathbb{C} \times \mathbb{C}`, then on the overlap the gluing map pulls the
restriction of {lean}`σ` to the core back to the restriction of the product form
$`a \cdot \omega_{FS} \oplus a \cdot \omega_{FS}` to the cap, which the polydisc chart also pulls
back from the standard form.
-/
theorem mpullback_capGlueMap_apply [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ X]
    {σ : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) X}
    (hσ : ∀ z ∈ φ.source, ∀ v w : ℂ × ℂ,
      σ.eval₂ (φ z) (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ z v)
          (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ z w) =
        stdComplexSymplecticForm.prod stdComplexSymplecticForm v w)
    {y : polydiscCap (hrR.trans hRa)} (hy : y ∈ (hφ.capGlueMap hr hR₀ hrR hRa).source) :
    mpullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (hφ.capGlueMap hr hR₀ hrR hRa)
        (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ).val y =
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
        ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm))).val y := by
  obtain ⟨h₁, -⟩ := (hφ.mem_capGlueMap_source hr hR₀ hrR hRa).1 hy
  have ha : 0 < a := Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa
  ext v
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, mpullback_apply_pair, SmoothForm.coe_mpullback_subtype_val_apply,
    SmoothForm.coe_mpullback_subtype_val_apply]
  refine (SmoothBundleForm.eval₂_apply σ _ _ _).symm.trans
    (Eq.trans ?_ (SmoothBundleForm.eval₂_apply
      ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm))
      (y : OnePoint ℂ × OnePoint ℂ) (v 0) (v 1)))
  rw [hφ.mfderiv_capGlueMap_apply hr hR₀ hrR hRa hy,
    hφ.mfderiv_capGlueMap_apply hr hR₀ hrR hRa hy]
  refine Eq.trans ?_
    (eval₂_prod_smul_fubiniStudyForm_eq_mfderiv_areaPolydiscChart ha h₁ (v 0) (v 1)).symm
  rw [hφ.coe_capGlueMap_apply hr hR₀ hrR hRa hy]
  exact hσ _ (hr _ (y.property h₁)) _ _

end IsStandardEnd

end StandardEnd

/-! ### The capped manifold -/

section Compactification

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ModelProd ℂ ℂ) X] [T2Space X]
  {φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × ℂ) X ∞}
  (hφ : IsStandardEnd φ) {r R a : ℝ} (hr : ∀ z : ℂ × ℂ, r < ‖z‖ → z ∈ φ.source) (hR₀ : 0 < R)
  (hrR : r < R) (hRa : R < √(a / Real.pi))

namespace IsStandardEnd

/-- A point $`x = \varphi z` of the core with $`\|z\| > \rho`, for some $`\rho > r`, is identified
with the point of the cap with polydisc coordinate $`z`, whose norm is at least {lean}`ρ`. -/
private theorem exists_glueInr_eq_glueInl {ρ : ℝ} (hrρ : r < ρ)
    {x : hφ.core fun z hz ↦ hr z (hrR.trans_le hz)} (hxt : (x : X) ∈ φ.target)
    (hρz : ρ < ‖φ.symm x‖) :
    ∃ y : polydiscCap (hrR.trans hRa),
      ((y : OnePoint ℂ × OnePoint ℂ) ∈ (areaPolydiscChart a).source →
        ρ ≤ ‖areaPolydiscChart a y‖) ∧
      (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInr y =
        (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInl x := by
  have hzR : ‖φ.symm x‖ < R := x.property hxt
  have hzt : φ.symm x ∈ (areaPolydiscChart a).target :=
    (mem_areaPolydiscChart_target (Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa)).2
      (hzR.trans hRa)
  have hinv : areaPolydiscChart a ((areaPolydiscChart a).symm (φ.symm x)) = φ.symm x :=
    (areaPolydiscChart a).right_inv hzt
  let y : polydiscCap (hrR.trans hRa) :=
    ⟨(areaPolydiscChart a).symm (φ.symm x), fun _ ↦ by rw [hinv]; exact hrρ.trans hρz⟩
  have hys : y ∈ (hφ.capGlueMap hr hR₀ hrR hRa).source :=
    (hφ.mem_capGlueMap_source hr hR₀ hrR hRa).2
      ⟨(areaPolydiscChart a).map_target hzt, by rw [hinv]; exact hzR⟩
  refine ⟨y, fun _ ↦ by rw [hinv]; exact hρz.le, ?_⟩
  rw [← glueInl_apply_eq_glueInr (by rwa [PartialDiffeomorph.toOpenPartialHomeomorph_source])]
  congr 1
  refine Subtype.ext ?_
  rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
    hφ.coe_capGlueMap_apply hr hR₀ hrR hRa hys, hinv]
  exact φ.right_inv hxt

/-- A point of the cap with polydisc coordinate $`z`, $`\|z\| < \rho` for some $`\rho < R`, is
identified with the point $`\varphi z` of the core. -/
private theorem exists_glueInl_eq_glueInr {ρ : ℝ} (hρR : ρ < R)
    {y : polydiscCap (hrR.trans hRa)} (hys : (y : OnePoint ℂ × OnePoint ℂ) ∈
      (areaPolydiscChart a).source) (hρz : ‖areaPolydiscChart a y‖ < ρ) :
    ∃ x : hφ.core fun z hz ↦ hr z (hrR.trans_le hz),
      ((x : X) ∈ φ.target → ‖φ.symm x‖ ≤ ρ) ∧
      (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInl x =
        (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInr y := by
  have hy : y ∈ (hφ.capGlueMap hr hR₀ hrR hRa).source :=
    (hφ.mem_capGlueMap_source hr hR₀ hrR hRa).2 ⟨hys, hρz.trans hρR⟩
  refine ⟨hφ.capGlueMap hr hR₀ hrR hRa y, fun _ ↦ ?_,
    glueInl_apply_eq_glueInr (by rwa [PartialDiffeomorph.toOpenPartialHomeomorph_source])⟩
  have hinv : φ.symm (φ (areaPolydiscChart a y)) = areaPolydiscChart a y :=
    φ.left_inv (hr _ (y.property hys))
  rw [hφ.coe_capGlueMap_apply hr hR₀ hrR hRa hy, hinv]
  exact hρz.le

/-- *The capped manifold is covered by two compact pieces*: for $`r < \rho < R`, the points of the
core whose coordinate has norm at most $`\rho`, and the points of the cap whose polydisc coordinate
has norm at least $`\rho`. Every other point of the core is identified with a point of the cap whose
polydisc coordinate has norm in $`(\rho, R)`, and every other point of the cap with a point of the
core whose coordinate has norm in $`(r, \rho)`. -/
theorem exists_isCompact_union_eq_univ :
    ∃ (K : Set (hφ.core fun z hz ↦ hr z (hrR.trans_le hz)))
      (L : Set (polydiscCap (hrR.trans hRa))), IsCompact K ∧ IsCompact L ∧
      (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInl '' K ∪
        (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInr '' L = univ := by
  obtain ⟨ρ, hrρ, hρR⟩ := exists_between hrR
  set K' : Set X := {x | x ∈ φ.target → ‖φ.symm x‖ ≤ ρ}
  set L' : Set (OnePoint ℂ × OnePoint ℂ) :=
    {y | y ∈ (areaPolydiscChart a).source → ρ ≤ ‖areaPolydiscChart a y‖}
  refine ⟨Subtype.val ⁻¹' K', Subtype.val ⁻¹' L',
    Topology.IsInducing.subtypeVal.isCompact_preimage' (hφ.isCompact_setOf_imp_norm_symm_le ρ) ?_,
    Topology.IsInducing.subtypeVal.isCompact_preimage'
      (isCompact_setOf_imp_le_norm_areaPolydiscChart ρ) ?_,
    eq_univ_of_forall fun p ↦ ?_⟩
  · rw [Subtype.range_coe]
    exact fun x hx hxt ↦ (hx hxt).trans_lt hρR
  · rw [Subtype.range_coe]
    exact fun y hy hys ↦ hrρ.trans_le (hy hys)
  rcases exists_glueInl_eq_or_exists_glueInr_eq
    (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph p with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · by_cases hx : (x : X) ∈ K'
    · exact Or.inl ⟨x, hx, rfl⟩
    simp only [K', mem_ofPred_eq, not_imp, not_le] at hx
    obtain ⟨y, hy, hyx⟩ := hφ.exists_glueInr_eq_glueInl hr hR₀ hrR hRa hrρ hx.1 hx.2
    exact Or.inr ⟨y, hy, hyx⟩
  · by_cases hy : (y : OnePoint ℂ × OnePoint ℂ) ∈ L'
    · exact Or.inr ⟨y, hy, rfl⟩
    simp only [L', mem_ofPred_eq, not_imp, not_le] at hy
    obtain ⟨x, hx, hxy⟩ := hφ.exists_glueInl_eq_glueInr hr hR₀ hrR hRa hρR hy.1 hy.2
    exact Or.inl ⟨x, hx, hxy⟩

/-- *The capped manifold $`X'`*: the core of {lean}`X` below radius {lean}`R` and the cap of
$`S^2(a) \times S^2(a)` outside the closed polydisc of radius {lean}`r`, glued along the annulus
$`r < \|z\| < R` by identifying the point of the cap with polydisc coordinate $`z` with
$`\varphi z`. It is a compact Hausdorff smooth manifold modelled on $`\mathbb{C} \times \mathbb{C}`,
containing the core of {lean}`X` and the two spheres $`\{\infty\} \times S^2` and
$`S^2 \times \{\infty\}`. -/
abbrev CapCompactification : Type :=
  (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueData.toGlueData.glued

/-- The atlas of the capped manifold, glued from the atlases of the core and of the cap. -/
instance : ChartedSpace (ModelProd ℂ ℂ) (hφ.CapCompactification hr hR₀ hrR hRa) :=
  (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueData.chartedSpace (ModelProd ℂ ℂ)

/-- *The capped manifold is a smooth manifold*, glued from the core and the cap along the
partial diffeomorphism {name}`TauCeti.IsStandardEnd.capGlueMap`. -/
instance [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ X] :
    IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (hφ.CapCompactification hr hR₀ hrR hRa) :=
  (hφ.capGlueMap hr hR₀ hrR hRa).isManifold_glueData

/-- *The capped manifold is Hausdorff*, since the gluing map has closed graph
({name}`TauCeti.IsStandardEnd.isClosed_graphOn_capGlueMap`). -/
instance : T2Space (hφ.CapCompactification hr hR₀ hrR hRa) :=
  t2Space_glueData (hφ.isClosed_graphOn_capGlueMap hr hR₀ hrR hRa)

/-- *The capped manifold is compact*, being covered by two compact pieces
({name}`TauCeti.IsStandardEnd.exists_isCompact_union_eq_univ`). -/
instance : CompactSpace (hφ.CapCompactification hr hR₀ hrR hRa) := by
  obtain ⟨K, L, hK, hL, h⟩ := hφ.exists_isCompact_union_eq_univ hr hR₀ hrR hRa
  exact ⟨h ▸ (hK.image (glueInl _).continuous).union (hL.image (glueInr _).continuous)⟩

variable [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ X] {σ : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) X}
  (hσ : ∀ z ∈ φ.source, ∀ v w : ℂ × ℂ,
    σ.eval₂ (φ z) (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ z v)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ z w) =
      stdComplexSymplecticForm.prod stdComplexSymplecticForm v w)

/-- *The two-form of the capped manifold*: if {lean}`φ` pulls the two-form {lean}`σ` on {lean}`X`
back to the standard form of $`\mathbb{C} \times \mathbb{C}`, the restriction of {lean}`σ` to the
core and the restriction of the product form $`a \cdot \omega_{FS} \oplus a \cdot \omega_{FS}` to
the cap agree on the overlap ({name}`TauCeti.IsStandardEnd.mpullback_capGlueMap_apply`), and glue to
a smooth two-form on the capped manifold. -/
def capCompactificationForm :
    SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (hφ.CapCompactification hr hR₀ hrR hRa) :=
  (hφ.capGlueMap hr hR₀ hrR hRa).glueForm
    (hφ.capGlueMap hr hR₀ hrR hRa).isLocalDiffeomorph_glueInl
    (hφ.capGlueMap hr hR₀ hrR hRa).isLocalDiffeomorph_glueInr
    (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ)
    (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
      ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)))
    fun _ hy ↦ hφ.mpullback_capGlueMap_apply hr hR₀ hrR hRa hσ hy

/-- On the core of {lean}`X`, the two-form of the capped manifold is {lean}`σ`. -/
@[simp]
theorem mpullback_glueInl_capCompactificationForm :
    SmoothForm.mpullback (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInl
        (hφ.capGlueMap hr hR₀ hrR hRa).isLocalDiffeomorph_glueInl.contMDiff
        (hφ.capCompactificationForm hr hR₀ hrR hRa hσ) =
      SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ :=
  PartialDiffeomorph.mpullback_glueInl_glueForm

/-- On the cap, the two-form of the capped manifold is the product form
$`a \cdot \omega_{FS} \oplus a \cdot \omega_{FS}`. -/
@[simp]
theorem mpullback_glueInr_capCompactificationForm :
    SmoothForm.mpullback (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInr
        (hφ.capGlueMap hr hR₀ hrR hRa).isLocalDiffeomorph_glueInr.contMDiff
        (hφ.capCompactificationForm hr hR₀ hrR hRa hσ) =
      SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
        ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)) :=
  PartialDiffeomorph.mpullback_glueInr_glueForm

/-- The two-form of the capped manifold is nondegenerate when {lean}`σ` is, the product form of
$`S^2(a) \times S^2(a)` being nondegenerate. -/
theorem isNondegenerate_capCompactificationForm (hσn : σ.IsNondegenerate) :
    (hφ.capCompactificationForm hr hR₀ hrR hRa hσ).IsNondegenerate :=
  PartialDiffeomorph.isNondegenerate_glueForm_iff.2
    ⟨hσn.mpullback_subtype_val _,
      (isSymplectic_prod_smul_fubiniStudyForm (Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le
        hRa).ne').isNondegenerate.mpullback_subtype_val _⟩

/-- *The capped manifold is symplectic*: if {lean}`σ` is symplectic, so is the glued two-form, the
product form of $`S^2(a) \times S^2(a)` being symplectic. -/
theorem isSymplectic_capCompactificationForm (hσs : σ.IsSymplectic) :
    (hφ.capCompactificationForm hr hR₀ hrR hRa hσ).IsSymplectic :=
  PartialDiffeomorph.isSymplectic_glueForm_iff.2
    ⟨hσs.mpullback_subtype_val _,
      (isSymplectic_prod_smul_fubiniStudyForm
        (Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa).ne').mpullback_subtype_val _⟩

end IsStandardEnd

end Compactification

end TauCeti
