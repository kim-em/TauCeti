/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Glue
public import TauCeti.LowDimTopology.Bordered.Grading.Reverse
public import TauCeti.LowDimTopology.Heegaard.MaslovIndex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Maslov index and the grading of domains of a glued diagram

Let $`H_1` be a bordered Heegaard diagram with boundary the pointed matched circle $`Z`, $`H_2` one
with boundary $`-Z`, and $`H_1 \cup H_2` the closed diagram obtained by gluing them along their
boundaries ({name}`TauCeti.BorderedHeegaardRegionSystem.glue`). A domain $`D` of $`H_1 \cup H_2`
restricts to a domain $`D_1` of $`H_1` and a domain $`D_2` of $`H_2`
({name}`TauCeti.BorderedHeegaardRegionSystem.glueDomainEquiv`). This file shows that the
combinatorial Maslov index $`\mu(D) = e(D) + n_x(D) + n_y(D)` of the closed diagram is the sum of
the corresponding quantities of $`D_1` and $`D_2`, and that the gradings of the two pieces multiply
to $`\lambda^{-\mu(D)}`. This is the identity of gradings of domains behind the comparison of
gradings in the pairing theorem
$`\widehat{\operatorname{CF}}(H_1 \cup H_2) \simeq \operatorname{CFA}(H_1) \boxtimes \operatorname{CFD}(H_2)`
of Lipshitz, Ozsváth and Thurston, where the generator $`x_1 \times x_2` of
$`\widehat{\operatorname{CF}}(H_1 \cup H_2)` corresponds to the generator $`x_1 \otimes x_2` of the
box tensor product.

*Point measures.* The intersection points of $`H_1 \cup H_2` are those of $`H_1` and of $`H_2`, with
the same four corners, so the point measure of $`D` at a point of $`H_1` is that of $`D_1`
({forward}`TauCeti.BorderedHeegaardRegionSystem.glue_pointMeasure_inl`), and the point measure of a
glued generator splits as $`n_x(D) = n_{x_1}(D_1) + n_{x_2}(D_2)`
({forward}`TauCeti.BorderedHeegaardRegionSystem.glue_generatorPointMeasure`).

*Euler characteristics.* The Euler characteristics of the regions are not determined by the
incidence data and are an explicit argument of the Euler measure. A glued region is assembled from
regions of $`H_1` and of $`H_2`, joined along the arcs of the boundary circle beside which they lie:
the $`n` arcs between consecutive points of $`Z`, the two outer intervals of $`\partial\Sigma - z`
making up the arc through the basepoint. Joining two surfaces along an arc lowers the Euler
characteristic by one, so the Euler characteristic of a glued region is the sum of those of its
pieces minus the number of arcs along which they are joined
({forward}`TauCeti.BorderedHeegaardRegionSystem.glueEulerChar`).

*Euler measures.* In $`H_1` each end of an $`\alpha`-arc on the boundary is a corner of the regions
on either side, contributing $`m_{D_1}(i) / 2` at the boundary point $`i`, and likewise in $`H_2`.
In the glued diagram the $`\alpha`-arcs close up into smooth $`\alpha`-circles and these corners
disappear, while the Euler characteristics drop by the multiplicities along the gluing arcs. Both
corrections are the sum of the multiplicities of $`D` along the boundary circle, so they cancel and
the Euler measure is additive, $`e(D) = e(D_1) + e(D_2)`
({forward}`TauCeti.BorderedHeegaardRegionSystem.glue_eulerMeasure`). Consequently
$`\mu(D) = (e(D_1) + n_{x_1}(D_1) + n_{y_1}(D_1)) + (e(D_2) + n_{x_2}(D_2) + n_{y_2}(D_2))`
({forward}`TauCeti.BorderedHeegaardRegionSystem.glue_maslovIndex`).

*Gradings.* The type $`A` grading
$`g'(D_1) = (-e(D_1) - n_{x_1}(D_1) - n_{y_1}(D_1), \partial^\partial D_1)` of $`D_1` and the type
$`D` grading $`R(g'(D_2))` of $`D_2` lie in the grading group of $`Z`. Their boundaries cancel,
since $`D_1` and $`D_2` agree across the boundary circle and so have opposite border classes, and
the linking correction $`L(\partial^\partial D_1, -\partial^\partial D_1)` of their product
vanishes, since $`\partial^\partial D_1` has total sum zero. Hence
$`g'(D_1) R(g'(D_2)) = (-\mu(D), 0)`
({forward (full := TauCeti.BorderedHeegaardRegionSystem.domainGrading_mul_typeDDomainGrading_eq_mk_glue_maslovIndex)}`domainGrading_mul_typeDDomainGrading_eq_mk_glue_maslovIndex`,
in the namespace {name}`TauCeti.BorderedHeegaardRegionSystem`), which is $`\lambda^{-k}` when
$`\mu(D) = k`.

## Main definitions

* {forward}`TauCeti.BorderedHeegaardRegionSystem.glueEulerChar`: the Euler characteristics of the
  regions of the glued diagram, given those of the regions of the two pieces.

## Main results

* {forward}`TauCeti.BorderedHeegaardRegionSystem.glue_generatorPointMeasure`: the point measure of a
  glued generator is the sum of the point measures of the two generators cut out of it.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.glue_eulerMeasure`: the Euler measure is additive
  under gluing.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.glue_maslovIndex`: the Maslov index of a glued
  domain.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.domainGrading_mul_typeDDomainGrading_eq_mk_glue_maslovIndex`
  and its form
  {forward (full := TauCeti.BorderedHeegaardRegionSystem.domainGrading_mul_typeDDomainGrading_eq_lambda_zpow)}`domainGrading_mul_typeDDomainGrading_eq_lambda_zpow`:
  the type $`A` grading of $`D_1` times the type $`D` grading of $`D_2` is $`\lambda^{-\mu(D)}`.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer. Math.
  Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 10
  (gradings, and the gradings in the pairing theorem).
* R. Lipshitz, _A cylindrical reformulation of Heegaard Floer homology_, Geom. Topol. *10*
  (2006), 955–1097, [arXiv:math/0502404](https://arxiv.org/abs/math/0502404), Section 4 (the Euler
  measure and the index formula).
-/

public section

open Finset

namespace TauCeti

namespace BorderedHeegaardRegionSystem

open BorderedHeegaardIntersectionSystem (glueLeft glueRight)

variable {g₁ g₂ n : ℕ} {Arc AlphaCircle₁ AlphaCircle₂ Point₁ Point₂ Region₁ Region₂ : Type*}
  {H₁ : BorderedHeegaardRegionSystem g₁ n Arc AlphaCircle₁ Point₁ Region₁}
  {H₂ : BorderedHeegaardRegionSystem g₂ n Arc AlphaCircle₂ Point₂ Region₂}
  [Fintype Point₁] [Fintype Point₂]
  {e : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc ≃ Fin (g₁ + g₂)} {hopp : IsOppositeBoundary H₁ H₂}
  {h₁ : H₁.IsPointCovered} {h₂ : H₂.IsPointCovered}

/-! ### Point measures -/

/-- At an intersection point of {lean}`H₁`, the point measure of a glued domain is that of its
restriction to {lean}`H₁`: the four corners at the point are the glued regions of the corners in
{lean}`H₁`. -/
theorem glue_pointMeasure_inl (D : GlueRegion H₁ H₂ → ℤ) (p : Point₁) :
    (glue H₁ H₂ e hopp h₁ h₂).pointMeasure D (.inl p) =
      H₁.pointMeasure (D ∘ glueRegionLeft H₁ H₂) p := by
  have hl := glueAlphaLeftNode_glueNodeLeft (H₁ := H₁) (H₂ := H₂) (.inl p)
  have hr := glueAlphaRightNode_glueNodeLeft (H₁ := H₁) (H₂ := H₂) (.inl p)
  rw [glueNodeLeft_inl] at hl hr
  simp [HeegaardRegionSystem.pointMeasure_apply, glueAlphaLeftNode_glueAlphaNext_symm hopp,
    glueAlphaRightNode_glueAlphaNext_symm hopp, glueAlphaNodeNext_symm_inl_inl, hl, hr]

/-- At an intersection point of {lean}`H₂`, the point measure of a glued domain is that of its
restriction to {lean}`H₂`. -/
theorem glue_pointMeasure_inr (D : GlueRegion H₁ H₂ → ℤ) (p : Point₂) :
    (glue H₁ H₂ e hopp h₁ h₂).pointMeasure D (.inr p) =
      H₂.pointMeasure (D ∘ glueRegionRight H₁ H₂) p := by
  have hl := glueAlphaLeftNode_glueNodeRight (H₁ := H₁) (H₂ := H₂) (.inl p)
  have hr := glueAlphaRightNode_glueNodeRight (H₁ := H₁) (H₂ := H₂) (.inl p)
  rw [glueNodeRight_inl] at hl hr
  simp [HeegaardRegionSystem.pointMeasure_apply, glueAlphaLeftNode_glueAlphaNext_symm hopp,
    glueAlphaRightNode_glueAlphaNext_symm hopp, glueAlphaNodeNext_symm_inl_inr, hl, hr]

/-- *The point measure of a glued generator.* The point measure of a domain of $`H_1 \cup H_2` at a
generator {lean}`x` is the sum of the point measures of its restrictions at the generators of
{lean}`H₁` and of {lean}`H₂` cut out of {lean}`x`. -/
theorem glue_generatorPointMeasure (x : (glue H₁ H₂ e hopp h₁ h₂).Generator)
    (D : GlueRegion H₁ H₂ → ℤ) :
    (glue H₁ H₂ e hopp h₁ h₂).generatorPointMeasure x D =
      H₁.generatorPointMeasure (glueLeft e x) (D ∘ glueRegionLeft H₁ H₂) +
        H₂.generatorPointMeasure (glueRight e x) (D ∘ glueRegionRight H₁ H₂) := by
  rw [HeegaardRegionSystem.generatorPointMeasure_eq_sum_generatorChain, Fintype.sum_sum_type,
    H₁.generatorPointMeasure_eq_sum_generatorChain, H₂.generatorPointMeasure_eq_sum_generatorChain]
  simp only [glue_generatorChain_inl, glue_generatorChain_inr, glue_pointMeasure_inl,
    glue_pointMeasure_inr]

/-! ### Euler characteristics and Euler measures -/

section EulerMeasure

variable (H₁ H₂) [Fintype Region₁] [Fintype Region₂]

omit [Fintype Point₁] [Fintype Point₂] in
/-- The Euler characteristics of the regions of the glued diagram $`H_1 \cup H_2`, for Euler
characteristics {lean}`χ₁` and {lean}`χ₂` of the regions of {lean}`H₁` and of {lean}`H₂`. A glued
region is assembled from the regions of {lean}`H₁` and of {lean}`H₂` it contains, joined along the
arcs of the boundary circle beside which they lie, and joining along an arc lowers the Euler
characteristic by one. The arcs are those beside the intervals $`i < n` of $`\partial\Sigma_1 - z`,
the interval $`0` standing for the arc through the basepoint, which also contains the interval
{lean}`n`. -/
noncomputable def glueEulerChar (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) (ρ : GlueRegion H₁ H₂) : ℤ :=
  ∑ r with glueRegionLeft H₁ H₂ r = ρ, χ₁ r + ∑ r with glueRegionRight H₁ H₂ r = ρ, χ₂ r -
    #{i : Fin n | glueRegionLeft H₁ H₂ (H₁.borderRegion i.castSucc) = ρ}

omit [Fintype Point₁] [Fintype Point₂] in
theorem glueEulerChar_apply (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) (ρ : GlueRegion H₁ H₂) :
    glueEulerChar H₁ H₂ χ₁ χ₂ ρ =
      ∑ r with glueRegionLeft H₁ H₂ r = ρ, χ₁ r + ∑ r with glueRegionRight H₁ H₂ r = ρ, χ₂ r -
        #{i : Fin n | glueRegionLeft H₁ H₂ (H₁.borderRegion i.castSucc) = ρ} :=
  (rfl)

omit [Fintype Point₁] [Fintype Point₂] in
/-- *The Euler characteristic term of a glued domain.* Pairing the Euler characteristics of the
glued regions with a glued domain gives the pairings of its two restrictions, minus its
multiplicities along the arcs of the gluing. -/
theorem sum_glueEulerChar_mul (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) (D : GlueRegion H₁ H₂ → ℤ) :
    ∑ ρ, (glueEulerChar H₁ H₂ χ₁ χ₂ ρ : ℚ) * D ρ =
      ∑ r, (χ₁ r : ℚ) * D (glueRegionLeft H₁ H₂ r) +
        ∑ r, (χ₂ r : ℚ) * D (glueRegionRight H₁ H₂ r) -
          ∑ i : Fin n, (D (glueRegionLeft H₁ H₂ (H₁.borderRegion i.castSucc)) : ℚ) := by
  -- The sums over the fibres of the two gluing maps, weighted by the values of `D` on the
  -- fibres, regroup into sums over the regions of `H₁` and of `H₂`.
  have hleft := sum_sum_filter_mul_eq_sum_mul_comp (s := univ) (t := univ)
    (g := glueRegionLeft H₁ H₂) (fun _ _ => mem_univ _) (fun r => (χ₁ r : ℚ)) fun ρ => (D ρ : ℚ)
  have hright := sum_sum_filter_mul_eq_sum_mul_comp (s := univ) (t := univ)
    (g := glueRegionRight H₁ H₂) (fun _ _ => mem_univ _) (fun r => (χ₂ r : ℚ)) fun ρ => (D ρ : ℚ)
  have hcount : ∑ ρ, (#{i : Fin n | glueRegionLeft H₁ H₂ (H₁.borderRegion i.castSucc) = ρ} : ℚ) *
      D ρ = ∑ i : Fin n, (D (glueRegionLeft H₁ H₂ (H₁.borderRegion i.castSucc)) : ℚ) := by
    simpa only [nsmul_eq_mul] using sum_card_filter_nsmul_eq_sum_comp (s := univ) (t := univ)
      (g := fun i : Fin n => glueRegionLeft H₁ H₂ (H₁.borderRegion i.castSucc))
      (fun _ _ => mem_univ _) fun ρ => (D ρ : ℚ)
  simp only [glueEulerChar_apply, Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_natCast,
    sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, hleft, hright, hcount]

omit [Fintype Point₁] [Fintype Point₂] [Fintype Region₁] [Fintype Region₂] in
/-- The multiplicities of a glued domain along the arcs of the gluing, read in {lean}`H₂`: the
interval $`i` of $`\partial\Sigma_1` is the interval $`n - i` of $`\partial\Sigma_2`, and the two
outer intervals of each diagram lie in the region of its basepoint. -/
private theorem sum_apply_glueRegionRight_borderRegion_castSucc (D : GlueRegion H₁ H₂ → ℤ) :
    ∑ i : Fin n, (D (glueRegionRight H₁ H₂ (H₂.borderRegion i.castSucc)) : ℚ) =
      ∑ i : Fin n, (D (glueRegionLeft H₁ H₂ (H₁.borderRegion i.castSucc)) : ℚ) := by
  have hrev : ∑ i, (D (glueRegionRight H₁ H₂ (H₂.borderRegion i)) : ℚ) =
      ∑ i, (D (glueRegionLeft H₁ H₂ (H₁.borderRegion i)) : ℚ) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    simp [glueRegionLeft_borderRegion]
  have hlast : D (glueRegionRight H₁ H₂ (H₂.borderRegion (Fin.last n))) =
      D (glueRegionLeft H₁ H₂ (H₁.borderRegion (Fin.last n))) := by
    rw [H₁.borderRegion_last, H₂.borderRegion_last, glueRegionLeft_borderRegion_zero]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hlast] at hrev
  linarith

variable {H₁ H₂} [DecidableEq Region₁] [DecidableEq Region₂]

/-- *The Euler measure is additive under gluing.* For the Euler characteristics of the glued regions
given by those of the pieces, the Euler measure of a domain of $`H_1 \cup H_2` is the sum of the
Euler measures of its restrictions to {lean}`H₁` and to {lean}`H₂`. The corners of the pieces at the
ends of their $`\alpha`-arcs, which disappear in the glued diagram, account exactly for the arcs
along which the regions are joined. -/
theorem glue_eulerMeasure (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) (D : GlueRegion H₁ H₂ → ℤ) :
    (glue H₁ H₂ e hopp h₁ h₂).eulerMeasure (glueEulerChar H₁ H₂ χ₁ χ₂) D =
      H₁.eulerMeasure χ₁ (D ∘ glueRegionLeft H₁ H₂) +
        H₂.eulerMeasure χ₂ (D ∘ glueRegionRight H₁ H₂) := by
  have := sum_apply_glueRegionRight_borderRegion_castSucc H₁ H₂ D
  rw [HeegaardRegionSystem.eulerMeasure_eq_sub_sum_pointMeasure, sum_glueEulerChar_mul,
    Fintype.sum_sum_type, eulerMeasure_eq_sub_sum_pointMeasure,
    eulerMeasure_eq_sub_sum_pointMeasure, sum_borderPointMultiplicity,
    sum_borderPointMultiplicity]
  simp only [glue_pointMeasure_inl, glue_pointMeasure_inr, Function.comp_apply]
  linarith

/-- *The Maslov index of a glued domain.* For the Euler characteristics of the glued regions given
by those of the pieces, the Maslov index $`\mu(D) = e(D) + n_x(D) + n_y(D)` of a domain of
$`H_1 \cup H_2` is the sum of the corresponding quantities $`e + n_x + n_y` of its restrictions to
{lean}`H₁` and to {lean}`H₂`, at the generators cut out of {lean}`x` and {lean}`y`. -/
theorem glue_maslovIndex (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ)
    (x y : (glue H₁ H₂ e hopp h₁ h₂).Generator) (D : GlueRegion H₁ H₂ → ℤ) :
    (glue H₁ H₂ e hopp h₁ h₂).maslovIndex (glueEulerChar H₁ H₂ χ₁ χ₂) x y D =
      (H₁.eulerMeasure χ₁ (D ∘ glueRegionLeft H₁ H₂) +
          H₁.generatorPointMeasure (glueLeft e x) (D ∘ glueRegionLeft H₁ H₂) +
          H₁.generatorPointMeasure (glueLeft e y) (D ∘ glueRegionLeft H₁ H₂)) +
        (H₂.eulerMeasure χ₂ (D ∘ glueRegionRight H₁ H₂) +
          H₂.generatorPointMeasure (glueRight e x) (D ∘ glueRegionRight H₁ H₂) +
          H₂.generatorPointMeasure (glueRight e y) (D ∘ glueRegionRight H₁ H₂)) := by
  rw [HeegaardRegionSystem.maslovIndex_apply, glue_eulerMeasure, glue_generatorPointMeasure,
    glue_generatorPointMeasure]
  ring

/-! ### Gradings -/

/-- *The gradings of the two pieces of a glued domain.* The type $`A` grading $`g'(D_1)` of the
restriction of a domain {lean}`D` of $`H_1 \cup H_2` to {lean}`H₁` times the type {lean}`D` grading
$`R(g'(D_2))` of its restriction to {lean}`H₂` is $`(-\mu(D), 0)`, for the Euler characteristics of
the glued regions given by those of the pieces: the border classes cancel, and so does the linking
term of the product. This is the grading identity behind the pairing theorem
$`\widehat{\operatorname{CF}}(H_1 \cup H_2) \simeq \operatorname{CFA}(H_1) \boxtimes \operatorname{CFD}(H_2)`.
-/
theorem domainGrading_mul_typeDDomainGrading_eq_mk_glue_maslovIndex (χ₁ : Region₁ → ℤ)
    (χ₂ : Region₂ → ℤ) (x y : (glue H₁ H₂ e hopp h₁ h₂).Generator) (D : GlueRegion H₁ H₂ → ℤ) :
    H₁.domainGrading χ₁ (glueLeft e x) (glueLeft e y) (D ∘ glueRegionLeft H₁ H₂) *
        H₂.typeDDomainGrading χ₂ (glueRight e x) (glueRight e y) (D ∘ glueRegionRight H₁ H₂) =
      StrandGradingGroup.mk
        (-(glue H₁ H₂ e hopp h₁ h₂).maslovIndex (glueEulerChar H₁ H₂ χ₁ χ₂) x y D) 0 := by
  -- The restrictions agree across the boundary, so their border classes are opposite.
  have hb : ∀ i, H₁.borderClass (D ∘ glueRegionLeft H₁ H₂) i =
      -H₂.borderClass (D ∘ glueRegionRight H₁ H₂) i.rev :=
    (forall_apply_borderRegion_eq_apply_borderRegion_rev_iff (D₁ := D ∘ glueRegionLeft H₁ H₂)
      (D₂ := D ∘ glueRegionRight H₁ H₂) |>.mp fun i =>
        congrArg D (glueRegionLeft_borderRegion H₁ H₂ i)).2
  have hbd : (H₂.typeDDomainGrading χ₂ (glueRight e x) (glueRight e y)
      (D ∘ glueRegionRight H₁ H₂)).boundary = -H₁.borderClass (D ∘ glueRegionLeft H₁ H₂) := by
    ext i
    simp [hb i]
  -- The border class has total sum zero, so the linking term `L(β, -β) = -L(β, β)` vanishes.
  have hsum : ∑ i, (H₁.borderClass (D ∘ glueRegionLeft H₁ H₂) i : ℚ) = 0 := by
    exact_mod_cast H₁.sum_borderClass _
  ext
  · simp only [StrandGradingGroup.mul_maslov, domainGrading_maslov, typeDDomainGrading_maslov,
      domainGrading_boundary, StrandGradingGroup.mk_maslov, glue_maslovIndex, hbd, map_neg,
      StrandGradingGroup.linking_self, hsum]
    ring
  · simp [hb]

/-- *The gradings of the two pieces of a glued domain of Maslov index {lean}`k`.* When the Maslov
index of a domain of $`H_1 \cup H_2` is the integer {lean}`k`, the type $`A` grading of its
restriction to {lean}`H₁` times the type {lean}`D` grading of its restriction to {lean}`H₂` is
$`\lambda^{-k}`. -/
theorem domainGrading_mul_typeDDomainGrading_eq_lambda_zpow (χ₁ : Region₁ → ℤ)
    (χ₂ : Region₂ → ℤ) {x y : (glue H₁ H₂ e hopp h₁ h₂).Generator} {D : GlueRegion H₁ H₂ → ℤ}
    {k : ℤ} (hk : (glue H₁ H₂ e hopp h₁ h₂).maslovIndex (glueEulerChar H₁ H₂ χ₁ χ₂) x y D = k) :
    H₁.domainGrading χ₁ (glueLeft e x) (glueLeft e y) (D ∘ glueRegionLeft H₁ H₂) *
        H₂.typeDDomainGrading χ₂ (glueRight e x) (glueRight e y) (D ∘ glueRegionRight H₁ H₂) =
      StrandGradingGroup.lambda ^ (-k) := by
  rw [domainGrading_mul_typeDDomainGrading_eq_mk_glue_maslovIndex, hk,
    StrandGradingGroup.lambda_zpow, Int.cast_neg]

end EulerMeasure

end BorderedHeegaardRegionSystem

end TauCeti
