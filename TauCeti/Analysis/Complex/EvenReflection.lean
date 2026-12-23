/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Calculus.FDeriv.ClosedCover
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Topology.ContinuousOn.ClosedCover
import scripts.DocRoles

set_option doc.verso true

/-!
# Even reflection across the real axis

The even reflection {forward_lean}`TauCeti.evenReflection w` of a function $`w : \mathbb{C} \to F`
agrees with $`w` on the closed upper half-plane $`0 \le im z` and with
$`w \circ \operatorname{conj}` on the lower one. It is the standard way to turn a boundary problem
on a half-disc centred on the real axis into an interior problem on the whole disc.

The even reflection of a $`C^2` function is in general only Lipschitz across the real axis. It is
$`C^2` exactly when the odd-order normal derivatives match, and for a function that is $`C^2` up to
the axis this is the _Neumann condition_ $`\partial_t w = 0` on the axis: the first normal
derivative changes sign under reflection, the second does not, and the mixed derivative
$`\partial_s \partial_t w` vanishes on the axis because $`\partial_t w` does. So if $`w` is $`C^2`
on $`\{0 \le \operatorname{im} z\} \cap U`, for an open set $`U` invariant under conjugation, and
$`\partial_t w = 0` on $`U \cap \mathbb{R}`, then {forward_lean (ns := TauCeti)}`evenReflection w`
is $`C^2` on $`U` ({forward}`TauCeti.contDiffOn_evenReflection`). Its Laplacian is that of $`w`
above the axis and that of $`w` at the mirror point below it, because conjugation is an isometry.

This is the reflection step in the boundary regularity theory of $`J`-holomorphic curves with
totally real boundary conditions. For a suitable metric the energy density of such a curve
satisfies the Neumann condition on the boundary, and its even reflection reduces the boundary
mean-value inequality to the interior one
({module -checked}`TauCeti.Analysis.InnerProductSpace.Laplacian.BoundaryMeanValueInequality`).

## Main definitions

* {forward_lean}`TauCeti.evenReflection w`: the function
  $`z \mapsto w(\operatorname{re} z + i\,|\operatorname{im} z|)`.

## Main results

* {forward}`TauCeti.evenReflection_of_nonneg`, {forward}`TauCeti.evenReflection_of_nonpos`: the
  reflection is $`w` on the closed upper half-plane and $`w \circ \operatorname{conj}` on the closed
  lower half-plane.
* {forward}`TauCeti.continuousOn_evenReflection`: the reflection of a function continuous up to the
  axis is continuous.
* {forward}`TauCeti.continuousOn_fderivWithin_setOfPred_le_im_inter`: the derivative within the
  closed upper half-plane of a $`C^1` function is continuous up to the axis.
* {forward}`TauCeti.isSymmSndFDerivWithinAt_setOfPred_le_im_inter`: the second derivative within
  $`\{0 \le \operatorname{im} z\} \cap U` of a function that is $`C^2` there is symmetric, also on
  the real axis.
* {forward}`TauCeti.contDiffOn_evenReflection`: the reflection of a function that is $`C^2` up to
  the axis and satisfies the Neumann condition there is $`C^2`.
* {forward}`TauCeti.laplacian_evenReflection_of_pos`,
  {forward}`TauCeti.laplacian_evenReflection_of_neg`: the Laplacian of the reflection off the axis.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Section 4.3 (the boundary version of the mean-value
  inequality, proved by reflecting the energy density).
-/

public section

namespace TauCeti

open Complex ComplexConjugate Filter InnerProductSpace Laplacian Set Topology

variable {F : Type*} {w : ℂ → F} {z : ℂ}

/-- The even reflection of $`w : \mathbb{C} \to F` across the real axis: {lean}`w` on the closed
upper half-plane and {lean}`w ∘ conj` on the lower half-plane, written as the single formula
$`w(\operatorname{re} z + i\,|\operatorname{im} z|)`. -/
def evenReflection (w : ℂ → F) (z : ℂ) : F :=
  w ⟨z.re, |z.im|⟩

/-- On the closed upper half-plane the even reflection of {lean}`w` is {lean}`w`. -/
@[simp]
theorem evenReflection_of_nonneg (hz : 0 ≤ z.im) : evenReflection w z = w z := by
  simp [evenReflection, abs_of_nonneg hz]

/-- On the closed lower half-plane the even reflection of {lean}`w` is {lean}`w ∘ conj`. -/
@[simp]
theorem evenReflection_of_nonpos (hz : z.im ≤ 0) : evenReflection w z = w (conj z) := by
  rw [evenReflection, abs_of_nonpos hz]
  congr 1

/-- The even reflection is invariant under conjugation. -/
@[simp]
theorem evenReflection_conj : evenReflection w (conj z) = evenReflection w z := by
  simp [evenReflection]

/-- The even reflection of a function continuous up to the real axis is continuous, on any set
invariant under conjugation. -/
theorem continuousOn_evenReflection [TopologicalSpace F] {s : Set ℂ} (hs : ∀ z ∈ s, conj z ∈ s)
    (hw : ContinuousOn w ({z | 0 ≤ z.im} ∩ s)) : ContinuousOn (evenReflection w) s := by
  have hfold : Continuous fun z : ℂ ↦ (⟨z.re, |z.im|⟩ : ℂ) :=
    equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun z : ℂ ↦ (z.re, |z.im|))
  refine hw.comp hfold.continuousOn fun z hz ↦ ⟨abs_nonneg z.im, ?_⟩
  rcases le_total 0 z.im with h | h
  · simpa [abs_of_nonneg h] using hz
  · convert hs z hz using 1
    apply Complex.ext <;> simp [abs_of_nonpos h]

/-! ### The closed upper half-plane near an open set -/

/-- Horizontal lines stay in $`\{0 \le \operatorname{im} z\} \cap U` near any of its points, for
{lean}`U` open. -/
theorem eventually_add_smul_one_mem_setOfPred_le_im_inter {U : Set ℂ} (hU : IsOpen U) {x : ℂ}
    (hx : x ∈ {z : ℂ | 0 ≤ z.im} ∩ U) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • (1 : ℂ) ∈ {z : ℂ | 0 ≤ z.im} ∩ U :=
  ((Continuous.tendsto' (by fun_prop) 0 x (by simp)).eventually (hU.mem_nhds hx.2)).mono
    fun t ht ↦ ⟨by simpa using hx.1, ht⟩

/-! ### $`C^2` regularity of the even reflection -/

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The second derivative within $`\{0 \le \operatorname{im} z\} \cap U` of a function that is
$`C^2` there is symmetric, also at the points on the real axis. -/
theorem isSymmSndFDerivWithinAt_setOfPred_le_im_inter {U : Set ℂ} (hU : IsOpen U)
    (hw : ContDiffOn ℝ 2 w ({z | 0 ≤ z.im} ∩ U)) {x : ℂ} (hx : x ∈ {z : ℂ | 0 ≤ z.im} ∩ U) :
    IsSymmSndFDerivWithinAt ℝ w ({z | 0 ≤ z.im} ∩ U) x :=
  (hw x hx).isSymmSndFDerivWithinAt (by simp) ((uniqueDiffOn_setOfPred_le_im 0).inter hU)
    (by rw [inter_comm]; exact subset_closure_interior_inter_setOf_im_nonneg hU hx.symm) hx

/-- If {lean}`w` is $`C^1` within $`\{0 \le \operatorname{im} z\} \cap U` for an open set {lean}`U`,
then its derivative within the closed upper half-plane is continuous on
$`\{0 \le \operatorname{im} z\} \cap U`, also at the points on the real axis. -/
theorem continuousOn_fderivWithin_setOfPred_le_im_inter {U : Set ℂ} (hU : IsOpen U)
    {n : WithTop ℕ∞} (hw : ContDiffOn ℝ n w ({z | 0 ≤ z.im} ∩ U)) (hn : 1 ≤ n) :
    ContinuousOn (fderivWithin ℝ w {z | 0 ≤ z.im}) ({z | 0 ≤ z.im} ∩ U) :=
  (hw.continuousOn_fderivWithin ((uniqueDiffOn_setOfPred_le_im 0).inter hU) hn).congr
    fun _ hy ↦ (fderivWithin_inter (hU.mem_nhds hy.2)).symm

/-- Precomposition with conjugation, $`L \mapsto L \circ \operatorname{conj}`, on real-linear maps
out of $`\mathbb{C}`. -/
private noncomputable abbrev conjPrecomp (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ℂ →L[ℝ] F) →L[ℝ] ℂ →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (conjCLE : ℂ →L[ℝ] ℂ)

private theorem conjPrecomp_apply (L : ℂ →L[ℝ] F) (v : ℂ) : conjPrecomp F L v = L (conj v) := by
  simp [conjPrecomp]

/-- On the closed lower half-plane, the function glued from {lean}`D` above the axis and
{lean}`Φ (D (conj z))` below it agrees with its lower branch as soon as {lean}`Φ (D z) = D z` at
points of the axis. -/
private theorem ite_im_eq_of_im_nonpos {α : Type*} {D : ℂ → α} {Φ : α → α} (hz : z.im ≤ 0)
    (hedge : z.im = 0 → Φ (D z) = D z) :
    (if 0 ≤ z.im then D z else Φ (D (conj z))) = Φ (D (conj z)) := by
  by_cases h0 : 0 ≤ z.im
  · rw [ite_eq_left h0]
    have h := le_antisymm hz h0
    rw [conj_eq_iff_im.2 h]
    exact (hedge h).symm
  · rw [ite_eq_right h0]

/-- Conjugation maps the closed lower half-plane in {lean}`U` into the closed upper half-plane in
{lean}`U`, for {lean}`U` invariant under conjugation. -/
private theorem mapsTo_conj_lower_inter {U : Set ℂ} (hUc : ∀ z ∈ U, conj z ∈ U) :
    MapsTo conj ({y : ℂ | y.im ≤ 0} ∩ U) ({z : ℂ | 0 ≤ z.im} ∩ U) := fun y hy ↦
  ⟨by simpa using hy.1, hUc y hy.2⟩

/-- The chain rule for {lean}`g ∘ conj` at a point of the closed lower half-plane in {lean}`U`, from
derivatives of {lean}`g` within the upper half-plane in {lean}`U`. -/
private theorem hasFDerivWithinAt_comp_conj_lower {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set ℂ} (hU : IsOpen U) (hUc : ∀ z ∈ U, conj z ∈ U) {g : ℂ → E}
    {g' : ℂ → ℂ →L[ℝ] E}
    (hg : ∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ U, HasFDerivWithinAt g (g' y) ({z | 0 ≤ z.im} ∩ U) y)
    (hz : z ∈ U) (hz' : z.im ≤ 0) :
    HasFDerivWithinAt (fun y ↦ g (conj y)) ((g' (conj z)).comp (conjCLE : ℂ →L[ℝ] ℂ))
      {y | y.im ≤ 0} z := by
  rw [← hasFDerivWithinAt_inter (hU.mem_nhds hz)]
  exact (hg _ ⟨by simpa using hz', hUc z hz⟩).comp z
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivWithinAt (mapsTo_conj_lower_inter hUc)

/-- The second derivative of the even reflection is continuous across the axis once the second
derivative {lean}`D` of $`w` is continuous up to the axis and invariant on it under precomposing
both arguments with conjugation, $`D(\operatorname{conj}(u), \operatorname{conj}(v)) = D(u, v)`. -/
private theorem continuousOn_ite_conjPrecomp_comp {U : Set ℂ} (hU : IsOpen U)
    (hUc : ∀ z ∈ U, conj z ∈ U) {D : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] F}
    (hD : ContinuousOn D ({z : ℂ | 0 ≤ z.im} ∩ U))
    (hedge : ∀ x ∈ U, x.im = 0 →
      (conjPrecomp F).comp ((D x).comp (conjCLE : ℂ →L[ℝ] ℂ)) = D x) :
    ContinuousOn (fun z ↦ if 0 ≤ z.im then D z
      else (conjPrecomp F).comp ((D (conj z)).comp (conjCLE : ℂ →L[ℝ] ℂ))) U := by
  intro z hz
  refine (continuousAt_of_isClosed_of_union_eq_univ (f := fun z ↦ if 0 ≤ z.im then D z
      else (conjPrecomp F).comp ((D (conj z)).comp (conjCLE : ℂ →L[ℝ] ℂ)))
      (Complex.isClosed_setOfPred_le_im 0) (Complex.isClosed_setOfPred_im_le 0)
      (Complex.setOfPred_le_im_union_setOfPred_im_le 0) (fun hz' ↦ ?_)
      fun hz' ↦ ?_).continuousWithinAt
  · rw [← continuousWithinAt_inter (hU.mem_nhds hz)]
    exact (hD z ⟨hz', hz⟩).congr (fun y hy ↦ ite_eq_left hy.1) (ite_eq_left hz')
  · rw [← continuousWithinAt_inter (hU.mem_nhds hz)]
    have hc : ContinuousWithinAt (fun y ↦ D (conj y)) ({y : ℂ | y.im ≤ 0} ∩ U) z :=
      (hD (conj z) ⟨by simpa using hz', hUc z hz⟩).comp continuous_conj.continuousWithinAt
        (mapsTo_conj_lower_inter hUc)
    have hΦ : Continuous fun B : ℂ →L[ℝ] ℂ →L[ℝ] F ↦
        (conjPrecomp F).comp (B.comp (conjCLE : ℂ →L[ℝ] ℂ)) := by
      fun_prop
    exact (hΦ.continuousAt.comp_continuousWithinAt hc).congr
      (fun y hy ↦ ite_im_eq_of_im_nonpos (D := D)
        (Φ := fun B ↦ (conjPrecomp F).comp (B.comp (conjCLE : ℂ →L[ℝ] ℂ))) hy.1 (hedge y hy.2))
      (ite_im_eq_of_im_nonpos (D := D)
        (Φ := fun B ↦ (conjPrecomp F).comp (B.comp (conjCLE : ℂ →L[ℝ] ℂ))) hz' (hedge z hz))

/-- At a point $`x \in U` of the real axis where $`\partial_t w = 0`, the second derivative of
{lean}`w` within the upper half-plane is unchanged by precomposing both arguments with conjugation:
the mixed derivative $`\partial_s \partial_t w` vanishes along the axis, where $`\partial_t w` does.
-/
private theorem conjPrecomp_comp_fderivWithin_fderivWithin_of_im_eq_zero {U : Set ℂ}
    (hU : IsOpen U) {w : ℂ → F} (hw : ContDiffOn ℝ 2 w ({z | 0 ≤ z.im} ∩ U))
    (hN : ∀ x ∈ U, x.im = 0 → fderivWithin ℝ w ({z | 0 ≤ z.im} ∩ U) x I = 0)
    (hD₁S : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ U,
      HasFDerivWithinAt (fderivWithin ℝ w ({z | 0 ≤ z.im} ∩ U))
        (fderivWithin ℝ (fderivWithin ℝ w ({z | 0 ≤ z.im} ∩ U)) ({z | 0 ≤ z.im} ∩ U) z)
        ({z | 0 ≤ z.im} ∩ U) z)
    {x : ℂ} (hx : x ∈ U) (hx0 : x.im = 0) :
    (conjPrecomp F).comp ((fderivWithin ℝ (fderivWithin ℝ w ({z | 0 ≤ z.im} ∩ U))
      ({z | 0 ≤ z.im} ∩ U) x).comp (conjCLE : ℂ →L[ℝ] ℂ)) =
      fderivWithin ℝ (fderivWithin ℝ w ({z | 0 ≤ z.im} ∩ U)) ({z | 0 ≤ z.im} ∩ U) x := by
  set S := {z : ℂ | 0 ≤ z.im} ∩ U
  set D₁ := fderivWithin ℝ w S
  set D₂ := fderivWithin ℝ D₁ S
  have hxS : x ∈ S := ⟨hx0.ge, hx⟩
  have hmixed : D₂ x 1 I = 0 := by
    have hS' := eventually_add_smul_one_mem_setOfPred_le_im_inter hU hxS
    have hline := (((ContinuousLinearMap.apply ℝ F I).hasFDerivAt.comp_hasFDerivWithinAt x
      (hD₁S x hxS)).hasLineDerivWithinAt (1 : ℂ)).hasLineDerivAt' hS'
    refine hline.unique ((hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq ?_)
    filter_upwards [hS'] with t ht
    exact hN _ ht.2 (by simp [hx0])
  have hsymm : D₂ x I 1 = D₂ x 1 I := isSymmSndFDerivWithinAt_setOfPred_le_im_inter hU hw hxS I 1
  ext v e
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    conjPrecomp_apply]
  exact (D₂ x).toLinearMap₁₂.forall_apply_conj_apply_conj_eq_iff.2 ⟨hmixed, hsymm.trans hmixed⟩ v e

/-- The first derivative of the even reflection, glued from the derivative {lean}`D₁` of {lean}`w`
within the upper half-plane, exists at every point of {lean}`U` once {lean}`D₁` is invariant on the
axis under precomposition with conjugation. -/
private theorem hasFDerivAt_evenReflection {U : Set ℂ} (hU : IsOpen U) (hUc : ∀ z ∈ U, conj z ∈ U)
    {w : ℂ → F} {D₁ : ℂ → ℂ →L[ℝ] F}
    (hwS : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ U, HasFDerivWithinAt w (D₁ z) ({z | 0 ≤ z.im} ∩ U) z)
    (hedge₁ : ∀ x ∈ U, x.im = 0 → conjPrecomp F (D₁ x) = D₁ x) {z : ℂ} (hz : z ∈ U) :
    HasFDerivAt (evenReflection w)
      (if 0 ≤ z.im then D₁ z else conjPrecomp F (D₁ (conj z))) z := by
  refine hasFDerivAt_of_isClosed_of_union_eq_univ (Complex.isClosed_setOfPred_le_im 0)
    (Complex.isClosed_setOfPred_im_le 0) (Complex.setOfPred_le_im_union_setOfPred_im_le 0)
    (fun (hz' : 0 ≤ z.im) ↦ ?_) fun (hz' : z.im ≤ 0) ↦ ?_
  · rw [ite_eq_left hz']
    exact (((hasFDerivWithinAt_inter (hU.mem_nhds hz)).1 (hwS z ⟨hz', hz⟩)).congr
      (fun y hy ↦ evenReflection_of_nonneg hy) (evenReflection_of_nonneg hz'))
  · rw [ite_im_eq_of_im_nonpos (D := D₁) (Φ := conjPrecomp F) hz' (hedge₁ z hz)]
    have heq : conjPrecomp F (D₁ (conj z)) = (D₁ (conj z)).comp (conjCLE : ℂ →L[ℝ] ℂ) := by
      ext v
      simp
    rw [heq]
    exact (hasFDerivWithinAt_comp_conj_lower hU hUc hwS hz hz').congr
      (fun y hy ↦ evenReflection_of_nonpos hy) (evenReflection_of_nonpos hz')

/-- The derivative of the glued first derivative of the even reflection, glued from the derivative
{lean}`D₂` of {lean}`D₁` within the upper half-plane. -/
private theorem hasFDerivAt_ite_conjPrecomp {U : Set ℂ} (hU : IsOpen U)
    (hUc : ∀ z ∈ U, conj z ∈ U) {D₁ : ℂ → ℂ →L[ℝ] F} {D₂ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] F}
    (hD₁S : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ U,
      HasFDerivWithinAt D₁ (D₂ z) ({z | 0 ≤ z.im} ∩ U) z)
    (hedge₁ : ∀ x ∈ U, x.im = 0 → conjPrecomp F (D₁ x) = D₁ x)
    (hedge₂ : ∀ x ∈ U, x.im = 0 →
      (conjPrecomp F).comp ((D₂ x).comp (conjCLE : ℂ →L[ℝ] ℂ)) = D₂ x) {z : ℂ} (hz : z ∈ U) :
    HasFDerivAt (fun z ↦ if 0 ≤ z.im then D₁ z else conjPrecomp F (D₁ (conj z)))
      (if 0 ≤ z.im then D₂ z
        else (conjPrecomp F).comp ((D₂ (conj z)).comp (conjCLE : ℂ →L[ℝ] ℂ))) z := by
  have hG₁ : ∀ y ∈ U, y.im ≤ 0 →
      (if 0 ≤ y.im then D₁ y else conjPrecomp F (D₁ (conj y))) = conjPrecomp F (D₁ (conj y)) :=
    fun y hy hy' ↦ ite_im_eq_of_im_nonpos (D := D₁) (Φ := conjPrecomp F) hy' (hedge₁ y hy)
  refine hasFDerivAt_of_isClosed_of_union_eq_univ (Complex.isClosed_setOfPred_le_im 0)
    (Complex.isClosed_setOfPred_im_le 0) (Complex.setOfPred_le_im_union_setOfPred_im_le 0)
    (fun (hz' : 0 ≤ z.im) ↦ ?_) fun (hz' : z.im ≤ 0) ↦ ?_
  · rw [ite_eq_left hz']
    exact ((hasFDerivWithinAt_inter (hU.mem_nhds hz)).1 (hD₁S z ⟨hz', hz⟩)).congr
      (fun y hy ↦ ite_eq_left hy) (ite_eq_left hz')
  · rw [ite_im_eq_of_im_nonpos (D := D₂)
    (Φ := fun B ↦ (conjPrecomp F).comp (B.comp (conjCLE : ℂ →L[ℝ] ℂ))) hz' (hedge₂ z hz)]
    rw [← hasFDerivWithinAt_inter (hU.mem_nhds hz)]
    exact (((conjPrecomp F).hasFDerivAt.comp_hasFDerivWithinAt z
      (hasFDerivWithinAt_comp_conj_lower hU hUc hD₁S hz hz')).mono inter_subset_left).congr
      (fun y hy ↦ hG₁ y hy.2 hy.1) (hG₁ z hz hz')

/-- *$`C^2` regularity of the even reflection.* Let {lean}`U` be an open set invariant under
conjugation, and let {lean}`w` be $`C^2` on $`\{0 \le \operatorname{im} z\} \cap U`, up to the real
axis, with vanishing normal derivative $`\partial_t w = 0` at the points of {lean}`U` on the axis.
Then the even reflection of {lean}`w` is $`C^2` on {lean}`U`. -/
theorem contDiffOn_evenReflection {U : Set ℂ} (hU : IsOpen U) (hUc : ∀ z ∈ U, conj z ∈ U)
    (hw : ContDiffOn ℝ 2 w ({z | 0 ≤ z.im} ∩ U))
    (hN : ∀ x ∈ U, x.im = 0 → fderivWithin ℝ w ({z | 0 ≤ z.im} ∩ U) x I = 0) :
    ContDiffOn ℝ 2 (evenReflection w) U := by
  -- Write `D₁`, `D₂` for the one-sided first and second derivatives of `w`. The derivatives of
  -- the reflection are `D₁`, `D₂` above the axis and their conjugates below it; we show that the
  -- two descriptions agree on the axis, then glue.
  set S := {z : ℂ | 0 ≤ z.im} ∩ U
  set D₁ := fderivWithin ℝ w S
  set D₂ := fderivWithin ℝ D₁ S
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter hU
  have hD₁ : ContDiffOn ℝ 1 D₁ S := hw.fderivWithin hS (by norm_num)
  have hD₂ : ContinuousOn D₂ S := hD₁.continuousOn_fderivWithin hS le_rfl
  have hwS : ∀ z ∈ S, HasFDerivWithinAt w (D₁ z) S z := fun z hz ↦
    ((hw.differentiableOn (by norm_num)) z hz).hasFDerivWithinAt
  have hD₁S : ∀ z ∈ S, HasFDerivWithinAt D₁ (D₂ z) S z := fun z hz ↦
    ((hD₁.differentiableOn (by norm_num)) z hz).hasFDerivWithinAt
  -- On the axis, precomposing the first two derivatives with `conj` changes nothing.
  have hedge₁ : ∀ x ∈ U, x.im = 0 → conjPrecomp F (D₁ x) = D₁ x := fun x hx hx0 ↦ by
    ext v
    rw [conjPrecomp_apply]
    exact (D₁ x).toLinearMap.forall_apply_conj_eq_iff.2 (hN x hx hx0) v
  have hedge₂ : ∀ x ∈ U, x.im = 0 →
      (conjPrecomp F).comp ((D₂ x).comp (conjCLE : ℂ →L[ℝ] ℂ)) = D₂ x := fun x hx hx0 ↦
    conjPrecomp_comp_fderivWithin_fderivWithin_of_im_eq_zero hU hw hN hD₁S hx hx0
  -- The first and second derivatives of the reflection, glued along the axis.
  set G₁ : ℂ → ℂ →L[ℝ] F := fun z ↦ if 0 ≤ z.im then D₁ z else conjPrecomp F (D₁ (conj z))
  have hG₁ : ContDiffOn ℝ 1 G₁ U := by
    have := (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn
      (n := 0) (f := G₁)).2
      ⟨by simp, _, contDiffOn_zero.2 (continuousOn_ite_conjPrecomp_comp hU hUc hD₂ hedge₂),
        fun z hz ↦ (hasFDerivAt_ite_conjPrecomp hU hUc hD₁S hedge₁ hedge₂ hz).hasFDerivWithinAt⟩
    simpa using this
  have := (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn
    (n := 1) (f := evenReflection w)).2
    ⟨by simp, _, hG₁,
      fun z hz ↦ (hasFDerivAt_evenReflection hU hUc hwS hedge₁ hz).hasFDerivWithinAt⟩
  simpa [one_add_one_eq_two] using this

/-! ### The Laplacian of the even reflection -/

/-- Above the real axis the even reflection has the Laplacian of {lean}`w`. -/
theorem laplacian_evenReflection_of_pos (hz : 0 < z.im) : Δ (evenReflection w) z = Δ w z := by
  refine (laplacian_congr_nhds ?_).eq_of_nhds
  filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hz] with y hy
  exact evenReflection_of_nonneg (le_of_lt hy)

/-- Below the real axis the even reflection has the Laplacian of {lean}`w` at the mirror point. -/
theorem laplacian_evenReflection_of_neg (hz : z.im < 0) :
    Δ (evenReflection w) z = Δ w (conj z) := by
  have h : evenReflection w =ᶠ[𝓝 z] w ∘ conjLIE := by
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hz] with y hy
    exact evenReflection_of_nonpos (le_of_lt hy)
  rw [(laplacian_congr_nhds h).eq_of_nhds, laplacian_comp_linearIsometryEquiv_right]
  rfl

end TauCeti
