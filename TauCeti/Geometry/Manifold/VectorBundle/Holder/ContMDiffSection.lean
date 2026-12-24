/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`C^n` sections are Hölder sections

Let $`V \to M` be a $`C^n` real vector bundle over a $`C^n` manifold without boundary modelled on a
real normed space $`E`, and let $`A` be a finite bundle atlas. This file shows that for
$`k + 1 \le n`, including smooth and analytic $`n`, and $`\alpha \le 1` every $`C^n` section of $`V`
lies in the Hölder space $`C^{k,\alpha}(V)` of {name}`TauCeti.HolderSection`, and that the resulting
linear map {forward}`TauCeti.HolderSection.ofContMDiffSection` is injective. These are the smooth
elements of the Hölder scale of sections.

In chart $`i` a $`C^n` section $`s` is read as the function {name}`TauCeti.FiniteBundleAtlas.coord`
of $`A` at $`i` and $`s`, which is $`C^n` on the open set of points of the chart target whose
preimage lies in the base set of the bundle chart
({name}`TauCeti.FiniteBundleAtlas.contDiffOn_coord`). This open set contains the compact set
$`\operatorname{chart}(i) '' \operatorname{closure}(\operatorname{dom}(i))`, which contains
{name}`TauCeti.FiniteBundleAtlas.image` of $`A` at $`i`. Near a compact set a $`C^{k+1}` function
has bounded derivatives through order $`k` and an $`\alpha`-Hölder $`k`-th derivative for
$`\alpha \le 1` ({name}`TauCeti.CkHolderSpaceOn.exists_apply_eq_of_contDiffOn_of_isCompact`), so the
reading lies in $`C^{k,\alpha}(\operatorname{image}_A(i))`. The exponent $`\alpha` cannot exceed one
here: for $`\alpha > 1` the $`\alpha`-Hölder functions on a connected open set are constant, and a
smooth section need not have locally constant $`k`-th derivatives in its charts.

## Main results

* {forward}`TauCeti.FiniteBundleAtlas.memHolderSection_of_contMDiff`: for $`k + 1 \le n` and
  $`\alpha \le 1`, a $`C^n` section has $`C^{k,\alpha}` readings.
* {forward}`TauCeti.HolderSection.ofContMDiffSection`: the linear map from $`C^n` sections of $`V`
  to $`C^{k,\alpha}(V)`, with {forward}`TauCeti.HolderSection.toSection_ofContMDiffSection` and
  {forward}`TauCeti.HolderSection.ofContMDiffSection_injective`.

## References

* M. E. Taylor, _Partial Differential Equations III_, Chapter 13.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold NNReal

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V) {n : WithTop ℕ∞} [IsManifold 𝓘(ℝ, E) n M]
  [ContMDiffVectorBundle n F V 𝓘(ℝ, E)] {k : ℕ} {α : ℝ≥0}

/-- *$`C^n` sections are $`C^{k,\alpha}`.* For $`k + 1 \le n` and $`\alpha \le 1`, the readings of a
$`C^n` section in the charts of a finite bundle atlas are $`C^{k,\alpha}` on the chart images. -/
theorem FiniteBundleAtlas.memHolderSection_of_contMDiff (hkn : k + 1 ≤ n) (hα : α ≤ 1)
    {s : ∀ x, V x}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n fun x ↦ TotalSpace.mk' F x (s x)) :
    A.MemHolderSection k α s := by
  have hkn' : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast hkn
  have := IsManifold.of_le (I := 𝓘(ℝ, E)) (M := M) hkn'
  have := ContMDiffVectorBundle.of_le (F := F) (E := V) (IB := 𝓘(ℝ, E)) hkn'
  refine A.memHolderSection_iff.2 fun i ↦
    CkHolderSpaceOn.exists_apply_eq_of_contDiffOn_of_isCompact
      ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet) ?_
      (A.isCompact_chart_image_closure_dom i) (A.chart_image_closure_dom_subset i)
      (A.image_subset_chart_image_closure_dom i) hα
  exact_mod_cast A.contDiffOn_coord (hs.of_le hkn') i

namespace HolderSection

/-- *$`C^n` sections are Hölder sections.* For $`k + 1 \le n` and $`\alpha \le 1`, the linear map
sending a $`C^n` section of {lean}`V` to the element of $`C^{k,\alpha}(V)` whose chart components
are its readings. -/
def ofContMDiffSection (hkn : k + 1 ≤ n) (hα : α ≤ 1) :
    Cₛ^n⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] HolderSection A k α where
  toFun s := ofSection s (A.memHolderSection_of_contMDiff hkn hα s.contMDiff)
  map_add' s t := ext <| by simp [ContMDiffSection.coe_add]
  map_smul' c s := ext <| by simp [ContMDiffSection.coe_smul]

/-- The underlying section of the Hölder section of a $`C^n` section {lean}`s` is {lean}`s`. -/
@[simp]
theorem toSection_ofContMDiffSection (hkn : k + 1 ≤ n) (hα : α ≤ 1) (s : Cₛ^n⟮𝓘(ℝ, E); F, V⟯) :
    toSection (ofContMDiffSection A hkn hα s) = s :=
  toSection_ofSection _ _

/-- The chart components of the Hölder section of a $`C^n` section {lean}`s` are the readings of
{lean}`s`. -/
@[simp]
theorem ofContMDiffSection_apply (hkn : k + 1 ≤ n) (hα : α ≤ 1) (s : Cₛ^n⟮𝓘(ℝ, E); F, V⟯)
    (i : Fin A.n) (y : A.image i) :
    (ofContMDiffSection A hkn hα s : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i y =
      A.coord i s y :=
  ofSection_apply _ _ i y

/-- *Injectivity.* Distinct $`C^n` sections have distinct Hölder sections. -/
theorem ofContMDiffSection_injective (hkn : k + 1 ≤ n) (hα : α ≤ 1) :
    Function.Injective (ofContMDiffSection A hkn hα) := fun s t h ↦
  ContMDiffSection.ext fun x ↦ by
    simpa using congrFun (congrArg toSection h) x

end HolderSection

end TauCeti
