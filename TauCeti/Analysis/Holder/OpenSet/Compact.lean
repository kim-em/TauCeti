/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Holder.Inclusion
public import TauCeti.Analysis.Holder.OpenSet.Zero
import TauCeti.Analysis.Holder.OpenSet.Closure
import TauCeti.Analysis.Normed.Operator.Compact.Domination
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.UniformSpace.UniformEmbedding
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of the Hölder inclusions on open sets

Let $`\Omega` be a totally bounded convex open set of a real normed space $`E`, such as a bounded
convex open set of a finite-dimensional space, for instance the open unit disc. Let $`F` be a proper
normed space, such as a finite-dimensional one, and $`\alpha < 1`. This file proves that the
inclusion $`C^{1,\alpha}(\Omega, F) \to C^{0,\alpha}(\Omega, F)`
({name}`TauCeti.CkHolderSpaceOn.inclusionSuccL`) is a compact operator
({forward}`TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionSuccL`). It also proves that on a
totally bounded open set $`\Omega` the inclusion
$`C^{0,\alpha}(\Omega, F) \to C^{0,\beta}(\Omega, F)` of a smaller exponent $`\beta < \alpha` is
compact ({forward}`TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionL`), by the Arzelà–Ascoli
compactness of the Hölder inclusion of bounded functions
({name}`TauCeti.HolderSpace.isCompactOperator_inclusionL_of_totallyBounded`). For $`E` and $`F`
finite-dimensional, $`\Omega` moreover convex and $`\alpha \le 1`, the inclusion
$`C^{k,\alpha}(\Omega, F) \to C^{k,\beta}(\Omega, F)` is compact for every order $`k`
({forward}`TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionL_of_convex`).

On a convex set an element $`f` of $`C^{1,\alpha}(\Omega)` is Lipschitz on $`\Omega` with constant
$`\|f\|` ({name}`TauCeti.CkHolderSpaceOn.lipschitzOnWith_extend`), so the inclusion factors through
the space $`C^{0,1}(\Omega)` of bounded Lipschitz functions on $`\Omega`. The inclusion
$`C^{0,1}(\Omega) \to C^{0,\alpha}(\Omega)` is compact on the totally bounded space $`\Omega`
({name}`TauCeti.HolderSpace.isCompactOperator_inclusionL_of_totallyBounded`).

For the higher orders, every derivative field $`D^i f`, $`i \le k`, of an element $`f` of
$`C^{k,\alpha}(\Omega)` is $`\alpha`-Hölder on the convex set $`\Omega`, with constant $`3 \|f\|`
({name}`TauCeti.CkHolderSpaceOn.holderOnWith_iteratedFDeriv_of_le`). So $`f \mapsto D^i f` is a
bounded map into the Hölder space $`C^{0,\alpha}(\Omega)` with values in the continuous
$`\mathbb{R}`-multilinear maps $`E^i \to F` of bounded functions
({name}`TauCeti.CkHolderSpaceOn.iteratedFDerivHolderOfConvexL`), which is followed by the compact
inclusion into $`C^{0,\beta}(\Omega)` with values in the continuous $`\mathbb{R}`-multilinear maps
$`E^i \to F`; its codomain is proper because $`E` and $`F` are finite-dimensional. The
$`C^{k,\beta}(\Omega)` norm of $`f` is at most twice the sum of the norms of these $`k + 1` compact
images, so the inclusion is compact ({name}`IsCompactOperator.of_norm_le_mul_sum`). Convexity is
used only for the fields below the top order; across a slit the bound on $`D^{i+1} f` does not
control the oscillation of $`D^i f`.

This is what makes a zero-order term a compact perturbation of a first-order operator in Hölder
spaces: multiplication by a coefficient $`B \in C^{0,\alpha}(\Omega)` with values in the continuous
$`\mathbb{R}`-linear maps from $`F` to $`F` is bounded on $`C^{0,\alpha}(\Omega, F)`, so
$`u \mapsto B u` is compact from $`C^{1,\alpha}(\Omega, F)` to $`C^{0,\alpha}(\Omega, F)`, and
adding it to a Fredholm operator keeps the Fredholm property and the index.

The hypotheses on $`\Omega` and $`F` cannot be dropped. For an infinite-dimensional $`F` the
constant maps with values in the unit sphere of $`F` form a bounded set of
$`C^{1,\alpha}(\Omega, F)`, whose distances in $`C^{0,\alpha}(\Omega, F)` are those of their values,
so by Riesz's lemma it contains a sequence with no convergent subsequence. On $`\Omega = \mathbb{R}`
the translates of one bump function supported in $`[0, 1]` by the integers form a bounded set of
$`C^{1,\alpha}(\mathbb{R})` whose elements are at supremum distance at least the height of the bump
from each other.

## Main declarations

* {forward}`TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionSuccL`: the inclusion
  $`C^{1,\alpha}(\Omega, F) \to C^{0,\alpha}(\Omega, F)` is compact.
* {forward}`TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionL`: on a totally bounded open set,
  the inclusion $`C^{0,\alpha}(\Omega, F) \to C^{0,\beta}(\Omega, F)` is compact for
  $`\beta < \alpha`.
* {forward}`TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionL_of_convex`: on a totally bounded
  convex open set of a finite-dimensional space, with finite-dimensional values and $`\alpha \le 1`,
  the inclusion $`C^{k,\alpha}(\Omega, F) \to C^{k,\beta}(\Omega, F)` is compact for
  $`\beta < \alpha` and every $`k`.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Lemma 6.33.
-/

public section

noncomputable section

namespace TauCeti.CkHolderSpaceOn

open Set TopologicalSpace
open scoped NNReal

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a convex open set, an element of $`C^{1,\alpha}(\Omega)` as a bounded Lipschitz function on
{lean}`Ω`, an element of $`C^{0,1}(\Omega)`. -/
private def toLipschitz (hconv : Convex ℝ (Ω : Set E)) (f : CkHolderSpaceOn 1 α Ω F) :
    HolderSpace 1 Ω F :=
  HolderSpace.ofBoundedContinuousFunction f.toBoundedContinuousFunction
    (by simpa only [coe_toBoundedContinuousFunction] using
      (holderWith_one.2 (f.lipschitzWith hconv le_rfl)).memHolder)

private theorem toLipschitz_apply (hconv : Convex ℝ (Ω : Set E)) (f : CkHolderSpaceOn 1 α Ω F)
    (x : Ω) : toLipschitz hconv f x = f x := by
  rw [toLipschitz, HolderSpace.ofBoundedContinuousFunction_apply, coe_toBoundedContinuousFunction]

/-- On a convex open set, the inclusion $`C^{1,\alpha}(\Omega) \to C^{0,1}(\Omega)`, of norm at most
$`2`. -/
private def toLipschitzL (hconv : Convex ℝ (Ω : Set E)) :
    CkHolderSpaceOn 1 α Ω F →L[ℝ] HolderSpace 1 Ω F :=
  LinearMap.mkContinuous
    { toFun := toLipschitz hconv
      map_add' f g := HolderSpace.ext fun x ↦ by simp [toLipschitz_apply]
      map_smul' c f := HolderSpace.ext fun x ↦ by simp [toLipschitz_apply] } 2 fun f ↦ by
    have hK : HolderWith ‖f‖₊ 1 (toLipschitz hconv f) := fun x y ↦ by
      rw [toLipschitz_apply, toLipschitz_apply]
      simpa using holderWith_one.2 (f.lipschitzWith hconv le_rfl) x y
    refine (HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg f) (fun x ↦ ?_) hK).trans_eq
      ?_
    · rw [toLipschitz_apply]
      exact f.norm_apply_le x
    · rw [coe_nnNorm]
      ring

/-- The inclusion {name}`toLipschitzL` does not change values. -/
private theorem toLipschitzL_apply (hconv : Convex ℝ (Ω : Set E)) (f : CkHolderSpaceOn 1 α Ω F)
    (x : Ω) : toLipschitzL hconv f x = f x := by
  simp [toLipschitzL, toLipschitz_apply]

/-- *Compactness of $`C^{1,\alpha}(\Omega) \to C^{0,\alpha}(\Omega)`.* On a totally bounded convex
open set {lean}`Ω`, with values in a proper space and for $`\alpha < 1`, the inclusion
$`C^{1,\alpha}(\Omega, F) \to C^{0,\alpha}(\Omega, F)` is a compact operator. -/
theorem isCompactOperator_inclusionSuccL [ProperSpace F] (hΩ : TotallyBounded (Ω : Set E))
    (hconv : Convex ℝ (Ω : Set E)) (hα : α < 1) :
    IsCompactOperator (inclusionSuccL (k := 0) (F := F) hconv hα.le) := by
  have hΩ' := hΩ.totallyBounded_univ
  -- The inclusion is `C^{1,α}(Ω) → C^{0,1}(Ω) → C^{0,α}(Ω)`, read back in `C^{0,α}(Ω)`.
  have h : inclusionSuccL (k := 0) (F := F) hconv hα.le =
      (zeroEquivHolderSpace.symm.toLinearIsometry.toContinuousLinearMap ∘L
        HolderSpace.inclusionL (X := Ω) (Y := F) (show α ≤ 1 from hα.le) ∘L toLipschitzL hconv) :=
    ContinuousLinearMap.ext fun f ↦ ext fun x ↦ by simp [toLipschitzL_apply]
  rw [h, ContinuousLinearMap.coe_comp]
  exact ((HolderSpace.isCompactOperator_inclusionL_of_totallyBounded hΩ' hα).comp_clm
    (toLipschitzL hconv)).clm_comp _

/-- *Compactness of $`C^{0,\alpha}(\Omega) \to C^{0,\beta}(\Omega)`.* On a totally bounded open set
{lean}`Ω`, with values in a proper space, the inclusion
$`C^{0,\alpha}(\Omega, F) \to C^{0,\beta}(\Omega, F)` is a compact operator for every
$`\beta < \alpha`. -/
theorem isCompactOperator_inclusionL [ProperSpace F] (hΩ : TotallyBounded (Ω : Set E))
    {β : ℝ≥0} (hβα : β < α) :
    IsCompactOperator (inclusionL (k := 0) (Ω := Ω) (F := F) hβα.le) := by
  have hΩ' := hΩ.totallyBounded_univ
  -- The inclusion is the Hölder inclusion of bounded functions on `Ω`, read in `C^{0,·}(Ω)`.
  have h : inclusionL (k := 0) (Ω := Ω) (F := F) hβα.le =
      (zeroEquivHolderSpace.symm.toLinearIsometry.toContinuousLinearMap ∘L
        HolderSpace.inclusionL (X := Ω) (Y := F) hβα.le ∘L
          zeroEquivHolderSpace.toLinearIsometry.toContinuousLinearMap) :=
    ContinuousLinearMap.ext fun f ↦ ext fun x ↦ by simp
  rw [h, ContinuousLinearMap.coe_comp]
  exact ((HolderSpace.isCompactOperator_inclusionL_of_totallyBounded hΩ' hβα).comp_clm _).clm_comp _

/-- *Compactness of $`C^{k,\alpha}(\Omega) \to C^{k,\beta}(\Omega)`.* On a totally bounded convex
open set {lean}`Ω` of a finite-dimensional space, with values in a finite-dimensional space and for
$`\alpha \le 1`, the inclusion $`C^{k,\alpha}(\Omega, F) \to C^{k,\beta}(\Omega, F)` is a compact
operator for every $`\beta < \alpha` and every order {lean}`k`. -/
theorem isCompactOperator_inclusionL_of_convex [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {k : ℕ} (hΩ : TotallyBounded (Ω : Set E)) (hconv : Convex ℝ (Ω : Set E)) (hα : α ≤ 1)
    {β : ℝ≥0} (hβα : β < α) :
    IsCompactOperator (inclusionL (k := k) (Ω := Ω) (F := F) hβα.le) := by
  have hΩ' := hΩ.totallyBounded_univ
  -- Each derivative field, read in the Hölder space of exponent `β`, is a compact operator.
  let K (i : Fin (k + 1)) : CkHolderSpaceOn k α Ω F →L[ℝ] HolderSpace β Ω (E [×i]→L[ℝ] F) :=
    HolderSpace.inclusionL hβα.le ∘L iteratedFDerivHolderOfConvexL hconv hα i
  have hK (i : Fin (k + 1)) : IsCompactOperator (K i) :=
    (HolderSpace.isCompactOperator_inclusionL_of_totallyBounded hΩ' hβα).comp_clm _
  have hKf (i : Fin (k + 1)) (f : CkHolderSpaceOn k α Ω F) :
      (K i f).toBoundedContinuousFunction = (inclusionL hβα.le f).iteratedFDeriv i := by
    ext x
    simp [K]
  refine IsCompactOperator.of_norm_le_mul_sum (C := 2) (inclusionL hβα.le).toLinearMap K hK
    fun f ↦ ?_
  have hsup (i : Fin (k + 1)) : ‖(inclusionL hβα.le f).iteratedFDeriv i‖ ≤ ‖K i f‖ :=
    hKf i f ▸ (K i f).norm_toBoundedContinuousFunction_le
  have hlast : (nnHolderNorm β ((inclusionL hβα.le f).iteratedFDeriv (Fin.last k) :
      Ω → E [×k]→L[ℝ] F) : ℝ) ≤ ‖K (Fin.last k) f‖ :=
    hKf (Fin.last k) f ▸ (K (Fin.last k) f).nnHolderNorm_le
  rw [ContinuousLinearMap.coe_coe, norm_eq]
  calc ∑ i, ‖(inclusionL hβα.le f).iteratedFDeriv i‖ +
        (nnHolderNorm β ((inclusionL hβα.le f).iteratedFDeriv (Fin.last k) :
          Ω → E [×k]→L[ℝ] F) : ℝ)
      ≤ ∑ i, ‖K i f‖ + ∑ i, ‖K i f‖ :=
        add_le_add (Finset.sum_le_sum fun i _ ↦ hsup i) (hlast.trans
          (Finset.single_le_sum (fun i _ ↦ norm_nonneg (K i f)) (Finset.mem_univ _)))
    _ = 2 * ∑ i, ‖K i f‖ := by ring

end TauCeti.CkHolderSpaceOn
