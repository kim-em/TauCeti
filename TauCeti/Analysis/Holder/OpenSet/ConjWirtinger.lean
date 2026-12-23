/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.IteratedFDeriv
public import TauCeti.Analysis.Holder.OpenSet.Comp.Left
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Analysis.Holder.OpenSet.Zero
import TauCeti.Analysis.Holder.OpenSet.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cauchy–Riemann operator and its conjugate on the Hölder space $`C^{1,\alpha}(\Omega)`

Let $`\Omega` be an open subset of $`\mathbb{C}` and $`F` a complex normed space. The conjugate
Wirtinger derivative
$`\partial u/\partial(\operatorname{conj}(z)) = (\partial_s u + i \partial_t u) / 2` is a fixed
real-linear function of the first derivative. Applied to the Hölder derivative field of an element
$`u \in C^{1,\alpha}(\Omega, F)`, it gives a bounded $`\alpha`-Hölder function on $`\Omega`. This
file packages the Cauchy–Riemann operator as a continuous linear map
$`C^{1,\alpha}(\Omega, F) \to C^{0,\alpha}(\Omega, F)`, the second space being the bounded
$`\alpha`-Hölder functions on the subtype $`\Omega`, and identifies it with
{name}`TauCeti.conjWirtingerDeriv` of any function on $`\mathbb{C}` agreeing with $`u` near the
evaluation point. It is the principal part of the linearized Cauchy–Riemann operators of holomorphic
curves, in the Hölder setting of the Schauder theory. The Wirtinger derivative
$`\partial u/\partial z = (\partial_s u - i \partial_t u) / 2`, the complex-linear part of the first
derivative, is packaged in the same way. On a convex open set and for $`\alpha \le 1`, the
perturbation $`u \mapsto A \partial u/\partial z + B u` by coefficients $`A`,
$`B \in C^{0,\alpha}(\Omega, F \to_{L[\mathbb{R}]} F)` is a continuous linear map
$`C^{1,\alpha}(\Omega, F) \to C^{0,\alpha}(\Omega, F)` of norm at most $`\|A\| + 3 \|B\|`, which
depends continuously and linearly on $`(A, B)`; adding it to
$`\partial u/\partial(\operatorname{conj}(z))` gives the operators
$`\partial u/\partial(\operatorname{conj}(z)) + A \partial u/\partial z + B(u)` of the linear theory
of holomorphic curves.

## Main declarations

* {forward}`TauCeti.CkHolderSpaceOn.conjWirtingerDerivL`: the operator
  $`C^{1,\alpha}(\Omega, F) \to C^{0,\alpha}(\Omega, F)` (continuous and real-linear),
  $`u \mapsto \partial u/\partial(\operatorname{conj}(z))`.
* {forward}`TauCeti.CkHolderSpaceOn.conjWirtingerDerivL_apply`: it equals
  $`\partial/\partial(\operatorname{conj}(z))` of a representative of the germ at the evaluation
  point; in particular
  ({forward}`TauCeti.CkHolderSpaceOn.conjWirtingerDerivL_apply_eq_conjWirtingerDeriv_closureExtend`)
  of the extension to the closure.
* {forward}`TauCeti.CkHolderSpaceOn.diffContOnCl_closureExtend_of_conjWirtingerDerivL_eq_zero`: on a
  convex open set, an element of the kernel extends to a function holomorphic on $`\Omega` and
  continuous on its closure.
* {forward}`TauCeti.CkHolderSpaceOn.conjWirtingerDerivL_compLeftL`: it commutes with postcomposition
  by a complex-linear map, for instance with the coordinate projections of $`\mathbb{C}^n`.
* {forward}`TauCeti.CkHolderSpaceOn.wirtingerDerivL`: the operator
  $`C^{1,\alpha}(\Omega, F) \to C^{0,\alpha}(\Omega, F)` (continuous and real-linear),
  $`u \mapsto \partial u/\partial z`, with {forward}`TauCeti.CkHolderSpaceOn.wirtingerDerivL_apply`.
* {forward}`TauCeti.CkHolderSpaceOn.wirtingerPerturbationL`: the perturbation
  $`u \mapsto A \partial u/\partial z + B u`, with the norm bound
  {forward}`TauCeti.CkHolderSpaceOn.norm_wirtingerPerturbationL_le` and its smooth dependence on the
  coefficients {forward}`TauCeti.CkHolderSpaceOn.contDiff_wirtingerPerturbationL`.
* {forward}`TauCeti.CkHolderSpaceOn.isCompactOperator_wirtingerPerturbationL_zero_left`: on a
  totally bounded convex open set, with values in a proper space and for $`\alpha < 1`, the
  zero-order perturbation $`u \mapsto B u` is compact.
-/

public noncomputable section

open Filter TopologicalSpace ContinuousLinearMap
open scoped NNReal Topology

namespace TauCeti.CkHolderSpaceOn

variable {α : ℝ≥0} {Ω : Opens ℂ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (α Ω F) in
/-- The Cauchy–Riemann operator $`u \mapsto \partial u/\partial(\operatorname{conj}(z))` as a
continuous linear map from $`C^{1,\alpha}(\Omega, F)` to the bounded {lean}`α`-Hölder functions on
{lean}`Ω`. It takes the complex-antilinear part of the first derivative field and evaluates it at
$`1`. -/
def conjWirtingerDerivL : CkHolderSpaceOn 1 α Ω F →L[ℝ] HolderSpace α Ω F :=
  HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ F (1 : ℂ) ∘L
    ContinuousLinearMap.complexAntilinearPartL ∘L
      (continuousMultilinearCurryFin1 ℝ ℂ F).toContinuousLinearEquiv.toContinuousLinearMap) ∘L
    iteratedFDerivHolderL

/-- The Cauchy–Riemann operator on $`C^{1,\alpha}(\Omega)` agrees on {lean}`Ω` with the conjugate
Wirtinger derivative of the extension by zero. -/
theorem conjWirtingerDerivL_apply_eq_conjWirtingerDeriv_extend (u : CkHolderSpaceOn 1 α Ω F)
    (z : Ω) : conjWirtingerDerivL α Ω F u z = conjWirtingerDeriv u.extend z 1 := by
  have h : u.iteratedFDeriv 1 z = _root_.iteratedFDeriv ℝ 1 u.extend z :=
    (u.iteratedFDeriv_extend 1 z).symm
  simp [conjWirtingerDerivL, h, conjWirtingerDeriv_apply_eq_complexAntilinearPartL]

/-- The Cauchy–Riemann operator on $`C^{1,\alpha}(\Omega)` is determined by the germ at the
evaluation point. -/
theorem conjWirtingerDerivL_apply (u : CkHolderSpaceOn 1 α Ω F) (z : Ω) {g : ℂ → F}
    (hg : u.extend =ᶠ[𝓝 (z : ℂ)] g) :
    conjWirtingerDerivL α Ω F u z = conjWirtingerDeriv g z 1 := by
  rw [conjWirtingerDerivL_apply_eq_conjWirtingerDeriv_extend, hg.conjWirtingerDeriv_eq]

/-- The Cauchy–Riemann operator on $`C^{1,\alpha}(\Omega)` agrees on {lean}`Ω` with the conjugate
Wirtinger derivative of the extension to the closure. -/
theorem conjWirtingerDerivL_apply_eq_conjWirtingerDeriv_closureExtend
    (u : CkHolderSpaceOn 1 α Ω F) (z : Ω) :
    conjWirtingerDerivL α Ω F u z = conjWirtingerDeriv u.closureExtend z 1 :=
  conjWirtingerDerivL_apply u z (u.closureExtend_eventuallyEq_extend z.property).symm

/-- *Elements of the kernel are holomorphic.* On a convex open set {lean}`Ω`, an element of
$`C^{1,\alpha}(\Omega, F)` with complete values and vanishing Cauchy–Riemann derivative extends to a
function holomorphic on {lean}`Ω` and continuous on the closure of {lean}`Ω`. -/
theorem diffContOnCl_closureExtend_of_conjWirtingerDerivL_eq_zero [CompleteSpace F]
    (hΩ : Convex ℝ (Ω : Set ℂ)) {u : CkHolderSpaceOn 1 α Ω F}
    (hu : conjWirtingerDerivL α Ω F u = 0) : DiffContOnCl ℂ u.closureExtend Ω := by
  refine ⟨fun z hz ↦ ?_, u.continuousOn_closureExtend hΩ⟩
  have hd : DifferentiableAt ℝ u.closureExtend z :=
    u.differentiableOn_closureExtend.differentiableAt (Ω.isOpen.mem_nhds hz)
  refine ((differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hd).2 ?_
    ).differentiableWithinAt
  rw [← conjWirtingerDerivL_apply_eq_conjWirtingerDeriv_closureExtend u ⟨z, hz⟩, hu,
    HolderSpace.zero_apply]

/-- The Cauchy–Riemann operator on $`C^{1,\alpha}(\Omega)` commutes with postcomposition by a
continuous complex-linear map {lean}`L`:
$`\partial(L \circ u)/\partial(\operatorname{conj}(z)) = L \circ \partial u/\partial(\operatorname{conj}(z))`.
-/
theorem conjWirtingerDerivL_compLeftL {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : F →L[ℂ] G) (u : CkHolderSpaceOn 1 α Ω F) :
    conjWirtingerDerivL α Ω G (compLeftL (L.restrictScalars ℝ) u) =
      HolderSpace.compLeftL (L.restrictScalars ℝ) (conjWirtingerDerivL α Ω F u) := by
  ext z
  rw [conjWirtingerDerivL_apply _ z (extend_compLeftL_eventuallyEq _ u z.property),
    HolderSpace.compLeftL_apply]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [L.conjWirtingerDeriv_comp_left (u.differentiableAt_extend z.property),
    conjWirtingerDerivL_apply_eq_conjWirtingerDeriv_extend, ContinuousLinearMap.comp_apply]

variable (α Ω F) in
/-- The Wirtinger derivative $`u \mapsto \partial u/\partial z` as a continuous linear map from
$`C^{1,\alpha}(\Omega, F)` to the bounded {lean}`α`-Hölder functions on {lean}`Ω`. It takes the
complex-linear part of the first derivative field and evaluates it at $`1`
({name}`TauCeti.wirtingerOne`). -/
def wirtingerDerivL : CkHolderSpaceOn 1 α Ω F →L[ℝ] HolderSpace α Ω F :=
  HolderSpace.compLeftL (wirtingerOne ∘L
      (continuousMultilinearCurryFin1 ℝ ℂ F).toLinearIsometry.toContinuousLinearMap) ∘L
    iteratedFDerivHolderL

/-- The operator $`\partial/\partial z` on $`C^{1,\alpha}(\Omega)` agrees on {lean}`Ω` with the
Wirtinger derivative of the extension by zero. -/
theorem wirtingerDerivL_apply_eq_wirtingerDeriv_extend (u : CkHolderSpaceOn 1 α Ω F) (z : Ω) :
    wirtingerDerivL α Ω F u z = wirtingerDeriv u.extend z 1 := by
  have h : u.iteratedFDeriv 1 z = _root_.iteratedFDeriv ℝ 1 u.extend z :=
    (u.iteratedFDeriv_extend 1 z).symm
  simp [wirtingerDerivL, h, wirtingerDeriv_apply]

/-- The operator $`\partial/\partial z` on $`C^{1,\alpha}(\Omega)` is determined by the germ at the
evaluation point. -/
theorem wirtingerDerivL_apply (u : CkHolderSpaceOn 1 α Ω F) (z : Ω) {g : ℂ → F}
    (hg : u.extend =ᶠ[𝓝 (z : ℂ)] g) :
    wirtingerDerivL α Ω F u z = wirtingerDeriv g z 1 := by
  rw [wirtingerDerivL_apply_eq_wirtingerDeriv_extend, hg.wirtingerDeriv_eq]

/-- The operator $`\partial/\partial z` on $`C^{1,\alpha}(\Omega)` has operator norm at most one. -/
theorem norm_wirtingerDerivL_le : ‖wirtingerDerivL α Ω F‖ ≤ 1 := by
  have hg : ‖wirtingerOne ∘L
      (continuousMultilinearCurryFin1 ℝ ℂ F).toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    (opNorm_comp_le _ _).trans (by
      simpa using mul_le_mul norm_wirtingerOne_le
        (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _) zero_le_one)
  exact (opNorm_comp_le _ _).trans (by
    simpa using mul_le_mul ((HolderSpace.norm_compLeftL_le _).trans hg)
      norm_iteratedFDerivHolderL_le_one (norm_nonneg _) zero_le_one)

section perturbation

variable (hconv : Convex ℝ (Ω : Set ℂ)) (hα : α ≤ 1)

variable (Ω F) in
/-- The perturbation $`u \mapsto A \partial u/\partial z + B u` of the Cauchy–Riemann operator by
the coefficients $`A, B \in C^{0,\alpha}(\Omega, L)`, with $`L` the space of continuous real-linear
maps from $`F` to $`F`,, on a convex open set {lean}`Ω` and for $`\alpha \le 1`, as a continuous
linear map $`C^{1,\alpha}(\Omega, F) \to C^{0,\alpha}(\Omega, F)`. Convexity and $`\alpha \le 1`
make an element of $`C^{1,\alpha}(\Omega)` an {lean}`α`-Hölder function on {lean}`Ω`
({name}`TauCeti.CkHolderSpaceOn.inclusionSuccL`). -/
def wirtingerPerturbationL (A B : HolderSpace α Ω (F →L[ℝ] F)) :
    CkHolderSpaceOn 1 α Ω F →L[ℝ] HolderSpace α Ω F :=
  (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).compHolder₂ A ∘L wirtingerDerivL α Ω F +
    (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).compHolder₂ B ∘L
      (zeroEquivHolderSpace.toLinearIsometry.toContinuousLinearMap ∘L
        inclusionSuccL (k := 0) hconv hα)

/-- The values of the perturbation $`u \mapsto A \partial u/\partial z + B u`. -/
@[simp]
theorem wirtingerPerturbationL_apply (A B : HolderSpace α Ω (F →L[ℝ] F))
    (u : CkHolderSpaceOn 1 α Ω F) (z : Ω) :
    wirtingerPerturbationL Ω F hconv hα A B u z =
      A z (wirtingerDerivL α Ω F u z) + B z (u z) := by
  simp [wirtingerPerturbationL]

/-- Without coefficients there is no perturbation. -/
@[simp]
theorem wirtingerPerturbationL_zero_zero : wirtingerPerturbationL Ω F hconv hα 0 0 = 0 := by
  ext u z
  simp

/-- The perturbation $`u \mapsto A \partial u/\partial z + B u` has operator norm at most
$`\|A\| + 3 \|B\|`. -/
theorem norm_wirtingerPerturbationL_le (A B : HolderSpace α Ω (F →L[ℝ] F)) :
    ‖wirtingerPerturbationL Ω F hconv hα A B‖ ≤ ‖A‖ + 3 * ‖B‖ := by
  have hA : ‖(ContinuousLinearMap.id ℝ (F →L[ℝ] F)).compHolder₂ A‖ ≤ ‖A‖ :=
    opNorm_le_bound _ (norm_nonneg _) fun g ↦ norm_id_compHolder₂_apply_le A g
  have hB : ‖(ContinuousLinearMap.id ℝ (F →L[ℝ] F)).compHolder₂ B‖ ≤ ‖B‖ :=
    opNorm_le_bound _ (norm_nonneg _) fun g ↦ norm_id_compHolder₂_apply_le B g
  have hI : ‖zeroEquivHolderSpace.toLinearIsometry.toContinuousLinearMap ∘L
      inclusionSuccL (k := 0) (F := F) hconv hα‖ ≤ 3 :=
    (opNorm_comp_le _ _).trans (by
      simpa using mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
        (norm_inclusionSuccL_le hconv hα) (norm_nonneg _) zero_le_one)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (opNorm_comp_le _ _).trans (by
      simpa using mul_le_mul hA norm_wirtingerDerivL_le (norm_nonneg _) (norm_nonneg _))
  · exact (opNorm_comp_le _ _).trans (by
      simpa [mul_comm] using mul_le_mul hB hI (norm_nonneg _) (norm_nonneg _))

/-- The perturbation $`u \mapsto A \partial u/\partial z + B u` depends continuously and linearly on
$`(A, B)`, so it is a $`C^n` function of the coefficients for every {lean}`n`. -/
theorem contDiff_wirtingerPerturbationL {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : HolderSpace α Ω (F →L[ℝ] F) × HolderSpace α Ω (F →L[ℝ] F) ↦
      wirtingerPerturbationL Ω F hconv hα p.1 p.2 :=
  ContDiff.add
    (((ContinuousLinearMap.id ℝ (F →L[ℝ] F)).compHolder₂.contDiff.comp contDiff_fst).clm_comp
      contDiff_const)
    (((ContinuousLinearMap.id ℝ (F →L[ℝ] F)).compHolder₂.contDiff.comp contDiff_snd).clm_comp
      contDiff_const)

/-- *The zero-order perturbation is compact.* On a totally bounded convex open set, with values in a
proper space and for $`\alpha < 1`, the perturbation $`u \mapsto B u`, the case $`A = 0` of
{name}`TauCeti.CkHolderSpaceOn.wirtingerPerturbationL`, is a compact operator
$`C^{1,\alpha}(\Omega, F) \to C^{0,\alpha}(\Omega, F)`: it is multiplication by {lean}`B` after the
compact inclusion $`C^{1,\alpha}(\Omega, F) \to C^{0,\alpha}(\Omega, F)`
({name}`TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionSuccL`). So adding it to a Fredholm
operator keeps the Fredholm property and the index. The first-order part
$`u \mapsto A \partial u/\partial z` is not compact in general. -/
theorem isCompactOperator_wirtingerPerturbationL_zero_left [ProperSpace F]
    (hΩ : TotallyBounded (Ω : Set ℂ)) (hα1 : α < 1) (B : HolderSpace α Ω (F →L[ℝ] F)) :
    IsCompactOperator (wirtingerPerturbationL Ω F hconv hα1.le 0 B) := by
  have h : wirtingerPerturbationL Ω F hconv hα1.le 0 B =
      (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).compHolder₂ B ∘L
        (zeroEquivHolderSpace.toLinearIsometry.toContinuousLinearMap ∘L
          inclusionSuccL (k := 0) hconv hα1.le) :=
    ContinuousLinearMap.ext fun u ↦ HolderSpace.ext fun z ↦ by simp
  rw [h, coe_comp, coe_comp]
  exact ((isCompactOperator_inclusionSuccL hΩ hconv hα1).clm_comp _).clm_comp _

end perturbation

end TauCeti.CkHolderSpaceOn
