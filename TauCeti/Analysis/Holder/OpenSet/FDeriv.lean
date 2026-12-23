/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Basic
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# The derivative on $`C^{k,\alpha}(\Omega)`

For an open set $`\Omega` of a real normed space $`E`, the Fréchet derivative $`f \mapsto Df` maps
$`C^{k+1,\alpha}(\Omega, F)` to
$`C^{k,\alpha}(\Omega, E \to_{L[\mathbb{R}]} F)` with operator norm at most one
({forward}`TauCeti.CkHolderSpaceOn.fderivL`): the derivative fields of $`Df` are those of $`f` of
positive order, with the last variable separated
({forward}`TauCeti.CkHolderSpaceOn.iteratedFDeriv_fderivL`). This is the counterpart on open sets of
{name}`TauCeti.CkHolderSpace.fderivL` on the whole space.

Conversely the $`C^{k+1,\alpha}(\Omega)` norm is recovered from the derivative:

$`\|f\|_{C^{k+1,\alpha}(\Omega)} = \sup_\Omega \|f\| + \|Df\|_{C^{k,\alpha}(\Omega)}`

({forward}`TauCeti.CkHolderSpaceOn.norm_eq_norm_toBoundedContinuousFunction_add_norm_fderivL`),
since the norm is the sum of the supremum norms of the derivative fields and the Hölder seminorm of
the top one. So for a coefficient $`Z` the operator $`f \mapsto Df + Z f`, such as a connection read
in a chart, controls the $`C^{k+1,\alpha}` norm once its lower order part is controlled.

## Main declarations

* {forward}`TauCeti.CkHolderSpaceOn.fderivL`: the derivative
  $`C^{k+1,\alpha}(\Omega, F) \to C^{k,\alpha}(\Omega, E \to_{L[\mathbb{R}]} F)`, with
  {forward}`TauCeti.CkHolderSpaceOn.fderivL_apply` and the bound
  {forward}`TauCeti.CkHolderSpaceOn.norm_fderivL_le_one`.
* {forward}`TauCeti.CkHolderSpaceOn.norm_eq_norm_toBoundedContinuousFunction_add_norm_fderivL`: the
  norm of $`f` is the supremum norm of $`f` plus the norm of its derivative.
-/

public section

noncomputable section

namespace TauCeti

open TopologicalSpace
open scoped NNReal

namespace CkHolderSpaceOn

variable {k : ℕ} {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The iterated derivatives of $`Df` are the derivative fields of {lean}`f` of one order more, with
the last variable separated. -/
private theorem iteratedFDeriv_fderiv_extend (f : CkHolderSpaceOn (k + 1) α Ω F)
    (i : Fin (k + 1)) (x : Ω) :
    _root_.iteratedFDeriv ℝ i (fderiv ℝ f.extend) x =
      continuousMultilinearCurryRightEquiv' ℝ i E F (f.iteratedFDeriv i.succ x) := by
  rw [← f.iteratedFDeriv_extend]
  -- `i.succ` is `i + 1` by definition; unfold the top derivative through `fderiv`.
  exact ((continuousMultilinearCurryRightEquiv' ℝ i E F).apply_symm_apply _).symm.trans
    (congrArg _ iteratedFDeriv_succ_eq_comp_right.symm)

/-- The {lean}`k`-th derivative of $`Df` on {lean}`Ω` is the top derivative field of {lean}`f`, with
the last variable separated. -/
private theorem iteratedFDeriv_fderiv_extend_last (f : CkHolderSpaceOn (k + 1) α Ω F) :
    (fun x : Ω ↦ _root_.iteratedFDeriv ℝ k (fderiv ℝ f.extend) x) =
      continuousMultilinearCurryRightEquiv' ℝ k E F ∘
        (f.iteratedFDeriv (Fin.last (k + 1)) : Ω → E [×k + 1]→L[ℝ] F) :=
  -- `(Fin.last k).succ` is `Fin.last (k + 1)` by definition.
  funext fun x ↦ iteratedFDeriv_fderiv_extend f (Fin.last k) x

/-- The derivative of $`f \in C^{k+1,\alpha}(\Omega)` as an element of $`C^{k,\alpha}(\Omega)`;
{forward}`fderivL` is its bundled form. -/
private def fderivAux (f : CkHolderSpaceOn (k + 1) α Ω F) :
    CkHolderSpaceOn k α Ω (E →L[ℝ] F) :=
  ofContDiffOn (fderiv ℝ f.extend)
    (f.contDiffOn_extend.fderiv_of_isOpen Ω.isOpen (by norm_cast))
    (fun i hi ↦ ⟨‖f‖, fun x ↦ by
      rw [norm_iteratedFDeriv_fderiv]
      exact f.norm_iteratedFDeriv_extend_le (by omega) x⟩)
    (by
      rw [iteratedFDeriv_fderiv_extend_last]
      exact ((continuousMultilinearCurryRightEquiv' ℝ k E F).isometry.holderWith_comp_iff.mpr
        f.memHolder_iteratedFDeriv.holderWith).memHolder)

private theorem fderivAux_apply (f : CkHolderSpaceOn (k + 1) α Ω F) (x : Ω) :
    fderivAux f x = fderiv ℝ f.extend x := by
  rw [fderivAux, ofContDiffOn_apply]

private theorem iteratedFDeriv_fderivAux (f : CkHolderSpaceOn (k + 1) α Ω F) (i : Fin (k + 1))
    (x : Ω) :
    (fderivAux f).iteratedFDeriv i x =
      continuousMultilinearCurryRightEquiv' ℝ i E F (f.iteratedFDeriv i.succ x) := by
  rw [fderivAux, iteratedFDeriv_ofContDiffOn, iteratedFDeriv_fderiv_extend]

/-- The derivative fields of $`Df` have the supremum norms of the fields of {lean}`f` of one order
more. -/
private theorem norm_iteratedFDeriv_fderivAux (f : CkHolderSpaceOn (k + 1) α Ω F)
    (i : Fin (k + 1)) :
    ‖(fderivAux f).iteratedFDeriv i‖ = ‖f.iteratedFDeriv i.succ‖ := by
  rw [BoundedContinuousFunction.norm_eq_iSup_norm,
    BoundedContinuousFunction.norm_eq_iSup_norm (f.iteratedFDeriv i.succ)]
  congr 1 with x
  rw [iteratedFDeriv_fderivAux, LinearIsometryEquiv.norm_map]

/-- The top derivative field of $`Df` has the Hölder seminorm of the top field of {lean}`f`. -/
private theorem nnHolderNorm_iteratedFDeriv_fderivAux (f : CkHolderSpaceOn (k + 1) α Ω F) :
    nnHolderNorm α ((fderivAux f).iteratedFDeriv (Fin.last k) :
        Ω → E [×k]→L[ℝ] (E →L[ℝ] F)) =
      nnHolderNorm α (f.iteratedFDeriv (Fin.last (k + 1)) : Ω → E [×k + 1]→L[ℝ] F) := by
  have h : ((fderivAux f).iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] (E →L[ℝ] F)) =
      fun x : Ω ↦ _root_.iteratedFDeriv ℝ k (fderiv ℝ f.extend) x := by
    ext1 x
    -- The order `Fin.last k` of the field is `k` by definition.
    exact iteratedFDeriv_ofContDiffOn _ _ _ _ (Fin.last k) x
  rw [h, iteratedFDeriv_fderiv_extend_last, nnHolderNorm, nnHolderNorm,
    (continuousMultilinearCurryRightEquiv' ℝ k E F).isometry.eHolderNorm_comp]

/-- The norm of {lean}`f` is the supremum norm of its order-zero field plus the norm of $`Df`. -/
private theorem norm_eq_norm_iteratedFDeriv_zero_add_norm_fderivAux
    (f : CkHolderSpaceOn (k + 1) α Ω F) :
    ‖f‖ = ‖f.iteratedFDeriv 0‖ + ‖fderivAux f‖ := by
  rw [norm_eq f, norm_eq (fderivAux f), nnHolderNorm_iteratedFDeriv_fderivAux,
    Fin.sum_univ_succ (f := fun i ↦ ‖f.iteratedFDeriv i‖)]
  simp only [norm_iteratedFDeriv_fderivAux]
  ring

variable (k α Ω F) in
/-- *The derivative* $`f \mapsto Df` from $`C^{k+1,\alpha}(\Omega, F)` to
{lean}`CkHolderSpaceOn k α Ω (E →L[ℝ] F)` on an open set {lean}`Ω`, a continuous linear map of
norm at most one: the derivative fields of $`Df` are those of $`f` of positive order. -/
def fderivL : CkHolderSpaceOn (k + 1) α Ω F →L[ℝ] CkHolderSpaceOn k α Ω (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fderivAux
      map_add' f g := ext fun x ↦ by
        rw [fderivAux_apply, coe_add, Pi.add_apply, fderivAux_apply, fderivAux_apply,
          extend_add]
        exact fderiv_add (f.differentiableAt_extend x.property)
          (g.differentiableAt_extend x.property)
      map_smul' c f := ext fun x ↦ by
        rw [fderivAux_apply, coe_smul, Pi.smul_apply, fderivAux_apply, extend_smul,
          RingHom.id_apply]
        exact fderiv_const_smul (f.differentiableAt_extend x.property) c }
    1 fun f ↦ by
      rw [one_mul, norm_eq_norm_iteratedFDeriv_zero_add_norm_fderivAux f]
      exact le_add_of_nonneg_left (norm_nonneg (f.iteratedFDeriv 0))

/-- The values of {forward_lean}`fderivL f` are the Fréchet derivatives of the extension by zero
{lean}`f.extend`; see {forward}`fderivL_apply_eq_fderiv` for any function agreeing with {lean}`f` on
{lean}`Ω`. -/
@[simp]
theorem fderivL_apply (f : CkHolderSpaceOn (k + 1) α Ω F) (x : Ω) :
    fderivL k α Ω F f x = fderiv ℝ f.extend x :=
  fderivAux_apply f x

/-- The values of {forward_lean}`fderivL f` are the Fréchet derivatives of every function {lean}`g`
on {lean}`E` agreeing with {lean}`f` on {lean}`Ω`. -/
theorem fderivL_apply_eq_fderiv (f : CkHolderSpaceOn (k + 1) α Ω F) {g : E → F}
    (hg : ∀ x : Ω, g x = f x) (x : Ω) : fderivL k α Ω F f x = fderiv ℝ g x := by
  rw [fderivL_apply]
  refine (Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds x.property) fun y hy ↦ ?_).fderiv_eq
  rw [f.extend_apply_of_mem hy, hg ⟨y, hy⟩]

/-- The derivative fields of {forward_lean}`fderivL f` are those of {lean}`f` of one order more,
with the last variable separated. -/
@[simp]
theorem iteratedFDeriv_fderivL (f : CkHolderSpaceOn (k + 1) α Ω F) (i : Fin (k + 1)) (x : Ω) :
    (fderivL k α Ω F f).iteratedFDeriv i x =
      continuousMultilinearCurryRightEquiv' ℝ i E F (f.iteratedFDeriv i.succ x) :=
  iteratedFDeriv_fderivAux f i x

/-- The derivative has operator norm at most one. -/
theorem norm_fderivL_le_one : ‖fderivL k α Ω F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- *The norm through the derivative.* The $`C^{k+1,\alpha}(\Omega)` norm of {lean}`f` is the
supremum norm of {lean}`f` plus the $`C^{k,\alpha}(\Omega)` norm of its derivative $`Df`. -/
theorem norm_eq_norm_toBoundedContinuousFunction_add_norm_fderivL
    (f : CkHolderSpaceOn (k + 1) α Ω F) :
    ‖f‖ = ‖f.toBoundedContinuousFunction‖ + ‖fderivL k α Ω F f‖ := by
  rw [norm_toBoundedContinuousFunction]
  exact norm_eq_norm_iteratedFDeriv_zero_add_norm_fderivAux f

end CkHolderSpaceOn

end TauCeti
