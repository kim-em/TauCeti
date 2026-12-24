/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Distance
import scripts.DocRoles

set_option doc.verso true

/-!
# The proper action of $`\operatorname{PSL}(2, \mathbb{C})` on hyperbolic three-space

The Möbius action of $`\operatorname{SL}(2, \mathbb{C})` on hyperbolic three-space $`\mathbb{H}^3` =
{lean}`TauCeti.UpperHalfSpace ℂ` is jointly continuous, and it is proper: the orbit map
{lean}`fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ A • (TauCeti.UpperHalfSpace.basePoint : TauCeti.UpperHalfSpace ℂ)`
at the base point $`(0, 1)` is a proper map. The reason is the distance formula

$`\cosh(\operatorname{dist}(A \cdot \operatorname{basePoint}, \operatorname{basePoint})) = (|a|^2 + |b|^2 + |c|^2 + |d|^2) / 2`

for $`A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}`
({forward}`TauCeti.UpperHalfSpace.cosh_dist_smul_basePoint`), so the matrices carrying the base
point into a bounded set have bounded entries. Both properties descend to
$`\operatorname{PSL}(2, \mathbb{C})` along the open quotient map
$`\operatorname{SL}(2, \mathbb{C}) \to \operatorname{PSL}(2, \mathbb{C})`.

Properness of the action is what makes discrete subgroups of $`\operatorname{PSL}(2, \mathbb{C})`,
the Kleinian groups, act properly discontinuously on $`\mathbb{H}^3`; it is the three-dimensional
counterpart of Mathlib's {name}`UpperHalfPlane.instProperSMul` for
$`\operatorname{SL}(2, \mathbb{R})` acting on the upper half-plane.

## Main results

* {name}`ContinuousSMul` for $`\operatorname{SL}(2, \mathbb{C})` acting on
  {lean}`TauCeti.UpperHalfSpace ℂ` and {name}`ContinuousSMul` for
  $`\operatorname{PSL}(2, \mathbb{C})` acting on {lean}`TauCeti.UpperHalfSpace ℂ`: the Möbius action
  is jointly continuous.
* {forward}`TauCeti.UpperHalfSpace.cosh_dist_smul_basePoint`: the displacement of the base point by
  $`A` in terms of the entries of $`A`.
* {forward}`TauCeti.UpperHalfSpace.isProperMap_smul_basePoint`,
  {forward}`TauCeti.UpperHalfSpace.isProperMap_psl_smul_basePoint`: the orbit maps at the base point
  are proper.
* {name}`ProperSMul` for $`\operatorname{SL}(2, \mathbb{C})` acting on
  {lean}`TauCeti.UpperHalfSpace ℂ` and {name}`ProperSMul` for $`\operatorname{PSL}(2, \mathbb{C})`
  acting on {lean}`TauCeti.UpperHalfSpace ℂ`: the Möbius action is proper.

## References

* J. Elstrodt, F. Grunewald, J. Mennicke, _Groups Acting on Hyperbolic Space_, Springer (1998),
  Chapter 1, Proposition 1.6 (the distance formula $`2 \cosh d(j, A j) = \|A\|^2`) and §2.1
  (discrete subgroups of $`\operatorname{PSL}(2, \mathbb{C})` act properly discontinuously on
  $`\mathbb{H}^3`).
-/

public section

noncomputable section

open Matrix ComplexConjugate Real
open scoped MatrixGroups

namespace TauCeti.UpperHalfSpace

/-- The denominator of the Möbius action depends continuously on the matrix and the point. -/
@[fun_prop]
theorem continuous_denom : Continuous fun p : SL(2, ℂ) × UpperHalfSpace ℂ ↦ denom p.1 p.2 := by
  simp only [denom_def]
  fun_prop

/-- The Möbius action of $`\operatorname{SL}(2, \mathbb{C})` on $`\mathbb{H}^3` is jointly
continuous: the coordinates of $`A \cdot p` are rational functions of the entries of $`A` and the
coordinates of $`p`, with nonvanishing denominator {forward_lean}`denom A p`. -/
instance : ContinuousSMul SL(2, ℂ) (UpperHalfSpace ℂ) where
  continuous_smul := by
    rw [isOpenEmbedding_coe.isInducing.continuous_iff]
    have hJ0 (q : SL(2, ℂ) × UpperHalfSpace ℂ) : (denom q.1 q.2 : ℂ) ≠ 0 := by
      exact_mod_cast denom_ne_zero q.1 q.2
    have hfun : (coe ∘ fun q : SL(2, ℂ) × UpperHalfSpace ℂ ↦ q.1 • q.2) = fun q ↦
        WithLp.toLp 2
          (((q.1 • q.2 : UpperHalfSpace ℂ) : WithLp 2 (ℂ × ℝ)).fst, height (q.1 • q.2)) :=
      funext fun q ↦ (WithLp.ext_iff 2).2 <| Prod.ext rfl (snd_coe _)
    rw [hfun]
    simp only [fst_smul, height_smul]
    fun_prop (disch := first | exact hJ0 | exact fun q ↦ denom_ne_zero q.1 q.2)

/-- The Möbius action of $`\operatorname{PSL}(2, \mathbb{C})` on $`\mathbb{H}^3` is jointly
continuous, since that of $`\operatorname{SL}(2, \mathbb{C})` is and
$`\operatorname{SL}(2, \mathbb{C}) \to \operatorname{PSL}(2, \mathbb{C})` is an open quotient map.
-/
instance : ContinuousSMul PSL(2, ℂ) (UpperHalfSpace ℂ) where
  continuous_smul := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    exact continuous_smul (M := SL(2, ℂ)) (X := UpperHalfSpace ℂ)

/-- *The displacement of the base point.* For $`A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}` in
$`\operatorname{SL}(2, \mathbb{C})`,
$`\cosh(\operatorname{dist}(A \cdot \operatorname{basePoint}, \operatorname{basePoint})) = (|a|^2 + |b|^2 + |c|^2 + |d|^2) / 2`.
This is the analogue of
{name (scope := "TauCeti.Analysis.Complex.UpperHalfPlane.Displacement")}`Matrix.SpecialLinearGroup.cosh_dist_smul_I`
for the upper half-plane. -/
theorem cosh_dist_smul_basePoint (A : SL(2, ℂ)) :
    cosh (dist (A • (basePoint : UpperHalfSpace ℂ)) basePoint) =
      (‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2) / 2 := by
  -- Lagrange's identity
  -- `|b conj d + a conj c|² + |a d - b c|² = (|a|² + |b|²)(|c|² + |d|²)`, with `a d - b c = 1`
  have hL : Complex.normSq (A 0 1 * conj (A 1 1) + A 0 0 * conj (A 1 0)) + 1 =
      (Complex.normSq (A 0 0) + Complex.normSq (A 0 1)) *
        (Complex.normSq (A 1 1) + Complex.normSq (A 1 0)) := by
    have hdet := A.det_coe
    rw [det_fin_two] at hdet
    generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d at hdet ⊢
    rw [← Complex.normSq_one, ← hdet]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.add_im,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  have hJ : denom A basePoint = Complex.normSq (A 1 1) + Complex.normSq (A 1 0) := by
    simp [denom_def]
  have hJpos := denom_pos A basePoint
  rw [hJ] at hJpos
  rw [cosh_dist, WithLp.prod_dist_eq_of_L2, sq_sqrt (by positivity)]
  simp only [height_smul, height_basePoint, hJ, fst_smul, coe_basePoint, WithLp.toLp_fst,
    WithLp.toLp_snd, snd_coe, Complex.sq_norm, Complex.dist_eq, Real.dist_eq, mul_zero, zero_add,
    one_pow, Complex.ofReal_one, mul_one, sub_zero, sq_abs, Complex.normSq_div,
    Complex.normSq_ofReal]
  rw [eq_sub_of_add_eq hL]
  field_simp
  ring

/-- *The orbit map at the base point is proper.* If
{forward_lean}`(A : SL(2, ℂ)) • (basePoint : UpperHalfSpace ℂ)` lies in a compact set
$`K \subseteq \mathbb{H}^3`, then
$`\cosh(\operatorname{dist}(A \cdot \operatorname{basePoint}, \operatorname{basePoint}))` is
bounded, so by {name}`cosh_dist_smul_basePoint` the entries of $`A` are bounded. -/
theorem isProperMap_smul_basePoint :
    IsProperMap fun A : SL(2, ℂ) ↦ A • (basePoint : UpperHalfSpace ℂ) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨by fun_prop, fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall basePoint
  have hbox : IsCompact ((↑) ⁻¹' Set.pi Set.univ fun _ : Fin 2 ↦
      Set.pi Set.univ fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) √(2 * cosh R) : Set SL(2, ℂ)) :=
    SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)
  refine hbox.of_isClosed_subset (hK.isClosed.preimage (by fun_prop)) fun A hA i _ k _ ↦ ?_
  have hcosh : cosh (dist (A • (basePoint : UpperHalfSpace ℂ)) basePoint) ≤ cosh R := by
    rw [cosh_le_cosh, abs_of_nonneg dist_nonneg]
    exact (hR hA).trans (le_abs_self R)
  rw [cosh_dist_smul_basePoint] at hcosh
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_sqrt_of_sq_le ?_
  fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    nlinarith [sq_nonneg ‖A 0 0‖, sq_nonneg ‖A 0 1‖, sq_nonneg ‖A 1 0‖, sq_nonneg ‖A 1 1‖]

/-- The Möbius action of $`\operatorname{SL}(2, \mathbb{C})` on $`\mathbb{H}^3` is proper. -/
instance : ProperSMul SL(2, ℂ) (UpperHalfSpace ℂ) :=
  MulAction.properSMul_of_proper_orbitMap isProperMap_smul_basePoint

/-- The orbit map {lean}`fun g : PSL(2, ℂ) ↦ g • (basePoint : UpperHalfSpace ℂ)` of
$`\operatorname{PSL}(2, \mathbb{C})` is proper, since its composite with the quotient map
$`\operatorname{SL}(2, \mathbb{C}) \to \operatorname{PSL}(2, \mathbb{C})` is the proper orbit map of
$`\operatorname{SL}(2, \mathbb{C})`. -/
theorem isProperMap_psl_smul_basePoint :
    IsProperMap fun g : PSL(2, ℂ) ↦ g • (basePoint : UpperHalfSpace ℂ) :=
  isProperMap_of_comp_of_surj QuotientGroup.continuous_mk (by fun_prop) isProperMap_smul_basePoint
    QuotientGroup.mk_surjective

/-- The Möbius action of $`\operatorname{PSL}(2, \mathbb{C})` on $`\mathbb{H}^3` is proper. -/
instance : ProperSMul PSL(2, ℂ) (UpperHalfSpace ℂ) :=
  MulAction.properSMul_of_proper_orbitMap isProperMap_psl_smul_basePoint

end TauCeti.UpperHalfSpace
