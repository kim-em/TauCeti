/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Annulus
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The boundary Maslov index on the disc

Let $`E` be a complex normed space. A bundle pair $`(E, F)` over the closed unit disc $`D` is a
complex vector bundle over $`D` together with a maximal totally real subbundle $`F` of its
restriction to the boundary circle, that is, a totally real subbundle whose real rank is the complex
rank of the bundle. Every complex bundle over $`D` is trivial, and in a trivialization $`D \times E`
the subbundle $`F` is a loop $`\Lambda` of maximal totally real subspaces of $`E`
({name}`TauCeti.TotallyRealLoop`), parametrized by $`t \mapsto e^{2\pi i t}`. The boundary Maslov
index $`\mu(E, F)` is the Maslov index $`\mu(\Lambda)` of that loop (McDuff--Salamon, Theorem
C.3.6). This file proves the properties that make this a well-defined invariant with the expected
axioms on the disc.

* *Independence of the trivialization.* Two trivializations differ by a continuous map
  $`B : D \to \operatorname{GL}(E)`, and the loop read in the second trivialization is
  $`t \mapsto B(e^{2\pi i t})(\Lambda(t))`. Its Maslov index is $`\mu(\Lambda)`
  ({forward}`TauCeti.TotallyRealLoop.maslovIndex_map_of_continuousOn_closedBall`). This is the case
  $`r = 0` of the loop formula on the annulus $`r \le \|z\| \le 1`
  ({name}`TauCeti.TotallyRealLoop.maslovIndex_map_add_maslovIndex_map_symm_of_continuousOn_annulus`),
  whose inner circle degenerates to the centre, where $`B` is constant. Equivalently, by the product
  formula $`\mu(B \Lambda) = \mu(\Lambda) + 2 \deg(\det B)`
  ({name}`TauCeti.TotallyRealLoop.maslovIndex_map`) it suffices that the loop of normalized
  determinants of $`B` along the boundary has degree zero, and it is null-homotopic through the
  loops $`t \mapsto \det B(s e^{2\pi i t})`, $`s \in [0, 1]`. The general statement behind it is
  that the Maslov index of $`B \Lambda` only depends on the free homotopy class of the loop $`B` of
  automorphisms ({name}`TauCeti.TotallyRealLoop.maslovIndex_map_eq_of_homotopy`).
* *Normalization.* On $`E = \mathbb{C}` with the real line $`\mathbb{R} \subseteq \mathbb{C}`
  ({name}`TauCeti.isMaximalTotallyReal_span_one`), the loop
  $`\theta \mapsto e^{ik\theta/2} \mathbb{R}`, $`\theta = 2\pi t`, is the $`k`-fold half-turn
  {name}`TauCeti.TotallyRealLoop.rotationZPow` and has Maslov index $`k`; in rank $`n` the $`k`-fold
  half-turn has index $`k n` ({name}`TauCeti.TotallyRealLoop.maslovIndex_rotationZPow`).
* *Orientation.* Reversing the orientation of the boundary circle reverses the loop
  ({name}`TauCeti.TotallyRealLoop.symm`) and negates the index
  ({name}`TauCeti.TotallyRealLoop.maslovIndex_symm`), so $`e^{-ik\theta/2} \mathbb{R}` has index
  $`-k`.
* *Additivity* under direct sums is {name}`TauCeti.TotallyRealLoop.maslovIndex_prod`, and
  *naturality* under a constant change of frame is
  {name}`TauCeti.TotallyRealLoop.maslovIndex_map_const`.

The definition of $`\mu(E, F)` for bundle pairs over general compact surfaces with boundary, as the
first Chern number of the doubled bundle, and its loop formula as a sum over boundary circles are
not treated here.

## Main declarations

* {forward}`TauCeti.TotallyRealLoop.maslovIndex_map_of_continuousOn_closedBall`: moving a loop by
  the boundary values of a continuous map from the closed disc to the automorphisms preserves the
  Maslov index.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix C.3, Theorems C.3.5 and C.3.6 (the boundary
  Maslov index of a bundle pair, its axioms, and its computation in a trivialization).
-/

public section

open Metric Module Real
open scoped unitInterval

namespace TauCeti

namespace TotallyRealLoop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Λ : TotallyRealLoop E)

/-- *Independence of the trivialization on the disc.* Let {lean}`B` be a continuous map from the
closed unit disc to the complex-linear automorphisms of {lean}`E`, and $`b(t) = B(e^{2\pi i t})` its
loop of boundary values. Moving a loop of maximal totally real subspaces by {lean}`b` does not
change its Maslov index: the loop of determinants of {lean}`b` extends over the disc, so it has
degree zero. -/
theorem maslovIndex_map_of_continuousOn_closedBall (B : ℂ → E ≃L[ℂ] E)
    (hB : ContinuousOn (fun z => (B z : E →L[ℂ] E)) (closedBall 0 1))
    (b : I → E ≃L[ℂ] E) (hb : Continuous fun t => (b t : E →L[ℂ] E)) (hb01 : b 0 = b 1)
    (hbB : ∀ t, b t = B (Circle.expLoop t)) :
    (Λ.map b hb hb01).maslovIndex = Λ.maslovIndex := by
  have h := Λ.maslovIndex_map_add_maslovIndex_map_symm_of_continuousOn_annulus Λ le_rfl zero_le_one
    B (hB.mono Set.sdiff_subset) b hb hb01 (fun t => by simp [hbB]) (fun _ => B 0) continuous_const
    rfl fun t => by simp
  rw [maslovIndex_symm, maslovIndex_symm, maslovIndex_map_const] at h
  omega

/-! ### Checks -/

/-- The convention witness: the half-turn `θ ↦ e^{iθ/2} ℝ` of the real line in `ℂ` has Maslov
index `1`, not `1 / 2`. -/
example : (rotation isMaximalTotallyReal_span_one).maslovIndex = 1 := by
  simp

/-- The normalization `μ(ℂ, e^{ikθ/2} ℝ) = k` on the disc, for every integer `k`. -/
example (k : ℤ) : (rotationZPow isMaximalTotallyReal_span_one k).maslovIndex = k := by
  simp

/-- Orientation: traversed backwards, the loop `e^{ikθ/2} ℝ` has Maslov index `-k`. -/
example (k : ℤ) : (rotationZPow isMaximalTotallyReal_span_one k).symm.maslovIndex = -k := by
  simp

/-- Additivity: `(ℂ², ℝ ⊕ e^{iθ} ℝ)` has Maslov index `0 + 2 = 2`. -/
example :
    ((const isMaximalTotallyReal_span_one).prod
      (rotationZPow isMaximalTotallyReal_span_one 2)).maslovIndex = 2 := by
  simp

/-- The extension hypothesis of `maslovIndex_map_of_continuousOn_closedBall` cannot be dropped:
multiplication by `z` on the boundary circle, which does not extend over the disc as a family of
automorphisms since `z` vanishes at the centre, adds `2` to the Maslov index of `e^{ikθ/2} ℝ`. -/
example (k : ℤ) :
    ((rotationZPow isMaximalTotallyReal_span_one k).map
      (fun t => ContinuousLinearEquiv.smulLeft
        (Units.mk0 (Circle.expLoop t : ℂ) (Circle.coe_ne_zero _)))
      (by
        have h (t : I) : ((ContinuousLinearEquiv.smulLeft
            (Units.mk0 (Circle.expLoop t : ℂ) (Circle.coe_ne_zero _)) : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) =
            (Circle.expLoop t : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
          ext
          simp
        simp_rw [h]
        fun_prop)
      (by simp)).maslovIndex = k + 2 := by
  rw [maslovIndex_map _ _ _ _ (Circle.expLoop) fun t => ?_, Circle.degree_expLoop]
  · simp
  · simp [Complex.norm_exp]

end TotallyRealLoop

end TauCeti
