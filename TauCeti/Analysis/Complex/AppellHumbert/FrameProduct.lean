/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.RiemannRelation
public import TauCeti.Analysis.Complex.AppellHumbert.StarDotProduct
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Topology.Algebra.Module.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Theta products along a tight frame

Let the rows $`r(i)` of a matrix $`A`, a {name}`Matrix` indexed by $`\iota` and $`n` with entries in
$`\mathbb{C}` form a scaled tight frame with weights $`m(i)`:
$`c \cdot (A^{\mathsf{H}} \cdot \operatorname{diagonal}(m) \cdot A) = 1`. Then the standard
Hermitian form $`u^* z` on $`\mathbb{C}^n` is the sum of the pull-backs along the rows of the
one-variable forms $`c \cdot m(i) \cdot (\operatorname{conj}(x) \cdot y)`. So the rows are a Riemann
tuple, and a product of one-variable theta functions of degrees $`m(i)` along the rows is a theta
function for the standard form. When both sides use canonical semicharacters, defined by a common
scalar endomorphism, the semicharacters match automatically.

## Main results

* {forward}`TauCeti.AppellHumbertData.prod_mulVec_mem_thetaSpace_of_tightFrame`: theta products
  along a scaled tight frame, through
  {name}`TauCeti.IsRiemannTuple.prod_mem_thetaSpace_of_semichar_eq_circleExp`.

The weighted frame identity is
{name}`Matrix.star_dotProduct_eq_sum_of_smul_conjTranspose_mul_diagonal_mul_eq_one`. It and the
product statement correspond to the source's lemma summing the pull-backs of the forms along the
resolution linear forms and the source's lemma on the shifted product of theta functions for lattice
elements in [lsernau/grh-lean][tight-frames] (Apache 2.0, Copyright 2026 Anthropic, PBC). Adapted
from TauCetiProject/TauCeti#50680 by sqrt-of-2.

[tight-frames]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Derivatives/Vacuum/TightFrames.lean
-/

public section

open Complex Finset Matrix
open scoped Real ComplexConjugate

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {K : Type*} [Fintype K]

namespace AppellHumbertData

/-- *Theta products along a scaled tight frame.* Pull back one-variable theta functions of degrees
$`m(i)` along the rows of {lean}`A`, where
$`c \cdot (A^{\mathsf{H}} \cdot \operatorname{diagonal}(m) \cdot A) = 1` and the one-variable form
is $`c \cdot (\operatorname{conj}(x) \cdot y)`. If the rows carry the periods into the one-variable
period subgroup, and both sides use the canonical semicharacters for multiplication by {lean}`a`,
the product is a theta function for the standard form $`u^* z`. -/
theorem prod_mulVec_mem_thetaSpace_of_tightFrame {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq ι] [DecidableEq n] {L : Submodule ℤ (n → ℂ)} {M : Submodule ℤ ℂ}
    (D : AppellHumbertData L) (E : AppellHumbertData M) (A : Matrix ι n ℂ)
    (m : ι → ℕ) (c a : ℂ) {f : ι → ℂ → ℂ} (hf : ∀ i, f i ∈ (m i • E).thetaSpace)
    (hL : ∀ i, ∀ l ∈ L, (A *ᵥ l) i ∈ M)
    (hA : c • (Aᴴ * diagonal (fun i ↦ (m i : ℂ)) * A) = 1)
    (hD : D.form = Fock.starDotProductForm n)
    (hE : ∀ x y, E.form x y = c * (conj x * y))
    (hχD : ∀ l : L, D.semichar l = Circle.exp (π * D.riemannForm l (a • (l : n → ℂ))))
    (hχE : ∀ l : M, E.semichar l = Circle.exp (π * E.riemannForm l (a * (l : ℂ)))) :
    (fun z ↦ ∏ i, f i ((A *ᵥ z) i)) ∈ D.thetaSpace := by
  -- The rows of `A` as continuous linear functionals.
  let r (i : ι) : (n → ℂ) →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp A.mulVecCLM
  have htuple : IsRiemannTuple (fun i ↦ (m i • E).form) D.form r 0 := by
    refine ⟨fun x y ↦ ?_, fun _ ↦ by simp⟩
    simp only [form_nsmul, _root_.smul_apply, hE, hD, Fock.starDotProductForm_apply, r,
      ContinuousLinearMap.coe_comp, Function.comp_apply, Matrix.mulVecCLM_apply,
      ContinuousLinearMap.proj_apply,
      star_dotProduct_eq_sum_of_smul_conjTranspose_mul_diagonal_mul_eq_one hA x y]
    exact sum_congr rfl fun i _ ↦ by rw [nsmul_eq_mul, Complex.star_def]; ring
  have h := htuple.prod_mem_thetaSpace_of_semichar_eq_circleExp
    (fun i l hl ↦ by simpa [r] using hL i l hl)
    (a • ContinuousLinearMap.id ℂ _) (fun _ ↦ a • ContinuousLinearMap.id ℂ _)
    (fun i l _ ↦ by simp) (by simpa using hχD) (fun i l ↦ ?_) hf
  · simpa [r] using h
  · rw [semichar_nsmul, Pi.pow_apply, hχE, ← Circle.exp_nsmul]
    simp [smul_eq_mul, nsmul_eq_mul, mul_left_comm, r]

end AppellHumbertData

end TauCeti
