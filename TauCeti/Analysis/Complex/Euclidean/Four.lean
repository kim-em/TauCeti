/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.FinCases
import scripts.DocRoles

set_option doc.verso true

/-!
# The real coordinates of $`\mathbb{C}^2`

The $`L^2` product {lean}`WithLp 2 (ℂ × ℂ)` is linearly isometric to Euclidean four-space through
the real coordinates
$`(z, w) \mapsto (\operatorname{Re} z, \operatorname{Im} z, \operatorname{Re} w, \operatorname{Im} w)`.

## Main definitions

* {forward}`TauCeti.complexProdToEuclideanFour`: the linear isometry
  $`\mathbb{C}^2 \simeq \mathbb{R}^4`.
-/

public section

noncomputable section

namespace TauCeti

/-- The linear isometry $`\mathbb{C}^2 \simeq \mathbb{R}^4`,
$`(z, w) \mapsto (\operatorname{Re} z, \operatorname{Im} z, \operatorname{Re} w, \operatorname{Im} w)`,
from the $`L^2` product {lean}`WithLp 2 (ℂ × ℂ)` to Euclidean four-space. It applies
{lean}`Complex.orthonormalBasisOneI.repr` to each factor and then concatenates the two coordinate
vectors along {name}`finSumFinEquiv`. -/
def complexProdToEuclideanFour : WithLp 2 (ℂ × ℂ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (LinearIsometryEquiv.withLpProdCongr 2 Complex.orthonormalBasisOneI.repr
    Complex.orthonormalBasisOneI.repr).trans
    ((PiLp.sumPiLpEquivProdLpPiLp 2 fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ).symm.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv))

@[simp]
theorem complexProdToEuclideanFour_apply (x : WithLp 2 (ℂ × ℂ)) :
    complexProdToEuclideanFour x = WithLp.toLp 2 ![x.fst.re, x.fst.im, x.snd.re, x.snd.im] := by
  ext i
  -- Split `Fin 4` along `finSumFinEquiv`; `simp` does not rewrite with the `castAdd`/`natAdd`
  -- lemmas here, so they are applied with `rw`.
  refine Fin.addCases (m := 2) (n := 2) (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp only [complexProdToEuclideanFour, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply] <;>
    [rw [finSumFinEquiv_symm_apply_castAdd]; rw [finSumFinEquiv_symm_apply_natAdd]] <;>
    fin_cases j <;> simp [Complex.orthonormalBasisOneI_repr_apply]

@[simp]
theorem complexProdToEuclideanFour_symm_apply (y : EuclideanSpace ℝ (Fin 4)) :
    complexProdToEuclideanFour.symm y = WithLp.toLp 2 (⟨y 0, y 1⟩, ⟨y 2, y 3⟩) := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i <;> simp

end TauCeti
