/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.Euclidean.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex plane as the Euclidean product $`\mathbb{R} \times \mathbb{R}`

The complex plane is linearly isometric to the $`L^2` product {lean}`WithLp 2 (ℝ × ℝ)`, the model
space {forward_lean}`WithLp 2 (ℝ × E)` with $`E = \mathbb{R}` on which Lipschitz boundary charts,
traces and the flat Sobolev theory are stated. {name}`Complex.equivRealProdL2`, from
{module}`TauCeti.Analysis.Complex.Euclidean.Prod`, reads the coordinates in the order
{forward_lean (ns := Complex)}`(re z, im z)`, while {forward}`Complex.equivRealProdL2Swap` reads
them in the order {forward_lean (ns := Complex)}`(im z, re z)`, so that the normal coordinate
$`\operatorname{im} z` of the upper half-plane comes first, as in the model space.

Both are linear isometries between finite-dimensional real inner product spaces, so they and their
inverses preserve the volume measure:
{forward_lean (ns := Complex)}`equivRealProdL2.measurePreserving` and
{forward_lean (ns := Complex)}`equivRealProdL2Swap.symm.measurePreserving` are instances of
Mathlib's {name}`LinearIsometryEquiv.measurePreserving`. The volume of $`\mathbb{C}` is the measure
of its real inner product space structure, so Lebesgue integrals, $`L^p` seminorms, weak derivatives
and Lipschitz domains transport through these equivalences with the generic lemmas for
measure-preserving maps and affine isometries.

## Main declarations

* {forward}`Complex.equivRealProdL2Swap`: the linear isometry $`z \mapsto (im z, re z)`.
-/

public section

noncomputable section

namespace Complex

/-- The complex plane as the Euclidean product with the normal coordinate first: the linear isometry
$`z \mapsto (im z, re z)` from $`\mathbb{C}` to the $`L^2` product {lean}`WithLp 2 (ℝ × ℝ)`. It
takes the upper half-plane {lean}`{z : ℂ | 0 < im z}` to the region
{lean}`{x : WithLp 2 (ℝ × ℝ) | 0 < x.fst}` above the graph of zero. -/
def equivRealProdL2Swap : ℂ ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
  equivRealProdL2.trans (LinearIsometryEquiv.withLpProdComm 2 ℝ ℝ ℝ)

@[simp]
theorem equivRealProdL2Swap_apply (z : ℂ) :
    equivRealProdL2Swap z = WithLp.toLp 2 (z.im, z.re) := by
  simp [equivRealProdL2Swap]

@[simp]
theorem equivRealProdL2Swap_symm_apply (x : WithLp 2 (ℝ × ℝ)) :
    equivRealProdL2Swap.symm x = ⟨x.snd, x.fst⟩ := by
  apply Complex.ext <;> simp [equivRealProdL2Swap]

end Complex
