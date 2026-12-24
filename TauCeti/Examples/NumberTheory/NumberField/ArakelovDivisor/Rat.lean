/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ArakelovDivisor.HermitianLine
public import TauCeti.NumberTheory.NumberField.ArakelovDivisor.Rat
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for hermitian $`\mathbb{Q}`-lines over $`\mathbb{Q}`

* The divisor $`D = -\log 2 \cdot [\infty]` of $`\mathbb{Q}` gives the line
  $`O(D) = (\mathbb{Z}, 2 |\cdot|)` of degree $`-\log 2`. Half its class is a hermitian
  $`\mathbb{Q}`-line of degree $`-\tfrac{1}{2} \log 2`, and doubling it recovers the class of
  {forward (full := TauCeti.RatArakelovPicardGroupChecks.D)}`D`.
* Since $`\mathbb{Z}` has trivial unit lattice, the rational compactified Picard group of
  $`\mathbb{Q}` is $`\mathbb{R}`: the $`\mathbb{Q}`-linear degree is a bijection, as is the degree
  of $`\operatorname{Pic}^{\mathbb{Z}}` itself.
-/

public section

open NumberField NumberField.InfinitePlace TauCeti TauCeti.ArakelovDivisor
open scoped nonZeroDivisors

namespace TauCeti.RatArakelovPicardGroupChecks

/-- The divisor $`-\log 2 \cdot [\infty]` of $`\mathbb{Q}`, supported at the infinite place. -/
noncomputable abbrev D : ArakelovDivisor ℚ := ArakelovDivisor.ofInfinitePart ℚ fun _ ↦ -Real.log 2

/-- *`O(D)` has the norm `2 |·|`.* -/
example (v : InfinitePlace ℚ)
    (x : ((D.finitePart⁻¹ : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ)) :
    D.hermitianMetric.placeNorm v x = 2 * v x := by
  have hv : v.IsReal := Subsingleton.elim v Rat.infinitePlace ▸ Rat.isReal_infinitePlace
  simp [placeNorm_hermitianMetric, mult, hv, Real.exp_log two_pos]

/-- *Half the class of `(ℤ, 2 |·|)` has degree `-½ log 2`.* -/
example : RatArakelovPicardGroup.degree ℚ ((1 / 2 : ℚ) ⊗ₜ ArakelovPicardGroup.mk ℚ D) =
    -(Real.log 2 / 2) := by
  simp
  ring

/-- Doubling half the class of `(ℤ, 2 |·|)` recovers the class itself. -/
example : (2 : ℚ) • ((1 / 2 : ℚ) ⊗ₜ[ℤ] ArakelovPicardGroup.mk ℚ D) =
    1 ⊗ₜ ArakelovPicardGroup.mk ℚ D := by
  rw [TensorProduct.smul_tmul', smul_eq_mul]
  norm_num

/-- The `ℚ`-linear degree identifies the rational compactified Picard group of `ℚ` with `ℝ`. -/
example : Function.Bijective (RatArakelovPicardGroup.degree ℚ) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun c ↦
    ⟨RatArakelovPicardGroup.ofInfinitePart ℚ fun _ ↦ c, by simp⟩⟩
  obtain ⟨l, rfl⟩ := RatArakelovPicardGroup.ofInfinitePart_surjective x
  have hl : l = 0 := by
    funext v
    simpa [Subsingleton.elim v default] using hx
  rw [hl, map_zero]

end TauCeti.RatArakelovPicardGroupChecks
