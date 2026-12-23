/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.ContDiff
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection
import TauCeti.Algebra.Star.Pi
import TauCeti.Analysis.Calculus.ContDiff.Star
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.Topology.Algebra.Star.RealModule
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth local sections of the isotropic orbit

Let $`\mathbb{k}` be $`\mathbb{R}` or $`\mathbb{C}` and $`J` a Hermitian matrix over $`\mathbb{k}`,
with the form $`\langle x, y\rangle = \operatorname{star}(x) \cdot J y` and unitary group $`U(J)`
given by {forward_lean}`Matrix.unitaryGroupOf J`. A vector $`x` is isotropic if
$`\langle x, x\rangle = 0`. This file shows that $`U(J)` carries an isotropic vector to the nearby
isotropic vectors by elements depending real-analytically, in particular smoothly, on the target:
the orbit map $`g \mapsto g y_0` of an isotropic vector $`y_0` has local sections over the isotropic
vectors whose matrix entries are smooth functions of the real coordinates of the target vector.

* If $`y_0` is isotropic and $`\langle y_0, x_0\rangle \ne 0`, there are an open neighbourhood $`N`
  of $`x_0` and a map $`g` from $`\mathbb{k}^n` to $`U(J)`, whose matrix entries are real-analytic
  on $`N`, with $`g(x) y_0 = x` for every isotropic $`x \in N`
  ({forward}`Matrix.unitaryGroupOf.exists_contDiffOn_mulVec_eq_of_dotProduct_mulVec_ne_zero`).
* If $`J x_0 \ne 0`, that is $`x_0` is not in the radical of the form (for instance $`J` invertible
  and $`x_0 \ne 0`), the same holds with $`g(x) x_0 = x`
  ({forward}`Matrix.unitaryGroupOf.exists_contDiffOn_mulVec_eq_of_mulVec_ne_zero`). This has content
  only for isotropic $`x_0`.

Neither statement assumes that $`x_0` is isotropic: if it is not, a neighbourhood of $`x_0` contains
no isotropic vector and the constant map $`1` is a section.

For the first statement and isotropic $`x_0`, the section $`g(x)` is the admissible transvection
{name}`Matrix.unitaryGroupOf.orbitSection` along $`x - y_0` with parameter
$`(\langle x, y_0\rangle - \langle x, x\rangle / 2)^{-1}`. It lies in $`U(J)` for every $`x`. Where
the denominator $`\langle x, y_0\rangle - \langle x, x\rangle / 2` is nonzero, it is a
quasi-reflection whose entries are rational functions of the coordinates of $`x` and their
conjugates; at a zero denominator the section is the identity. It sends $`y_0` to every isotropic
$`x` at which that denominator does not vanish. For the second statement, when $`x_0` is isotropic,
{name}`Matrix.exists_comp_dotProduct_mulVec_eq_zero_and_eq_one` supplies an isotropic partner $`y_0`
with $`\langle y_0, x_0\rangle \ne 0`; it gives a section $`g` carrying $`y_0`, and
$`x \mapsto g(x) g(x_0)^{-1}` carries $`x_0`.

Smoothness uses the entrywise matrix norm (the scoped instance {name}`Matrix.normedAddCommGroup` of
the namespace Matrix.Norms.Elementwise); entrywise regularity is also available for the explicit
section. The results hold more generally over a normed field with a normed real algebra structure
and a continuous, real-linear involution.

## Main results

* {forward}`Matrix.unitaryGroupOf.contDiffOn_orbitSection_apply`: the entries of the orbit section
  are real-analytic where
  $`\langle x, y_0\rangle - (\langle x, x\rangle + \langle y_0, y_0\rangle) / 2 \ne 0`.
* {forward}`Matrix.unitaryGroupOf.exists_contDiffOn_mulVec_eq_of_dotProduct_mulVec_ne_zero`: smooth
  local sections of the map $`g \mapsto g y_0`, for isotropic $`y_0`, over the isotropic vectors
  near a vector $`x_0` with $`\langle y_0, x_0\rangle \ne 0`.
* {forward}`Matrix.unitaryGroupOf.exists_contDiffOn_mulVec_eq_of_mulVec_ne_zero`: smooth local
  sections of the map $`g \mapsto g x_0` over the isotropic vectors near a vector $`x_0` with
  $`J x_0 \ne 0`.

## Attribution

The statements follow the source's lemma carrying isotropic vectors by smooth sections and the
source's lemma on smooth sections eventually carrying a fixed vector of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[src/Lib/Adelic/Witt/SmoothWitt.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Adelic/Witt/SmoothWitt.lean),
which construct such sections over $`\mathbb{C}` from quasi-reflections and Eichler maps. Here the
first statement uses a single admissible transvection with a parameter adapted to the target vector
over $`\mathbb{R}` or $`\mathbb{C}`; when $`x_0` is isotropic the fixed-source statement uses the
product $`g(x) g(x_0)^{-1}`.

## References

* J. Dieudonné, _La géométrie des groupes classiques_, Ergebnisse der Mathematik 5, Springer (1955),
  for Witt's extension theorem for Hermitian forms, of which these are smooth local forms for one
  isotropic vector.
-/

public section

open scoped ContDiff Matrix.Norms.Elementwise

namespace Matrix.unitaryGroupOf

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [StarRing 𝕜]
  [ContinuousStar 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n 𝕜}

local instance : CharZero 𝕜 := Algebra.charZero_of_charZero ℝ 𝕜

local instance : StarModule ℝ 𝕜 := ContinuousStar.starModule_real

omit [DecidableEq n] in
/-- The denominator
$`x \mapsto \langle x, y\rangle - (\langle x, x\rangle + \langle y, y\rangle) / 2` of the orbit
section is a real-analytic function of $`x`. -/
private theorem contDiff_dotProduct_sub_half_dotProduct (y : n → 𝕜) :
    ContDiff ℝ ω fun x : n → 𝕜 =>
      star x ⬝ᵥ J *ᵥ y - (star x ⬝ᵥ J *ᵥ x + star y ⬝ᵥ J *ᵥ y) / 2 := by
  exact (contDiff_id.star.dotProduct contDiff_const).sub
    (((contDiff_id.star.dotProduct (contDiff_const.matrix_mulVec contDiff_id)).add
      contDiff_const).div_const 2)

/-- *The orbit section is real-analytic.* For Hermitian {lean}`J` and any {lean}`y₀`, the entries of
the orbit section $`x \mapsto` {name}`Matrix.unitaryGroupOf.orbitSection` applied to {lean}`hJ`,
{lean}`y₀` and $`x` are real-analytic functions of {lean}`x` on the open set where
$`\langle x, y_0\rangle - (\langle x, x\rangle + \langle y_0, y_0\rangle) / 2 \ne 0`. -/
theorem contDiffOn_orbitSection_apply (hJ : J.IsHermitian) (y₀ : n → 𝕜) (i j : n) :
    ContDiffOn ℝ ω (fun x => ((orbitSection hJ y₀ x : GL n 𝕜) : Matrix n n 𝕜) i j)
      {x | star x ⬝ᵥ J *ᵥ y₀ - (star x ⬝ᵥ J *ᵥ x + star y₀ ⬝ᵥ J *ᵥ y₀) / 2 ≠ 0} := by
  simp only [val_orbitSection, unitaryTransvection_def, Matrix.add_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, TauCeti.starRingEnd_comp_eq_star]
  refine contDiffOn_const.add
    (((contDiff_dotProduct_sub_half_dotProduct y₀).contDiffOn.inv fun x hx => hx).mul ?_)
  simp only [vecMul, dotProduct, Pi.star_apply, Pi.sub_apply]
  fun_prop

/-- The orbit section is real-analytic as a matrix-valued function on its nonvanishing locus. -/
theorem contDiffOn_orbitSection (hJ : J.IsHermitian) (y₀ : n → 𝕜) :
    ContDiffOn ℝ ω (fun x => ((orbitSection hJ y₀ x : GL n 𝕜) : Matrix n n 𝕜))
      {x | star x ⬝ᵥ J *ᵥ y₀ - (star x ⬝ᵥ J *ᵥ x + star y₀ ⬝ᵥ J *ᵥ y₀) / 2 ≠ 0} :=
  contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => contDiffOn_orbitSection_apply hJ y₀ i j

/-- Near a non-isotropic vector there are no isotropic vectors, so the constant map $`1` satisfies
the section property over the isotropic vectors there, for any vector {lean}`y`, vacuously. -/
private theorem exists_contDiffOn_mulVec_eq_of_ne_zero {x₀ : n → 𝕜}
    (hx₀ : star x₀ ⬝ᵥ J *ᵥ x₀ ≠ 0) (y : n → 𝕜) :
    ∃ N, IsOpen N ∧ x₀ ∈ N ∧ ∃ g : (n → 𝕜) → unitaryGroupOf J,
      ContDiffOn ℝ ω (fun x => ((g x : GL n 𝕜) : Matrix n n 𝕜)) N ∧
      ∀ x ∈ N, star x ⬝ᵥ J *ᵥ x = 0 → ((g x : GL n 𝕜) : Matrix n n 𝕜) *ᵥ y = x :=
  ⟨{x | star x ⬝ᵥ J *ᵥ x ≠ 0},
    isOpen_ne_fun (continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id))
      continuous_const, hx₀,
    fun _ => 1, contDiffOn_const, fun _ hx hx' => absurd hx' hx⟩

/-- *Smooth local sections of the isotropic orbit.* Let {lean}`J` be Hermitian and {lean}`y₀`
isotropic, and let {lean}`x₀` be a vector with $`\langle y_0, x_0\rangle \ne 0`. Then there are an
open neighbourhood $`N` of {lean}`x₀` and a map $`g` to the unitary group of {lean}`J`, whose matrix
entries are real-analytic (in particular smooth) functions of the real coordinates on $`N`, with
$`g(x) y_0 = x` for every isotropic $`x \in N`. -/
theorem exists_contDiffOn_mulVec_eq_of_dotProduct_mulVec_ne_zero (hJ : J.IsHermitian)
    {x₀ y₀ : n → 𝕜} (hy₀ : star y₀ ⬝ᵥ J *ᵥ y₀ = 0) (hxy : star y₀ ⬝ᵥ J *ᵥ x₀ ≠ 0) :
    ∃ N, IsOpen N ∧ x₀ ∈ N ∧ ∃ g : (n → 𝕜) → unitaryGroupOf J,
      ContDiffOn ℝ ω (fun x => ((g x : GL n 𝕜) : Matrix n n 𝕜)) N ∧
      ∀ x ∈ N, star x ⬝ᵥ J *ᵥ x = 0 → ((g x : GL n 𝕜) : Matrix n n 𝕜) *ᵥ y₀ = x := by
  by_cases hx₀ : star x₀ ⬝ᵥ J *ᵥ x₀ = 0
  swap
  · exact exists_contDiffOn_mulVec_eq_of_ne_zero hx₀ y₀
  -- On isotropic vectors the denominator of the orbit section is `⟨x, y₀⟩`.
  have hden (x : n → 𝕜) (hx : star x ⬝ᵥ J *ᵥ x = 0) :
      star x ⬝ᵥ J *ᵥ y₀ - (star x ⬝ᵥ J *ᵥ x + star y₀ ⬝ᵥ J *ᵥ y₀) / 2 = star x ⬝ᵥ J *ᵥ y₀ := by
    simp [hx, hy₀]
  refine ⟨_, isOpen_ne_fun (contDiff_dotProduct_sub_half_dotProduct y₀).continuous continuous_const,
    ?_, orbitSection hJ y₀, contDiffOn_orbitSection hJ y₀, fun x hx hxx => ?_⟩
  · rw [Set.mem_ofPred_eq, hden x₀ hx₀, ← hJ.star_dotProduct_mulVec_comm]
    exact star_ne_zero.mpr hxy
  · exact orbitSection_mulVec hJ (hxx.trans hy₀.symm) hx

/-- *Smooth local sections, over the isotropic vectors, of the orbit map of a vector.* Let {lean}`J`
be Hermitian and let {lean}`x₀` satisfy {lean}`J *ᵥ x₀ ≠ 0`, that is lie outside the radical of the
form; this holds for instance when {lean}`J` is invertible and $`x_0 \ne 0`. Then there are an open
neighbourhood $`N` of {lean}`x₀` and a map $`g` to the unitary group of {lean}`J`, whose matrix
entries are real-analytic (in particular smooth) functions of the real coordinates on $`N`, with
$`g(x) x_0 = x` for every isotropic $`x \in N`. This has content only when {lean}`x₀` is isotropic:
otherwise $`N` can be chosen to contain no isotropic vector. -/
theorem exists_contDiffOn_mulVec_eq_of_mulVec_ne_zero (hJ : J.IsHermitian) {x₀ : n → 𝕜}
    (hx₀ : J *ᵥ x₀ ≠ 0) :
    ∃ N, IsOpen N ∧ x₀ ∈ N ∧ ∃ g : (n → 𝕜) → unitaryGroupOf J,
      ContDiffOn ℝ ω (fun x => ((g x : GL n 𝕜) : Matrix n n 𝕜)) N ∧
      ∀ x ∈ N, star x ⬝ᵥ J *ᵥ x = 0 → ((g x : GL n 𝕜) : Matrix n n 𝕜) *ᵥ x₀ = x := by
  by_cases hiso : star x₀ ⬝ᵥ J *ᵥ x₀ = 0
  swap
  · exact exists_contDiffOn_mulVec_eq_of_ne_zero hiso x₀
  obtain ⟨y₀, -, hy₀, hyx, -⟩ := exists_comp_dotProduct_mulVec_eq_zero_and_eq_one
    (starRingEnd_self_apply (R := 𝕜)) (by rw [one_smul, transpose_map_starRingEnd, hJ.eq])
    (fun s hs => ⟨s / 2, by
      simp only [one_mul] at hs
      simp [hs, map_ofNat]⟩) hx₀ (by rwa [TauCeti.starRingEnd_comp_eq_star])
  rw [TauCeti.starRingEnd_comp_eq_star] at hy₀ hyx
  obtain ⟨N, hN, hx₀N, g, hg, hgy⟩ :=
    exists_contDiffOn_mulVec_eq_of_dotProduct_mulVec_ne_zero hJ hy₀
      (by rw [← hJ.star_dotProduct_mulVec_comm, hyx, star_one]; exact one_ne_zero)
  -- The section `g` carries `y₀` to `x₀`, so `(g x₀)⁻¹` carries `x₀` back to `y₀`.
  have hinv : (((g x₀)⁻¹ : unitaryGroupOf J) : GL n 𝕜) *ᵥ x₀ = y₀ := by
    simpa only [Units.smul_def, Matrix.smul_eq_mulVec, Subgroup.coe_inv] using
      (inv_smul_eq_iff.mpr (hgy x₀ hx₀N hiso).symm :
        (g x₀ : GL n 𝕜)⁻¹ • x₀ = y₀)
  refine ⟨N, hN, hx₀N, fun x => g x * (g x₀)⁻¹, ?_, fun x hx hxx => ?_⟩
  · simpa only [Subgroup.coe_mul, Units.val_mul] using hg.matrix_mul contDiffOn_const
  · rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, hinv, hgy x hx hxx]

end Matrix.unitaryGroupOf
