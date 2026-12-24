/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LoopMultiplication
public import TauCeti.Analysis.Sobolev.Cylinder.Slice.Fourier
import TauCeti.Analysis.Sobolev.Circle.VectorLp.LoopMultiplication
import scripts.DocRoles

set_option doc.verso true

/-!
# Slicing commutes with multiplication by a path of loops

Let $`F` be a finite-dimensional complex inner product space and
$`S \colon \mathbb{R} \to C(S^1, F \to F)` (continuous loops of continuous real-linear maps of $`F`)
a path of loops of real-linear maps, such as the zeroth-order coefficients $`S(s, t)` of a linear
Cauchy–Riemann operator $`\partial s + i (\partial t - S(s, t))` on the cylinder. Slicing a section
of the cylinder into the path $`s \mapsto f(s, \cdot)` of its slices, each read in $`H^0(S^1, F)`
through its Fourier coefficients ({name}`TauCeti.CylinderSobolev.sliceLpₗᵢ`), carries the pointwise
product $`(s, t) \mapsto S(s, t) f(s, t)` to the path $`s \mapsto S(s) f(s, \cdot)`, where the loop
$`S(s)` acts on the whole of $`H^0(S^1, F)` by {name}`TauCeti.CircleSobolev.mulLoopL2`
({forward}`TauCeti.CylinderSobolev.ae_sliceLpₗᵢ_eq_mulLoopL2`).

This is the zeroth-order part of the identification of a Cauchy–Riemann operator on the cylinder
with a trajectory operator $`u \mapsto (\iota \circ u)' + A(s) u` on paths of loops; the first-order
parts are
{name (scope := "TauCeti.Analysis.Sobolev.Cylinder.Slice.Sobolev")}`TauCeti.CylinderSobolev.ae_derivative_prev_sliceH1L`
and
{name (scope := "TauCeti.Analysis.Sobolev.Cylinder.Slice.Sobolev")}`TauCeti.CylinderSobolev.ae_weakFDeriv_sliceH1L_apply_one`.

The Fourier coefficients of both sides at $`s` are
$`\int_0^1 e^{-2\pi i n t} S(s, t) f(s, t) \, dt`: on the left by the coefficient formula of the
slices ({name}`TauCeti.CylinderSobolev.ae_coeff_sliceLpₗᵢ`), on the right because
{name}`TauCeti.CircleSobolev.mulLoopL2` acts pointwise on $`L^2` representatives
({name}`TauCeti.CircleSobolev.toVectorLpₗᵢ_mulLoopL2_ae_eq`). No continuity or boundedness of $`S`
in $`s` is needed.

## Main results

* {forward}`TauCeti.CylinderSobolev.ae_sliceLpₗᵢ_eq_mulLoopL2`: the slices of the product
  $`S(s, t) f(s, t)` are the products of the loops $`S(s)` with the slices of $`f`.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the operator $`\partial s + J \partial t + S` on the cylinder
  as the operator $`d/ds + A(s)` on paths of loops.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open TauCeti.StripSobolev (stripMeasure stripMeasure_eq_prod)
open scoped ENNReal

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- A finite-dimensional complex space is complete, as slicing needs. -/
local instance instCompleteSpaceSliceLoopMultiplication : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

/-- *Slicing commutes with multiplication by a path of loops.* Let {lean}`S` be a path of loops of
real-linear maps of {lean}`F`, and let $`g \in L^2(\mathbb{R} \times S^1, F)` be the product
$`(s, t) \mapsto S(s, t) f(s, t)` of a section $`f \in L^2(\mathbb{R} \times S^1, F)`. Then for
almost every $`s` the slice of {lean}`g` at $`s` is the loop $`S(s)` applied to the slice of
{lean}`f` at $`s`, on $`H^0(S^1, F)`. -/
theorem ae_sliceLpₗᵢ_eq_mulLoopL2 {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    {f g : Lp F 2 stripMeasure} (hg : g =ᵐ[stripMeasure] fun z ↦ S z.1 z.2 (f z)) :
    ∀ᵐ s, sliceLpₗᵢ g s = CircleSobolev.mulLoopL2 1 (S s) (sliceLpₗᵢ f s) := by
  have hg' : ∀ᵐ z ∂(volume.prod (volume.restrict (Icc (0 : ℝ) 1))),
      g z = S z.1 z.2 (f z) := by
    rw [← stripMeasure_eq_prod]
    exact hg
  have hf := ae_ae_sliceLpₗᵢ_symm_apply (sliceLpₗᵢ f)
  simp only [LinearIsometryEquiv.symm_apply_apply] at hf
  filter_upwards [hf, Measure.ae_ae_of_ae_prod hg', ae_coeff_sliceLpₗᵢ g] with s hfs hgs hcoeff
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  -- Both coefficients are `∫₀¹ e^{-2πint} S s t (f(s, t)) dt`.
  rw [hcoeff n, ← CircleSobolev.fourierCoeff_toVectorLpₗᵢ 1,
    AddCircle.fourierCoeff_congr_ae (CircleSobolev.toVectorLpₗᵢ_mulLoopL2_ae_eq 1 (S s) _),
    AddCircle.fourierCoeff_eq_intervalIntegral _ n 0, zero_add, div_one, one_smul]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hfs,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hgs] with t hft hgt
  rw [hgt, hft]

end TauCeti.CylinderSobolev
