/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
import TauCeti.Geometry.Manifold.Complex.Isothermal
import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# Smoothness of $`C^1` pseudoholomorphic curves from almost complex surfaces

Let $`M` be a smooth real surface equipped with a smooth almost complex structure $`j`, and let
$`M'` be a finite-dimensional smooth manifold without boundary equipped with a smooth almost complex
structure $`J`. This file proves that every $`C^1` $`(j, J)`-holomorphic map $`u : M \to M'` on an
open subset of $`M` is smooth ($`C^{\infty}`, McDuff–Salamon, Theorem B.4.1 and Remark B.4.3).

For a general almost complex surface $`(M, j)`, pulling $`u` back along the isothermal homeomorphism
{name}`TauCeti.IsothermalSurface.homeomorph` $`j` turns $`u` into a pseudoholomorphic curve on the
complex curve {name}`TauCeti.IsothermalSurface` $`j`. Comparing with
{name}`TauCeti.IsWeakPseudoholomorphicOn`
({name}`TauCeti.isWeakPseudoholomorphicOn_iff_isPseudoholomorphicOn`) and applying weak interior
regularity ({name}`TauCeti.IsWeakPseudoholomorphicOn.contMDiffOn`), then composing back with the
inverse {name}`Homeomorph.symm` of {name}`TauCeti.IsothermalSurface.homeomorph` $`j`, gives
smoothness on $`M`.

## Main results

* {forward}`TauCeti.IsPseudoholomorphicOn.contMDiffOn`,
  {forward}`TauCeti.IsPseudoholomorphic.contMDiff`: a $`C^1` pseudoholomorphic map from an open
  subset (or all) of an almost complex surface $`(M, j)` into a finite-dimensional smooth almost
  complex manifold without boundary is smooth. In particular it is $`C^2`
  ({forward}`TauCeti.IsPseudoholomorphic.contMDiff_two`).
* {forward}`TauCeti.IsPseudoholomorphicOn.contDiffOn`,
  {forward}`TauCeti.IsPseudoholomorphic.contDiff`: the planar specializations for maps
  $`\mathbb{C} \to V` into a finite-dimensional real normed space $`V`.
* {forward}`TauCeti.contMDiffOn_of_mfderiv_stdComplexLineImag_eq`,
  {forward}`TauCeti.contMDiff_of_mfderiv_stdComplexLineImag_eq`: the same for a map of the plane
  $`\mathbb{R} \times \mathbb{R}` solving $`\partial_t u = J(u)\, \partial_s u`, the form in which
  bubbles of Floer solutions arise.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.4 (Theorem B.4.1 and Remark B.4.3).
-/

public noncomputable section

open Complex Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

/-- *Smoothness of $`C^1` pseudoholomorphic curves from almost complex surfaces.* Let {lean}`M` be a
smooth real surface carrying a smooth almost complex structure {lean}`j`, and let {lean}`M'` be a
finite-dimensional smooth manifold without boundary carrying a smooth almost complex structure
{lean}`J`. If $`u : M \to M'` is $`C^1` and $`(j, J)`-holomorphic on an open set $`s \subseteq M`,
then {lean}`u` is smooth on {lean}`s` (McDuff–Salamon, Theorem B.4.1 and Remark B.4.3). -/
theorem IsPseudoholomorphicOn.contMDiffOn
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
    {j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) M}
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {J : SmoothAlmostComplexStructure I' M'}
    {s : Set M} {u : M → M'}
    (h : IsPseudoholomorphicOn j J u s) (hs : IsOpen s) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I' 1 u s) :
    ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u s := by
  let φ := IsothermalSurface.homeomorph j
  have : IsManifold 𝓘(ℂ) ∞ (IsothermalSurface j) := .of_le (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ (IsothermalSurface j) :=
    (inferInstance : IsManifold 𝓘(ℂ) ∞ (IsothermalSurface j)).restrictScalars ℝ
  have h_comp_c1 : ContMDiffOn 𝓘(ℝ, ℂ) I' 1 (u ∘ φ) (φ ⁻¹' s) :=
    hu.comp ((IsothermalSurface.contMDiff_homeomorph j).contMDiffOn.of_le
      (WithTop.coe_le_coe.2 le_top)) (mapsTo_preimage φ s)
  have h_comp_hol :
      IsPseudoholomorphicOn (SmoothAlmostComplexStructure.ofComplexManifold ℂ (IsothermalSurface j))
        J (u ∘ φ) (φ ⁻¹' s) :=
    h.comp ((IsothermalSurface.isPseudoholomorphic_homeomorph j).isPseudoholomorphicOn (φ ⁻¹' s))
      (mapsTo_preimage φ s)
  have hs_pre : IsOpen (φ ⁻¹' s) := hs.preimage φ.continuous
  have h_comp_smooth : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (u ∘ φ) (φ ⁻¹' s) :=
    ((isWeakPseudoholomorphicOn_iff_isPseudoholomorphicOn (ℓ := ⊤) (p := 3) J hs_pre
        h_comp_c1).2 h_comp_hol).contMDiffOn hs_pre (by norm_num)
  exact (h_comp_smooth.comp (IsothermalSurface.contMDiff_homeomorph_symm j).contMDiffOn
    (fun x hx => by simpa [φ] using hx)).congr fun x _ => by simp [φ]

/-- *Smoothness of global $`C^1` pseudoholomorphic curves from almost complex surfaces.* If
{lean}`M` is a smooth real surface with a smooth almost complex structure {lean}`j`, {lean}`M'` is a
finite-dimensional smooth manifold without boundary with a smooth almost complex structure
{lean}`J`, and $`u : M \to M'` is $`C^1` and $`(j, J)`-holomorphic, then {lean}`u` is smooth. -/
theorem IsPseudoholomorphic.contMDiff
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
    {j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) M}
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {J : SmoothAlmostComplexStructure I' M'}
    {u : M → M'}
    (h : IsPseudoholomorphic j J u) (hu : ContMDiff 𝓘(ℝ, ℂ) I' 1 u) :
    ContMDiff 𝓘(ℝ, ℂ) I' ∞ u :=
  contMDiffOn_univ.1 <|
    (h.isPseudoholomorphicOn univ).contMDiffOn isOpen_univ hu.contMDiffOn

/-- A global $`C^1` pseudoholomorphic curve from an almost complex surface is $`C^2`. This is the
form of {name}`TauCeti.IsPseudoholomorphic.contMDiff` used by constructions that require $`C^2`
regularity. -/
theorem IsPseudoholomorphic.contMDiff_two
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
    {j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) M}
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {J : SmoothAlmostComplexStructure I' M'}
    {u : M → M'}
    (h : IsPseudoholomorphic j J u) (hu : ContMDiff 𝓘(ℝ, ℂ) I' 1 u) :
    ContMDiff 𝓘(ℝ, ℂ) I' 2 u :=
  (h.contMDiff hu).of_le (WithTop.coe_le_coe.2 le_top)

section Planar

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- *Smoothness of $`C^1` pseudoholomorphic maps on planar open sets.* If {lean}`j` is a smooth
almost complex structure on $`\mathbb{C}`, {lean}`J` is a smooth almost complex structure on a
finite-dimensional real normed space {lean}`V`, and $`u : \mathbb{C} \to V` is $`C^1` and
$`(j, J)`-holomorphic on an open set $`s \subseteq \mathbb{C}`, then {lean}`u` is smooth on
{lean}`s`. -/
theorem IsPseudoholomorphicOn.contDiffOn [FiniteDimensional ℝ V]
    {j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) ℂ}
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, V) V} {s : Set ℂ} {u : ℂ → V}
    (h : IsPseudoholomorphicOn j J u s) (hs : IsOpen s) (hu : ContDiffOn ℝ 1 u s) :
    ContDiffOn ℝ ∞ u s :=
  contMDiffOn_iff_contDiffOn.1 (h.contMDiffOn hs (contMDiffOn_iff_contDiffOn.2 hu))

/-- *Smoothness of global $`C^1` pseudoholomorphic maps from $`\mathbb{C}`.* If {lean}`j` is a
smooth almost complex structure on $`\mathbb{C}`, {lean}`J` is a smooth almost complex structure on
a finite-dimensional real normed space {lean}`V`, and $`u : \mathbb{C} \to V` is $`C^1` and
$`(j, J)`-holomorphic, then {lean}`u` is smooth. -/
theorem IsPseudoholomorphic.contDiff [FiniteDimensional ℝ V]
    {j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) ℂ}
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, V) V} {u : ℂ → V}
    (h : IsPseudoholomorphic j J u) (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ ∞ u :=
  contMDiff_iff_contDiff.1 (h.contMDiff (contMDiff_iff_contDiff.2 hu))

end Planar

section RealPlane

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- *$`C^1` pseudoholomorphic maps of the plane are smooth.* Let {lean}`J₀` be a smooth almost
complex structure on {lean}`M`. A map $`u : \mathbb{R} \times \mathbb{R} \to M` of class $`C^1` on
an open set {lean}`U` which solves the Cauchy–Riemann equation
$`\partial_t u = J_0(u)\, \partial_s u` on {lean}`U` is smooth on {lean}`U`. This is
{name}`TauCeti.IsPseudoholomorphicOn.contMDiffOn` for the Riemann surface $`\mathbb{C}`, read in the
real coordinates {name}`Complex.equivRealProdCLM`. -/
theorem contMDiffOn_of_mfderiv_stdComplexLineImag_eq {J₀ : SmoothAlmostComplexStructure I M}
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hCR : ∀ z ∈ U, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag =
      J₀ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u U := by
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have he : MapsTo e (e ⁻¹' U) U := fun _ hz ↦ hz
  -- Read `u` on the Riemann surface `ℂ`, where it is pseudoholomorphic.
  have hhol : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J₀
      (u ∘ e) (e ⁻¹' U) := by
    refine isPseudoholomorphicOn_iff.2 fun z hz ↦ ?_
    have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (e z) :=
      ((hu _ hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt one_ne_zero
    have hez := isPseudoholomorphic_iff.1 isPseudoholomorphic_equivRealProdCLM z
    exact (((isPseudoholomorphicAt_stdComplexLine_iff J₀ u (e z)).2
      ⟨_, hdiff.hasMFDerivAt, hCR _ hz⟩).comp hez).isPseudoholomorphicWithinAt
  have hsmooth := hhol.contMDiffOn (hU.preimage e.continuous)
    (hu.comp e.contDiff.contMDiff.contMDiffOn he)
  exact (hsmooth.comp e.symm.contDiff.contMDiff.contMDiffOn fun y hy ↦ by simpa using hy).congr
    fun y _ ↦ by simp

/-- *$`C^1` pseudoholomorphic planes are smooth.* Let {lean}`J₀` be a smooth almost complex
structure on {lean}`M`. A $`C^1` map $`u : \mathbb{R} \times \mathbb{R} \to M` solving the
Cauchy–Riemann equation $`\partial_t u = J_0(u)\, \partial_s u` is smooth. -/
theorem contMDiff_of_mfderiv_stdComplexLineImag_eq {J₀ : SmoothAlmostComplexStructure I M}
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hCR : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag =
      J₀ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u :=
  contMDiffOn_univ.1 <|
    contMDiffOn_of_mfderiv_stdComplexLineImag_eq isOpen_univ hu.contMDiffOn fun z _ ↦ hCR z

end RealPlane

end TauCeti
