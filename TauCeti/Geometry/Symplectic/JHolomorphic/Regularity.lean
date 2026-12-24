/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Rigidity
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Geometry.Symplectic.Complex.Line
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularity of $`C^1` pseudoholomorphic maps from the plane into a vector space

Let $`V` be a finite-dimensional real normed space and
$`J : V \to \operatorname{AlmostComplexStructure}(V)` an almost complex structure on $`V` that is of
class $`C^{\mathcal{l}}` as a map into the space of continuous $`\mathbb{R}`-linear maps from $`V`
to $`V` on an open set $`W`. A map $`u : \mathbb{R} \times \mathbb{R} \to V` of class $`C^1` on an
open set $`U`, with values in $`W`, that solves the Cauchy–Riemann equation
$`\partial_t u = J(u)\, \partial_s u` on $`U`, is of class $`C^{\mathcal{l}}` on $`U`
({forward}`TauCeti.contDiffOn_of_isComplexLinearMap_fderiv`). In the complex coordinate
{name}`Complex.equivRealProdCLM` the equation is $`\partial_t u = J(u)\, \partial_s u` for a map
$`u : \mathbb{C} \to V`, which only needs $`J(u)^2 = -1` along the image
({name}`TauCeti.contDiffOn_of_fderiv_apply_I_eq`). Then it is
$`\partial_s u + J(u)\, \partial_t u = 0`, so the classical solution is a weak one
({name}`TauCeti.isWeakCauchyRiemannOn_of_contDiffOn`), and interior elliptic bootstrapping
({name}`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn`) gives the regularity. For a structure
depending only on the target, the bootstrapping applies to any weak solution along whose image
$`J^2 = -1` ({name}`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn_of_sq_eq_neg_one`). These two
statements about maps $`\mathbb{C} \to V` live with the bootstrapping in
{module}`TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap`.

Limits of rescaled solutions of the Floer equation, the bubbles of Gromov–Floer compactness, are
$`C^1` solutions of this equation for the structure frozen at the bubbling point, and their area is
finite. The finite-energy rigidity theorem for planes in a symplectic vector space,
{name}`TauCeti.SymplecticForm.exists_eq_const_of_isComplexLinearMap_of_integrable_norm_fderiv_sq`,
needs $`C^2` maps, since it rests on Stokes' formula. With a $`C^2` structure, regularity removes
this assumption: a $`C^1` pseudoholomorphic plane of finite energy, for a structure which is $`C^2`
near its image and tamed by $`\omega` along it, is constant
({forward}`TauCeti.SymplecticForm.exists_eq_const_of_isComplexLinearMap_of_contDiff_one`).

This file also provides the corresponding {forward}`TauCeti.IsJHolomorphicOn.contDiffOn` and
{forward}`TauCeti.IsJHolomorphic.contDiff` corollaries for maps $`u : \mathbb{C} \to V` holomorphic
with respect to the standard complex structure
{forward_lean (ns := TauCeti.IsJHolomorphicOn)}`AlmostComplexStructure.ofComplexModule ℂ`. The
manifold-level smoothness corollaries for
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.JHolomorphic")}`TauCeti.IsPseudoholomorphicOn`
and
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.JHolomorphic")}`TauCeti.IsPseudoholomorphic`
live in {module -checked}`TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Appendix B.4
  (Theorem B.4.1 and Remark B.4.3, elliptic bootstrapping) and Section 4.5 (finite-energy planes).
-/

public section

open Complex MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- *Regularity of $`C^1` pseudoholomorphic maps of the plane.* Let {lean}`J` be an almost complex
structure on {lean}`V` which is $`C^{\mathcal{l}}` on an open set {lean}`W`, as a map into
{lean}`V →L[ℝ] V`. A map {lean}`u` of class $`C^1` on an open set
$`U \subseteq \mathbb{R} \times \mathbb{R}`, with values in {lean}`W`, solving the Cauchy–Riemann
equation $`\partial_t u = J(u)\, \partial_s u` on {lean}`U` is of class $`C^{\mathcal{l}}` on
{lean}`U`. -/
theorem contDiffOn_of_isComplexLinearMap_fderiv {J : V → AlmostComplexStructure V}
    {U : Set (ℝ × ℝ)} {W : Set V} {u : ℝ × ℝ → V} {ℓ : ℕ∞} (hU : IsOpen U) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ℓ (fun x ↦ (J x).toLinearMap.toContinuousLinearMap) W)
    (hu : ContDiffOn ℝ 1 u U) (huW : MapsTo u U W)
    (hCR : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (u z))
      (fderiv ℝ u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ContDiffOn ℝ ℓ u U := by
  set Ω : Set ℂ := equivRealProdCLM ⁻¹' U
  have heΩ : MapsTo equivRealProdCLM Ω U := fun y hy ↦ hy
  -- In the complex coordinate the equation reads `∂ₜu = J(u) ∂ₛu`.
  have hc : ContDiffOn ℝ ℓ (u ∘ equivRealProdCLM) Ω := by
    refine contDiffOn_of_fderiv_apply_I_eq (hU.preimage equivRealProdCLM.continuous) hW hJ
      (hu.comp equivRealProdCLM.contDiff.contDiffOn heΩ) (huW.comp heΩ)
      (fun y _ v ↦ by simp) fun y hy ↦ ?_
    have h := (hCR _ (heΩ hy)).apply_stdComplexLineImag
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [fderiv_comp_equivRealProdCLM_one, fderiv_comp_equivRealProdCLM_I, h]
    simp
  have hsymm : MapsTo equivRealProdCLM.symm U Ω := fun z hz ↦ by simpa [Ω] using hz
  simpa [Function.comp_def] using hc.comp equivRealProdCLM.symm.contDiff.contDiffOn hsymm

/-- *Local $`C^n` regularity of $`C^1` {lean}`J`-holomorphic maps on planar open sets.* Let
{lean}`V` be a finite-dimensional real normed space, let $`W \subseteq V` be an open set on which
{lean}`fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap` is $`C^n`, and let
$`u : \mathbb{C} \to V` be a $`C^1` map on an open set $`s \subseteq \mathbb{C}` mapping {lean}`s`
into {lean}`W` and satisfying
{lean}`IsJHolomorphicOn (fun _ => AlmostComplexStructure.ofComplexModule ℂ) J u s`. Then {lean}`u`
is $`C^n` on {lean}`s` (McDuff–Salamon, Theorem B.4.1 and Remark B.4.3). -/
theorem IsJHolomorphicOn.contDiffOn {n : ℕ∞} {s : Set ℂ} {W : Set V}
    {J : V → AlmostComplexStructure V} {u : ℂ → V}
    (h : IsJHolomorphicOn (fun _ => AlmostComplexStructure.ofComplexModule ℂ) J u s)
    (hs : IsOpen s) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ n (fun x => LinearMap.toContinuousLinearMap (J x).toLinearMap) W)
    (hu : ContDiffOn ℝ 1 u s) (huW : MapsTo u s W) :
    ContDiffOn ℝ n u s := by
  let U : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' s
  have hU : IsOpen U := hs.preimage equivRealProdCLM.symm.continuous
  have hCR : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ((u ∘ equivRealProdCLM.symm) z))
      (fderiv ℝ (u ∘ equivRealProdCLM.symm) z : ℝ × ℝ →ₗ[ℝ] V) := by
    intro z hz
    have hz_hol := (h.isJHolomorphicWithinAt hz).isJHolomorphicAt_of_mem_nhds (hs.mem_nhds hz)
    have hf : HasFDerivAt (u ∘ equivRealProdCLM.symm)
        ((fderiv ℝ u (equivRealProdCLM.symm z)).comp equivRealProdCLM.symm.toContinuousLinearMap)
        z :=
      hz_hol.differentiableAt.hasFDerivAt.comp z equivRealProdCLM.symm.hasFDerivAt
    rw [hf.fderiv]
    exact hz_hol.fderiv_isComplexLinear.comp isComplexLinearMap_equivRealProdCLM_symm
  have hc : ContDiffOn ℝ n (u ∘ equivRealProdCLM.symm) U :=
    contDiffOn_of_isComplexLinearMap_fderiv hU hW hJ
      (hu.comp equivRealProdCLM.symm.contDiff.contDiffOn (mapsTo_preimage _ s))
      (huW.comp (mapsTo_preimage _ s)) hCR
  exact (hc.comp equivRealProdCLM.contDiff.contDiffOn
    (fun z hz => by dsimp [U]; rwa [mem_preimage, equivRealProdCLM.symm_apply_apply])).congr
    fun z _ => by dsimp [Function.comp_def]; rw [equivRealProdCLM.symm_apply_apply]

/-- *Global $`C^n` regularity of $`C^1` {lean}`J`-holomorphic maps from $`\mathbb{C}`.* If {lean}`V`
is a finite-dimensional real normed space,
{lean}`fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap` is $`C^n`, and
$`u : \mathbb{C} \to V` is $`C^1` and holomorphic from the standard complex structure
{lean}`AlmostComplexStructure.ofComplexModule ℂ` on $`\mathbb{C}` to {lean}`J`, then {lean}`u` is
$`C^n`. -/
theorem IsJHolomorphic.contDiff {n : ℕ∞}
    {J : V → AlmostComplexStructure V} {u : ℂ → V}
    (h : IsJHolomorphic (fun _ => AlmostComplexStructure.ofComplexModule ℂ) J u)
    (hJ : ContDiff ℝ n (fun x => LinearMap.toContinuousLinearMap (J x).toLinearMap))
    (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ n u :=
  contDiffOn_univ.1 <| (h.isJHolomorphicOn univ).contDiffOn isOpen_univ isOpen_univ
    hJ.contDiffOn hu.contDiffOn (mapsTo_univ u univ)

namespace SymplecticForm

/-- *Finite-energy $`C^1` pseudoholomorphic planes in a symplectic vector space are constant.* Let
{lean}`J` be an almost complex structure on {lean}`V` which is $`C^2` on an open set {lean}`W`, as a
map into {lean}`V →L[ℝ] V`, and let $`u : \mathbb{R} \times \mathbb{R} \to V` be a $`C^1` solution
of the Cauchy–Riemann equation $`\partial_t u = J(u)\, \partial_s u` with values in {lean}`W` and
with $`J(u(z))` tamed by {lean}`ω` at every point. If $`\|du\|^2` is integrable over the plane, then
{lean}`u` is constant. -/
theorem exists_eq_const_of_isComplexLinearMap_of_contDiff_one (ω : SymplecticForm V)
    {J : V → AlmostComplexStructure V} {W : Set V} {u : ℝ × ℝ → V} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun x ↦ (J x).toLinearMap.toContinuousLinearMap) W)
    (hu : ContDiff ℝ 1 u) (huW : ∀ z, u z ∈ W) (htame : ∀ z, ω.Tames (J (u z)))
    (hCR : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (u z))
      (fderiv ℝ u z : ℝ × ℝ →ₗ[ℝ] V))
    (henergy : Integrable fun z ↦ ‖fderiv ℝ u z‖ ^ 2) :
    ∃ c, u = fun _ ↦ c := by
  have hu2 : ContDiff ℝ 2 u := contDiffOn_univ.1 <|
    contDiffOn_of_isComplexLinearMap_fderiv (ℓ := 2) isOpen_univ hW hJ hu.contDiffOn
      (fun z _ ↦ huW z) fun z _ ↦ hCR z
  exact ω.exists_eq_const_of_isComplexLinearMap_of_integrable_norm_fderiv_sq hu2 htame hCR
    henergy

end SymplecticForm

end TauCeti
