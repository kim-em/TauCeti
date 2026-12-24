/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
public import TauCeti.Analysis.Sobolev.Circle.VectorLp
public import TauCeti.Analysis.Sobolev.Strip.SliceAverage
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.Lp.Curry
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
public import TauCeti.MeasureTheory.Function.Lp.UnitAddCircle
public import TauCeti.Topology.Instances.AddCircle.Coe
import scripts.DocRoles

set_option doc.verso true

/-!
# Sections of the cylinder as paths of loops

Let $`F` be a complex Hilbert space. A square-integrable section $`f` of the trivial bundle with
fibre $`F` over the cylinder $`\mathbb{R} \times S^1`, read on the strip $`\mathbb{R} \times [0, 1]`
({name}`TauCeti.StripSobolev.stripMeasure`), is the same as a square-integrable path
$`s \mapsto f(s, \cdot)` of loops in $`L^2(S^1, F)`, and through Parseval's identity a path of
coefficient sequences in the circle Sobolev space $`H^0(S^1, F)`. This file constructs the linear
isometric equivalence

$`L^2(\mathbb{R} \times S^1, F) \simeq_{\mathrm{li}[\mathbb{C}]} L^2(\mathbb{R}, H^0(S^1, F))`

({forward}`TauCeti.CylinderSobolev.sliceLpₗᵢ`), and computes it: for almost every $`s`, the $`n`-th
coefficient of the image of $`f` at $`s` is the $`n`-th Fourier coefficient
$`\int_0^1 e^{-2\pi i n t} f(s, t) \, dt` of the slice $`f(s, \cdot)`
({forward}`TauCeti.CylinderSobolev.ae_coeff_sliceLpₗᵢ`). In particular its zero coefficient is the
slice average of $`f` ({forward}`TauCeti.CylinderSobolev.ae_coeff_zero_sliceLpₗᵢ`). Conversely, the
section attached to a path $`g` takes at almost every $`(s, t)` the value at $`t` of the loop in
$`L^2(S^1, F)` with coefficients $`g(s)`
({forward}`TauCeti.CylinderSobolev.ae_ae_sliceLpₗᵢ_symm_apply`). The slices of a section represented
by a continuous map $`g` of period one in $`t` are the classes of its continuous loops
$`t \mapsto g (s, t)` ({forward}`TauCeti.CylinderSobolev.ae_sliceLpₗᵢ_eq_ofContinuousMap`).

The equivalence is the composite of three identifications.

* *Fubini.* The strip measure is the product of Lebesgue measure on $`\mathbb{R}` and on $`[0, 1]`
  ({name}`TauCeti.StripSobolev.stripMeasure_eq_prod`), and sending a section to the classes of its
  slices is a linear isometric equivalence $`L^2(\mu \otimes \nu, F) \simeq L^2(\mu, L^2(\nu, F))`
  ({name}`MeasureTheory.Lp.curryEquiv`).
* *The fundamental domain.* The covering map $`\mathbb{R} \to \operatorname{AddCircle}(1)`
  restricted to $`[0, 1]` carries Lebesgue measure to Haar measure, and identifies $`L^2([0, 1], F)`
  with $`L^2(\operatorname{AddCircle}(1), F)` ({name}`TauCeti.UnitAddCircle.intervalLpₗᵢ`).
* *Parseval.* $`L^2(\operatorname{AddCircle}(1), F)` is $`H^0(S^1, F)`
  ({name}`TauCeti.CircleSobolev.toVectorLpₗᵢ`).

The space $`L^2(\mathbb{R}, H^0(S^1, F))` is the target of the trajectory operators
$`u \mapsto (\iota \circ u)' + A(s) u` on paths in the circle Sobolev spaces
({name (scope := "TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain")}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`
with $`\iota` the inclusion of $`H^1(S^1, F)` in $`H^0(S^1, F)`), while the Sobolev realizations of
Cauchy–Riemann operators $`\partial s + J \partial t + S` on the cylinder, defined on
{name (scope := "TauCeti.Analysis.Sobolev.Cylinder")}`TauCeti.CylinderSobolev.H1`, take values in
$`L^2(\mathbb{R} \times S^1, F)`. The equivalence identifies these two targets.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the operator $`\partial s + J \partial t + S` on the cylinder
  as the operator $`d/ds + A(s)` on paths in $`L^2(S^1)`.
* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1–33.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open TauCeti.StripSobolev (stripMeasure stripMeasure_eq_prod sliceAverage sliceAverage_apply)

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-! ### Sections of the cylinder as paths of coefficient sequences -/

variable [CompleteSpace F]

/-- $`L^2([0, 1], F) \simeq H^0(S^1, F)`: a function on the fundamental domain $`[0, 1]`, read as a
loop on {lean}`AddCircle (1 : ℝ)`, sent to its Fourier coefficients. -/
private def sliceCircleₗᵢ :
    Lp F 2 (volume.restrict (Icc (0 : ℝ) 1)) ≃ₗᵢ[ℂ] CircleSobolev 0 F :=
  (UnitAddCircle.intervalLpₗᵢ ℂ).trans (CircleSobolev.toVectorLpₗᵢ 1).symm

/-- *Sections of the cylinder as paths of loops.* The linear isometric equivalence
$`L^2(\mathbb{R} \times S^1, F) \simeq L^2(\mathbb{R}, H^0(S^1, F))` sending a section $`f`, read on
the strip $`\mathbb{R} \times [0, 1]`, to the path $`s \mapsto f(s, \cdot)` of its slices, each
slice a loop in $`H^0(S^1, F)` given by its Fourier coefficients
({forward}`TauCeti.CylinderSobolev.ae_coeff_sliceLpₗᵢ`). -/
def sliceLpₗᵢ : Lp F 2 stripMeasure ≃ₗᵢ[ℂ] Lp (CircleSobolev 0 F) 2 (volume : Measure ℝ) :=
  (castLpₗᵢ stripMeasure_eq_prod).trans
    ((Lp.curryEquiv (p := 2) ℂ F volume (volume.restrict (Icc (0 : ℝ) 1))
      ENNReal.ofNat_ne_top).trans
      (sliceCircleₗᵢ.compLpₗᵢ 2 volume))

/-- For almost every $`s`, the image of {lean}`f` at $`s` is the image in $`H^0(S^1, F)` of a class
in $`L^2([0, 1], F)` represented by the slice $`t \mapsto f(s, t)`. -/
private theorem ae_sliceLpₗᵢ_apply (f : Lp F 2 stripMeasure) :
    ∀ᵐ s : ℝ, ∃ g : Lp F 2 (volume.restrict (Icc (0 : ℝ) 1)),
      sliceLpₗᵢ f s = sliceCircleₗᵢ g ∧
        ∀ᵐ t : ℝ ∂(volume.restrict (Icc (0 : ℝ) 1)), g t = f (s, t) := by
  set G : Lp F 2 ((volume : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    castLpₗᵢ (𝕜 := ℂ) stripMeasure_eq_prod f
  have hG : sliceLpₗᵢ f = sliceCircleₗᵢ.compLpₗᵢ 2 volume
      (Lp.curryₗᵢ (p := 2) ℂ F volume (volume.restrict (Icc (0 : ℝ) 1))
        ENNReal.ofNat_ne_top G) := by
    rw [sliceLpₗᵢ, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      Lp.curryEquiv_apply]
  have hslice := LinearIsometryEquiv.coeFn_compLpₗᵢ (p := 2) (μ := volume) sliceCircleₗᵢ
    (Lp.curryₗᵢ (p := 2) ℂ F volume (volume.restrict (Icc (0 : ℝ) 1)) ENNReal.ofNat_ne_top G)
  rw [← hG] at hslice
  filter_upwards [hslice, Lp.ae_ae_curryₗᵢ_apply (p := 2) ℂ ENNReal.ofNat_ne_top G]
    with s hs hcurry
  refine ⟨_, hs, ?_⟩
  filter_upwards [hcurry] with t ht
  rw [ht, coeFn_castLpₗᵢ]

/-- *The coefficients of the slices.* For almost every $`s`, the $`n`-th coefficient of the
image of $`f \in L^2(\mathbb{R} \times S^1, F)` at $`s` is the $`n`-th Fourier coefficient
$`\int_0^1 e^{-2\pi i n t} f(s, t) \, dt` of the slice $`f(s, \cdot)`, for every $`n`. -/
theorem ae_coeff_sliceLpₗᵢ (f : Lp F 2 stripMeasure) :
    ∀ᵐ s : ℝ, ∀ n : ℤ, (sliceLpₗᵢ f s).coeff n =
      ∫ t in (0 : ℝ)..1, AddCircle.fourier (-n) (t : AddCircle (1 : ℝ)) • f (s, t) := by
  filter_upwards [ae_sliceLpₗᵢ_apply f] with s ⟨g, hs, hg⟩ n
  rw [hs, sliceCircleₗᵢ, LinearIsometryEquiv.trans_apply, CircleSobolev.coeff_toVectorLpₗᵢ_symm,
    UnitAddCircle.fourierCoeff_intervalLpₗᵢ]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hg] with t ht
  rw [ht]

/-- *Paths of loops as sections.* For almost every $`s` and almost every $`t \in [0, 1]`, the
section of the cylinder attached to $`g \in L^2(\mathbb{R}, H^0(S^1, F))` takes at $`(s, t)` the
value at $`t` of the loop {name}`TauCeti.CircleSobolev.toVectorLpₗᵢ` applied to $`1` and $`g(s)` in
$`L^2(S^1, F)`. -/
theorem ae_ae_sliceLpₗᵢ_symm_apply (g : Lp (CircleSobolev 0 F) 2 (volume : Measure ℝ)) :
    ∀ᵐ s : ℝ, ∀ᵐ t : ℝ ∂(volume.restrict (Icc (0 : ℝ) 1)),
      sliceLpₗᵢ.symm g (s, t) = CircleSobolev.toVectorLpₗᵢ 1 (g s) (t : AddCircle (1 : ℝ)) := by
  filter_upwards [ae_sliceLpₗᵢ_apply (sliceLpₗᵢ.symm g)] with s ⟨h, hs, hh⟩
  rw [LinearIsometryEquiv.apply_symm_apply] at hs
  rw [hs, sliceCircleₗᵢ, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [hh, UnitAddCircle.ae_intervalLpₗᵢ_coe ℂ h] with t ht hcoe
  rw [hcoe, ht]

/-- *The zero coefficient is the slice average.* For almost every $`s`, the zero coefficient of the
image of $`f \in L^2(\mathbb{R} \times S^1, F)` at $`s` is the slice average
$`\int_0^1 f(s, t) \, dt` of {lean}`f`. -/
theorem ae_coeff_zero_sliceLpₗᵢ (f : Lp F 2 stripMeasure) :
    ∀ᵐ s : ℝ, (sliceLpₗᵢ f s).coeff 0 = sliceAverage f (s, 0) := by
  filter_upwards [ae_coeff_sliceLpₗᵢ f] with s hs
  rw [hs 0, sliceAverage_apply]
  simp

/-! ### Slices of continuous sections -/

/-- *Slices of a continuous section.* Let {lean}`F` be finite-dimensional. If
$`f \in L^2(\mathbb{R} \times S^1, F)` is represented by a continuous map {lean}`g` of period one in
$`t`, then for almost every $`s` the slice of {lean}`f` at $`s` is the class in $`H^0(S^1, F)` of
the continuous loop $`t \mapsto g (s, t)` ({name}`AddCircle.liftCurry`). -/
theorem ae_sliceLpₗᵢ_eq_ofContinuousMap [FiniteDimensional ℂ F] {f : Lp F 2 stripMeasure}
    {g : ℝ × ℝ → F}
    (hfg : f =ᵐ[stripMeasure] g) (hg : Continuous g) (hp : ∀ s t, g (s, t + 1) = g (s, t)) :
    ∀ᵐ s, sliceLpₗᵢ f s = CircleSobolev.ofContinuousMap 1 (AddCircle.liftCurry g hg hp s) := by
  have hprod : ∀ᵐ z ∂(volume.prod (volume.restrict (Icc (0 : ℝ) 1))), f z = g z := by
    rw [← stripMeasure_eq_prod]
    exact hfg
  filter_upwards [ae_coeff_sliceLpₗᵢ f, Measure.ae_ae_of_ae_prod hprod] with s hs hsg
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rw [hs n, CircleSobolev.coeff_ofContinuousMap, AddCircle.fourierCoeff_eq_intervalIntegral _ n 0,
    zero_add, div_one, one_smul]
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at hsg
  filter_upwards [hsg] with t ht htI
  rw [uIoc_of_le zero_le_one] at htI
  rw [ht (Ioc_subset_Icc_self htI), AddCircle.liftCurry_apply_coe]

end TauCeti.CylinderSobolev
