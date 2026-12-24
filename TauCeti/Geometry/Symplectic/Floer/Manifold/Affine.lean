/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import scripts.DocRoles

set_option doc.verso true

/-!
# Floer solutions read through affine maps of the domain, for a manifold target

An end of a sphere whose punctures move, such as an input end with centre $`c` and scale $`a` of a
sphere with moving input ends, is read through the affine map $`A(w) = c + a w` of the domain. This
file records how the Floer equation, its energy density and its energy behave under such a reading,
for a map $`u` into a manifold with a two-form and a perturbation datum $`K`: the reading
$`u \circ A` solves the Floer equation at $`w` for the datum $`w \mapsto K(A w) \circ (a \cdot)`
when $`u` solves it at $`A w`
({forward}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul`), its
energy density is $`|a|^2` times that of $`u` at $`A w`
({forward}`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_realChart_add_mul`), and its energy over a
set is the energy of $`u` over the image
({forward}`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_realChart_add_mul`). These are
the cases of a holomorphic change of coordinates of the domain
({name}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_perturbationPullback`,
{name}`TauCeti.SmoothTwoForm.floerEnergyDensity_perturbationPullback`), with Jacobian $`|a|^2`, read
on the datum $`K` rather than on its components.

Compactness arguments read a sequence of solutions $`u_n` through affine maps
$`A_n(w) = c_n + a_n w` whose coefficients converge, $`c_n \to c_0` and $`a_n \to a_0 \ne 0`, and
then move what they learn about the readings back to the solutions. Energy concentrating at a point
$`y` for the readings concentrates at $`A_0 y` for the solutions
({forward}`TauCeti.SmoothTwoForm.eventually_le_withDensity_of_tendsto_realChart_add_mul`), and
bounds on the energy densities of the readings near $`y` give bounds on those of the solutions near
$`A_0 y`
({forward}`TauCeti.SmoothTwoForm.exists_mem_nhds_forall_floerEnergyDensity_le_of_tendsto_realChart_add_mul`).
For a translation, $`a = 1`, the energy statement is the analogue of the translation invariance of
the energy,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Manifold.Translation")}`TauCeti.SmoothTwoForm.lintegral_floerEnergyDensity_comp_add_right`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 8.1
  (the inhomogeneous Cauchy–Riemann equation and its energy under changes of coordinates).
-/

public section

open Complex Filter Function MeasureTheory Set Topology
open scoped Manifold
open TauCeti.Complex (realChart realChart_apply realChart_add_mul_realChart_sub_div
  realChart_sub_div_realChart_add_mul realChart_add_mul_injective tendsto_realChart_add_mul
  tendsto_realChart_sub_div)

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M}

/-- The affine map $`w \mapsto c + a w` has complex derivative {lean}`a`. -/
private theorem hasDerivAt_add_mul (c a w : ℂ) : HasDerivAt (fun w ↦ c + a * w) a w := by
  simpa using ((hasDerivAt_id w).const_mul a).const_add c

/-- *The Floer equation read through an affine map.* If {lean}`u` solves the Floer equation for
{lean}`K` at {lean}`c + a * equivRealProdCLM.symm w`, then $`u \circ (w \mapsto c + a w)` solves it
at {lean}`w` for the datum $`w \mapsto K(c + a w) \circ (a \cdot)`. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {u : ℝ × ℝ → M} {c a : ℂ} {w : ℝ × ℝ}
    {J : AlmostComplexStructure (TangentSpace I (u (realChart (fun w ↦ c + a * w) w)))}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (fun w ↦ c + a * w) w))
    (hK1 : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (c + a * equivRealProdCLM.symm w) x 1)
      (u (realChart (fun w ↦ c + a * w) w)))
    (hKI : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (c + a * equivRealProdCLM.symm w) x Complex.I)
      (u (realChart (fun w ↦ c + a * w) w)))
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u
        (realChart (fun w ↦ c + a * w) w)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv
        (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp (ContinuousLinearMap.mul ℝ ℂ a) 1)
        (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp (ContinuousLinearMap.mul ℝ ℂ a)
          Complex.I)
        (u ∘ realChart fun w ↦ c + a * w) w).toLinearMap := by
  have hsymm := TauCeti.Complex.equivRealProdCLM_symm_realChart (fun w ↦ c + a * w) w
  rw [← perturbationPullback_realChart_add_mul_stdComplexLineReal,
    ← perturbationPullback_realChart_add_mul_stdComplexLineImag]
  exact ω.isComplexLinearMap_perturbedMFDeriv_perturbationPullback
    (TauCeti.Complex.hasFDerivAt_realChart (hasDerivAt_add_mul c a _)).differentiableAt hu
    (by simpa only [hsymm] using hK1) (by simpa only [hsymm] using hKI)
    (isComplexLinearMap_fderiv_realChart (hasDerivAt_add_mul c a _)) h

/-- *The energy density read through an affine map.* The Floer energy density of
$`u \circ (w \mapsto c + a w)` for the datum $`w \mapsto K(c + a w) \circ (a \cdot)` at {lean}`w` is
$`|a|^2` times that of {lean}`u` for {lean}`K` at {lean}`c + a * equivRealProdCLM.symm w`. -/
theorem floerEnergyDensity_comp_realChart_add_mul
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {u : ℝ × ℝ → M} {c a : ℂ} {w : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (fun w ↦ c + a * w) w))
    (hK1 : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (c + a * equivRealProdCLM.symm w) x 1)
      (u (realChart (fun w ↦ c + a * w) w)))
    (hKI : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (c + a * equivRealProdCLM.symm w) x Complex.I)
      (u (realChart (fun w ↦ c + a * w) w))) :
    ω.floerEnergyDensity
        (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp (ContinuousLinearMap.mul ℝ ℂ a) 1)
        (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp (ContinuousLinearMap.mul ℝ ℂ a)
          Complex.I)
        (u ∘ realChart fun w ↦ c + a * w) w =
      Complex.normSq a * ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u
        (realChart (fun w ↦ c + a * w) w) := by
  have hsymm := TauCeti.Complex.equivRealProdCLM_symm_realChart (fun w ↦ c + a * w) w
  rw [← perturbationPullback_realChart_add_mul_stdComplexLineReal,
    ← perturbationPullback_realChart_add_mul_stdComplexLineImag,
    ω.floerEnergyDensity_perturbationPullback
      (TauCeti.Complex.hasFDerivAt_realChart (hasDerivAt_add_mul c a _)).differentiableAt hu
      (by simpa only [hsymm] using hK1) (by simpa only [hsymm] using hKI),
    TauCeti.Complex.det_fderiv_realChart (hasDerivAt_add_mul c a _)]


/-- *The energy read through an affine map.* For $`a \ne 0`, the energy of
$`u \circ (w \mapsto c + a w)` for the datum $`w \mapsto K(c + a w) \circ (a \cdot)` over a
measurable set {lean}`s` is the energy of {lean}`u` for {lean}`K` over the image of {lean}`s`. -/
theorem setLIntegral_floerEnergyDensity_comp_realChart_add_mul
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {u : ℝ × ℝ → M} {c a : ℂ} (ha : a ≠ 0) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s)
    (hd : ∀ z ∈ (realChart fun w ↦ c + a * w) '' s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z ∧
      MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (equivRealProdCLM.symm z) x 1) (u z) ∧
      MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u z)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp (ContinuousLinearMap.mul ℝ ℂ a) 1)
        (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp (ContinuousLinearMap.mul ℝ ℂ a)
          Complex.I)
        (u ∘ realChart fun w ↦ c + a * w) z) =
      ∫⁻ z in (realChart fun w ↦ c + a * w) '' s, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) := by
  have hφ (z : ℝ × ℝ) := TauCeti.Complex.hasFDerivAt_realChart (hasDerivAt_add_mul c a
    (equivRealProdCLM.symm z))
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun z _ ↦ (hφ z).hasFDerivWithinAt) (realChart_add_mul_injective ha).injOn]
  refine setLIntegral_congr_fun hs fun z hz ↦ ?_
  have hsymm := TauCeti.Complex.equivRealProdCLM_symm_realChart (fun w ↦ c + a * w) z
  obtain ⟨hu, hK1, hKI⟩ := hd _ (mem_image_of_mem _ hz)
  rw [floerEnergyDensity_comp_realChart_add_mul hu (by simpa only [hsymm] using hK1)
    (by simpa only [hsymm] using hKI), ← (hφ z).fderiv,
    TauCeti.Complex.det_fderiv_realChart (hasDerivAt_add_mul c a _),
    abs_of_nonneg (Complex.normSq_nonneg a), ENNReal.ofReal_mul (Complex.normSq_nonneg a)]

/-- *Energy concentration along converging affine maps.* Let $`A_n(w) = c_n + a_n w` with
$`c_n \to c_0`, $`a_n \to a_0`, $`a_n \ne 0`, map an open set {lean}`Û` into open sets $`U_n`, on
whose images the maps $`u_n` and the components of the data $`K_n` are differentiable. If every
neighbourhood of {lean}`y` eventually carries energy at least {lean}`d` for the energy measures on
{lean}`Û` of the readings $`u_n \circ A_n`, for the data $`w \mapsto K_n(A_n w) \circ (a_n \cdot)`,
then every neighbourhood of $`A_0 y` eventually carries energy at least {lean}`d` for the energy
measures of the $`u_n` on $`U_n`. -/
theorem eventually_le_withDensity_of_tendsto_realChart_add_mul
    {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ} {u : ℕ → ℝ × ℝ → M} {c a : ℕ → ℂ} {c₀ a₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 c₀)) (ha : Tendsto a atTop (𝓝 a₀)) (hak : ∀ n, a n ≠ 0)
    {Û : Set (ℝ × ℝ)} (hÛ : IsOpen Û) {U : ℕ → Set (ℝ × ℝ)}
    (hÛU : ∀ n, MapsTo (realChart fun w ↦ c n + a n * w) Û (U n))
    (hd : ∀ n, ∀ z ∈ (realChart fun w ↦ c n + a n * w) '' Û,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u n) z ∧
      MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K n (equivRealProdCLM.symm z) x 1) (u n z) ∧
      MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K n (equivRealProdCLM.symm z) x Complex.I) (u n z))
    {y : ℝ × ℝ} {d : ENNReal}
    (h : ∀ N ∈ 𝓝 y, ∀ᶠ n in atTop, d ≤ (volume.restrict Û).withDensity (fun z ↦ ENNReal.ofReal
      (ω.floerEnergyDensity
        (fun z x ↦ (K n (c n + a n * equivRealProdCLM.symm z) x).comp
          (ContinuousLinearMap.mul ℝ ℂ (a n)) 1)
        (fun z x ↦ (K n (c n + a n * equivRealProdCLM.symm z) x).comp
          (ContinuousLinearMap.mul ℝ ℂ (a n)) Complex.I)
        (u n ∘ realChart fun w ↦ c n + a n * w) z)) N) :
    ∀ N ∈ 𝓝 (realChart (fun w ↦ c₀ + a₀ * w) y), ∀ᶠ n in atTop,
      d ≤ (volume.restrict (U n)).withDensity (fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K n (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K n (equivRealProdCLM.symm z) x Complex.I) (u n) z)) N := by
  intro N hN
  -- Near `y` and for large `n`, the affine maps land in the interior of `N`.
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1
    ((tendsto_realChart_add_mul hc ha y).eventually (interior_mem_nhds.2 hN))
  obtain ⟨t, htb, ht, hyt⟩ := _root_.eventually_nhds_iff.1 hpb
  filter_upwards [h t (ht.mem_nhds hyt), hpa] with n hn hpan
  have hts : MeasurableSet (t ∩ Û) := (ht.inter hÛ).measurableSet
  have himg : (realChart fun w ↦ c n + a n * w) '' (t ∩ Û) ⊆ interior N ∩ U n := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hab hpan (htb z hz.1), hÛU n hz.2⟩
  refine hn.trans (le_trans ?_ (measure_mono interior_subset))
  rw [withDensity_apply _ ht.measurableSet, withDensity_apply _ isOpen_interior.measurableSet,
    Measure.restrict_restrict ht.measurableSet,
    Measure.restrict_restrict isOpen_interior.measurableSet,
    setLIntegral_floerEnergyDensity_comp_realChart_add_mul (hak n) hts
      fun z hz ↦ hd n z (image_mono inter_subset_right hz)]
  exact lintegral_mono_set himg

/-- *Bounds on the energy densities along converging affine maps.* Let $`A_n(w) = c_n + a_n w` with
$`c_n \to c_0`, $`a_n \to a_0 \ne 0`, and let the maps $`u_n` and the components of the data $`K_n`
be differentiable on the images $`A_n(\hat{U})` of an open set {lean}`Û`. If the energy densities of
the readings $`u_n \circ A_n`, for the data $`w \mapsto K_n(A_n w) \circ (a_n \cdot)`, are
eventually bounded on a neighbourhood of a point {lean}`y ∈ Û`, then the energy densities of the
$`u_n` are eventually bounded on a neighbourhood of $`A_0 y`. -/
theorem exists_mem_nhds_forall_floerEnergyDensity_le_of_tendsto_realChart_add_mul
    {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ} {u : ℕ → ℝ × ℝ → M} {c a : ℕ → ℂ} {c₀ a₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 c₀)) (ha : Tendsto a atTop (𝓝 a₀)) (ha₀ : a₀ ≠ 0)
    (hak : ∀ n, a n ≠ 0) {Û : Set (ℝ × ℝ)} (hÛ : IsOpen Û)
    (hd : ∀ n, ∀ z ∈ (realChart fun w ↦ c n + a n * w) '' Û,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u n) z ∧
      MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K n (equivRealProdCLM.symm z) x 1) (u n z) ∧
      MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K n (equivRealProdCLM.symm z) x Complex.I) (u n z))
    {y : ℝ × ℝ} (hy : y ∈ Û)
    (h : ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N, ω.floerEnergyDensity
      (fun z x ↦ (K n (c n + a n * equivRealProdCLM.symm z) x).comp
        (ContinuousLinearMap.mul ℝ ℂ (a n)) 1)
      (fun z x ↦ (K n (c n + a n * equivRealProdCLM.symm z) x).comp
        (ContinuousLinearMap.mul ℝ ℂ (a n)) Complex.I)
      (u n ∘ realChart fun w ↦ c n + a n * w) x ≤ A) :
    ∃ N ∈ 𝓝 (realChart (fun w ↦ c₀ + a₀ * w) y), ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N,
      ω.floerEnergyDensity (fun z x ↦ K n (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K n (equivRealProdCLM.symm z) x Complex.I) (u n) x ≤ A := by
  obtain ⟨N, hN, A, hA⟩ := h
  have hpos : 0 < Complex.normSq a₀ / 2 := half_pos (Complex.normSq_pos.2 ha₀)
  -- Near `A₀ y` and for large `n`, the inverse affine maps land in `N ∩ Û`.
  have hB := tendsto_realChart_sub_div hc ha ha₀ (realChart (fun w ↦ c₀ + a₀ * w) y)
  rw [realChart_sub_div_realChart_add_mul ha₀] at hB
  obtain ⟨pa, hpa, pb, hpb, hab⟩ :=
    Filter.eventually_prod_iff.1 (hB.eventually (inter_mem hN (hÛ.mem_nhds hy)))
  refine ⟨{x | pb x}, hpb, max A 0 / (Complex.normSq a₀ / 2), ?_⟩
  filter_upwards [hA, hpa, ((Complex.continuous_normSq.tendsto a₀).comp ha).eventually
    (lt_mem_nhds (half_lt_self (Complex.normSq_pos.2 ha₀)))] with n hn hpan hnorm x hx
  -- The point `x` is `Aₙ w` for a point `w` of `N ∩ Û`, where the density is `|aₙ|²` times that of
  -- the reading.
  set w := realChart (fun w ↦ (w - c n) / a n) x
  have hw : w ∈ N ∩ Û := hab hpan hx
  have hxw : realChart (fun w ↦ c n + a n * w) w = x :=
    realChart_add_mul_realChart_sub_div (hak n) x
  have hsymm := TauCeti.Complex.equivRealProdCLM_symm_realChart (fun w ↦ c n + a n * w) w
  obtain ⟨hu, hK1, hKI⟩ := hd n _ (mem_image_of_mem _ hw.2)
  have heq := floerEnergyDensity_comp_realChart_add_mul (ω := ω) hu
    (by simpa only [hsymm] using hK1) (by simpa only [hsymm] using hKI)
  rw [hxw] at heq
  have hle : Complex.normSq (a n) *
      ω.floerEnergyDensity (fun z x ↦ K n (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K n (equivRealProdCLM.symm z) x Complex.I) (u n) x ≤ max A 0 :=
    heq ▸ (hn w hw.1).trans (le_max_left _ _)
  rcases lt_or_ge (ω.floerEnergyDensity (fun z x ↦ K n (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K n (equivRealProdCLM.symm z) x Complex.I) (u n) x) 0 with h0 | h0
  · exact h0.le.trans (div_nonneg (le_max_right _ _) hpos.le)
  · rw [le_div_iff₀ hpos, mul_comm]
    exact (mul_le_mul_of_nonneg_right hnorm.le h0).trans hle

end TauCeti.SmoothTwoForm
