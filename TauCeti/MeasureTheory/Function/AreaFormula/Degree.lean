/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
public import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree formula for integrals

Let $`E` be a finite-dimensional real inner product space and $`f : E \to E` a proper differentiable
map. For every almost everywhere strongly measurable $`g : E \to F` with values in a real normed
space such that $`\det Df(x) \cdot g(f(x))` is integrable,

$`\int \det Df(x) \cdot g(f(x)) \, dx = \deg f \cdot \int g(y) \, dy`,

where $`\deg f` is the homological degree of $`f` for any orientation of $`E`, used on both source
and target
({forward}`TauCeti.HomologicalOrientation.integral_det_fderiv_smul_comp_eq_degree_smul_integral`).
In particular this holds for a proper $`C^1` map $`f` and every continuous compactly supported $`g`
({forward (full := TauCeti.HomologicalOrientation.integral_det_fderiv_smul_comp_eq_degree_smul_integral_of_hasCompactSupport)}`integral_det_fderiv_smul_comp_eq_degree_smul_integral_of_hasCompactSupport`).
For a two-form $`\beta = b dy_1 \land dy_2` on the plane the pullback is
$`f^* \beta = (b \circ f) \det Df \, dx_1 \land dx_2`, so this is the classical formula
$`\int f^* \beta = \deg f \int \beta` for compactly supported top-degree forms, here proved with the
degree defined by local homology rather than by counting preimages of regular values or by de Rham
cohomology.

The proof has two halves. The first is the signed area formula with multiplicity
({name}`TauCeti.integral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul`), valid for any
map, any almost everywhere strongly measurable $`g`, and integrable $`\det Df \cdot g \circ f`:

$`\int \det Df(x) \cdot g(f(x)) \, dx = \int (N^+(y) - N^-(y)) \cdot g(y) \, dy`,

where $`N^\pm(y)` is the number of preimages of $`y` at which $`\det Df` is positive, respectively
negative. It splits the regular set into the measurable sets where the Jacobian is positive and
negative, where the area formula with multiplicity
({name}`TauCeti.lintegral_normDet_fderiv_mul_eq_lintegral_tsum_of_injective_fderiv`) identifies the
pushforward of $`|\det Df| \, dx` with the counting density $`N^\pm(y) \, dy`
({name}`TauCeti.map_withDensity_abs_det_fderiv_eq_withDensity_encard`). For a proper $`C^1` map and
a continuous compactly supported $`g` the integrand is continuous with compact support, hence
integrable. The second half is that $`N^+(y) - N^-(y) = \deg f` at every regular value $`y`
({name}`TauCeti.HomologicalOrientation.degree_eq_ncard_sub_ncard`), and that almost every point is a
regular value by Sard's theorem
({name}`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`).

The formula also holds for a proper map $`f : U \to V` between open subsets of $`E`, with $`V`
preconnected, which agrees on $`U` with a map $`\varphi : E \to E` differentiable on $`U`, and a
$`g` almost everywhere strongly measurable on $`V` with $`\det D\varphi \cdot g \circ \varphi`
integrable on $`U`:

$`\int_U \det D\varphi(x) \cdot g(\varphi(x)) \, dx = \deg f \cdot \int_V g(y) \, dy`,

where $`\deg f` is the degree of $`f` for the orientations of $`U` and $`V` restricted from that of
$`E`
({forward}`TauCeti.HomologicalOrientation.integral_det_fderiv_smul_comp_eq_degree_comap_smul_integral`).
When $`\varphi` is $`C^1` on $`U` and $`g` is continuous with compact support in $`V`, the
integrability is automatic
({forward (full := TauCeti.HomologicalOrientation.integral_det_fderiv_smul_comp_eq_degree_comap_smul_integral_of_hasCompactSupport)}`integral_det_fderiv_smul_comp_eq_degree_comap_smul_integral_of_hasCompactSupport`).
For a proper $`C^1` self-map $`\theta` of an open disc $`D` in the plane this is
$`\int_D \theta^* \beta = \deg \theta \int_D \beta` for compactly supported two-forms $`\beta` on
$`D`. The proof applies the signed area formula on $`U`
({name}`TauCeti.setIntegral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul`) to the
extension of $`g` by zero off $`V`, which agrees with $`g` along $`\varphi` on $`U`, with the degree
of $`f` identified with the signed fibre count of $`U` over a regular value by
{name}`TauCeti.HomologicalOrientation.degree_comap_eq_ncard_sub_ncard`.

## Main results

* {forward}`TauCeti.HomologicalOrientation.integral_det_fderiv_smul_comp_eq_degree_smul_integral`:
  the degree formula.
* {forward (full := TauCeti.HomologicalOrientation.integral_det_fderiv_smul_comp_eq_degree_smul_integral_of_hasCompactSupport)}`integral_det_fderiv_smul_comp_eq_degree_smul_integral_of_hasCompactSupport`:
  the degree formula for continuous compactly supported functions.
* {forward}`TauCeti.HomologicalOrientation.integral_det_fderiv_smul_comp_eq_degree_comap_smul_integral`:
  the degree formula for maps between open subsets.
* {forward (full := TauCeti.HomologicalOrientation.integral_det_fderiv_smul_comp_eq_degree_comap_smul_integral_of_hasCompactSupport)}`integral_det_fderiv_smul_comp_eq_degree_comap_smul_integral_of_hasCompactSupport`:
  the degree formula for maps between open subsets and continuous compactly supported functions.

## References

* J. W. Milnor, _Topology from the Differentiable Viewpoint_, University Press of Virginia, 1965,
  §5.
* L. C. Evans, R. F. Gariepy, _Measure Theory and Fine Properties of Functions_, revised edition,
  §3.3 (the area formula).
-/

public section

noncomputable section

open Set Function MeasureTheory Measure Module
open scoped ENNReal Topology

namespace TauCeti

namespace HomologicalOrientation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- *The degree formula for integrals.* Let {lean}`o` be an orientation of the finite-dimensional
real inner product space {lean}`E`, and let $`f : E \to E` be a proper differentiable map. For every
almost everywhere strongly measurable $`g : E \to F` such that $`\det Df(x) \cdot g(f(x))` is
integrable,

$`\int \det Df(x) \cdot g(f(x)) \, dx = \deg f \cdot \int g(y) \, dy`,

where $`\deg f` is the degree of {lean}`f` for the orientation {lean}`o` on both source and target.
-/
theorem integral_det_fderiv_smul_comp_eq_degree_smul_integral (o : HomologicalOrientation E E n)
    (hE : finrank ℝ E = n) {f : C(E, E)} (hd : Differentiable ℝ f) (hp : IsProperMap f)
    {g : E → F} (hg : AEStronglyMeasurable g volume)
    (hint : Integrable fun x ↦ (fderiv ℝ f x).det • g (f x)) :
    ∫ x, (fderiv ℝ f x).det • g (f x) = o.degree o hE f • ∫ y, g y := by
  -- By Sard's theorem almost every point is a regular value.
  have hsard : ∀ᵐ y, ∀ x ∈ f ⁻¹' {y}, (fderiv ℝ f x).det ≠ 0 := by
    have h0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume) (f := f)
      (s := {x | (fderiv ℝ f x).det = 0}) (fun x _ ↦ (hd x).hasFDerivAt.hasFDerivWithinAt)
      fun x hx ↦ hx
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy x hx hJx
    exact hy ⟨x, hJx, hx⟩
  -- Over a regular value the signed fibre count is the degree.
  rw [integral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul hg hint,
    ← Int.cast_smul_eq_zsmul ℝ, ← integral_smul]
  refine integral_congr_ae (hsard.mono fun y hy ↦ ?_)
  simp [signedFiberCount_univ, o.degree_eq_ncard_sub_ncard hE hp (fun x _ ↦ (hd x).hasFDerivAt) hy]

/-- *The degree formula for integrals of compactly supported functions.* Let {lean}`o` be an
orientation of the finite-dimensional real inner product space {lean}`E`, and let $`f : E \to E` be
a proper $`C^1` map. For every continuous compactly supported $`g : E \to F`,

$`\int \det Df(x) \cdot g(f(x)) \, dx = \deg f \cdot \int g(y) \, dy`,

where $`\deg f` is the degree of {lean}`f` for the orientation {lean}`o` on both source and target.
-/
theorem integral_det_fderiv_smul_comp_eq_degree_smul_integral_of_hasCompactSupport
    (o : HomologicalOrientation E E n) (hE : finrank ℝ E = n) {f : C(E, E)} (hf : ContDiff ℝ 1 f)
    (hp : IsProperMap f) {g : E → F} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ x, (fderiv ℝ f x).det • g (f x) = o.degree o hE f • ∫ y, g y := by
  -- The integrand is continuous with compact support, since `f` is proper.
  have hgf : HasCompactSupport (g ∘ f) :=
    IsCompact.of_isClosed_subset (hp.isCompact_preimage hgc) (isClosed_tsupport _)
      (closure_minimal (by rw [support_comp_eq_preimage]; exact preimage_mono (subset_tsupport g))
        ((isClosed_tsupport g).preimage f.continuous))
  exact o.integral_det_fderiv_smul_comp_eq_degree_smul_integral hE (hf.differentiable one_ne_zero)
    hp hg.aestronglyMeasurable
    (((ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv one_ne_zero)).smul
      (hg.comp f.continuous)).integrable_of_hasCompactSupport hgf.smul_left)

/-- *The degree formula for integrals over open subsets.* Let {lean}`o` be an orientation of the
finite-dimensional real inner product space {lean}`E`, let {lean}`U` and {lean}`V` be open subsets
of {lean}`E`, oriented by restricting {lean}`o`, with {lean}`V` preconnected, and let $`f : U \to V`
be a proper map agreeing on {lean}`U` with a map $`\varphi : E \to E` differentiable on {lean}`U`.
For every $`g : E \to F` almost everywhere strongly measurable on {lean}`V` such that
$`\det D\varphi(x) \cdot g(\varphi(x))` is integrable on {lean}`U`,

$`\int_U \det D\varphi(x) \cdot g(\varphi(x)) \, dx = \deg f \cdot \int_V g(y) \, dy`,

where $`\deg f` is the degree of $`f : U \to V`. Since {lean}`φ` maps {lean}`U` into {lean}`V`, the
values of {lean}`g` off {lean}`V` play no role. -/
theorem integral_det_fderiv_smul_comp_eq_degree_comap_smul_integral
    (o : HomologicalOrientation E E n) (hE : finrank ℝ E = n) {U V : TopologicalSpace.Opens E}
    [PreconnectedSpace V] {f : C(U, V)} (hp : IsProperMap f) {φ : E → E}
    (hφ : ∀ z : U, φ z = f z) (hφd : DifferentiableOn ℝ φ U) {g : E → F}
    (hg : AEStronglyMeasurable g (volume.restrict V))
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ φ x).det • g (φ x)) U) :
    ∫ x in U, (fderiv ℝ φ x).det • g (φ x) =
      (o.comap U.isOpenEmbedding').degree (o.comap V.isOpenEmbedding') hE f • ∫ y in V, g y := by
  classical
  have hd : ∀ x ∈ (U : Set E), HasFDerivAt φ (fderiv ℝ φ x) x := fun x hx ↦
    ((hφd x hx).differentiableAt (U.isOpen.mem_nhds hx)).hasFDerivAt
  -- By Sard's theorem almost every point is a regular value of `φ` on `U`.
  have hsard : ∀ᵐ y, ∀ x ∈ (U : Set E), φ x = y → (fderiv ℝ φ x).det ≠ 0 := by
    have h0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume) (f := φ)
      (s := (U : Set E) ∩ {x | (fderiv ℝ φ x).det = 0})
      (fun x hx ↦ (hd x hx.1).hasFDerivWithinAt) fun x hx ↦ hx.2
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy x hx hxy hJx
    exact hy ⟨x, ⟨hx, hJx⟩, hxy⟩
  -- Since `φ` maps `U` into `V`, `g` may be replaced by its extension by zero off `V`.
  have hgφ : EqOn (fun x ↦ (fderiv ℝ φ x).det • (V : Set E).indicator g (φ x))
      (fun x ↦ (fderiv ℝ φ x).det • g (φ x)) U := fun x hx ↦ by
    have hxV : φ x ∈ (V : Set E) := (hφ ⟨x, hx⟩).symm ▸ (f ⟨x, hx⟩).property
    simp only [indicator_of_mem hxV]
  rw [← setIntegral_congr_fun U.isOpen.measurableSet hgφ,
    ← integral_indicator V.isOpen.measurableSet,
    setIntegral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul
      U.isOpen.measurableSet.nullMeasurableSet
      ((aestronglyMeasurable_indicator_iff V.isOpen.measurableSet).2 hg)
      (hint.congr_fun hgφ.symm U.isOpen.measurableSet),
    ← Int.cast_smul_eq_zsmul ℝ, ← integral_smul]
  -- At a regular value in `V`, the signed fibre count of `U` is the degree.
  refine integral_congr_ae (hsard.mono fun y hy ↦ ?_)
  by_cases hyV : y ∈ (V : Set E)
  · dsimp only
    rw [signedFiberCount_def, o.degree_comap_eq_ncard_sub_ncard hE hp hφ (f' := fderiv ℝ φ)
      (y := ⟨y, hyV⟩) (fun x _ ↦ hd x x.property)
        fun x hx ↦ hy x x.property ((hφ x).trans (congrArg Subtype.val hx))]
  · simp [indicator_of_notMem hyV]

/-- *The degree formula for integrals of compactly supported functions over open subsets.* Let
{lean}`o` be an orientation of the finite-dimensional real inner product space {lean}`E`, let
{lean}`U` and {lean}`V` be open subsets of {lean}`E`, oriented by restricting {lean}`o`, with
{lean}`V` preconnected, and let $`f : U \to V` be a proper map agreeing on {lean}`U` with a map
$`\varphi : E \to E` that is $`C^1` on {lean}`U`. For every continuous compactly supported
$`g : E \to F` whose support lies in {lean}`V`,

$`\int_U \det D\varphi(x) \cdot g(\varphi(x)) \, dx = \deg f \cdot \int g(y) \, dy`,

where $`\deg f` is the degree of $`f : U \to V`. For an open disc $`U = V = D` in the plane and a
two-form $`\beta = b dy_1 \land dy_2` compactly supported in $`D`, this is
$`\int_D \theta^* \beta = \deg \theta \int_D \beta` for a proper $`C^1` self-map $`\theta` of $`D`.
-/
theorem integral_det_fderiv_smul_comp_eq_degree_comap_smul_integral_of_hasCompactSupport
    (o : HomologicalOrientation E E n) (hE : finrank ℝ E = n) {U V : TopologicalSpace.Opens E}
    [PreconnectedSpace V] {f : C(U, V)} (hp : IsProperMap f) {φ : E → E}
    (hφ : ∀ z : U, φ z = f z) (hφd : ContDiffOn ℝ 1 φ U) {g : E → F} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgV : tsupport g ⊆ V) :
    ∫ x in U, (fderiv ℝ φ x).det • g (φ x) =
      (o.comap U.isOpenEmbedding').degree (o.comap V.isOpenEmbedding') hE f • ∫ y, g y := by
  have hs : IsOpen (U : Set E) := U.isOpen
  have hJ : ContinuousOn (fun x ↦ (fderiv ℝ φ x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hφd.continuousOn_fderiv_of_isOpen hs le_rfl)
  -- The integrand is continuous on `U` and vanishes on `U` off the compact set `f⁻¹(supp g)`.
  have hK : IsCompact (Subtype.val ⁻¹' tsupport g : Set V) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset fun y hy ↦ ⟨⟨y, hgV hy⟩, rfl⟩]
    exact hgc
  have hC : IsCompact (Subtype.val '' (f ⁻¹' (Subtype.val ⁻¹' tsupport g))) :=
    (hp.isCompact_preimage hK).image continuous_subtypeVal
  have hCs : Subtype.val '' (f ⁻¹' (Subtype.val ⁻¹' tsupport g)) ⊆ U := by
    rintro _ ⟨z, -, rfl⟩
    exact z.property
  -- `g` vanishes off `V`, so its integral over `V` is its integral over `E`.
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (hgV h)]
  refine o.integral_det_fderiv_smul_comp_eq_degree_comap_smul_integral hE hp hφ
    (hφd.differentiableOn one_ne_zero) hg.aestronglyMeasurable ?_
  exact (((hJ.smul (hg.comp_continuousOn hφd.continuousOn)).mono hCs).integrableOn_compact'
    hC hC.measurableSet).of_forall_sdiff_eq_zero hs.measurableSet fun x hx ↦ by
      by_cases hgx : g (φ x) = 0
      · simp [hgx]
      · refine absurd ⟨⟨x, hx.1⟩, ?_, rfl⟩ hx.2
        rw [mem_preimage, mem_preimage, ← hφ]
        exact subset_tsupport g hgx

end HomologicalOrientation

end TauCeti
