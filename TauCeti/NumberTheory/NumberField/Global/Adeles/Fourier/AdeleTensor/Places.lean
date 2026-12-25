/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Place
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Places
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fourier transform of products over the places on $`V_{\mathbb{A}}`

Let $`K` be a number field and $`V_{\mathbb{A}} = \mathbb{A}_K \otimes_{K} V` an adelic vector space
with a nondegenerate bilinear form $`B`, a basis $`b` of $`V` and its $`B`-dual basis $`c`, indexed
by a finite type $`\iota`. For a Schwartz function $`\varphi` on $`K_{\infty}^{\iota}` and local
functions $`f_v : K_v^{\iota} \to \mathbb{C}` with $`f_v = 1_{\mathcal{O}_v^{\iota}}` for all but
finitely many finite places $`v`, the transform for $`\psi (B_{\mathbb{A}} (\cdot, \cdot))` and the
self-dual measure takes $`\varphi \otimes \prod_{v} f_v` read in the coordinates of $`c` to
$`\operatorname{mixedPiFourier}(K, \iota, \varphi) \otimes \prod_{v} \mathcal{F}_v f_v` read in the
coordinates of $`b`
({forward (full := TauCeti.GlobalNumberFields.fourierIntegral_baseChange_adelePiTensor_finprod)}`fourierIntegral_baseChange_adelePiTensor_finprod`),
where $`\mathcal{F}_v` is the self-dual transform on $`K_v^{\iota}`
({forward_lean (ns := TauCeti.GlobalNumberFields)}`adicCompletionPiSelfDualFourier`). This combines
the statement on $`\mathbb{A}_K^{\iota}`
({name (full := TauCeti.GlobalNumberFields.adelePiFourier_adelePiTensor_finprod)}`adelePiFourier_adelePiTensor_finprod`)
with the comparison of the two transforms
({name (full := TauCeti.GlobalNumberFields.fourierIntegral_baseChange_eq_adelePiFourier)}`fourierIntegral_baseChange_eq_adelePiFourier`).

The same statement holds with intrinsic local factors. The component $`x_v \in K_v \otimes_{K} V` of
$`x \in V_{\mathbb{A}}` at a finite place $`v` is $`\operatorname{adeleTensorProj}(K, V, v, x)`, and
its coordinates in $`b_v` are the $`v`-components of the coordinates of $`x` in $`b_{\mathbb{A}}`
({name (full := TauCeti.GlobalNumberFields.repr_baseChange_adeleTensorProj)}`repr_baseChange_adeleTensorProj`,
in {module}`TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Place`). For
$`f_v : K_v \otimes_{K} V \to \mathbb{C}` equal to the indicator of the $`\mathcal{O}_v`-span of
$`c` for all but finitely many $`v`, the transform of
$`x \mapsto \varphi(c\text{-coordinates of } x_{\infty}) \cdot \prod_{v} f_v(x_v)` is
$`y \mapsto \left(\prod_{v} |\det G_b|_v^{1/2}\right) \cdot \operatorname{mixedPiFourier}(K, \iota, \varphi)(b\text{-coordinates of } y_{\infty}) \cdot \prod_{v} \mathcal{F}_v f_v(y_v)`,
with $`G_b` the Gram matrix of $`B` in $`b` and $`\mathcal{F}_v` the self-dual transform on
$`K_v \otimes_{K} V` for $`\psi_v (B_v (\cdot, \cdot))`
({forward_lean (ns := TauCeti.GlobalNumberFields)}`adicCompletionTensorSelfDualFourier`)
({forward (full := TauCeti.GlobalNumberFields.fourierIntegral_baseChange_finprod_adeleTensorProj)}`fourierIntegral_baseChange_finprod_adeleTensorProj`).
The local factors are compared with the coordinate ones by
{name (full := TauCeti.GlobalNumberFields.adicCompletionTensorSelfDualFourier_comp_equivFun_symm)}`adicCompletionTensorSelfDualFourier_comp_equivFun_symm`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.fourierIntegral_baseChange_adelePiTensor_finprod`: the
  transform on $`V_{\mathbb{A}}` of a product over all places, in the coordinates of a basis and its
  dual basis.
* {forward}`TauCeti.GlobalNumberFields.fourierIntegral_baseChange_finprod_adeleTensorProj`: the
  transform on $`V_{\mathbb{A}}` of a product over all places with local factors on
  $`K_v \otimes_{K} V`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §4.1.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
-/

public section

noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Module NumberField
  NumberField.mixedEmbedding SchwartzMap Set Function
open scoped NumberField.AdeleRing TensorProduct nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- *Local factors at almost all places in coordinates*: if $`f_v` is the indicator of the
$`\mathcal{O}_v`-span of the basis $`c_v` of $`K_v \otimes_{K} V` for all but finitely many $`v`,
then $`f_v` read in the coordinates of $`c_v` is the indicator of $`\mathcal{O}_v^{\iota}` for all
but finitely many $`v`. -/
theorem eventually_comp_equivFun_symm_eq_indicator {κ : Type*} [Finite κ] (c : Basis κ K V)
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K ⊗[K] V → ℂ}
    (hf : ∀ᶠ v in cofinite, f v = ((c.baseChange (v.adicCompletion K)).equivFun.symm ''
        univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) :
    ∀ᶠ v in cofinite, f v ∘ (c.baseChange (v.adicCompletion K)).equivFun.symm =
      (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1 := by
  classical
  filter_upwards [hf] with v hv
  funext t
  simp [hv, LinearEquiv.image_symm_eq_preimage, Set.indicator_apply]

variable [FiniteDimensional K V] {B : LinearMap.BilinForm K V}

open scoped Classical in
/-- *The local factor at $`y_v` in coordinates*: for a nondegenerate {lean}`B`, a basis {lean}`b` of
{lean}`V` and its {lean}`B`-dual basis $`c`, the self-dual transform on $`K_v^{\iota}` of {lean}`f`
read in the coordinates of $`c`, at the {lean}`v`-components of the $`b_{\mathbb{A}}`-coordinates of
$`y \in V_{\mathbb{A}}`, is $`|\det G_b|_v^{1/2}` times the self-dual transform of {lean}`f` on
$`K_v \otimes_{K} V` at $`y_v`. -/
private theorem adicCompletionPiSelfDualFourier_comp_equivFun_symm_adeleTensorProj
    (hB : B.Nondegenerate) (b : Basis ι K V) (v : HeightOneSpectrum (𝓞 K))
    [TopologicalSpace (v.adicCompletion K ⊗[K] V)]
    [IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] V)]
    [MeasurableSpace (v.adicCompletion K ⊗[K] V)] [BorelSpace (v.adicCompletion K ⊗[K] V)]
    (f : v.adicCompletion K ⊗[K] V → ℂ) (y : 𝔸[K] ⊗[K] V) :
    adicCompletionPiSelfDualFourier K ι v
        (f ∘ ((B.dualBasis hB b).baseChange (v.adicCompletion K)).equivFun.symm)
        (fun i ↦ ((b.baseChange 𝔸[K]).equivFun y i).2 v) =
      (NNReal.sqrt (normalizedAbsoluteValue (v.adicCompletion K)
          (algebraMap K (v.adicCompletion K) (LinearMap.BilinForm.toMatrix b B).det)) : ℝ) *
        adicCompletionTensorSelfDualFourier K B v f (adeleTensorProj K V v y) := by
  have hr : (NNReal.sqrt (normalizedAbsoluteValue (v.adicCompletion K)
      (algebraMap K (v.adicCompletion K) (LinearMap.BilinForm.toMatrix b B).det)) : ℝ) ≠ 0 := by
    simpa using (algebraMap K (v.adicCompletion K)).injective.ne
      ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hB)
  have h := congrFun (adicCompletionTensorSelfDualFourier_comp_equivFun_symm hB b v f)
    fun i ↦ ((b.baseChange 𝔸[K]).equivFun y i).2 v
  rw [comp_apply, ← adeleTensorProj_eq_equivFun_symm, Pi.smul_apply] at h
  rw [h, Complex.real_smul, Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.2 hr]

open scoped Classical in
/-- *The intrinsic local transforms at $`y_v` are almost all $`1`*: for a nondegenerate {lean}`B`, a
basis {lean}`b` of {lean}`V` with {lean}`B`-dual basis $`c`, $`f_v` the indicator of the
$`\mathcal{O}_v`-span of $`c` for all but finitely many $`v`, and $`y \in V_{\mathbb{A}}`, the
values $`\mathcal{F}_v f_v (y_v)` of the self-dual transforms on $`K_v \otimes_{K} V` are $`1` for
all but finitely many $`v`. -/
theorem hasFiniteMulSupport_adicCompletionTensorSelfDualFourier_adeleTensorProj
    [∀ v : HeightOneSpectrum (𝓞 K), TopologicalSpace (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K),
      IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K ⊗[K] V)]
    {κ : Type*} [Finite κ] (hB : B.Nondegenerate) (b : Basis κ K V)
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K ⊗[K] V → ℂ}
    (hf : ∀ᶠ v in cofinite, f v =
      (((B.dualBasis hB b).baseChange (v.adicCompletion K)).equivFun.symm ''
        univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1)
    (y : 𝔸[K] ⊗[K] V) :
    HasFiniteMulSupport fun v ↦
      adicCompletionTensorSelfDualFourier K B v (f v) (adeleTensorProj K V v y) := by
  have := Fintype.ofFinite κ
  refine hasFiniteMulSupport_iff_eventually_eq_one.2 ?_
  filter_upwards [eventually_normalizedAbsoluteValue_det_toMatrix_eq_one hB b,
    eventually_adicCompletionPiSelfDualFourier_eq_indicator
      (eventually_comp_equivFun_symm_eq_indicator _ hf),
    eventually_all.2 fun i ↦
      ((b.baseChange 𝔸[K]).equivFun y i).2.cofinite_mem_adicCompletionIntegers] with v hv hFv hyv
  have h := adicCompletionPiSelfDualFourier_comp_equivFun_symm_adeleTensorProj hB b v (f v) y
  rw [hFv, indicator_of_mem fun i _ ↦ hyv i, Pi.one_apply, hv] at h
  simpa using h.symm

variable [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]
  [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)]

open scoped Classical in
/-- *The transform on $`V_{\mathbb{A}}` of a product over all places.* Let {lean}`B` be a
nondegenerate bilinear form on {lean}`V`, {lean}`b` a basis of {lean}`V` and $`c` its {lean}`B`-dual
basis. For a Schwartz function {lean}`φ` on $`K_{\infty}^{\iota}` and
$`f_v : K_v^{\iota} \to \mathbb{C}` with $`f_v = 1_{\mathcal{O}_v^{\iota}}` for all but finitely
many finite places $`v`, the transform for $`\psi (B_{\mathbb{A}} (\cdot, \cdot))` and the self-dual
measure of $`\varphi \otimes \prod_{v} f_v` read in the coordinates of $`c` is
$`\operatorname{mixedPiFourier}(K, \iota, \varphi) \otimes \prod_{v} \mathcal{F}_v f_v` read in the
coordinates of {lean}`b`, where $`\mathcal{F}_v` is the self-dual transform on $`K_v^{\iota}`. -/
theorem fourierIntegral_baseChange_adelePiTensor_finprod (hB : B.Nondegenerate) (b : Basis ι K V)
    (φ : 𝓢(ι → mixedSpace K, ℂ))
    {f : ∀ v : HeightOneSpectrum (𝓞 K), (ι → v.adicCompletion K) → ℂ}
    (hf : ∀ᶠ v in cofinite,
      f v = (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        ((adelePiTensor K φ fun x ↦ ∏ᶠ v, f v fun i ↦ x i v) ∘
          ((B.dualBasis hB b).baseChange 𝔸[K]).equivFun) =
      (adelePiTensor K (mixedPiFourier K ι φ) fun y ↦
          ∏ᶠ v, adicCompletionPiSelfDualFourier K ι v (f v) fun i ↦ y i v) ∘
        (b.baseChange 𝔸[K]).equivFun := by
  funext y
  rw [fourierIntegral_baseChange_eq_adelePiFourier hB b, comp_apply,
    ← adelePiFourier_adelePiTensor_finprod φ hf]
  refine congrFun (congrArg _ (funext fun x ↦ ?_)) _
  rw [comp_apply, comp_apply, LinearEquiv.apply_symm_apply]

open scoped Classical in
/-- *The transform on $`V_{\mathbb{A}}` of a product of local factors on $`K_v \otimes_{K} V`.* Let
{lean}`B` be a nondegenerate bilinear form on {lean}`V`, {lean}`b` a basis of {lean}`V`, $`c` its
{lean}`B`-dual basis and $`G_b` the Gram matrix of {lean}`B` in {lean}`b`. Let {lean}`φ` be a
Schwartz function on $`K_{\infty}^{\iota}` and $`f_v : K_v \otimes_{K} V \to \mathbb{C}` with $`f_v`
the indicator of the $`\mathcal{O}_v`-span of $`c` for all but finitely many finite places $`v`.
Then the transform for $`\psi (B_{\mathbb{A}} (\cdot, \cdot))` and the self-dual measure of
$`x \mapsto \varphi(c\text{-coordinates of } x_{\infty}) \cdot \prod_{v} f_v(x_v)` is
$`y \mapsto \left(\prod_{v} |\det G_b|_v^{1/2}\right) \cdot \operatorname{mixedPiFourier}(K, \iota, \varphi)(b\text{-coordinates of } y_{\infty}) \cdot \prod_{v} \mathcal{F}_v f_v(y_v)`,
where $`\mathcal{F}_v` is the self-dual transform on $`K_v \otimes_{K} V` for
$`\psi_v (B_v (\cdot, \cdot))`. -/
theorem fourierIntegral_baseChange_finprod_adeleTensorProj
    [∀ v : HeightOneSpectrum (𝓞 K), TopologicalSpace (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K),
      IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K ⊗[K] V)]
    (hB : B.Nondegenerate) (b : Basis ι K V) (φ : 𝓢(ι → mixedSpace K, ℂ))
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K ⊗[K] V → ℂ}
    (hf : ∀ᶠ v in cofinite, f v =
      (((B.dualBasis hB b).baseChange (v.adicCompletion K)).equivFun.symm ''
        univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        (fun x ↦ φ (fun i ↦ eMixed (((B.dualBasis hB b).baseChange 𝔸[K]).equivFun x i).1) *
          ∏ᶠ v, f v (adeleTensorProj K V v x)) =
      (∏ᶠ v : HeightOneSpectrum (𝓞 K), (NNReal.sqrt (normalizedAbsoluteValue (v.adicCompletion K)
          (algebraMap K (v.adicCompletion K) (LinearMap.BilinForm.toMatrix b B).det)) : ℝ)) •
        fun y ↦ mixedPiFourier K ι φ (fun i ↦ eMixed ((b.baseChange 𝔸[K]).equivFun y i).1) *
          ∏ᶠ v, adicCompletionTensorSelfDualFourier K B v (f v) (adeleTensorProj K V v y) := by
  set r : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ NNReal.sqrt (normalizedAbsoluteValue
    (v.adicCompletion K) (algebraMap K (v.adicCompletion K) (LinearMap.BilinForm.toMatrix b B).det))
  have hr : ∀ᶠ v in cofinite, r v = 1 :=
    (eventually_normalizedAbsoluteValue_det_toMatrix_eq_one hB b).mono fun v hv ↦ by
      simp only [r]
      rw [hv]
      simp
  have hrfin' : HasFiniteMulSupport fun v ↦ (r v : ℂ) :=
    hasFiniteMulSupport_iff_eventually_eq_one.2 (hr.mono fun v hv ↦ by rw [hv, Complex.ofReal_one])
  -- read the function in the coordinates of `c` and apply the coordinate statement
  have hfun : (fun x ↦ φ (fun i ↦ eMixed (((B.dualBasis hB b).baseChange 𝔸[K]).equivFun x i).1) *
        ∏ᶠ v, f v (adeleTensorProj K V v x)) =
      (adelePiTensor K φ fun x ↦ ∏ᶠ v, (f v ∘
        ((B.dualBasis hB b).baseChange (v.adicCompletion K)).equivFun.symm) fun i ↦ x i v) ∘
        ((B.dualBasis hB b).baseChange 𝔸[K]).equivFun := by
    funext x
    simp only [comp_apply, adelePiTensor_apply, ← adeleTensorProj_eq_equivFun_symm]
  rw [hfun, fourierIntegral_baseChange_adelePiTensor_finprod hB b φ
    (eventually_comp_equivFun_symm_eq_indicator _ hf)]
  funext y
  simp only [comp_apply, adelePiTensor_apply,
    adicCompletionPiSelfDualFourier_comp_equivFun_symm_adeleTensorProj, Pi.smul_apply,
    Complex.real_smul]
  -- the coercion `ℝ → ℂ` is the ring homomorphism `Complex.ofRealHom`, so it commutes with `∏ᶠ`
  have hcoe : ((∏ᶠ v, r v : ℝ) : ℂ) = ∏ᶠ v, (r v : ℂ) :=
    map_finprod Complex.ofRealHom (hasFiniteMulSupport_iff_eventually_eq_one.2 hr)
  rw [finprod_mul_distrib hrfin'
    (hasFiniteMulSupport_adicCompletionTensorSelfDualFourier_adeleTensorProj hB b hf y), hcoe]
  ring

end TauCeti.GlobalNumberFields
