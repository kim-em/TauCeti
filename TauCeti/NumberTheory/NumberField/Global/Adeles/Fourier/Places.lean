/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Finite.Places
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Pi
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Places
import scripts.DocRoles

set_option doc.verso true

/-!
# The adelic Fourier transform of a product over all places

Let $`K` be a number field with adeles $`\mathbb{A}_K = K_{\infty} \times \mathbb{A}_f`. For a
Schwartz function $`\varphi` on the mixed space
$`K_{\infty} \cong \mathbb{R}^{r_1} \times \mathbb{C}^{r_2}` and local functions
$`f_v : K_v \to \mathbb{C}` at the finite places with $`f_v = 1_{\mathcal{O}_v}` for all but
finitely many $`v`, consider the function
$`\varphi \otimes \prod'_v f_v : x \mapsto \varphi(x_{\infty}) \prod'_v f_v(x_v)` on
$`\mathbb{A}_K`.

The Fourier transform on $`\mathbb{A}_K` for the standard character and the self-dual measure
({forward_lean (ns := TauCeti.GlobalNumberFields)}`adeleSelfDualFourier`) of this function is
$`\mathcal{F}_{\infty} \varphi \otimes \prod'_v \mathcal{F}_v f_v`
({forward (full := TauCeti.GlobalNumberFields.adeleSelfDualFourier_adeleTensor_finprod)}`adeleSelfDualFourier_adeleTensor_finprod`),
where $`\mathcal{F}_{\infty} = \operatorname{mixedSchwartzFourier}(K)` is the transform on
$`K_{\infty}` for its self-dual measure and
$`\mathcal{F}_v = \operatorname{adicCompletionSelfDualFourier}(K, v)` is the transform on $`K_v` for
the standard character $`\psi_v` and its self-dual measure. So the self-dual transform acts place by
place, with no constant. For the normalized transform
{forward_lean (ns := TauCeti.GlobalNumberFields)}`adeleFourier` (measure
{forward_lean (ns := TauCeti.GlobalNumberFields)}`adeleHaar`) the finite factor carries the constant
$`|d_K|^{1/2}`
({forward (full := TauCeti.GlobalNumberFields.adeleFourier_adeleTensor_finprod)}`adeleFourier_adeleTensor_finprod`).
No integrability hypothesis on the $`f_v` is needed.

The right side is again a function of the same shape: $`\mathcal{F}_v f_v = 1_{\mathcal{O}_v}` for
all but finitely many $`v`
({name (full := TauCeti.GlobalNumberFields.eventually_adicCompletionSelfDualFourier_eq_indicator)}`eventually_adicCompletionSelfDualFourier_eq_indicator`).
So if moreover every $`f_v` is locally constant with compact support, then so is every
$`\mathcal{F}_v f_v`, and $`\mathcal{F}_{\infty} \varphi \otimes \prod'_v \mathcal{F}_v f_v` lies in
$`S(\mathbb{A}_K)`
({forward (full := TauCeti.GlobalNumberFields.adeleTensor_finprod_adicCompletionSelfDualFourier_mem_adeleSchwartzBruhat)}`adeleTensor_finprod_adicCompletionSelfDualFourier_mem_adeleSchwartzBruhat`).

The same holds on $`\mathbb{A}_K^{\iota}` for a finite type $`\iota`: for a Schwartz function
$`\varphi` on $`K_{\infty}^{\iota}` and $`f_v : K_v^{\iota} \to \mathbb{C}` with
$`f_v = 1_{\mathcal{O}_v^{\iota}}` for all but finitely many $`v`, the self-dual transform
{forward_lean (ns := TauCeti.GlobalNumberFields)}`adelePiFourier` on $`\mathbb{A}_K^{\iota}` takes
$`\varphi \otimes \prod'_v f_v` to
$`\operatorname{mixedPiFourier}(K, \iota, \varphi) \otimes \prod'_v \mathcal{F}_v f_v`
({forward (full := TauCeti.GlobalNumberFields.adelePiFourier_adelePiTensor_finprod)}`adelePiFourier_adelePiTensor_finprod`),
where $`\mathcal{F}_v = \operatorname{adicCompletionPiSelfDualFourier}(K, \iota, v)` is the
transform on $`K_v^{\iota}` for $`\psi_v` and the dot product. The finite factor is
{name (full := TauCeti.GlobalNumberFields.fourierIntegral_pi_finiteAdeleSelfDualHaar_finprod)}`fourierIntegral_pi_finiteAdeleSelfDualHaar_finprod`.
For locally constant compactly supported $`f_v`, the right side lies in $`S(\mathbb{A}_K^{\iota})`
({forward (full := TauCeti.GlobalNumberFields.adelePiTensor_finprod_adicCompletionPiSelfDualFourier_mem_adelePiSchwartzBruhat)}`adelePiTensor_finprod_adicCompletionPiSelfDualFourier_mem_adelePiSchwartzBruhat`).

## Main results

* {forward}`TauCeti.GlobalNumberFields.adeleSelfDualFourier_adeleTensor_finprod`:
  $`\mathcal{F}_{\mathrm{sd}}(\varphi \otimes \prod'_v f_v) = \mathcal{F}_{\infty} \varphi \otimes \prod'_v \mathcal{F}_v f_v`.
* {forward}`TauCeti.GlobalNumberFields.adeleFourier_adeleTensor_finprod`: the same for the
  normalized transform, with the factor $`|d_K|^{1/2}`.
* {forward}`TauCeti.GlobalNumberFields.adelePiFourier_adelePiTensor_finprod`: the self-dual
  transform on $`\mathbb{A}_K^{\iota}` of $`\varphi \otimes \prod'_v f_v` is
  $`\operatorname{mixedPiFourier}(K, \iota, \varphi) \otimes \prod'_v \mathcal{F}_v f_v`.
* {forward (full := TauCeti.GlobalNumberFields.adeleTensor_finprod_adicCompletionSelfDualFourier_mem_adeleSchwartzBruhat)}`adeleTensor_finprod_adicCompletionSelfDualFourier_mem_adeleSchwartzBruhat`,
  {forward (full := TauCeti.GlobalNumberFields.adelePiTensor_finprod_adicCompletionPiSelfDualFourier_mem_adelePiSchwartzBruhat)}`adelePiTensor_finprod_adicCompletionPiSelfDualFourier_mem_adelePiSchwartzBruhat`:
  for locally constant compactly supported $`f_v`, the right sides above lie in $`S(\mathbb{A}_K)`
  and $`S(\mathbb{A}_K^{\iota})`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §4.1.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
-/

public section

noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  NumberField.mixedEmbedding SchwartzMap

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- *The normalized adelic transform of a product over all places.* Let {lean}`φ` be a Schwartz
function on the mixed space and let $`f_v : K_v \to \mathbb{C}` with $`f_v = 1_{\mathcal{O}_v}` for
all but finitely many finite places $`v`. The transform {name}`adeleFourier` of
$`\varphi \otimes \prod'_v f_v` is
$`\mathcal{F}_{\infty} \varphi \otimes |d_K|^{1/2} \prod'_v \mathcal{F}_v f_v`, where
$`\mathcal{F}_{\infty} = \operatorname{mixedSchwartzFourier}(K)` and $`\mathcal{F}_v` is the
self-dual transform at $`v`. -/
theorem adeleFourier_adeleTensor_finprod (φ : 𝓢(mixedSpace K, ℂ))
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ}
    (hf : ∀ᶠ v in cofinite, f v = (v.adicCompletionIntegers K : Set _).indicator 1) :
    adeleFourier K (adeleTensor K φ fun x ↦ ∏ᶠ v, f v (x v)) =
      adeleTensor K (mixedSchwartzFourier K φ) fun y ↦
        √|(discr K : ℝ)| * ∏ᶠ v, adicCompletionSelfDualFourier K v (f v) (y v) := by
  rw [adeleFourier_adeleTensor]
  exact congrArg _ (funext (finiteAdeleFourier_finprod hf))

open scoped Classical in
/-- *The self-dual adelic transform of a product over all places is the product of the local
transforms.* Let {lean}`φ` be a Schwartz function on the mixed space and let
$`f_v : K_v \to \mathbb{C}` with $`f_v = 1_{\mathcal{O}_v}` for all but finitely many finite places
$`v`. The self-dual transform of $`\varphi \otimes \prod'_v f_v` is
$`\mathcal{F}_{\infty} \varphi \otimes \prod'_v \mathcal{F}_v f_v`, where
$`\mathcal{F}_{\infty} = \operatorname{mixedSchwartzFourier}(K)` and $`\mathcal{F}_v` is the
self-dual transform at $`v`. -/
theorem adeleSelfDualFourier_adeleTensor_finprod (φ : 𝓢(mixedSpace K, ℂ))
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ}
    (hf : ∀ᶠ v in cofinite, f v = (v.adicCompletionIntegers K : Set _).indicator 1) :
    adeleSelfDualFourier K (adeleTensor K φ fun x ↦ ∏ᶠ v, f v (x v)) =
      adeleTensor K (mixedSchwartzFourier K φ) fun y ↦
        ∏ᶠ v, adicCompletionSelfDualFourier K v (f v) (y v) := by
  have hs : (√|(discr K : ℝ)| : ℂ) ≠ 0 := by exact_mod_cast (sqrt_abs_cast_discr_pos K).ne'
  rw [adeleSelfDualFourier_eq_smul, adeleFourier_adeleTensor_finprod φ hf]
  ext y
  rw [Pi.smul_apply, adeleTensor_apply, adeleTensor_apply, Complex.real_smul,
    Complex.ofReal_inv]
  field_simp

open scoped Classical in
/-- *The transform of a restricted tensor is Schwartz–Bruhat.* If every $`f_v : K_v \to \mathbb{C}`
is locally constant with compact support and $`f_v = 1_{\mathcal{O}_v}` for all but finitely many
places $`v`, then for every Schwartz function {lean}`φ` on the mixed space,
$`\mathcal{F}_{\infty} \varphi \otimes \prod'_v \mathcal{F}_v f_v`, the self-dual transform of
$`\varphi \otimes \prod'_v f_v`, lies in $`S(\mathbb{A}_K)`. Here
$`\mathcal{F}_{\infty} = \operatorname{mixedSchwartzFourier}(K)` and $`\mathcal{F}_v` is the
self-dual transform at $`v`. -/
theorem adeleTensor_finprod_adicCompletionSelfDualFourier_mem_adeleSchwartzBruhat
    (φ : 𝓢(mixedSpace K, ℂ)) {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ}
    (hf : ∀ v, IsLocallyConstant (f v)) (hfc : ∀ v, HasCompactSupport (f v))
    (hfO : ∀ᶠ v in cofinite, f v = (v.adicCompletionIntegers K : Set _).indicator 1) :
    (adeleTensor K (mixedSchwartzFourier K φ) fun y ↦
      ∏ᶠ v, adicCompletionSelfDualFourier K v (f v) (y v)) ∈ adeleSchwartzBruhat K :=
  adeleTensor_finprod_mem_adeleSchwartzBruhat _
    (fun v ↦ isLocallyConstant_adicCompletionSelfDualFourier (hfc v))
    (fun v ↦ hasCompactSupport_adicCompletionSelfDualFourier (hf v) (hfc v))
    (eventually_adicCompletionSelfDualFourier_eq_indicator hfO)

/-! ## Products over the places on $`\mathbb{A}_K^{\iota}` -/

section Pi

open Set

variable {ι : Type*} [Fintype ι]

open scoped Classical in
/-- *The transform on $`\mathbb{A}_K^{\iota}` of a product over all places is the product of the
local transforms.* Let {lean}`φ` be a Schwartz function on $`K_{\infty}^{\iota}` and let
$`f_v : K_v^{\iota} \to \mathbb{C}` with $`f_v = 1_{\mathcal{O}_v^{\iota}}` for all but finitely
many finite places $`v`. The self-dual transform on $`\mathbb{A}_K^{\iota}` of
$`\varphi \otimes \prod'_v f_v` is
$`\operatorname{mixedPiFourier}(K, \iota, \varphi) \otimes \prod'_v \mathcal{F}_v f_v`, where
$`\mathcal{F}_v` is the self-dual transform on $`K_v^{\iota}`. -/
theorem adelePiFourier_adelePiTensor_finprod (φ : 𝓢(ι → mixedSpace K, ℂ))
    {f : ∀ v : HeightOneSpectrum (𝓞 K), (ι → v.adicCompletion K) → ℂ}
    (hf : ∀ᶠ v in cofinite,
      f v = (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) :
    adelePiFourier K ι (adelePiTensor K φ fun x ↦ ∏ᶠ v, f v fun i ↦ x i v) =
      adelePiTensor K (mixedPiFourier K ι φ) fun y ↦
        ∏ᶠ v, adicCompletionPiSelfDualFourier K ι v (f v) fun i ↦ y i v := by
  rw [adelePiFourier_adelePiTensor]
  exact congrArg _ (funext (fourierIntegral_pi_finiteAdeleSelfDualHaar_finprod hf))

open scoped Classical in
/-- *The transform of a restricted tensor on $`\mathbb{A}_K^{\iota}` is Schwartz–Bruhat.* If every
$`f_v : K_v^{\iota} \to \mathbb{C}` is locally constant with compact support and
$`f_v = 1_{\mathcal{O}_v^{\iota}}` for all but finitely many places $`v`, then for every Schwartz
function {lean}`φ` on $`K_{\infty}^{\iota}`,
$`\operatorname{mixedPiFourier}(K, \iota, \varphi) \otimes \prod'_v \mathcal{F}_v f_v`, the
self-dual transform of $`\varphi \otimes \prod'_v f_v`, lies in $`S(\mathbb{A}_K^{\iota})`. Here
$`\mathcal{F}_v` is the self-dual transform on $`K_v^{\iota}`. -/
theorem adelePiTensor_finprod_adicCompletionPiSelfDualFourier_mem_adelePiSchwartzBruhat
    (φ : 𝓢(ι → mixedSpace K, ℂ))
    {f : ∀ v : HeightOneSpectrum (𝓞 K), (ι → v.adicCompletion K) → ℂ}
    (hf : ∀ v, IsLocallyConstant (f v)) (hfc : ∀ v, HasCompactSupport (f v))
    (hfO : ∀ᶠ v in cofinite,
      f v = (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) :
    (adelePiTensor K (mixedPiFourier K ι φ) fun y ↦
      ∏ᶠ v, adicCompletionPiSelfDualFourier K ι v (f v) fun i ↦ y i v) ∈
      adelePiSchwartzBruhat K ι :=
  adelePiTensor_finprod_mem_adelePiSchwartzBruhat _
    (fun v ↦ isLocallyConstant_adicCompletionPiSelfDualFourier (hfc v))
    (fun v ↦ hasCompactSupport_adicCompletionPiSelfDualFourier (hf v) (hfc v))
    (eventually_adicCompletionPiSelfDualFourier_eq_indicator hfO)

end Pi

end TauCeti.GlobalNumberFields
