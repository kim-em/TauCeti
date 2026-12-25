/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Infinite.Partial
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Partial Fourier transforms on $`\mathbb{A}_K^{\iota} \times \mathbb{A}_K^{\kappa}`

Let $`K` be a number field and $`\iota`, $`\kappa` finite types. Read
$`\mathbb{A}_K^{\iota \oplus \kappa}` as $`\mathbb{A}_K^{\iota} \times \mathbb{A}_K^{\kappa}`,
writing {forward_lean}`Sum.elim a z` for the point with coordinates $`a` on $`\iota` and $`z` on
$`\kappa`. The partial Fourier transform in the second variable is

$`\mathcal{F}_{\kappa} f(a, y) = \int \psi\left(-\sum_k z_k y_k\right) f(a, z) \, dz`
({forward (full := TauCeti.GlobalNumberFields.adelePiPartialFourier)}`adelePiPartialFourier`),

the self-dual transform $`\operatorname{adelePiFourier}(K, \kappa)` of the fibre $`f (a, \cdot)`,
for the standard character $`\psi` and the product $`dz` of the self-dual measures. It is the
partial transform along the decomposition $`\mathbb{A}_K^{\iota} \oplus \mathbb{A}_K^{\kappa}`,
which is orthogonal for the dot product.

On a tensor $`\varphi \otimes \prod_j g_j` the partial transform is the tensor of the partial
transform of $`\varphi` on
$`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota} \times (\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\kappa}`
for the trace pairing ({forward_lean (ns := TauCeti.GlobalNumberFields)}`mixedPiPartialFourier`,
from {module}`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Infinite.Partial`) with the
$`g_j` for $`j \in \iota` and the finite transforms $`|d_K|^{-1/2} \mathcal{F}_f g_j` for
$`j \in \kappa`
({forward (full := TauCeti.GlobalNumberFields.adelePiPartialFourier_adelePiTensor_prod)}`adelePiPartialFourier_adelePiTensor_prod`):
the fibre of the tensor is a tensor on $`\mathbb{A}_K^{\kappa}`, and the transform on
$`\mathbb{A}_K^{\kappa}` acts factorwise
({name (full := TauCeti.GlobalNumberFields.adelePiFourier_adelePiTensor_prod)}`adelePiFourier_adelePiTensor_prod`).
Hence:

* the fibres $`z \mapsto f (a, z)` of $`f \in S(\mathbb{A}_K^{\iota \oplus \kappa})` lie in
  $`S(\mathbb{A}_K^{\kappa})`
  ({forward (full := TauCeti.GlobalNumberFields.comp_sumElim_mem_adelePiSchwartzBruhat)}`comp_sumElim_mem_adelePiSchwartzBruhat`);
* $`\mathcal{F}_{\kappa}` preserves $`S(\mathbb{A}_K^{\iota \oplus \kappa})`
  ({forward (full := TauCeti.GlobalNumberFields.adelePiPartialFourier_mem_adelePiSchwartzBruhat)}`adelePiPartialFourier_mem_adelePiSchwartzBruhat`)
  and $`\mathcal{F}_{\kappa}(\mathcal{F}_{\kappa} f)(a, y) = f(a, -y)` there
  ({forward (full := TauCeti.GlobalNumberFields.adelePiPartialFourier_adelePiPartialFourier)}`adelePiPartialFourier_adelePiPartialFourier`);
* integration along $`\mathbb{A}_K^{\kappa}` maps $`S(\mathbb{A}_K^{\iota \oplus \kappa})` to
  $`S(\mathbb{A}_K^{\iota})`
  ({forward (full := TauCeti.GlobalNumberFields.integral_comp_sumElim_mem_adelePiSchwartzBruhat)}`integral_comp_sumElim_mem_adelePiSchwartzBruhat`),
  since $`\int f(a, z) \, dz = \mathcal{F}_{\kappa} f(a, 0)` and $`a \mapsto (a, 0)` has the linear
  left inverse $`x \mapsto x|_{\iota}`
  ({name (full := TauCeti.GlobalNumberFields.comp_linearMap_mem_adelePiSchwartzBruhat)}`comp_linearMap_mem_adelePiSchwartzBruhat`).

By Fubini's theorem the transform on $`\mathbb{A}_K^{\iota \oplus \kappa}` is the transform on
$`\mathbb{A}_K^{\iota}` of the partial transform
({forward (full := TauCeti.GlobalNumberFields.adelePiFourier_sumElim)}`adelePiFourier_sumElim`).
Together with partial inversion this gives the transform of a restriction in coordinates: for
$`W = K^{\iota} \subseteq K^{\iota \oplus \kappa}` with the dot product, $`W^{\perp} = K^{\kappa}`,
and the transform of the restriction $`a \mapsto f (a, 0)` to $`W_{\mathbb{A}}` is
$`y \mapsto \int \hat{f}(y, z) \, dz`, the integral along $`W^{\perp}_{\mathbb{A}}`
({forward (full := TauCeti.GlobalNumberFields.adelePiFourier_comp_sumElim_zero)}`adelePiFourier_comp_sumElim_zero`).

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.adelePiPartialFourier`: the partial transform
  $`\mathcal{F}_{\kappa}` on $`\mathbb{A}_K^{\iota \oplus \kappa}`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.comp_sumElim_mem_adelePiSchwartzBruhat`: fibres of
  Schwartz–Bruhat functions are Schwartz–Bruhat.
* {forward}`TauCeti.GlobalNumberFields.adelePiPartialFourier_adelePiTensor_prod`:
  $`\mathcal{F}_{\kappa}` acts factorwise.
* {forward}`TauCeti.GlobalNumberFields.adelePiPartialFourier_mem_adelePiSchwartzBruhat`,
  {forward}`TauCeti.GlobalNumberFields.adelePiPartialFourier_adelePiPartialFourier`:
  $`\mathcal{F}_{\kappa}` preserves $`S(\mathbb{A}_K^{\iota \oplus \kappa})` and is inverted by
  itself up to $`y \mapsto -y`.
* {forward}`TauCeti.GlobalNumberFields.integral_comp_sumElim_mem_adelePiSchwartzBruhat`: integration
  along $`\mathbb{A}_K^{\kappa}` preserves the Schwartz–Bruhat class.
* {forward}`TauCeti.GlobalNumberFields.adelePiFourier_sumElim`:
  $`\mathcal{F} = \mathcal{F}_{\iota} \circ \mathcal{F}_{\kappa}` (Fubini).
* {forward}`TauCeti.GlobalNumberFields.adelePiFourier_comp_sumElim_zero`: the transform of
  $`f (\cdot, 0)` is $`y \mapsto \int \hat{f}(y, z) \, dz`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels
  and A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §4.1.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
-/

public section
noncomputable section

open IsDedekindDomain MeasureTheory NumberField NumberField.mixedEmbedding SchwartzMap Function
  TauCeti.NumberField.mixedEmbedding
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

/-! ### The definition -/

variable (K ι κ) in
/-- *The partial Fourier transform in the second variable on
$`\mathbb{A}_K^{\iota} \times \mathbb{A}_K^{\kappa}`*:
$`\mathcal{F}_{\kappa} f(a, y) = \int \psi\left(-\sum_k z_k y_k\right) f(a, z) \, dz`, the self-dual
transform {lean}`adelePiFourier K κ` of the fibre $`z \mapsto f (a, z)`. Here
$`\mathbb{A}_K^{\iota} \times \mathbb{A}_K^{\kappa}` is $`\mathbb{A}_K^{\iota \oplus \kappa}`, with
$`(a, z)` written {forward_lean}`Sum.elim a z`. -/
def adelePiPartialFourier (f : (ι ⊕ κ → 𝔸[K]) → ℂ) (x : ι ⊕ κ → 𝔸[K]) : ℂ :=
  adelePiFourier K κ (fun z ↦ f (Sum.elim (fun i ↦ x (.inl i)) z)) fun k ↦ x (.inr k)

omit [Fintype ι] in
/-- The partial transform at $`(a, y)` is the transform on $`\mathbb{A}_K^{\kappa}` of the fibre
through {lean}`a` at {lean}`y`. -/
theorem adelePiPartialFourier_sumElim (f : (ι ⊕ κ → 𝔸[K]) → ℂ) (a : ι → 𝔸[K]) (y : κ → 𝔸[K]) :
    adelePiPartialFourier K ι κ f (Sum.elim a y) =
      adelePiFourier K κ (fun z ↦ f (Sum.elim a z)) y :=
  (rfl)

omit [Fintype ι] in
/-- The partial transform at $`(a, 0)` is the integral of {lean}`f` along
$`a + \mathbb{A}_K^{\kappa}`. -/
theorem adelePiPartialFourier_sumElim_zero (f : (ι ⊕ κ → 𝔸[K]) → ℂ) (a : ι → 𝔸[K]) :
    adelePiPartialFourier K ι κ f (Sum.elim a 0) =
      ∫ z, f (Sum.elim a z) ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K := by
  simp [adelePiPartialFourier_sumElim, adelePiFourier_apply]

omit [Fintype ι] in
/-- The partial transform is $`\mathbb{C}`-homogeneous. -/
theorem adelePiPartialFourier_smul (c : ℂ) (f : (ι ⊕ κ → 𝔸[K]) → ℂ) :
    adelePiPartialFourier K ι κ (c • f) = c • adelePiPartialFourier K ι κ f := by
  funext x
  exact congrFun (adelePiFourier_smul (K := K) (ι := κ) c _) _

omit [Fintype ι] in
/-- The partial transform of zero is zero. -/
@[simp]
theorem adelePiPartialFourier_zero : adelePiPartialFourier K ι κ 0 = 0 := by
  simpa using adelePiPartialFourier_smul (K := K) (ι := ι) (κ := κ) 0 0

/-! ### Tensors -/

omit [Fintype ι] [Fintype κ] in
/-- Taking the archimedean part in each coordinate commutes with {name}`Sum.elim`. -/
private theorem eMixed_fst_sumElim (a : ι → 𝔸[K]) (z : κ → 𝔸[K]) :
    (fun j ↦ eMixed (Sum.elim a z j).1) =
      Sum.elim (fun i ↦ eMixed (a i).1) fun k ↦ eMixed (z k).1 :=
  Sum.comp_elim (fun x : 𝔸[K] ↦ eMixed x.1) a z

open scoped Classical in
/-- The fibre of a tensor $`\varphi \otimes \prod_j g_j` on $`\mathbb{A}_K^{\iota \oplus \kappa}`
through {lean}`a` is a tensor on $`\mathbb{A}_K^{\kappa}`. -/
private theorem adelePiTensor_prod_sumElim (φ : 𝓢(ι ⊕ κ → mixedSpace K, ℂ))
    (g : ι ⊕ κ → 𝔸f → ℂ) (a : ι → 𝔸[K]) :
    (fun z ↦ adelePiTensor K φ (fun b ↦ ∏ j, g j (b j)) (Sum.elim a z)) =
      (∏ i, g (.inl i) (a i).2) • adelePiTensor K
        (mixedPiSliceRight K ι κ (fun i ↦ eMixed (a i).1) φ) fun b ↦ ∏ k, g (.inr k) (b k) := by
  funext z
  simp only [adelePiTensor_apply, Pi.smul_apply, smul_eq_mul, mixedPiSliceRight_apply,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, eMixed_fst_sumElim]
  ring

open scoped Classical in
/-- *The partial transform acts factorwise*: the partial transform of $`\varphi \otimes \prod_j g_j`
is the tensor of the archimedean partial transform of {lean}`φ` with $`g_j` for $`j \in \iota` and
$`|d_K|^{-1/2} \mathcal{F}_f g_j` for $`j \in \kappa`. No hypothesis on the $`g_j` is needed. -/
theorem adelePiPartialFourier_adelePiTensor_prod (φ : 𝓢(ι ⊕ κ → mixedSpace K, ℂ))
    (g : ι ⊕ κ → 𝔸f → ℂ) :
    adelePiPartialFourier K ι κ (adelePiTensor K φ fun b ↦ ∏ j, g j (b j)) =
      adelePiTensor K (mixedPiPartialFourier K ι κ φ) fun b ↦ ∏ j, Sum.elim (fun i ↦ g (.inl i))
        (fun k z ↦ (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) * finiteAdeleFourier K (g (.inr k)) z) j
          (b j) := by
  funext x
  rw [← Sum.elim_comp_inl_inr x, comp_def, comp_def, adelePiPartialFourier_sumElim,
    adelePiTensor_prod_sumElim, adelePiFourier_smul, adelePiFourier_adelePiTensor_prod]
  simp only [Pi.smul_apply, smul_eq_mul, adelePiTensor_apply, eMixed_fst_sumElim,
    mixedPiPartialFourier_sumElim_eq_mixedPiFourier, Fintype.prod_sum_type, Sum.elim_inl,
    Sum.elim_inr]
  ring

/-! ### Fibres, preservation and inversion -/

/-- *Fibres of Schwartz–Bruhat functions*: for $`f \in S(\mathbb{A}_K^{\iota \oplus \kappa})` and
$`a \in \mathbb{A}_K^{\iota}`, the fibre $`z \mapsto f (a, z)` lies in $`S(\mathbb{A}_K^{\kappa})`.
-/
theorem comp_sumElim_mem_adelePiSchwartzBruhat {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) (a : ι → 𝔸[K]) :
    (fun z ↦ f (Sum.elim a z)) ∈ adelePiSchwartzBruhat K κ := by
  induction hf using adelePiSchwartzBruhat_induction with
  | tensor φ g hg hgc =>
    rw [adelePiTensor_prod_sumElim]
    exact Submodule.smul_mem _ _
      (adelePiTensor_prod_mem_adelePiSchwartzBruhat _ (fun _ ↦ hg _) fun _ ↦ hgc _)
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

omit [Fintype ι] in
/-- The partial transform is additive on functions whose fibres $`z \mapsto f (a, z)` are
integrable. -/
theorem adelePiPartialFourier_add {f g : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : ∀ a, Integrable (fun z ↦ f (Sum.elim a z)) (Measure.pi fun _ : κ ↦ adeleSelfDualHaar K))
    (hg : ∀ a, Integrable (fun z ↦ g (Sum.elim a z)) (Measure.pi fun _ : κ ↦ adeleSelfDualHaar K)) :
    adelePiPartialFourier K ι κ (f + g) =
      adelePiPartialFourier K ι κ f + adelePiPartialFourier K ι κ g := by
  funext x
  exact congrFun (adelePiFourier_add (hf _) (hg _)) _

/-- *The partial transform preserves $`S(\mathbb{A}_K^{\iota \oplus \kappa})`.* -/
theorem adelePiPartialFourier_mem_adelePiSchwartzBruhat {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) :
    adelePiPartialFourier K ι κ f ∈ adelePiSchwartzBruhat K (ι ⊕ κ) := by
  induction hf using adelePiSchwartzBruhat_induction with
  | tensor φ g hg hgc =>
    rw [adelePiPartialFourier_adelePiTensor_prod]
    refine adelePiTensor_prod_mem_adelePiSchwartzBruhat _ (fun j ↦ ?_) fun j ↦ ?_
    · cases j
      exacts [hg _, (IsLocallyConstant.const _).mul (isLocallyConstant_finiteAdeleFourier (hgc _))]
    · cases j
      exacts [hgc _, (hasCompactSupport_finiteAdeleFourier (hg _) (hgc _)).mul_left]
  | zero => simp
  | add f g hf hg hFf hFg =>
    rw [adelePiPartialFourier_add
      (fun a ↦ integrable_of_mem_adelePiSchwartzBruhat
        (comp_sumElim_mem_adelePiSchwartzBruhat hf a))
      (fun a ↦ integrable_of_mem_adelePiSchwartzBruhat
        (comp_sumElim_mem_adelePiSchwartzBruhat hg a))]
    exact add_mem hFf hFg
  | smul c f _ hFf =>
    rw [adelePiPartialFourier_smul]
    exact Submodule.smul_mem _ c hFf

/-- *Partial Fourier inversion on $`S(\mathbb{A}_K^{\iota \oplus \kappa})`*:
$`\mathcal{F}_{\kappa}(\mathcal{F}_{\kappa} f)(a, y) = f(a, -y)`. -/
theorem adelePiPartialFourier_adelePiPartialFourier {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) (a : ι → 𝔸[K]) (y : κ → 𝔸[K]) :
    adelePiPartialFourier K ι κ (adelePiPartialFourier K ι κ f) (Sum.elim a y) =
      f (Sum.elim a (-y)) := by
  simp only [adelePiPartialFourier_sumElim]
  exact adelePiFourier_adelePiFourier (comp_sumElim_mem_adelePiSchwartzBruhat hf a) y

/-! ### Integration along $`\mathbb{A}_K^{\kappa}` -/

/-- *Integration along $`\mathbb{A}_K^{\kappa}` preserves the Schwartz–Bruhat class*: for
$`f \in S(\mathbb{A}_K^{\iota \oplus \kappa})`, $`a \mapsto \int f(a, z) \, dz` lies in
$`S(\mathbb{A}_K^{\iota})`. -/
theorem integral_comp_sumElim_mem_adelePiSchwartzBruhat {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) :
    (fun a : ι → 𝔸[K] ↦ ∫ z, f (Sum.elim a z) ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K) ∈
      adelePiSchwartzBruhat K ι := by
  -- The integral is `a ↦ 𝓕_κ f (a, 0)`, the pullback of `𝓕_κ f` along `a ↦ (a, 0)`, which has
  -- the linear left inverse `x ↦ x|_ι`.
  let e := LinearEquiv.sumArrowLequivProdArrow ι κ 𝔸[K] 𝔸[K]
  have hT (a : ι → 𝔸[K]) : e.symm (a, 0) = Sum.elim a 0 := by
    rw [← Sum.elim_comp_inl_inr (e.symm (a, 0))]
    simp only [e, comp_def, LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl,
      LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr]
  convert comp_linearMap_mem_adelePiSchwartzBruhat (e.symm.toLinearMap ∘ₗ LinearMap.inl _ _ _)
    (LinearMap.fst _ _ _ ∘ₗ e.toLinearMap) (fun a ↦ by simp)
    (adelePiPartialFourier_mem_adelePiSchwartzBruhat hf) using 1
  funext a
  simp [hT, adelePiPartialFourier_sumElim_zero]

/-! ### Fubini and the transform of the restriction -/

/-- Reading $`\mathbb{A}_K^{\iota \oplus \kappa}` as
$`\mathbb{A}_K^{\iota} \times \mathbb{A}_K^{\kappa}` preserves the products of the self-dual
measures. -/
private theorem measurePreserving_sumElim :
    MeasurePreserving (fun p : (ι → 𝔸[K]) × (κ → 𝔸[K]) ↦ Sum.elim p.1 p.2)
      ((Measure.pi fun _ : ι ↦ adeleSelfDualHaar K).prod
        (Measure.pi fun _ : κ ↦ adeleSelfDualHaar K))
      (Measure.pi fun _ : ι ⊕ κ ↦ adeleSelfDualHaar K) :=
  measurePreserving_sumPiEquivProdPi_symm (X := fun _ : ι ⊕ κ ↦ 𝔸[K]) fun _ ↦ adeleSelfDualHaar K

omit [Fintype ι] [Fintype κ] in
private theorem measurableEmbedding_sumElim :
    MeasurableEmbedding fun p : (ι → 𝔸[K]) × (κ → 𝔸[K]) ↦ Sum.elim p.1 p.2 :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ κ ↦ 𝔸[K]).symm.measurableEmbedding

/-- The character $`\psi\left(-\sum_j x_j w_j\right)` of $`\mathbb{A}_K^{\iota \oplus \kappa}` at
$`x = (b, z)`, $`w = (a, y)` splits. -/
private theorem adeleAddChar_neg_sum_sumElim (b a : ι → 𝔸[K]) (z y : κ → 𝔸[K]) :
    (adeleAddChar K (-∑ j, Sum.elim b z j * Sum.elim a y j) : ℂ) =
      adeleAddChar K (-∑ i, b i * a i) * adeleAddChar K (-∑ k, z k * y k) := by
  rw [Fintype.sum_sum_type, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- *Fubini for the partial transform*: for integrable {lean}`f` on
$`\mathbb{A}_K^{\iota \oplus \kappa}`, the transform $`\mathcal{F} f (a, y)` is the transform on
$`\mathbb{A}_K^{\iota}` of $`b \mapsto \mathcal{F}_{\kappa} f (b, y)` at {lean}`a`. -/
theorem adelePiFourier_sumElim {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : Integrable f (Measure.pi fun _ : ι ⊕ κ ↦ adeleSelfDualHaar K)) (a : ι → 𝔸[K])
    (y : κ → 𝔸[K]) :
    adelePiFourier K (ι ⊕ κ) f (Sum.elim a y) =
      adelePiFourier K ι (fun b ↦ adelePiPartialFourier K ι κ f (Sum.elim b y)) a := by
  have hI : Integrable (fun p : (ι → 𝔸[K]) × (κ → 𝔸[K]) ↦
      adeleAddChar K (-∑ j, Sum.elim p.1 p.2 j * Sum.elim a y j) • f (Sum.elim p.1 p.2))
      ((Measure.pi fun _ : ι ↦ adeleSelfDualHaar K).prod
        (Measure.pi fun _ : κ ↦ adeleSelfDualHaar K)) :=
    (measurePreserving_sumElim.integrable_comp_emb measurableEmbedding_sumElim).2
      (integrable_adeleAddChar_smul_of_integrable hf (Sum.elim a y))
  rw [adelePiFourier_apply, ← measurePreserving_sumElim.integral_comp measurableEmbedding_sumElim,
    integral_prod _ hI, adelePiFourier_apply]
  refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
  simp only [adelePiPartialFourier_sumElim, adelePiFourier_apply, Circle.smul_def,
    smul_eq_mul, adeleAddChar_neg_sum_sumElim, mul_assoc, integral_const_mul]

/-- *The transform of a restriction*: for $`f \in S(\mathbb{A}_K^{\iota \oplus \kappa})`, the
transform on $`\mathbb{A}_K^{\iota}` of the restriction $`a \mapsto f (a, 0)` to
$`W_{\mathbb{A}} = \mathbb{A}_K^{\iota}` is $`y \mapsto \int \hat{f}(y, z) \, dz`, the integral
along $`W^{\perp}_{\mathbb{A}} = \mathbb{A}_K^{\kappa}`, the complement for the dot product. -/
theorem adelePiFourier_comp_sumElim_zero {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) (y : ι → 𝔸[K]) :
    adelePiFourier K ι (fun a ↦ f (Sum.elim a 0)) y =
      ∫ z, adelePiFourier K (ι ⊕ κ) f (Sum.elim y z)
        ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K := by
  have hP := adelePiPartialFourier_mem_adelePiSchwartzBruhat (κ := κ) hf
  have hI : Integrable (uncurry fun (b : ι → 𝔸[K]) (z : κ → 𝔸[K]) ↦
      adeleAddChar K (-∑ i, b i * y i) • adelePiPartialFourier K ι κ f (Sum.elim b z))
      ((Measure.pi fun _ : ι ↦ adeleSelfDualHaar K).prod
        (Measure.pi fun _ : κ ↦ adeleSelfDualHaar K)) := by
    refine ((measurePreserving_sumElim.integrable_comp_emb measurableEmbedding_sumElim).2
      (integrable_adeleAddChar_smul_of_integrable (integrable_of_mem_adelePiSchwartzBruhat hP)
        (Sum.elim y 0))).congr (ae_of_all _ fun ⟨b, z⟩ ↦ ?_)
    simp only [comp_apply, uncurry_apply_pair, Circle.smul_def, smul_eq_mul,
      adeleAddChar_neg_sum_sumElim, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero,
      AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
  simp_rw [adelePiFourier_sumElim (integrable_of_mem_adelePiSchwartzBruhat hf),
    adelePiFourier_apply]
  rw [← integral_integral_swap hI]
  refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul, integral_const_mul,
    ← adelePiPartialFourier_sumElim_zero, adelePiPartialFourier_adelePiPartialFourier hf, neg_zero]

end TauCeti.GlobalNumberFields
