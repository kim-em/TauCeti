/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.Topology.Algebra.Ring.OpenAddSubgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Dilating adelic Schwartz–Bruhat functions by ideles

Let $`K` be a number field and $`a \in \mathbb{A}_K^{\times}` an idele. This file shows that the
adelic Schwartz–Bruhat space $`S(\mathbb{A}_K)` is stable under the dilation
$`f \mapsto f (a \cdot)` and computes the Fourier transform of a dilated function:

$`\mathcal{F}(f(a \cdot))(y) = \|a\|^{-1} \cdot \mathcal{F}f(a^{-1} y)`,

where $`\|a\|` is the idele norm. This is the change of variables $`x \mapsto a x`, which scales the
normalized Haar measure on $`\mathbb{A}_K` by $`\|a\|`
({name (full := TauCeti.GlobalNumberFields.map_adeleHaar_mul)}`map_adeleHaar_mul`), so it holds for
every function, without integrability hypotheses. For a principal idele $`\gamma \in K^{\times}` the
product formula $`\|\gamma\| = 1` removes the factor.

On a generator $`\varphi \otimes 1_{b + L}` of $`S(\mathbb{A}_K)` the dilation by
$`a = (a_{\infty}, a_f)` is $`\varphi (u \cdot) \otimes 1_{a_f^{-1} b + a_f^{-1} L}`, where
{forward_lean (ns := NumberField)}`u = IdeleGroup.toMixedUnits (RingOfIntegers K) K a` is
$`a_{\infty}` read in the mixed space
$`\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}`: multiplication by $`u` is an $`\mathbb{R}`-linear
automorphism of the mixed space
({forward_lean (ns := TauCeti.GlobalNumberFields)}`mixedSpaceMulIdele`), so $`\varphi (u \cdot)` is
again Schwartz, and $`a_f^{-1} L = \operatorname{comapMulLeft}(L, a_f)` is again a compact open
subgroup of $`\mathbb{A}_{K,f}`.

The dilations form a representation of the ideles on $`S(\mathbb{A}_K)`
({forward (full := TauCeti.GlobalNumberFields.adeleSchwartzBruhatDilation)}`adeleSchwartzBruhatDilation`),
and the Fourier transform intertwines $`r(a)` with $`\|a\|^{-1} r(a^{-1})`
({forward (full := TauCeti.GlobalNumberFields.adeleSchwartzBruhatFourier_dilation)}`adeleSchwartzBruhatFourier_dilation`).

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.adeleSchwartzBruhatDilation`: the representation
  $`a \mapsto (f \mapsto f (a \cdot))` of the ideles on $`S(\mathbb{A}_K)`, with inverse
  {forward_lean (ns := TauCeti.GlobalNumberFields)}`adeleSchwartzBruhatDilation K a⁻¹`
  ({forward (full := TauCeti.GlobalNumberFields.adeleSchwartzBruhatDilation_symm)}`adeleSchwartzBruhatDilation_symm`).

## Main results

* {forward}`TauCeti.GlobalNumberFields.comp_mul_mem_adeleSchwartzBruhat`: $`S(\mathbb{A}_K)` is
  stable under dilation by an idele.
* {forward}`TauCeti.GlobalNumberFields.integral_comp_mul_idele`:
  $`\int f(a x)\,dx = \|a\|^{-1} \int f(x)\,dx`.
* {forward}`TauCeti.GlobalNumberFields.adeleFourier_comp_mul`: the Fourier transform of
  $`f (a \cdot)` is $`\|a\|^{-1} \cdot \mathcal{F}f(a^{-1} \cdot)`.
* {forward}`TauCeti.GlobalNumberFields.adeleFourier_comp_algebraMap_mul`: for
  $`\gamma \in K^{\times}` the factor is $`1`.
* {forward}`TauCeti.GlobalNumberFields.adeleSchwartzBruhatFourier_dilation`: the same identity on
  $`S(\mathbb{A}_K)`, as an identity of Schwartz–Bruhat functions.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels
  and A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §4.2.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
* The Fourier dilation formula follows the source's Fourier dilation theorem (Theorem 2.2.3.2 of
  the formalised text) in the Riemann–Masullo formalisation,
  https://github.com/mccorvie/riemann-masullo, the source's file on adelic theta functions (chapter
  2, section 2a), which works on Bruhat's intrinsic Schwartz–Bruhat space; the stability of the
  tensor-product model of $`S(\mathbb{A}_K)` under dilation is new here.
-/

public section
noncomputable section

open IsDedekindDomain MeasureTheory NumberField NumberField.mixedEmbedding SchwartzMap Set
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

/-! ### Stability of $`S(\mathbb{A}_K)` under dilation -/

open scoped Classical in
/-- On a generator, dilation by an idele $`a = (a_{\infty}, a_f)` sends $`\varphi \otimes 1_{b + L}`
to $`\varphi (u \cdot) \otimes 1_{a_f^{-1} b + a_f^{-1} L}`. -/
private theorem adeleTensor_indicator_comp_mul (a : IdeleGroup (𝓞 K) K) (φ : 𝓢(mixedSpace K, ℂ))
    (L : OpenAddSubgroup 𝔸f) (b : 𝔸f) :
    (fun x ↦ adeleTensor K φ (fun y ↦ (L : Set 𝔸f).indicator 1 (y - b)) ((a : 𝔸[K]) * x)) =
      adeleTensor K (compCLMOfContinuousLinearEquiv ℂ (mixedSpaceMulIdele K a) φ)
        (fun y ↦ (L.comapMulLeft (IdeleGroup.toFiniteIdele (𝓞 K) K a : 𝔸f) :
          Set 𝔸f).indicator 1 (y - ((IdeleGroup.toFiniteIdele (𝓞 K) K a)⁻¹ : 𝔸fˣ) * b)) := by
  ext x
  have hmem : (a : 𝔸[K]).2 * x.2 - b ∈ L ↔
      x.2 - (((IdeleGroup.toFiniteIdele (𝓞 K) K a)⁻¹ : 𝔸fˣ) : 𝔸f) * b ∈
        L.comapMulLeft (IdeleGroup.toFiniteIdele (𝓞 K) K a : 𝔸f) := by
    rw [OpenAddSubgroup.mem_comapMulLeft, mul_sub, ← mul_assoc, Units.mul_inv, one_mul,
      IdeleGroup.coe_toFiniteIdele]
  simp only [adeleTensor_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    mixedSpaceMulIdele_apply, AdeleRing.fst_mul, AdeleRing.snd_mul,
    continuousAddEquivMixedSpace_mul, Set.indicator_apply, SetLike.mem_coe, hmem, Pi.one_apply]

open scoped Classical in
/-- *$`S(\mathbb{A}_K)` is stable under dilation by an idele*: if {lean}`f` is Schwartz–Bruhat, so
is {lean}`fun x ↦ f ((a : 𝔸[K]) * x)` for every idele {lean}`a`. -/
theorem comp_mul_mem_adeleSchwartzBruhat (a : IdeleGroup (𝓞 K) K) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    (fun x ↦ f ((a : 𝔸[K]) * x)) ∈ adeleSchwartzBruhat K := by
  induction hf using adeleSchwartzBruhat_induction with
  | tensor φ L b hL =>
    rw [adeleTensor_indicator_comp_mul]
    exact adeleTensor_indicator_mem_adeleSchwartzBruhat _
      (OpenAddSubgroup.isCompact_comapMulLeft _ hL) _
  | zero => exact (adeleSchwartzBruhat K).zero_mem
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

variable (K) in
/-- *The idele representation on $`S(\mathbb{A}_K)`*: an idele $`a` acts by the dilation
$`r(a) f = f (a \cdot)`. Since the ideles are commutative, $`r(a b) = r(a) \circ r(b)`. -/
def adeleSchwartzBruhatDilation :
    IdeleGroup (𝓞 K) K →* (adeleSchwartzBruhat K ≃ₗ[ℂ] adeleSchwartzBruhat K) where
  toFun a :=
    { toFun f := ⟨fun x ↦ (f : 𝔸[K] → ℂ) ((a : 𝔸[K]) * x),
        comp_mul_mem_adeleSchwartzBruhat a f.property⟩
      invFun f := ⟨fun x ↦ (f : 𝔸[K] → ℂ) ((↑a⁻¹ : 𝔸[K]) * x),
        comp_mul_mem_adeleSchwartzBruhat a⁻¹ f.property⟩
      map_add' f g := rfl
      map_smul' c f := rfl
      left_inv f := by
        ext x
        simp [← mul_assoc]
      right_inv f := by
        ext x
        simp [← mul_assoc] }
  map_one' := by
    ext f x
    simp
  map_mul' a b := by
    ext f x
    simp [mul_assoc, mul_left_comm (a : 𝔸[K])]

@[simp]
theorem coe_adeleSchwartzBruhatDilation (a : IdeleGroup (𝓞 K) K) (f : adeleSchwartzBruhat K) :
    (adeleSchwartzBruhatDilation K a f : 𝔸[K] → ℂ) = fun x ↦ (f : 𝔸[K] → ℂ) ((a : 𝔸[K]) * x) :=
  (rfl)

theorem adeleSchwartzBruhatDilation_apply (a : IdeleGroup (𝓞 K) K) (f : adeleSchwartzBruhat K)
    (x : 𝔸[K]) :
    (adeleSchwartzBruhatDilation K a f : 𝔸[K] → ℂ) x = (f : 𝔸[K] → ℂ) ((a : 𝔸[K]) * x) :=
  (rfl)

/-- The inverse of the dilation by {lean}`a` is the dilation by $`a^{-1}`. -/
@[simp]
theorem adeleSchwartzBruhatDilation_symm (a : IdeleGroup (𝓞 K) K) :
    (adeleSchwartzBruhatDilation K a).symm = adeleSchwartzBruhatDilation K a⁻¹ :=
  (rfl)

/-! ### Change of variables and the Fourier transform -/

/-- *Change of variables by an idele*:
$`\int f(a x)\,d\mu_{\mathbb{A}}(x) = \|a\|^{-1} \int f(x)\,d\mu_{\mathbb{A}}(x)`, where $`\|a\|` is
the idele norm. No integrability hypothesis is needed. -/
theorem integral_comp_mul_idele {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : IdeleGroup (𝓞 K) K) (f : 𝔸[K] → E) :
    ∫ x, f ((a : 𝔸[K]) * x) ∂adeleHaar K = ((ideleNorm a : ℝ≥0) : ℝ)⁻¹ • ∫ x, f x ∂adeleHaar K := by
  have h := integral_comp_smul_eq_inv_distribHaarChar_smul (adeleHaar K) f a
  simpa only [Units.smul_def, smul_eq_mul, distribHaarChar_adeleRing] using h

/-- *The Fourier transform of a dilation by an idele*:
$`\mathcal{F}(f(a \cdot))(y) = \|a\|^{-1} \cdot \mathcal{F}f(a^{-1} y)`, where $`\|a\|` is the idele
norm. No integrability hypothesis is needed. -/
theorem adeleFourier_comp_mul (a : IdeleGroup (𝓞 K) K) (f : 𝔸[K] → ℂ) (y : 𝔸[K]) :
    adeleFourier K (fun x ↦ f ((a : 𝔸[K]) * x)) y =
      ((ideleNorm a : ℝ≥0) : ℝ)⁻¹ • adeleFourier K f ((↑a⁻¹ : 𝔸[K]) * y) := by
  have h (x : 𝔸[K]) : (a : 𝔸[K]) * x * ((↑a⁻¹ : 𝔸[K]) * y) = x * y := by
    rw [mul_mul_mul_comm, Units.mul_inv, one_mul]
  rw [adeleFourier_apply, adeleFourier_apply, ← integral_comp_mul_idele a]
  simp only [h]

/-- *The Fourier transform of a dilation by $`\gamma \in K^{\times}`*:
$`\mathcal{F}(f(\gamma \cdot))(y) = \mathcal{F}f(\gamma^{-1} y)`. -/
theorem adeleFourier_comp_algebraMap_mul (γ : Kˣ) (f : 𝔸[K] → ℂ) (y : 𝔸[K]) :
    adeleFourier K (fun x ↦ f (algebraMap K 𝔸[K] γ * x)) y =
      adeleFourier K f (algebraMap K 𝔸[K] (γ⁻¹ : Kˣ) * y) := by
  have h := adeleFourier_comp_mul (IdeleGroup.unitEmbedding (𝓞 K) K γ) f y
  rw [ideleNorm_unitEmbedding, Units.val_one, NNReal.coe_one, inv_one, one_smul, ← map_inv,
    IdeleGroup.val_unitEmbedding_apply, IdeleGroup.val_unitEmbedding_apply] at h
  exact h

/-- *The Fourier transform intertwines the idele representation on $`S(\mathbb{A}_K)`*:
$`\mathcal{F}(r(a) f) = \|a\|^{-1} \cdot r(a^{-1})(\mathcal{F}f)`. -/
theorem adeleSchwartzBruhatFourier_dilation (a : IdeleGroup (𝓞 K) K)
    (f : adeleSchwartzBruhat K) :
    adeleSchwartzBruhatFourier K (adeleSchwartzBruhatDilation K a f) =
      (((ideleNorm a : ℝ≥0) : ℝ)⁻¹ : ℂ) •
        adeleSchwartzBruhatDilation K a⁻¹ (adeleSchwartzBruhatFourier K f) := by
  ext y
  simp only [coe_adeleSchwartzBruhatFourier, SetLike.val_smul, Pi.smul_apply,
    adeleSchwartzBruhatDilation_apply]
  rw [coe_adeleSchwartzBruhatDilation, adeleFourier_comp_mul, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_inv]

end TauCeti.GlobalNumberFields
