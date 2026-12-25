/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual
import TauCeti.NumberTheory.NumberField.Global.Adeles.PontryaginDual
import scripts.DocRoles

set_option doc.verso true

/-!
# The self-dual measure on the adeles for characters trivial on $`K`

Let $`K` be a number field with adeles $`\mathbb{A}_K` and standard character $`\psi`. Every
continuous additive character of $`\mathbb{A}_K` is $`\psi_a = \psi (a \cdot)` for exactly one adele
$`a`
({name (full := TauCeti.GlobalNumberFields.existsUnique_eq_adeleAddChar_mulShift)}`existsUnique_eq_adeleAddChar_mulShift`).
For an idele $`a` the self-dual measure of $`\psi_a` is
$`\|a\|^{1/2} \cdot \operatorname{adeleSelfDualHaar}(K)`
({name (full := TauCeti.GlobalNumberFields.eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral)}`eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral`,
in {module}`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual`). This file shows that
it does not depend on the character when $`a \in K^\times`: for $`a = \gamma \in K^\times` the
product formula $`\|\gamma\| = 1` shows that it is $`\operatorname{adeleSelfDualHaar}(K)` itself.
Since every nontrivial continuous character of $`\mathbb{A}_K` trivial on $`K` is $`\psi_{\gamma}`
for some $`\gamma \in K^\times`
({name (full := TauCeti.GlobalNumberFields.exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap)}`exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap`),
the self-dual measure on $`\mathbb{A}_K` is the same for all such characters
({forward (full := TauCeti.GlobalNumberFields.eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral_of_forall_algebraMap_eq_one)}`eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral_of_forall_algebraMap_eq_one`),
and its Fourier transform preserves $`S(\mathbb{A}_K)` and satisfies inversion.

The corresponding local statements are {name}`AddChar.selfDualMeasure_mulShift_eq_sqrt_smul` at a
finite place (the self-dual measure of $`\psi_v (b \cdot)` is $`|b|_v^{1/2}` times that of
$`\psi_v`) and
{name (scope := "TauCeti.Analysis.Fourier.Pairing.SelfDual")}`LinearMap.BilinForm.selfDualMeasure_smul`
at the real places.

## Main results

All declarations are in the namespace TauCeti.GlobalNumberFields.

* {forward (full := TauCeti.GlobalNumberFields.fourierIntegral_fourierIntegral_mulShift_algebraMap_adeleSelfDualHaar)}`fourierIntegral_fourierIntegral_mulShift_algebraMap_adeleSelfDualHaar`,
  {forward (full := TauCeti.GlobalNumberFields.eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral_mulShift_algebraMap)}`eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral_mulShift_algebraMap`:
  for $`\gamma \in K^\times` the self-dual measure of $`\psi_{\gamma}` is
  $`\operatorname{adeleSelfDualHaar}(K)`.
* {forward (full := TauCeti.GlobalNumberFields.fourierIntegral_fourierIntegral_of_forall_algebraMap_eq_one)}`fourierIntegral_fourierIntegral_of_forall_algebraMap_eq_one`,
  {forward (full := TauCeti.GlobalNumberFields.fourierIntegral_mem_adeleSchwartzBruhat_of_forall_algebraMap_eq_one)}`fourierIntegral_mem_adeleSchwartzBruhat_of_forall_algebraMap_eq_one`,
  {forward (full := TauCeti.GlobalNumberFields.eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral_of_forall_algebraMap_eq_one)}`eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral_of_forall_algebraMap_eq_one`:
  for every nontrivial continuous character of $`\mathbb{A}_K` trivial on $`K`, the transform
  preserves $`S(\mathbb{A}_K)`, Fourier inversion holds for $`\operatorname{adeleSelfDualHaar}(K)`,
  and only for it.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels
  and A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §4.1.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
* Riemann–Masullo (https://github.com/mccorvie/riemann-masullo) works with the standard character
  only (the source's lemma on the self-duality of the additive Tamagawa measure in
  [RiemannMasullo/AppA\_AlgebraicNT/Sec3.lean][RM-Sec3]); the change of character is not
  formalized there.

[RM-Sec3]: https://github.com/mccorvie/riemann-masullo/blob/5f9cf389faf18b67c328b6dc339207579ea33a0d/RiemannMasullo/AppA_AlgebraicNT/Sec3.lean
-/

public section
noncomputable section

open IsDedekindDomain MeasureTheory Measure NumberField
open scoped NumberField.AdeleRing NNReal ENNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### Characters trivial on $`K` -/

/-- *Fourier inversion for $`\psi (\gamma \cdot)`, $`\gamma \in K^\times`.* By the product formula
the self-dual measure of $`\psi (\gamma \cdot)` is the self-dual measure of $`\psi`: the double
transform for $`\psi (\gamma \cdot)` and {lean}`adeleSelfDualHaar K` is {lean}`f (-x)` on
$`S(\mathbb{A}_K)`. -/
theorem fourierIntegral_fourierIntegral_mulShift_algebraMap_adeleSelfDualHaar (γ : Kˣ)
    {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) (x : 𝔸[K]) :
    VectorFourier.fourierIntegral ((adeleAddChar K).mulShift (algebraMap K 𝔸[K] γ))
        (adeleSelfDualHaar K) (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral ((adeleAddChar K).mulShift (algebraMap K 𝔸[K] γ))
          (adeleSelfDualHaar K) (LinearMap.mul 𝔸[K] 𝔸[K]) f) x =
      f (-x) := by
  have h := fourierIntegral_fourierIntegral_mulShift_sqrt_ideleNorm_smul
    (IdeleGroup.unitEmbedding (𝓞 K) K γ) hf x
  rwa [ideleNorm_unitEmbedding, Units.val_one, NNReal.sqrt_one, one_smul,
    IdeleGroup.val_unitEmbedding_apply] at h

/-- *The self-dual measure of $`\psi (\gamma \cdot)`, $`\gamma \in K^\times`, is the self-dual
measure of $`\psi`*: an additive Haar measure {lean}`μ` on $`\mathbb{A}_K` is
{lean}`adeleSelfDualHaar K` exactly when Fourier inversion
$`\mathcal{F}_\mu(\mathcal{F}_\mu(f))(x) = f(-x)` for the character $`\psi (\gamma \cdot)` holds on
$`S(\mathbb{A}_K)`. -/
theorem eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral_mulShift_algebraMap
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] (γ : Kˣ) :
    μ = adeleSelfDualHaar K ↔ ∀ f ∈ adeleSchwartzBruhat K, ∀ x,
      VectorFourier.fourierIntegral ((adeleAddChar K).mulShift (algebraMap K 𝔸[K] γ)) μ
        (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral ((adeleAddChar K).mulShift (algebraMap K 𝔸[K] γ)) μ
          (LinearMap.mul 𝔸[K] 𝔸[K]) f) x = f (-x) := by
  have h := eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral μ
    (IdeleGroup.unitEmbedding (𝓞 K) K γ)
  rwa [ideleNorm_unitEmbedding, Units.val_one, NNReal.sqrt_one, one_smul,
    IdeleGroup.val_unitEmbedding_apply] at h

/-- *Fourier inversion for every character trivial on {lean}`K`.* For a nontrivial continuous
additive character {lean}`χ` of $`\mathbb{A}_K` trivial on {lean}`K`, the double transform for
{lean}`χ` and the self-dual measure {lean}`adeleSelfDualHaar K` is {lean}`f (-x)` on
$`S(\mathbb{A}_K)`. -/
theorem fourierIntegral_fourierIntegral_of_forall_algebraMap_eq_one
    {χ : AddChar 𝔸[K] Circle} (hχ : Continuous χ) (h1 : χ ≠ 1)
    (hK : ∀ ξ : K, χ (algebraMap K 𝔸[K] ξ) = 1) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) (x : 𝔸[K]) :
    VectorFourier.fourierIntegral χ (adeleSelfDualHaar K) (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral χ (adeleSelfDualHaar K) (LinearMap.mul 𝔸[K] 𝔸[K]) f) x =
      f (-x) := by
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hχ h1 hK
  exact fourierIntegral_fourierIntegral_mulShift_algebraMap_adeleSelfDualHaar (Units.mk0 a ha) hf x

/-- For a nontrivial continuous additive character {lean}`χ` of $`\mathbb{A}_K` trivial on
{lean}`K`, the Fourier transform for {lean}`χ` and any additive Haar measure preserves
$`S(\mathbb{A}_K)`. -/
theorem fourierIntegral_mem_adeleSchwartzBruhat_of_forall_algebraMap_eq_one
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] {χ : AddChar 𝔸[K] Circle} (hχ : Continuous χ)
    (h1 : χ ≠ 1) (hK : ∀ ξ : K, χ (algebraMap K 𝔸[K] ξ) = 1) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    VectorFourier.fourierIntegral χ μ (LinearMap.mul 𝔸[K] 𝔸[K]) f ∈ adeleSchwartzBruhat K := by
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hχ h1 hK
  exact fourierIntegral_mulShift_mem_adeleSchwartzBruhat μ
    (IdeleGroup.unitEmbedding (𝓞 K) K (Units.mk0 a ha)) hf

/-- *The self-dual measure does not depend on the character.* For every nontrivial continuous
additive character {lean}`χ` of $`\mathbb{A}_K` trivial on {lean}`K`, an additive Haar measure
{lean}`μ` on $`\mathbb{A}_K` is the self-dual measure {lean}`adeleSelfDualHaar K` exactly when
Fourier inversion $`\mathcal{F}_\mu(\mathcal{F}_\mu(f))(x) = f(-x)` for the character {lean}`χ`
holds on $`S(\mathbb{A}_K)`. -/
theorem eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral_of_forall_algebraMap_eq_one
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] {χ : AddChar 𝔸[K] Circle} (hχ : Continuous χ)
    (h1 : χ ≠ 1) (hK : ∀ ξ : K, χ (algebraMap K 𝔸[K] ξ) = 1) :
    μ = adeleSelfDualHaar K ↔ ∀ f ∈ adeleSchwartzBruhat K, ∀ x,
      VectorFourier.fourierIntegral χ μ (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral χ μ (LinearMap.mul 𝔸[K] 𝔸[K]) f) x = f (-x) := by
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hχ h1 hK
  exact eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral_mulShift_algebraMap μ
    (Units.mk0 a ha)

end TauCeti.GlobalNumberFields
