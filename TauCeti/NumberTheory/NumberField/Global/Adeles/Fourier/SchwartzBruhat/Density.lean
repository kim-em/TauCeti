/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Places
import TauCeti.Analysis.Distribution.SchwartzSpace.LinearEquiv
import TauCeti.Analysis.Distribution.SchwartzSpace.TensorDensity
import TauCeti.Topology.Algebra.Module.Span
import scripts.DocRoles

set_option doc.verso true

/-!
# Density of products over the infinite places in $`S(\mathbb{A}_K^{\iota})`

Let $`K` be a number field and $`\iota` a finite type. A point of $`K_{\infty}^{\iota}`, read in the
mixed space as $`x : \iota \to \mathbb{R}^{r_1} \times \mathbb{C}^{r_2}`, has a component
$`x_w = (i \mapsto (x i)_w)` in $`\mathbb{R}^{\iota}` at each real place $`w` and in
$`\mathbb{C}^{\iota}` at each complex place $`w`. The products over the infinite places

$`x \mapsto \prod_{w \text{ real}} f_w(x_w) \cdot \prod_{w \text{ complex}} g_w(x_w)`

of Schwartz functions $`f_w` on $`\mathbb{R}^{\iota}` and $`g_w` on $`\mathbb{C}^{\iota}`
({forward (full := TauCeti.GlobalNumberFields.mixedPiPlaceProd)}`mixedPiPlaceProd`) span a dense
subspace of $`\mathcal{S}((\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota}, \mathbb{C})`
({forward (full := TauCeti.GlobalNumberFields.dense_span_mixedPiPlaceProd)}`dense_span_mixedPiPlaceProd`).

For the inductive limit topology on $`S(\mathbb{A}_K^{\iota})` over the finite levels, which is not
constructed here, a linear map $`T` is continuous exactly when
$`\varphi \mapsto T (\varphi \otimes g)` is continuous on $`\mathcal{S}(K_{\infty}^{\iota})` for
each test function $`g` on $`\mathbb{A}_f^{\iota}`. A linear map with this property is determined by
its values on the tensors $`\varphi \otimes g` with $`\varphi` a product over the infinite places
and $`g = \prod_i g_i` a product in the coordinates
({forward (full := TauCeti.GlobalNumberFields.adelePiSchwartzBruhat_linearMap_ext)}`adelePiSchwartzBruhat_linearMap_ext`).
This is the density of the finite combinations of these tensors in that topology. It is enough to
know $`T` on the tensors over all the places $`\varphi \otimes \prod_v f_v`, with $`f_v` the
indicator of a compact open box $`\prod_i (y_{i,v} + t_{i,v} O_v)` in $`K_v^{\iota}`
({forward (full := TauCeti.GlobalNumberFields.adelePiSchwartzBruhat_linearMap_ext_finprod)}`adelePiSchwartzBruhat_linearMap_ext_finprod`),
since these span $`S(\mathbb{A}_K^{\iota})`
({name (full := TauCeti.GlobalNumberFields.adelePiSchwartzBruhat_eq_span_finprod)}`adelePiSchwartzBruhat_eq_span_finprod`).

## Main declarations

* {forward}`TauCeti.GlobalNumberFields.mixedPiPlaceProd`: the product over the infinite places.
* {forward}`TauCeti.GlobalNumberFields.dense_span_mixedPiPlaceProd`: such products span a dense
  subspace of the Schwartz space of $`K_{\infty}^{\iota}`.
* {forward}`TauCeti.GlobalNumberFields.adelePiSchwartzBruhat_linearMap_tensor_eq`: two linear maps
  on $`S(\mathbb{A}_K^{\iota})` which are continuous in the archimedean factor at a fixed finite
  level $`g` and agree on the tensors $`\varphi \otimes g` with $`\varphi` a product over the
  infinite places agree on all tensors $`\varphi \otimes g`.
* {forward}`TauCeti.GlobalNumberFields.adelePiSchwartzBruhat_linearMap_ext`: a linear map on
  $`S(\mathbb{A}_K^{\iota})` which is continuous in the archimedean factor at each finite level is
  determined by its values on these products.
* {forward}`TauCeti.GlobalNumberFields.adelePiSchwartzBruhat_linearMap_ext_finprod`: such a linear
  map is determined by its values on the tensors $`\bigotimes_v f_v` over all the places.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels
  and A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §4.1.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
-/

public section

noncomputable section

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding SchwartzMap Set Function
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing (𝓞 K) K

open scoped Classical in
variable (K ι) in
/-- $`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota}` regrouped by places, as
$`(\mathbb{R}^{\iota})^{r_1} \times (\mathbb{C}^{\iota})^{r_2}`. -/
private def mixedPiEquiv :
    (ι → mixedSpace K) ≃L[ℝ] ({w : InfinitePlace K // IsReal w} → ι → ℝ) ×
      ({w : InfinitePlace K // IsComplex w} → ι → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun x := (fun w i ↦ (x i).1 w, fun w i ↦ (x i).2 w)
      invFun y i := (fun w ↦ y.1 w i, fun w ↦ y.2 w i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }

open scoped Classical in
/-- The product
$`x \mapsto \prod_{w \text{ real}} f(w)(x_w) \cdot \prod_{w \text{ complex}} g(w)(x_w)` over the
infinite places, a Schwartz function on $`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota}`, for
Schwartz functions $`f(w)` on $`\mathbb{R}^{\iota}` at the real places and $`g(w)` on
$`\mathbb{C}^{\iota}` at the complex places. Here $`x_w` is the function $`i \mapsto (x i)_w`. -/
def mixedPiPlaceProd (f : {w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ))
    (g : {w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)) : 𝓢(ι → mixedSpace K, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ (mixedPiEquiv K ι) (prodSMul (piProd f) (piProd g))

open scoped Classical in
@[simp]
theorem mixedPiPlaceProd_apply (f : {w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ))
    (g : {w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)) (x : ι → mixedSpace K) :
    mixedPiPlaceProd f g x =
      (∏ w, f w fun i ↦ (x i).1 w) * ∏ w, g w fun i ↦ (x i).2 w := by
  simp [mixedPiPlaceProd, mixedPiEquiv]

open scoped Classical in
variable (K ι) in
/-- *Products over the infinite places are dense.* The products
$`x \mapsto \prod_{w \text{ real}} f(w)(x_w) \cdot \prod_{w \text{ complex}} g(w)(x_w)` of Schwartz
functions span a dense subspace of the Schwartz space of
$`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota}`. -/
theorem dense_span_mixedPiPlaceProd :
    Dense (Submodule.span ℂ (range fun p : ({w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ)) ×
      ({w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)) ↦ mixedPiPlaceProd p.1 p.2) :
        Set 𝓢(ι → mixedSpace K, ℂ)) := by
  have hv := dense_span_image2_prodSMul
    (dense_span_range_piProd (ι → ℝ) {w : InfinitePlace K // IsReal w})
    (dense_span_range_piProd (ι → ℂ) {w : InfinitePlace K // IsComplex w})
  rw [image2_range] at hv
  refine ((compCLMOfContinuousLinearEquiv_surjective ℂ (mixedPiEquiv K ι) (F := ℂ)).denseRange
    |>.dense_span_range_comp (ContinuousLinearMap.continuous _) hv).mono (Submodule.span_mono ?_)
  -- Each generator is `mixedPiPlaceProd p.1 p.2`, by the definition of `mixedPiPlaceProd`.
  rintro _ ⟨p, rfl⟩
  exact ⟨p, by simp [mixedPiPlaceProd]⟩

open scoped Classical in
/-- The tensor $`\varphi \otimes g` with a fixed function {lean}`g` on $`\mathbb{A}_f^{\iota}`, as a
linear map of $`\varphi`. -/
private def adelePiTensorLinearMap (g : (ι → 𝔸f) → ℂ) :
    𝓢(ι → mixedSpace K, ℂ) →ₗ[ℂ] (ι → 𝔸[K]) → ℂ where
  toFun φ := adelePiTensor K φ g
  map_add' φ ψ := adelePiTensor_add φ ψ g
  map_smul' c φ := adelePiTensor_smul c φ g

open scoped Classical in
/-- *Uniqueness at a fixed finite level.* Let {lean}`T₁` and {lean}`T₂` be linear maps on
$`S(\mathbb{A}_K^{\iota})` with values in a Hausdorff space, and {lean}`g` a function on
$`\mathbb{A}_f^{\iota}` with $`\varphi \otimes g \in S(\mathbb{A}_K^{\iota})` for every Schwartz
function {lean}`φ` on $`K_{\infty}^{\iota}`. If $`\varphi \mapsto T_j (\varphi \otimes g)` is
continuous and {lean}`T₁` and {lean}`T₂` agree on $`\varphi \otimes g` whenever {lean}`φ` is a
product {name}`mixedPiPlaceProd` of $`f` and $`g'` over the infinite places, then they agree on
$`\varphi \otimes g` for every {lean}`φ`. -/
theorem adelePiSchwartzBruhat_linearMap_tensor_eq {G : Type*} [AddCommMonoid G] [Module ℂ G]
    [TopologicalSpace G] [T2Space G] {T₁ T₂ : adelePiSchwartzBruhat K ι →ₗ[ℂ] G}
    {g : (ι → 𝔸f) → ℂ} (hg : ∀ φ, adelePiTensor K φ g ∈ adelePiSchwartzBruhat K ι)
    (hT₁ : Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦ T₁ ⟨_, hg φ⟩)
    (hT₂ : Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦ T₂ ⟨_, hg φ⟩)
    (h : ∀ (f : {w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ))
      (g' : {w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)),
        T₁ ⟨_, hg (mixedPiPlaceProd f g')⟩ = T₂ ⟨_, hg (mixedPiPlaceProd f g')⟩)
    (φ : 𝓢(ι → mixedSpace K, ℂ)) : T₁ ⟨_, hg φ⟩ = T₂ ⟨_, hg φ⟩ := by
  -- Both sides are continuous linear in `φ`.
  let Φ : 𝓢(ι → mixedSpace K, ℂ) →ₗ[ℂ] adelePiSchwartzBruhat K ι :=
    LinearMap.codRestrict _ (adelePiTensorLinearMap g) hg
  have hΦ := Continuous.ext_on (dense_span_mixedPiPlaceProd K ι) hT₁ hT₂
    (f := T₁ ∘ₗ Φ) (g := T₂ ∘ₗ Φ) (LinearMap.eqOn_span' ?_)
  · exact congr($hΦ φ)
  · rintro _ ⟨p, rfl⟩
    exact h p.1 p.2

open scoped Classical in
/-- *Uniqueness on products over the places.* Let {lean}`T₁` and {lean}`T₂` be linear maps on
$`S(\mathbb{A}_K^{\iota})` with values in a Hausdorff space, such that for every family $`g` of
locally constant compactly supported functions on $`\mathbb{A}_f`,
$`\varphi \mapsto T_j (\varphi \otimes \prod_i g_i)` is continuous on the Schwartz space of
$`K_{\infty}^{\iota}`. If {lean}`T₁` and {lean}`T₂` agree on the tensors
$`\varphi \otimes \prod_i g_i` whose archimedean factor $`\varphi` is a product
{name}`mixedPiPlaceProd` of $`f` and $`g'` over the infinite places, then $`T_1 = T_2`. -/
theorem adelePiSchwartzBruhat_linearMap_ext {G : Type*} [AddCommMonoid G] [Module ℂ G]
    [TopologicalSpace G] [T2Space G] {T₁ T₂ : adelePiSchwartzBruhat K ι →ₗ[ℂ] G}
    (hT₁ : ∀ (g : ι → 𝔸f → ℂ) (hg : ∀ i, IsLocallyConstant (g i))
      (hgc : ∀ i, HasCompactSupport (g i)), Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦
        T₁ ⟨_, adelePiTensor_prod_mem_adelePiSchwartzBruhat φ hg hgc⟩)
    (hT₂ : ∀ (g : ι → 𝔸f → ℂ) (hg : ∀ i, IsLocallyConstant (g i))
      (hgc : ∀ i, HasCompactSupport (g i)), Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦
        T₂ ⟨_, adelePiTensor_prod_mem_adelePiSchwartzBruhat φ hg hgc⟩)
    (h : ∀ (f : {w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ))
      (g' : {w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)) (g : ι → 𝔸f → ℂ)
      (hg : ∀ i, IsLocallyConstant (g i)) (hgc : ∀ i, HasCompactSupport (g i)),
        T₁ ⟨_, adelePiTensor_prod_mem_adelePiSchwartzBruhat (mixedPiPlaceProd f g') hg hgc⟩ =
          T₂ ⟨_, adelePiTensor_prod_mem_adelePiSchwartzBruhat (mixedPiPlaceProd f g') hg hgc⟩) :
    T₁ = T₂ := by
  ext ⟨F, hF⟩
  induction hF using adelePiSchwartzBruhat_induction with
  | tensor φ g hg hgc =>
    exact adelePiSchwartzBruhat_linearMap_tensor_eq
      (fun φ ↦ adelePiTensor_prod_mem_adelePiSchwartzBruhat φ hg hgc) (hT₁ g hg hgc)
      (hT₂ g hg hgc) (fun f g' ↦ h f g' g hg hgc) φ
  | zero =>
    rw [(Submodule.mk_eq_zero _ _).2 rfl, map_zero, map_zero]
  | add F₁ F₂ hF₁ hF₂ h₁ h₂ =>
    have hadd : (⟨F₁ + F₂, add_mem hF₁ hF₂⟩ : adelePiSchwartzBruhat K ι) =
        ⟨F₁, hF₁⟩ + ⟨F₂, hF₂⟩ :=
      Subtype.ext (Submodule.coe_add (⟨F₁, hF₁⟩ : adelePiSchwartzBruhat K ι) ⟨F₂, hF₂⟩).symm
    rw [hadd, map_add, map_add, h₁, h₂]
  | smul c F hF h' =>
    have hsmul : (⟨c • F, Submodule.smul_mem _ c hF⟩ : adelePiSchwartzBruhat K ι) =
        c • ⟨F, hF⟩ :=
      Subtype.ext (Submodule.coe_smul c (⟨F, hF⟩ : adelePiSchwartzBruhat K ι)).symm
    rw [hsmul, map_smul, map_smul, h']


open scoped Classical in
open IsDedekindDomain.FiniteAdeleRing in
/-- *Uniqueness on tensors over the places.* Let {lean}`T₁` and {lean}`T₂` be linear maps on
$`S(\mathbb{A}_K^{\iota})` with values in a Hausdorff space, such that for all finite ideles $`t_i`
and finite adeles $`y_i`, $`\varphi \mapsto T_j (\varphi \otimes \prod_v f_v)` is continuous on the
Schwartz space of $`K_{\infty}^{\iota}`, where $`f_v` is the indicator of the box
$`\prod_i (y_{i,v} + t_{i,v} O_v)` in $`K_v^{\iota}`. If {lean}`T₁` and {lean}`T₂` agree on these
tensors whenever $`\varphi` is a product {name}`mixedPiPlaceProd` of $`f` and $`g` over the infinite
places, then $`T_1 = T_2`. -/
theorem adelePiSchwartzBruhat_linearMap_ext_finprod {G : Type*} [AddCommMonoid G] [Module ℂ G]
    [TopologicalSpace G] [T2Space G] {T₁ T₂ : adelePiSchwartzBruhat K ι →ₗ[ℂ] G}
    (hT₁ : ∀ (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f), Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦
      T₁ ⟨_, adelePiTensor_localCoset_mem_adelePiSchwartzBruhat φ t y⟩)
    (hT₂ : ∀ (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f), Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦
      T₂ ⟨_, adelePiTensor_localCoset_mem_adelePiSchwartzBruhat φ t y⟩)
    (h : ∀ (f : {w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ))
      (g : {w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)) (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f),
        T₁ ⟨_, adelePiTensor_localCoset_mem_adelePiSchwartzBruhat (mixedPiPlaceProd f g) t y⟩ =
          T₂ ⟨_, adelePiTensor_localCoset_mem_adelePiSchwartzBruhat (mixedPiPlaceProd f g) t y⟩) :
    T₁ = T₂ := by
  refine LinearMap.ext_on (s := (↑) ⁻¹' {F | ∃ (φ : 𝓢(ι → mixedSpace K, ℂ)) (t : ι → (𝔸f)ˣ)
    (y : ι → 𝔸f), F = adelePiTensor K φ fun b ↦ ∏ᶠ v,
      ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ b i v}) ?_ ?_
  · rw [adelePiSchwartzBruhat_eq_span_finprod K ι]
    exact Submodule.span_span_coe_preimage
  · rintro ⟨_, -⟩ ⟨φ, t, y, rfl⟩
    exact adelePiSchwartzBruhat_linearMap_tensor_eq
      (fun φ ↦ adelePiTensor_localCoset_mem_adelePiSchwartzBruhat φ t y)
      (hT₁ t y) (hT₂ t y) (fun f g ↦ h f g t y) φ

end TauCeti.GlobalNumberFields
