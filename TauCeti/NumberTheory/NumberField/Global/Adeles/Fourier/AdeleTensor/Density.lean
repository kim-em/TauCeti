/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Density
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensors over the places in $`S(V_{\mathbb{A}})`

Let $`K` be a number field and $`V` a finite-dimensional $`K`-vector space with
$`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V`. For a basis $`b` of $`V`, write $`x \mapsto (x_i)_i`
for the coordinates the map {name}`Module.Basis.equivFun` of the base change
({name}`Module.Basis.baseChange`) of $`b` to $`\mathbb{A}` on $`V_{\mathbb{A}}`. Reading functions
in these coordinates is a linear isomorphism $`S(V_{\mathbb{A}}) \simeq S(\mathbb{A}_K^{\iota})`
({name (full := TauCeti.GlobalNumberFields.adeleTensorSchwartzBruhatEquivPi)}`adeleTensorSchwartzBruhatEquivPi`),
so the results on $`S(\mathbb{A}_K^{\iota})` in
{module}`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Density` carry over.

A tensor over the places in the coordinates of $`b` is a function
$`x \mapsto \varphi(x_{\infty}) \prod_{v} f_v(x_v)`, with $`\varphi` Schwartz on
$`K_{\infty}^{\iota}` and $`f_v` the indicator of a compact open box
$`\prod_{i} (y_{i,v} + t_{i,v} O_v)` in $`K_v^{\iota}`; here $`f_v` is the indicator of
$`O_v^{\iota}` for all but finitely many $`v`. These tensors span $`S(V_{\mathbb{A}})`
({forward (full := TauCeti.GlobalNumberFields.adeleTensorSchwartzBruhat_eq_span_finprod)}`adeleTensorSchwartzBruhat_eq_span_finprod`).

For the inductive limit topology on $`S(V_{\mathbb{A}})`, which is not constructed here, a linear
map $`T` is continuous exactly when $`\varphi \mapsto T(\varphi \otimes \prod_{v} f_v)` is
continuous on $`\mathcal{S}(K_{\infty}^{\iota})` for each such family of boxes. Two linear maps with
this property which agree on the tensors whose archimedean factor is a product
$`\prod_{w \text{ real}} f_w(x_w) \cdot \prod_{w \text{ complex}} g_w(x_w)` over the infinite places
({name (full := TauCeti.GlobalNumberFields.mixedPiPlaceProd)}`mixedPiPlaceProd`) are equal
({forward (full := TauCeti.GlobalNumberFields.adeleTensorSchwartzBruhat_linearMap_ext)}`adeleTensorSchwartzBruhat_linearMap_ext`):
the finite combinations of tensors $`\otimes_v f_v` over all the places are dense in
$`S(V_{\mathbb{A}})`. This is
{name (full := TauCeti.GlobalNumberFields.adelePiSchwartzBruhat_linearMap_ext_finprod)}`adelePiSchwartzBruhat_linearMap_ext_finprod`
on $`S(\mathbb{A}_K^{\iota})`, transported along
{name (full := TauCeti.GlobalNumberFields.adeleTensorSchwartzBruhatEquivPi)}`adeleTensorSchwartzBruhatEquivPi`.

## Main declarations

* {forward}`TauCeti.GlobalNumberFields.adeleTensorSchwartzBruhat_eq_span_finprod`:
  $`S(V_{\mathbb{A}})` is spanned by the tensors over the places in the coordinates of any basis.
* {forward}`TauCeti.GlobalNumberFields.adeleTensorSchwartzBruhat_linearMap_ext`: a linear map on
  $`S(V_{\mathbb{A}})` which is continuous in the archimedean factor at each finite level is
  determined by its values on the tensors $`\otimes_v f_v` over all the places.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels
  and A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §§3.2, 4.1.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Module NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set Function
open scoped NumberField.AdeleRing TensorProduct SchwartzMap

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {ι : Type*} [Fintype ι]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

open scoped Classical in
/-- *$`S(V_{\mathbb{A}})` is spanned by tensors over the places.* For a basis {lean}`b` of
{lean}`V`, the Schwartz–Bruhat space $`S(V_{\mathbb{A}})` is the $`\mathbb{C}`-span of the images
under {lean}`fun F : (ι → 𝔸[K]) → ℂ ↦ F ∘ (b.baseChange 𝔸[K]).equivFun` of the functions with
$`F(x) = \varphi(x_{\infty}) \prod_{v} f_v(x_v)` on
$`\mathbb{A}_K^{\iota}`, $`\varphi` Schwartz on $`K_{\infty}^{\iota}` and $`f_v` the indicator of
the box $`\prod_{i} (y_{i,v} + t_{i,v} O_v)` in $`K_v^{\iota}`, for finite ideles $`t_i` and finite
adeles $`y_i`. -/
theorem adeleTensorSchwartzBruhat_eq_span_finprod (b : Basis ι K V) :
    adeleTensorSchwartzBruhat K V = Submodule.span ℂ {f | ∃ (φ : 𝓢(ι → mixedSpace K, ℂ))
      (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f), f = (adelePiTensor K φ fun x ↦ ∏ᶠ v,
        ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ x i v) ∘
          (b.baseChange 𝔸[K]).equivFun} := by
  rw [adeleTensorSchwartzBruhat_eq_map b, adelePiSchwartzBruhat_eq_span_finprod K ι,
    Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨_, ⟨φ, t, y, rfl⟩, rfl⟩
    exact ⟨φ, t, y, funext fun x ↦ LinearMap.funLeft_apply _ _ _ _ x⟩
  · rintro ⟨φ, t, y, rfl⟩
    exact ⟨_, ⟨φ, t, y, rfl⟩, funext fun x ↦ LinearMap.funLeft_apply _ _ _ _ x⟩

open scoped Classical in
/-- *Uniqueness on tensors over the places in $`S(V_{\mathbb{A}})`.* Let {lean}`b` be a basis of
{lean}`V` and let {lean}`T₁` and {lean}`T₂` be linear maps on $`S(V_{\mathbb{A}})` with values in a
Hausdorff space, such that for all finite ideles $`t_i` and finite adeles $`y_i`,
$`\varphi \mapsto T_j((\varphi \otimes \prod_{v} f_v) \circ e)` with $`e` the map
{lean}`(b.baseChange 𝔸[K]).equivFun` is continuous on the Schwartz space of $`K_{\infty}^{\iota}`,
where $`f_v` is the indicator of the box $`\prod_{i} (y_{i,v} + t_{i,v} O_v)` in $`K_v^{\iota}`. If
{lean}`T₁` and {lean}`T₂` agree on these functions whenever $`\varphi` is a product
$`\operatorname{mixedPiPlaceProd}(f, g)` over the infinite places, then $`T_1 = T_2`. -/
theorem adeleTensorSchwartzBruhat_linearMap_ext (b : Basis ι K V) {G : Type*} [AddCommMonoid G]
    [Module ℂ G] [TopologicalSpace G] [T2Space G]
    {T₁ T₂ : adeleTensorSchwartzBruhat K V →ₗ[ℂ] G}
    (hT₁ : ∀ (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f), Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦
      T₁ ⟨(adelePiTensor K φ fun x ↦ ∏ᶠ v,
        ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ x i v) ∘
          (b.baseChange 𝔸[K]).equivFun,
        comp_baseChange_equivFun_mem_adeleTensorSchwartzBruhat b
          (adelePiTensor_localCoset_mem_adelePiSchwartzBruhat φ t y)⟩)
    (hT₂ : ∀ (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f), Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦
      T₂ ⟨(adelePiTensor K φ fun x ↦ ∏ᶠ v,
        ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ x i v) ∘
          (b.baseChange 𝔸[K]).equivFun,
        comp_baseChange_equivFun_mem_adeleTensorSchwartzBruhat b
          (adelePiTensor_localCoset_mem_adelePiSchwartzBruhat φ t y)⟩)
    (h : ∀ (f : {w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ))
      (g : {w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)) (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f),
        T₁ ⟨(adelePiTensor K (mixedPiPlaceProd f g) fun x ↦ ∏ᶠ v,
          ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ x i v) ∘
            (b.baseChange 𝔸[K]).equivFun,
          comp_baseChange_equivFun_mem_adeleTensorSchwartzBruhat b
            (adelePiTensor_localCoset_mem_adelePiSchwartzBruhat _ t y)⟩ =
        T₂ ⟨(adelePiTensor K (mixedPiPlaceProd f g) fun x ↦ ∏ᶠ v,
          ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ x i v) ∘
            (b.baseChange 𝔸[K]).equivFun,
          comp_baseChange_equivFun_mem_adeleTensorSchwartzBruhat b
            (adelePiTensor_localCoset_mem_adelePiSchwartzBruhat _ t y)⟩) :
    T₁ = T₂ := by
  set E := adeleTensorSchwartzBruhatEquivPi V b
  -- `E.symm` sends `F ∈ S(𝔸_K^ι)` to `F ∘ (b.baseChange 𝔸).equivFun`, so the hypotheses on `Tⱼ`
  -- are those of the result on `S(𝔸_K^ι)` for `Tⱼ ∘ E.symm`.
  have hEs (F : (ι → 𝔸[K]) → ℂ) (hF : F ∈ adelePiSchwartzBruhat K ι) : E.symm ⟨F, hF⟩ =
      ⟨F ∘ (b.baseChange 𝔸[K]).equivFun,
        comp_baseChange_equivFun_mem_adeleTensorSchwartzBruhat b hF⟩ :=
    Subtype.ext (coe_adeleTensorSchwartzBruhatEquivPi_symm_apply b _)
  have hE : T₁ ∘ₗ E.symm.toLinearMap = T₂ ∘ₗ E.symm.toLinearMap := by
    refine adelePiSchwartzBruhat_linearMap_ext_finprod ?_ ?_ ?_ <;>
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hEs]
  ext f
  simpa using congr($hE (E f))

end TauCeti.GlobalNumberFields
