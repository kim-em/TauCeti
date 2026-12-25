/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Partial

import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.BilinearForm.Dual.Prod
import TauCeti.LinearAlgebra.Projection.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Partial Fourier transforms along a decomposition of an adelic vector space

Let $`K` be a number field with adele ring $`\mathbb{A}` and standard character $`\psi`
($`\operatorname{adeleAddChar}(K)`), let $`V` be a finite-dimensional $`K`-vector space with a
bilinear form $`B`, and let $`V = V_1 \oplus V_2` be a decomposition into complementary subspaces.
Write $`x = x_1 + x_2` for the decomposition of $`x \in V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V`
along $`V_{\mathbb{A}} = {V_1}_{\mathbb{A}} \oplus {V_2}_{\mathbb{A}}`. The *partial Fourier
transform in the $`V_2` directions* is

$`\mathcal{F}_2 f (x) = \int_{{V_2}_{\mathbb{A}}} \psi (-B_{\mathbb{A}} (z, x_2)) f (x_1 + z) dz`
({forward (full := TauCeti.GlobalNumberFields.adeleTensorPartialFourier)}`adeleTensorPartialFourier`),

the Fourier transform on $`{V_2}_{\mathbb{A}}`, for the restriction of $`B` to $`V_2` and the
self-dual measure of $`{V_2}_{\mathbb{A}}`, of the fibre $`z \mapsto f (x_1 + z)`, evaluated at
$`x_2`.

With no hypothesis on $`B`:

* the fibres $`z \mapsto f (x_1 + z)` of $`f \in S(V_{\mathbb{A}})` lie in $`S({V_2}_{\mathbb{A}})`
  ({forward (full := TauCeti.GlobalNumberFields.comp_add_baseChange_subtype_mem_adeleTensorSchwartzBruhat)}`comp_add_baseChange_subtype_mem_adeleTensorSchwartzBruhat`);
* $`\mathcal{F}_2` sends $`f_1 (x_1) f_2 (x_2)` to $`f_1 (x_1) \hat{f}_2 (x_2)`
  ({forward (full := TauCeti.GlobalNumberFields.adeleTensorPartialFourier_mul)}`adeleTensorPartialFourier_mul`).

When the restriction of $`B` to $`V_2` is nondegenerate:

* for a basis $`c_1` of $`V_1` and a basis $`b_2` of $`V_2`, $`\mathcal{F}_2 f` read in the
  coordinates of $`(c_1, b_2)` is the partial transform
  {forward_lean (ns := TauCeti.GlobalNumberFields)}`adelePiPartialFourier` on
  $`\mathbb{A}^{\iota} \times \mathbb{A}^{\kappa}` of $`f` read in the coordinates of $`(c_1, c_2)`,
  where $`c_2` is the dual basis of $`b_2` for the restriction of $`B` to $`V_2`
  ({forward (full := TauCeti.GlobalNumberFields.adeleTensorPartialFourier_comp_equivFun_symm)}`adeleTensorPartialFourier_comp_equivFun_symm`);
* $`\mathcal{F}_2` preserves $`S(V_{\mathbb{A}})`
  ({forward (full := TauCeti.GlobalNumberFields.adeleTensorPartialFourier_mem_adeleTensorSchwartzBruhat)}`adeleTensorPartialFourier_mem_adeleTensorSchwartzBruhat`);
* *partial inversion*: $`\mathcal{F}_2(\mathcal{F}_2 f)(x_1 + x_2) = f(x_1 - \tau x_2)` on
  $`S(V_{\mathbb{A}})`, where $`B(\tau u, v) = B(v, u)` on $`V_2`
  ({forward (full := TauCeti.GlobalNumberFields.adeleTensorPartialFourier_adeleTensorPartialFourier)}`adeleTensorPartialFourier_adeleTensorPartialFourier`),
  so $`\mathcal{F}_2(\mathcal{F}_2 f)(x_1 + x_2) = f(x_1 - x_2)` when $`B` is symmetric on $`V_2`.

If $`B` is nondegenerate and the decomposition is $`B`-orthogonal,
$`B (V_1, V_2) = B (V_2, V_1) = 0`, then for $`f` integrable for the self-dual measure of
$`V_{\mathbb{A}}`, composing the partial transforms in the $`V_2` and in the $`V_1` directions gives
the full transform $`\hat{f}` for $`\psi (B_{\mathbb{A}} (\cdot, \cdot))` and the self-dual measure
of $`V_{\mathbb{A}}`
({forward (full := TauCeti.GlobalNumberFields.adeleTensorPartialFourier_symm_adeleTensorPartialFourier)}`adeleTensorPartialFourier_symm_adeleTensorPartialFourier`),
so the two partial transforms commute on such $`f`
({forward (full := TauCeti.GlobalNumberFields.adeleTensorPartialFourier_symm_adeleTensorPartialFourier_comm)}`adeleTensorPartialFourier_symm_adeleTensorPartialFourier_comm`).

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.adeleTensorPartialFourier`: the partial transform
  $`\mathcal{F}_2` on $`V_{\mathbb{A}}` in the $`V_2` directions.

## Main results

* {forward}`TauCeti.GlobalNumberFields.adeleTensorPartialFourier_baseChange_subtype_add`:
  $`\mathcal{F}_2` at $`x_1 + x_2`.
* {forward}`TauCeti.GlobalNumberFields.comp_add_baseChange_subtype_mem_adeleTensorSchwartzBruhat`:
  fibres of $`f \in S(V_{\mathbb{A}})` lie in $`S({V_2}_{\mathbb{A}})`.
* {forward}`TauCeti.GlobalNumberFields.adeleTensorPartialFourier_mul`: $`\mathcal{F}_2` of a
  product.
* {forward}`TauCeti.GlobalNumberFields.adeleTensorPartialFourier_comp_equivFun_symm`:
  $`\mathcal{F}_2` in coordinates.
* {forward}`TauCeti.GlobalNumberFields.adeleTensorPartialFourier_mem_adeleTensorSchwartzBruhat`:
  $`\mathcal{F}_2` preserves $`S(V_{\mathbb{A}})`.
* {forward}`TauCeti.GlobalNumberFields.adeleTensorPartialFourier_adeleTensorPartialFourier`,
  {forward}`TauCeti.GlobalNumberFields.adeleTensorPartialFourier_adeleTensorPartialFourier_of_isSymm`:
  partial Fourier inversion.
* {forward}`TauCeti.GlobalNumberFields.adeleTensorPartialFourier_symm_adeleTensorPartialFourier`:
  for a nondegenerate $`B`, a $`B`-orthogonal decomposition and integrable $`f`,
  $`\mathcal{F}_1(\mathcal{F}_2 f)` is the Fourier transform of $`f` on $`V_{\mathbb{A}}`, and
  {forward}`TauCeti.GlobalNumberFields.adeleTensorPartialFourier_symm_adeleTensorPartialFourier_comm`:
  $`\mathcal{F}_1(\mathcal{F}_2 f) = \mathcal{F}_2(\mathcal{F}_1 f)` for integrable $`f`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §4.1.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
-/

public section

noncomputable section

open Function Module MeasureTheory Measure NumberField Submodule
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {V₁ V₂ : Submodule K V}

variable [FiniteDimensional K V]

/-! ### Fibres -/

/-- *Fibres of Schwartz–Bruhat functions along $`{V_2}_{\mathbb{A}}`*: for
$`f \in S(V_{\mathbb{A}})` and $`x_1 \in {V_1}_{\mathbb{A}}`, the fibre $`z \mapsto f (x_1 + z)`
lies in $`S({V_2}_{\mathbb{A}})`. -/
theorem comp_add_baseChange_subtype_mem_adeleTensorSchwartzBruhat (h : IsCompl V₁ V₂)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V) (a : 𝔸[K] ⊗[K] V₁) :
    (fun z ↦ f (V₁.subtype.baseChange 𝔸[K] a + V₂.subtype.baseChange 𝔸[K] z)) ∈
      adeleTensorSchwartzBruhat K V₂ := by
  set c₁ := finBasis K V₁
  set c₂ := finBasis K V₂
  rw [mem_adeleTensorSchwartzBruhat_iff ((c₁.prod c₂).map (prodEquivOfIsCompl V₁ V₂ h))] at hf
  rw [mem_adeleTensorSchwartzBruhat_iff c₂]
  convert comp_sumElim_mem_adelePiSchwartzBruhat hf ((c₁.baseChange 𝔸[K]).equivFun a) using 1
  funext z
  simp only [comp_apply, Basis.prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim,
    LinearEquiv.symm_apply_apply]

/-! ### The definition -/

variable [MeasurableSpace (𝔸[K] ⊗[K] V₂)]

variable (K B) in
/-- *The partial Fourier transform in the {lean}`V₂` directions* on $`V_{\mathbb{A}}`, for a
decomposition $`V = V_1 \oplus V_2`: writing $`x = x_1 + x_2` along
$`V_{\mathbb{A}} = {V_1}_{\mathbb{A}} \oplus {V_2}_{\mathbb{A}}`,
$`\mathcal{F}_2 f (x) = \int_{{V_2}_{\mathbb{A}}} \psi (-B_{\mathbb{A}} (z, x_2)) f (x_1 + z) dz`,
the transform of the fibre $`z \mapsto f (x_1 + z)` on $`{V_2}_{\mathbb{A}}` for the restriction of
{lean}`B` to {lean}`V₂` and the self-dual measure of $`{V_2}_{\mathbb{A}}`, at $`x_2`. -/
def adeleTensorPartialFourier (h : IsCompl V₁ V₂) (f : 𝔸[K] ⊗[K] V → ℂ) (x : 𝔸[K] ⊗[K] V) : ℂ :=
  VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V₂)
    ((B.restrict V₂).baseChange 𝔸[K])
    (fun z ↦ f (V₁.subtype.baseChange 𝔸[K] ((V₁.projectionOnto V₂ h).baseChange 𝔸[K] x) +
      V₂.subtype.baseChange 𝔸[K] z))
    ((V₂.projectionOnto V₁ h.symm).baseChange 𝔸[K] x)

/-- The partial transform at $`x_1 + x_2`, with $`x_1 \in {V_1}_{\mathbb{A}}` and
$`x_2 \in {V_2}_{\mathbb{A}}`, is the transform on $`{V_2}_{\mathbb{A}}` of the fibre
$`z \mapsto f (x_1 + z)` at $`x_2`. -/
theorem adeleTensorPartialFourier_baseChange_subtype_add (h : IsCompl V₁ V₂) (f : 𝔸[K] ⊗[K] V → ℂ)
    (a : 𝔸[K] ⊗[K] V₁) (y : 𝔸[K] ⊗[K] V₂) :
    adeleTensorPartialFourier K B h f
        (V₁.subtype.baseChange 𝔸[K] a + V₂.subtype.baseChange 𝔸[K] y) =
      VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V₂)
        ((B.restrict V₂).baseChange 𝔸[K])
        (fun z ↦ f (V₁.subtype.baseChange 𝔸[K] a + V₂.subtype.baseChange 𝔸[K] z)) y := by
  rw [adeleTensorPartialFourier]
  simp only [map_add, baseChange_projectionOnto_baseChange_subtype,
    baseChange_projectionOnto_baseChange_subtype_eq_zero, add_zero, zero_add]

/-- *The partial transform of a product*: for functions {lean}`f₁` on $`{V_1}_{\mathbb{A}}` and
{lean}`f₂` on $`{V_2}_{\mathbb{A}}`, the partial transform of $`x \mapsto f_1 (x_1) f_2 (x_2)` is
$`x \mapsto f_1 (x_1) \hat{f}_2 (x_2)`, where $`\hat{f}_2` is the transform on $`{V_2}_{\mathbb{A}}`
for the restriction of {lean}`B` to {lean}`V₂` and the self-dual measure. No hypothesis on
{lean}`f₁` or {lean}`f₂` is needed. -/
theorem adeleTensorPartialFourier_mul (h : IsCompl V₁ V₂) (f₁ : 𝔸[K] ⊗[K] V₁ → ℂ)
    (f₂ : 𝔸[K] ⊗[K] V₂ → ℂ) (x : 𝔸[K] ⊗[K] V) :
    adeleTensorPartialFourier K B h (fun x ↦ f₁ ((V₁.projectionOnto V₂ h).baseChange 𝔸[K] x) *
        f₂ ((V₂.projectionOnto V₁ h.symm).baseChange 𝔸[K] x)) x =
      f₁ ((V₁.projectionOnto V₂ h).baseChange 𝔸[K] x) *
        VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V₂)
          ((B.restrict V₂).baseChange 𝔸[K]) f₂
          ((V₂.projectionOnto V₁ h.symm).baseChange 𝔸[K] x) := by
  conv_lhs => rw [← baseChange_subtype_projectionOnto_add_eq_self h x]
  rw [adeleTensorPartialFourier_baseChange_subtype_add]
  simp only [map_add, baseChange_projectionOnto_baseChange_subtype,
    baseChange_projectionOnto_baseChange_subtype_eq_zero, add_zero, zero_add]
  exact congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ f₂ _) _

/-! ### Coordinates -/

variable [TopologicalSpace (𝔸[K] ⊗[K] V₂)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V₂)]
  [BorelSpace (𝔸[K] ⊗[K] V₂)]

/-- *The partial transform in coordinates*: for a basis {lean}`c₁` of {lean}`V₁`, a basis {lean}`b₂`
of {lean}`V₂` and the dual basis $`c_2` of {lean}`b₂` for the restriction of {lean}`B` to
{lean}`V₂`, the partial transform $`\mathcal{F}_2 f` read in the coordinates of the basis
$`(c_1, b_2)` of {lean}`V` is the partial transform {name}`adelePiPartialFourier` on
$`\mathbb{A}^{\iota} \times \mathbb{A}^{\kappa}` of {lean}`f` read in the coordinates of
$`(c_1, c_2)`. No integrability hypothesis is needed. -/
theorem adeleTensorPartialFourier_comp_equivFun_symm {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] (h : IsCompl V₁ V₂) (hB₂ : (B.restrict V₂).Nondegenerate)
    (c₁ : Basis ι K V₁) (b₂ : Basis κ K V₂) (f : 𝔸[K] ⊗[K] V → ℂ) :
    adeleTensorPartialFourier K B h f ∘
        (((c₁.prod b₂).map (prodEquivOfIsCompl V₁ V₂ h)).baseChange 𝔸[K]).equivFun.symm =
      adelePiPartialFourier K ι κ (f ∘ (((c₁.prod ((B.restrict V₂).dualBasis hB₂ b₂)).map
        (prodEquivOfIsCompl V₁ V₂ h)).baseChange 𝔸[K]).equivFun.symm) := by
  funext t
  rw [← Sum.elim_comp_inl_inr t, comp_apply,
    Basis.prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim h c₁ b₂,
    adeleTensorPartialFourier_baseChange_subtype_add,
    fourierIntegral_baseChange_eq_adelePiFourier hB₂ b₂, LinearEquiv.apply_symm_apply,
    adelePiPartialFourier_sumElim]
  congr 1
  funext z
  simp only [comp_apply, Basis.prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim h c₁]

/-! ### Preservation and inversion -/

/-- *The partial transform preserves $`S(V_{\mathbb{A}})`* when the restriction of {lean}`B` to
{lean}`V₂` is nondegenerate. -/
theorem adeleTensorPartialFourier_mem_adeleTensorSchwartzBruhat (h : IsCompl V₁ V₂)
    (hB₂ : (B.restrict V₂).Nondegenerate) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    adeleTensorPartialFourier K B h f ∈ adeleTensorSchwartzBruhat K V := by
  classical
  set c₁ := finBasis K V₁
  set b₂ := finBasis K V₂
  rw [mem_adeleTensorSchwartzBruhat_iff ((c₁.prod b₂).map (prodEquivOfIsCompl V₁ V₂ h)),
    adeleTensorPartialFourier_comp_equivFun_symm h hB₂]
  exact adelePiPartialFourier_mem_adelePiSchwartzBruhat
    ((mem_adeleTensorSchwartzBruhat_iff _).1 hf)

/-- *Partial Fourier inversion on $`S(V_{\mathbb{A}})`*: if the restriction of {lean}`B` to
{lean}`V₂` is nondegenerate and $`\tau : V_2 \to V_2` satisfies $`B(\tau u, v) = B(v, u)`, then
$`\mathcal{F}_2(\mathcal{F}_2 f)(x_1 + x_2) = f(x_1 - \tau x_2)` for $`f \in S(V_{\mathbb{A}})`,
$`x_1 \in {V_1}_{\mathbb{A}}` and $`x_2 \in {V_2}_{\mathbb{A}}`. -/
theorem adeleTensorPartialFourier_adeleTensorPartialFourier (h : IsCompl V₁ V₂)
    (hB₂ : (B.restrict V₂).Nondegenerate) {τ : V₂ →ₗ[K] V₂}
    (hτ : ∀ u v, B.restrict V₂ (τ u) v = B.restrict V₂ v u) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) (a : 𝔸[K] ⊗[K] V₁) (y : 𝔸[K] ⊗[K] V₂) :
    adeleTensorPartialFourier K B h (adeleTensorPartialFourier K B h f)
        (V₁.subtype.baseChange 𝔸[K] a + V₂.subtype.baseChange 𝔸[K] y) =
      f (V₁.subtype.baseChange 𝔸[K] a - V₂.subtype.baseChange 𝔸[K] (τ.baseChange 𝔸[K] y)) := by
  simp_rw [adeleTensorPartialFourier_baseChange_subtype_add]
  rw [fourierIntegral_fourierIntegral_baseChange_of_transpose hB₂ hτ
    (comp_add_baseChange_subtype_mem_adeleTensorSchwartzBruhat h hf a), map_neg, ← sub_eq_add_neg]

/-- *Partial Fourier inversion for a form symmetric on {lean}`V₂`*:
$`\mathcal{F}_2(\mathcal{F}_2 f)(x_1 + x_2) = f(x_1 - x_2)` for $`f \in S(V_{\mathbb{A}})`. -/
theorem adeleTensorPartialFourier_adeleTensorPartialFourier_of_isSymm (h : IsCompl V₁ V₂)
    (hB₂ : (B.restrict V₂).Nondegenerate) (hsymm : (B.restrict V₂).IsSymm) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) (a : 𝔸[K] ⊗[K] V₁) (y : 𝔸[K] ⊗[K] V₂) :
    adeleTensorPartialFourier K B h (adeleTensorPartialFourier K B h f)
        (V₁.subtype.baseChange 𝔸[K] a + V₂.subtype.baseChange 𝔸[K] y) =
      f (V₁.subtype.baseChange 𝔸[K] a - V₂.subtype.baseChange 𝔸[K] y) := by
  simpa using adeleTensorPartialFourier_adeleTensorPartialFourier h hB₂ (τ := LinearMap.id)
    (fun u v ↦ hsymm.eq u v) hf a y

/-! ### Composition -/

variable [TopologicalSpace (𝔸[K] ⊗[K] V₁)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V₁)]
  [MeasurableSpace (𝔸[K] ⊗[K] V₁)] [BorelSpace (𝔸[K] ⊗[K] V₁)]
  [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]
  [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)]

/-- *Composing the partial transforms gives the Fourier transform*: for a nondegenerate {lean}`B`, a
{lean}`B`-orthogonal decomposition $`V = V_1 \oplus V_2` ($`B (V_1, V_2) = B (V_2, V_1) = 0`) and
integrable {lean}`f`, the partial transform in the {lean}`V₁` directions of the partial transform in
the {lean}`V₂` directions of {lean}`f` is the transform $`\hat{f}` for
$`\psi (B_{\mathbb{A}} (\cdot, \cdot))` and the self-dual measure of $`V_{\mathbb{A}}`. -/
theorem adeleTensorPartialFourier_symm_adeleTensorPartialFourier (hB : B.Nondegenerate)
    (h : IsCompl V₁ V₂) (h₁₂ : V₂ ≤ V₁.orthogonalBilin B) (h₂₁ : V₁ ≤ V₂.orthogonalBilin B)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : Integrable f (adeleTensorSelfDualHaar K V)) :
    adeleTensorPartialFourier K B h.symm (adeleTensorPartialFourier K B h f) =
      VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K]) f := by
  classical
  have hB₁ := LinearMap.BilinForm.nondegenerate_restrict_of_le_orthogonalBilin hB h.symm h₁₂
  have hB₂ := LinearMap.BilinForm.nondegenerate_restrict_of_le_orthogonalBilin hB h h₂₁
  set c₁ := finBasis K V₁
  set c₂ := finBasis K V₂
  set b₁ := (B.restrict V₁).flip.dualBasis hB₁.flip c₁
  set b₂ := (B.restrict V₂).flip.dualBasis hB₂.flip c₂
  have hc₁ : (B.restrict V₁).dualBasis hB₁ b₁ = c₁ :=
    LinearMap.BilinForm.dualBasis_dualBasis_flip hB₁ c₁
  have hc₂ : (B.restrict V₂).dualBasis hB₂ b₂ = c₂ :=
    LinearMap.BilinForm.dualBasis_dualBasis_flip hB₂ c₂
  -- `(c₁, c₂)` is the `B`-dual basis of `(b₁, b₂)`.
  have hc : B.dualBasis hB ((b₁.prod b₂).map (prodEquivOfIsCompl V₁ V₂ h)) =
      (c₁.prod c₂).map (prodEquivOfIsCompl V₁ V₂ h) := by
    rw [LinearMap.BilinForm.dualBasis_prod_map_prodEquivOfIsCompl hB h h₁₂ h₂₁ hB₁ hB₂, hc₁, hc₂]
  have hF : Integrable (f ∘ (((c₁.prod c₂).map (prodEquivOfIsCompl V₁ V₂ h)).baseChange
      𝔸[K]).equivFun.symm) (Measure.pi fun _ ↦ adeleSelfDualHaar K) :=
    (integrable_comp_equivFun_symm_iff _).2 hf
  funext x
  obtain ⟨t, rfl⟩ :=
    (((b₁.prod b₂).map (prodEquivOfIsCompl V₁ V₂ h)).baseChange 𝔸[K]).equivFun.symm.surjective x
  -- `f̂` in the coordinates of `(b₁, b₂)` is `adelePiFourier` of `f` in those of `(c₁, c₂)`;
  -- Fubini splits it into the partial transforms in the `ι` and the `κ` coordinates.
  rw [fourierIntegral_baseChange_eq_adelePiFourier hB
      ((b₁.prod b₂).map (prodEquivOfIsCompl V₁ V₂ h)), hc, LinearEquiv.apply_symm_apply,
    ← Sum.elim_comp_inl_inr t, adelePiFourier_sumElim hF]
  -- The outer partial transform `𝓕₁` in the coordinates of `b₁`.
  rw [Basis.prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim, add_comm,
    adeleTensorPartialFourier_baseChange_subtype_add h.symm,
    fourierIntegral_baseChange_eq_adelePiFourier hB₁ b₁, hc₁, LinearEquiv.apply_symm_apply]
  -- The inner partial transform `𝓕₂` in the coordinates of `(c₁, b₂)`.
  congr 1
  funext w
  rw [comp_apply, add_comm,
    ← Basis.prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim h c₁ b₂ w,
    ← comp_apply (f := adeleTensorPartialFourier K B h f),
    adeleTensorPartialFourier_comp_equivFun_symm h hB₂, hc₂]

/-- *The partial transforms commute*: for a nondegenerate {lean}`B`, a {lean}`B`-orthogonal
decomposition $`V = V_1 \oplus V_2` and integrable {lean}`f`,
$`\mathcal{F}_1(\mathcal{F}_2 f) = \mathcal{F}_2(\mathcal{F}_1 f)`, both being $`\hat{f}`. -/
theorem adeleTensorPartialFourier_symm_adeleTensorPartialFourier_comm (hB : B.Nondegenerate)
    (h : IsCompl V₁ V₂) (h₁₂ : V₂ ≤ V₁.orthogonalBilin B) (h₂₁ : V₁ ≤ V₂.orthogonalBilin B)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : Integrable f (adeleTensorSelfDualHaar K V)) :
    adeleTensorPartialFourier K B h.symm (adeleTensorPartialFourier K B h f) =
      adeleTensorPartialFourier K B h (adeleTensorPartialFourier K B h.symm f) := by
  rw [adeleTensorPartialFourier_symm_adeleTensorPartialFourier hB h h₁₂ h₂₁ hf]
  exact (adeleTensorPartialFourier_symm_adeleTensorPartialFourier hB h.symm h₂₁ h₁₂ hf).symm

end TauCeti.GlobalNumberFields
