/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.BaseChange
public import TauCeti.LinearAlgebra.Dual.Contragredient.Pairing
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Haar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.Dilation
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Poisson.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Poisson summation on an adelic vector space

Let $`K` be a number field with adele ring $`\mathbb{A}` and standard character $`\psi`, let $`V` be
a finite-dimensional $`K`-vector space with $`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V`, and let
$`B` be a nondegenerate bilinear form on $`V`. For $`f` in the Schwartz–Bruhat space
$`S(V_{\mathbb{A}})` ({forward_lean (ns := TauCeti.GlobalNumberFields)}`adeleTensorSchwartzBruhat`)
and its transform $`\hat{f}(y) = \int \psi(-B_{\mathbb{A}}(x, y)) f(x) \, dx` for the self-dual
measure $`\operatorname{adeleTensorSelfDualHaar}(K, V)`, this file proves *Poisson summation* over
the lattice $`V \subset V_{\mathbb{A}}`, embedded as $`v \mapsto 1 \otimes v`: both
$`v \mapsto f (1 \otimes v)` and $`v \mapsto \hat{f} (1 \otimes v)` are absolutely summable over
$`V`, and $`\sum_{v \in V} \hat{f} (1 \otimes v) = \sum_{v \in V} f (1 \otimes v)`
({forward (full := TauCeti.GlobalNumberFields.tsum_fourierIntegral_one_tmul)}`tsum_fourierIntegral_one_tmul`).

For a basis $`b` of $`V` and its $`B`-dual basis $`c`, the transform read in the coordinates of $`b`
is the transform {forward_lean (ns := TauCeti.GlobalNumberFields)}`adelePiFourier` of $`f` read in
the coordinates of $`c`
({name (full := TauCeti.GlobalNumberFields.fourierIntegral_baseChange_eq_adelePiFourier)}`fourierIntegral_baseChange_eq_adelePiFourier`).
Both bases identify $`V` with $`K^n`, so the statement is Poisson summation on $`\mathbb{A}^n`
({name (full := TauCeti.GlobalNumberFields.tsum_adelePiFourier_algebraMap)}`tsum_adelePiFourier_algebraMap`).

The *dilated form*: for an $`\mathbb{A}`-linear automorphism $`g` of $`V_{\mathbb{A}}`,
$`\sum_{v \in V} f(g(1 \otimes v)) = |\det g|_{\mathbb{A}}^{-1} \sum_{v \in V} \hat{f}(g^*(1 \otimes v))`,
where $`g^*` is the inverse of the $`B_{\mathbb{A}}`-adjoint of $`g`
({name}`LinearMap.pairingContragredient`), i.e.
$`B_{\mathbb{A}}(g(x), g^*(y)) = B_{\mathbb{A}}(x, y)`
({forward (full := TauCeti.GlobalNumberFields.tsum_comp_linearEquiv_one_tmul_eq_tsum_fourierIntegral)}`tsum_comp_linearEquiv_one_tmul_eq_tsum_fourierIntegral`).
It is the undilated form for $`f \circ g`, which lies in $`S(V_{\mathbb{A}})`
({name (full := TauCeti.GlobalNumberFields.comp_linearEquiv_mem_adeleTensorSchwartzBruhat_iff)}`comp_linearEquiv_mem_adeleTensorSchwartzBruhat_iff`),
with the transform of $`f \circ g` from
{name (full := TauCeti.GlobalNumberFields.fourierIntegral_comp_linearEquiv)}`fourierIntegral_comp_linearEquiv`.
For an idele $`a` acting by scalars, $`\det g = a^{\dim V}`
({name}`LinearEquiv.det_eq_pow_of_forall_eq_smul`) and $`g^*` is multiplication by $`a^{-1}`, so
$`\sum_{v \in V} f(a \otimes v) = |a|_{\mathbb{A}}^{-\dim V} \sum_{v \in V} \hat{f}(a^{-1} \otimes v)`
({forward (full := TauCeti.GlobalNumberFields.tsum_tmul_eq_tsum_fourierIntegral_inv_tmul)}`tsum_tmul_eq_tsum_fourierIntegral_inv_tmul`).

## Main results

* {forward}`TauCeti.GlobalNumberFields.summable_norm_one_tmul_of_mem_adeleTensorSchwartzBruhat`,
  {forward}`TauCeti.GlobalNumberFields.summable_norm_fourierIntegral_one_tmul`: absolute
  convergence.
* {forward}`TauCeti.GlobalNumberFields.tsum_fourierIntegral_one_tmul`: Poisson summation over $`V`.
* {forward}`TauCeti.GlobalNumberFields.tsum_comp_linearEquiv_one_tmul_eq_tsum_fourierIntegral`:
  Poisson summation over $`V` dilated by $`g \in \operatorname{GL}(V_{\mathbb{A}})`, with
  {forward (full := TauCeti.GlobalNumberFields.summable_norm_comp_linearEquiv_one_tmul)}`summable_norm_comp_linearEquiv_one_tmul`
  and
  {forward (full := TauCeti.GlobalNumberFields.summable_norm_fourierIntegral_pairingContragredient_one_tmul)}`summable_norm_fourierIntegral_pairingContragredient_one_tmul`
  for absolute convergence.
* {forward}`TauCeti.GlobalNumberFields.tsum_tmul_eq_tsum_fourierIntegral_inv_tmul`: the case of an
  idele acting by scalars.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels
  and A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §4.2.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
-/

public section

noncomputable section

open Function Module MeasureTheory NumberField
open scoped NumberField.AdeleRing TensorProduct NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {ι : Type*} [Fintype ι]

omit [FiniteDimensional K V] [Fintype ι] in
/-- Reading {lean}`f` in the coordinates of $`b \otimes 1`, the points $`1 \otimes v` of {lean}`V`
become the points of $`K^{\iota}`. -/
private theorem comp_equivFun_symm_algebraMap [Finite ι] (b : Basis ι K V) (f : 𝔸[K] ⊗[K] V → ℂ)
    (γ : ι → K) :
    (f ∘ (b.baseChange 𝔸[K]).equivFun.symm) (fun i ↦ algebraMap K 𝔸[K] (γ i)) =
      f (1 ⊗ₜ b.equivFun.symm γ) := by
  rw [comp_apply, ← b.equivFun.apply_symm_apply γ,
    ← funext (Basis.baseChange_equivFun_one_tmul b (b.equivFun.symm γ)),
    LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

/-- *Schwartz–Bruhat functions on $`V_{\mathbb{A}}` are absolutely summable over {lean}`V`.* -/
theorem summable_norm_one_tmul_of_mem_adeleTensorSchwartzBruhat {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) : Summable fun v : V ↦ ‖f (1 ⊗ₜ v)‖ := by
  set b := Module.finBasis K V
  have h := summable_algebraMap_of_mem_adelePiSchwartzBruhat
    ((mem_adeleTensorSchwartzBruhat_iff b).1 hf)
  simp only [comp_equivFun_symm_algebraMap] at h
  exact summable_norm_iff.2 ((b.equivFun.symm.toEquiv.summable_iff
    (f := fun v : V ↦ f (1 ⊗ₜ v))).1 h)

/-- *Schwartz–Bruhat functions on $`V_{\mathbb{A}}` dilated by
$`g \in \operatorname{GL}(V_{\mathbb{A}})` are absolutely summable over {lean}`V`.* -/
theorem summable_norm_comp_linearEquiv_one_tmul {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) (g : (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) :
    Summable fun v : V ↦ ‖f (g (1 ⊗ₜ v))‖ :=
  summable_norm_one_tmul_of_mem_adeleTensorSchwartzBruhat
    ((comp_linearEquiv_mem_adeleTensorSchwartzBruhat_iff g).2 hf)

variable [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]
  [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)] {B : LinearMap.BilinForm K V}

/-- On {lean}`V`, the transform is the transform {name}`adelePiFourier` of {lean}`f` read in the
coordinates of the {lean}`B`-dual basis of {lean}`b`, at the coordinates of $`v` in {lean}`b`. -/
private theorem fourierIntegral_one_tmul [DecidableEq ι] (hB : B.Nondegenerate) (b : Basis ι K V)
    (f : 𝔸[K] ⊗[K] V → ℂ) (γ : ι → K) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K]) f (1 ⊗ₜ b.equivFun.symm γ) =
      adelePiFourier K ι (f ∘ ((B.dualBasis hB b).baseChange 𝔸[K]).equivFun.symm)
        (fun i ↦ algebraMap K 𝔸[K] (γ i)) := by
  rw [fourierIntegral_baseChange_eq_adelePiFourier hB b,
    funext (Basis.baseChange_equivFun_one_tmul b (b.equivFun.symm γ)), LinearEquiv.apply_symm_apply]

/-- *The transform of a Schwartz–Bruhat function on $`V_{\mathbb{A}}` is absolutely summable over
{lean}`V`.* -/
theorem summable_norm_fourierIntegral_one_tmul (hB : B.Nondegenerate) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    Summable fun v : V ↦ ‖VectorFourier.fourierIntegral (adeleAddChar K)
      (adeleTensorSelfDualHaar K V) (B.baseChange 𝔸[K]) f (1 ⊗ₜ v)‖ := by
  classical
  set b := Module.finBasis K V
  have h := summable_adelePiFourier_algebraMap
    ((mem_adeleTensorSchwartzBruhat_iff (B.dualBasis hB b)).1 hf)
  simp only [← fourierIntegral_one_tmul hB b] at h
  exact summable_norm_iff.2 ((b.equivFun.symm.toEquiv.summable_iff
    (f := fun v : V ↦ VectorFourier.fourierIntegral (adeleAddChar K)
      (adeleTensorSelfDualHaar K V) (B.baseChange 𝔸[K]) f (1 ⊗ₜ v))).1 h)

/-- *Poisson summation on $`V_{\mathbb{A}}`.* For a nondegenerate bilinear form {lean}`B` on
{lean}`V`, $`f \in S(V_{\mathbb{A}})` and its transform
$`\hat{f}(y) = \int \psi(-B_{\mathbb{A}}(x, y)) f(x) \, dx` for the self-dual measure,
$`\sum_{v \in V} \hat{f} (1 \otimes v) = \sum_{v \in V} f (1 \otimes v)`; both series converge
absolutely ({name}`summable_norm_one_tmul_of_mem_adeleTensorSchwartzBruhat`,
{name}`summable_norm_fourierIntegral_one_tmul`). -/
theorem tsum_fourierIntegral_one_tmul (hB : B.Nondegenerate) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    ∑' v : V, VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K]) f (1 ⊗ₜ v) =
      ∑' v : V, f (1 ⊗ₜ v) := by
  classical
  set b := Module.finBasis K V
  set c := B.dualBasis hB b
  rw [← b.equivFun.symm.toEquiv.tsum_eq, ← c.equivFun.symm.toEquiv.tsum_eq]
  simp only [LinearEquiv.coe_toEquiv, fourierIntegral_one_tmul hB b]
  rw [tsum_adelePiFourier_algebraMap ((mem_adeleTensorSchwartzBruhat_iff c).1 hf)]
  simp only [comp_equivFun_symm_algebraMap]

/-! ### Dilated Poisson summation -/

/-- The transform of $`f \circ g` is $`|\det g|_{\mathbb{A}}^{-1}` times the transform of {lean}`f`
at $`g^*(y)`, specialized from {name}`fourierIntegral_comp_linearEquiv` to the pairing
$`B_{\mathbb{A}}` and the self-dual measure. -/
private theorem fourierIntegral_comp_linearEquiv_baseChange (hB : B.Nondegenerate)
    (g : (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (f : 𝔸[K] ⊗[K] V → ℂ) (y : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K]) (f ∘ g) y =
      ((ideleNorm (LinearEquiv.det g) : ℝ≥0) : ℝ)⁻¹ •
        VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) f
          ((B.baseChange 𝔸[K]).pairingContragredient (B.bijective_flip_baseChange hB) g y) :=
  fourierIntegral_comp_linearEquiv _ _ _ _ g f y

/-- *The transform of a Schwartz–Bruhat function on $`V_{\mathbb{A}}`, dilated by the contragredient
$`g^*` of $`g \in \operatorname{GL}(V_{\mathbb{A}})`, is absolutely summable over {lean}`V`.* -/
theorem summable_norm_fourierIntegral_pairingContragredient_one_tmul (hB : B.Nondegenerate)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    (g : (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) :
    Summable fun v : V ↦ ‖VectorFourier.fourierIntegral (adeleAddChar K)
      (adeleTensorSelfDualHaar K V) (B.baseChange 𝔸[K]) f
      ((B.baseChange 𝔸[K]).pairingContragredient (B.bijective_flip_baseChange hB) g
        (1 ⊗ₜ v))‖ := by
  have h := (summable_norm_fourierIntegral_one_tmul hB
    ((comp_linearEquiv_mem_adeleTensorSchwartzBruhat_iff g).2 hf)).mul_left
      ((ideleNorm (LinearEquiv.det g) : ℝ≥0) : ℝ)
  refine h.congr fun v ↦ ?_
  rw [fourierIntegral_comp_linearEquiv_baseChange hB, norm_smul, norm_inv, Real.norm_eq_abs,
    NNReal.abs_eq, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 (Units.ne_zero _))]

/-- *Dilated Poisson summation on $`V_{\mathbb{A}}`.* For a nondegenerate bilinear form {lean}`B` on
{lean}`V`, $`f \in S(V_{\mathbb{A}})` with transform $`\hat{f}` for
$`\psi (B_{\mathbb{A}} (\cdot, \cdot))` and the self-dual measure, and an $`\mathbb{A}`-linear
automorphism {lean}`g` of $`V_{\mathbb{A}}`,
$`\sum_{v \in V} f(g(1 \otimes v)) = |\det g|_{\mathbb{A}}^{-1} \sum_{v \in V} \hat{f}(g^*(1 \otimes v))`,
where $`g^*` is the contragredient of {lean}`g` for $`B_{\mathbb{A}}`:
$`B_{\mathbb{A}}(g(x), g^*(y)) = B_{\mathbb{A}}(x, y)`, so $`g^*` is the inverse of the adjoint of
{lean}`g`. Both series converge absolutely ({name}`summable_norm_comp_linearEquiv_one_tmul`,
{name}`summable_norm_fourierIntegral_pairingContragredient_one_tmul`). -/
theorem tsum_comp_linearEquiv_one_tmul_eq_tsum_fourierIntegral (hB : B.Nondegenerate)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    (g : (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) :
    ∑' v : V, f (g (1 ⊗ₜ v)) =
      ((ideleNorm (LinearEquiv.det g) : ℝ≥0) : ℝ)⁻¹ •
        ∑' v : V, VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) f
          ((B.baseChange 𝔸[K]).pairingContragredient (B.bijective_flip_baseChange hB) g
            (1 ⊗ₜ v)) := by
  have h := tsum_fourierIntegral_one_tmul hB
    ((comp_linearEquiv_mem_adeleTensorSchwartzBruhat_iff g).2 hf)
  simp only [fourierIntegral_comp_linearEquiv_baseChange hB, comp_apply] at h
  rw [← h, tsum_const_smul'']

/-- *Dilated Poisson summation on $`V_{\mathbb{A}}` for an idele acting by scalars.* For a
nondegenerate bilinear form {lean}`B` on {lean}`V`, $`f \in S(V_{\mathbb{A}})` and an idele
{lean}`a`,
$`\sum_{v \in V} f(a \otimes v) = |a|_{\mathbb{A}}^{-\dim V} \sum_{v \in V} \hat{f}(a^{-1} \otimes v)`.
-/
theorem tsum_tmul_eq_tsum_fourierIntegral_inv_tmul (hB : B.Nondegenerate)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V) (a : IdeleGroup (𝓞 K) K) :
    ∑' v : V, f ((a : 𝔸[K]) ⊗ₜ v) =
      ((ideleNorm a : ℝ≥0) : ℝ)⁻¹ ^ finrank K V •
        ∑' v : V, VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) f ((a⁻¹ : IdeleGroup (𝓞 K) K) ⊗ₜ v) := by
  have h :=
    tsum_comp_linearEquiv_one_tmul_eq_tsum_fourierIntegral hB hf (LinearEquiv.smulOfUnit a)
  rw [LinearMap.pairingContragredient_smulOfUnit _ (B.bijective_flip_baseChange hB),
    LinearEquiv.det_eq_pow_of_forall_eq_smul _ a fun _ ↦ LinearEquiv.smulOfUnit_apply a _, map_pow,
    Units.val_pow_eq_pow_val, NNReal.coe_pow, ← inv_pow, finrank_baseChange] at h
  simpa only [LinearEquiv.smulOfUnit_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using h

end TauCeti.GlobalNumberFields
