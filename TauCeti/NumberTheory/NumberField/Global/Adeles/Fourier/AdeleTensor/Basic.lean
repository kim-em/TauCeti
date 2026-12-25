/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Haar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual

import Mathlib.MeasureTheory.Integral.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fourier transform of coordinate products on an adelic vector space

Let $`K` be a number field with adele ring $`\mathbb{A}` and standard character $`\psi`
($`\operatorname{adeleAddChar}(K)`), let $`V` be a finite-dimensional $`K`-vector space with a
nondegenerate bilinear form $`B`, and let $`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V` with the
self-dual measure $`dx = \operatorname{adeleTensorSelfDualHaar}(K, V)` and the base-changed form
$`B_{\mathbb{A}}`. The Fourier transform for the pairing $`\psi (B_{\mathbb{A}} (\cdot, \cdot))` is
Mathlib's

$`\hat{f}(y) = \int \psi(-B_{\mathbb{A}}(x, y)) f(x) \, dx`, that is
{name}`VectorFourier.fourierIntegral` applied to $`\psi`, $`dx`, $`B_{\mathbb{A}}`, $`f` and $`y`.

This file computes the transform of a product of functions in the coordinates of a basis. For a
basis $`b` of $`V` and its $`B`-dual basis $`c`, given by {name}`LinearMap.BilinForm.dualBasis` of
$`B`, $`hB` and $`b`, $`B_{\mathbb{A}}(x, y) = \sum_i x_i y_i`, where $`x_i` are the coordinates of
$`x` in $`c` and $`y_i` those of $`y` in $`b`
({name}`LinearMap.BilinForm.baseChange_eq_sum_dualBasis`). The self-dual measure is the product of
the measures $`\operatorname{adeleSelfDualHaar}(K)` in the coordinates of $`c`
({name (full := TauCeti.GlobalNumberFields.measurePreserving_equivFunHomeomorph_baseChange)}`measurePreserving_equivFunHomeomorph_baseChange`),
so the transform of $`x \mapsto \prod_i g_i(x_i)` is
$`y \mapsto \prod_i \mathcal{F}_{sd}(g_i)(y_i)`, a product in the coordinates of $`b`
({forward (full := TauCeti.GlobalNumberFields.fourierIntegral_prod_baseChange_dualBasis)}`fourierIntegral_prod_baseChange_dualBasis`).

Fourier inversion on the Schwartz–Bruhat space $`S(V_{\mathbb{A}})`, which contains such products of
functions in $`S(\mathbb{A})`, is in
{module -checked}`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.fourierIntegral_prod_baseChange_dualBasis`: the transform of
  a product in the coordinates of $`\operatorname{dualBasis}(B, hB, b)` is the product of the
  self-dual transforms in the coordinates of $`b`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §4.1.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
-/

public section

noncomputable section

open Module MeasureTheory Measure NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {ι : Type*}

variable [FiniteDimensional K V] [TopologicalSpace (𝔸[K] ⊗[K] V)]
  [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)] [MeasurableSpace (𝔸[K] ⊗[K] V)]
  [BorelSpace (𝔸[K] ⊗[K] V)]

/-- *The transform of a product in coordinates*: for a basis {lean}`b` of {lean}`V` and its
{lean}`B`-dual basis $`c`, the transform for $`\psi (B_{\mathbb{A}} (\cdot, \cdot))` and the
self-dual measure of $`x \mapsto \prod_i g_i(x_i)`, with $`x_i` the coordinates of $`x` in the base
change ({name}`Module.Basis.baseChange`) of $`c` to $`\mathbb{A}` (with vectors $`1 \otimes c i`),
is $`y \mapsto \prod_i \mathcal{F}_{sd}(g_i)(y_i)`, with $`y_i` those of {lean}`y` in
{lean}`b.baseChange 𝔸[K]`. No integrability hypothesis is needed. -/
theorem fourierIntegral_prod_baseChange_dualBasis [Fintype ι] [DecidableEq ι]
    (hB : B.Nondegenerate) (b : Basis ι K V) (g : ι → 𝔸[K] → ℂ) (y : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        (fun x ↦ ∏ i, g i (((B.dualBasis hB b).baseChange 𝔸[K]).equivFun x i)) y =
      ∏ i, adeleSelfDualFourier K (g i) ((b.baseChange 𝔸[K]).equivFun y i) := by
  set c := B.dualBasis hB b
  have h := (measurePreserving_equivFunHomeomorph_baseChange c).integral_comp'
    fun t ↦ ∏ i, adeleAddChar K (-(t i * (b.baseChange 𝔸[K]).equivFun y i)) • g i (t i)
  rw [integral_fintype_prod_eq_prod
    (fun i s ↦ adeleAddChar K (-(s * (b.baseChange 𝔸[K]).equivFun y i)) • g i s)] at h
  simp only [adeleSelfDualFourier_apply, ← h, Homeomorph.toMeasurableEquiv_coe,
    TauCeti.ModuleTopology.equivFunHomeomorph_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [LinearMap.BilinForm.baseChange_eq_sum_dualBasis hB b, ← Finset.sum_neg_distrib,
    AddChar.map_sum_eq_prod, Circle.smul_def, smul_eq_mul, c]
  rw [Finset.prod_mul_distrib]
  exact congrArg (· * _) (map_prod Circle.coeHom _ _)

end TauCeti.GlobalNumberFields
