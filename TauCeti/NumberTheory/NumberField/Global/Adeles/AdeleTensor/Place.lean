/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Place
import scripts.DocRoles

set_option doc.verso true

/-!
# The component of $`V_{\mathbb{A}}` at a finite place

Let $`K` be a number field with adele ring $`\mathbb{A}_K` and let $`V` be a $`K`-vector space. For
a finite place $`v` of $`K`, the projection $`\mathbb{A}_K \to K_v`, $`a \mapsto a_v`, is a
continuous $`K`-algebra homomorphism ({name}`NumberField.AdeleRing.proj`, in
{module}`TauCeti.NumberTheory.NumberField.Global.Adeles.Place`). Tensoring it with $`V` gives the
component map $`V_{\mathbb{A}} = \mathbb{A}_K \otimes_{K} V \to K_v \otimes_{K} V`, $`x \mapsto x_v`
({forward}`TauCeti.GlobalNumberFields.adeleTensorProj`). It is compatible with the
$`\mathbb{A}_K`-action, $`(a \cdot x)_v = a_v \cdot x_v`, and in the coordinates of a basis $`b` of
$`V` it takes the coordinates of $`x` in $`b_{\mathbb{A}}` to their $`v`-components.

## Main definitions and results

* {forward}`TauCeti.GlobalNumberFields.adeleTensorProj`: the component map
  $`V_{\mathbb{A}} \to K_v \otimes_{K} V`.
* {forward}`TauCeti.GlobalNumberFields.adeleTensorProj_smul`: compatibility with the
  $`\mathbb{A}_K`-action.
* {forward}`TauCeti.GlobalNumberFields.repr_baseChange_adeleTensorProj`,
  {forward}`TauCeti.GlobalNumberFields.adeleTensorProj_eq_equivFun_symm`: the component at $`v` in
  coordinates.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

variable {V : Type*} [AddCommGroup V] [Module K V]

variable (K V) in
/-- *The component at a finite place* of $`V_{\mathbb{A}} = \mathbb{A}_K \otimes_{K} V`: the
{lean}`K`-linear map $`V_{\mathbb{A}} \to K_v \otimes_{K} V`, $`x \mapsto x_v`, obtained by
tensoring the projection $`\mathbb{A}_K \to K_v` ({name}`NumberField.AdeleRing.proj`) with
{lean}`V`. -/
def adeleTensorProj (v : HeightOneSpectrum (𝓞 K)) : 𝔸[K] ⊗[K] V →ₗ[K] v.adicCompletion K ⊗[K] V :=
  (AdeleRing.proj K v).toAlgHom.toLinearMap.rTensor V

@[simp]
theorem adeleTensorProj_tmul (v : HeightOneSpectrum (𝓞 K)) (a : 𝔸[K]) (x : V) :
    adeleTensorProj K V v (a ⊗ₜ x) = a.2 v ⊗ₜ x := by
  simp [adeleTensorProj]

/-- *The component at {lean}`v` of an $`\mathbb{A}_K`-multiple*: $`(a \cdot x)_v = a_v \cdot x_v`
for $`a \in \mathbb{A}_K` and $`x \in V_{\mathbb{A}}`. -/
@[simp]
theorem adeleTensorProj_smul (v : HeightOneSpectrum (𝓞 K)) (a : 𝔸[K]) (x : 𝔸[K] ⊗[K] V) :
    adeleTensorProj K V v (a • x) = a.2 v • adeleTensorProj K V v x := by
  induction x using TensorProduct.inductionOn with
  | tmul b x => simp [TensorProduct.smul_tmul', ← AdeleRing.proj_apply]
  | add x y hx hy => simp [smul_add, hx, hy]

/-- *Coordinates of the component at {lean}`v`*: for a basis {lean}`b` of {lean}`V`, the coordinates
of $`x_v` in the basis $`b_v` of $`K_v \otimes_{K} V` are the {lean}`v`-components of the
coordinates of {lean}`x` in the basis $`b_{\mathbb{A}}` of $`V_{\mathbb{A}}`. -/
@[simp]
theorem repr_baseChange_adeleTensorProj {κ : Type*} (b : Basis κ K V)
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝔸[K] ⊗[K] V) (i : κ) :
    (b.baseChange (v.adicCompletion K)).repr (adeleTensorProj K V v x) i =
      ((b.baseChange 𝔸[K]).repr x i).2 v := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp [Basis.baseChange_repr_tmul, ← AdeleRing.proj_apply]
  | add x y hx hy => simp [hx, hy, ← AdeleRing.proj_apply]

/-- *The component at {lean}`v` in coordinates*: for a basis {lean}`b` of {lean}`V`, $`x_v` is the
point of $`K_v \otimes_{K} V` whose $`b_v`-coordinates are the {lean}`v`-components of the
$`b_{\mathbb{A}}`-coordinates of {lean}`x`. -/
theorem adeleTensorProj_eq_equivFun_symm {κ : Type*} [Finite κ] (b : Basis κ K V)
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝔸[K] ⊗[K] V) :
    adeleTensorProj K V v x =
      (b.baseChange (v.adicCompletion K)).equivFun.symm
        fun i ↦ ((b.baseChange 𝔸[K]).equivFun x i).2 v := by
  rw [LinearEquiv.eq_symm_apply]
  exact funext fun i ↦ repr_baseChange_adeleTensorProj b v x i

end TauCeti.GlobalNumberFields
