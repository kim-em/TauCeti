/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.Fredholm.Parametric
public import TauCeti.LinearAlgebra.Determinant.Dual
public import TauCeti.LinearAlgebra.Determinant.Exact
import TauCeti.LinearAlgebra.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant line of a Fredholm operator

A Fredholm operator $`T : E \to F` (a continuous $`\mathbb{k}`-linear map) has finite-dimensional
kernel and cokernel, so its determinant line
$`\det(\ker T) \otimes (\det(F / \operatorname{range} T))^*` ({name}`LinearMap.detLine`) is a line
over $`\mathbb{k}`. Orientations of moduli spaces in Morse and Floer theory are orientations of
these lines for the linearized operators.

Kernel and cokernel jump as the operator varies, so the determinant lines of a family are compared
through a *stabilization*. Adjoin finitely many directions $`D_2 : \Lambda \to F` (continuous and
$`\mathbb{k}`-linear), with $`\Lambda` finite-dimensional, so that
$`\operatorname{coprod}(D_1, D_2) : E \times \Lambda \to F`, $`(x, l) \mapsto D_1(x) + D_2(l)`, is
onto. The stabilized operator has no cokernel, and it stays onto, with kernel of the same dimension,
under small perturbations of $`D_1`. The exact sequence
$`0 \to \ker D_1 \to \ker(\operatorname{coprod}(D_1, D_2)) \to \Lambda \to F / \operatorname{range} D_1 \to 0`
of {module}`TauCeti.Analysis.Fredholm.Parametric` then identifies the determinant line of $`D_1`
with $`\det(\ker(\operatorname{coprod}(D_1, D_2))) \otimes (\det \Lambda)^*`
({forward}`ContinuousLinearMap.detLineCoprodEquiv`). This is the fibrewise comparison through which
the determinant lines of a continuous family of Fredholm operators form a line bundle.

Different stabilizations must give compatible identifications, since nearby operators may need
different ones. If $`\iota : \Lambda \to \Lambda'` is injective with $`D_2' \circ \iota = D_2`, the
stabilized kernels and the stabilizing spaces both grow by $`\Lambda' / \operatorname{range} \iota`,
and cancelling this common quotient gives an isomorphism
$`\det(\ker(\operatorname{coprod}(D_1, D_2'))) \otimes (\det \Lambda')^* \simeq \det(\ker(\operatorname{coprod}(D_1, D_2))) \otimes (\det \Lambda)^*`
({forward}`ContinuousLinearMap.detLineCoprodMapEquiv`) built from the stabilized operators alone.
Through the identifications with the determinant line of $`D_1` it is multiplication by
$`(-1)^{\dim(F / \operatorname{range} D_1) \cdot (\dim \Lambda' - \dim \Lambda)}`
({forward}`ContinuousLinearMap.detLineCoprodEquiv_detLineCoprodMapEquiv`). The map $`\iota` covers
enlarging a stabilizer, including a stabilizer $`\Lambda` to $`\Lambda \times \Lambda''`, and
changing it by an isomorphism, so any two stabilizations are compared through their product.

The sign depends on the dimension of the cokernel of $`D_1`, which jumps along a family of
operators. Multiplying the identification by
$`(-1)^{\dim(F / \operatorname{range} D_1) \cdot \dim \Lambda}` removes it: the normalized
identifications ({forward}`ContinuousLinearMap.detLineStabilizationEquiv`) are compatible with every
change of stabilizer on the nose. Consequently the changes of stabilizer satisfy the identity and
cocycle laws ({forward}`ContinuousLinearMap.detLineCoprodMapEquiv_id`,
{forward}`ContinuousLinearMap.detLineCoprodMapEquiv_comp`), which the transition functions of the
determinant line bundle require.

The normalized identifications are natural: a commuting square $`\Psi`, $`e_2` between stabilized
operators $`\operatorname{coprod}(D_1, D_2)` and $`\operatorname{coprod}(D_1', D_2')`, which is
$`e_1` on $`E \times 0` and induces $`e_\Lambda` on the stabilizing spaces, intertwines them with
the transport {name}`LinearMap.detLineCongr` of determinant lines along the square formed by $`e_1`
and $`e_2` ({forward}`ContinuousLinearMap.detLineStabilizationEquiv_congr`). More generally they are
natural with respect to isomorphisms of the exact sequences of stabilization which need not come
from the operators themselves
({forward}`ContinuousLinearMap.detLineStabilizationEquiv_congrKerCoker`).

For a Fredholm operator $`T` between Hilbert spaces the kernel of the adjoint $`T^\dagger` is the
orthogonal complement of the range of $`T`, and the cokernel of $`T^\dagger` is a copy of the kernel
of $`T`. So the determinant line of $`T^\dagger` is the dual of that of $`T`
({forward}`ContinuousLinearMap.detLineAdjointEquivDual`), so over $`\mathbb{R}` an orientation of
either line orients the other. On exterior products of kernel vectors the pairing reads each kernel
vector in the other operator's cokernel through its class
({forward}`ContinuousLinearMap.detLineAdjointEquivDual_ιMulti_tmul_ιMulti_tmul`).

## Main results

* {forward}`ContinuousLinearMap.detLineCoprodEquiv`: for a surjective stabilization
  $`\operatorname{coprod}(D_1, D_2)` by a finite-dimensional space $`\Lambda`, the isomorphism
  $`\det(\ker(\operatorname{coprod}(D_1, D_2))) \otimes (\det \Lambda)^* \simeq \det(\ker D_1) \otimes (\det(F / \operatorname{range} D_1))^*`.
* {forward}`ContinuousLinearMap.detLineCoprodEquiv_tmul`: its value on exterior products.
* {forward}`ContinuousLinearMap.detLineCoprodMapEquiv`: the change-of-stabilizer isomorphism for an
  injective map $`\iota : \Lambda \to \Lambda'` of stabilizers.
* {forward}`ContinuousLinearMap.detLineCoprodEquiv_detLineCoprodMapEquiv`: through
  {forward}`ContinuousLinearMap.detLineCoprodEquiv`, the change of stabilizer is a sign.
* {forward}`ContinuousLinearMap.detLineCoprodMapEquiv_detLineShortExactEquiv_tmul`: the value of the
  change of stabilizer on the image of a tensor under the short exact sequence of kernels.
* {forward}`ContinuousLinearMap.detLineStabilizationEquiv`: the sign-normalized stabilization
  isomorphism.
* {forward}`ContinuousLinearMap.detLineStabilizationEquiv_detLineCoprodMapEquiv`: the normalized
  identifications are compatible with every change of stabilizer.
* {forward}`ContinuousLinearMap.detLineCoprodMapEquiv_id`,
  {forward}`ContinuousLinearMap.detLineCoprodMapEquiv_comp`: the identity and cocycle laws for
  changes of stabilizer.
* {forward}`ContinuousLinearMap.detLineStabilizationEquiv_congr`: the normalized identifications are
  natural with respect to commuting squares of stabilized operators.
* {forward}`ContinuousLinearMap.detLineStabilizationEquiv_congrKerCoker`: the normalized
  identifications are natural with respect to isomorphisms of the exact sequences of stabilization.
* {forward}`ContinuousLinearMap.detLineAdjointEquivDual`: the determinant line of the adjoint of a
  Fredholm operator between Hilbert spaces is the dual of its determinant line, with value
  {forward}`ContinuousLinearMap.detLineAdjointEquivDual_ιMulti_tmul_ιMulti_tmul`.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, Math. Scand. 118 (2016), 203–268, arXiv:1304.6368 (sign-normalized
  stabilization isomorphisms).
-/

public section

open Module TensorProduct

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

section Stabilization

variable {𝕜 E Λ F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace F] [ContinuousAdd F] {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F}
  [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 Λ]

variable (D₁ D₂) in
/-- *The determinant line of a stabilized operator.* If adjoining the finite-dimensional directions
{lean}`D₂ : Λ →L[𝕜] F` makes {lean}`D₁.coprod D₂ : E × Λ →L[𝕜] F` surjective and {lean}`D₁` has
finite-dimensional kernel, the exact sequence
$`0 \to \ker D_1 \to \ker(\operatorname{coprod}(D_1, D_2)) \to \Lambda \to F / \operatorname{range} D_1 \to 0`
identifies $`\det(\ker(\operatorname{coprod}(D_1, D_2))) \otimes (\det \Lambda)^*` with the
determinant line $`\det(\ker D_1) \otimes (\det(F / \operatorname{range} D_1))^*` of {lean}`D₁`.
This is {name}`TauCeti.detLineFourTermEquiv` for that sequence; its value is
{forward}`ContinuousLinearMap.detLineCoprodEquiv_tmul`. -/
noncomputable def detLineCoprodEquiv (h : Function.Surjective (D₁.coprod D₂)) :
    TauCeti.detLine 𝕜 (D₁.coprod D₂).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ) ≃ₗ[𝕜]
      (D₁ : E →ₗ[𝕜] F).detLine :=
  TauCeti.detLineFourTermEquiv (kerCoprodHom_injective D₁ D₂)
    (exact_kerCoprodHom_parameterProj D₁ D₂) (exact_parameterProj_parameterToCoker D₁ D₂)
    ((parameterToCoker_surjective_iff_coprod_surjective D₁ D₂).2 h)

/-- {name}`ContinuousLinearMap.detLineCoprodEquiv` is the four-term isomorphism
{name}`TauCeti.detLineFourTermEquiv` of the exact sequence
$`0 \to \ker D_1 \to \ker(\operatorname{coprod}(D_1, D_2)) \to \Lambda \to F / \operatorname{range} D_1 \to 0`.
-/
theorem detLineCoprodEquiv_def (h : Function.Surjective (D₁.coprod D₂)) :
    detLineCoprodEquiv D₁ D₂ h = TauCeti.detLineFourTermEquiv (kerCoprodHom_injective D₁ D₂)
      (exact_kerCoprodHom_parameterProj D₁ D₂) (exact_parameterProj_parameterToCoker D₁ D₂)
      ((parameterToCoker_surjective_iff_coprod_surjective D₁ D₂).2 h) :=
  (rfl)

/-- *The value of {name}`ContinuousLinearMap.detLineCoprodEquiv` on exterior products.* Let
{lean}`u` be a family of $`\dim(\ker D_1)` vectors of $`\ker D_1`, let {lean}`v` be a family of
$`\dim(\operatorname{range} p)` vectors of the kernel of {lean}`D₁.coprod D₂`, where $`p` is the
parameter projection {name}`ContinuousLinearMap.parameterProj`, and let {lean}`z` be a family of
$`\dim(F / \operatorname{range} D_1)` parameters. Let {lean}`β` be the exterior product of the
vectors $`(u(i), 0)` followed by {lean}`v`, and {lean}`γ` the exterior product of the parameter
components $`p \circ v` followed by {lean}`z`. Then $`\beta \otimes \varphi` goes to
$`\alpha \otimes \psi`, with $`\alpha` the exterior product of {lean}`u` and $`\psi` the functional
taking the value {lean}`φ γ` at the exterior product of the classes of $`D_2 \circ z` in the
cokernel. -/
theorem detLineCoprodEquiv_tmul (h : Function.Surjective (D₁.coprod D₂))
    (u : Fin (finrank 𝕜 D₁.ker) → D₁.ker)
    (v : Fin (finrank 𝕜 (parameterProj D₁ D₂).range) → (D₁.coprod D₂).ker)
    (z : Fin (finrank 𝕜 (F ⧸ D₁.range)) → Λ) {β : TauCeti.detLine 𝕜 (D₁.coprod D₂).ker}
    (hβ : (β : ExteriorAlgebra 𝕜 (D₁.coprod D₂).ker) =
      ExteriorAlgebra.ιMulti 𝕜 _ (Fin.append (kerCoprodHom D₁ D₂ ∘ u) v))
    {γ : TauCeti.detLine 𝕜 Λ} (hγ : (γ : ExteriorAlgebra 𝕜 Λ) =
      ExteriorAlgebra.ιMulti 𝕜 _ (Fin.append (parameterProj D₁ D₂ ∘ v) z))
    (φ : Dual 𝕜 (TauCeti.detLine 𝕜 Λ)) :
    TensorProduct.rid 𝕜 _
        ((Dual.eval 𝕜 _ (exteriorPower.ιMulti 𝕜 _ (parameterToCoker D₁ D₂ ∘ z))).lTensor _
          (detLineCoprodEquiv D₁ D₂ h (β ⊗ₜ φ))) =
      φ γ • exteriorPower.ιMulti 𝕜 _ u :=
  TauCeti.detLineFourTermEquiv_tmul _ _ _ _ u v z hβ hγ φ

end Stabilization

section ChangeOfStabilizer

/-! ### Changing the stabilizer -/

variable {𝕜 E Λ Λ' F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [AddCommGroup Λ'] [Module 𝕜 Λ']
  [TopologicalSpace Λ'] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
  {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F} {D₂' : Λ' →L[𝕜] F} {ι : Λ →ₗ[𝕜] Λ'}
  [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 Λ] [FiniteDimensional 𝕜 Λ']

variable (D₁) in
/-- *Changing the stabilizer.* Let $`\iota : \Lambda \to \Lambda'` be an injective linear map with
$`D_2' \circ \iota = D_2`, and let {lean}`D₁.coprod D₂` be onto. Then the kernel of
{lean}`D₁.coprod D₂'` contains that of {lean}`D₁.coprod D₂` through $`(x, l) \mapsto (x, \iota l)`
({name}`ContinuousLinearMap.kerCoprodMap`), both {lean}`Λ'` and that kernel have quotient
$`\Lambda' / \operatorname{range} \iota`, and cancelling this common quotient
({name}`TauCeti.detLineShortExactCancelEquiv`) gives the isomorphism
$`\det(\ker(\operatorname{coprod}(D_1, D_2'))) \otimes (\det \Lambda')^* \simeq \det(\ker(\operatorname{coprod}(D_1, D_2))) \otimes (\det \Lambda)^*`.
It is built from the two stabilized operators and {lean}`ι` alone, without reference to $`\ker D_1`
or {lean}`F ⧸ D₁.range`. Through {name}`ContinuousLinearMap.detLineCoprodEquiv` it is the identity
of the determinant line of {lean}`D₁` up to sign
({forward}`ContinuousLinearMap.detLineCoprodEquiv_detLineCoprodMapEquiv`). -/
noncomputable def detLineCoprodMapEquiv (hι : ∀ l, D₂' (ι l) = D₂ l)
    (hι' : Function.Injective ι) (h : Function.Surjective (D₁.coprod D₂)) :
    TauCeti.detLine 𝕜 (D₁.coprod D₂').ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ') ≃ₗ[𝕜]
      TauCeti.detLine 𝕜 (D₁.coprod D₂).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ) :=
  have := finiteDimensional_ker_coprod D₁ D₂
  TauCeti.detLineShortExactCancelEquiv (kerCoprodMap_injective hι hι') (exact_kerCoprodMap hι)
    (surjective_mkQ_comp_parameterProj hι h) hι' (LinearMap.exact_map_mkQ_range ι)
    (Submodule.mkQ_surjective _)

/-- {name}`ContinuousLinearMap.detLineCoprodMapEquiv` is the cancellation
({name}`TauCeti.detLineShortExactCancelEquiv`) of the common quotient
$`\Lambda' / \operatorname{range} \iota` of the short exact sequences
$`0 \to \ker(\operatorname{coprod}(D_1, D_2)) \to \ker(\operatorname{coprod}(D_1, D_2')) \to \Lambda' / \operatorname{range} \iota \to 0`
and $`0 \to \Lambda \to \Lambda' \to \Lambda' / \operatorname{range} \iota \to 0`. -/
theorem detLineCoprodMapEquiv_def (hι : ∀ l, D₂' (ι l) = D₂ l) (hι' : Function.Injective ι)
    (h : Function.Surjective (D₁.coprod D₂)) [FiniteDimensional 𝕜 (D₁.coprod D₂).ker] :
    detLineCoprodMapEquiv D₁ hι hι' h =
      TauCeti.detLineShortExactCancelEquiv (kerCoprodMap_injective hι hι') (exact_kerCoprodMap hι)
        (surjective_mkQ_comp_parameterProj hι h) hι' (LinearMap.exact_map_mkQ_range ι)
        (Submodule.mkQ_surjective _) :=
  (rfl)

/-- *The value of {name}`ContinuousLinearMap.detLineCoprodMapEquiv`.* It sends the image of
$`a \otimes w` under the short exact sequence
$`0 \to \ker(\operatorname{coprod}(D_1, D_2)) \to \ker(\operatorname{coprod}(D_1, D_2')) \to \Lambda' / \operatorname{range} \iota \to 0`,
tensored with {lean}`φ`, to $`a \otimes \psi`, where $`\psi` takes the value of {lean}`φ` on the
image of $`a' \otimes w` under
$`0 \to \Lambda \to \Lambda' \to \Lambda' / \operatorname{range} \iota \to 0` at every
$`a' \in \det \Lambda`. -/
theorem detLineCoprodMapEquiv_detLineShortExactEquiv_tmul (hι : ∀ l, D₂' (ι l) = D₂ l)
    (hι' : Function.Injective ι) (h : Function.Surjective (D₁.coprod D₂))
    [FiniteDimensional 𝕜 (D₁.coprod D₂).ker] (a : TauCeti.detLine 𝕜 (D₁.coprod D₂).ker)
    (w : TauCeti.detLine 𝕜 (Λ' ⧸ LinearMap.range ι)) (φ : Dual 𝕜 (TauCeti.detLine 𝕜 Λ')) :
    detLineCoprodMapEquiv D₁ hι hι' h
        (TauCeti.detLineShortExactEquiv (kerCoprodMap_injective hι hι') (exact_kerCoprodMap hι)
          (surjective_mkQ_comp_parameterProj hι h) (a ⊗ₜ w) ⊗ₜ φ) =
      a ⊗ₜ (φ ∘ₗ (TauCeti.detLineShortExactEquiv hι' (LinearMap.exact_map_mkQ_range ι)
        (Submodule.mkQ_surjective _)).toLinearMap ∘ₗ (TensorProduct.mk 𝕜 _ _).flip w) :=
  TauCeti.detLineShortExactCancelEquiv_tmul _ _ _ _ _ _ a w φ

/-- *Independence of the stabilizer.* Under {name}`ContinuousLinearMap.detLineCoprodEquiv`, the
change-of-stabilizer isomorphism {name}`ContinuousLinearMap.detLineCoprodMapEquiv` for an injective
$`\iota : \Lambda \to \Lambda'` with $`D_2' \circ \iota = D_2` becomes multiplication by
$`(-1)^{\dim(F / \operatorname{range} D_1) \cdot (\dim \Lambda' - \dim \Lambda)}` on the determinant
line of {lean}`D₁`. This is {name}`TauCeti.detLineFourTermEquiv_detLineShortExactCancelEquiv` for
the two exact sequences
$`0 \to \ker D_1 \to \ker(\operatorname{coprod}(D_1, D_2)) \to \Lambda \to F / \operatorname{range} D_1 \to 0`
and
$`0 \to \ker D_1 \to \ker(\operatorname{coprod}(D_1, D_2')) \to \Lambda' \to F / \operatorname{range} D_1 \to 0`.
-/
theorem detLineCoprodEquiv_detLineCoprodMapEquiv (hι : ∀ l, D₂' (ι l) = D₂ l)
    (hι' : Function.Injective ι) (h : Function.Surjective (D₁.coprod D₂))
    (x : TauCeti.detLine 𝕜 (D₁.coprod D₂').ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ')) :
    detLineCoprodEquiv D₁ D₂ h (detLineCoprodMapEquiv D₁ hι hι' h x) =
      (-1 : 𝕜) ^ (finrank 𝕜 (F ⧸ D₁.range) * (finrank 𝕜 Λ' - finrank 𝕜 Λ)) •
        detLineCoprodEquiv D₁ D₂' (surjective_coprod_of_comp hι h) x := by
  have := finiteDimensional_ker_coprod D₁ D₂
  have hm : finrank 𝕜 Λ' - finrank 𝕜 Λ = finrank 𝕜 (Λ' ⧸ LinearMap.range ι) := by
    have := (LinearMap.exact_map_mkQ_range ι).finrank_eq_add hι' (Submodule.mkQ_surjective _)
    omega
  rw [hm]
  -- Both `detLineCoprodEquiv`s are `TauCeti.detLineFourTermEquiv`s of parametric exact sequences,
  -- whose exactness data the eight placeholders recover by unfolding.
  refine TauCeti.detLineFourTermEquiv_detLineShortExactCancelEquiv _ _ _ _ _ _ _ _
    (kerCoprodMap_injective hι hι') (exact_kerCoprodMap hι)
    (surjective_mkQ_comp_parameterProj hι h) hι' (LinearMap.exact_map_mkQ_range ι)
    (Submodule.mkQ_surjective _) ?_ ?_ ?_ x
  · exact LinearMap.ext fun x ↦ Subtype.ext (by simp [coe_kerCoprodMap])
  · exact LinearMap.ext fun v ↦ by simp [coe_kerCoprodMap]
  · exact LinearMap.ext fun l ↦ by simp [hι]

end ChangeOfStabilizer

section Normalized

/-! ### The sign-normalized stabilization isomorphism -/

variable {𝕜 E Λ Λ' Λ'' F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [AddCommGroup Λ'] [Module 𝕜 Λ']
  [TopologicalSpace Λ'] [AddCommGroup Λ''] [Module 𝕜 Λ''] [TopologicalSpace Λ'']
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
  {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F} {D₂' : Λ' →L[𝕜] F} {D₂'' : Λ'' →L[𝕜] F}
  {ι : Λ →ₗ[𝕜] Λ'} {κ : Λ' →ₗ[𝕜] Λ''}
  [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 Λ] [FiniteDimensional 𝕜 Λ']
  [FiniteDimensional 𝕜 Λ'']

variable (D₁ D₂) in
/-- *The normalized stabilization isomorphism.* The isomorphism
{name}`ContinuousLinearMap.detLineCoprodEquiv` of
$`\det(\ker(\operatorname{coprod}(D_1, D_2))) \otimes (\det \Lambda)^*` with the determinant line of
{lean}`D₁`, multiplied by the Koszul sign
$`(-1)^{\dim(F / \operatorname{range} D_1) \cdot \dim \Lambda}`.

With this sign the change of stabilizer {name}`ContinuousLinearMap.detLineCoprodMapEquiv` is
compatible with the identifications on the nose
({forward}`ContinuousLinearMap.detLineStabilizationEquiv_detLineCoprodMapEquiv`), rather than up to
the sign $`(-1)^{\dim(F / \operatorname{range} D_1) \cdot (\dim \Lambda' - \dim \Lambda)}`, which
depends on the dimension of the cokernel of {lean}`D₁` and so jumps along a family of operators. The
changes of stabilizer therefore satisfy the identity and cocycle laws
({forward}`ContinuousLinearMap.detLineCoprodMapEquiv_id`,
{forward}`ContinuousLinearMap.detLineCoprodMapEquiv_comp`). This normalization follows A. Zinger,
*The determinant line bundle for Fredholm operators: construction, properties, and classification*,
arXiv:1304.6368. -/
noncomputable def detLineStabilizationEquiv (h : Function.Surjective (D₁.coprod D₂)) :
    TauCeti.detLine 𝕜 (D₁.coprod D₂).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ) ≃ₗ[𝕜]
      (D₁ : E →ₗ[𝕜] F).detLine :=
  (detLineCoprodEquiv D₁ D₂ h).trans
    (LinearEquiv.smulOfUnit ((-1) ^ (finrank 𝕜 (F ⧸ D₁.range) * finrank 𝕜 Λ)))

/-- The normalized stabilization isomorphism is {name}`ContinuousLinearMap.detLineCoprodEquiv` times
the sign $`(-1)^{\dim(F / \operatorname{range} D_1) \cdot \dim \Lambda}`. -/
theorem detLineStabilizationEquiv_apply (h : Function.Surjective (D₁.coprod D₂))
    (x : TauCeti.detLine 𝕜 (D₁.coprod D₂).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ)) :
    detLineStabilizationEquiv D₁ D₂ h x =
      (-1 : 𝕜) ^ (finrank 𝕜 (F ⧸ D₁.range) * finrank 𝕜 Λ) • detLineCoprodEquiv D₁ D₂ h x := by
  simp [detLineStabilizationEquiv, LinearEquiv.smulOfUnit, Units.smul_def]

/-- *Stabilizer independence, normalized.* Through the normalized stabilization isomorphisms
{name}`ContinuousLinearMap.detLineStabilizationEquiv`, the change-of-stabilizer isomorphism
{name}`ContinuousLinearMap.detLineCoprodMapEquiv` for an injective $`\iota : \Lambda \to \Lambda'`
with $`D_2' \circ \iota = D_2` is the identity of the determinant line of {lean}`D₁`. -/
theorem detLineStabilizationEquiv_detLineCoprodMapEquiv (hι : ∀ l, D₂' (ι l) = D₂ l)
    (hι' : Function.Injective ι) (h : Function.Surjective (D₁.coprod D₂))
    (x : TauCeti.detLine 𝕜 (D₁.coprod D₂').ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ')) :
    detLineStabilizationEquiv D₁ D₂ h (detLineCoprodMapEquiv D₁ hι hι' h x) =
      detLineStabilizationEquiv D₁ D₂' (surjective_coprod_of_comp hι h) x := by
  rw [detLineStabilizationEquiv_apply, detLineStabilizationEquiv_apply,
    detLineCoprodEquiv_detLineCoprodMapEquiv, smul_smul, ← pow_add, ← mul_add,
    Nat.add_sub_cancel' (LinearMap.finrank_le_finrank_of_injective hι')]

/-- The change-of-stabilizer isomorphism is the normalized stabilization isomorphism of the
larger stabilizer followed by the inverse of that of the smaller one. -/
theorem detLineCoprodMapEquiv_eq_trans_symm (hι : ∀ l, D₂' (ι l) = D₂ l)
    (hι' : Function.Injective ι) (h : Function.Surjective (D₁.coprod D₂)) :
    detLineCoprodMapEquiv D₁ hι hι' h =
      (detLineStabilizationEquiv D₁ D₂' (surjective_coprod_of_comp hι h)).trans
        (detLineStabilizationEquiv D₁ D₂ h).symm :=
  LinearEquiv.ext fun x ↦
    (LinearEquiv.eq_symm_apply _).2 (detLineStabilizationEquiv_detLineCoprodMapEquiv hι hι' h x)

/-- *The identity law.* Changing a stabilizer along the identity is the identity. -/
@[simp]
theorem detLineCoprodMapEquiv_id (h : Function.Surjective (D₁.coprod D₂)) :
    detLineCoprodMapEquiv D₁ (D₂' := D₂) (ι := LinearMap.id) (fun _ ↦ rfl)
      Function.injective_id h = LinearEquiv.refl 𝕜 _ := by
  rw [detLineCoprodMapEquiv_eq_trans_symm]
  exact LinearEquiv.self_trans_symm _

/-- *The cocycle law.* For injective maps $`\iota : \Lambda \to \Lambda'` and
$`\kappa : \Lambda' \to \Lambda''` of stabilizers with $`D_2' \circ \iota = D_2` and
$`D_2'' \circ \kappa = D_2'`, changing the stabilizer along $`\kappa \circ \iota` is changing it
along {lean}`κ` and then along {lean}`ι`. -/
theorem detLineCoprodMapEquiv_comp (hι : ∀ l, D₂' (ι l) = D₂ l) (hκ : ∀ l, D₂'' (κ l) = D₂' l)
    (hι' : Function.Injective ι) (hκ' : Function.Injective κ)
    (h : Function.Surjective (D₁.coprod D₂)) :
    detLineCoprodMapEquiv D₁ (ι := κ ∘ₗ ι) (fun l ↦ (hκ (ι l)).trans (hι l)) (hκ'.comp hι') h =
      (detLineCoprodMapEquiv D₁ hκ hκ' (surjective_coprod_of_comp hι h)).trans
        (detLineCoprodMapEquiv D₁ hι hι' h) := by
  ext x
  simp [detLineCoprodMapEquiv_eq_trans_symm]

end Normalized

section Congr

variable {𝕜 E Λ F E' Λ' F' : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace F] [ContinuousAdd F]
  [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E']
  [AddCommGroup Λ'] [Module 𝕜 Λ'] [TopologicalSpace Λ'] [AddCommGroup F'] [Module 𝕜 F']
  [TopologicalSpace F'] [ContinuousAdd F']
  {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F} {D₁' : E' →L[𝕜] F'} {D₂' : Λ' →L[𝕜] F'}
  {e₁ : E ≃ₗ[𝕜] E'} {e₂ : F ≃ₗ[𝕜] F'} {eΛ : Λ ≃ₗ[𝕜] Λ'} {Ψ : (E × Λ) ≃ₗ[𝕜] (E' × Λ')}

/-- A commuting square of stabilized operators which is {lean}`e₁` on $`E \times 0` restricts to a
commuting square of the original operators. -/
theorem comp_eq_of_coprod_comp_eq
    (hΨ : (D₁'.coprod D₂' : E' × Λ' →ₗ[𝕜] F') ∘ₗ Ψ.toLinearMap =
      e₂.toLinearMap ∘ₗ (D₁.coprod D₂ : E × Λ →ₗ[𝕜] F))
    (hΨ₁ : ∀ x, Ψ (x, 0) = (e₁ x, 0)) :
    (D₁' : E' →ₗ[𝕜] F') ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ (D₁ : E →ₗ[𝕜] F) := by
  refine LinearMap.ext fun x ↦ ?_
  simpa [hΨ₁] using LinearMap.congr_fun hΨ (x, 0)

/-- In a commuting square of stabilized operators, the target stabilization is onto when the
source stabilization is. -/
theorem surjective_coprod_of_coprod_comp_eq
    (hΨ : (D₁'.coprod D₂' : E' × Λ' →ₗ[𝕜] F') ∘ₗ Ψ.toLinearMap =
      e₂.toLinearMap ∘ₗ (D₁.coprod D₂ : E × Λ →ₗ[𝕜] F))
    (h : Function.Surjective (D₁.coprod D₂)) : Function.Surjective (D₁'.coprod D₂') := by
  intro y
  obtain ⟨x, hx⟩ := h (e₂.symm y)
  refine ⟨Ψ x, ?_⟩
  have := LinearMap.congr_fun hΨ x
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, coe_coe] at this
  rw [this, hx, LinearEquiv.apply_symm_apply]

/-- In a commuting square of stabilized operators with parameter component {lean}`eΛ`, the
isomorphism of cokernels induced by {lean}`e₂` sends the class of {lean}`D₂ l` to that of
{lean}`D₂' (eΛ l)`: the two differ by {lean}`D₁' (Ψ (0, l)).1`. -/
theorem quotientEquiv_mkQ_of_coprod_comp_eq
    (hΨ : (D₁'.coprod D₂' : E' × Λ' →ₗ[𝕜] F') ∘ₗ Ψ.toLinearMap =
      e₂.toLinearMap ∘ₗ (D₁.coprod D₂ : E × Λ →ₗ[𝕜] F))
    (hΨ₂ : ∀ y, (Ψ y).2 = eΛ y.2)
    (hr : (D₁ : E →ₗ[𝕜] F).range.map (e₂ : F →ₗ[𝕜] F') = (D₁' : E' →ₗ[𝕜] F').range) (l : Λ) :
    Submodule.Quotient.equiv _ _ e₂ hr ((D₁ : E →ₗ[𝕜] F).range.mkQ (D₂ l)) =
      (D₁' : E' →ₗ[𝕜] F').range.mkQ (D₂' (eΛ l)) := by
  have hl := LinearMap.congr_fun hΨ (0, l)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, coe_coe,
    coprod_apply, map_zero, zero_add, hΨ₂] at hl
  rw [Submodule.Quotient.equiv_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap, ← hl, Submodule.Quotient.eq]
  exact ⟨(Ψ (0, l)).1, by simp⟩

variable [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 Λ] [FiniteDimensional 𝕜 D₁'.ker]
  [FiniteDimensional 𝕜 Λ']

/-- *Naturality of the normalized stabilization isomorphism along exact sequences.* Let {lean}`eK`,
{lean}`eS`, {lean}`eΛ` and {lean}`eC` be isomorphisms of the kernels, of the stabilized kernels, of
the stabilizing spaces and of the cokernels of {lean}`D₁` and {lean}`D₁'`, commuting with the maps
of the exact sequences
$`0 \to \ker D_1 \to \ker(\operatorname{coprod}(D_1, D_2)) \to \Lambda \to F / \operatorname{range} D_1 \to 0`.
Then the normalized stabilization isomorphisms intertwine the isomorphism induced by {lean}`eS` and
{lean}`eΛ` with the isomorphism {lean}`LinearMap.detLineCongrKerCoker eK eC` of determinant lines.
Unlike {forward}`ContinuousLinearMap.detLineStabilizationEquiv_congr`, the isomorphisms need not
come from a commuting square of the operators themselves: {lean}`D₁` may act between
infinite-dimensional spaces and {lean}`D₁'` be an endomorphism of a finite-dimensional space with
the same kernel and cokernel. -/
theorem detLineStabilizationEquiv_congrKerCoker (eK : D₁.ker ≃ₗ[𝕜] D₁'.ker)
    (eS : (D₁.coprod D₂).ker ≃ₗ[𝕜] (D₁'.coprod D₂').ker)
    (eC : (F ⧸ D₁.range) ≃ₗ[𝕜] (F' ⧸ D₁'.range))
    (hK : ∀ u, eS (kerCoprodHom D₁ D₂ u) = kerCoprodHom D₁' D₂' (eK u))
    (hS : ∀ y, parameterProj D₁' D₂' (eS y) = eΛ (parameterProj D₁ D₂ y))
    (hC : ∀ l, parameterToCoker D₁' D₂' (eΛ l) = eC (parameterToCoker D₁ D₂ l))
    (h : Function.Surjective (D₁.coprod D₂)) (h' : Function.Surjective (D₁'.coprod D₂'))
    (t : TauCeti.detLine 𝕜 (D₁.coprod D₂).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ)) :
    detLineStabilizationEquiv D₁' D₂' h'
        (TensorProduct.congr eS.detLineCongr eΛ.detLineCongr.symm.dualMap t) =
      LinearMap.detLineCongrKerCoker eK eC (detLineStabilizationEquiv D₁ D₂ h t) := by
  have hsign : (-1 : 𝕜) ^ (finrank 𝕜 (F' ⧸ D₁'.range) * finrank 𝕜 Λ') =
      (-1) ^ (finrank 𝕜 (F ⧸ D₁.range) * finrank 𝕜 Λ) := by
    rw [eC.finrank_eq, eΛ.finrank_eq]
  rw [detLineStabilizationEquiv_apply, detLineStabilizationEquiv_apply, map_smul, hsign]
  congr 1
  rw [detLineCoprodEquiv_def, detLineCoprodEquiv_def, LinearMap.detLineCongrKerCoker_def]
  exact TauCeti.detLineFourTermEquiv_congr (kerCoprodHom_injective D₁ D₂)
    (exact_kerCoprodHom_parameterProj D₁ D₂) (exact_parameterProj_parameterToCoker D₁ D₂)
    ((parameterToCoker_surjective_iff_coprod_surjective D₁ D₂).2 h)
    (kerCoprodHom_injective D₁' D₂') (exact_kerCoprodHom_parameterProj D₁' D₂')
    (exact_parameterProj_parameterToCoker D₁' D₂')
    ((parameterToCoker_surjective_iff_coprod_surjective D₁' D₂').2 h') eK eS eΛ eC
    (LinearMap.ext fun u ↦ (hK u).symm) (LinearMap.ext hS) (LinearMap.ext hC) t

/-- *Naturality of the normalized stabilization isomorphism.* Let
$`\Psi : E \times \Lambda \simeq E' \times \Lambda'` and $`e_2 : F \simeq F'` form a commuting
square of the stabilized operators {lean}`D₁.coprod D₂` and {lean}`D₁'.coprod D₂'`, with
$`\Psi (x, 0) = (e_1 x, 0)` and with parameter component {lean}`eΛ`. Then the normalized
stabilization isomorphisms intertwine the isomorphism induced by the restriction of {lean}`Ψ` to the
stabilized kernels and by {lean}`eΛ` with the transport {name}`LinearMap.detLineCongr` of the
determinant lines along the square formed by {lean}`e₁` and {lean}`e₂`. -/
theorem detLineStabilizationEquiv_congr
    (hΨ : (D₁'.coprod D₂' : E' × Λ' →ₗ[𝕜] F') ∘ₗ Ψ.toLinearMap =
      e₂.toLinearMap ∘ₗ (D₁.coprod D₂ : E × Λ →ₗ[𝕜] F))
    (hΨ₁ : ∀ x, Ψ (x, 0) = (e₁ x, 0)) (hΨ₂ : ∀ y, (Ψ y).2 = eΛ y.2)
    (h : Function.Surjective (D₁.coprod D₂))
    (t : TauCeti.detLine 𝕜 (D₁.coprod D₂).ker ⊗[𝕜] Dual 𝕜 (TauCeti.detLine 𝕜 Λ)) :
    detLineStabilizationEquiv D₁' D₂' (surjective_coprod_of_coprod_comp_eq hΨ h)
        (TensorProduct.congr (Ψ.ofSubmodules _ _
          ((D₁.coprod D₂ : E × Λ →ₗ[𝕜] F).map_ker_eq_ker_of_comp_eq Ψ.surjective e₂.injective
            hΨ)).detLineCongr eΛ.detLineCongr.symm.dualMap t) =
      (D₁ : E →ₗ[𝕜] F).detLineCongr e₁ e₂ (comp_eq_of_coprod_comp_eq hΨ hΨ₁)
        (detLineStabilizationEquiv D₁ D₂ h t) := by
  rw [LinearMap.detLineCongr_eq_detLineCongrKerCoker]
  refine detLineStabilizationEquiv_congrKerCoker _ _ _ (fun x ↦ Subtype.ext (by simp [hΨ₁]))
    (fun y ↦ by simp [hΨ₂])
    (fun l ↦ by
      rw [parameterToCoker_apply, parameterToCoker_apply]
      exact (quotientEquiv_mkQ_of_coprod_comp_eq hΨ hΨ₂ _ l).symm) h _ t

end Congr

section Adjoint

/-! ### The adjoint operator -/

open scoped InnerProduct

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {T : E →L[𝕜] F}

/-- *The determinant line of the adjoint.* For a Fredholm operator {lean}`T` between Hilbert spaces,
the kernel of the adjoint {lean}`T†` is the orthogonal complement of the range of {lean}`T`, a copy
of the cokernel of {lean}`T` ({name}`ContinuousLinearMap.cokerEquivKerAdjoint`), and the cokernel of
{lean}`T†` is a copy of the kernel of {lean}`T` ({name}`ContinuousLinearMap.cokerAdjointEquivKer`).
The determinant line of {lean}`T†` is therefore the dual of that of {lean}`T`: $`x \otimes \psi`
pairs with $`u \otimes \varphi` to $`\varphi(x) \cdot \psi(u)`, where a vector of
{lean}`(T† : F →ₗ[𝕜] E).ker` is read in {lean}`F ⧸ (T : E →ₗ[𝕜] F).range` and a vector of $`\ker T`
in {lean}`E ⧸ (T† : F →ₗ[𝕜] E).range` through their classes
({forward}`ContinuousLinearMap.detLineAdjointEquivDual_tmul_tmul`). This is
{name}`LinearMap.detLineEquivDualOfKerCoker` for these two identifications. -/
noncomputable def detLineAdjointEquivDual (hT : IsFredholm T) :
    (T† : F →ₗ[𝕜] E).detLine ≃ₗ[𝕜] Dual 𝕜 (T : E →ₗ[𝕜] F).detLine :=
  have := hT.finite_ker
  have := hT.finite_coker
  LinearMap.detLineEquivDualOfKerCoker (T.cokerEquivKerAdjoint hT.isClosed_range).symm.toLinearEquiv
    (T.cokerAdjointEquivKer hT.isClosed_range).toLinearEquiv

/-- The pairing {name}`ContinuousLinearMap.detLineAdjointEquivDual` of the determinant lines of
{lean}`T†` and {lean}`T`. The kernel vectors of {lean}`T†` and of {lean}`T` enter through their
classes in the cokernels of {lean}`T` and of {lean}`T†`
({forward}`ContinuousLinearMap.detLineAdjointEquivDual_ιMulti_tmul_ιMulti_tmul`). -/
@[simp]
theorem detLineAdjointEquivDual_tmul_tmul (hT : IsFredholm T)
    (x : TauCeti.detLine 𝕜 (T† : F →ₗ[𝕜] E).ker)
    (ψ : Dual 𝕜 (TauCeti.detLine 𝕜 (E ⧸ (T† : F →ₗ[𝕜] E).range)))
    (u : TauCeti.detLine 𝕜 (T : E →ₗ[𝕜] F).ker)
    (φ : Dual 𝕜 (TauCeti.detLine 𝕜 (F ⧸ (T : E →ₗ[𝕜] F).range))) :
    detLineAdjointEquivDual hT (x ⊗ₜ ψ) (u ⊗ₜ φ) =
      φ (LinearEquiv.detLineCongr (T.cokerEquivKerAdjoint hT.isClosed_range).symm.toLinearEquiv x) *
        ψ (LinearEquiv.detLineCongr
          (T.cokerAdjointEquivKer hT.isClosed_range).symm.toLinearEquiv u) := by
  have := hT.finite_ker
  have := hT.finite_coker
  exact LinearMap.detLineEquivDualOfKerCoker_tmul_tmul _ _ x ψ u φ

/-- *The pairing on exterior products.* For families {lean}`y` of $`\dim(\ker T^\dagger)` vectors of
{lean}`(T† : F →ₗ[𝕜] E).ker` and {lean}`u` of $`\dim(\ker T)` vectors of $`\ker T`,
$`(y_1 \land \cdots) \otimes \psi` pairs with $`(u_1 \land \cdots) \otimes \varphi` to the product
of the value of {lean}`φ` at the exterior product of the classes of the $`y_i` in
{lean}`F ⧸ (T : E →ₗ[𝕜] F).range` and the value of {lean}`ψ` at the exterior product of the classes
of the $`u_i` in {lean}`E ⧸ (T† : F →ₗ[𝕜] E).range`. -/
theorem detLineAdjointEquivDual_ιMulti_tmul_ιMulti_tmul (hT : IsFredholm T)
    (y : Fin (finrank 𝕜 (T† : F →ₗ[𝕜] E).ker) → (T† : F →ₗ[𝕜] E).ker)
    (ψ : Dual 𝕜 (TauCeti.detLine 𝕜 (E ⧸ (T† : F →ₗ[𝕜] E).range)))
    (u : Fin (finrank 𝕜 (T : E →ₗ[𝕜] F).ker) → (T : E →ₗ[𝕜] F).ker)
    (φ : Dual 𝕜 (TauCeti.detLine 𝕜 (F ⧸ (T : E →ₗ[𝕜] F).range))) :
    detLineAdjointEquivDual hT (exteriorPower.ιMulti 𝕜 _ y ⊗ₜ ψ) (exteriorPower.ιMulti 𝕜 _ u ⊗ₜ φ) =
      φ (exteriorPower.ιMulti 𝕜 _ fun i ↦ Submodule.Quotient.mk (y (Fin.cast
          (T.cokerEquivKerAdjoint hT.isClosed_range).toLinearEquiv.finrank_eq i) : F)) *
        ψ (exteriorPower.ιMulti 𝕜 _ fun i ↦ Submodule.Quotient.mk (u (Fin.cast
          (T.cokerAdjointEquivKer hT.isClosed_range).toLinearEquiv.finrank_eq i) : E)) := by
  simp only [detLineAdjointEquivDual_tmul_tmul, LinearEquiv.detLineCongr_ιMulti]
  simp [Function.comp_def]

end Adjoint

end ContinuousLinearMap
