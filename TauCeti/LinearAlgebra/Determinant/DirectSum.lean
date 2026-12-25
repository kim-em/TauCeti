/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Exact
public import TauCeti.LinearAlgebra.Exact
import Mathlib.LinearAlgebra.Contraction
import TauCeti.LinearAlgebra.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinant lines of direct sums

For finite-dimensional vector spaces $`U` and $`W`, the short exact sequence
$`0 \to U \to U \times W \to W \to 0` identifies $`\det U \otimes \det W` with $`\det (U \times W)`
({forward}`TauCeti.detLineProdEquiv`), sending
$`(u_1 \land \cdots \land u_a) \otimes (w_1 \land \cdots \land w_c)` to
$`(u_1, 0) \land \cdots \land (u_a, 0) \land (0, w_1) \land \cdots \land (0, w_c)`. Exchanging the
factors costs the sign $`(-1)^{\dim U \cdot \dim W}`
({forward}`TauCeti.detLineCongr_prodComm_detLineProdEquiv`). The isomorphism
{forward}`TauCeti.detLineProdEquiv` is the exterior product of the images of its factors
({forward}`TauCeti.coe_detLineProdEquiv_tmul_eq_mul`), natural in both factors and associative
without a sign ({forward}`TauCeti.detLineCongr_prodAssoc_detLineProdEquiv`). Together with the dual
product {forward}`TauCeti.detLineDualProdEquiv`, this assembles the gathering isomorphism
{forward}`TauCeti.detLineTensorDualProdEquiv` for products of pairs of determinant lines and dual
determinant lines, which is likewise natural and associative without a sign (its commutativity is
proved in {module -checked}`TauCeti.LinearAlgebra.Determinant.DirectSum.Comm`).

The product of two four-term exact sequences $`0 \to A_i \to B_i \to C_i \to D_i \to 0` is exact,
and its isomorphism
$`\det (B_1 \times B_2) \otimes (\det (C_1 \times C_2))^* \simeq \det (A_1 \times A_2) \otimes (\det (D_1 \times D_2))^*`
({name}`TauCeti.detLineFourTermEquiv`) is the product of the isomorphisms of the two sequences, read
through {forward}`TauCeti.detLineTensorDualProdEquiv`, up to the Koszul sign
$`(-1)^{\dim A_2 \cdot \dim (\operatorname{range} g_1) + \dim (\operatorname{range} g_2) \cdot \dim D_1}`
({forward}`TauCeti.detLineFourTermEquiv_prodMap`). A Fredholm operator $`T` stabilized by finitely
many directions $`D : \Lambda \to F` has the exact sequence
$`0 \to \ker T \to \ker (\operatorname{coprod}(T, D)) \to \Lambda \to \operatorname{coker} T \to 0`
through which its determinant line is computed, so this product law is the step toward comparing the
stabilized determinant line of a direct sum of operators, stabilized by the direct sum of the
stabilizers, with those of the summands; that comparison is made in
{module -checked}`TauCeti.Analysis.Fredholm.DeterminantLine.DirectSum`.

For the direct sum isomorphism of determinant lines of linear maps
({name (scope := "TauCeti.LinearAlgebra.Determinant.DirectSum.LinearMap")}`TauCeti.LinearMap.detLineProdMapEquiv`),
see {module -checked}`TauCeti.LinearAlgebra.Determinant.DirectSum.LinearMap`.

## Main declarations

* {forward}`TauCeti.detLineProdEquiv`: $`\det U \otimes \det W \simeq \det (U \times W)`, the
  isomorphism of a short exact sequence ({forward}`TauCeti.detLineProdEquiv_def`), with its value
  {forward}`TauCeti.coe_detLineProdEquiv_tmul`, also on arbitrary lifts of the second factor
  ({forward}`TauCeti.coe_detLineProdEquiv_tmul_snd_comp`).
* {forward}`TauCeti.detLineCongr_prodComm_detLineProdEquiv`: exchanging the factors costs
  $`(-1)^{\dim U \cdot \dim W}`.
* {forward}`TauCeti.coe_detLineProdEquiv_tmul_eq_mul`: {forward}`TauCeti.detLineProdEquiv` is the
  exterior product of the images of the factors;
  {forward}`TauCeti.map_prodMap_coe_detLineProdEquiv_tmul` computes its image under a product map.
* {forward}`TauCeti.detLineCongr_prodCongr_detLineProdEquiv`: naturality in both factors.
* {forward}`TauCeti.detLineCongr_prodAssoc_detLineProdEquiv`: associativity, without a sign.
* {forward}`TauCeti.detLineDualProdEquiv`: the isomorphism
  $`(\det V_1)^* \otimes (\det V_2)^* \simeq (\det (V_1 \times V_2))^*`, with its value
  {forward}`TauCeti.detLineDualProdEquiv_tmul_apply` and its naturality
  {forward}`TauCeti.detLineDualProdEquiv_tmul_comp_detLineCongr_prodCongr`.
* {forward}`TauCeti.detLineDualProdEquiv_detLineEquivOfFinrankEqZero`: the trivializations of the
  determinant lines of zero-dimensional spaces multiply to that of their product.
* {forward}`TauCeti.detLineTensorDualProdEquiv`: the isomorphism
  $`(\det U_1 \otimes (\det V_1)^*) \otimes (\det U_2 \otimes (\det V_2)^*) \simeq \det (U_1 \times U_2) \otimes (\det (V_1 \times V_2))^*`.
* {forward}`TauCeti.detLineDualProdEquiv_assoc`,
  {forward}`TauCeti.congr_detLineCongr_prodAssoc_detLineTensorDualProdEquiv`: like
  {forward}`TauCeti.detLineProdEquiv`, the dual product and the gathering isomorphism are
  associative, without a sign.
* {forward}`TauCeti.rTensor_detLineCongr_detLineTensorDualProdEquiv_assoc`: the associativity of the
  gathering isomorphism, transported along compatible isomorphisms of the partial products.
* {forward}`TauCeti.detLineFourTermEquiv_prodMap`: the four-term isomorphism of a product of exact
  sequences is the product of the four-term isomorphisms, up to a Koszul sign.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (determinant line bundles).
* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, [arXiv:1304.6368](https://arxiv.org/abs/1304.6368) (the canonical
  isomorphisms of determinant lines and their sign conventions).
-/

public section

noncomputable section

open Module TensorProduct

namespace TauCeti

section Prod

variable (K : Type*) [Field K] (U W : Type*) [AddCommGroup U] [Module K U] [AddCommGroup W]
  [Module K W] [FiniteDimensional K U] [FiniteDimensional K W]

/-- *The determinant line of a product.* The isomorphism
$`\det U \otimes \det W \simeq \det (U \times W)` of the short exact sequence
$`0 \to U \to U \times W \to W \to 0`. It sends
$`(u_1 \land \cdots \land u_a) \otimes (w_1 \land \cdots \land w_c)` to
$`(u_1, 0) \land \cdots \land (u_a, 0) \land (0, w_1) \land \cdots \land (0, w_c)`
({forward}`TauCeti.coe_detLineProdEquiv_tmul`). -/
def detLineProdEquiv : detLine K U ⊗[K] detLine K W ≃ₗ[K] detLine K (U × W) :=
  detLineShortExactEquiv LinearMap.inl_injective Function.Exact.inl_snd LinearMap.snd_surjective

/-- {name}`TauCeti.detLineProdEquiv` is the isomorphism of determinant lines of the short exact
sequence $`0 \to U \to U \times W \to W \to 0`. -/
theorem detLineProdEquiv_def :
    detLineProdEquiv K U W =
      detLineShortExactEquiv LinearMap.inl_injective Function.Exact.inl_snd
        LinearMap.snd_surjective :=
  (rfl)

variable {K U W}

/-- {name}`TauCeti.detLineProdEquiv` sends
$`(u_1 \land \cdots \land u_a) \otimes (w_1 \land \cdots \land w_c)` to
$`(u_1, 0) \land \cdots \land (u_a, 0) \land (0, w_1) \land \cdots \land (0, w_c)`, as elements of
the exterior algebra of $`U \times W`. -/
@[simp]
theorem coe_detLineProdEquiv_tmul (u : Fin (finrank K U) → U) (w : Fin (finrank K W) → W) :
    (detLineProdEquiv K U W (exteriorPower.ιMulti K _ u ⊗ₜ exteriorPower.ιMulti K _ w) :
        ExteriorAlgebra K (U × W)) =
      ExteriorAlgebra.ιMulti K _
        (Fin.append (LinearMap.inl K U W ∘ u) (LinearMap.inr K U W ∘ w)) := by
  have h := coe_detLineShortExactEquiv_tmul LinearMap.inl_injective Function.Exact.inl_snd
    LinearMap.snd_surjective u (LinearMap.inr K U W ∘ w)
  rwa [← Function.comp_assoc, ← LinearMap.coe_comp, LinearMap.snd_comp_inr, LinearMap.id_coe,
    Function.id_comp] at h

/-- {name}`TauCeti.detLineProdEquiv` sends
$`(u_1 \land \cdots \land u_a) \otimes (w_1 \land \cdots \land w_c)` to
$`(u_1, 0) \land \cdots \land (u_a, 0) \land v_1 \land \cdots \land v_c` for any lifts $`v_i` of the
$`w_i` to $`U \times W`: the components of the $`v_i` in {lean}`U` do not contribute, since
$`(u_1, 0), \ldots, (u_a, 0)` already span $`U \times 0`. -/
theorem coe_detLineProdEquiv_tmul_snd_comp (u : Fin (finrank K U) → U)
    (v : Fin (finrank K W) → U × W) :
    (detLineProdEquiv K U W (exteriorPower.ιMulti K _ u ⊗ₜ
        exteriorPower.ιMulti K _ (LinearMap.snd K U W ∘ v)) : ExteriorAlgebra K (U × W)) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (LinearMap.inl K U W ∘ u) v) :=
  coe_detLineShortExactEquiv_tmul LinearMap.inl_injective Function.Exact.inl_snd
    LinearMap.snd_surjective u v

/-- *Exchanging the factors of a product* multiplies {name}`TauCeti.detLineProdEquiv` by
$`(-1)^{\dim U \cdot \dim W}`: the isomorphism $`\det (U \times W) \simeq \det (W \times U)` induced
by the swap $`(u, w) \mapsto (w, u)` takes {lean}`detLineProdEquiv K U W t` to
$`(-1)^{\dim U \cdot \dim W}` times {lean}`detLineProdEquiv K W U` of the exchanged tensor. -/
theorem detLineCongr_prodComm_detLineProdEquiv (t : detLine K U ⊗[K] detLine K W) :
    (LinearEquiv.prodComm K U W).detLineCongr (detLineProdEquiv K U W t) =
      (-1 : K) ^ (finrank K U * finrank K W) •
        detLineProdEquiv K W U (TensorProduct.comm K _ _ t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht, smul_add]
  | tmul a b =>
    have ha : a ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K (finrank K U))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    have hb : b ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K (finrank K W))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction ha using Submodule.span_induction with
    | zero => simp
    | add a a' _ _ h h' => simp only [add_tmul, map_add, h, h', smul_add]
    | smul r a _ h => simp only [← smul_tmul', map_smul, h, smul_comm r]
    | mem _ ha =>
      obtain ⟨u, rfl⟩ := ha
      induction hb using Submodule.span_induction with
      | zero => simp
      | add b b' _ _ h h' => simp only [tmul_add, map_add, h, h', smul_add]
      | smul r b _ h => simp only [tmul_smul, map_smul, h, smul_comm r]
      | mem _ hb =>
        obtain ⟨w, rfl⟩ := hb
        have hswap : LinearEquiv.prodComm K U W ∘
            Fin.append (LinearMap.inl K U W ∘ u) (LinearMap.inr K U W ∘ w) =
              Fin.append (LinearMap.inr K W U ∘ u) (LinearMap.inl K W U ∘ w) := by
          funext i
          induction i using Fin.addCases <;> simp
        -- Exchange the two blocks of the wedge product in the exterior algebra of `W × U`.
        refine Subtype.ext ?_
        rw [LinearEquiv.coe_detLineCongr, coe_detLineProdEquiv_tmul, comm_tmul,
          Submodule.coe_smul, coe_detLineProdEquiv_tmul, ExteriorAlgebra.map_apply_ιMulti,
          LinearEquiv.coe_toLinearMap, hswap, ← ExteriorAlgebra.ιMulti_mul_ιMulti,
          ← ExteriorAlgebra.ιMulti_mul_ιMulti, ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm,
          Units.smul_def, ← Int.cast_smul_eq_zsmul K]
        push_cast
        rw [mul_comm (finrank K W)]

/-- *{name}`TauCeti.detLineProdEquiv` is the exterior product.* In the exterior algebra of
$`U \times W`, the image of $`a \otimes b` is the product of the images of {lean}`a` and {lean}`b`
under the inclusions of {lean}`U` and {lean}`W`. -/
theorem coe_detLineProdEquiv_tmul_eq_mul (a : detLine K U) (b : detLine K W) :
    (detLineProdEquiv K U W (a ⊗ₜ b) : ExteriorAlgebra K (U × W)) =
      ExteriorAlgebra.map (LinearMap.inl K U W) (a : ExteriorAlgebra K U) *
        ExteriorAlgebra.map (LinearMap.inr K U W) (b : ExteriorAlgebra K W) := by
  obtain ⟨s, rfl⟩ := (Module.finBasis K U).exists_smul_ιMulti_eq a
  obtain ⟨t, rfl⟩ := (Module.finBasis K W).exists_smul_ιMulti_eq b
  simp [← smul_tmul', ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.ιMulti_mul_ιMulti]

/-- The image of {lean}`TauCeti.detLineProdEquiv K U W (a ⊗ₜ b)` under a product map $`f \times g`
is the exterior product of the images of {lean}`a` along {lean}`f` and of {lean}`b` along {lean}`g`,
included in $`U' \times W'`. -/
theorem map_prodMap_coe_detLineProdEquiv_tmul {U' W' : Type*} [AddCommGroup U'] [Module K U']
    [AddCommGroup W'] [Module K W'] (f : U →ₗ[K] U') (g : W →ₗ[K] W') (a : detLine K U)
    (b : detLine K W) :
    ExteriorAlgebra.map (f.prodMap g)
        (detLineProdEquiv K U W (a ⊗ₜ b) : ExteriorAlgebra K (U × W)) =
      ExteriorAlgebra.map (LinearMap.inl K U' W')
          (ExteriorAlgebra.map f (a : ExteriorAlgebra K U)) *
        ExteriorAlgebra.map (LinearMap.inr K U' W')
          (ExteriorAlgebra.map g (b : ExteriorAlgebra K W)) := by
  simp only [coe_detLineProdEquiv_tmul_eq_mul, map_mul, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, LinearMap.prodMap_comp_inl, LinearMap.prodMap_comp_inr]

/-- *Naturality of {name}`TauCeti.detLineProdEquiv`.* For isomorphisms $`e_1 : U \simeq U'` and
$`e_2 : W \simeq W'`, the isomorphism $`\det (U \times W) \simeq \det (U' \times W')` induced by
$`e_1 \times e_2` takes {lean}`detLineProdEquiv K U W t` to {lean}`detLineProdEquiv K U' W'` of the
image of {lean}`t` under $`\det e_1 \otimes \det e_2`. -/
theorem detLineCongr_prodCongr_detLineProdEquiv {U' W' : Type*} [AddCommGroup U'] [Module K U']
    [AddCommGroup W'] [Module K W'] [FiniteDimensional K U'] [FiniteDimensional K W']
    (e₁ : U ≃ₗ[K] U') (e₂ : W ≃ₗ[K] W') (t : detLine K U ⊗[K] detLine K W) :
    (e₁.prodCongr e₂).detLineCongr (detLineProdEquiv K U W t) =
      detLineProdEquiv K U' W' (TensorProduct.congr e₁.detLineCongr e₂.detLineCongr t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b =>
    refine Subtype.ext ?_
    have h₁ : (e₁.prodCongr e₂).toLinearMap ∘ₗ LinearMap.inl K U W =
        LinearMap.inl K U' W' ∘ₗ e₁.toLinearMap := by ext <;> simp
    have h₂ : (e₁.prodCongr e₂).toLinearMap ∘ₗ LinearMap.inr K U W =
        LinearMap.inr K U' W' ∘ₗ e₂.toLinearMap := by ext <;> simp
    simp only [LinearEquiv.coe_detLineCongr, coe_detLineProdEquiv_tmul_eq_mul, congr_tmul,
      map_mul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, h₁, h₂]

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- *Associativity of {name}`TauCeti.detLineProdEquiv`.* The two ways of identifying
$`(\det U \otimes \det V) \otimes \det W` with the determinant line of a product of three spaces
agree under the associator $`(U \times V) \times W \simeq U \times (V \times W)`: both send
$`(a \otimes b) \otimes c` to the exterior product of the images of $`a`, $`b` and $`c`. Unlike the
exchange of two factors ({name}`TauCeti.detLineCongr_prodComm_detLineProdEquiv`), this involves no
sign. -/
theorem detLineCongr_prodAssoc_detLineProdEquiv
    (t : (detLine K U ⊗[K] detLine K V) ⊗[K] detLine K W) :
    (LinearEquiv.prodAssoc K U V W).detLineCongr
        (detLineProdEquiv K (U × V) W ((detLineProdEquiv K U V).toLinearMap.rTensor _ t)) =
      detLineProdEquiv K U (V × W)
        ((detLineProdEquiv K V W).toLinearMap.lTensor _ (TensorProduct.assoc K _ _ _ t)) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul ab c =>
    induction ab using TensorProduct.inductionOn with
    | add s t hs ht => simp only [add_tmul, map_add, hs, ht]
    | tmul a b =>
      refine Subtype.ext ?_
      have h₁ : (LinearEquiv.prodAssoc K U V W).toLinearMap ∘ₗ LinearMap.inl K (U × V) W ∘ₗ
          LinearMap.inl K U V = LinearMap.inl K U (V × W) := by ext <;> simp
      have h₂ : (LinearEquiv.prodAssoc K U V W).toLinearMap ∘ₗ LinearMap.inl K (U × V) W ∘ₗ
          LinearMap.inr K U V = LinearMap.inr K U (V × W) ∘ₗ LinearMap.inl K V W := by
        ext <;> simp
      have h₃ : (LinearEquiv.prodAssoc K U V W).toLinearMap ∘ₗ LinearMap.inr K (U × V) W =
          LinearMap.inr K U (V × W) ∘ₗ LinearMap.inr K V W := by ext <;> simp
      simp only [LinearEquiv.coe_detLineCongr, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        assoc_tmul, LinearEquiv.coe_toLinearMap, coe_detLineProdEquiv_tmul_eq_mul, map_mul,
        ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, h₁, h₂, h₃, mul_assoc]

end Prod

section TensorDual

variable (K : Type*) [Field K] (U₁ V₁ U₂ V₂ : Type*) [AddCommGroup U₁] [Module K U₁]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup U₂] [Module K U₂] [AddCommGroup V₂] [Module K V₂]
  [FiniteDimensional K U₁] [FiniteDimensional K V₁] [FiniteDimensional K U₂]
  [FiniteDimensional K V₂]

/-- *The dual line of a product.* The isomorphism
$`(\det V_1)^* \otimes (\det V_2)^* \simeq (\det (V_1 \times V_2))^*` dual to
{name}`TauCeti.detLineProdEquiv`: the product of the functionals $`\varphi_1` and $`\varphi_2` takes
the value $`\varphi_1(c_1) \cdot \varphi_2(c_2)` at the image of $`c_1 \otimes c_2`
({forward}`TauCeti.detLineDualProdEquiv_tmul_apply`). -/
def detLineDualProdEquiv :
    Dual K (detLine K V₁) ⊗[K] Dual K (detLine K V₂) ≃ₗ[K] Dual K (detLine K (V₁ × V₂)) :=
  dualDistribEquiv K _ _ ≪≫ₗ (detLineProdEquiv K V₁ V₂).symm.dualMap

/-- The product of two tensors of a determinant line with a dual determinant line:
$`(\det U_1 \otimes (\det V_1)^*) \otimes (\det U_2 \otimes (\det V_2)^*) \simeq \det (U_1 \times U_2) \otimes (\det (V_1 \times V_2))^*`.
It gathers the two determinant lines and the two dual lines, with no sign, and identifies them by
{name}`TauCeti.detLineProdEquiv` and {name}`TauCeti.detLineDualProdEquiv`. It sends
$`(a_1 \otimes \varphi_1) \otimes (a_2 \otimes \varphi_2)` to $`a \otimes \varphi`, where $`a` is
the image of $`a_1 \otimes a_2` and $`\varphi` is the image of $`\varphi_1 \otimes \varphi_2`
({forward}`TauCeti.detLineTensorDualProdEquiv_tmul`). -/
def detLineTensorDualProdEquiv :
    (detLine K U₁ ⊗[K] Dual K (detLine K V₁)) ⊗[K] (detLine K U₂ ⊗[K] Dual K (detLine K V₂)) ≃ₗ[K]
      detLine K (U₁ × U₂) ⊗[K] Dual K (detLine K (V₁ × V₂)) :=
  TensorProduct.tensorTensorTensorComm K _ _ _ _ ≪≫ₗ
    TensorProduct.congr (detLineProdEquiv K U₁ U₂) (detLineDualProdEquiv K V₁ V₂)

variable {K U₁ V₁ U₂ V₂}

/-- The product of the functionals {lean}`φ₁` and {lean}`φ₂` under
{name}`TauCeti.detLineDualProdEquiv` takes the value {lean}`φ₁ c₁ * φ₂ c₂` at the image of
$`c_1 \otimes c_2` in $`\det (V_1 \times V_2)`. -/
@[simp]
theorem detLineDualProdEquiv_tmul_apply (φ₁ : Dual K (detLine K V₁))
    (φ₂ : Dual K (detLine K V₂)) (c₁ : detLine K V₁) (c₂ : detLine K V₂) :
    detLineDualProdEquiv K V₁ V₂ (φ₁ ⊗ₜ φ₂) (detLineProdEquiv K V₁ V₂ (c₁ ⊗ₜ c₂)) =
      φ₁ c₁ * φ₂ c₂ := by
  rw [detLineDualProdEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply, dualDistribEquiv_tmul_tmul, mul_comm]

/-- *Trivializations of determinant lines of zero-dimensional spaces multiply.* For zero-dimensional
{lean}`V₁` and {lean}`V₂`, the product ({name}`TauCeti.detLineDualProdEquiv`) of the trivializations
of $`\det V_1` and $`\det V_2` ({name}`TauCeti.detLineEquivOfFinrankEqZero`), each the functional
taking the value $`1` at the empty exterior product, is the trivialization of
$`\det (V_1 \times V_2)`. -/
theorem detLineDualProdEquiv_detLineEquivOfFinrankEqZero (h₁ : finrank K V₁ = 0)
    (h₂ : finrank K V₂ = 0) (h : finrank K (V₁ × V₂) = 0) :
    detLineDualProdEquiv K V₁ V₂ ((detLineEquivOfFinrankEqZero h₁).toLinearMap ⊗ₜ
      (detLineEquivOfFinrankEqZero h₂).toLinearMap) =
      (detLineEquivOfFinrankEqZero h).toLinearMap := by
  refine LinearMap.ext fun t ↦ ?_
  obtain ⟨t, rfl⟩ := (detLineProdEquiv K V₁ V₂).surjective t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul c₁ c₂ =>
    obtain ⟨r₁, rfl⟩ : ∃ r : K, c₁ = r • exteriorPower.ιMulti K _ 0 :=
      ⟨_, (detLineEquivOfFinrankEqZero_smul_ιMulti h₁ c₁ 0).symm⟩
    obtain ⟨r₂, rfl⟩ : ∃ r : K, c₂ = r • exteriorPower.ιMulti K _ 0 :=
      ⟨_, (detLineEquivOfFinrankEqZero_smul_ιMulti h₂ c₂ 0).symm⟩
    -- The product of the empty exterior products is the empty exterior product.
    have h0 : detLineProdEquiv K V₁ V₂
        (exteriorPower.ιMulti K _ 0 ⊗ₜ exteriorPower.ιMulti K _ 0) =
          exteriorPower.ιMulti K _ 0 := by
      refine Subtype.ext ?_
      rw [coe_detLineProdEquiv_tmul_eq_mul, exteriorPower.ιMulti_apply_coe,
        exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
        ExteriorAlgebra.ιMulti_of_eq_zero h, ExteriorAlgebra.ιMulti_of_eq_zero h₁,
        ExteriorAlgebra.ιMulti_of_eq_zero h₂, map_one, map_one, one_mul]
    rw [TensorProduct.smul_tmul_smul, map_smul, map_smul, map_smul, detLineDualProdEquiv_tmul_apply,
      h0]
    simp [detLineEquivOfFinrankEqZero_ιMulti]

/-- {name}`TauCeti.detLineTensorDualProdEquiv` on pure tensors. -/
@[simp]
theorem detLineTensorDualProdEquiv_tmul (a₁ : detLine K U₁) (φ₁ : Dual K (detLine K V₁))
    (a₂ : detLine K U₂) (φ₂ : Dual K (detLine K V₂)) :
    detLineTensorDualProdEquiv K U₁ V₁ U₂ V₂ ((a₁ ⊗ₜ φ₁) ⊗ₜ (a₂ ⊗ₜ φ₂)) =
      detLineProdEquiv K U₁ U₂ (a₁ ⊗ₜ a₂) ⊗ₜ detLineDualProdEquiv K V₁ V₂ (φ₁ ⊗ₜ φ₂) := by
  simp [detLineTensorDualProdEquiv]

/-- *Naturality of {name}`TauCeti.detLineTensorDualProdEquiv`* in the determinant-line factors. For
isomorphisms $`e_1 : U_1 \simeq U_1'` and $`e_2 : U_2 \simeq U_2'`, the isomorphism induced by
$`e_1 \times e_2` on $`\det (U_1 \times U_2)` takes the image of {lean}`t` to the image of {lean}`t`
under $`\det e_1` and $`\det e_2`, the dual factors being unchanged. -/
theorem rTensor_detLineCongr_prodCongr_detLineTensorDualProdEquiv {U₁' U₂' : Type*}
    [AddCommGroup U₁'] [Module K U₁'] [AddCommGroup U₂'] [Module K U₂'] [FiniteDimensional K U₁']
    [FiniteDimensional K U₂'] (e₁ : U₁ ≃ₗ[K] U₁') (e₂ : U₂ ≃ₗ[K] U₂')
    (t : (detLine K U₁ ⊗[K] Dual K (detLine K V₁)) ⊗[K]
      (detLine K U₂ ⊗[K] Dual K (detLine K V₂))) :
    LinearEquiv.rTensor _ (e₁.prodCongr e₂).detLineCongr
        (detLineTensorDualProdEquiv K U₁ V₁ U₂ V₂ t) =
      detLineTensorDualProdEquiv K U₁' V₁ U₂' V₂
        (TensorProduct.congr (LinearEquiv.rTensor _ e₁.detLineCongr)
          (LinearEquiv.rTensor _ e₂.detLineCongr) t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y =>
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
    | tmul a φ =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
      | tmul b ψ => simp [detLineCongr_prodCongr_detLineProdEquiv]

/-- *Naturality of {name}`TauCeti.detLineDualProdEquiv`.* For isomorphisms $`e_1 : V_1 \simeq V_1'`
and $`e_2 : V_2 \simeq V_2'`, the product of functionals {lean}`φ₁` on $`\det V_1'` and {lean}`φ₂`
on $`\det V_2'`, pulled back along the isomorphism induced by $`e_1 \times e_2`, is the product of
their pullbacks along the isomorphisms induced by {lean}`e₁` and {lean}`e₂`. -/
theorem detLineDualProdEquiv_tmul_comp_detLineCongr_prodCongr {V₁' V₂' : Type*}
    [AddCommGroup V₁'] [Module K V₁'] [AddCommGroup V₂'] [Module K V₂'] [FiniteDimensional K V₁']
    [FiniteDimensional K V₂'] (e₁ : V₁ ≃ₗ[K] V₁') (e₂ : V₂ ≃ₗ[K] V₂')
    (φ₁ : Dual K (detLine K V₁')) (φ₂ : Dual K (detLine K V₂')) :
    detLineDualProdEquiv K V₁' V₂' (φ₁ ⊗ₜ φ₂) ∘ₗ (e₁.prodCongr e₂).detLineCongr.toLinearMap =
      detLineDualProdEquiv K V₁ V₂ ((φ₁ ∘ₗ e₁.detLineCongr.toLinearMap) ⊗ₜ
        (φ₂ ∘ₗ e₂.detLineCongr.toLinearMap)) := by
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨t, rfl⟩ := (detLineProdEquiv K V₁ V₂).surjective w
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul c₁ c₂ => simp [detLineCongr_prodCongr_detLineProdEquiv]

variable {U₃ V₃ : Type*} [AddCommGroup U₃] [Module K U₃] [AddCommGroup V₃] [Module K V₃]
  [FiniteDimensional K U₃] [FiniteDimensional K V₃]

/-- *Associativity of {name}`TauCeti.detLineDualProdEquiv`.* The product of three functionals on
$`\det V_1`, $`\det V_2` and $`\det V_3`, formed as $`(\varphi_1 \varphi_2) \varphi_3` on
$`\det ((V_1 \times V_2) \times V_3)`, is the product $`\varphi_1 (\varphi_2 \varphi_3)` on
$`\det (V_1 \times (V_2 \times V_3))` pulled back along the associator. Like the associativity of
{name}`TauCeti.detLineProdEquiv`, this involves no sign. -/
theorem detLineDualProdEquiv_assoc (φ₁ : Dual K (detLine K V₁)) (φ₂ : Dual K (detLine K V₂))
    (φ₃ : Dual K (detLine K V₃)) :
    detLineDualProdEquiv K (V₁ × V₂) V₃ (detLineDualProdEquiv K V₁ V₂ (φ₁ ⊗ₜ φ₂) ⊗ₜ φ₃) =
      detLineDualProdEquiv K V₁ (V₂ × V₃) (φ₁ ⊗ₜ detLineDualProdEquiv K V₂ V₃ (φ₂ ⊗ₜ φ₃)) ∘ₗ
        (LinearEquiv.prodAssoc K V₁ V₂ V₃).detLineCongr.toLinearMap := by
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨t, rfl⟩ := (detLineProdEquiv K (V₁ × V₂) V₃).surjective w
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul y c₃ =>
    obtain ⟨s, rfl⟩ := (detLineProdEquiv K V₁ V₂).surjective y
    induction s using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, add_tmul, hs, ht]
    | tmul c₁ c₂ =>
      have h := detLineCongr_prodAssoc_detLineProdEquiv ((c₁ ⊗ₜ c₂) ⊗ₜ c₃)
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, assoc_tmul,
        LinearEquiv.coe_toLinearMap] at h
      simp [h, mul_assoc]

/-- *Associativity of {name}`TauCeti.detLineTensorDualProdEquiv`.* The two ways of gathering
$`(\det U_1 \otimes (\det V_1)^*) \otimes (\det U_2 \otimes (\det V_2)^*) \otimes (\det U_3 \otimes (\det V_3)^*)`
into the determinant line and the dual determinant line of a product of three spaces agree under the
associators $`(U_1 \times U_2) \times U_3 \simeq U_1 \times (U_2 \times U_3)` and
$`(V_1 \times V_2) \times V_3 \simeq V_1 \times (V_2 \times V_3)`, with no sign. -/
theorem congr_detLineCongr_prodAssoc_detLineTensorDualProdEquiv
    (t : ((detLine K U₁ ⊗[K] Dual K (detLine K V₁)) ⊗[K]
      (detLine K U₂ ⊗[K] Dual K (detLine K V₂))) ⊗[K] (detLine K U₃ ⊗[K] Dual K (detLine K V₃))) :
    TensorProduct.congr (LinearEquiv.prodAssoc K U₁ U₂ U₃).detLineCongr
        (LinearEquiv.prodAssoc K V₁ V₂ V₃).detLineCongr.symm.dualMap
        (detLineTensorDualProdEquiv K (U₁ × U₂) (V₁ × V₂) U₃ V₃
          ((detLineTensorDualProdEquiv K U₁ V₁ U₂ V₂).toLinearMap.rTensor _ t)) =
      detLineTensorDualProdEquiv K U₁ V₁ (U₂ × U₃) (V₂ × V₃)
        ((detLineTensorDualProdEquiv K U₂ V₂ U₃ V₃).toLinearMap.lTensor _
          (TensorProduct.assoc K _ _ _ t)) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x x₃ =>
    induction x using TensorProduct.inductionOn with
    | add s t hs ht => simp only [add_tmul, map_add, hs, ht]
    | tmul x₁ x₂ =>
      induction x₁ using TensorProduct.inductionOn with
      | add s t hs ht => simp only [add_tmul, map_add, hs, ht]
      | tmul a₁ φ₁ =>
        induction x₂ using TensorProduct.inductionOn with
        | add s t hs ht => simp only [add_tmul, tmul_add, map_add, hs, ht]
        | tmul a₂ φ₂ =>
          induction x₃ using TensorProduct.inductionOn with
          | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
          | tmul a₃ φ₃ =>
            have h := detLineCongr_prodAssoc_detLineProdEquiv ((a₁ ⊗ₜ a₂) ⊗ₜ a₃)
            simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, assoc_tmul,
              LinearEquiv.coe_toLinearMap] at h
            have hφ : (LinearEquiv.prodAssoc K V₁ V₂ V₃).detLineCongr.symm.dualMap
                (detLineDualProdEquiv K (V₁ × V₂) V₃
                  (detLineDualProdEquiv K V₁ V₂ (φ₁ ⊗ₜ φ₂) ⊗ₜ φ₃)) =
                detLineDualProdEquiv K V₁ (V₂ × V₃)
                  (φ₁ ⊗ₜ detLineDualProdEquiv K V₂ V₃ (φ₂ ⊗ₜ φ₃)) := by
              refine LinearMap.ext fun w ↦ ?_
              rw [LinearEquiv.dualMap_apply, detLineDualProdEquiv_assoc, LinearMap.comp_apply,
                LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
            simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, assoc_tmul,
              LinearEquiv.coe_toLinearMap, detLineTensorDualProdEquiv_tmul, congr_tmul, h, hφ]

/-- *Associativity of {name}`TauCeti.detLineTensorDualProdEquiv` along kernel isomorphisms.* Gather
three factors in the two orders, transporting the partial products along isomorphisms
$`g_{12} : U_1 \times U_2 \simeq U_{12}`, $`g_{23} : U_2 \times U_3 \simeq U_{23}`,
$`g : U_{12} \times U_3 \simeq W` and $`g' : U_1 \times U_{23} \simeq W'`. If
$`g' (u_1, g_{23} (u_2, u_3)) = e (g (g_{12} (u_1, u_2), u_3))` for an isomorphism
$`e : W \simeq W'`, then the two results agree up to {lean}`e` and the associator
$`(V_1 \times V_2) \times V_3 \simeq V_1 \times (V_2 \times V_3)`, with no sign. -/
theorem rTensor_detLineCongr_detLineTensorDualProdEquiv_assoc {U₁₂ U₂₃ W W' : Type*}
    [AddCommGroup U₁₂] [Module K U₁₂] [AddCommGroup U₂₃] [Module K U₂₃] [AddCommGroup W]
    [Module K W] [AddCommGroup W'] [Module K W'] [FiniteDimensional K U₁₂]
    [FiniteDimensional K U₂₃] (g₁₂ : (U₁ × U₂) ≃ₗ[K] U₁₂) (g₂₃ : (U₂ × U₃) ≃ₗ[K] U₂₃)
    (g : (U₁₂ × U₃) ≃ₗ[K] W) (g' : (U₁ × U₂₃) ≃ₗ[K] W') (e : W ≃ₗ[K] W')
    (he : ∀ u₁ u₂ u₃, g' (u₁, g₂₃ (u₂, u₃)) = e (g (g₁₂ (u₁, u₂), u₃)))
    (x₁ : detLine K U₁ ⊗[K] Dual K (detLine K V₁)) (x₂ : detLine K U₂ ⊗[K] Dual K (detLine K V₂))
    (x₃ : detLine K U₃ ⊗[K] Dual K (detLine K V₃)) :
    LinearEquiv.rTensor _ g'.detLineCongr (detLineTensorDualProdEquiv K U₁ V₁ U₂₃ (V₂ × V₃)
        (x₁ ⊗ₜ LinearEquiv.rTensor _ g₂₃.detLineCongr
          (detLineTensorDualProdEquiv K U₂ V₂ U₃ V₃ (x₂ ⊗ₜ x₃)))) =
      TensorProduct.congr e.detLineCongr
        (LinearEquiv.prodAssoc K V₁ V₂ V₃).detLineCongr.symm.dualMap
        (LinearEquiv.rTensor _ g.detLineCongr
          (detLineTensorDualProdEquiv K U₁₂ (V₁ × V₂) U₃ V₃
            (LinearEquiv.rTensor _ g₁₂.detLineCongr
              (detLineTensorDualProdEquiv K U₁ V₁ U₂ V₂ (x₁ ⊗ₜ x₂)) ⊗ₜ x₃))) := by
  -- Move `g₂₃` and `g₁₂` out of the gathering isomorphisms by naturality.
  have n₁ := rTensor_detLineCongr_prodCongr_detLineTensorDualProdEquiv
    (LinearEquiv.refl K U₁) g₂₃
    (x₁ ⊗ₜ detLineTensorDualProdEquiv K U₂ V₂ U₃ V₃ (x₂ ⊗ₜ x₃))
  have n₂ := rTensor_detLineCongr_prodCongr_detLineTensorDualProdEquiv
    g₁₂ (LinearEquiv.refl K U₃)
    (detLineTensorDualProdEquiv K U₁ V₁ U₂ V₂ (x₁ ⊗ₜ x₂) ⊗ₜ x₃)
  simp only [congr_tmul, LinearEquiv.detLineCongr_refl, LinearEquiv.rTensor_refl,
    LinearEquiv.refl_apply] at n₁ n₂
  -- Reassociate the gathering isomorphisms.
  have hA := congr_detLineCongr_prodAssoc_detLineTensorDualProdEquiv ((x₁ ⊗ₜ x₂) ⊗ₜ x₃)
  simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, assoc_tmul,
    LinearEquiv.coe_toLinearMap] at hA
  rw [← n₁, ← n₂, ← hA]
  generalize detLineTensorDualProdEquiv K (U₁ × U₂) (V₁ × V₂) U₃ V₃ _ = z
  -- The isomorphisms compose to the same isomorphism `(U₁ × U₂) × U₃ ≃ W'`.
  have hc : (LinearEquiv.prodAssoc K U₁ U₂ U₃).trans
      (((LinearEquiv.refl K U₁).prodCongr g₂₃).trans g') =
      ((g₁₂.prodCongr (LinearEquiv.refl K U₃)).trans g).trans e := by
    ext ⟨⟨u₁, u₂⟩, u₃⟩ : 1
    simpa using he u₁ u₂ u₃
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul a φ =>
    have ha := congr($(congrArg LinearEquiv.detLineCongr hc) a)
    simp only [LinearEquiv.detLineCongr_trans, LinearEquiv.trans_apply] at ha
    simp [ha]

end TensorDual

section FourTerm

/-! ### Products of four-term exact sequences -/

variable {K : Type*} [Field K]

/-- If {lean}`b₁` and {lean}`b₂` are the exterior products of the appended families $`p_1, q_1` and
$`p_2, q_2`, then $`(-1)^{m_2 \cdot n_1}` times the image of $`b_1 \otimes b_2` in
$`\det (V_1 \times V_2)` is the exterior product of the families $`p_1, p_2` followed by
$`q_1, q_2`: the blocks {lean}`q₁` and {lean}`p₂` are exchanged. -/
theorem coe_smul_detLineProdEquiv_tmul {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    {m₁ n₁ m₂ n₂ M N : ℕ} {b₁ : detLine K V₁} {b₂ : detLine K V₂} {p₁ : Fin m₁ → V₁}
    {q₁ : Fin n₁ → V₁} {p₂ : Fin m₂ → V₂} {q₂ : Fin n₂ → V₂}
    (hb₁ : (b₁ : ExteriorAlgebra K V₁) = ExteriorAlgebra.ιMulti K _ (Fin.append p₁ q₁))
    (hb₂ : (b₂ : ExteriorAlgebra K V₂) = ExteriorAlgebra.ιMulti K _ (Fin.append p₂ q₂))
    (hM : M = m₁ + m₂) (hN : N = n₁ + n₂) :
    (((-1 : K) ^ (m₂ * n₁) • detLineProdEquiv K V₁ V₂ (b₁ ⊗ₜ b₂) : detLine K (V₁ × V₂)) :
        ExteriorAlgebra K (V₁ × V₂)) =
      ExteriorAlgebra.ιMulti K _ (Fin.append
        (Fin.append (LinearMap.inl K V₁ V₂ ∘ p₁) (LinearMap.inr K V₁ V₂ ∘ p₂) ∘ Fin.cast hM)
        (Fin.append (LinearMap.inl K V₁ V₂ ∘ q₁) (LinearMap.inr K V₁ V₂ ∘ q₂) ∘ Fin.cast hN)) := by
  rw [Submodule.coe_smul, coe_detLineProdEquiv_tmul_eq_mul, hb₁, hb₂]
  simp only [← ExteriorAlgebra.ιMulti_mul_ιMulti, ExteriorAlgebra.ιMulti_comp_cast, map_mul,
    ExteriorAlgebra.map_apply_ιMulti, mul_assoc]
  -- Exchange the middle blocks `p₂` and `q₁` on the right.
  rw [← mul_assoc (ExteriorAlgebra.ιMulti K m₂ _),
    ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul (LinearMap.inr K V₁ V₂ ∘ p₂)
      (LinearMap.inl K V₁ V₂ ∘ q₁)]
  simp [mul_assoc, mul_comm n₁ m₂]

variable {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Type*} [AddCommGroup A₁] [Module K A₁] [AddCommGroup B₁]
  [Module K B₁] [AddCommGroup C₁] [Module K C₁] [AddCommGroup D₁] [Module K D₁] [AddCommGroup A₂]
  [Module K A₂] [AddCommGroup B₂] [Module K B₂] [AddCommGroup C₂] [Module K C₂] [AddCommGroup D₂]
  [Module K D₂] [FiniteDimensional K A₁] [FiniteDimensional K B₁] [FiniteDimensional K C₁]
  [FiniteDimensional K D₁] [FiniteDimensional K A₂] [FiniteDimensional K B₂]
  [FiniteDimensional K C₂] [FiniteDimensional K D₂] {f₁ : A₁ →ₗ[K] B₁} {g₁ : B₁ →ₗ[K] C₁}
  {h₁ : C₁ →ₗ[K] D₁} {f₂ : A₂ →ₗ[K] B₂} {g₂ : B₂ →ₗ[K] C₂} {h₂ : C₂ →ₗ[K] D₂}
  (hf₁ : Function.Injective f₁) (hfg₁ : Function.Exact f₁ g₁) (hgh₁ : Function.Exact g₁ h₁)
  (hh₁ : Function.Surjective h₁) (hf₂ : Function.Injective f₂) (hfg₂ : Function.Exact f₂ g₂)
  (hgh₂ : Function.Exact g₂ h₂) (hh₂ : Function.Surjective h₂)

include hf₁ hfg₁ hgh₁ hh₁ hf₂ hfg₂ hgh₂ hh₂ in
/-- {forward}`TauCeti.detLineFourTermEquiv_prodMap` on the exterior products of
{name}`TauCeti.detLineFourTermEquiv_tmul`. -/
private theorem detLineFourTermEquiv_prodMap_tmul (u₁ : Fin (finrank K A₁) → A₁)
    (v₁ : Fin (finrank K (LinearMap.range g₁)) → B₁) (z₁ : Fin (finrank K D₁) → C₁)
    (u₂ : Fin (finrank K A₂) → A₂) (v₂ : Fin (finrank K (LinearMap.range g₂)) → B₂)
    (z₂ : Fin (finrank K D₂) → C₂) {β₁ : detLine K B₁} {β₂ : detLine K B₂} {γ₁ : detLine K C₁}
    {γ₂ : detLine K C₂}
    (hβ₁ : (β₁ : ExteriorAlgebra K B₁) = ExteriorAlgebra.ιMulti K _ (Fin.append (f₁ ∘ u₁) v₁))
    (hβ₂ : (β₂ : ExteriorAlgebra K B₂) = ExteriorAlgebra.ιMulti K _ (Fin.append (f₂ ∘ u₂) v₂))
    (hγ₁ : (γ₁ : ExteriorAlgebra K C₁) = ExteriorAlgebra.ιMulti K _ (Fin.append (g₁ ∘ v₁) z₁))
    (hγ₂ : (γ₂ : ExteriorAlgebra K C₂) = ExteriorAlgebra.ιMulti K _ (Fin.append (g₂ ∘ v₂) z₂))
    {ξ₁ : Dual K (detLine K D₁)} {ξ₂ : Dual K (detLine K D₂)}
    (hξ₁ : ξ₁ (exteriorPower.ιMulti K _ (h₁ ∘ z₁)) = 1)
    (hξ₂ : ξ₂ (exteriorPower.ιMulti K _ (h₂ ∘ z₂)) = 1) (φ₁ : Dual K (detLine K C₁))
    (φ₂ : Dual K (detLine K C₂)) :
    detLineFourTermEquiv (f := f₁.prodMap f₂) (g := g₁.prodMap g₂) (h := h₁.prodMap h₂)
        (hf₁.prodMap hf₂) (Function.Exact.prodMap hfg₁ hfg₂) (Function.Exact.prodMap hgh₁ hgh₂)
        (hh₁.prodMap hh₂)
        (detLineTensorDualProdEquiv K B₁ C₁ B₂ C₂ ((β₁ ⊗ₜ φ₁) ⊗ₜ (β₂ ⊗ₜ φ₂))) =
      (-1 : K) ^ (finrank K A₂ * finrank K (LinearMap.range g₁) +
          finrank K (LinearMap.range g₂) * finrank K D₁) •
        detLineTensorDualProdEquiv K A₁ D₁ A₂ D₂
          (detLineFourTermEquiv hf₁ hfg₁ hgh₁ hh₁ (β₁ ⊗ₜ φ₁) ⊗ₜ
            detLineFourTermEquiv hf₂ hfg₂ hgh₂ hh₂ (β₂ ⊗ₜ φ₂)) := by
  -- Plan: evaluate both sides with `TauCeti.detLineFourTermEquiv_tmul_eq_smul_tmul`, for the
  -- product sequence with the interleaved families `u`, `v`, `z` below and for each factor.
  -- The exterior products of the interleaved families are `± β₁ β₂` and `± γ₁ γ₂`
  -- (`coe_smul_detLineProdEquiv_tmul`), and these two signs give the stated one.
  -- The families of the product sequence.
  have hA : finrank K (A₁ × A₂) = finrank K A₁ + finrank K A₂ := Module.finrank_prod
  have hR : finrank K (LinearMap.range (g₁.prodMap g₂)) =
      finrank K (LinearMap.range g₁) + finrank K (LinearMap.range g₂) := by
    rw [LinearMap.range_prodMap, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  have hD : finrank K (D₁ × D₂) = finrank K D₁ + finrank K D₂ := Module.finrank_prod
  set u := Fin.append (LinearMap.inl K A₁ A₂ ∘ u₁) (LinearMap.inr K A₁ A₂ ∘ u₂) ∘ Fin.cast hA
  set v := Fin.append (LinearMap.inl K B₁ B₂ ∘ v₁) (LinearMap.inr K B₁ B₂ ∘ v₂) ∘ Fin.cast hR
  set z := Fin.append (LinearMap.inl K C₁ C₂ ∘ z₁) (LinearMap.inr K C₁ C₂ ∘ z₂) ∘ Fin.cast hD
  set s := finrank K A₂ * finrank K (LinearMap.range g₁)
  set s' := finrank K (LinearMap.range g₂) * finrank K D₁
  -- The exterior products of the product sequence. They are introduced as opaque variables:
  -- unification would otherwise unfold their definitions, which is too slow.
  obtain ⟨β, hβdef⟩ : ∃ β : detLine K (B₁ × B₂),
      β = (-1 : K) ^ s • detLineProdEquiv K B₁ B₂ (β₁ ⊗ₜ β₂) := ⟨_, rfl⟩
  obtain ⟨γ, hγdef⟩ : ∃ γ : detLine K (C₁ × C₂),
      γ = (-1 : K) ^ s' • detLineProdEquiv K C₁ C₂ (γ₁ ⊗ₜ γ₂) := ⟨_, rfl⟩
  obtain ⟨Ξ, hΞdef⟩ : ∃ Ξ : Dual K (detLine K (D₁ × D₂)),
      Ξ = detLineDualProdEquiv K D₁ D₂ (ξ₁ ⊗ₜ ξ₂) := ⟨_, rfl⟩
  have hβ : (β : ExteriorAlgebra K (B₁ × B₂)) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (⇑(f₁.prodMap f₂) ∘ u) v) := by
    rw [hβdef, ← Function.comp_assoc, LinearMap.prodMap_comp_append]
    exact coe_smul_detLineProdEquiv_tmul hβ₁ hβ₂ hA hR
  have hγ : (γ : ExteriorAlgebra K (C₁ × C₂)) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (⇑(g₁.prodMap g₂) ∘ v) z) := by
    rw [hγdef, ← Function.comp_assoc, LinearMap.prodMap_comp_append]
    exact coe_smul_detLineProdEquiv_tmul hγ₁ hγ₂ hR hD
  have hu : exteriorPower.ιMulti K _ u =
      detLineProdEquiv K A₁ A₂ (exteriorPower.ιMulti K _ u₁ ⊗ₜ exteriorPower.ιMulti K _ u₂) :=
    Subtype.ext (by rw [coe_detLineProdEquiv_tmul, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_comp_cast])
  have hξ : Ξ (exteriorPower.ιMulti K _ (⇑(h₁.prodMap h₂) ∘ z)) = 1 := by
    have hz : exteriorPower.ιMulti K _ (⇑(h₁.prodMap h₂) ∘ z) =
        detLineProdEquiv K D₁ D₂
          (exteriorPower.ιMulti K _ (h₁ ∘ z₁) ⊗ₜ exteriorPower.ιMulti K _ (h₂ ∘ z₂)) :=
      Subtype.ext (by rw [coe_detLineProdEquiv_tmul, exteriorPower.ιMulti_apply_coe,
        ← Function.comp_assoc, LinearMap.prodMap_comp_append, ExteriorAlgebra.ιMulti_comp_cast])
    rw [hΞdef, hz, detLineDualProdEquiv_tmul_apply, hξ₁, hξ₂, mul_one]
  have hsq (n : ℕ) : (-1 : K) ^ n * (-1) ^ n = 1 := by simp [← mul_pow]
  have hββ : detLineProdEquiv K B₁ B₂ (β₁ ⊗ₜ β₂) = (-1 : K) ^ s • β := by
    rw [hβdef, smul_smul, hsq, one_smul]
  have hγγ : detLineProdEquiv K C₁ C₂ (γ₁ ⊗ₜ γ₂) = (-1 : K) ^ s' • γ := by
    rw [hγdef, smul_smul, hsq, one_smul]
  have e := detLineFourTermEquiv_tmul_eq_smul_tmul (f := f₁.prodMap f₂) (g := g₁.prodMap g₂)
      (h := h₁.prodMap h₂) (hf₁.prodMap hf₂) (Function.Exact.prodMap hfg₁ hfg₂)
      (Function.Exact.prodMap hgh₁ hgh₂) (hh₁.prodMap hh₂) u v z hβ hγ
      (detLineDualProdEquiv K C₁ C₂ (φ₁ ⊗ₜ φ₂)) hξ
  have e₁ := detLineFourTermEquiv_tmul_eq_smul_tmul hf₁ hfg₁ hgh₁ hh₁ u₁ v₁ z₁ hβ₁ hγ₁ φ₁ hξ₁
  have e₂ := detLineFourTermEquiv_tmul_eq_smul_tmul hf₂ hfg₂ hgh₂ hh₂ u₂ v₂ z₂ hβ₂ hγ₂ φ₂ hξ₂
  have hφ : detLineDualProdEquiv K C₁ C₂ (φ₁ ⊗ₜ φ₂) γ = (-1 : K) ^ s' * (φ₁ γ₁ * φ₂ γ₂) := by
    rw [← detLineDualProdEquiv_tmul_apply, hγγ, LinearMap.map_smul, smul_eq_mul,
      ← mul_assoc, hsq, one_mul]
  rw [detLineTensorDualProdEquiv_tmul, hββ, ← smul_tmul', LinearEquiv.map_smul, e]
  simp only [e₁, e₂, TensorProduct.smul_tmul_smul, LinearEquiv.map_smul,
    detLineTensorDualProdEquiv_tmul, ← hu]
  rw [hφ, smul_smul, smul_smul, pow_add, hΞdef, mul_assoc]

include hf₁ hfg₁ hgh₁ hh₁ hf₂ hfg₂ hgh₂ hh₂ in
/-- *The four-term isomorphism of a product of exact sequences.* The product of two four-term exact
sequences $`0 \to A_i \to B_i \to C_i \to D_i \to 0` is exact, and its isomorphism
$`\det (B_1 \times B_2) \otimes (\det (C_1 \times C_2))^* \simeq \det (A_1 \times A_2) \otimes (\det (D_1 \times D_2))^*`
({name}`TauCeti.detLineFourTermEquiv`) is the product of the isomorphisms of the two sequences, read
through {name}`TauCeti.detLineTensorDualProdEquiv`, up to the sign
$`(-1)^{\dim A_2 \cdot \dim (\operatorname{range} g_1) + \dim (\operatorname{range} g_2) \cdot \dim D_1}`.
The isomorphism of a sequence puts the directions of $`A` before those spanning the range of $`g` in
$`\det B`, and those spanning the range of $`g` before the lifts of $`D` in $`\det C`; the sign
comes from interleaving the blocks of the two sequences. -/
theorem detLineFourTermEquiv_prodMap (x₁ : detLine K B₁ ⊗[K] Dual K (detLine K C₁))
    (x₂ : detLine K B₂ ⊗[K] Dual K (detLine K C₂)) :
    detLineFourTermEquiv (f := f₁.prodMap f₂) (g := g₁.prodMap g₂) (h := h₁.prodMap h₂)
        (hf₁.prodMap hf₂) (Function.Exact.prodMap hfg₁ hfg₂) (Function.Exact.prodMap hgh₁ hgh₂)
        (hh₁.prodMap hh₂)
        (detLineTensorDualProdEquiv K B₁ C₁ B₂ C₂ (x₁ ⊗ₜ x₂)) =
      (-1 : K) ^ (finrank K A₂ * finrank K (LinearMap.range g₁) +
          finrank K (LinearMap.range g₂) * finrank K D₁) •
        detLineTensorDualProdEquiv K A₁ D₁ A₂ D₂
          (detLineFourTermEquiv hf₁ hfg₁ hgh₁ hh₁ x₁ ⊗ₜ
            detLineFourTermEquiv hf₂ hfg₂ hgh₂ hh₂ x₂) := by
  -- Exterior products of each sequence, the first spanning `det Bᵢ`, evaluating both sides.
  obtain ⟨v₁, z₁, β₁, γ₁, ξ₁, hβ₁, hγ₁, hξ₁, hspan₁⟩ :=
    exists_spanning_ιMulti_append hf₁ hfg₁ hgh₁ hh₁
  obtain ⟨v₂, z₂, β₂, γ₂, ξ₂, hβ₂, hγ₂, hξ₂, hspan₂⟩ :=
    exists_spanning_ιMulti_append hf₂ hfg₂ hgh₂ hh₂
  -- Both sides are linear in `x₁` and `x₂`.
  induction x₁ using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    simp only [TensorProduct.add_tmul, map_add, hx, hx', smul_add]
  | tmul y₁ φ₁ =>
    induction x₂ using TensorProduct.inductionOn with
    | add x x' hx hx' =>
      simp only [TensorProduct.tmul_add, map_add, hx, hx', smul_add]
    | tmul y₂ φ₂ =>
      obtain ⟨r₁, rfl⟩ := hspan₁ y₁
      obtain ⟨r₂, rfl⟩ := hspan₂ y₂
      simp only [← smul_tmul', TensorProduct.tmul_smul, LinearEquiv.map_smul, smul_smul,
        detLineFourTermEquiv_prodMap_tmul hf₁ hfg₁ hgh₁ hh₁ hf₂ hfg₂ hgh₂ hh₂ _ v₁ z₁ _ v₂ z₂
          hβ₁ hβ₂ hγ₁ hγ₂ hξ₁ hξ₂]
      congr 1
      ring

end FourTerm

end TauCeti
