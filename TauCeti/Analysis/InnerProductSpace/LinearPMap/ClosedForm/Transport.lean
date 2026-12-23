/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
public import TauCeti.Analysis.Normed.Operator.LinearPMap.ProdLp
public import TauCeti.LinearAlgebra.LinearPMap.Conj
import scripts.DocRoles

set_option doc.verso true

/-!
# Transport of the operator represented by a form

Let $`j`, a continuous $`\Bbbk`-linear map from $`V` to $`H`, be injective with dense range and
$`q`, a continuous conjugate-linear map from $`V` to the continuous $`\Bbbk`-linear maps from $`V`
to $`\Bbbk`, be a bounded sesquilinear form, and let $`A` =
{name}`ContinuousLinearMap.closedFormOperator` applied to $`j`, the hypotheses hj and hdense, and
$`q` be the operator it represents: $`j(u) \in \operatorname{dom}(A)` with $`A(j(u)) = h` exactly
when $`q(u)(v) = \langle h, j(v) \rangle_{\Bbbk}` for every $`v`. This file transports $`A` along
three operations on the data $`(V, H, j, q)`: unitary change of $`H`, change of the form-domain
carrier $`V`, and orthogonal sums of two forms.

* *Unitary transport.* For a linear isometric equivalence $`U` from $`H` to $`H'`, the form $`q`
  along $`U \circ j` represents the unitary conjugate $`U A U^{-1}`.
* *Change of form-domain carrier.* For a continuous linear equivalence $`e` from $`V'` to $`V`, the
  pulled-back form $`(u', v') \mapsto q(e(u'))(e(v'))` along $`j \circ e` represents the same
  operator $`A`. In particular the operator depends on the form domain only up to isometric
  isomorphism.
* *Orthogonal sums of two forms.* For two forms $`q` along $`j` and $`q_2` along $`j_2`, the sum
  form $`q \oplus q_2` on $`V \times V_2` along
  $`j \times j_2 \colon V \times V_2 \to \operatorname{WithLp}(2, H \times H_2)` represents the
  direct sum $`A \oplus A_2` ({name}`LinearPMap.withLpProdMap`) on the Hilbert direct sum.

None of these needs completeness, coercivity or the Hermitian property: they are statements about
the graph relation of the form, compared through
{name}`ContinuousLinearMap.eq_closedFormOperator_of_mem_graph_iff`.

## Main results

* {forward}`ContinuousLinearMap.closedFormOperator_linearIsometryEquiv_comp`: unitary transport.
* {forward}`ContinuousLinearMap.closedFormOperator_comp_continuousLinearEquiv`: change of carrier.
* {forward}`ContinuousLinearMap.closedFormOperator_prod`: orthogonal sums of two forms.

## References

* G. Teschl, _Mathematical Methods in Quantum Mechanics_, 2nd ed., AMS (2014), §2.3, Theorem 2.13,
  for the operator represented by a closed form.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 V H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- *Unitary transport of the form operator.* For a linear isometric equivalence
{lean}`U : H ≃ₗᵢ[𝕜] H'`, the operator represented by {lean}`q` along $`U \circ j` is the unitary
conjugate $`U A U^{-1}` of the operator $`A` represented by {lean}`q` along {lean}`j`. -/
theorem closedFormOperator_linearIsometryEquiv_comp {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] (j : V →L[𝕜] H) (hj : Function.Injective j) (hdense : DenseRange j)
    (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (U : H ≃ₗᵢ[𝕜] H') :
    closedFormOperator ((U : H →L[𝕜] H').comp j) (U.injective.comp hj)
        (U.surjective.denseRange.comp hdense U.continuous) q =
      (closedFormOperator j hj hdense q).conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H') := by
  refine (eq_closedFormOperator_of_mem_graph_iff _ _ _ q fun x h ↦ ?_).symm
  rw [LinearPMap.mem_graph_conj_iff, mem_graph_closedFormOperator_iff]
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_symm_toLinearEquiv, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv]
  refine exists_congr fun u ↦ and_congr U.eq_symm_apply (forall_congr' fun v ↦ ?_)
  rw [← U.inner_map_map, U.apply_symm_apply]

/-- *Change of form-domain carrier.* For a continuous linear equivalence {lean}`e : V' ≃L[𝕜] V`, the
pulled-back form $`(u', v') \mapsto q(e(u'))(e(v'))` along $`j \circ e` represents the same operator
as {lean}`q` along {lean}`j`. -/
theorem closedFormOperator_comp_continuousLinearEquiv {V' : Type*} [SeminormedAddCommGroup V']
    [NormedSpace 𝕜 V'] (j : V →L[𝕜] H) (hj : Function.Injective j) (hdense : DenseRange j)
    (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (e : V' ≃L[𝕜] V) :
    closedFormOperator (j.comp (e : V' →L[𝕜] V)) (hj.comp e.injective)
        (hdense.comp e.surjective.denseRange j.continuous)
        (q.bilinearComp (e : V' →L[𝕜] V) (e : V' →L[𝕜] V)) =
      closedFormOperator j hj hdense q := by
  refine (eq_closedFormOperator_of_mem_graph_iff _ _ _ _ fun x h ↦ ?_).symm
  rw [mem_graph_closedFormOperator_iff]
  simp only [coe_comp, Function.comp_apply, bilinearComp_apply, ContinuousLinearEquiv.coe_coe]
  refine ⟨fun ⟨u, hu, hq⟩ ↦ ⟨e.symm u, by simpa using hu, fun v ↦ by simpa using hq (e v)⟩,
    fun ⟨u, hu, hq⟩ ↦ ⟨e u, hu, fun v ↦ ?_⟩⟩
  simpa using hq (e.symm v)

/-- *The form operator of an orthogonal sum.* For forms {lean}`q` along {lean}`j : V →L[𝕜] H` and
{lean}`q₂` along {lean}`j₂ : V₂ →L[𝕜] H₂`, the sum form
$`((u, u_2), (v, v_2)) \mapsto q u v + q_2 u_2 v_2` on $`V \times V_2` along
$`j \times j_2 \colon V \times V_2 \to \operatorname{WithLp}(2, H \times H_2)` represents the direct
sum $`A \oplus A_2` of the operators represented by {lean}`q` and {lean}`q₂`. -/
theorem closedFormOperator_prod {V₂ H₂ : Type*} [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (j₂ : V₂ →L[𝕜] H₂)
    (hj₂ : Function.Injective j₂) (hdense₂ : DenseRange j₂) (q₂ : V₂ →L⋆[𝕜] V₂ →L[𝕜] 𝕜) :
    closedFormOperator
        (((WithLp.prodContinuousLinearEquiv 2 𝕜 H H₂).symm : H × H₂ →L[𝕜] WithLp 2 (H × H₂)).comp
          (j.prodMap j₂))
        ((WithLp.prodContinuousLinearEquiv 2 𝕜 H H₂).symm.injective.comp (hj.prodMap hj₂))
        ((WithLp.prodContinuousLinearEquiv 2 𝕜 H H₂).symm.surjective.denseRange.comp
          (hdense.prodMap hdense₂) (WithLp.prodContinuousLinearEquiv 2 𝕜 H H₂).symm.continuous)
        (q.bilinearComp (fst 𝕜 V V₂) (fst 𝕜 V V₂) + q₂.bilinearComp (snd 𝕜 V V₂) (snd 𝕜 V V₂)) =
      (closedFormOperator j hj hdense q).withLpProdMap 2
        (closedFormOperator j₂ hj₂ hdense₂ q₂) := by
  refine (eq_closedFormOperator_of_mem_graph_iff _ _ _ _ fun x h ↦ ?_).symm
  rw [LinearPMap.mem_graph_withLpProdMap_iff, mem_graph_closedFormOperator_iff,
    mem_graph_closedFormOperator_iff]
  simp only [coe_comp, Function.comp_apply, add_apply, bilinearComp_apply, coe_fst', coe_snd',
    WithLp.prod_inner_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, coe_prodMap', Prod.forall]
  constructor
  · rintro ⟨⟨u, hu, hq⟩, ⟨u₂, hu₂, hq₂⟩⟩
    refine ⟨(u, u₂), WithLp.ofLp_injective 2 (Prod.ext hu hu₂), fun v v₂ ↦ ?_⟩
    simp [hq, hq₂]
  · rintro ⟨⟨u, u₂⟩, hu, hq⟩
    subst hu
    refine ⟨⟨u, rfl, fun v ↦ by simpa using hq v 0⟩, ⟨u₂, rfl, fun v₂ ↦ by simpa using hq 0 v₂⟩⟩

end ContinuousLinearMap
