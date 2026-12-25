/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.NormTrace.Pi
import TauCeti.RingTheory.TensorProduct.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The adele norm is the norm of the base change

Let $`L / K` be an extension of number fields. The adele ring $`\mathbb{A}_L` is the base change
$`\mathbb{A}_K \otimes_{K} L` ({name}`TauCeti.GlobalNumberFields.adeleBaseChangeAlgEquiv`), a free
$`\mathbb{A}_K`-algebra of rank $`[L : K]`, so it has an algebra norm
$`N_{\mathbb{A}_K \otimes L / \mathbb{A}_K}`. This file proves that this norm is the adele norm
$`N_{L/K} : \mathbb{A}_L \to \mathbb{A}_K` ({name}`TauCeti.GlobalNumberFields.adeleNorm`), defined
place by place as $`\prod_{w \mid v} N_{L_w/K_v}`, and likewise for the finite and infinite adeles.

At a place $`v` of $`K`, evaluation at $`v` carries the algebra norm of
$`\mathbb{A}_K \otimes_{K} L` to that of $`K_v \otimes_{K} L`
({name}`TauCeti.Algebra.norm_rTensor`), and the semilocal isomorphism
$`K_v \otimes_{K} L \simeq \prod_{w \mid v} L_w` turns the latter into the product of the local
norms.

As an algebra norm, the adele norm commutes with transport along ring automorphisms of $`K` and $`L`
compatible with $`K \to L` ({name}`Algebra.norm_eq_of_equiv_equiv`); for CM fields this says that
the norm commutes with complex conjugation.

## Main results

* {forward}`TauCeti.GlobalNumberFields.finiteAdeleNorm_finiteAdeleBaseChangeAlgEquiv`: for
  $`s \in \mathbb{A}_{K,f} \otimes_{K} L`, the finite adele norm of its image in $`\mathbb{A}_{L,f}`
  is the algebra norm of $`s`.
* {forward}`TauCeti.GlobalNumberFields.infiniteAdeleNorm_infiniteAdeleBaseChangeAlgEquiv`: the same
  for the infinite adeles.
* {forward}`TauCeti.GlobalNumberFields.adeleNorm_adeleBaseChangeAlgEquiv`: the same for the adeles.
* {forward}`TauCeti.GlobalNumberFields.adeleNorm_eq_algebraNorm`: the adele norm is the algebra norm
  of $`\mathbb{A}_L` over $`\mathbb{A}_K`.
* {forward}`TauCeti.GlobalNumberFields.adeleNorm_adeleEquiv`: $`N_{L/K}(f a) = e (N_{L/K} a)` for
  ring automorphisms $`e` of $`K` and $`f` of $`L` compatible with $`K \to L`.

## Attribution

For CM fields and finite adeles,
{forward (full := TauCeti.GlobalNumberFields.adeleNorm_adeleEquiv)}`adeleNorm_adeleEquiv` is the
source's lemma on the adele norm of the star map in
[grh/src/Lib/Adelic/Adeles/IdeleModulus.lean][IdeleModulus] of grh-lean
(https://github.com/lsernau/grh-lean, revision [72fead1][grhlean-72fead1], Apache 2.0, Copyright
2026 Anthropic, PBC), proved there through the same {name}`Algebra.norm_eq_of_equiv_equiv`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter II, (8.4), and Chapter VI, §2.

[IdeleModulus]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Adeles/IdeleModulus.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section
noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct AdeleExtension InfiniteAdeleExtension FiniteAdeleExtension
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.GlobalNumberFields

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

attribute [local instance] Fintype.ofFinite in
/-- *The finite adele norm is the norm of the base change.* For
$`s \in \mathbb{A}_{K,f} \otimes_{K} L`, the finite adele norm of the image of {lean}`s` in
$`\mathbb{A}_{L,f}` is the norm of {lean}`s` over $`\mathbb{A}_{K,f}`. -/
theorem finiteAdeleNorm_finiteAdeleBaseChangeAlgEquiv (s : FiniteAdeleRing (𝓞 K) K ⊗[K] L) :
    finiteAdeleNorm K L (finiteAdeleBaseChangeAlgEquiv K L s) =
      Algebra.norm (FiniteAdeleRing (𝓞 K) K) s := by
  refine FiniteAdeleRing.ext K fun v ↦ ?_
  have h := Algebra.norm_rTensor (B := L)
    (FiniteAdeleRing.proj K v : FiniteAdeleRing (𝓞 K) K →ₐ[K] v.adicCompletion K) s
  rw [finiteAdeleNorm_apply, finprod_eq_prod_of_fintype]
  refine Eq.trans ?_ (h.trans (FiniteAdeleRing.proj_apply ..))
  rw [v.norm_eq_prod_norm_adicCompletionSemilocalEquiv (B := 𝓞 L)]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [v.coe_adicCompletionSemilocalEquiv, coe_finiteAdeleBaseChangeAlgEquiv,
    finiteAdeleBaseChangeHom_apply]
  -- `Algebra.TensorProduct.rTensor L f` abbreviates `map f (.id K L)`, whose underlying linear
  -- map is `TensorProduct.map f.toLinearMap LinearMap.id` by definition.
  rfl

attribute [local instance] Fintype.ofFinite in
/-- *The infinite adele norm is the norm of the base change.* For $`s \in K_{\infty} \otimes_{K} L`,
the infinite adele norm of the image of {lean}`s` in $`L_{\infty}` is the norm of {lean}`s` over
$`K_{\infty}`. -/
theorem infiniteAdeleNorm_infiniteAdeleBaseChangeAlgEquiv (s : InfiniteAdeleRing K ⊗[K] L) :
    infiniteAdeleNorm K L (infiniteAdeleBaseChangeAlgEquiv K L s) =
      Algebra.norm (InfiniteAdeleRing K) s := by
  funext v
  -- `infiniteAdeleBaseChangeEquiv_apply_of_liesOver` computes the components of the continuous
  -- comparison, which needs module topologies on the tensor products; equip them with these.
  let : TopologicalSpace (InfiniteAdeleRing K ⊗[K] L) := moduleTopology (InfiniteAdeleRing K) _
  have : IsModuleTopology (InfiniteAdeleRing K) (InfiniteAdeleRing K ⊗[K] L) := ⟨rfl⟩
  let : TopologicalSpace (v.Completion ⊗[K] L) := moduleTopology v.Completion _
  have : IsModuleTopology v.Completion (v.Completion ⊗[K] L) := ⟨rfl⟩
  have h := Algebra.norm_rTensor (B := L)
    (Pi.evalAlgHom K (fun v' : InfinitePlace K ↦ v'.Completion) v) s
  rw [infiniteAdeleNorm_apply, finprod_eq_prod_of_fintype]
  refine Eq.trans ?_ (h.trans (Pi.evalAlgHom_apply ..))
  rw [← Algebra.norm_eq_of_algEquiv (infiniteSemilocalContinuousEquiv L v).toAlgEquiv,
    Algebra.norm_pi]
  refine Finset.prod_congr rfl fun w _ ↦ congrArg _ ?_
  rw [← infiniteAdeleBaseChangeEquiv_toAlgEquiv K L, ContinuousAlgEquiv.coe_toAlgEquiv,
    infiniteAdeleBaseChangeEquiv_apply_of_liesOver K L v s w, ContinuousAlgEquiv.coe_toAlgEquiv]

/-- *The adele norm is the norm of the base change.* For $`s \in \mathbb{A}_K \otimes_{K} L`, the
adele norm of the image of {lean}`s` in $`\mathbb{A}_L` is the norm of {lean}`s` over
$`\mathbb{A}_K`. -/
theorem adeleNorm_adeleBaseChangeAlgEquiv (s : AdeleRing (𝓞 K) K ⊗[K] L) :
    adeleNorm K L (adeleBaseChangeAlgEquiv K L s) = Algebra.norm (AdeleRing (𝓞 K) K) s := by
  rw [adeleBaseChangeAlgEquiv_apply_prod, ← Algebra.TensorProduct.prodLeft_toLinearEquiv (S := K),
    AlgEquiv.toLinearEquiv_apply]
  refine Prod.ext ?_ ?_
  · rw [adeleNorm_fst, infiniteAdeleNorm_infiniteAdeleBaseChangeAlgEquiv,
      Algebra.TensorProduct.prodLeft_apply_fst, Algebra.norm_rTensor]
    -- The `simp` lemma `AlgHom.fst_apply` only fires on the `AdeleRing` synonym when instantiated.
    exact AlgHom.fst_apply (R := K) _
  · rw [adeleNorm_snd, finiteAdeleNorm_finiteAdeleBaseChangeAlgEquiv,
      Algebra.TensorProduct.prodLeft_apply_snd, Algebra.norm_rTensor]
    exact AlgHom.snd_apply (R := K) _

/-- *The adele norm is an algebra norm.* The adele norm $`\mathbb{A}_L \to \mathbb{A}_K` is the
algebra norm of $`\mathbb{A}_L` over $`\mathbb{A}_K` for the algebra structure given by the
extension of adeles. -/
theorem adeleNorm_eq_algebraNorm (a : AdeleRing (𝓞 L) L) :
    adeleNorm K L a = Algebra.norm (AdeleRing (𝓞 K) K) a := by
  rw [← Algebra.norm_eq_of_algEquiv (adeleBaseChangeAlgEquiv K L).symm,
    ← adeleNorm_adeleBaseChangeAlgEquiv, AlgEquiv.apply_symm_apply]

/-- *The adele norm commutes with compatible automorphisms.* If ring automorphisms {lean}`e` of
{lean}`K` and {lean}`f` of {lean}`L` are compatible with $`K \to L`, then
$`N_{L/K}(f a) = e (N_{L/K} a)` for every adele {lean}`a` of {lean}`L`, where {lean}`e` and
{lean}`f` act on adeles by transport ({name}`TauCeti.GlobalNumberFields.adeleEquiv`). -/
theorem adeleNorm_adeleEquiv {e : K ≃+* K} {f : L ≃+* L}
    (hef : ∀ x, f (algebraMap K L x) = algebraMap K L (e x)) (a : AdeleRing (𝓞 L) L) :
    adeleNorm K L (adeleEquiv L L f a) = adeleEquiv K K e (adeleNorm K L a) := by
  rw [adeleNorm_eq_algebraNorm, adeleNorm_eq_algebraNorm,
    Algebra.norm_eq_of_equiv_equiv (adeleEquiv K K e) (adeleEquiv L L f) ?_ a,
    RingEquiv.apply_symm_apply]
  ext b
  simp only [RingHom.comp_apply, algebraMap_adeleExtensionAlgebra, RingHom.coe_coe,
    adeleEquiv_adeleExtension K L hef]

end TauCeti.GlobalNumberFields
