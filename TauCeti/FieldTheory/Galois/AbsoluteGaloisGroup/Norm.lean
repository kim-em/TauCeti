/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.FieldTheory.Normal.Embeddings
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# The norm of a finite subextension as a product over the absolute Galois group

Let $`K` be a field, $`K^s` a separable closure, $`L/K` a finite extension and $`\sigma` from $`L`
to $`K^s`, a $`K`-algebra homomorphism, that is, a $`K`-embedding. Composing with $`\sigma`
identifies the coset space of the open subgroup $`\operatorname{Gal}(K^s/\sigma(L))` cut out by
$`\sigma` with the set of $`K`-embeddings of $`L` into $`K^s`,

```
G_K ⧸ Gal(Kˢ/σ(L)) ≃ (L →ₐ[K] Kˢ),    g ↦ g ∘ σ,
```

which is {name}`TauCeti.FieldTheory.fixingSubgroupQuotientEquivAlgHom` for the normal extension
$`K^s / K`. Under that identification the classical formula "the norm is the product of the
conjugates" becomes a product over a system $`t` of coset representatives:

```
algebraMap K Kˢ (N_{L/K} b) = ∏ u : G_K ⧸ Gal(Kˢ/σ(L)), t u (σ b).
```

This is the shape in which the norm of a finite extension meets the cohomology of $`G_K`, where a
sum $`x \mapsto \sum_u t(u) \cdot x` over a transversal is the standard degree-zero corestriction:
on units of $`K^s` fixed by $`\operatorname{Gal}(K^s/\sigma(L))`, that sum is the norm of $`L/K`.

Separability of $`L/K` is not assumed. An embedding of $`L` into a separable closure of $`K` forces
it by Mathlib's {name}`Algebra.IsSeparable.of_algHom`. Finiteness of $`L/K` is used twice: it bounds
the index of $`\operatorname{Gal}(K^s/\sigma(L))` by $`[L : K]`, so that the coset space is a finite
index set, and it is the hypothesis of Mathlib's product formula for the norm,
{name}`Algebra.norm_eq_prod_embeddings`.

The same holds relatively. For open subgroups $`W` and $`W'` of $`G_K` with fixed fields
$`E \subseteq E'`, the cosets of $`W'` in $`W` are the $`E`-embeddings of $`E'` into $`K^s`, so the
norm of $`E'/E` is the product of the translates by representatives of these cosets. This is the
form in which the norm $`x \mapsto \sum_q \tilde{q} \cdot x` (with $`\tilde{q}` the representative
{name}`Quotient.out` of $`q`) between the levels of $`W'` and $`W` of a discrete $`G_K`-module is
compared with the norm of the extension $`E'/E`.

## Main results

* {forward}`TauCeti.algebraMap_norm_eq_prod_transversal`: the norm of $`L/K` is the product of the
  conjugates of $`\sigma`, indexed by a transversal of $`\operatorname{Gal}(K^s/\sigma(L))`.
* {forward}`TauCeti.algebraMap_norm_eq_prod_algHom`: the norm of a finite separable $`L/K` is the
  product of the images under all $`K`-embeddings of $`L` into $`K^s`.
* {forward}`TauCeti.coe_norm_eq_prod_quotient_out`: the norm of $`E'/E` is the product of the
  translates by representatives of the cosets of $`W'` in $`W`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Ch. I §5, where
  the degree-zero corestriction along a finite extension of fields is the norm.
-/

public section

noncomputable section

namespace TauCeti

open IntermediateField

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K)

include σ

variable [FiniteDimensional K L]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- *The norm of $`L/K` is the product of the conjugates of {lean}`σ`* (NSW, Ch. I §5): for any
system {lean}`t` of representatives of the cosets of $`\operatorname{Gal}(K^s/\sigma(L))`, the image
of $`N_{L/K} b` in $`K^s` is {lean}`∏ u, t u (σ b)`. -/
theorem algebraMap_norm_eq_prod_transversal
    (t : AbsoluteGaloisGroup K ⧸ σ.fieldRange.fixingSubgroup → AbsoluteGaloisGroup K)
    (ht : ∀ u, (QuotientGroup.mk (t u) :
      AbsoluteGaloisGroup K ⧸ σ.fieldRange.fixingSubgroup) = u) (b : L) :
    algebraMap K (SeparableClosure K) (Algebra.norm K b) = ∏ u, t u (σ b) := by
  have := Algebra.IsSeparable.of_algHom K (SeparableClosure K) σ
  have hsplits : ∀ x : L, ((minpoly K x).map
      (algebraMap K (SeparableClosure K))).Splits := fun x =>
    IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable K x)
  refine (algebraMap (SeparableClosure K) (AlgebraicClosure K)).injective ?_
  rw [map_prod, ← IsScalarTower.algebraMap_apply K (SeparableClosure K) (AlgebraicClosure K),
    Algebra.norm_eq_prod_embeddings (K := K) (L := L) (E := AlgebraicClosure K) b]
  refine (Fintype.prod_equiv ((FieldTheory.fixingSubgroupQuotientEquivAlgHom σ).trans
    (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (AlgebraicClosure K) (SeparableClosure K)
      hsplits)) _ _ fun u => ?_).symm
  have hu : FieldTheory.fixingSubgroupQuotientEquivAlgHom σ u = (t u).toAlgHom.comp σ := by
    conv_lhs => rw [← ht u]
    rw [FieldTheory.fixingSubgroupQuotientEquivAlgHom_mk]
  rw [Equiv.trans_apply, hu, Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits_apply_apply,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]

omit σ in
/-- *The norm of a finite separable extension is the product of its conjugates in $`K^s`*: the image
of $`N_{L/K} b` in $`K^s` is the product of $`\tau b` over all {lean}`K`-embeddings $`\tau` in
{lean}`L →ₐ[K] SeparableClosure K`. This is Mathlib's {name}`Algebra.norm_eq_prod_embeddings` with
the separable closure of {lean}`K` in place of an algebraically closed field. -/
theorem algebraMap_norm_eq_prod_algHom [Algebra.IsSeparable K L] (b : L) :
    algebraMap K (SeparableClosure K) (Algebra.norm K b) =
      ∏ τ : L →ₐ[K] SeparableClosure K, τ b := by
  let σ : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  rw [algebraMap_norm_eq_prod_transversal K L σ Quotient.out (fun u ↦ QuotientGroup.out_eq' u) b]
  refine Fintype.prod_equiv (FieldTheory.fixingSubgroupQuotientEquivAlgHom σ) _ _ fun u ↦ ?_
  conv_rhs => rw [← QuotientGroup.out_eq' u, FieldTheory.fixingSubgroupQuotientEquivAlgHom_mk]
  rfl

section Relative

variable {K} {E E' : IntermediateField K (SeparableClosure K)} [Algebra E E']
  [IsScalarTower E E' (SeparableClosure K)]
  {W W' : OpenSubgroup (AbsoluteGaloisGroup K)}

omit σ [FiniteDimensional K L] in
/-- *The relative norm of $`E'/E` is the product of the conjugates over $`G_E`*: if {lean}`W` and
{lean}`W'` are open subgroups of $`G_K` with fixed fields $`E \subseteq E'`, then the norm
$`N_{E'/E} x`, read in $`K^s`, is the product of the translates of {lean}`x` by representatives of
the cosets of {lean}`W'` in {lean}`W`. The extension $`E'/E` need not be normal. -/
theorem coe_norm_eq_prod_quotient_out (hW : fixedField W.toSubgroup = E)
    (hW' : fixedField W'.toSubgroup = E') (x : E') :
    ((Algebra.norm E x : E) : SeparableClosure K) =
      ∏ q : W.toSubgroup ⧸ W'.toSubgroup.subgroupOf W.toSubgroup,
        (q.out : AbsoluteGaloisGroup K) (x : SeparableClosure K) := by
  -- `E'` is finite over `K`, and `K ⊆ E ⊆ E'` is a tower inside `Kˢ`, so `E'/E` is finite.
  have : FiniteDimensional K E' := by
    rw [← hW']
    infer_instance
  have : IsScalarTower K E E' := .of_algebraMap_eq fun x ↦
    (algebraMap E' (SeparableClosure K)).injective
    (by rw [← IsScalarTower.algebraMap_apply E E' (SeparableClosure K) (algebraMap K E x),
      ← IsScalarTower.algebraMap_apply K E (SeparableClosure K) x,
      ← IsScalarTower.algebraMap_apply K E' (SeparableClosure K) x])
  have : FiniteDimensional E E' := Module.Finite.of_restrictScalars_finite K E E'
  let φ := IsScalarTower.toAlgHom E E' (SeparableClosure K)
  have : IsGalois E (SeparableClosure K) := IsGalois.tower_top_of_isGalois K E _
  have := Algebra.IsSeparable.of_algHom E (SeparableClosure K) φ
  have hsplits : ∀ y : E', ((minpoly E y).map (algebraMap E (SeparableClosure K))).Splits :=
    fun y => IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable E y)
  -- `W` is `Gal(Kˢ/E)`, and under this identification `W'` is the subgroup fixing `φ(E') = E'`.
  let e : W.toSubgroup ≃* (SeparableClosure K ≃ₐ[E] SeparableClosure K) :=
    (MulEquiv.subgroupCongr (toSubgroup_eq_fixingSubgroup_of_fixedField_eq hW)).trans
      E.fixingSubgroupEquiv
  have he (g : W.toSubgroup) (y : SeparableClosure K) : e g y = (g : AbsoluteGaloisGroup K) y := by
    rw [MulEquiv.trans_apply, IntermediateField.coe_fixingSubgroupEquiv_apply,
      MulEquiv.subgroupCongr_apply]
  have hmem (g : W.toSubgroup) :
      g ∈ W'.toSubgroup.subgroupOf W.toSubgroup ↔ e g ∈ φ.fieldRange.fixingSubgroup := by
    rw [Subgroup.mem_subgroupOf, toSubgroup_eq_fixingSubgroup_of_fixedField_eq hW',
      IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun h ↦ ?_, fun h y hy ↦ h y ⟨⟨y, hy⟩, rfl⟩⟩
    rintro _ ⟨y, rfl⟩
    exact h _ y.property
  -- The cosets of `W'` in `W` are the `E`-embeddings of `E'` in `Kˢ`, and those in an algebraic
  -- closure of `Kˢ`.
  let f : W.toSubgroup ⧸ W'.toSubgroup.subgroupOf W.toSubgroup ≃
      (E' →ₐ[E] AlgebraicClosure (SeparableClosure K)) := (Quotient.congr e.toEquiv fun a b ↦ by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, hmem, map_mul, map_inv]
      -- `e.toEquiv` is `e` as a function.
      rfl).trans
    ((FieldTheory.fixingSubgroupQuotientEquivAlgHom φ).trans
      (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (AlgebraicClosure (SeparableClosure K))
        (SeparableClosure K) hsplits))
  refine (algebraMap (SeparableClosure K) (AlgebraicClosure (SeparableClosure K))).injective ?_
  rw [map_prod, ← IntermediateField.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply E (SeparableClosure K),
    Algebra.norm_eq_prod_embeddings (K := E) (L := E') (E := AlgebraicClosure (SeparableClosure K))]
  refine (Fintype.prod_equiv f _ _ fun q ↦ ?_).symm
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  -- `f` sends the coset of `g` to the embedding `e g ∘ φ`, read in the algebraic closure; the
  -- first step, the coset of `g` to the coset of `e g`, is `Quotient.congr` on a representative,
  -- and `e g` acts on `Kˢ` as `g` by `he`.
  rw [Equiv.trans_apply, Equiv.trans_apply,
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits_apply_apply]
  exact congrArg (algebraMap _ _) ((congrArg (· x)
    (FieldTheory.fixingSubgroupQuotientEquivAlgHom_mk φ (e q.out))).trans (he q.out x)).symm

end Relative

end TauCeti
