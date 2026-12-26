/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import TauCeti.Data.Sym.Pi
public import TauCeti.Topology.Sym.Basic
import TauCeti.Topology.Homeomorph.SetCongr
import scripts.DocRoles

set_option doc.verso true

/-!
# The subspace of unordered tuples with one point in each member of a family

{name}`Sym.pi` of $`A` is the set of unordered $`n`-tuples having one point in each member of a
family $`A : \operatorname{Fin} n \to \operatorname{Set} \alpha` of subsets. This file gives it
its topology, as a subspace of the symmetric power {name}`Sym` $`\alpha\ n`: it is closed when the
members of the family are, compact when they are, and, for a pairwise disjoint family of compact
sets in a Hausdorff space, homeomorphic to the product $`\prod_i A_i` of its members.

The case to keep in mind is the torus $`T_\alpha = \alpha_1 \times \cdots \times \alpha_g
\subseteq \operatorname{Sym}^g(\Sigma)` attached to the $`g` pairwise disjoint attaching circles
of a Heegaard diagram on a surface $`\Sigma` (Ozsváth--Szabó,
_Holomorphic disks and topological invariants for closed three-manifolds_, §2.1). The circles are
compact and pairwise disjoint, so $`T_\alpha` really is an embedded $`g`-torus and not merely a
continuous image of one. The companion open-range statement, where the members of the family are
open rather than compact and the product is an open subspace, is
{name (scope := "TauCeti.Topology.Sym.Disjoint")}`Sym.isOpenEmbedding_ofFn_map`

## Main declarations

* {forward}`Sym.isClosed_pi` and {forward}`Sym.isCompact_pi`: the subspace is closed,
  respectively compact, when the members of the family are.
* {forward}`Sym.isClosedEmbedding_ofFn_subtypeVal`: for a pairwise disjoint family of compact
  sets in a Hausdorff space, the parametrization by ordered tuples is a closed embedding.
* {forward}`Sym.piHomeomorph`: the resulting homeomorphism with the product of the members.
* {forward}`Sym.isClosedEmbedding_ofFn_map`: the same parametrization through continuous
  injective maps of compact spaces with pairwise disjoint ranges.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1.
-/

public section

open Topology

namespace Sym

variable {α : Type*} [TopologicalSpace α] {n : ℕ} {A : Fin n → Set α}

/-- The parametrization of {lean}`Sym.pi A` by ordered tuples is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofFn_subtypeVal :
    Continuous fun x : ∀ i, ↥(A i) => ofFn fun i => (x i : α) :=
  continuous_ofFn.comp (continuous_pi fun i => continuous_subtypeVal.comp (continuous_apply i))

/-- The unordered tuples with one point in each member of a family of closed sets form a closed
subspace of the symmetric power: the quotient map onto a symmetric power is closed. -/
theorem isClosed_pi (hA : ∀ i, IsClosed (A i)) : IsClosed (pi A) := by
  rw [pi_eq_image_univ_pi]
  exact isClosedMap_ofFn _ (isClosed_set_pi fun i _ => hA i)

/-- The unordered tuples with one point in each member of a family of compact sets form a compact
subspace of the symmetric power. -/
theorem isCompact_pi (hA : ∀ i, IsCompact (A i)) : IsCompact (pi A) := by
  rw [pi_eq_image_univ_pi]
  exact (isCompact_univ_pi hA).image continuous_ofFn

variable [T2Space α]

/-- *The tuples with one point in each member of a pairwise disjoint family of compact sets are
an embedded product.* For the attaching circles of a Heegaard diagram this says that the torus
$`T_{\alpha}` is embedded, and closed, in the symmetric power of the surface. -/
theorem isClosedEmbedding_ofFn_subtypeVal (hA : ∀ i, IsCompact (A i))
    (h : Pairwise (Function.onFun Disjoint A)) :
    IsClosedEmbedding fun x : ∀ i, ↥(A i) => ofFn fun i => (x i : α) :=
  have (i : Fin n) : CompactSpace ↥(A i) := isCompact_iff_compactSpace.1 (hA i)
  continuous_ofFn_subtypeVal.isClosedEmbedding (ofFn_subtypeVal_injective h)

/-- *Disjoint embedded compact pieces give an embedded product.* If $`f i : X i \to \alpha` are
continuous injective maps of compact spaces into a Hausdorff space, with pairwise disjoint ranges,
then $`x \mapsto \{f_1(x_1), \ldots, f_n(x_n)\}` is a closed embedding of the product into the
symmetric power. For the parametrizations of the attaching circles of a Heegaard diagram, this is
the parametrization of the torus $`T_{\alpha}` by $`(S^1)^n`. -/
theorem isClosedEmbedding_ofFn_map {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, CompactSpace (X i)] {f : ∀ i, X i → α} (hc : ∀ i, Continuous (f i))
    (hf : ∀ i, Function.Injective (f i))
    (h : Pairwise (Function.onFun Disjoint fun i => Set.range (f i))) :
    IsClosedEmbedding fun x : ∀ i, X i => ofFn fun i => f i (x i) :=
  (continuous_ofFn.comp (continuous_pi fun i => (hc i).comp (continuous_apply i))).isClosedEmbedding
    (ofFn_map_injective f hf h)

/-- *The subspace {lean}`Sym.pi A` is the product of the members of the family*, for a pairwise
disjoint family of compact sets in a Hausdorff space: the topological refinement of
{name}`Sym.piEquiv`. -/
noncomputable def piHomeomorph (hA : ∀ i, IsCompact (A i))
    (h : Pairwise (Function.onFun Disjoint A)) : (∀ i, ↥(A i)) ≃ₜ ↥(pi A) :=
  ((isClosedEmbedding_ofFn_subtypeVal hA h).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (pi_eq_range A).symm)

/-- The homeomorphism underlying {name}`Sym.piHomeomorph` is the parametrization by ordered
tuples. -/
@[simp]
theorem coe_piHomeomorph_apply (hA : ∀ i, IsCompact (A i))
    (h : Pairwise (Function.onFun Disjoint A)) (x : ∀ i, ↥(A i)) :
    (piHomeomorph hA h x : Sym α n) = ofFn fun i => (x i : α) := by
  -- Evaluate each link of the chain through its application lemma instead of unfolding the
  -- equivalence it is built from: the application lemmas are stable under changes to those
  -- definitions, which definitional unfolding is not.
  simp only [piHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
    IsEmbedding.toHomeomorph_apply_coe]

end Sym
