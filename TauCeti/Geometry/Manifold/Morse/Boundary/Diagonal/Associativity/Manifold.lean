/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Transverse
-- Private: used only inside proofs.
import TauCeti.Geometry.Manifold.LinearSlice
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.TangentCone.Preimage
import TauCeti.Geometry.Manifold.TangentCone.Prod
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Quotient.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Tree slices are manifolds away from length zero

Let $`f_0`, $`f_1`, $`f_2`, $`f_3`, $`g` and $`g'` be Morse functions on a compact boundaryless
manifold $`M` of dimension $`n`, with pseudo-gradients $`X_0`, $`X_1`, $`X_2`, $`X_3`, $`Y` and
$`Y'` adapted to them. The metric flow trees with one root and three leaves from $`p` to $`q`, $`r`
and $`s` are recorded by their signed internal length $`t` and their root vertex $`v`, as the points
$`(t, v)` of the tree slice {name}`TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`. This file shows
that, for Morse–Smale trees ({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`), the trees of
nonzero length form a $`C^1` manifold of dimension
$`\operatorname{ind}(p) - \operatorname{ind}(q) - \operatorname{ind}(r) - \operatorname{ind}(s) + 1`.
When
$`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r) + \operatorname{ind}(s)`
this is the one-dimensional space of trees whose ends, the broken trees, count the defects of the
associativity homotopy of the Morse cup product.

*Transverse tree maps.* A tree of either shape is a point $`x = (t, v)` of $`\mathbb{R} \times M`
with $`v \in A \cap B` and $`\Phi x \in C \cap C'`, for four sets $`A`, $`B`, $`C` and $`C'` of $`M`
and a map $`\Phi : \mathbb{R} \times M \to M` carrying the root vertex to the inner vertex. The
*tree tangent space* {forward}`TauCeti.treeTangent` at $`x` consists of the vectors $`(\tau, w)` of
$`\mathbb{R} \times E` with $`w` tangent to $`A` and $`B` at $`v` and with $`d\Phi(\tau, w)` tangent
to $`C` and $`C'` at $`\Phi x`. When the tree map $`(t, v) \mapsto (v, v, \Phi (t, v), \Phi (t, v))`
is transverse to $`A \times B \times C \times C'` with a moving length
({name}`TauCeti.IsTreeTransverseAt`), then

* $`A` and $`B` are transverse at $`v`, and $`C` and $`C'` at $`\Phi x`
  ({forward}`TauCeti.IsTreeTransverseAt.span_mtangentConeAt_sup_eq_top_root`,
  {forward}`TauCeti.IsTreeTransverseAt.span_mtangentConeAt_sup_eq_top_inner`), and the derivative of
  $`\Phi` carries $`\mathbb{R} \times (T A \cap T B)` onto a subspace transverse to $`T C \cap T C'`
  ({forward}`TauCeti.IsTreeTransverseAt.map_sup_inf_eq_top`);
* the tree tangent space has dimension $`1 + n` minus the codimensions of the four tangent spaces
  ({forward}`TauCeti.IsTreeTransverseAt.finrank_treeTangent_add`), being the kernel of the
  derivative of the tree map followed by the quotient by the product of the tangent spaces, which is
  onto;
* if moreover $`\Phi` is $`C^1` and the four sets are flattened by charts near the tree, then the
  set of trees is the cut of $`\mathbb{R} \times (A \cap B)` by the preimage of $`C \cap C'` under
  $`\Phi`, a transverse preimage, so a chart of the maximal atlas of $`\mathbb{R} \times M` flattens
  it onto the tree tangent space ({forward}`TauCeti.IsTreeTransverseAt.exists_isSliceChart`), whose
  span of tangent vectors is that tangent space
  ({forward}`TauCeti.IsTreeTransverseAt.span_mtangentConeAt_eq_treeTangent`).

If instead the tree map of {name}`Prod.snd` is transverse at $`x` with a fixed length and the
codimensions of the four tangent spaces at $`v` add up to $`n`, then these tangent spaces meet in
$`0`, so for a map $`\Phi` with $`\Phi x = v` whose derivative is the identity on $`0 \times E`, no
nonzero vector of the tree tangent space at $`x` has length component $`0`
({forward}`TauCeti.IsTreeTransverseAt.eq_zero_of_zero_mk_mem_treeTangent`).

*Morse trees.* For trees of negative length the tree map is that of $`(t, v) \mapsto \Phi_Y^{-t}(v)`
with $`A = W^u_{X_0}(p)`, $`B = W^s_{X_3}(s)`, $`C = W^s_{X_1}(q)` and $`C' = W^s_{X_2}(r)`; for
trees of positive length that of $`(t, v) \mapsto \Phi_{Y'}^t(v)` with $`A = W^u_{X_0}(p)`,
$`B = W^s_{X_1}(q)`, $`C = W^s_{X_2}(r)` and $`C' = W^s_{X_3}(s)`. Unstable and stable manifolds are
flattened by slice charts, so near each tree of nonzero length the tree slice, cut by the open
half-space of lengths of that sign, is flattened by a chart onto its tree tangent space, of
dimension
$`\operatorname{ind}(p) - \operatorname{ind}(q) - \operatorname{ind}(r) - \operatorname{ind}(s) + 1`
({forward}`TauCeti.IsAdaptedPseudoGradient.exists_isSliceChart_morseTree`). Hence the trees of
nonzero length form a $`C^1` manifold of that dimension with a $`C^1` inclusion into
$`\mathbb{R} \times M`
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.exists_morseTreeSlice_fst_ne_zero_isManifold`).

The trees of length zero, where the two shapes meet at a four-valent vertex, are treated in
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.ZeroLength`; the
broken trees compactifying the tree slice are not treated here.

The cut of $`\mathbb{R} \times (A \cap B)` by a transverse preimage follows the parametrized
intersections of
{module -checked}`TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Manifold`, with
$`\mathbb{R} \times W^u` replaced by $`\mathbb{R} \times (A \cap B)` and $`W^s` by $`C \cap C'`. In
the namespace {name}`TauCeti.IsAdaptedPseudoGradient`, its slice charts and tangent space adapt
{name (scope := "TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Manifold")}`TauCeti.IsAdaptedPseudoGradient.exists_isSliceChart_univ_prod_unstableSet_inter_preimage_stableSet`
and
{name (scope := "TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Manifold")}`TauCeti.IsAdaptedPseudoGradient.span_mtangentConeAt_univ_prod_unstableSet_inter_preimage_stableSet`,
and the manifold structure on the trees of nonzero length, from charts restricted to open
half-spaces of lengths, adapts
{name (scope := "TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Manifold")}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.exists_parametrizedPairSlice_fst_mem_Ioo_isManifold`.
Both cuts are instances of
{name}`TauCeti.exists_isSliceChart_inter_preimage_and_span_mtangentConeAt_eq_prod`.

## Main declarations

* {forward}`TauCeti.treeTangent`: the tangent space of a set of trees.
* {forward}`TauCeti.IsTreeTransverseAt.finrank_treeTangent_add`: its dimension at a transverse tree.
* {forward}`TauCeti.IsTreeTransverseAt.eq_zero_of_zero_mk_mem_treeTangent`: at a four-valent vertex
  in general position, tree tangent vectors change the length.
* {forward}`TauCeti.IsTreeTransverseAt.exists_isSliceChart`,
  {forward}`TauCeti.IsTreeTransverseAt.span_mtangentConeAt_eq_treeTangent`: slice charts and the
  tangent space of a set of trees at a transverse tree.
* {forward}`TauCeti.IsAdaptedPseudoGradient.exists_isSliceChart_morseTree`: slice charts of a set of
  Morse trees, flattening it onto its tangent space, of dimension
  $`\operatorname{ind}(a) - \operatorname{ind}(b) - \operatorname{ind}(c) - \operatorname{ind}(d) + 1`.
* {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.exists_morseTreeSlice_fst_ne_zero_isManifold`:
  the trees of nonzero length of a tree slice form a manifold of the expected dimension.

## References

* K. Fukaya, _Morse homotopy, A∞-category, and Floer homologies_, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (flow trees for several Morse
  functions and their moduli spaces).
* S. Mescher, _Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology_,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (moduli spaces of metric trees with
  three leaves as manifolds of the expected dimension, by transversality).
* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 6 (transverse preimages and intersections are submanifolds).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### The tangent space of a set of trees -/

section TreeTangent

variable {Φ : ℝ × M → M} {P : Submodule ℝ ℝ} {A B C C' : Set M} {x : ℝ × M}

variable (E) in
/-- *The tangent space of a set of trees* at $`x = (t, v)`: the vectors $`(\tau, w)` of
$`\mathbb{R} \times E` with $`w` tangent to {lean}`A` and to {lean}`B` at $`v`, whose image under
the derivative of {lean}`Φ` at {lean}`x` is tangent to {lean}`C` and to {lean}`C'` at {lean}`Φ x`.
At a tree where the tree map is transverse it is the tangent space of the set of trees, points $`y`
with second component $`y_2` in $`A \cap B` and $`\Phi y \in C \cap C'`
({forward}`TauCeti.IsTreeTransverseAt.span_mtangentConeAt_eq_treeTangent`). -/
noncomputable def treeTangent (Φ : ℝ × M → M) (A B C C' : Set M) (x : ℝ × M) :
    Submodule ℝ (ℝ × E) :=
  (⊤ : Submodule ℝ ℝ).prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2) ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) ⊓
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x)) ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x))).comap
      ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap : ℝ × E →ₗ[ℝ] E)

/-- The tree tangent space is the intersection of $`\mathbb{R} \times (T A \cap T B)` with the
preimage of $`T C \cap T C'` under the derivative of {lean}`Φ`. -/
theorem treeTangent_def (Φ : ℝ × M → M) (A B C C' : Set M) (x : ℝ × M) :
    treeTangent E Φ A B C C' x =
      (⊤ : Submodule ℝ ℝ).prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2) ⊓
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) ⊓
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x)) ⊓
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x))).comap
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap : ℝ × E →ₗ[ℝ] E) :=
  (rfl)

/-- Membership in the tree tangent space. -/
@[simp]
theorem mem_treeTangent {v : ℝ × E} :
    v ∈ treeTangent E Φ A B C C' x ↔
      v.2 ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2) ∧
        v.2 ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2) ∧
        mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x v ∈
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x)) ∧
        mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x v ∈
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x)) := by
  rw [treeTangent_def]
  simp only [Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_top, true_and, and_assoc]
  -- Membership in the preimage of `T C ∩ T C'` is membership of the image in both.
  exact Iff.rfl

/-- *The root sets of a transverse tree map are transverse.* If the tree map is transverse at
$`x = (t, v)` to $`A \times B \times C \times C'`, then the tangent spaces of {lean}`A` and
{lean}`B` at $`v` span {lean}`E`. -/
theorem IsTreeTransverseAt.span_mtangentConeAt_sup_eq_top_root
    (h : IsTreeTransverseAt E Φ P A B C C' x) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2) = ⊤ := by
  refine eq_top_iff.2 fun e _ ↦ ?_
  -- Write `(e, 0, 0, 0)` as the image of a vector under the derivative of the tree map plus a
  -- vector of the product of the tangent spaces: then `e` is the difference of the first two
  -- tangent components.
  have hmem : ((e, 0, 0, 0) : E × E × E × E) ∈ (⊤ : Submodule ℝ (E × E × E × E)) := trivial
  rw [← isTreeTransverseAt_iff.1 h] at hmem
  obtain ⟨_, ⟨w, -, rfl⟩, z, hz, hwz⟩ := Submodule.mem_sup.1 hmem
  simp only [Submodule.mem_prod] at hz
  have h₁ : w.2 + z.1 = e := congrArg Prod.fst hwz
  have h₂ : w.2 + z.2.1 = 0 := congrArg (fun u ↦ u.2.1) hwz
  rw [← h₁, eq_neg_of_add_eq_zero_left h₂]
  exact add_mem (Submodule.mem_sup_right (neg_mem hz.2.1)) (Submodule.mem_sup_left hz.1)

/-- *The inner sets of a transverse tree map are transverse.* If the tree map is transverse at
{lean}`x` to $`A \times B \times C \times C'`, then the tangent spaces of {lean}`C` and {lean}`C'`
at {lean}`Φ x` span {lean}`E`. -/
theorem IsTreeTransverseAt.span_mtangentConeAt_sup_eq_top_inner
    (h : IsTreeTransverseAt E Φ P A B C C' x) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x)) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x)) = ⊤ := by
  refine eq_top_iff.2 fun e _ ↦ ?_
  -- The derivative of `Φ`, read as a linear map of the model spaces.
  set d : ℝ × E →ₗ[ℝ] E := (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap
  -- Write `(0, 0, e, 0)` through the transversality: `e` is the difference of the last two tangent
  -- components.
  have hmem : ((0, 0, e, 0) : E × E × E × E) ∈ (⊤ : Submodule ℝ (E × E × E × E)) := trivial
  rw [← isTreeTransverseAt_iff.1 h] at hmem
  obtain ⟨_, ⟨w, -, rfl⟩, z, hz, hwz⟩ := Submodule.mem_sup.1 hmem
  simp only [Submodule.mem_prod] at hz
  have h₃ : d w + z.2.2.1 = e :=
    congrArg (fun u ↦ u.2.2.1) hwz
  have h₄ : d w + z.2.2.2 = 0 :=
    congrArg (fun u ↦ u.2.2.2) hwz
  rw [← h₃, eq_neg_of_add_eq_zero_left h₄]
  exact add_mem (Submodule.mem_sup_right (neg_mem hz.2.2.2)) (Submodule.mem_sup_left hz.2.2.1)

/-- *A transverse tree map is transverse to the inner intersection.* If the tree map is transverse
at $`x = (t, v)` to $`A \times B \times C \times C'` with parameter directions {lean}`P`, then the
derivative of {lean}`Φ` carries $`P \times (T_v A \cap T_v B)` onto a subspace which, with
$`T_{\Phi x} C \cap T_{\Phi x} C'`, spans {lean}`E`. This is the transversality of {lean}`Φ`,
restricted to $`\mathbb{R} \times (A \cap B)`, to $`C \cap C'`. -/
theorem IsTreeTransverseAt.map_sup_inf_eq_top (h : IsTreeTransverseAt E Φ P A B C C' x) :
    ((P.prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2))).map
        ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap : ℝ × E →ₗ[ℝ] E) :
        Submodule ℝ E) ⊔
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x)) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x)) : Submodule ℝ E) = ⊤ := by
  refine eq_top_iff.2 fun e _ ↦ ?_
  -- The derivative of `Φ`, read as a linear map of the model spaces.
  set d : ℝ × E →ₗ[ℝ] E := (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap
  -- Write `(0, 0, e, e)` through the transversality, as the image of `w` plus a tangent vector
  -- `z`: then `w.2` is tangent to `A` and to `B`, and the last two components of `z` agree.
  have hmem : ((0, 0, e, e) : E × E × E × E) ∈ (⊤ : Submodule ℝ (E × E × E × E)) := trivial
  rw [← isTreeTransverseAt_iff.1 h] at hmem
  obtain ⟨_, ⟨w, hw, rfl⟩, z, hz, hwz⟩ := Submodule.mem_sup.1 hmem
  simp only [Submodule.mem_prod] at hz hw
  have h₁ : w.2 + z.1 = 0 := congrArg Prod.fst hwz
  have h₂ : w.2 + z.2.1 = 0 := congrArg (fun u ↦ u.2.1) hwz
  have h₃ : d w + z.2.2.1 = e :=
    congrArg (fun u ↦ u.2.2.1) hwz
  have h₄ : d w + z.2.2.2 = e :=
    congrArg (fun u ↦ u.2.2.2) hwz
  have hzz : z.2.2.1 = z.2.2.2 := add_left_cancel (h₃.trans h₄.symm)
  rw [← h₃]
  refine Submodule.add_mem_sup (Submodule.mem_map_of_mem ⟨hw.1, ?_, ?_⟩) ⟨hz.2.2.1, hzz ▸ hz.2.2.2⟩
  · rw [eq_neg_of_add_eq_zero_left h₁]
    exact neg_mem hz.1
  · rw [eq_neg_of_add_eq_zero_left h₂]
    exact neg_mem hz.2.1

variable [FiniteDimensional ℝ E]

/-- *The dimension of the tree tangent space.* If the tree map is transverse at {lean}`x` to
$`A \times B \times C \times C'` with a moving length, then the tree tangent space has dimension
$`1 + \dim E` minus the codimensions of the tangent spaces of {lean}`A` and {lean}`B` at {lean}`x.2`
and of {lean}`C` and {lean}`C'` at {lean}`Φ x`. -/
theorem IsTreeTransverseAt.finrank_treeTangent_add (h : IsTreeTransverseAt E Φ ⊤ A B C C' x) :
    Module.finrank ℝ (treeTangent E Φ A B C C' x) +
        (Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2)) +
          Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) +
          Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x))) +
          Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x)))) =
      1 + Module.finrank ℝ E := by
  -- The tree tangent space is the kernel of the derivative of the tree map followed by the
  -- quotient by the product of the tangent spaces, which is onto.
  have hrn := Submodule.finrank_inf_comap_add_finrank_quotient_of_map_sup_eq_top
    (isTreeTransverseAt_iff.1 h)
  have hker (W : Submodule ℝ (ℝ × E)) (hW : ∀ v, v ∈ W ↔ v ∈ treeTangent E Φ A B C C' x) :
      Module.finrank ℝ W = Module.finrank ℝ (treeTangent E Φ A B C C' x) := by
    rw [Submodule.ext hW]
  rw [hker _ fun v ↦ ?_, Submodule.prod_top, finrank_top, Module.finrank_prod,
    Module.finrank_self] at hrn
  · simp only [Submodule.finrank_quotient_prod] at hrn
    omega
  · simp only [Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_top, true_and,
      Submodule.mem_comap, mem_treeTangent]
    -- The derivative of the tree map sends `v` to `(v.2, v.2, dΦ v, dΦ v)`, and the coercion of
    -- `dΦ` to a linear map applies as `dΦ` does: both sides agree by unfolding these definitions.
    exact Iff.rfl

/-- *At a four-valent vertex in general position, tree tangent vectors change the length.* Let the
tree map of {name}`Prod.snd` be transverse at {lean}`x` to $`A \times B \times C \times C'` with a
fixed length, where the codimensions of the tangent spaces of the four sets at {lean}`x.2` add up to
$`\dim E`. If {lean}`Φ x = x.2` and the derivative of {lean}`Φ` at {lean}`x` is the identity on
$`0 \times E`, then a vector $`(0, w)` of the tree tangent space of {lean}`Φ` at {lean}`x` is $`0`:
the four tangent spaces meet in $`0`. -/
theorem IsTreeTransverseAt.eq_zero_of_zero_mk_mem_treeTangent
    (h : IsTreeTransverseAt E Prod.snd ⊥ A B C C' x)
    (hdim : Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' x.2)) =
      Module.finrank ℝ E)
    (hΦx : Φ x = x.2)
    (hdΦ : ∀ w : E, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x ((0 : ℝ), w) = w) {w : E}
    (hw : ((0 : ℝ), w) ∈ treeTangent E Φ A B C C' x) : w = 0 := by
  rw [mem_treeTangent, hΦx] at hw
  obtain ⟨hA, hB, hC, hC'⟩ := hw
  have := Submodule.eq_zero_of_map_sup_eq_top_of_finrank_eq (isTreeTransverseAt_iff.1 h) ?_
    (v := ((0 : ℝ), w)) ⟨by simp, trivial⟩ ?_
  · exact congrArg Prod.snd this
  · simp only [Submodule.finrank_quotient_prod]
    rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_bot, finrank_top]
    omega
  · -- The tree map of `Prod.snd` sends `(0, w)` to `(w, w, w, w)`. Its last two components lie in
    -- the tangent space at `x.2`, which is `E` only by definition, so the membership is
    -- transported along this equation rather than rewritten.
    refine (congrArg (· ∈ _) (snd_prod_snd_prod_mfderiv_prod_mfderiv_apply_zero_mk (Ψ := Prod.snd)
      (fun w ↦ mfderiv_snd_apply x ((0 : ℝ), w)) w)).mpr ?_
    exact ⟨hA, hB, hdΦ w ▸ hC, hdΦ w ▸ hC'⟩

variable [IsManifold 𝓘(ℝ, E) 1 M]

omit [TopologicalSpace M] in
/-- The set of trees is the cut of $`\mathbb{R} \times (A \cap B)` by the preimage of $`C \cap C'`
under {lean}`Φ`. -/
private theorem setOf_tree_eq (Φ : ℝ × M → M) (A B C C' : Set M) :
    {y : ℝ × M | y.2 ∈ A ∧ y.2 ∈ B ∧ Φ y ∈ C ∧ Φ y ∈ C'} = univ ×ˢ (A ∩ B) ∩ Φ ⁻¹' (C ∩ C') := by
  ext y
  simp [and_assoc]

/-- The data of the cut of $`\mathbb{R} \times (A \cap B)` by the preimage of $`C \cap C'` at a
transverse tree: slice charts of $`\mathbb{R} \times (A \cap B)` and of $`C \cap C'`, and the
tangent spaces of $`\mathbb{R} \times (A \cap B)` and $`C \cap C'`. -/
private theorem exists_cut_data (h : IsTreeTransverseAt E Φ ⊤ A B C C' x)
    (hx : x.2 ∈ A ∧ x.2 ∈ B ∧ Φ x ∈ C ∧ Φ x ∈ C')
    (hA : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) A)
    (hB : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) B)
    (hC : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C)
    (hC' : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C') :
    ∃ (L : Submodule ℝ E) (q : OpenPartialHomeomorph (ℝ × M) (ℝ × E)), x ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      IsSliceChart q (((⊤ : Submodule ℝ ℝ).prod L : Submodule ℝ (ℝ × E)) : Set (ℝ × E))
        (univ ×ˢ (A ∩ B)) ∧
      Submodule.span ℝ (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E)) (univ ×ˢ (A ∩ B)) x) =
        (⊤ : Submodule ℝ ℝ).prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2) ⊓
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) ∧
      ∃ (L' : Submodule ℝ E) (ψ : OpenPartialHomeomorph M E), Φ x ∈ ψ.source ∧
        ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart ψ (L' : Set E) (C ∩ C') ∧
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (C ∩ C') (Φ x)) =
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x)) ⊓
            Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x)) := by
  obtain ⟨_, φA, hxA, hφA, hsA⟩ := hA
  obtain ⟨_, φB, hxB, hφB, hsB⟩ := hB
  obtain ⟨_, φC, hxC, hφC, hsC⟩ := hC
  obtain ⟨_, φC', hxC', hφC', hsC'⟩ := hC'
  obtain ⟨φ, hxφ, hφ, hs, hT⟩ := exists_isSliceChart_inter_and_span_mtangentConeAt_inter_eq
    one_ne_zero hφA hφB hsA hsB hxA hxB h.span_mtangentConeAt_sup_eq_top_root
  obtain ⟨ψ, hxψ, hψ, ht, hT'⟩ := exists_isSliceChart_inter_and_span_mtangentConeAt_inter_eq
    one_ne_zero hφC hφC' hsC hsC' hxC hxC' h.span_mtangentConeAt_sup_eq_top_inner
  obtain ⟨q, hxq, hq, hqs⟩ := exists_isSliceChart_univ_prod hφ hs hxφ
  refine ⟨_, q, hxq, hq, hqs, ?_, _, ψ, hxψ, hψ, ht, hT'⟩
  rw [span_mtangentConeAt_prod (by simp) (subset_closure (s := A ∩ B) ⟨hx.1, hx.2.1⟩),
    mtangentConeAt_eq_tangentConeAt, tangentConeAt_univ, Submodule.span_univ, hT]

/-- The set of trees near a transverse tree {lean}`x` is flattened onto the tree tangent space,
which is its tangent space: the cut of $`\mathbb{R} \times (A \cap B)` by the preimage of
$`C \cap C'`. -/
private theorem IsTreeTransverseAt.exists_isSliceChart_and_span_mtangentConeAt_eq
    (h : IsTreeTransverseAt E Φ ⊤ A B C C' x)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 Φ)
    (hx : x.2 ∈ A ∧ x.2 ∈ B ∧ Φ x ∈ C ∧ Φ x ∈ C')
    (hA : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) A)
    (hB : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) B)
    (hC : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C)
    (hC' : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C') :
    (∃ q : OpenPartialHomeomorph (ℝ × M) (ℝ × E), x ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      IsSliceChart q (treeTangent E Φ A B C C' x : Set (ℝ × E))
        {y | y.2 ∈ A ∧ y.2 ∈ B ∧ Φ y ∈ C ∧ Φ y ∈ C'}) ∧
    Submodule.span ℝ (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E))
        {y | y.2 ∈ A ∧ y.2 ∈ B ∧ Φ y ∈ C ∧ Φ y ∈ C'} x) =
      treeTangent E Φ A B C C' x := by
  obtain ⟨L, q₁, hxq₁, hq₁, hs₁, hW, L', ψ, hxψ, hψ, ht, hT⟩ := exists_cut_data h hx hA hB hC hC'
  have hcut := exists_isSliceChart_inter_preimage_and_span_mtangentConeAt_eq_prod le_rfl hΦ hq₁
    hs₁ hxq₁ ⟨mem_univ _, hx.1, hx.2.1⟩ hψ ht hxψ ⟨hx.2.2.1, hx.2.2.2⟩
    (by rw [hW, hT]; exact h.map_sup_inf_eq_top)
  rwa [hW, hT, ← setOf_tree_eq, ← treeTangent_def] at hcut

/-- *Slice charts of a set of trees.* Let $`\Phi : \mathbb{R} \times M \to M` be $`C^1`, and
$`x = (t, v)` a tree, with $`v \in A \cap B` and {lean}`Φ x ∈ C ∩ C'`, where the four sets are
flattened by charts of the maximal atlas near $`v`, respectively {lean}`Φ x`. If the tree map is
transverse at {lean}`x` to $`A \times B \times C \times C'` with a moving length, then a chart of
the maximal atlas of $`\mathbb{R} \times M` flattens the set of trees, the points $`y` with second
component $`y_2` in $`A \cap B` and $`\Phi y \in C \cap C'`, near {lean}`x` onto the tree tangent
space at {lean}`x`.
-/
theorem IsTreeTransverseAt.exists_isSliceChart (h : IsTreeTransverseAt E Φ ⊤ A B C C' x)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 Φ)
    (hx : x.2 ∈ A ∧ x.2 ∈ B ∧ Φ x ∈ C ∧ Φ x ∈ C')
    (hA : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) A)
    (hB : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) B)
    (hC : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C)
    (hC' : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C') :
    ∃ q : OpenPartialHomeomorph (ℝ × M) (ℝ × E), x ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      IsSliceChart q (treeTangent E Φ A B C C' x : Set (ℝ × E))
        {y | y.2 ∈ A ∧ y.2 ∈ B ∧ Φ y ∈ C ∧ Φ y ∈ C'} := by
  exact (h.exists_isSliceChart_and_span_mtangentConeAt_eq hΦ hx hA hB hC hC').1

/-- *The tangent space of a set of trees.* Under the hypotheses of
{name}`TauCeti.IsTreeTransverseAt.exists_isSliceChart`, the tangent cone of the set of trees at
{lean}`x` spans the tree tangent space. -/
theorem IsTreeTransverseAt.span_mtangentConeAt_eq_treeTangent
    (h : IsTreeTransverseAt E Φ ⊤ A B C C' x)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 Φ)
    (hx : x.2 ∈ A ∧ x.2 ∈ B ∧ Φ x ∈ C ∧ Φ x ∈ C')
    (hA : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) A)
    (hB : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) B)
    (hC : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C)
    (hC' : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C') :
    Submodule.span ℝ (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E))
        {y | y.2 ∈ A ∧ y.2 ∈ B ∧ Φ y ∈ C ∧ Φ y ∈ C'} x) =
      treeTangent E Φ A B C C' x := by
  exact (h.exists_isSliceChart_and_span_mtangentConeAt_eq hΦ hx hA hB hC hC').2

end TreeTangent

/-! ### Trees of nonzero length form a manifold -/

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {p q r s : M} {x : ℝ × M}

/-- *Slice charts of a set of Morse trees.* Let $`\Phi : \mathbb{R} \times M \to M` be $`C^1`, and
$`x = (t, v)` a tree with $`v \in W^u_{Z_0}(a) \cap W^s_{Z_1}(b)` and
$`\Phi x \in W^s_{Z_2}(c) \cap W^s_{Z_3}(d)`, for pseudo-gradients adapted to functions {lean}`φ₀`,
{lean}`φ₁`, {lean}`φ₂` and {lean}`φ₃`, with {lean}`φ₀` Morse. If the tree map is transverse at
{lean}`x` with a moving length, then near {lean}`x` a chart of the maximal atlas of
$`\mathbb{R} \times M` flattens the set of these trees onto the tree tangent space, which is the
span of the tangent cone of the set at {lean}`x` and has dimension
$`\operatorname{ind}(a) - \operatorname{ind}(b) - \operatorname{ind}(c) - \operatorname{ind}(d) + 1`.
-/
theorem exists_isSliceChart_morseTree {φ₀ φ₁ φ₂ φ₃ : M → ℝ}
    {Z₀ Z₁ Z₂ Z₃ : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hZ₀ : IsAdaptedPseudoGradient φ₀ Z₀)
    (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁) (hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂)
    (hZ₃ : IsAdaptedPseudoGradient φ₃ Z₃) (hφ₀ : IsMorse 𝓘(ℝ, E) φ₀) {Φ : ℝ × M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 Φ) {a b c d : M}
    (hx : x.2 ∈ hZ₀.flow.unstableSet a ∧ x.2 ∈ hZ₁.flow.stableSet b ∧
      Φ x ∈ hZ₂.flow.stableSet c ∧ Φ x ∈ hZ₃.flow.stableSet d)
    (h : IsTreeTransverseAt E Φ ⊤ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
      (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) x) :
    ∃ q : OpenPartialHomeomorph (ℝ × M) (ℝ × E), x ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      IsSliceChart q (treeTangent E Φ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
          (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) x : Set (ℝ × E))
        {y | y.2 ∈ hZ₀.flow.unstableSet a ∧ y.2 ∈ hZ₁.flow.stableSet b ∧
          Φ y ∈ hZ₂.flow.stableSet c ∧ Φ y ∈ hZ₃.flow.stableSet d} ∧
      Submodule.span ℝ (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E))
          {y | y.2 ∈ hZ₀.flow.unstableSet a ∧ y.2 ∈ hZ₁.flow.stableSet b ∧
            Φ y ∈ hZ₂.flow.stableSet c ∧ Φ y ∈ hZ₃.flow.stableSet d} x) =
        treeTangent E Φ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
          (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) x ∧
      Module.finrank ℝ (treeTangent E Φ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
          (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) x) +
          manifoldMorseIndex 𝓘(ℝ, E) φ₁ b + manifoldMorseIndex 𝓘(ℝ, E) φ₂ c +
          manifoldMorseIndex 𝓘(ℝ, E) φ₃ d =
        manifoldMorseIndex 𝓘(ℝ, E) φ₀ a + 1 := by
  obtain ⟨ha, hb, hc, hd⟩ := hx
  -- Unstable and stable manifolds are flattened by charts of the maximal atlas.
  have hstable {φ : M → ℝ} {Z : (x : M) → TangentSpace 𝓘(ℝ, E) x}
      (hZ : IsAdaptedPseudoGradient φ Z) {e y : M} (hy : y ∈ hZ.flow.stableSet e) :
      ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), y ∈ φ.source ∧
        φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧
        IsSliceChart φ (L : Set E) (hZ.flow.stableSet e) := by
    obtain ⟨L, φ, -, hyφ, hφ, hs⟩ :=
      hZ.exists_isSliceChart_stableSet (hZ.mfderiv_eq_zero_of_mem_stableSet hy) hy
    exact ⟨L, φ, hyφ, IsManifold.maximalAtlas_subset_of_le (by simp) hφ, hs⟩
  have hunstable : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧
      IsSliceChart φ (L : Set E) (hZ₀.flow.unstableSet a) := by
    obtain ⟨L, φ, -, hyφ, hφ, hs⟩ :=
      hZ₀.exists_isSliceChart_unstableSet hφ₀ (hZ₀.mfderiv_eq_zero_of_mem_unstableSet ha) ha
    exact ⟨L, φ, hyφ, IsManifold.maximalAtlas_subset_of_le (by simp) hφ, hs⟩
  obtain ⟨⟨q, hxq, hq, hs⟩, hT⟩ := h.exists_isSliceChart_and_span_mtangentConeAt_eq hΦ
    ⟨ha, hb, hc, hd⟩ hunstable (hstable hZ₁ hb) (hstable hZ₂ hc) (hstable hZ₃ hd)
  refine ⟨q, hxq, hq, hs, hT, ?_⟩
  have hdim := h.finrank_treeTangent_add
  have hcodim := finrank_quotient_add_finrank_quotient_add_finrank_quotient_add hZ₀ hZ₁ hZ₂ hZ₃
    hφ₀ ha hb hc hd
  omega

namespace IsMorseSmaleTree

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}

/-- The restriction step of
{forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.exists_chart_of_fst_ne_zero`: a slice
chart onto {lean}`V` of a set {lean}`S`, restricted to an open set {lean}`O` on which {lean}`S`
agrees with the trees of nonzero length, is a chart of the maximal atlas which flattens these trees
onto {lean}`V`. -/
private theorem exists_chart_of_restr {Q : OpenPartialHomeomorph (ℝ × M) (ℝ × E)}
    {V : Submodule ℝ (ℝ × E)} {S O : Set (ℝ × M)}
    (hQ : Q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M))
    (hs : IsSliceChart Q (V : Set (ℝ × E)) S) (hO : IsOpen O) (hxQ : x ∈ Q.source) (hxO : x ∈ O)
    (hSO : ∀ y ∈ O, y ∈ {y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s | y.1 ≠ 0} ↔ y ∈ S)
    (hdim : Module.finrank ℝ V + manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s =
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1) :
    ∃ (Q : OpenPartialHomeomorph (ℝ × M) (ℝ × E)) (V : Submodule ℝ (ℝ × E)), x ∈ Q.source ∧
      Q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      (∀ y ∈ Q.source,
        y ∈ {y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s | y.1 ≠ 0} ↔ Q y ∈ V) ∧
      Module.finrank ℝ V + manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r +
          manifoldMorseIndex 𝓘(ℝ, E) f₃ s =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 := by
  refine ⟨Q.restr O, V, by rw [Q.restr_source' _ hO]; exact ⟨hxQ, hxO⟩,
    restr_mem_maximalAtlas (contDiffGroupoid 1 (𝓘(ℝ).prod 𝓘(ℝ, E))) hQ hO, fun y hy ↦ ?_,
    hdim⟩
  rw [Q.restr_source' _ hO] at hy
  rw [OpenPartialHomeomorph.restr_apply, ← SetLike.mem_coe, ← hs.mem_iff hy.1]
  exact hSO y hy.2

/-- Near a tree {lean}`x` of nonzero length, a chart of the maximal atlas of $`\mathbb{R} \times M`,
with source in the open half-space of lengths of the sign of {lean}`x.1`, flattens the trees of
nonzero length onto a subspace of dimension
$`\operatorname{ind}(p) - \operatorname{ind}(q) - \operatorname{ind}(r) - \operatorname{ind}(s) + 1`.
-/
private theorem exists_chart_of_fst_ne_zero (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (hx₀ : x.1 ≠ 0) :
    ∃ (Q : OpenPartialHomeomorph (ℝ × M) (ℝ × E)) (V : Submodule ℝ (ℝ × E)), x ∈ Q.source ∧
      Q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      (∀ y ∈ Q.source,
        y ∈ {y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s | y.1 ≠ 0} ↔ Q y ∈ V) ∧
      Module.finrank ℝ V + manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r +
          manifoldMorseIndex 𝓘(ℝ, E) f₃ s =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 := by
  rcases hx₀.lt_or_gt with ht | ht
  · -- A tree of negative length: restrict a slice chart of the trees of the first shape to the
    -- open half-space of negative lengths, where the tree slice consists of these trees.
    obtain ⟨Q, hxQ, hQ, hs, -, hdim⟩ := exists_isSliceChart_morseTree hX₀ hX₃ hX₁ hX₂ hf₀
      ((hY.contMDiff_flow_uncurry.comp ((contMDiff_fst.neg).prodMk contMDiff_snd)).of_le
        (by simp))
      ((hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' ht.le).1 hx)
      (h.isTreeTransverseAt_of_fst_neg hx ht)
    refine exists_chart_of_restr hQ hs (isOpen_Iio.prod isOpen_univ) hxQ ⟨ht, mem_univ _⟩
      (fun ⟨t, v⟩ hy ↦ ?_) (by omega)
    obtain ⟨ht' : t < 0, -⟩ := hy
    rw [mem_sep_iff, hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' ht'.le]
    exact and_iff_left ht'.ne
  · -- A tree of positive length: restrict a slice chart of the trees of the second shape to the
    -- open half-space of positive lengths.
    obtain ⟨Q, hxQ, hQ, hs, -, hdim⟩ := exists_isSliceChart_morseTree hX₀ hX₁ hX₂ hX₃ hf₀
      (hY'.contMDiff_flow_uncurry.of_le (by simp))
      ((hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' ht.le).1 hx)
      (h.isTreeTransverseAt_of_fst_pos hx ht)
    refine exists_chart_of_restr hQ hs (isOpen_Ioi.prod isOpen_univ) hxQ ⟨ht, mem_univ _⟩
      (fun ⟨t, v⟩ hy ↦ ?_) (by omega)
    obtain ⟨ht' : 0 < t, -⟩ := hy
    rw [mem_sep_iff, hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' ht'.le]
    exact and_iff_left ht'.ne'

/-- *The trees of nonzero length form a manifold.* For Morse–Smale trees, with {lean}`f₀` Morse, the
trees of nonzero length from {lean}`p` to {lean}`q`, {lean}`r` and {lean}`s` form, if there are any,
a $`C^1` manifold modelled on a subspace of dimension
$`\operatorname{ind}(p) - \operatorname{ind}(q) - \operatorname{ind}(r) - \operatorname{ind}(s) + 1`,
with a $`C^1` inclusion into $`\mathbb{R} \times M`. When
$`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r) + \operatorname{ind}(s)` it
is one-dimensional. -/
theorem exists_morseTreeSlice_fst_ne_zero_isManifold (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hne : {x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s | x.1 ≠ 0}.Nonempty) :
    ∃ L : Submodule ℝ (ℝ × E),
      Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r +
          manifoldMorseIndex 𝓘(ℝ, E) f₃ s =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ∧
      ∃ C : ChartedSpace L ↥{x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s | x.1 ≠ 0},
        letI := C
        IsManifold 𝓘(ℝ, L) 1 ↥{x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s | x.1 ≠ 0} ∧
        ContMDiff 𝓘(ℝ, L) (𝓘(ℝ).prod 𝓘(ℝ, E)) 1
          (Subtype.val : ↥{x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s | x.1 ≠ 0} →
            ℝ × M) := by
  obtain ⟨x₀, hx₀, hx₀t⟩ := hne
  obtain ⟨-, L, -, -, -, hL⟩ := h.exists_chart_of_fst_ne_zero hf₀ hx₀ hx₀t
  refine ⟨L, hL, exists_isManifold_of_finrankSubspaceCharts (L := L) fun x hx ↦ ?_⟩
  obtain ⟨Q, V, hxQ, hQ, hmem, hV⟩ := h.exists_chart_of_fst_ne_zero hf₀ hx.1 hx.2
  refine ⟨Q, V, hxQ, fun w hw ↦ ?_, fun w hw ↦ ?_, hmem, by omega⟩
  · have := contMDiffAt_of_mem_maximalAtlas hQ hw
    rwa [← modelWithCornersSelf_prod] at this
  · have := contMDiffAt_symm_of_mem_maximalAtlas hQ hw
    rwa [← modelWithCornersSelf_prod] at this

end IsMorseSmaleTree

end IsAdaptedPseudoGradient

end TauCeti
