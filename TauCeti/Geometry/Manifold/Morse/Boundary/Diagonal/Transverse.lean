/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transverse Y-flow lines: the Morse–Smale condition for three pseudo-gradients

Let $`f_0`, $`f_1` and $`f_2` be Morse functions on a compact boundaryless manifold $`M` of
dimension $`n`, with pseudo-gradients $`X_0`, $`X_1` and $`X_2` adapted to them. The Morse cup
product counts the Y-shaped flow lines from a critical point $`p` of $`f_0` to critical points $`q`
of $`f_1` and $`r` of $`f_2`, recorded by their vertices: the points of the Y-slice
$`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)`
({name}`TauCeti.IsAdaptedPseudoGradient.morseYSlice`).

The triple $`(X_0, X_1, X_2)` is *Morse–Smale*
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`) when, at each point $`y` of each
Y-slice $`W^u_{X_0}(a) \cap W^s_{X_1}(b) \cap W^s_{X_2}(c)`, the tangent spaces $`U`, $`S_1` and
$`S_2` of the three manifolds at $`y` satisfy $`U + S_1 = T_y M` and $`(U \cap S_1) + S_2 = T_y M`.
In a modular lattice the two conditions together are symmetric in $`S_1` and $`S_2`
({forward}`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleTriple_comm`); in finite dimension they say
that the codimension of $`U \cap S_1 \cap S_2` is the sum of the codimensions of $`U`, $`S_1` and
$`S_2`, that is, that $`W^u_{X_0}(a) \times W^s_{X_1}(b) \times W^s_{X_2}(c)` is transverse in
$`M \times M \times M` to the small diagonal. This is the transversality condition under which the
Y-flow lines are counted.

For a Morse–Smale triple the following hold, for critical points $`a`, $`b` and $`c` of $`f_0`,
$`f_1` and $`f_2`, the Morse indices being taken for these functions:

* *Dimension.* The Y-slice is flattened near each of its points by a chart of the maximal atlas onto
  $`U \cap S_1 \cap S_2`, and is a smooth manifold of dimension
  $`\operatorname{ind}(a) - \operatorname{ind}(b) - \operatorname{ind}(c)`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.exists_morseYSlice_isManifold)}`IsMorseSmaleTriple.exists_morseYSlice_isManifold`).
  In particular it is empty unless
  $`\operatorname{ind}(b) + \operatorname{ind}(c) \le \operatorname{ind}(a)`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.manifoldMorseIndex_add_le)}`IsMorseSmaleTriple.manifoldMorseIndex_add_le`),
  and discrete when $`\operatorname{ind}(a) = \operatorname{ind}(b) + \operatorname{ind}(c)`.
* *Breaking.* If $`X_0`, $`X_1` and $`X_2` are moreover Morse–Smale, a limit of points of the
  Y-slice from $`p` to $`q` and $`r` lies in the Y-slice from $`a` to $`b` and $`c`, where the root
  can only break downwards ($`a = p` or $`\operatorname{ind}(a) < \operatorname{ind}(p)`) and each
  leaf only upwards ($`b = q` or $`\operatorname{ind}(q) < \operatorname{ind}(b)`, and $`c = r` or
  $`\operatorname{ind}(r) < \operatorname{ind}(c)`)
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.exists_mem_morseYSlice_of_mem_closure)}`IsMorseSmaleTriple.exists_mem_morseYSlice_of_mem_closure`).
* *Finiteness.* Hence when
  $`\operatorname{ind}(p) \le \operatorname{ind}(q) + \operatorname{ind}(r)` the Y-slice is finite
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.finite_morseYSlice)}`IsMorseSmaleTriple.finite_morseYSlice`):
  the rigid Y-flow lines are finitely many, so the coefficients of the Morse diagonal
  {name}`TauCeti.morseDiagonalMap` of the Y-slices are their numbers modulo two.
* *One-dimensional ends.* When
  $`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r) + 1`, the Y-slice is
  one-dimensional, and its closure adds only Y-flow lines broken once, along the root, along the
  first leaf or along the second leaf
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.closure_morseYSlice_subset)}`IsMorseSmaleTriple.closure_morseYSlice_subset`).
  These are the three kinds of broken Y-flow lines whose total number decides the Leibniz rule of
  the cup product.

With the finiteness of the rigid Y-slices, the algebraic criterion of
{module}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Basic` holds without a finiteness
hypothesis: for a Morse–Smale triple of Morse–Smale pseudo-gradients, the Morse diagonal of the
Y-slices is a chain map, and its cup product satisfies the Leibniz rule
$`\delta(a \cup b) = \delta a \cup b + a \cup \delta b`, exactly when the broken Y-flow lines
between any three critical points are evenly many in total
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseDiagonalMap_comp_morseBoundary_eq_iff)}`IsMorseSmaleTriple.morseDiagonalMap_comp_morseBoundary_eq_iff`,
{forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCupProduct_comp_morseBoundary_eq_iff)}`IsMorseSmaleTriple.morseCupProduct_comp_morseBoundary_eq_iff`).
That they are, because they are the ends of the compactified one-dimensional Y-slices, needs the
gluing of Y-flow lines and is proved in
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.ChainMap`
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.ChainMap")}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.even_ncard_root_add_ncard_firstLeaf_add_ncard_secondLeaf`).

The arguments follow those for a pair of pseudo-gradients in
{module -checked}`TauCeti.Geometry.Manifold.Morse.Stable.Pair`: the Y-slice is the intersection of
the transverse pair intersection $`W^u_{X_0}(a) \cap W^s_{X_1}(b)` with $`W^s_{X_2}(c)`, and each of
the three edges breaks as the corresponding unstable or stable manifold does.

## Main declarations

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple)}`IsMorseSmaleTriple`: the
  Morse–Smale condition for a triple of pseudo-gradients, with its unfolding
  {forward (full := TauCeti.IsAdaptedPseudoGradient.isMorseSmaleTriple_iff)}`isMorseSmaleTriple_iff`,
  its pointwise form
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.span_mtangentConeAt_sup_eq_top_and_inf_sup_eq_top)}`IsMorseSmaleTriple.span_mtangentConeAt_sup_eq_top_and_inf_sup_eq_top`,
  and the exchange of the two leaves
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.swap)}`IsMorseSmaleTriple.swap`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.isMorseSmaleTriple_comm)}`isMorseSmaleTriple_comm`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.exists_isSliceChart_morseYSlice)}`IsMorseSmaleTriple.exists_isSliceChart_morseYSlice`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.span_mtangentConeAt_morseYSlice)}`IsMorseSmaleTriple.span_mtangentConeAt_morseYSlice`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.finrank_span_mtangentConeAt_morseYSlice_add_manifoldMorseIndex)}`IsMorseSmaleTriple.finrank_span_mtangentConeAt_morseYSlice_add_manifoldMorseIndex`:
  the Y-slice is flattened onto the intersection of the three tangent spaces, of dimension
  $`\operatorname{ind}(a) - \operatorname{ind}(b) - \operatorname{ind}(c)`. Each specializes the
  lemma of the same name in {name}`TauCeti.IsAdaptedPseudoGradient`, which assumes the
  transversality only at the point considered.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.exists_morseYSlice_isManifold)}`IsMorseSmaleTriple.exists_morseYSlice_isManifold`:
  the Y-slice is a smooth manifold of dimension
  $`\operatorname{ind}(a) - \operatorname{ind}(b) - \operatorname{ind}(c)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.exists_isSliceChart_stableSet_inter_stableSet)}`IsMorseSmaleTriple.exists_isSliceChart_stableSet_inter_stableSet`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.exists_isSliceChart_unstableSet_inter_stableSet)}`IsMorseSmaleTriple.exists_isSliceChart_unstableSet_inter_stableSet`:
  at a rigid Y-flow line, the intersection of the two leaf stable manifolds, or of the root unstable
  manifold with one leaf stable manifold, is flattened by a chart and transverse to the remaining
  manifold. These are the transverse sets into which broken flow lines and trees are glued.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.manifoldMorseIndex_add_le)}`IsMorseSmaleTriple.manifoldMorseIndex_add_le`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseYSlice_eq_empty)}`IsMorseSmaleTriple.morseYSlice_eq_empty`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.isDiscrete_morseYSlice)}`IsMorseSmaleTriple.isDiscrete_morseYSlice`:
  the index count.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.exists_mem_morseYSlice_of_mem_closure)}`IsMorseSmaleTriple.exists_mem_morseYSlice_of_mem_closure`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.isClosed_morseYSlice)}`IsMorseSmaleTriple.isClosed_morseYSlice`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.finite_morseYSlice)}`IsMorseSmaleTriple.finite_morseYSlice`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.closure_morseYSlice_subset)}`IsMorseSmaleTriple.closure_morseYSlice_subset`:
  breaking, finiteness of the rigid Y-slices and the ends of the one-dimensional ones.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseDiagonalMap_comp_morseBoundary_eq_iff)}`IsMorseSmaleTriple.morseDiagonalMap_comp_morseBoundary_eq_iff`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCupProduct_comp_morseBoundary_eq_iff)}`IsMorseSmaleTriple.morseCupProduct_comp_morseBoundary_eq_iff`:
  the chain-map and Leibniz criteria for the Y-slices of a Morse–Smale triple.

## References

* S. Mescher, _Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology_,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (transversality, compactness and the
  boundary of the moduli spaces of Y-shaped flow trees).
* K. Fukaya, _Morse homotopy, A∞-category, and Floer homologies_, Proceedings of GARC Workshop on
  Geometry and Topology '93, Lecture Notes Ser. 18, Seoul Nat. Univ., 1993, 1–102 (the Morse cup
  product by counting Y-shaped flow lines).
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {a b c p q r y : M}

namespace IsAdaptedPseudoGradient

/-- *The Morse–Smale condition for a triple of pseudo-gradients* {lean}`X₀`, {lean}`X₁` and
{lean}`X₂`, adapted to {lean}`f₀`, {lean}`f₁` and {lean}`f₂`: at each point $`y` of each Y-slice
$`W^u_{X_0}(a) \cap W^s_{X_1}(b) \cap W^s_{X_2}(c)`, the tangent spaces $`U`, $`S_1` and $`S_2` of
$`W^u_{X_0}(a)`, $`W^s_{X_1}(b)` and $`W^s_{X_2}(c)` at $`y` satisfy $`U + S_1 = T_y M` and
$`(U \cap S_1) + S_2 = T_y M`. Together these say that the codimension of $`U \cap S_1 \cap S_2` is
the sum of those of $`U`, $`S_1` and $`S_2`; the condition is symmetric in the two leaves
({forward}`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleTriple_comm`). Only critical points $`a`,
$`b` and $`c` matter, since the other unstable and stable manifolds are empty. -/
def IsMorseSmaleTriple (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hX₂ : IsAdaptedPseudoGradient f₂ X₂) : Prop :=
  ∀ ⦃a b c y : M⦄, y ∈ hX₀.morseYSlice hX₁ hX₂ a b c →
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) = ⊤ ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet c) y) = ⊤

/-- The unfolding of {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`. -/
theorem isMorseSmaleTriple_iff {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hX₂ : IsAdaptedPseudoGradient f₂ X₂} :
    IsMorseSmaleTriple hX₀ hX₁ hX₂ ↔ ∀ ⦃a b c y : M⦄, y ∈ hX₀.morseYSlice hX₁ hX₂ a b c →
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) = ⊤ ∧
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
            Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet c) y) = ⊤ :=
  Iff.rfl

namespace IsMorseSmaleTriple

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂}

/-- *Exchanging the leaves of a Morse–Smale triple.* If $`(X_0, X_1, X_2)` is Morse–Smale, so is
$`(X_0, X_2, X_1)`. -/
theorem swap (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) : IsMorseSmaleTriple hX₀ hX₂ hX₁ := by
  intro a c b y hy
  rw [hX₀.morseYSlice_comm hX₁ hX₂] at hy
  -- In the modular lattice of subspaces, `U ⊔ S₁ = ⊤` and `(U ⊓ S₁) ⊔ S₂ = ⊤` give
  -- `U ⊔ (S₁ ⊓ S₂) = ⊤`, hence `U ⊔ S₂ = ⊤` and `(U ⊓ S₂) ⊔ S₁ = ⊤`.
  have h' := h hy
  simp_rw [← codisjoint_iff] at h' ⊢
  have hU : Codisjoint _ (_ ⊓ _) := h'.1.codisjoint_inf_right_of_codisjoint_inf_left h'.2
  exact ⟨hU.mono_right inf_le_right, Codisjoint.codisjoint_inf_left_of_codisjoint_inf_right
    (h'.2.mono_left inf_le_right).symm (by rwa [inf_comm] at hU)⟩

end IsMorseSmaleTriple

/-- *Exchanging the leaves of a Morse–Smale triple.* The triple $`(X_0, X_1, X_2)` is Morse–Smale
exactly when $`(X_0, X_2, X_1)` is. -/
theorem isMorseSmaleTriple_comm {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hX₂ : IsAdaptedPseudoGradient f₂ X₂} :
    IsMorseSmaleTriple hX₀ hX₂ hX₁ ↔ IsMorseSmaleTriple hX₀ hX₁ hX₂ :=
  ⟨IsMorseSmaleTriple.swap, IsMorseSmaleTriple.swap⟩

section TransverseAt

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂)

/-- The slice chart and the tangent space of a Y-slice at a point where it is transverse, proved
together since they share the charts of the pair intersection and of the second leaf. -/
private theorem exists_isSliceChart_morseYSlice_and_span_mtangentConeAt
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ a b c)
    (h₁ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) = ⊤)
    (h₂ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet c) y) = ⊤) :
    (∃ q : OpenPartialHomeomorph M E, y ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart q ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet c) y) :
          Submodule ℝ E) : Set E) (hX₀.morseYSlice hX₁ hX₂ a b c)) ∧
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.morseYSlice hX₁ hX₂ a b c) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet c) y) := by
  obtain ⟨hya, hyb, hyc⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hy
  -- Flatten `W^u_{X₀}(a) ∩ W^s_{X₁}(b)` as for a pair, then intersect with `W^s_{X₂}(c)`.
  obtain ⟨q₁, hy₁, hq₁, hs₁⟩ := hX₀.exists_unstableSet_inter_stableSet_chart hX₁ hf₀ ⟨hya, hyb⟩ h₁
  obtain ⟨L₂, q₂, -, hy₂, hq₂, hs₂⟩ :=
    hX₂.exists_isSliceChart_stableSet (hX₂.mfderiv_eq_zero_of_mem_stableSet hyc) hyc
  have hT := hX₀.span_mtangentConeAt_unstableSet_inter_stableSet hX₁ hf₀ ⟨hya, hyb⟩ h₁
  rw [morseYSlice_def, ← hT]
  obtain ⟨q, hyq, hq, hs, hT'⟩ := exists_isSliceChart_inter_and_span_mtangentConeAt_inter_eq
    (by simp) hq₁ hq₂ hs₁ hs₂ hy₁ hy₂ (hT ▸ h₂)
  exact ⟨⟨q, hyq, hq, hs⟩, hT'⟩

/-- *Transverse Y-slices are embedded submanifolds.* Let {lean}`X₀`, {lean}`X₁` and {lean}`X₂` be
pseudo-gradients adapted to {lean}`f₀`, {lean}`f₁` and {lean}`f₂`, with {lean}`f₀` Morse. If at a
point {lean}`y` of $`W^u_{X_0}(a) \cap W^s_{X_1}(b) \cap W^s_{X_2}(c)` the tangent spaces $`U`,
$`S_1` and $`S_2` of the three manifolds satisfy $`U + S_1 = T_y M` and
$`(U \cap S_1) + S_2 = T_y M`, then near {lean}`y` a chart of the maximal atlas flattens this
Y-slice onto $`U \cap S_1 \cap S_2`. -/
theorem exists_isSliceChart_morseYSlice (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ a b c)
    (h₁ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) = ⊤)
    (h₂ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet c) y) = ⊤) :
    ∃ q : OpenPartialHomeomorph M E, y ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart q ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet c) y) :
          Submodule ℝ E) : Set E) (hX₀.morseYSlice hX₁ hX₂ a b c) :=
  (hX₀.exists_isSliceChart_morseYSlice_and_span_mtangentConeAt hX₁ hX₂ hf₀ hy h₁ h₂).1

/-- *The tangent space of a transverse Y-slice.* Let {lean}`X₀`, {lean}`X₁` and {lean}`X₂` be
pseudo-gradients adapted to {lean}`f₀`, {lean}`f₁` and {lean}`f₂`, with {lean}`f₀` Morse. If at a
point {lean}`y` of $`W^u_{X_0}(a) \cap W^s_{X_1}(b) \cap W^s_{X_2}(c)` the tangent spaces $`U`,
$`S_1` and $`S_2` of the three manifolds satisfy $`U + S_1 = T_y M` and
$`(U \cap S_1) + S_2 = T_y M`, then the tangent space of this Y-slice at {lean}`y` is
$`U \cap S_1 \cap S_2`. -/
theorem span_mtangentConeAt_morseYSlice (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ a b c)
    (h₁ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) = ⊤)
    (h₂ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet c) y) = ⊤) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.morseYSlice hX₁ hX₂ a b c) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet c) y) :=
  (hX₀.exists_isSliceChart_morseYSlice_and_span_mtangentConeAt hX₁ hX₂ hf₀ hy h₁ h₂).2

/-- *A transverse Y-slice has dimension
$`\operatorname{ind}(a) - \operatorname{ind}(b) - \operatorname{ind}(c)`.* Let {lean}`X₀`,
{lean}`X₁` and {lean}`X₂` be pseudo-gradients adapted to {lean}`f₀`, {lean}`f₁` and {lean}`f₂`, with
{lean}`f₀` Morse. If at a point {lean}`y` of $`W^u_{X_0}(a) \cap W^s_{X_1}(b) \cap W^s_{X_2}(c)` the
tangent spaces $`U`, $`S_1` and $`S_2` of the three manifolds satisfy $`U + S_1 = T_y M` and
$`(U \cap S_1) + S_2 = T_y M`, then the tangent space of this Y-slice at {lean}`y` has dimension
$`\operatorname{ind}(a) - \operatorname{ind}(b) - \operatorname{ind}(c)`, the indices being taken
for {lean}`f₀`, {lean}`f₁` and {lean}`f₂`. -/
theorem finrank_span_mtangentConeAt_morseYSlice_add_manifoldMorseIndex
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ a b c)
    (h₁ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) = ⊤)
    (h₂ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet c) y) = ⊤) :
    Module.finrank ℝ (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (hX₀.morseYSlice hX₁ hX₂ a b c) y)) +
      manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ c =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
  obtain ⟨hya, hyb, hyc⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hy
  -- `dim (A ⊓ B) = ind a - ind b` for the pair, and `(A ⊓ B) ⊔ C = ⊤` with `dim C = n - ind c`.
  have hpair :=
    hX₀.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex hX₁ hf₀
      ⟨hya, hyb⟩ h₁
  rw [hX₀.span_mtangentConeAt_unstableSet_inter_stableSet hX₁ hf₀ ⟨hya, hyb⟩ h₁] at hpair
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y))
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet c) y))
  rw [h₂, finrank_top, ← hX₀.span_mtangentConeAt_morseYSlice hX₁ hX₂ hf₀ hy h₁ h₂] at hdim
  have hs := hX₂.finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex hyc
  omega

end TransverseAt

namespace IsMorseSmaleTriple

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂}

/-- *The pointwise elimination rule for {name}`IsMorseSmaleTriple`.* For a Morse–Smale triple, at a
point of a Y-slice the unstable manifold of the root and the stable manifold of the first leaf are
transverse, and their intersection is transverse to the stable manifold of the second leaf. -/
theorem span_mtangentConeAt_sup_eq_top_and_inf_sup_eq_top (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ a b c) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) = ⊤ ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet c) y) = ⊤ :=
  h hy

/-- *Transverse Y-slices are embedded submanifolds.* For a Morse–Smale triple, near each point
{lean}`y` of $`W^u_{X_0}(a) \cap W^s_{X_1}(b) \cap W^s_{X_2}(c)` a chart of the maximal atlas
flattens this Y-slice onto the intersection of the tangent spaces of the three manifolds at
{lean}`y`. -/
theorem exists_isSliceChart_morseYSlice (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ a b c) :
    ∃ q : OpenPartialHomeomorph M E, y ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart q ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet c) y) :
          Submodule ℝ E) : Set E) (hX₀.morseYSlice hX₁ hX₂ a b c) :=
  hX₀.exists_isSliceChart_morseYSlice hX₁ hX₂ hf₀ hy (h hy).1 (h hy).2

/-- *The tangent space of a transverse Y-slice.* For a Morse–Smale triple, the tangent space of
$`W^u_{X_0}(a) \cap W^s_{X_1}(b) \cap W^s_{X_2}(c)` at each of its points is the intersection of the
tangent spaces of the three manifolds. -/
theorem span_mtangentConeAt_morseYSlice (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ a b c) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.morseYSlice hX₁ hX₂ a b c) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet c) y) :=
  hX₀.span_mtangentConeAt_morseYSlice hX₁ hX₂ hf₀ hy (h hy).1 (h hy).2

/-- *A transverse Y-slice has dimension
$`\operatorname{ind}(a) - \operatorname{ind}(b) - \operatorname{ind}(c)`.* For a Morse–Smale triple,
the tangent space of $`W^u_{X_0}(a) \cap W^s_{X_1}(b) \cap W^s_{X_2}(c)` at each of its points has
dimension $`\operatorname{ind}(a) - \operatorname{ind}(b) - \operatorname{ind}(c)`, the indices
being taken for {lean}`f₀`, {lean}`f₁` and {lean}`f₂`. -/
theorem finrank_span_mtangentConeAt_morseYSlice_add_manifoldMorseIndex
    (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ a b c) :
    Module.finrank ℝ (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (hX₀.morseYSlice hX₁ hX₂ a b c) y)) +
      manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ c =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ a :=
  hX₀.finrank_span_mtangentConeAt_morseYSlice_add_manifoldMorseIndex hX₁ hX₂ hf₀ hy (h hy).1
    (h hy).2

/-- *The leaves of a Y-flow line broken at the root.* At a point {lean}`y` of the Y-slice from
{lean}`a` to {lean}`q` and {lean}`r` of a Morse–Smale triple, with
$`\operatorname{ind}(a) = \operatorname{ind}(q) + \operatorname{ind}(r)`, the intersection
$`W^s_{X_1}(q) \cap W^s_{X_2}(r)` is flattened near {lean}`y` by a chart of the maximal atlas onto a
subspace of dimension $`n - \operatorname{ind}(a)`, and is transverse to $`W^u_{X_0}(a)` at
{lean}`y`. -/
theorem exists_isSliceChart_stableSet_inter_stableSet (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    {a q r y : M} (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ a q r)
    (haqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ a =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) :
    ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), y ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart φ (L : Set E) (hX₁.flow.stableSet q ∩ hX₂.flow.stableSet r) ∧
      Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f₀ a = Module.finrank ℝ E ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet q ∩ hX₂.flow.stableSet r) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) = ⊤ := by
  obtain ⟨-, hyq, hyr⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hy
  obtain ⟨hU₁, hU₁₂⟩ := h.span_mtangentConeAt_sup_eq_top_and_inf_sup_eq_top hy
  -- In the modular lattice of subspaces, `U ⊔ S₁ = ⊤` and `(U ⊓ S₁) ⊔ S₂ = ⊤` give
  -- `S₁ ⊔ S₂ = ⊤` and `U ⊔ (S₁ ⊓ S₂) = ⊤`.
  have h₁₂ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet q) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet r) y) = ⊤ :=
    top_unique (hU₁₂.symm.le.trans (sup_le_sup_right inf_le_right _))
  have hU := codisjoint_iff.1 ((codisjoint_iff.2 hU₁).codisjoint_inf_right_of_codisjoint_inf_left
    (codisjoint_iff.2 hU₁₂))
  obtain ⟨L₁, φ₁, -, hy₁, hφ₁, hs₁⟩ :=
    hX₁.exists_isSliceChart_stableSet (hX₁.mfderiv_eq_zero_of_mem_stableSet hyq) hyq
  obtain ⟨L₂, φ₂, -, hy₂, hφ₂, hs₂⟩ :=
    hX₂.exists_isSliceChart_stableSet (hX₂.mfderiv_eq_zero_of_mem_stableSet hyr) hyr
  obtain ⟨φ, hyφ, hφ, hZ, hT⟩ := exists_isSliceChart_inter_and_span_mtangentConeAt_inter_eq
    (by simp) hφ₁ hφ₂ hs₁ hs₂ hy₁ hy₂ h₁₂
  refine ⟨_, φ, hyφ, hφ, hZ, ?_, by rw [hT, sup_comm, hU]⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet q) y))
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet r) y))
  rw [h₁₂, finrank_top] at hdim
  have := hX₁.finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex hyq
  have := hX₂.finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex hyr
  omega

/-- *The root and second leaf of a Y-flow line broken at the first leaf.* At a point {lean}`y` of
the Y-slice from {lean}`p` to {lean}`b` and {lean}`r` of a Morse–Smale triple, with
$`\operatorname{ind}(p) = \operatorname{ind}(b) + \operatorname{ind}(r)`, the intersection
$`W^u_{X_0}(p) \cap W^s_{X_2}(r)` is flattened near {lean}`y` by a chart of the maximal atlas onto a
subspace of dimension $`\operatorname{ind}(b)`, and is transverse to $`W^s_{X_1}(b)` at {lean}`y`.
-/
theorem exists_isSliceChart_unstableSet_inter_stableSet
    (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {p b r y : M}
    (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ p b r)
    (hpbr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) :
    ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), y ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart φ (L : Set E) (hX₀.flow.unstableSet p ∩ hX₂.flow.stableSet r) ∧
      Module.finrank ℝ L = manifoldMorseIndex 𝓘(ℝ, E) f₁ b ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p ∩ hX₂.flow.stableSet r) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) = ⊤ := by
  obtain ⟨hyp, -, hyr⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hy
  -- Exchanging the leaves, `U ⊔ S₂ = ⊤` and `(U ⊓ S₂) ⊔ S₁ = ⊤`.
  obtain ⟨hU₂, hU₂₁⟩ := h.swap.span_mtangentConeAt_sup_eq_top_and_inf_sup_eq_top
    (by rwa [morseYSlice_comm] : y ∈ hX₀.morseYSlice hX₂ hX₁ p r b)
  obtain ⟨φ, hyφ, hφ, hZ⟩ := hX₀.exists_unstableSet_inter_stableSet_chart hX₂ hf₀ ⟨hyp, hyr⟩ hU₂
  have hT := hX₀.span_mtangentConeAt_unstableSet_inter_stableSet hX₂ hf₀ ⟨hyp, hyr⟩ hU₂
  have hdim := hX₀.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex
    hX₂ hf₀ ⟨hyp, hyr⟩ hU₂
  rw [hT] at hdim
  exact ⟨_, φ, hyφ, hφ, hZ, by omega, by rw [hT, hU₂₁]⟩

/-- *Transverse Y-slices are manifolds.* For a Morse–Smale triple, if the Y-slice
$`W^u_{X_0}(a) \cap W^s_{X_1}(b) \cap W^s_{X_2}(c)` is nonempty, then it carries a smooth manifold
structure, modelled on a subspace of dimension
$`\operatorname{ind}(a) - \operatorname{ind}(b) - \operatorname{ind}(c)`, with its subspace topology
and a smooth inclusion into {lean}`M`. -/
theorem exists_morseYSlice_isManifold (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hne : (hX₀.morseYSlice hX₁ hX₂ a b c).Nonempty) :
    ∃ L : Submodule ℝ E,
      Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ c =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ a ∧
      ∃ C : ChartedSpace L ↥(hX₀.morseYSlice hX₁ hX₂ a b c), letI := C
        IsManifold 𝓘(ℝ, L) ∞ ↥(hX₀.morseYSlice hX₁ hX₂ a b c) ∧
        ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, E) ∞ (Subtype.val : ↥(hX₀.morseYSlice hX₁ hX₂ a b c) → M) := by
  obtain ⟨y₀, hy₀⟩ := hne
  -- Every tangent space of the Y-slice has the same dimension; model it on one of them.
  refine ⟨Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.morseYSlice hX₁ hX₂ a b c) y₀),
    h.finrank_span_mtangentConeAt_morseYSlice_add_manifoldMorseIndex hf₀ hy₀,
    exists_isManifold_of_finrankSubspaceCharts fun y hy ↦ ?_⟩
  obtain ⟨q, hyq, hq, hs⟩ := h.exists_isSliceChart_morseYSlice hf₀ hy
  have hdim₀ := h.finrank_span_mtangentConeAt_morseYSlice_add_manifoldMorseIndex hf₀ hy₀
  have hdim := h.finrank_span_mtangentConeAt_morseYSlice_add_manifoldMorseIndex hf₀ hy
  rw [h.span_mtangentConeAt_morseYSlice hf₀ hy] at hdim
  exact ⟨q, _, hyq, fun z hz ↦ contMDiffAt_of_mem_maximalAtlas hq hz,
    fun z hz ↦ contMDiffAt_symm_of_mem_maximalAtlas hq hz, isSliceChart_iff.1 hs, by omega⟩

/-- *The index does not increase along a transverse Y-flow line.* For a Morse–Smale triple, if the
Y-slice $`W^u_{X_0}(a) \cap W^s_{X_1}(b) \cap W^s_{X_2}(c)` is nonempty, then
$`\operatorname{ind}(b) + \operatorname{ind}(c) \le \operatorname{ind}(a)`, the indices being taken
for {lean}`f₁`, {lean}`f₂` and {lean}`f₀`. -/
theorem manifoldMorseIndex_add_le (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hne : (hX₀.morseYSlice hX₁ hX₂ a b c).Nonempty) :
    manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ c ≤
      manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
  obtain ⟨y, hy⟩ := hne
  have := h.finrank_span_mtangentConeAt_morseYSlice_add_manifoldMorseIndex hf₀ hy
  omega

/-- For a Morse–Smale triple, the Y-slice $`W^u_{X_0}(a) \cap W^s_{X_1}(b) \cap W^s_{X_2}(c)` is
empty when $`\operatorname{ind}(a) < \operatorname{ind}(b) + \operatorname{ind}(c)`. -/
theorem morseYSlice_eq_empty (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (habc : manifoldMorseIndex 𝓘(ℝ, E) f₀ a <
      manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ c) :
    hX₀.morseYSlice hX₁ hX₂ a b c = ∅ :=
  not_nonempty_iff_eq_empty.1 fun hne ↦ (h.manifoldMorseIndex_add_le hf₀ hne).not_gt habc

/-- *Rigid Y-slices are discrete.* For a Morse–Smale triple, if
$`\operatorname{ind}(a) \le \operatorname{ind}(b) + \operatorname{ind}(c)`, then the Y-slice
$`W^u_{X_0}(a) \cap W^s_{X_1}(b) \cap W^s_{X_2}(c)` is discrete. -/
theorem isDiscrete_morseYSlice (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a ≤
      manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ c) :
    IsDiscrete (hX₀.morseYSlice hX₁ hX₂ a b c) := by
  refine isDiscrete_of_forall_exists_isSliceChart_zero (F := E) fun y hy ↦ ?_
  -- The Y-slice is zero-dimensional, so the chart at `y` flattens it onto the point `0`.
  have hdim := h.finrank_span_mtangentConeAt_morseYSlice_add_manifoldMorseIndex hf₀ hy
  obtain ⟨q, hyq, -, hq⟩ := h.exists_isSliceChart_morseYSlice hf₀ hy
  have h0 : Module.finrank ℝ (Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (hX₀.morseYSlice hX₁ hX₂ a b c) y)) = 0 := by
    omega
  rw [← h.span_mtangentConeAt_morseYSlice hf₀ hy, Submodule.finrank_eq_zero.1 h0,
    Submodule.bot_coe] at hq
  exact ⟨q, hyq, hq⟩

/-- *Limits of Y-flow lines break.* Let $`(X_0, X_1, X_2)` be a Morse–Smale triple of Morse–Smale
pseudo-gradients. A limit {lean}`y` of points of the Y-slice from {lean}`p` to {lean}`q` and
{lean}`r` lies in the Y-slice from $`a` to $`b` and $`c` for points with
$`\operatorname{ind}(b) + \operatorname{ind}(c) \le \operatorname{ind}(a)`, where $`a = p` or
$`\operatorname{ind}(a) < \operatorname{ind}(p)`, $`b = q` or
$`\operatorname{ind}(q) < \operatorname{ind}(b)`, and $`c = r` or
$`\operatorname{ind}(r) < \operatorname{ind}(c)`, the indices being taken for {lean}`f₀` at $`a` and
{lean}`p`, for {lean}`f₁` at $`b` and {lean}`q`, and for {lean}`f₂` at $`c` and {lean}`r`. -/
theorem exists_mem_morseYSlice_of_mem_closure (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hy : y ∈ closure (hX₀.morseYSlice hX₁ hX₂ p q r)) :
    ∃ a b c, y ∈ hX₀.morseYSlice hX₁ hX₂ a b c ∧
      (a = p ∨ manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E) f₀ p) ∧
      (b = q ∨ manifoldMorseIndex 𝓘(ℝ, E) f₁ q < manifoldMorseIndex 𝓘(ℝ, E) f₁ b) ∧
      (c = r ∨ manifoldMorseIndex 𝓘(ℝ, E) f₂ r < manifoldMorseIndex 𝓘(ℝ, E) f₂ c) ∧
      manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ c ≤
        manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
  rw [morseYSlice_def] at hy
  -- The backward orbit of `y` for `X₀` and its forward orbits for `X₁` and `X₂` converge to
  -- critical points.
  obtain ⟨a, -, hya⟩ := hX₀.exists_tendsto_atBot y
  obtain ⟨b, -, hyb⟩ := hX₁.exists_tendsto_atTop y
  obtain ⟨c, -, hyc⟩ := hX₂.exists_tendsto_atTop y
  have hya : y ∈ hX₀.flow.unstableSet a := Flow.mem_unstableSet.2 hya
  have hyb : y ∈ hX₁.flow.stableSet b := Flow.mem_stableSet.2 hyb
  have hyc : y ∈ hX₂.flow.stableSet c := Flow.mem_stableSet.2 hyc
  have hyY : y ∈ hX₀.morseYSlice hX₁ hX₂ a b c :=
    (hX₀.mem_morseYSlice hX₁ hX₂).2 ⟨hya, hyb, hyc⟩
  refine ⟨a, b, c, hyY, or_iff_not_imp_left.2 fun hap ↦ ?_, or_iff_not_imp_left.2 fun hbq ↦ ?_,
    or_iff_not_imp_left.2 fun hcr ↦ ?_, h.manifoldMorseIndex_add_le hf₀ ⟨y, hyY⟩⟩
  · exact h₀.manifoldMorseIndex_lt_of_mem_closure_unstableSet_inter_unstableSet hf₀ hap
      ⟨y, closure_mono (inter_subset_left.trans inter_subset_left) hy, hya⟩
  · exact h₁.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet hf₁ hbq
      ⟨y, closure_mono (inter_subset_left.trans inter_subset_right) hy, hyb⟩
  · exact h₂.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet hf₂ hcr
      ⟨y, closure_mono inter_subset_right hy, hyc⟩

/-- *Rigid Y-slices are closed.* Let $`(X_0, X_1, X_2)` be a Morse–Smale triple of Morse–Smale
pseudo-gradients. If $`\operatorname{ind}(p) \le \operatorname{ind}(q) + \operatorname{ind}(r)`, for
{lean}`f₀` at {lean}`p`, {lean}`f₁` at {lean}`q` and {lean}`f₂` at {lean}`r`, then the Y-slice from
{lean}`p` to {lean}`q` and {lean}`r` is closed. -/
theorem isClosed_morseYSlice (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) :
    IsClosed (hX₀.morseYSlice hX₁ hX₂ p q r) := by
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  -- A limit can break nowhere: any break would leave the index of the root strictly smaller than
  -- the sum of the indices of the leaves.
  obtain ⟨a, b, c, hy', hap, hbq, hcr, hle⟩ :=
    h.exists_mem_morseYSlice_of_mem_closure h₀ h₁ h₂ hf₀ hf₁ hf₂ hy
  obtain rfl : a = p := hap.resolve_right fun hlt ↦ by
    rcases hbq with rfl | hbq <;> rcases hcr with rfl | hcr <;> omega
  obtain rfl : b = q := hbq.resolve_right fun hlt ↦ by rcases hcr with rfl | hcr <;> omega
  obtain rfl : c = r := hcr.resolve_right fun hlt ↦ by omega
  exact hy'

/-- *Rigid Y-slices are finite.* Let $`(X_0, X_1, X_2)` be a Morse–Smale triple of Morse–Smale
pseudo-gradients. If $`\operatorname{ind}(p) \le \operatorname{ind}(q) + \operatorname{ind}(r)`, for
{lean}`f₀` at {lean}`p`, {lean}`f₁` at {lean}`q` and {lean}`f₂` at {lean}`r`, then the Y-slice from
{lean}`p` to {lean}`q` and {lean}`r` is finite. By {name}`morseYSlice_eq_empty` it is empty unless
$`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r)`, and then its points are
the rigid Y-flow lines counted by the Morse diagonal. -/
theorem finite_morseYSlice (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) :
    (hX₀.morseYSlice hX₁ hX₂ p q r).Finite :=
  (h.isClosed_morseYSlice h₀ h₁ h₂ hf₀ hf₁ hf₂ hind).isCompact.finite
    (h.isDiscrete_morseYSlice hf₀ hind)

/-- *The ends of one-dimensional Y-slices are once broken.* Let $`(X_0, X_1, X_2)` be a Morse–Smale
triple of Morse–Smale pseudo-gradients, and
$`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r) + 1`, for {lean}`f₀` at
{lean}`p`, {lean}`f₁` at {lean}`q` and {lean}`f₂` at {lean}`r`. Besides the Y-slice from {lean}`p`
to {lean}`q` and {lean}`r` itself, its closure meets only

* the Y-slices from {lean}`a` to {lean}`q` and {lean}`r` for the points {lean}`a` with
  $`\operatorname{ind}(a) = \operatorname{ind}(q) + \operatorname{ind}(r)` reached by a trajectory
  of {lean}`X₀` from {lean}`p`, broken at the root;
* the Y-slices from {lean}`p` to $`b` and {lean}`r` for the points $`b` with
  $`\operatorname{ind}(p) = \operatorname{ind}(b) + \operatorname{ind}(r)` from which a trajectory
  of {lean}`X₁` runs to {lean}`q`, broken at the first leaf;
* the Y-slices from {lean}`p` to {lean}`q` and $`c` for the points $`c` with
  $`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(c)` from which a trajectory
  of {lean}`X₂` runs to {lean}`r`, broken at the second leaf. -/
theorem closure_morseYSlice_subset (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1) :
    closure (hX₀.morseYSlice hX₁ hX₂ p q r) ⊆
      hX₀.morseYSlice hX₁ hX₂ p q r ∪
        (⋃ a ∈ {a | manifoldMorseIndex 𝓘(ℝ, E) f₀ a =
              manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r ∧
            (hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a).Nonempty},
          hX₀.morseYSlice hX₁ hX₂ a q r) ∪
        (⋃ b ∈ {b | manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
              manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ r ∧
            (hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q).Nonempty},
          hX₀.morseYSlice hX₁ hX₂ p b r) ∪
        (⋃ c ∈ {c | manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
              manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ c ∧
            (hX₂.flow.unstableSet c ∩ hX₂.flow.stableSet r).Nonempty},
          hX₀.morseYSlice hX₁ hX₂ p q c) := by
  intro y hy
  obtain ⟨a, b, c, hy', hap, hbq, hcr, hle⟩ :=
    h.exists_mem_morseYSlice_of_mem_closure h₀ h₁ h₂ hf₀ hf₁ hf₂ hy
  obtain ⟨hya, hyb, hyc⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hy'
  rw [morseYSlice_def] at hy
  have hyU : y ∈ closure (hX₀.flow.unstableSet p) :=
    closure_mono (inter_subset_left.trans inter_subset_left) hy
  have hyS₁ : y ∈ closure (hX₁.flow.stableSet q) :=
    closure_mono (inter_subset_left.trans inter_subset_right) hy
  have hyS₂ : y ∈ closure (hX₂.flow.stableSet r) := closure_mono inter_subset_right hy
  simp only [mem_union, mem_iUnion₂, mem_ofPred_eq, exists_prop]
  -- At most one edge breaks: the index can only drop at the root and rise at the leaves, and the
  -- index of `p` exceeds the sum of those of `q` and `r` by one.
  rcases hap with rfl | hap
  · rcases hbq with rfl | hbq
    · rcases hcr with rfl | hcr
      · exact Or.inl (Or.inl (Or.inl hy'))
      · have hcr' : c ≠ r := by rintro rfl; omega
        refine Or.inr ⟨c, ⟨by omega, ?_⟩, hy'⟩
        exact h₂.nonempty_unstableSet_inter_stableSet_of_mem_closure_stableSet_inter_stableSet
          hf₂ hcr' (by omega) ⟨y, hyS₂, hyc⟩
    · rcases hcr with rfl | hcr
      · have hbq' : b ≠ q := by rintro rfl; omega
        refine Or.inl (Or.inr ⟨b, ⟨by omega, ?_⟩, hy'⟩)
        exact h₁.nonempty_unstableSet_inter_stableSet_of_mem_closure_stableSet_inter_stableSet
          hf₁ hbq' (by omega) ⟨y, hyS₁, hyb⟩
      · omega
  · rcases hbq with rfl | hbq
    · rcases hcr with rfl | hcr
      · have hap' : a ≠ p := by rintro rfl; omega
        refine Or.inl (Or.inl (Or.inr ⟨a, ⟨by omega, ?_⟩, hy'⟩))
        exact h₀.nonempty_unstableSet_inter_stableSet_of_mem_closure_unstableSet_inter_unstableSet
          hf₀ hap' (by omega) ⟨y, hyU, hya⟩
      · omega
    · rcases hcr with rfl | hcr <;> omega

end IsMorseSmaleTriple

end IsAdaptedPseudoGradient

/-! ### Counting transverse Y-flow lines -/

namespace IsAdaptedPseudoGradient.IsMorseSmaleTriple

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
  (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (h₁ : hX₁.IsMorseSmale) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (h₂ : hX₂.IsMorseSmale) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
include h h₀ hf₀ h₁ hf₁ h₂ hf₂

/-- *The Morse diagonal of a Morse–Smale triple is a chain map exactly when the broken Y-flow lines
come in pairs.* For a Morse–Smale triple of Morse–Smale pseudo-gradients adapted to Morse functions,
the Morse diagonal $`\Delta` of the Y-slices satisfies
$`\Delta \circ \partial_0 = (\partial_1 \otimes 1 + 1 \otimes \partial_2) \circ \Delta` exactly
when, for all critical points $`p`, $`q` and $`r` of {lean}`f₀`, {lean}`f₁` and {lean}`f₂` with
$`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r) + 1`, the Y-flow lines from
$`p` to $`q` and $`r` broken at the root, at the first leaf and at the second leaf are evenly many
in total. -/
theorem morseDiagonalMap_comp_morseBoundary_eq_iff :
    morseDiagonalMap f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂) ∘ₗ h₀.morseBoundary hf₀ =
        ((h₁.morseBoundary hf₁).rTensor _ + (h₂.morseBoundary hf₂).lTensor _) ∘ₗ
          morseDiagonalMap f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂) ↔
      ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
        (r : criticalPoints 𝓘(ℝ, E) f₂), manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
          manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1 →
        Even ((morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r).ncard +
          (morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r).ncard +
          (morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r).ncard) :=
  TauCeti.morseDiagonalMap_comp_morseBoundary_eq_iff h₀ hf₀ h₁ hf₁ h₂ hf₂ fun _ _ _ hind ↦
    h.finite_morseYSlice h₀ h₁ h₂ hf₀ hf₁ hf₂ hind.le

/-- *The Leibniz rule of the cup product of a Morse–Smale triple holds exactly when the broken
Y-flow lines come in pairs.* For a Morse–Smale triple of Morse–Smale pseudo-gradients adapted to
Morse functions, the cup product of the Y-slices satisfies
$`\delta(a \cup b) = \delta a \cup b + a \cup \delta b` for all linear forms $`a` and $`b` on the
mod-two Morse chains exactly when, for all critical points $`p`, $`q` and $`r` of {lean}`f₀`,
{lean}`f₁` and {lean}`f₂` with
$`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r) + 1`, the Y-flow lines from
$`p` to $`q` and $`r` broken at the root, at the first leaf and at the second leaf are evenly many
in total. -/
theorem morseCupProduct_comp_morseBoundary_eq_iff :
    (∀ (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
        (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2),
        morseCupProduct f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂) a b ∘ₗ h₀.morseBoundary hf₀ =
          morseCupProduct f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂) (a ∘ₗ h₁.morseBoundary hf₁) b +
            morseCupProduct f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂) a
              (b ∘ₗ h₂.morseBoundary hf₂)) ↔
      ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
        (r : criticalPoints 𝓘(ℝ, E) f₂), manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
          manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1 →
        Even ((morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r).ncard +
          (morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r).ncard +
          (morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r).ncard) :=
  TauCeti.morseCupProduct_comp_morseBoundary_eq_iff h₀ hf₀ h₁ hf₁ h₂ hf₂ fun _ _ _ hind ↦
    h.finite_morseYSlice h₀ h₁ h₂ hf₀ hf₁ hf₂ hind.le

end IsAdaptedPseudoGradient.IsMorseSmaleTriple

end TauCeti
