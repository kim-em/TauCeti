/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.LinearAlgebra.Quotient.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Transverse metric flow trees

Let $`f_0`, $`f_1`, $`f_2`, $`f_3`, $`g` and $`g'` be Morse functions on a compact boundaryless
manifold $`M` of dimension $`n`, with pseudo-gradients $`X_0`, $`X_1`, $`X_2`, $`X_3`, $`Y` and
$`Y'` adapted to them. The associativity homotopy of the Morse cup product counts metric flow trees
with one root and three leaves, recorded by their signed internal length $`t` and their root vertex
$`v`: the points $`(t, v)` of the _tree slice_
{name}`TauCeti.IsAdaptedPseudoGradient.morseTreeSlice` from a critical point $`a` of $`f_0` to
critical points $`b`, $`c` and $`d` of $`f_1`, $`f_2` and $`f_3`. For $`t \le 0` they are the points
with $`v \in W^u_{X_0}(a) \cap W^s_{X_3}(d)` and
$`\Phi_Y^{-t}(v) \in W^s_{X_1}(b) \cap W^s_{X_2}(c)`; for $`t \ge 0` those with
$`v \in W^u_{X_0}(a) \cap W^s_{X_1}(b)` and $`\Phi_{Y'}^t(v) \in W^s_{X_2}(c) \cap W^s_{X_3}(d)`.
This file states the transversality condition under which the trees are counted and derives the
index count, the rigidity of the trees of the expected dimension zero, and their breaking.

*Transverse tree maps.* A tree of either shape is a point $`x = (t, v)` of $`\mathbb{R} \times M`
with $`v \in A \cap B` and $`\Phi x \in C \cap C'`, for four sets $`A`, $`B`, $`C` and $`C'` of $`M`
and a map $`\Phi : \mathbb{R} \times M \to M` carrying the root vertex to the inner vertex. These
are the points that the tree map $`(t, v) \mapsto (v, v, \Phi (t, v), \Phi (t, v))` sends into
$`A \times B \times C \times C'`. The tree map is transverse at $`x`
({forward}`TauCeti.IsTreeTransverseAt`) when the image of $`P \times T_v M` under its derivative
$`(\tau, w) \mapsto (w, w, d\Phi(\tau, w), d\Phi(\tau, w))` and the product of the tangent spaces of
the four sets span $`E \times E \times E \times E`; here $`P` is $`\mathbb{R}` for a family of trees
with moving length and $`0` for the trees of a fixed length. Then

* the codimensions of the four tangent spaces add up to at most $`\dim P + n`
  ({forward}`TauCeti.IsTreeTransverseAt.finrank_quotient_add_le`), and
* when they add up to exactly $`1 + n`, every tangent vector at $`x` of a set of trees is $`0`
  ({forward}`TauCeti.IsTreeTransverseAt.eq_zero_of_mem_mtangentConeAt`), since the derivative of the
  tree map followed by the quotient by the product of the tangent spaces is then onto between spaces
  of the same dimension, hence injective; so $`x` is not an accumulation point of the trees near it
  ({forward}`TauCeti.IsTreeTransverseAt.not_accPt`).

With a fixed length, the tree map of {name}`Prod.snd` is transverse at $`x` exactly when the tangent
spaces of the four sets at $`v` are in general position. This is preserved by rotating the last
three sets ({forward}`TauCeti.IsTreeTransverseAt.snd_bot_rotate`), and it makes the tree map of any
$`\Phi` with $`\Phi x = v`, whose derivative at $`x` is the identity on $`0 \times T_v M`,
transverse with a moving length ({forward}`TauCeti.IsTreeTransverseAt.of_snd_bot`).

*The Morse–Smale condition for trees.* The data are *Morse–Smale for trees*
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`) when at every point $`(t, v)` of every
tree slice the tree map is transverse: for $`t < 0` the map $`(t, v) \mapsto \Phi_Y^{-t}(v)` with
the sets $`W^u_{X_0}(a)`, $`W^s_{X_3}(d)`, $`W^s_{X_1}(b)` and $`W^s_{X_2}(c)`, for $`t > 0` the map
$`(t, v) \mapsto \Phi_{Y'}^t(v)` with $`W^u_{X_0}(a)`, $`W^s_{X_1}(b)`, $`W^s_{X_2}(c)` and
$`W^s_{X_3}(d)`, each with the moving length, and for $`t = 0` the four-valent vertex
$`v \in W^u_{X_0}(a) \cap W^s_{X_1}(b) \cap W^s_{X_2}(c) \cap W^s_{X_3}(d)` in general position, the
tree map of $`(t, v) \mapsto v` with a fixed length. The codimension of $`T W^u_{X_0}(a)` is
$`n - \operatorname{ind}(a)`, that of $`T W^s_{X_i}(b)` is $`\operatorname{ind}(b)`, and the tree
slice has expected dimension
$`\operatorname{ind}(a) - \operatorname{ind}(b) - \operatorname{ind}(c) - \operatorname{ind}(d) + 1`.
For Morse–Smale trees, with $`f_0` Morse:

* *Index count.* A tree slice is empty unless
  $`\operatorname{ind}(b) + \operatorname{ind}(c) + \operatorname{ind}(d) \le \operatorname{ind}(a) + 1`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.manifoldMorseIndex_add_le)}`IsMorseSmaleTree.manifoldMorseIndex_add_le`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.morseTreeSlice_eq_empty)}`IsMorseSmaleTree.morseTreeSlice_eq_empty`),
  and it has a tree of length zero only if
  $`\operatorname{ind}(b) + \operatorname{ind}(c) + \operatorname{ind}(d) \le \operatorname{ind}(a)`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.manifoldMorseIndex_add_le_of_fst_eq_zero)}`IsMorseSmaleTree.manifoldMorseIndex_add_le_of_fst_eq_zero`).
* *Rigidity.* When
  $`\operatorname{ind}(a) + 1 = \operatorname{ind}(b) + \operatorname{ind}(c) + \operatorname{ind}(d)`
  no tree has length zero
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.fst_ne_zero_of_mem_morseTreeSlice)}`IsMorseSmaleTree.fst_ne_zero_of_mem_morseTreeSlice`),
  and the tree slice is discrete
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.isDiscrete_morseTreeSlice)}`IsMorseSmaleTree.isDiscrete_morseTreeSlice`).
* *Breaking.* If moreover $`X_0`, $`X_1`, $`X_2` and $`X_3` are Morse–Smale, a limit in
  $`\mathbb{R} \times M` of trees from $`p` to $`q`, $`r` and $`s` is a tree from $`a` to $`b`, $`c`
  and $`d`, where the root can only break downwards ($`a = p` or
  $`\operatorname{ind}(a) < \operatorname{ind}(p)`) and each leaf only upwards ($`b = q` or
  $`\operatorname{ind}(q) < \operatorname{ind}(b)`, and likewise for the other two leaves)
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.exists_mem_morseTreeSlice_of_mem_closure)}`exists_mem_morseTreeSlice_of_mem_closure`).
* *Closedness.* Hence when
  $`\operatorname{ind}(p) + 1 = \operatorname{ind}(q) + \operatorname{ind}(r) + \operatorname{ind}(s)`
  the tree slice is closed in $`\mathbb{R} \times M`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.isClosed_morseTreeSlice)}`IsMorseSmaleTree.isClosed_morseTreeSlice`),
  and its trees of bounded length are finitely many
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.finite_morseTreeSlice_inter_of_isCompact)}`IsMorseSmaleTree.finite_morseTreeSlice_inter_of_isCompact`).
* *One-dimensional ends at bounded length.* When
  $`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r) + \operatorname{ind}(s)`
  the tree slice has expected dimension one, and its closure in $`\mathbb{R} \times M` adds only
  trees broken once, at the root or at one of the three leaves
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.closure_morseTreeSlice_subset)}`IsMorseSmaleTree.closure_morseTreeSlice_subset`).

A limit in $`\mathbb{R} \times M` has bounded length, so these statements see the trees broken at
the root and at the leaves, but not those broken along their internal edge, which arise as the
length tends to $`\pm\infty`. Those are treated in
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.LongEdge`: for
Morse–Smale pseudo-gradients adapted to Morse functions, with the triples of both bracketings
Morse–Smale
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Transverse")}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`),
they do not occur among the rigid trees, which makes the rigid tree slices finite, and the limits at
infinite length of the one-dimensional tree slices are trees broken along their internal edge. That
every broken tree of {module}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Basic`
is the limit of exactly one end of a one-dimensional tree slice needs the gluing of trees with long
internal edges, which is not treated here; its local existence and uniqueness are
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Gluing`.

The arguments follow those for a one-parameter family of pairs in
{module}`TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Basic`, with the tree map in place
of the family of maps.

## Main declarations

* {forward}`TauCeti.IsTreeTransverseAt`: transversality of a tree map, with
  {forward}`TauCeti.IsTreeTransverseAt.finrank_quotient_add_le`,
  {forward}`TauCeti.IsTreeTransverseAt.eq_zero_of_mem_mtangentConeAt` and
  {forward}`TauCeti.IsTreeTransverseAt.not_accPt`.
* {forward}`TauCeti.IsTreeTransverseAt.of_snd_bot` and
  {forward}`TauCeti.IsTreeTransverseAt.snd_bot_rotate`: transversality at a four-valent vertex.

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree)}`IsMorseSmaleTree`: the
  Morse–Smale condition for metric flow trees, with its unfolding
  {forward (full := TauCeti.IsAdaptedPseudoGradient.isMorseSmaleTree_iff)}`isMorseSmaleTree_iff` and
  its pointwise forms
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.isTreeTransverseAt_of_fst_neg)}`IsMorseSmaleTree.isTreeTransverseAt_of_fst_neg`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.isTreeTransverseAt_of_fst_pos)}`IsMorseSmaleTree.isTreeTransverseAt_of_fst_pos`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.isTreeTransverseAt_of_fst_eq_zero)}`IsMorseSmaleTree.isTreeTransverseAt_of_fst_eq_zero`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.manifoldMorseIndex_add_le)}`IsMorseSmaleTree.manifoldMorseIndex_add_le`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.manifoldMorseIndex_add_le_of_fst_eq_zero)}`IsMorseSmaleTree.manifoldMorseIndex_add_le_of_fst_eq_zero`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.morseTreeSlice_eq_empty)}`IsMorseSmaleTree.morseTreeSlice_eq_empty`:
  the index count.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.fst_ne_zero_of_mem_morseTreeSlice)}`IsMorseSmaleTree.fst_ne_zero_of_mem_morseTreeSlice`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.not_accPt_morseTreeSlice)}`IsMorseSmaleTree.not_accPt_morseTreeSlice`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.isDiscrete_morseTreeSlice)}`IsMorseSmaleTree.isDiscrete_morseTreeSlice`:
  rigidity.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.exists_mem_morseTreeSlice_of_mem_closure)}`exists_mem_morseTreeSlice_of_mem_closure`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.isClosed_morseTreeSlice)}`IsMorseSmaleTree.isClosed_morseTreeSlice`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.finite_morseTreeSlice_inter_of_isCompact)}`IsMorseSmaleTree.finite_morseTreeSlice_inter_of_isCompact`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.closure_morseTreeSlice_subset)}`IsMorseSmaleTree.closure_morseTreeSlice_subset`:
  breaking at bounded length.

## References

* K. Fukaya, _Morse homotopy, A∞-category, and Floer homologies_, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (flow trees for several Morse
  functions and their transversality).
* S. Mescher, _Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology_,
  arXiv:1611.07916, §§1–5 (moduli spaces of metric trees with three leaves, their transversality
  and dimension).
-/

public section

open Function Set
open scoped ContDiff Filter Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### Transverse tree maps -/

section TreeTransverse

variable {Φ : ℝ × M → M} {P : Submodule ℝ ℝ} {A B C C' : Set M} {x : ℝ × M}

variable (E) in
/-- *Transversality of a tree map.* For four sets {lean}`A`, {lean}`B`, {lean}`C` and {lean}`C'` of
{lean}`M`, a map $`\Phi : \mathbb{R} \times M \to M` and a space {lean}`P` of parameter directions,
the tree map $`(t, v) \mapsto (v, v, \Phi (t, v), \Phi (t, v))` is transverse at $`x = (t, v)` to
$`A \times B \times C \times C'`: the image of $`P \times T_v M` under its derivative
$`(\tau, w) \mapsto (w, w, d\Phi(\tau, w), d\Phi(\tau, w))`, together with the product of the
tangent spaces of {lean}`A` and {lean}`B` at $`v` and of {lean}`C` and {lean}`C'` at {lean}`Φ x`,
spans $`E \times E \times E \times E`. The points $`(t, v)` with $`v \in A \cap B` and
$`\Phi (t, v) \in C \cap C'` are trees with root vertex $`v` and inner vertex $`\Phi (t, v)`. -/
def IsTreeTransverseAt (Φ : ℝ × M → M) (P : Submodule ℝ ℝ) (A B C C' : Set M) (x : ℝ × M) :
    Prop :=
  ((P.prod ⊤).map ((LinearMap.snd ℝ ℝ E).prod ((LinearMap.snd ℝ ℝ E).prod
      ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap.prod
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap))) :
      Submodule ℝ (E × E × E × E)) ⊔
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2)).prod
      ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)).prod
        ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x))).prod
          (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x))))) = ⊤

/-- The unfolding of {name}`TauCeti.IsTreeTransverseAt`. -/
theorem isTreeTransverseAt_iff :
    IsTreeTransverseAt E Φ P A B C C' x ↔
      ((P.prod ⊤).map ((LinearMap.snd ℝ ℝ E).prod ((LinearMap.snd ℝ ℝ E).prod
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap.prod
            (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap))) :
          Submodule ℝ (E × E × E × E)) ⊔
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2)).prod
          ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)).prod
            ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x))).prod
              (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x))))) = ⊤ :=
  Iff.rfl

/-- *The derivative of a tree map on $`(0, w)`.* If the derivative of {lean}`Ψ` at {lean}`x` is the
identity on $`0 \times E`, then the derivative
$`(\tau, w) \mapsto (w, w, d\Psi(\tau, w), d\Psi(\tau, w))` of the tree map of {lean}`Ψ` at
{lean}`x` sends $`(0, w)` to $`(w, w, w, w)`. -/
theorem snd_prod_snd_prod_mfderiv_prod_mfderiv_apply_zero_mk {Ψ : ℝ × M → M}
    (hΨ : ∀ w : E, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Ψ x ((0 : ℝ), w) = w) (w : E) :
    ((LinearMap.snd ℝ ℝ E).prod ((LinearMap.snd ℝ ℝ E).prod
      ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Ψ x).toLinearMap.prod
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Ψ x).toLinearMap))) ((0 : ℝ), w) = (w, w, w, w) := by
  -- By definition of `LinearMap.prod`, the left side is `(w, w, dΨ (0, w), dΨ (0, w))`. Its last
  -- two components lie in the tangent space at `Ψ x`, which is `E` only by definition, so `hΨ`
  -- can be rewritten only once the tuple is restated in `E × E × E × E`.
  change ((w, w, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Ψ x ((0 : ℝ), w),
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Ψ x ((0 : ℝ), w)) : E × E × E × E) = (w, w, w, w)
  rw [hΨ]

/-- *Transversality at a four-valent vertex for a tree map extending it.* If the tree map of
{name}`Prod.snd` is transverse at {lean}`x` to $`A \times B \times C \times C'` with a fixed length,
so that the tangent spaces of the four sets at {lean}`x.2` are in general position, then the tree
map of any $`\Phi : \mathbb{R} \times M \to M` with {lean}`Φ x = x.2` whose derivative at {lean}`x`
is the identity on $`0 \times E` is transverse at {lean}`x` with a moving length. -/
theorem IsTreeTransverseAt.of_snd_bot (h : IsTreeTransverseAt E Prod.snd ⊥ A B C C' x)
    (hΦx : Φ x = x.2)
    (hdΦ : ∀ w : E, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x ((0 : ℝ), w) = w) :
    IsTreeTransverseAt E Φ ⊤ A B C C' x := by
  rw [isTreeTransverseAt_iff] at h ⊢
  have hT (S : Set M) : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S (Φ x)) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S x.2) := by
    rw [hΦx]
  rw [hT C, hT C']
  refine eq_top_iff.2 (h.symm.le.trans (sup_le_sup_right ?_ _))
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨t, w⟩ := v
  obtain rfl : t = 0 := by simpa using hv.1
  refine ⟨((0 : ℝ), w), ⟨trivial, trivial⟩, ?_⟩
  exact (snd_prod_snd_prod_mfderiv_prod_mfderiv_apply_zero_mk hdΦ w).trans
    (snd_prod_snd_prod_mfderiv_prod_mfderiv_apply_zero_mk (Ψ := Prod.snd)
      (fun w ↦ mfderiv_snd_apply x ((0 : ℝ), w)) w).symm

/-- *Rotating the last three sets preserves general position.* Transversality of the tree map of
{name}`Prod.snd` with a fixed length to $`A \times B \times C \times C'` gives it to
$`A \times C' \times B \times C`. -/
theorem IsTreeTransverseAt.snd_bot_rotate (h : IsTreeTransverseAt E Prod.snd ⊥ A B C C' x) :
    IsTreeTransverseAt E Prod.snd ⊥ A C' B C x := by
  have hsnd := snd_prod_snd_prod_mfderiv_prod_mfderiv_apply_zero_mk (E := E) (Ψ := Prod.snd)
    (fun w ↦ mfderiv_snd_apply x ((0 : ℝ), w))
  rw [isTreeTransverseAt_iff, eq_top_iff] at h ⊢
  rintro ⟨a, b, c, d⟩ -
  obtain ⟨_, ⟨⟨t, w⟩, hv, rfl⟩, z, hz, hyz⟩ :=
    Submodule.mem_sup.1 (h (Submodule.mem_top (x := (a, c, d, b))))
  obtain rfl : t = 0 := by simpa using hv.1
  replace hyz : ((w, w, w, w) : E × E × E × E) + z = (a, c, d, b) :=
    (congrArg (· + z) (hsnd w)).symm.trans hyz
  obtain ⟨z₁, z₂, z₃, z₄⟩ := z
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hyz
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hyz
  refine Submodule.mem_sup.2 ⟨_, ⟨((0 : ℝ), w), hv, rfl⟩, (z₁, z₄, z₂, z₃),
    ⟨hz.1, hz.2.2.2, hz.2.1, hz.2.2.1⟩, ?_⟩
  exact congrArg (· + (z₁, z₄, z₂, z₃)) (hsnd w)

variable [FiniteDimensional ℝ E]

/-- *The dimension count of a transverse tree map.* If the tree map is transverse at {lean}`x` to
$`A \times B \times C \times C'` with parameter directions {lean}`P`, then the codimensions of the
tangent spaces of {lean}`A` and {lean}`B` at {lean}`x.2` and of {lean}`C` and {lean}`C'` at
{lean}`Φ x` add up to at most $`\dim P + \dim E`. -/
theorem IsTreeTransverseAt.finrank_quotient_add_le (h : IsTreeTransverseAt E Φ P A B C C' x) :
    Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x))) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x))) ≤
      Module.finrank ℝ P + Module.finrank ℝ E := by
  -- The derivative of the tree map on `P × E`, followed by the quotient by the product of the
  -- tangent spaces, is onto.
  have hle := LinearMap.finrank_le_finrank_of_surjective
    (Submodule.surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top h)
  simp only [Submodule.finrank_quotient_prod] at hle
  rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_top] at hle
  omega

/-- *Trees transverse in the expected dimension zero have no tangent vectors.* Suppose the tree map
is transverse at {lean}`x` to $`A \times B \times C \times C'` with a moving length, and the
codimensions of the four tangent spaces add up to $`1 + \dim E`, so that the trees near {lean}`x`
have expected dimension zero. If {lean}`Φ` is differentiable at {lean}`x`, then every tangent vector
at {lean}`x` of a set {lean}`D` of trees, points $`y` with the second component of $`y` in
$`A \cap B` and $`\Phi y \in C \cap C'`, is $`0`. -/
theorem IsTreeTransverseAt.eq_zero_of_mem_mtangentConeAt (h : IsTreeTransverseAt E Φ ⊤ A B C C' x)
    (hdim : Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x))) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x))) =
      1 + Module.finrank ℝ E)
    (hΦ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x) {D : Set (ℝ × M)}
    (hD : D ⊆ {y | y.2 ∈ A ∧ y.2 ∈ B ∧ Φ y ∈ C ∧ Φ y ∈ C'}) {v : ℝ × E}
    (hv : v ∈ mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E)) D x) : v = 0 := by
  -- The root components of `v` are tangent to `A` and `B`, since `D ⊆ univ ×ˢ A` and
  -- `D ⊆ univ ×ˢ B`.
  have hroot {S : Set M} (hS : D ⊆ univ ×ˢ S) :
      v.2 ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S x.2) :=
    Submodule.subset_span (mtangentConeAt_prod_subset (mtangentConeAt_mono hS x hv)).2
  -- The derivative of `Φ` carries `v` to a vector tangent to `C` and `C'`, since `Φ '' D ⊆ C` and
  -- `Φ '' D ⊆ C'`.
  have hinner {S : Set M} (hS : Φ '' D ⊆ S) :
      mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x v ∈
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S (Φ x)) :=
    Submodule.subset_span (mtangentConeAt_mono hS _
      (hΦ.hasMFDerivAt.hasMFDerivWithinAt.mapsTo_mtangentConeAt hv))
  -- The derivative of the tree map followed by the quotient is onto from `ℝ × E`, which has the
  -- dimension of the quotient, so it is injective.
  refine Submodule.eq_zero_of_map_sup_eq_top_of_finrank_eq h ?_ (by simp) ?_
  · simp only [Submodule.finrank_quotient_prod]
    rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_top, finrank_top,
      Module.finrank_self]
    omega
  · refine ⟨hroot fun y hy ↦ ⟨trivial, (hD hy).1⟩, hroot fun y hy ↦ ⟨trivial, (hD hy).2.1⟩,
      hinner ?_, hinner ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (hD hy).2.2.1
    · rintro _ ⟨y, hy, rfl⟩
      exact (hD hy).2.2.2

/-- *Trees transverse in the expected dimension zero are isolated.* Suppose the tree map is
transverse at {lean}`x` to $`A \times B \times C \times C'` with a moving length, the codimensions
of the four tangent spaces add up to $`1 + \dim E`, and {lean}`Φ` is differentiable at {lean}`x`. If
near {lean}`x` the points of a set {lean}`S` are trees, points $`y` with the second component of
$`y` in $`A \cap B` and $`\Phi y \in C \cap C'`, then {lean}`x` is not an accumulation point of
{lean}`S`. -/
theorem IsTreeTransverseAt.not_accPt (htr : IsTreeTransverseAt E Φ ⊤ A B C C' x)
    (hdim : Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x))) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x))) =
      1 + Module.finrank ℝ E)
    (hΦ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x) {S N : Set (ℝ × M)}
    (hN : N ∈ 𝓝 x) (hSN : S ∩ N ⊆ {y | y.2 ∈ A ∧ y.2 ∈ B ∧ Φ y ∈ C ∧ Φ y ∈ C'}) :
    ¬AccPt x (𝓟 S) := fun hacc ↦ by
  -- An accumulation point of `S` is one of `S ∩ N`, at which `S ∩ N` would have a nonzero tangent
  -- vector.
  have hacc' : AccPt x (𝓟 (S ∩ N)) := inter_comm N S ▸ hacc.nhds_inter hN
  obtain ⟨v, hv, hv0⟩ := mtangentConeAt_nonempty_of_properSpace (I := 𝓘(ℝ).prod 𝓘(ℝ, E)) hacc'
  exact hv0 (htr.eq_zero_of_mem_mtangentConeAt hdim hΦ hSN hv)

end TreeTransverse

/-! ### The Morse–Smale condition for metric flow trees -/

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {a b c d p q r s : M} {x : ℝ × M}

/-- *The Morse–Smale condition for metric flow trees.* At every point $`x = (t, v)` of every tree
slice from $`a` to $`b`, $`c` and $`d`, the tree map is transverse
({name}`TauCeti.IsTreeTransverseAt`):

* for $`t < 0`, the tree map of $`(t, v) \mapsto \Phi_Y^{-t}(v)`, with a moving length, to
  $`W^u_{X_0}(a) \times W^s_{X_3}(d) \times W^s_{X_1}(b) \times W^s_{X_2}(c)`;
* for $`t > 0`, the tree map of $`(t, v) \mapsto \Phi_{Y'}^t(v)`, with a moving length, to
  $`W^u_{X_0}(a) \times W^s_{X_1}(b) \times W^s_{X_2}(c) \times W^s_{X_3}(d)`;
* for $`t = 0`, the tree map of $`(t, v) \mapsto v`, with a fixed length, to
  $`W^u_{X_0}(a) \times W^s_{X_1}(b) \times W^s_{X_2}(c) \times W^s_{X_3}(d)`: the tangent spaces of
  the four manifolds at the four-valent vertex $`v` are in general position.

Only critical points $`a`, $`b`, $`c` and $`d` matter, since the other unstable and stable manifolds
are empty. -/
def IsMorseSmaleTree (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
    (hY : IsAdaptedPseudoGradient g Y) (hY' : IsAdaptedPseudoGradient g' Y') : Prop :=
  ∀ ⦃a b c d : M⦄ ⦃x : ℝ × M⦄, x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d →
    (x.1 < 0 → IsTreeTransverseAt E (fun y : ℝ × M ↦ hY.flow (-y.1) y.2) ⊤
      (hX₀.flow.unstableSet a) (hX₃.flow.stableSet d) (hX₁.flow.stableSet b)
      (hX₂.flow.stableSet c) x) ∧
    (0 < x.1 → IsTreeTransverseAt E (fun y : ℝ × M ↦ hY'.flow y.1 y.2) ⊤
      (hX₀.flow.unstableSet a) (hX₁.flow.stableSet b) (hX₂.flow.stableSet c)
      (hX₃.flow.stableSet d) x) ∧
    (x.1 = 0 → IsTreeTransverseAt E Prod.snd ⊥
      (hX₀.flow.unstableSet a) (hX₁.flow.stableSet b) (hX₂.flow.stableSet c)
      (hX₃.flow.stableSet d) x)

/-- The unfolding of {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`. -/
theorem isMorseSmaleTree_iff {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
    {hX₃ : IsAdaptedPseudoGradient f₃ X₃} {hY : IsAdaptedPseudoGradient g Y}
    {hY' : IsAdaptedPseudoGradient g' Y'} :
    IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY' ↔
      ∀ ⦃a b c d : M⦄ ⦃x : ℝ × M⦄, x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d →
        (x.1 < 0 → IsTreeTransverseAt E (fun y : ℝ × M ↦ hY.flow (-y.1) y.2) ⊤
          (hX₀.flow.unstableSet a) (hX₃.flow.stableSet d) (hX₁.flow.stableSet b)
          (hX₂.flow.stableSet c) x) ∧
        (0 < x.1 → IsTreeTransverseAt E (fun y : ℝ × M ↦ hY'.flow y.1 y.2) ⊤
          (hX₀.flow.unstableSet a) (hX₁.flow.stableSet b) (hX₂.flow.stableSet c)
          (hX₃.flow.stableSet d) x) ∧
        (x.1 = 0 → IsTreeTransverseAt E Prod.snd ⊥
          (hX₀.flow.unstableSet a) (hX₁.flow.stableSet b) (hX₂.flow.stableSet c)
          (hX₃.flow.stableSet d) x) :=
  Iff.rfl

namespace IsMorseSmaleTree

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}

/-- *The pointwise form of {name}`IsMorseSmaleTree` for trees of the first shape.* At a tree of
negative length the tree map of $`(t, v) \mapsto \Phi_Y^{-t}(v)` is transverse to
$`W^u_{X_0}(a) \times W^s_{X_3}(d) \times W^s_{X_1}(b) \times W^s_{X_2}(c)`. -/
theorem isTreeTransverseAt_of_fst_neg (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) (ht : x.1 < 0) :
    IsTreeTransverseAt E (fun y : ℝ × M ↦ hY.flow (-y.1) y.2) ⊤ (hX₀.flow.unstableSet a)
      (hX₃.flow.stableSet d) (hX₁.flow.stableSet b) (hX₂.flow.stableSet c) x :=
  (h hx).1 ht

/-- *The pointwise form of {name}`IsMorseSmaleTree` for trees of the second shape.* At a tree of
positive length the tree map of $`(t, v) \mapsto \Phi_{Y'}^t(v)` is transverse to
$`W^u_{X_0}(a) \times W^s_{X_1}(b) \times W^s_{X_2}(c) \times W^s_{X_3}(d)`. -/
theorem isTreeTransverseAt_of_fst_pos (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) (ht : 0 < x.1) :
    IsTreeTransverseAt E (fun y : ℝ × M ↦ hY'.flow y.1 y.2) ⊤ (hX₀.flow.unstableSet a)
      (hX₁.flow.stableSet b) (hX₂.flow.stableSet c) (hX₃.flow.stableSet d) x :=
  (h hx).2.1 ht

/-- *The pointwise form of {name}`IsMorseSmaleTree` at a four-valent vertex.* At a tree of length
zero the tangent spaces of $`W^u_{X_0}(a)`, $`W^s_{X_1}(b)`, $`W^s_{X_2}(c)` and $`W^s_{X_3}(d)` are
in general position. -/
theorem isTreeTransverseAt_of_fst_eq_zero (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) (ht : x.1 = 0) :
    IsTreeTransverseAt E Prod.snd ⊥ (hX₀.flow.unstableSet a) (hX₁.flow.stableSet b)
      (hX₂.flow.stableSet c) (hX₃.flow.stableSet d) x :=
  (h hx).2.2 ht

end IsMorseSmaleTree

/-- The codimensions of the tangent spaces of an unstable manifold $`W^u(a)` and of three stable
manifolds $`W^s(b_1)`, $`W^s(b_2)` and $`W^s(b_3)`, at points of them, are
$`n - \operatorname{ind}(a)`, $`\operatorname{ind}(b_1)`, $`\operatorname{ind}(b_2)` and
$`\operatorname{ind}(b_3)`. -/
theorem finrank_quotient_add_finrank_quotient_add_finrank_quotient_add
    {φ₀ φ₁ φ₂ φ₃ : M → ℝ} {Z₀ Z₁ Z₂ Z₃ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hZ₀ : IsAdaptedPseudoGradient φ₀ Z₀) (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁)
    (hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂) (hZ₃ : IsAdaptedPseudoGradient φ₃ Z₃)
    (hφ₀ : IsMorse 𝓘(ℝ, E) φ₀) {b₁ b₂ b₃ y₀ y₁ y₂ y₃ : M} (h₀ : y₀ ∈ hZ₀.flow.unstableSet a)
    (h₁ : y₁ ∈ hZ₁.flow.stableSet b₁) (h₂ : y₂ ∈ hZ₂.flow.stableSet b₂)
    (h₃ : y₃ ∈ hZ₃.flow.stableSet b₃) :
    Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hZ₀.flow.unstableSet a) y₀)) +
        Module.finrank ℝ
          (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hZ₁.flow.stableSet b₁) y₁)) +
        Module.finrank ℝ
          (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hZ₂.flow.stableSet b₂) y₂)) +
        Module.finrank ℝ
          (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hZ₃.flow.stableSet b₃) y₃)) +
        manifoldMorseIndex 𝓘(ℝ, E) φ₀ a =
      Module.finrank ℝ E + manifoldMorseIndex 𝓘(ℝ, E) φ₁ b₁ +
        manifoldMorseIndex 𝓘(ℝ, E) φ₂ b₂ + manifoldMorseIndex 𝓘(ℝ, E) φ₃ b₃ := by
  have hU := Submodule.finrank_quotient_add_finrank
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hZ₀.flow.unstableSet a) y₀))
  rw [hZ₀.finrank_span_mtangentConeAt_unstableSet hφ₀ h₀] at hU
  rw [hZ₁.finrank_quotient_span_mtangentConeAt_stableSet h₁,
    hZ₂.finrank_quotient_span_mtangentConeAt_stableSet h₂,
    hZ₃.finrank_quotient_span_mtangentConeAt_stableSet h₃]
  omega

namespace IsMorseSmaleTree

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}

/-- *The index count of a tree of length zero.* For Morse–Smale trees, if the tree slice from
{lean}`a` to {lean}`b`, {lean}`c` and {lean}`d` has a point {lean}`x` with {lean}`x.1 = 0`, then
$`\operatorname{ind}(b) + \operatorname{ind}(c) + \operatorname{ind}(d) \le \operatorname{ind}(a)`.
-/
theorem manifoldMorseIndex_add_le_of_fst_eq_zero (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d)
    (ht : x.1 = 0) :
    manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ c +
      manifoldMorseIndex 𝓘(ℝ, E) f₃ d ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
  obtain ⟨t, v⟩ := x
  obtain rfl : t = 0 := ht
  obtain ⟨ha, hb, hc, hd⟩ := (hX₀.mk_zero_mem_morseTreeSlice_iff hX₁ hX₂ hX₃ hY hY').1 hx
  have hle := (h.isTreeTransverseAt_of_fst_eq_zero hx rfl).finrank_quotient_add_le
  dsimp only at hle
  rw [finrank_bot] at hle
  have := finrank_quotient_add_finrank_quotient_add_finrank_quotient_add hX₀ hX₁ hX₂ hX₃ hf₀ ha hb
    hc hd
  omega

/-- *The index count of trees.* For Morse–Smale trees, if the tree slice from {lean}`a` to
{lean}`b`, {lean}`c` and {lean}`d` is nonempty, then
$`\operatorname{ind}(b) + \operatorname{ind}(c) + \operatorname{ind}(d) \le \operatorname{ind}(a) + 1`.
-/
theorem manifoldMorseIndex_add_le (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) :
    manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ c +
      manifoldMorseIndex 𝓘(ℝ, E) f₃ d ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 := by
  obtain ⟨t, v⟩ := x
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · obtain ⟨ha, hd, hb, hc⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' ht.le).1 hx
    have hle := (h.isTreeTransverseAt_of_fst_neg hx ht).finrank_quotient_add_le
    dsimp only at hle
    rw [finrank_top, Module.finrank_self] at hle
    have := finrank_quotient_add_finrank_quotient_add_finrank_quotient_add hX₀ hX₃ hX₁ hX₂ hf₀ ha hd
      hb hc
    omega
  · have := h.manifoldMorseIndex_add_le_of_fst_eq_zero hf₀ hx rfl
    omega
  · obtain ⟨ha, hb, hc, hd⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' ht.le).1 hx
    have hle := (h.isTreeTransverseAt_of_fst_pos hx ht).finrank_quotient_add_le
    dsimp only at hle
    rw [finrank_top, Module.finrank_self] at hle
    have := finrank_quotient_add_finrank_quotient_add_finrank_quotient_add hX₀ hX₁ hX₂ hX₃ hf₀ ha hb
      hc hd
    omega

/-- *The tree slice is empty when the leaves are too high.* For Morse–Smale trees, the tree slice
from {lean}`a` to {lean}`b`, {lean}`c` and {lean}`d` is empty when
$`\operatorname{ind}(a) + 1 < \operatorname{ind}(b) + \operatorname{ind}(c) + \operatorname{ind}(d)`.
-/
theorem morseTreeSlice_eq_empty (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 < manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ d) :
    hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hx ↦ (h.manifoldMorseIndex_add_le hf₀ hx).not_gt hind

/-- *Rigid trees have nonzero length.* For Morse–Smale trees, if
$`\operatorname{ind}(a) + 1 \le \operatorname{ind}(b) + \operatorname{ind}(c) + \operatorname{ind}(d)`,
then no tree from {lean}`a` to {lean}`b`, {lean}`c` and {lean}`d` has length zero: the four-valent
vertices form a space of expected dimension
$`\operatorname{ind}(a) - \operatorname{ind}(b) - \operatorname{ind}(c) - \operatorname{ind}(d) < 0`.
-/
theorem fst_ne_zero_of_mem_morseTreeSlice (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ d)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) : x.1 ≠ 0 := fun ht ↦ by
  have := h.manifoldMorseIndex_add_le_of_fst_eq_zero hf₀ hx ht
  omega

/-- *Rigid trees are isolated.* For Morse–Smale trees, with {lean}`f₀` Morse, if
$`\operatorname{ind}(a) + 1 \le \operatorname{ind}(b) + \operatorname{ind}(c) + \operatorname{ind}(d)`,
then no point of the tree slice from {lean}`a` to {lean}`b`, {lean}`c` and {lean}`d` is an
accumulation point of it. -/
theorem not_accPt_morseTreeSlice (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ d)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) :
    ¬AccPt x (𝓟 (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d)) := by
  have hle := h.manifoldMorseIndex_add_le hf₀ hx
  rcases (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hind hx).lt_or_gt with ht | ht
  · -- Near a tree of negative length the trees have negative length, and are trees of the first
    -- shape.
    obtain ⟨ha, hd, hb, hc⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' ht.le).1 hx
    refine (h.isTreeTransverseAt_of_fst_neg hx ht).not_accPt ?_
      ((hY.contMDiff_flow_uncurry.comp ((contMDiff_fst.neg).prodMk contMDiff_snd)).mdifferentiable
        (by simp) _)
      ((isOpen_lt continuous_fst continuous_const).mem_nhds ht) ?_
    · have := finrank_quotient_add_finrank_quotient_add_finrank_quotient_add hX₀ hX₃ hX₁ hX₂ hf₀ ha
        hd hb hc
      omega
    · rintro ⟨t', v'⟩ ⟨hy, ht' : t' < 0⟩
      exact (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' ht'.le).1 hy
  · -- Near a tree of positive length the trees have positive length, and are trees of the second
    -- shape.
    obtain ⟨ha, hb, hc, hd⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' ht.le).1 hx
    refine (h.isTreeTransverseAt_of_fst_pos hx ht).not_accPt ?_
      (hY'.contMDiff_flow_uncurry.mdifferentiable (by simp) _)
      ((isOpen_lt continuous_const continuous_fst).mem_nhds ht) ?_
    · have := finrank_quotient_add_finrank_quotient_add_finrank_quotient_add hX₀ hX₁ hX₂ hX₃ hf₀ ha
        hb hc hd
      omega
    · rintro ⟨t', v'⟩ ⟨hy, ht' : 0 < t'⟩
      exact (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' ht'.le).1 hy

/-- *Rigid tree slices are discrete.* For Morse–Smale trees, with {lean}`f₀` Morse, if
$`\operatorname{ind}(a) + 1 \le \operatorname{ind}(b) + \operatorname{ind}(c) + \operatorname{ind}(d)`,
then the tree slice from {lean}`a` to {lean}`b`, {lean}`c` and {lean}`d` is discrete. By
{name}`morseTreeSlice_eq_empty` it is empty unless
$`\operatorname{ind}(a) + 1 = \operatorname{ind}(b) + \operatorname{ind}(c) + \operatorname{ind}(d)`.
-/
theorem isDiscrete_morseTreeSlice (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ d) :
    IsDiscrete (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) :=
  isDiscrete_iff_discreteTopology.2 <| discreteTopology_of_noAccPts fun _ hx ↦
    h.not_accPt_morseTreeSlice hf₀ hind hx

end IsMorseSmaleTree

/-! ### Breaking of trees at bounded length -/

/-- The tree slice is the union of the trees of the first shape, of nonpositive length, and of the
trees of the second shape, of nonnegative length. -/
private theorem morseTreeSlice_eq_union (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hX₂ : IsAdaptedPseudoGradient f₂ X₂)
    (hX₃ : IsAdaptedPseudoGradient f₃ X₃) (hY : IsAdaptedPseudoGradient g Y)
    (hY' : IsAdaptedPseudoGradient g' Y') :
    hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s =
      {x | x.1 ≤ 0 ∧ x.2 ∈ hX₀.flow.unstableSet p ∧ x.2 ∈ hX₃.flow.stableSet s ∧
        hY.flow (-x.1) x.2 ∈ hX₁.flow.stableSet q ∧ hY.flow (-x.1) x.2 ∈ hX₂.flow.stableSet r} ∪
      {x | 0 ≤ x.1 ∧ x.2 ∈ hX₀.flow.unstableSet p ∧ x.2 ∈ hX₁.flow.stableSet q ∧
        hY'.flow x.1 x.2 ∈ hX₂.flow.stableSet r ∧ hY'.flow x.1 x.2 ∈ hX₃.flow.stableSet s} :=
  Set.ext fun _ ↦ hX₀.mem_morseTreeSlice hX₁ hX₂ hX₃ hY hY'

/-- A limit {lean}`x` of trees of the first shape from {lean}`p` to {lean}`q`, {lean}`r` and
{lean}`s` has nonpositive length, its root vertex in the closures of $`W^u_{X_0}(p)` and
$`W^s_{X_3}(s)`, and its inner vertex in the closures of $`W^s_{X_1}(q)` and $`W^s_{X_2}(r)`. -/
private theorem mem_closure_of_mem_closure_left
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
    (hY : IsAdaptedPseudoGradient g Y) {S : Set (ℝ × M)}
    (hS : ∀ y ∈ S, y.1 ≤ 0 ∧ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₃.flow.stableSet s ∧
      hY.flow (-y.1) y.2 ∈ hX₁.flow.stableSet q ∧ hY.flow (-y.1) y.2 ∈ hX₂.flow.stableSet r)
    (hx : x ∈ closure S) :
    x.1 ≤ 0 ∧ x.2 ∈ closure (hX₀.flow.unstableSet p) ∧ x.2 ∈ closure (hX₃.flow.stableSet s) ∧
      hY.flow (-x.1) x.2 ∈ closure (hX₁.flow.stableSet q) ∧
      hY.flow (-x.1) x.2 ∈ closure (hX₂.flow.stableSet r) := by
  have hΦ : Continuous fun y : ℝ × M ↦ hY.flow (-y.1) y.2 :=
    hY.contMDiff_flow_uncurry.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
  have ht := closure_minimal (fun y hy ↦ (hS y hy).1)
    (isClosed_le continuous_fst continuous_const) hx
  have hp := map_mem_closure continuous_snd hx fun y hy ↦ (hS y hy).2.1
  have hs := map_mem_closure continuous_snd hx fun y hy ↦ (hS y hy).2.2.1
  have hq := map_mem_closure hΦ hx fun y hy ↦ (hS y hy).2.2.2.1
  have hr := map_mem_closure hΦ hx fun y hy ↦ (hS y hy).2.2.2.2
  exact ⟨ht, hp, hs, hq, hr⟩

/-- A limit {lean}`x` of trees of the second shape from {lean}`p` to {lean}`q`, {lean}`r` and
{lean}`s` has nonnegative length, its root vertex in the closures of $`W^u_{X_0}(p)` and
$`W^s_{X_1}(q)`, and its inner vertex in the closures of $`W^s_{X_2}(r)` and $`W^s_{X_3}(s)`. -/
private theorem mem_closure_of_mem_closure_right
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
    (hY' : IsAdaptedPseudoGradient g' Y') {S : Set (ℝ × M)}
    (hS : ∀ y ∈ S, 0 ≤ y.1 ∧ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₁.flow.stableSet q ∧
      hY'.flow y.1 y.2 ∈ hX₂.flow.stableSet r ∧ hY'.flow y.1 y.2 ∈ hX₃.flow.stableSet s)
    (hx : x ∈ closure S) :
    0 ≤ x.1 ∧ x.2 ∈ closure (hX₀.flow.unstableSet p) ∧ x.2 ∈ closure (hX₁.flow.stableSet q) ∧
      hY'.flow x.1 x.2 ∈ closure (hX₂.flow.stableSet r) ∧
      hY'.flow x.1 x.2 ∈ closure (hX₃.flow.stableSet s) := by
  have hΦ : Continuous fun y : ℝ × M ↦ hY'.flow y.1 y.2 := hY'.contMDiff_flow_uncurry.continuous
  have ht := closure_minimal (fun y hy ↦ (hS y hy).1)
    (isClosed_le continuous_const continuous_fst) hx
  have hp := map_mem_closure continuous_snd hx fun y hy ↦ (hS y hy).2.1
  have hq := map_mem_closure continuous_snd hx fun y hy ↦ (hS y hy).2.2.1
  have hr := map_mem_closure hΦ hx fun y hy ↦ (hS y hy).2.2.2.1
  have hs := map_mem_closure hΦ hx fun y hy ↦ (hS y hy).2.2.2.2
  exact ⟨ht, hp, hq, hr, hs⟩

/-- If a limit {lean}`x` of trees from {lean}`p` to {lean}`q`, {lean}`r` and {lean}`s` is a tree
from {lean}`a` to {lean}`b`, {lean}`c` and {lean}`d`, then the closure of each unstable or stable
manifold of {lean}`p`, {lean}`q`, {lean}`r` and {lean}`s` meets the corresponding manifold of
{lean}`a`, {lean}`b`, {lean}`c` and {lean}`d`, at the vertex where the tree meets it. -/
private theorem nonempty_closure_inter_of_mem_closure_morseTreeSlice
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
    {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}
    (hx : x ∈ closure (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s))
    (hx' : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) :
    (closure (hX₀.flow.unstableSet p) ∩ hX₀.flow.unstableSet a).Nonempty ∧
      (closure (hX₁.flow.stableSet q) ∩ hX₁.flow.stableSet b).Nonempty ∧
      (closure (hX₂.flow.stableSet r) ∩ hX₂.flow.stableSet c).Nonempty ∧
      (closure (hX₃.flow.stableSet s) ∩ hX₃.flow.stableSet d).Nonempty := by
  obtain ⟨t, v⟩ := x
  rw [morseTreeSlice_eq_union hX₀ hX₁ hX₂ hX₃ hY hY', closure_union] at hx
  rcases hx with hx | hx
  · obtain ⟨ht, hp, hs, hq, hr⟩ :=
      mem_closure_of_mem_closure_left hX₀ hX₁ hX₂ hX₃ hY (fun _ hy ↦ hy) hx
    obtain ⟨ha, hd, hb, hc⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' ht).1 hx'
    exact ⟨⟨v, hp, ha⟩, ⟨_, hq, hb⟩, ⟨_, hr, hc⟩, ⟨v, hs, hd⟩⟩
  · obtain ⟨ht, hp, hq, hr, hs⟩ :=
      mem_closure_of_mem_closure_right hX₀ hX₁ hX₂ hX₃ hY' (fun _ hy ↦ hy) hx
    obtain ⟨ha, hb, hc, hd⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' ht).1 hx'
    exact ⟨⟨v, hp, ha⟩, ⟨v, hq, hb⟩, ⟨_, hr, hc⟩, ⟨_, hs, hd⟩⟩

/-- *Limits of trees at bounded length break at the root and at the leaves.* Let {lean}`X₀`,
{lean}`X₁`, {lean}`X₂` and {lean}`X₃` be Morse–Smale pseudo-gradients adapted to Morse functions. A
limit {lean}`x` in $`\mathbb{R} \times M` of trees from {lean}`p` to {lean}`q`, {lean}`r` and
{lean}`s` is a tree from $`a` to $`b`, $`c` and $`d` for points with $`a = p` or
$`\operatorname{ind}(a) < \operatorname{ind}(p)`, and $`b = q` or
$`\operatorname{ind}(q) < \operatorname{ind}(b)`, $`c = r` or
$`\operatorname{ind}(r) < \operatorname{ind}(c)`, $`d = s` or
$`\operatorname{ind}(s) < \operatorname{ind}(d)`, the indices being taken for {lean}`f₀`,
{lean}`f₁`, {lean}`f₂` and {lean}`f₃`. -/
theorem exists_mem_morseTreeSlice_of_mem_closure {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
    {hX₃ : IsAdaptedPseudoGradient f₃ X₃} {hY : IsAdaptedPseudoGradient g Y}
    {hY' : IsAdaptedPseudoGradient g' Y'} (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hx : x ∈ closure (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)) :
    ∃ a b c d, x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d ∧
      (a = p ∨ manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E) f₀ p) ∧
      (b = q ∨ manifoldMorseIndex 𝓘(ℝ, E) f₁ q < manifoldMorseIndex 𝓘(ℝ, E) f₁ b) ∧
      (c = r ∨ manifoldMorseIndex 𝓘(ℝ, E) f₂ r < manifoldMorseIndex 𝓘(ℝ, E) f₂ c) ∧
      (d = s ∨ manifoldMorseIndex 𝓘(ℝ, E) f₃ s < manifoldMorseIndex 𝓘(ℝ, E) f₃ d) := by
  -- Each vertex of the limit lies on the unstable or stable manifold of the critical point its
  -- orbit converges to, and these break from the given ones in the direction of the index.
  have hroot (y : M) (hy : y ∈ closure (hX₀.flow.unstableSet p)) :
      ∃ a, y ∈ hX₀.flow.unstableSet a ∧
        (a = p ∨ manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E) f₀ p) := by
    obtain ⟨a, -, hya⟩ := hX₀.exists_tendsto_atBot y
    have hya : y ∈ hX₀.flow.unstableSet a := Flow.mem_unstableSet.2 hya
    exact ⟨a, hya, or_iff_not_imp_left.2 fun hap ↦
      h₀.manifoldMorseIndex_lt_of_mem_closure_unstableSet_inter_unstableSet hf₀ hap ⟨y, hy, hya⟩⟩
  have hleaf {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
      {hX : IsAdaptedPseudoGradient f X} (hXs : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
      {q : M} (y : M) (hy : y ∈ closure (hX.flow.stableSet q)) :
      ∃ b, y ∈ hX.flow.stableSet b ∧
        (b = q ∨ manifoldMorseIndex 𝓘(ℝ, E) f q < manifoldMorseIndex 𝓘(ℝ, E) f b) := by
    obtain ⟨b, -, hyb⟩ := hX.exists_tendsto_atTop y
    have hyb : y ∈ hX.flow.stableSet b := Flow.mem_stableSet.2 hyb
    exact ⟨b, hyb, or_iff_not_imp_left.2 fun hbq ↦
      hXs.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet hf hbq ⟨y, hy, hyb⟩⟩
  rw [morseTreeSlice_eq_union hX₀ hX₁ hX₂ hX₃ hY hY', closure_union] at hx
  rcases hx with hx | hx
  · obtain ⟨ht, hp, hs, hq, hr⟩ :=
      mem_closure_of_mem_closure_left hX₀ hX₁ hX₂ hX₃ hY (fun _ hy ↦ hy) hx
    obtain ⟨a, ha, hap⟩ := hroot _ hp
    obtain ⟨b, hb, hbq⟩ := hleaf h₁ hf₁ _ hq
    obtain ⟨c, hc, hcr⟩ := hleaf h₂ hf₂ _ hr
    obtain ⟨d, hd, hds⟩ := hleaf h₃ hf₃ _ hs
    exact ⟨a, b, c, d, (hX₀.mem_morseTreeSlice hX₁ hX₂ hX₃ hY hY').2 (Or.inl ⟨ht, ha, hd, hb, hc⟩),
      hap, hbq, hcr, hds⟩
  · obtain ⟨ht, hp, hq, hr, hs⟩ :=
      mem_closure_of_mem_closure_right hX₀ hX₁ hX₂ hX₃ hY' (fun _ hy ↦ hy) hx
    obtain ⟨a, ha, hap⟩ := hroot _ hp
    obtain ⟨b, hb, hbq⟩ := hleaf h₁ hf₁ _ hq
    obtain ⟨c, hc, hcr⟩ := hleaf h₂ hf₂ _ hr
    obtain ⟨d, hd, hds⟩ := hleaf h₃ hf₃ _ hs
    exact ⟨a, b, c, d, (hX₀.mem_morseTreeSlice hX₁ hX₂ hX₃ hY hY').2 (Or.inr ⟨ht, ha, hb, hc, hd⟩),
      hap, hbq, hcr, hds⟩

namespace IsMorseSmaleTree

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}

/-- *Rigid tree slices are closed.* For Morse–Smale trees of Morse–Smale pseudo-gradients adapted to
Morse functions, if
$`\operatorname{ind}(p) + 1 \le \operatorname{ind}(q) + \operatorname{ind}(r) + \operatorname{ind}(s)`,
then the tree slice from {lean}`p` to {lean}`q`, {lean}`r` and {lean}`s` is closed in
$`\mathbb{R} \times M`. -/
theorem isClosed_morseTreeSlice (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    IsClosed (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  -- A limit can break neither at the root nor at a leaf: each break would make the leaves too high
  -- for the root of the limit.
  obtain ⟨a, b, c, d, hx', hap, hbq, hcr, hds⟩ :=
    exists_mem_morseTreeSlice_of_mem_closure h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hx
  have hle := h.manifoldMorseIndex_add_le hf₀ hx'
  obtain rfl : a = p := hap.resolve_right fun hlt ↦ by
    rcases hbq with rfl | hbq <;> rcases hcr with rfl | hcr <;> rcases hds with rfl | hds <;> omega
  obtain rfl : b = q := hbq.resolve_right fun hlt ↦ by
    rcases hcr with rfl | hcr <;> rcases hds with rfl | hds <;> omega
  obtain rfl : c = r := hcr.resolve_right fun hlt ↦ by rcases hds with rfl | hds <;> omega
  obtain rfl : d = s := hds.resolve_right fun hlt ↦ by omega
  exact hx'

/-- *Rigid trees of bounded length are finitely many.* For Morse–Smale trees of Morse–Smale
pseudo-gradients adapted to Morse functions, if
$`\operatorname{ind}(p) + 1 \le \operatorname{ind}(q) + \operatorname{ind}(r) + \operatorname{ind}(s)`,
then the trees from {lean}`p` to {lean}`q`, {lean}`r` and {lean}`s` in any compact subset of
$`\mathbb{R} \times M`, such as those of length in a bounded interval, are finitely many. -/
theorem finite_morseTreeSlice_inter_of_isCompact (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    {K : Set (ℝ × M)} (hK : IsCompact K) :
    (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ K).Finite :=
  (hK.inter_left (h.isClosed_morseTreeSlice h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind)).finite
    ((h.isDiscrete_morseTreeSlice hf₀ hind).mono inter_subset_left)

/-- *The ends of one-dimensional tree slices at bounded length are once broken.* For Morse–Smale
trees of Morse–Smale pseudo-gradients adapted to Morse functions, if
$`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r) + \operatorname{ind}(s)`,
then besides the tree slice from {lean}`p` to {lean}`q`, {lean}`r` and {lean}`s` itself, its closure
in $`\mathbb{R} \times M` meets only

* the tree slices from {lean}`a` to {lean}`q`, {lean}`r` and {lean}`s`, for the points {lean}`a`
  with $`\operatorname{ind}(a) + 1 = \operatorname{ind}(p)` reached by a trajectory of {lean}`X₀`
  from {lean}`p`: the trees broken at the root;
* the tree slices from {lean}`p` to $`b`, {lean}`r` and {lean}`s`, for the points $`b` with
  $`\operatorname{ind}(b) = \operatorname{ind}(q) + 1` from which a trajectory of {lean}`X₁` runs to
  {lean}`q`, and likewise at the second leaf with {lean}`X₂` and at the third leaf with {lean}`X₃`:
  the trees broken at a leaf. -/
theorem closure_morseTreeSlice_subset (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    closure (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) ⊆
      hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∪
        (⋃ a ∈ {a | manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₀ p ∧
            (hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a).Nonempty},
          hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a q r s) ∪
        (⋃ b ∈ {b | manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1 ∧
            (hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q).Nonempty},
          hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p b r s) ∪
        (⋃ c ∈ {c | manifoldMorseIndex 𝓘(ℝ, E) f₂ c = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1 ∧
            (hX₂.flow.unstableSet c ∩ hX₂.flow.stableSet r).Nonempty},
          hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q c s) ∪
        (⋃ d ∈ {d | manifoldMorseIndex 𝓘(ℝ, E) f₃ d = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1 ∧
            (hX₃.flow.unstableSet d ∩ hX₃.flow.stableSet s).Nonempty},
          hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r d) := by
  intro x hx
  obtain ⟨a, b, c, d, hx', hap, hbq, hcr, hds⟩ :=
    exists_mem_morseTreeSlice_of_mem_closure h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hx
  have hle := h.manifoldMorseIndex_add_le hf₀ hx'
  obtain ⟨hna, hnb, hnc, hnd⟩ := nonempty_closure_inter_of_mem_closure_morseTreeSlice hx hx'
  have ha₀ : manifoldMorseIndex 𝓘(ℝ, E) f₀ a ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ p := by
    rcases hap with rfl | hap <;> omega
  have hb₀ : manifoldMorseIndex 𝓘(ℝ, E) f₁ q ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ b := by
    rcases hbq with rfl | hbq <;> omega
  have hc₀ : manifoldMorseIndex 𝓘(ℝ, E) f₂ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₂ c := by
    rcases hcr with rfl | hcr <;> omega
  have hd₀ : manifoldMorseIndex 𝓘(ℝ, E) f₃ s ≤ manifoldMorseIndex 𝓘(ℝ, E) f₃ d := by
    rcases hds with rfl | hds <;> omega
  simp only [mem_union, mem_iUnion₂, mem_ofPred_eq, exists_prop]
  -- At most one end breaks, since the root can only drop and the leaves only rise, while the
  -- leaves of the limit are at most one above its root. A broken end is a trajectory, since the
  -- index changes by one there.
  rcases hap with rfl | hap
  · rcases hbq with rfl | hbq
    · rcases hcr with rfl | hcr
      · rcases hds with rfl | hds
        · exact Or.inl (Or.inl (Or.inl (Or.inl hx')))
        · refine Or.inr ⟨d, ⟨by omega, ?_⟩, hx'⟩
          exact h₃.nonempty_unstableSet_inter_stableSet_of_mem_closure_stableSet_inter_stableSet hf₃
            (by rintro rfl; omega) (by omega) hnd
      · rcases hds with rfl | hds
        · refine Or.inl (Or.inr ⟨c, ⟨by omega, ?_⟩, hx'⟩)
          exact h₂.nonempty_unstableSet_inter_stableSet_of_mem_closure_stableSet_inter_stableSet hf₂
            (by rintro rfl; omega) (by omega) hnc
        · omega
    · rcases hcr with rfl | hcr
      · rcases hds with rfl | hds
        · refine Or.inl (Or.inl (Or.inr ⟨b, ⟨by omega, ?_⟩, hx'⟩))
          exact h₁.nonempty_unstableSet_inter_stableSet_of_mem_closure_stableSet_inter_stableSet hf₁
            (by rintro rfl; omega) (by omega) hnb
        · omega
      · omega
  · rcases hbq with rfl | hbq
    · rcases hcr with rfl | hcr
      · rcases hds with rfl | hds
        · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ⟨by omega, ?_⟩, hx'⟩)))
          exact h₀.nonempty_unstableSet_inter_stableSet_of_mem_closure_unstableSet_inter_unstableSet
            hf₀ (by rintro rfl; omega) (by omega) hna
        · omega
      · omega
    · omega

end IsMorseSmaleTree

end IsAdaptedPseudoGradient

end TauCeti
