/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Manifold
-- Private: used only inside proofs.
import TauCeti.Geometry.Manifold.IsManifold.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.TangentCone.Curve
import TauCeti.Topology.Maps.GraphGerm
import scripts.DocRoles

set_option doc.verso true

/-!
# Trees of length zero are interior points of the tree slice

Let $`f_0`, $`f_1`, $`f_2`, $`f_3`, $`g` and $`g'` be Morse functions on a compact boundaryless
manifold $`M` of dimension $`n`, with pseudo-gradients $`X_0`, $`X_1`, $`X_2`, $`X_3`, $`Y` and
$`Y'` adapted to them. Let $`p`, $`q`, $`r` and $`s` be critical points with
$`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r) + \operatorname{ind}(s)`,
and suppose the trees are Morse–Smale ({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`).
The tree slice {name}`TauCeti.IsAdaptedPseudoGradient.morseTreeSlice` from $`p` to $`q`, $`r` and
$`s` is then one-dimensional, and its ends count the defects of the associativity homotopy of the
Morse cup product. Away from length zero it is a $`C^1` curve
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.exists_morseTreeSlice_fst_ne_zero_isManifold`).
At length zero the trees of the two shapes meet at a four-valent vertex
$`v \in W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r) \cap W^s_{X_3}(s)`, and this file shows
that for Morse–Smale trees such a vertex is not an end: near it, the tree slice is an arc crossing
length zero once, on which the length is a coordinate
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.exists_morseTreeSlice_inter_eq_image_of_fst_eq_zero)}`IsMorseSmaleTree.exists_morseTreeSlice_inter_eq_image_of_fst_eq_zero`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`). So the trees of negative length near
$`(0, v)`, of the first shape, continue through $`(0, v)` into the trees of positive length, of the
second shape, and no tree of length zero is an end of the one-dimensional tree slice.

*Transversality at a four-valent vertex.* The Morse–Smale condition at a tree $`x = (0, v)` of
length zero is the transversality of the tree map of {name}`Prod.snd` with a fixed length, which
says that the four tangent spaces at $`v` are in general position. It is preserved by rotating the
last three sets ({name}`TauCeti.IsTreeTransverseAt.snd_bot_rotate`), which carries the second
shape's order, the one the Morse–Smale condition gives, to the first's. For a map
$`\Phi : \mathbb{R} \times M \to M` with $`\Phi (0, w) = w`, such as
$`(t, w) \mapsto \Phi_{Y'}^t(w)` and $`(t, w) \mapsto \Phi_Y^{-t}(w)`, the derivative of $`\Phi` at
$`x` is the identity on $`0 \times T_v M`, so the tree map of $`\Phi` is transverse at $`x` with a
moving length ({name}`TauCeti.IsTreeTransverseAt.of_snd_bot`). When the codimensions of the four
tangent spaces add up to $`n`, the tangent spaces meet in $`0`, so no nonzero vector of the tree
tangent space of $`\Phi` at $`x` has length component $`0`
({name}`TauCeti.IsTreeTransverseAt.eq_zero_of_zero_mk_mem_treeTangent`).

*The arc through a four-valent vertex.* Extend the trees of each shape to all lengths: the points
$`(t, w)` with $`w \in W^u_{X_0}(p) \cap W^s_{X_3}(s)` and
$`\Phi_Y^{-t}(w) \in W^s_{X_1}(q) \cap W^s_{X_2}(r)`, and those with
$`w \in W^u_{X_0}(p) \cap W^s_{X_1}(q)` and $`\Phi_{Y'}^t(w) \in W^s_{X_2}(r) \cap W^s_{X_3}(s)`.
Each set is flattened near $`(0, v)` by a slice chart onto its tree tangent space
({name}`TauCeti.IsAdaptedPseudoGradient.exists_isSliceChart_morseTree`), a line not contained in
$`0 \times T_v M`. So the length has nonzero derivative along each of these curves, and parametrizes
it near $`(0, v)` ({name}`TauCeti.IsSliceChart.exists_inter_eq_image_of_mvfderiv_ne_zero`). The tree
slice near $`(0, v)` is the part of the first curve of length at most $`0` together with the part of
the second curve of length at least $`0`, and these glue to one arc
({name}`TauCeti.exists_inter_eq_image_of_arcs`).

The orientations of the two halves of the arc, and the broken trees at the ends of the tree slice,
are not treated here.

## Main declarations

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.exists_morseTreeSlice_inter_eq_image_of_fst_eq_zero)}`IsMorseSmaleTree.exists_morseTreeSlice_inter_eq_image_of_fst_eq_zero`:
  near a tree of length zero, a one-dimensional tree slice is an arc parametrized by the length.

## References

* K. Fukaya, _Morse homotopy, A∞-category, and Floer homologies_, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (flow trees for several Morse
  functions and their moduli spaces).
* S. Mescher, _Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology_,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (moduli spaces of flow trees
  modelled on metric trees with three leaves).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### Trees near a four-valent vertex -/

attribute [local instance low] chartedSpaceProd

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {x : ℝ × M}

/-- *Trees of one shape through a four-valent vertex form an arc parametrized by length.* Let
$`x = (0, v)` be a tree of length zero for a $`C^1` map $`\Phi : \mathbb{R} \times M \to M` with
$`\Phi (0, w) = w`, with
$`v \in W^u_{Z_0}(a) \cap W^s_{Z_1}(b) \cap W^s_{Z_2}(c) \cap W^s_{Z_3}(d)`, {lean}`φ₀` Morse and
$`\operatorname{ind}(a) = \operatorname{ind}(b) + \operatorname{ind}(c) + \operatorname{ind}(d)`. If
the four tangent spaces at $`v` are in general position, then near {lean}`x` the trees $`y` with
$`\operatorname{pr}_2(y) \in W^u(a) \cap W^s(b)` and $`\Phi y \in W^s(c) \cap W^s(d)` are the image
of an open set of lengths containing $`0` under a continuous map $`\gamma` with
$`\operatorname{pr}_1(\gamma(t)) = t`. -/
private theorem exists_inter_eq_image_of_fst_eq_zero {φ₀ φ₁ φ₂ φ₃ : M → ℝ}
    {Z₀ Z₁ Z₂ Z₃ : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hZ₀ : IsAdaptedPseudoGradient φ₀ Z₀)
    (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁) (hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂)
    (hZ₃ : IsAdaptedPseudoGradient φ₃ Z₃) (hφ₀ : IsMorse 𝓘(ℝ, E) φ₀) {a b c d : M}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) φ₀ a = manifoldMorseIndex 𝓘(ℝ, E) φ₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) φ₂ c + manifoldMorseIndex 𝓘(ℝ, E) φ₃ d)
    {Φ : ℝ × M → M} (hΦ0 : ∀ v, Φ (0, v) = v) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 Φ)
    (hx0 : x.1 = 0) (hx : x.2 ∈ hZ₀.flow.unstableSet a ∧ x.2 ∈ hZ₁.flow.stableSet b ∧
      Φ x ∈ hZ₂.flow.stableSet c ∧ Φ x ∈ hZ₃.flow.stableSet d)
    (h : IsTreeTransverseAt E Prod.snd ⊥ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
      (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) x) :
    ∃ (U : Set (ℝ × M)) (T : Set ℝ) (γ : ℝ → ℝ × M), IsOpen U ∧ x ∈ U ∧ IsOpen T ∧
      (0 : ℝ) ∈ T ∧ ContinuousOn γ T ∧ (∀ t ∈ T, (γ t).1 = t) ∧
      {y | y.2 ∈ hZ₀.flow.unstableSet a ∧ y.2 ∈ hZ₁.flow.stableSet b ∧
        Φ y ∈ hZ₂.flow.stableSet c ∧ Φ y ∈ hZ₃.flow.stableSet d} ∩ U = γ '' T := by
  obtain ⟨t, v⟩ := x
  obtain rfl : t = 0 := hx0
  -- The family `Φ (0, ·)` is the identity, so the derivative of `Φ` on `(0, w)` is `w`.
  have hdΦ (w : E) : mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ (0, v) ((0 : ℝ), w) = w := by
    have hd := (hΦ.mdifferentiableAt one_ne_zero (x := (0, v))).mfderiv_uncurry_apply_zero_mk
      (f := curry Φ) w
    rw [show curry Φ 0 = id from funext hΦ0, mfderiv_id] at hd
    -- `uncurry (curry Φ)` is `Φ`, and `ContinuousLinearMap.id` applied to `w` is `w`, both by
    -- definition; `ContinuousLinearMap.id_apply` does not rewrite here, as `w` is stated in `E`
    -- rather than in the tangent space at `v`.
    exact hd
  have hcodim := finrank_quotient_add_finrank_quotient_add_finrank_quotient_add hZ₀ hZ₁ hZ₂ hZ₃
    hφ₀ hx.1 hx.2.1 (hΦ0 v ▸ hx.2.2.1) (hΦ0 v ▸ hx.2.2.2)
  obtain ⟨q, hxq, hq, hs, hT, h1⟩ :=
    exists_isSliceChart_morseTree hZ₀ hZ₁ hZ₂ hZ₃ hφ₀ hΦ hx (h.of_snd_bot (hΦ0 v) hdΦ)
  replace h1 : Module.finrank ℝ (treeTangent E Φ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
      (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) ((0 : ℝ), v)) = 1 := by omega
  -- A nonzero tangent vector of the trees at `(0, v)` has nonzero length component, since the
  -- four tangent spaces at the four-valent vertex `v` meet in `0`.
  obtain ⟨τ, hτ, hτ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 h1.ge)
  have hτ1 : τ.1 ≠ 0 := fun hτ1 ↦ hτ0 <| Prod.ext hτ1 <|
    h.eq_zero_of_zero_mk_mem_treeTangent (by dsimp only at hcodim ⊢; omega) (hΦ0 v) hdΦ
      (by rw [show ((0 : ℝ), τ.2) = τ from Prod.ext hτ1.symm rfl]; exact hτ)
  have : IsManifold 𝓘(ℝ, ℝ × E) 1 (ℝ × M) := isManifold_chartedSpaceProd
  have hq' : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × E) 1 (ℝ × M) := by
    rw [modelWithCornersSelf_prod]
    exact hq
  have hg : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ) 1 Prod.fst ((0 : ℝ), v) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiffAt_fst
  have hgτ : mvfderiv 𝓘(ℝ, ℝ × E) Prod.fst ((0 : ℝ), v) τ ≠ 0 := by
    rw [modelWithCornersSelf_prod]
    -- `mvfderiv` of a real function is its `mfderiv` followed by the identity of `ℝ`. The vector
    -- `τ` is stated in `ℝ × E` rather than in the tangent space, so the unfolding lemma
    -- `mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply` does not rewrite here.
    change mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) Prod.fst ((0 : ℝ), v) τ ≠ 0
    rw [mfderiv_fst]
    exact hτ1
  exact hs.exists_inter_eq_image_of_mvfderiv_ne_zero one_ne_zero hq' h1 hxq hx hg
    (by rw [modelWithCornersSelf_prod, hT]; exact hτ) hgτ

namespace IsMorseSmaleTree

variable {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {p q r s : M} {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}

/-- *Trees of length zero are interior points of a one-dimensional tree slice.* For Morse–Smale
trees, with {lean}`f₀` Morse and
$`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r) + \operatorname{ind}(s)`,
let {lean}`x` be a tree of length zero from {lean}`p` to {lean}`q`, {lean}`r` and {lean}`s`. Then
near {lean}`x` the tree slice is an arc parametrized by the length: for some open neighbourhood $`U`
of {lean}`x` and some $`\varepsilon > 0`, the trees in $`U` are the points $`(t, \gamma t)` with
$`-\varepsilon < t < \varepsilon`, for a map $`\gamma` continuous on $`(-\varepsilon, \varepsilon)`
with $`\gamma(0)` equal to {lean}`x.2`. In particular {lean}`x` is not an end of the tree slice. -/
theorem exists_morseTreeSlice_inter_eq_image_of_fst_eq_zero
    (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (hx0 : x.1 = 0) :
    ∃ U : Set (ℝ × M), IsOpen U ∧ x ∈ U ∧ ∃ ε > 0, ∃ γ : ℝ → M,
      ContinuousOn γ (Ioo (-ε) ε) ∧ γ 0 = x.2 ∧
      hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ U = (fun t ↦ (t, γ t)) '' Ioo (-ε) ε := by
  obtain ⟨t, v⟩ := x
  obtain rfl : t = 0 := hx0
  obtain ⟨hp, hq, hr, hs⟩ := (hX₀.mk_zero_mem_morseTreeSlice_iff hX₁ hX₂ hX₃ hY hY').1 hx
  have h0 := h.isTreeTransverseAt_of_fst_eq_zero hx rfl
  -- The trees of the first shape, `Φ_Y^{-t}(w) ∈ W^s(q) ∩ W^s(r)` with `w ∈ W^u(p) ∩ W^s(s)`,
  -- extended to all lengths, form near `(0, v)` an arc parametrized by the length.
  obtain ⟨Um, Tm, cm, hUm, hxUm, hTm, h0Tm, hcm, hfstm, heqm⟩ :=
    exists_inter_eq_image_of_fst_eq_zero hX₀ hX₃ hX₁ hX₂ hf₀ (by omega)
      (Φ := fun y ↦ hY.flow (-y.1) y.2) (by simp)
      ((hY.contMDiff_flow_uncurry.comp ((contMDiff_fst.neg).prodMk contMDiff_snd)).of_le (by simp))
      rfl ⟨hp, hs, by simpa using hq, by simpa using hr⟩ h0.snd_bot_rotate
  -- The trees of the second shape, `Φ_{Y'}^t(w) ∈ W^s(r) ∩ W^s(s)` with
  -- `w ∈ W^u(p) ∩ W^s(q)`, likewise.
  obtain ⟨Up, Tp, cp, hUp, hxUp, hTp, h0Tp, hcp, hfstp, heqp⟩ :=
    exists_inter_eq_image_of_fst_eq_zero hX₀ hX₁ hX₂ hX₃ hf₀ hind
      (Φ := fun y ↦ hY'.flow y.1 y.2) (by simp) (hY'.contMDiff_flow_uncurry.of_le (by simp))
      rfl ⟨hp, hq, by simpa using hr, by simpa using hs⟩ h0
  -- The tree slice consists of the trees of the first shape at nonpositive lengths and of those
  -- of the second shape at nonnegative lengths.
  exact exists_inter_eq_image_of_arcs
    (fun y hy ↦ hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' hy)
    (fun y hy ↦ hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' hy) hUm hUp hTm hTp
    h0Tm h0Tp hcm hcp hfstm hfstp heqm heqp hx hxUm hxUp

end IsMorseSmaleTree

end IsAdaptedPseudoGradient

end TauCeti
