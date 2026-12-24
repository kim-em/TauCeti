/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Gluing.Transverse
public import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Manifold
import TauCeti.Topology.Homeomorph.Prod
import TauCeti.Topology.Instances.Real.IcoScale
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing a parametrized intersection at the source and at the target

Let $`f_0` and $`f_1` be Morse functions on a compact boundaryless manifold $`M`, with Morse–Smale
pseudo-gradients $`X_0` and $`X_1` adapted to them, and let $`\Phi : \mathbb{R} \to M \to M` be a
family with $`(\lambda, y) \mapsto \Phi(\lambda, y)` smooth, forming a Morse–Smale family
({name}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`). For critical points $`p` of
$`f_0` and $`b` of $`f_1` with $`\operatorname{ind}(p) = \operatorname{ind}(b)`, the parametrized
intersection ({name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSlice`) of the pairs
$`(\lambda, y)` with $`\lambda \in [0, 1]`, $`y \in W^u_{X_0}(p)` and
$`\Phi(\lambda, y) \in W^s_{X_1}(b)` is one-dimensional. For the transition maps of a family of
continuations these are the digon trajectories, and the ends of these one-dimensional spaces give
the digon identity $`\partial_1 \circ K + K \circ \partial_0 = F^0 + F^1`.

A limit of such pairs may break at the source
({name (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.closure_parametrizedPairSlice_subset)}`IsParametrizedMorseSmalePair.closure_parametrizedPairSlice_subset`):
a trajectory of $`X_0` from $`p` to a critical point $`a` with
$`\operatorname{ind}(p) = \operatorname{ind}(a) + 1`, followed by a point $`z = (\lambda_0, y_0)` of
the rigid parametrized intersection from $`a` to $`b`. This file shows that such a configuration is
an endpoint of the compactified one-dimensional parametrized intersection, when
$`0 < \lambda_0 < 1`, and likewise for the configurations broken at the target.

Near $`z` the parameter is a function $`\Lambda` of the point, and the set $`Z` swept near $`y_0` by
the preimages $`\Phi(\lambda)^{-1}(W^s_{X_1}(b))` is flattened by a chart and transverse to
$`W^u_{X_0}(a)`
({name (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.exists_isSliceChart_graph)}`IsParametrizedMorseSmalePair.exists_isSliceChart_graph`).
Gluing the trajectory from $`p` to $`a` into $`Z`
({name (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_homeomorph_Ico_of_isSliceChart)}`IsMorseSmale.exists_homeomorph_Ico_of_isSliceChart`)
gives a half-open arc of points of $`W^u_{X_0}(p) \cap Z`, and $`y \mapsto (\Lambda y, y)` carries
it onto the pairs of the parametrized intersection from $`p` to $`b` near $`z`.

*At the target*, the configuration is a point $`z = (\lambda_0, y_0)` of the rigid parametrized
intersection from $`p` to a critical point $`b` of $`f_1`, followed by a trajectory of $`X_1` from
$`b` to $`r` with $`\operatorname{ind}(b) = \operatorname{ind}(r) + 1`. When each $`\Phi(\lambda)`
has an inverse $`\Psi(\lambda)`, with $`(\lambda, w) \mapsto \Psi(\lambda, w)` smooth, as for the
transition maps of a family of continuations, reversing both fields turns it into a configuration
broken at the source: $`(\lambda, y) \mapsto (\lambda, \Phi(\lambda, y))` carries the parametrized
intersections of $`(X_0, X_1)` along $`\Phi` onto those of $`(-X_1, -X_0)` along $`\Psi`
({name}`TauCeti.IsAdaptedPseudoGradient.mem_parametrizedPairSlice_neg_iff`), and the reversed family
is again Morse–Smale
({name (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.neg)}`IsParametrizedMorseSmalePair.neg`).
The gluing at the source for the reversed family, read back through $`\Psi`, gives the half-open
arcs at the target.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.exists_homeomorph_Ico_of_source)}`exists_homeomorph_Ico_of_source`:
  recording a pair $`(\lambda, y)` of the parametrized intersection by the point of the $`X_0`-orbit
  of $`y` on the level of a point $`a_1` of the trajectory from $`p` to $`a`, the configuration
  broken at the source has a neighbourhood among these records homeomorphic to a half-open interval
  $`[0, \delta)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.mem_closure_parametrizedPairSlice_of_source)}`mem_closure_parametrizedPairSlice_of_source`:
  a configuration broken at the source is a limit of pairs of the parametrized intersection.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.exists_homeomorph_Ico_of_target)}`exists_homeomorph_Ico_of_target`:
  for a family with a smooth inverse family, recording a pair $`(\lambda, y)` of the parametrized
  intersection by the point of the $`X_1`-orbit of $`\Phi(\lambda, y)` on the level of a point
  $`a_2` of the trajectory from $`b` to $`r`, the configuration broken at the target has a
  neighbourhood among these records homeomorphic to a half-open interval $`[0, \delta)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.mem_closure_parametrizedPairSlice_of_target)}`mem_closure_parametrizedPairSlice_of_target`:
  a configuration broken at the target is a limit of pairs of the parametrized intersection.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (homotopic continuations: the ends of the
  one-dimensional moduli spaces of the one-parameter family give the chain homotopy).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories) and Chapter 6 (invariance of Morse homology by
  continuation).
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {Φ Ψ : ℝ → M → M}
  {p a b r a₁ a₂ : M} {z : ℝ × M}

namespace IsAdaptedPseudoGradient

namespace IsParametrizedMorseSmalePair

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-- *Half-open charts at the source.* Let the family be Morse–Smale with
$`(\lambda, y) \mapsto \Phi(\lambda, y)` smooth and {lean}`X₀` Morse–Smale, let {lean}`a₁` be a
point of a trajectory of {lean}`X₀` from {lean}`p` to a critical point {lean}`a` with
$`\operatorname{ind}(p) = \operatorname{ind}(a) + 1`, and let $`z = (\lambda_0, y_0)` be a point of
the parametrized intersection from {lean}`a` to {lean}`b`, where
$`\operatorname{ind}(b) = \operatorname{ind}(a) + 1` and $`0 < \lambda_0 < 1`. Record a pair $`x` of
the one-dimensional parametrized intersection from {lean}`p` to {lean}`b` by $`(w, x)`, where $`w`
is the point of the {lean}`X₀`-orbit of the second component of $`x`
on the level of {lean}`a₁`, and the configuration
broken at the source by $`(a_1, z)`. Then $`(a_1, z)` has a neighbourhood among these records
homeomorphic to a half-open interval $`[0, \delta)`, with $`(a_1, z)` corresponding to $`0`. -/
theorem exists_homeomorph_Ico_of_source (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (ha₁ : a₁ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b) (hz₁ : z.1 ∈ Ioo 0 1) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, z) ∧
      N ⊆ insert (a₁, z) {w | w.2 ∈ hX₀.parametrizedPairSlice hX₁ Φ p b ∧
        f₀ w.1 = f₀ a₁ ∧ ∃ t, hX₀.flow t w.1 = w.2.2} ∧
      N ∈ 𝓝[insert (a₁, z) {w | w.2 ∈ hX₀.parametrizedPairSlice hX₁ Φ p b ∧
        f₀ w.1 = f₀ a₁ ∧ ∃ t, hX₀.flow t w.1 = w.2.2}] (a₁, z) := by
  -- Near `z` the parameter is a function `Λ` on a transverse set `Z ∋ y₀`; glue into `Z`.
  obtain ⟨Λ, Z, L, φ, hφ, hZ, hyφ, hyZ, hdim, htr, hΛ, hΛ₀, hZΛ, hev⟩ :=
    h.exists_isSliceChart_graph hf₀ hΦ hab hz (Ioo_mem_nhds hz₁.1 hz₁.2)
  obtain ⟨N₀, δ, hδ, e₀, he₀, hN₀, hN₀w⟩ :=
    h₀.exists_homeomorph_Ico_of_isSliceChart hf₀ hpa ha₁ (mem_parametrizedPairSlice.1 hz).2.1 hφ hZ
      hyφ hyZ hdim htr
  -- The map `ι (w, y) = (w, (Λ y, y))` embeds `N₀`, since the projection `π` undoes it.
  set ι : M × M → M × (ℝ × M) := fun w ↦ (w.1, (Λ w.2, w.2))
  set π : M × (ℝ × M) → M × M := fun w ↦ (w.1, w.2.2)
  have hπ : Continuous π := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hN₀Z : ∀ w ∈ N₀, w.2 ∈ Z := fun w hw ↦ by
    rcases hN₀ hw with rfl | hw
    exacts [hyZ, hw.1.2]
  have hι : ContinuousOn ι N₀ :=
    continuousOn_fst.prodMk ((hΛ.comp continuousOn_snd fun w hw ↦ hN₀Z w hw).prodMk
      continuousOn_snd)
  have hemb : IsEmbedding (N₀.domRestrict ι) :=
    .of_comp hι.domRestrict hπ IsEmbedding.subtypeVal
  have hι₀ : ι (a₁, z.2) = (a₁, z) := by simp [ι, hΛ₀]
  refine ⟨range (N₀.domRestrict ι), δ, hδ, e₀.trans hemb.toHomeomorph, ?_, ?_, ?_⟩
  · rw [Homeomorph.trans_apply, IsEmbedding.toHomeomorph_apply_coe, Set.domRestrict_apply, he₀]
    exact hι₀
  · rintro _ ⟨⟨w, hw⟩, rfl⟩
    rcases hN₀ hw with rfl | ⟨⟨hwu, hwZ⟩, hw₁, t, ht⟩
    · exact Or.inl hι₀
    · exact Or.inr ⟨mem_parametrizedPairSlice.2
        ⟨Ioo_subset_Icc_self (hZΛ _ hwZ).1, hwu, (hZΛ _ hwZ).2⟩, hw₁, t, ht⟩
  · -- Near `(a₁, z)`, a record `w` has `w.2.1 = Λ w.2.2`, so it is `ι (π w)` with `π w` near
    -- `(a₁, z.2)` in `N₀`.
    obtain ⟨V, hV, hVN₀⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN₀w
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨π ⁻¹' V ∩ Prod.snd ⁻¹' {x |
      Φ x.1 x.2 ∈ hX₁.flow.stableSet b → x.2 ∈ Z ∧ Λ x.2 = x.1}, Filter.inter_mem
      (hπ.continuousAt.preimage_mem_nhds hV) (continuous_snd.continuousAt.preimage_mem_nhds hev),
      ?_⟩
    rintro w ⟨⟨hwV, hwΛ⟩, rfl | ⟨hwP, hw₁, t, ht⟩⟩
    · exact ⟨⟨(a₁, z.2), he₀ ▸ (e₀ _).property⟩, hι₀⟩
    obtain ⟨-, hwu, hws⟩ := mem_parametrizedPairSlice.1 hwP
    obtain ⟨hwZ, hΛw⟩ := hwΛ hws
    exact ⟨⟨π w, hVN₀ ⟨hwV, Or.inr ⟨⟨hwu, hwZ⟩, hw₁, t, ht⟩⟩⟩, by
      rw [Set.domRestrict_apply]; simp [ι, π, hΛw]⟩

/-- *Configurations broken at the source are limits.* Under the hypotheses of
{name}`IsParametrizedMorseSmalePair.exists_homeomorph_Ico_of_source`, the point {lean}`z` of the
rigid parametrized intersection from {lean}`a` to {lean}`b` lies in the closure of the parametrized
intersection from {lean}`p` to {lean}`b`. -/
theorem mem_closure_parametrizedPairSlice_of_source (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (ha₁ : a₁ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b) (hz₁ : z.1 ∈ Ioo 0 1) :
    z ∈ closure (hX₀.parametrizedPairSlice hX₁ Φ p b) := by
  obtain ⟨N, δ, hδ, e, he, hN, -⟩ := h.exists_homeomorph_Ico_of_source h₀ hf₀ hΦ hpa hab ha₁ hz hz₁
  -- Away from `0`, the arc records pairs of the parametrized intersection, and it starts at `z`.
  exact map_mem_closure continuous_snd (mem_closure_of_injective_of_mem_insert hδ
    (continuous_subtypeVal.comp e.continuous) (Subtype.val_injective.comp e.injective) he
    fun s ↦ hN (e s).property) fun _ hw ↦ hw.1

/-- *Half-open charts at the target.* Let the family be Morse–Smale with
$`(\lambda, y) \mapsto \Phi(\lambda, y)` differentiable, and let $`\Psi(\lambda)` be inverse to
$`\Phi(\lambda)` for every $`\lambda`, with $`(\lambda, w) \mapsto \Psi(\lambda, w)` smooth, as for
the transition maps of a family of continuations. Let {lean}`X₁` be Morse–Smale, {lean}`a₂` a point
of a trajectory of {lean}`X₁` from a critical point {lean}`b` to {lean}`r` with
$`\operatorname{ind}(b) = \operatorname{ind}(r) + 1`, and $`z = (\lambda_0, y_0)` a point of the
rigid parametrized intersection from {lean}`p` to {lean}`b`, where
$`\operatorname{ind}(b) = \operatorname{ind}(p) + 1` and $`0 < \lambda_0 < 1`. Record a pair
$`x = (\lambda, y)` of the one-dimensional parametrized intersection from {lean}`p` to {lean}`r` by
$`(w, x)`, where $`w` is the point of the {lean}`X₁`-orbit of $`\Phi(\lambda, y)` on the level of
{lean}`a₂`, and the configuration broken at the target by $`(a_2, z)`. Then $`(a_2, z)` has a
neighbourhood among these records homeomorphic to a half-open interval $`[0, \delta)`, with
$`(a_2, z)` corresponding to $`0`. -/
theorem exists_homeomorph_Ico_of_target (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hΦ : MDifferentiable (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ))
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Ψ))
    (hΨΦ : ∀ s y, Ψ s (Φ s y) = y) (hΦΨ : ∀ s w, Φ s (Ψ s w) = w)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (ha₂ : a₂ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p b) (hz₁ : z.1 ∈ Ioo 0 1) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₂, z) ∧
      N ⊆ insert (a₂, z) {w | w.2 ∈ hX₀.parametrizedPairSlice hX₁ Φ p r ∧
        f₁ w.1 = f₁ a₂ ∧ ∃ t, hX₁.flow t w.1 = Φ w.2.1 w.2.2} ∧
      N ∈ 𝓝[insert (a₂, z) {w | w.2 ∈ hX₀.parametrizedPairSlice hX₁ Φ p r ∧
        f₁ w.1 = f₁ a₂ ∧ ∃ t, hX₁.flow t w.1 = Φ w.2.1 w.2.2}] (a₂, z) := by
  -- Reversing both fields and inverting the family turns the configuration into one broken at
  -- the source for the reversed family, to which `exists_homeomorph_Ico_of_source` applies.
  -- Reversing both fields, the indices become `n - ind` for `-f₁` and `-f₀`.
  have hb := hf₁.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hX₁.mfderiv_eq_zero_of_mem_unstableSet ha₂.1)
  have hr := hf₁.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hX₁.mfderiv_eq_zero_of_mem_stableSet ha₂.2)
  have hp := hf₀.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hX₀.mfderiv_eq_zero_of_mem_unstableSet (mem_parametrizedPairSlice.1 hz).2.1)
  have hz' : (z.1, Φ z.1 z.2) ∈ (hX₁.neg hf₁).parametrizedPairSlice (hX₀.neg hf₀) Ψ b p := by
    rw [mem_parametrizedPairSlice_neg_iff hX₀ hX₁ hf₀ hf₁ hΦΨ, hΨΦ]
    exact hz
  obtain ⟨N, δ, hδ, e, he, hN, hNw⟩ :=
    (h.neg hf₀ hf₁ hΨΦ hΦΨ hΦ (hΨ.mdifferentiable (by simp))).exists_homeomorph_Ico_of_source
      (h₁.neg hf₁) hf₁.neg hΨ (hb.manifoldMorseIndex_neg_eq_add_one_of_eq_add_one hr hbr)
      (by have := hb.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
          have := hp.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
          omega)
      (hX₁.unstableSet_inter_stableSet_eq_neg hX₁ hf₁ hf₁ b r ▸ ha₂) hz' hz₁
  -- Carry the reversed records to the records of `Φ` by `(w₁, (λ, w)) ↦ (w₁, (λ, Ψ λ w))`.
  -- `σ s` is `Ψ s` as an equivalence with inverse `Φ s`, so its evaluation and inverse evaluation
  -- are `uncurry Ψ` and `uncurry Φ`.
  let σ (s : ℝ) : M ≃ M := ⟨Ψ s, Φ s, hΦΨ s, hΨΦ s⟩
  have hσ : Continuous fun p : ℝ × M ↦ σ p.1 p.2 := hΨ.continuous
  have hσ' : Continuous fun p : ℝ × M ↦ (σ p.1).symm p.2 := hΦ.continuous
  set κ := (Homeomorph.refl M).prodCongr (Homeomorph.prodShear (Homeomorph.refl ℝ) σ hσ hσ')
  have hκ (u : M × (ℝ × M)) : κ u = (u.1, (u.2.1, Ψ u.2.1 u.2.2)) := by
    rw [Homeomorph.coe_prodCongr, Prod.map_apply, Homeomorph.prodShear_apply]
    simp [σ]
  have hκ₀ : κ (a₂, (z.1, Φ z.1 z.2)) = (a₂, z) := by
    rw [hκ, hΨΦ]
  have hset : insert (a₂, (z.1, Φ z.1 z.2)) {w : M × (ℝ × M) |
      w.2 ∈ (hX₁.neg hf₁).parametrizedPairSlice (hX₀.neg hf₀) Ψ r p ∧
        (-f₁) w.1 = (-f₁) a₂ ∧ ∃ t, (hX₁.neg hf₁).flow t w.1 = w.2.2} =
      κ ⁻¹' insert (a₂, z) {w | w.2 ∈ hX₀.parametrizedPairSlice hX₁ Φ p r ∧
        f₁ w.1 = f₁ a₂ ∧ ∃ t, hX₁.flow t w.1 = Φ w.2.1 w.2.2} := by
    ext u
    rw [mem_preimage, mem_insert_iff, mem_insert_iff, ← hκ₀, κ.injective.eq_iff]
    refine or_congr_right ?_
    simp only [mem_ofPred_eq, hκ, hΦΨ,
      mem_parametrizedPairSlice_neg_iff hX₀ hX₁ hf₀ hf₁ hΦΨ, hX₁.neg_flow hf₁, Pi.neg_apply,
      neg_inj, Flow.reverse_apply]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by rwa [neg_neg]⟩⟩
  rw [hset] at hN hNw
  refine ⟨κ '' N, δ, hδ, e.trans (κ.image N), ?_, ?_, ?_⟩
  · simp [he, hκ₀]
  · exact (image_mono hN).trans (κ.image_preimage _).subset
  · have hmap := Filter.image_mem_map (m := κ) hNw
    rwa [κ.isEmbedding.map_nhdsWithin_eq, κ.image_preimage, hκ₀] at hmap

/-- *Configurations broken at the target are limits.* Under the hypotheses of
{name}`IsParametrizedMorseSmalePair.exists_homeomorph_Ico_of_target`, the point {lean}`z` of the
rigid parametrized intersection from {lean}`p` to {lean}`b` lies in the closure of the parametrized
intersection from {lean}`p` to {lean}`r`. -/
theorem mem_closure_parametrizedPairSlice_of_target (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hΦ : MDifferentiable (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ))
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Ψ))
    (hΨΦ : ∀ s y, Ψ s (Φ s y) = y) (hΦΨ : ∀ s w, Φ s (Ψ s w) = w)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (ha₂ : a₂ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p b) (hz₁ : z.1 ∈ Ioo 0 1) :
    z ∈ closure (hX₀.parametrizedPairSlice hX₁ Φ p r) := by
  obtain ⟨N, δ, hδ, e, he, hN, -⟩ :=
    h.exists_homeomorph_Ico_of_target h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hbr hpb ha₂ hz hz₁
  -- Away from `0`, the arc records pairs of the parametrized intersection, and it starts at `z`.
  exact map_mem_closure continuous_snd (mem_closure_of_injective_of_mem_insert hδ
    (continuous_subtypeVal.comp e.continuous) (Subtype.val_injective.comp e.injective) he
    fun s ↦ hN (e s).property) fun _ hw ↦ hw.1

end IsParametrizedMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
