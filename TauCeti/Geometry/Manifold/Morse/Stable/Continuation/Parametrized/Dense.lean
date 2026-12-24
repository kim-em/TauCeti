/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Gluing.Homotopy
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized.Face
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Dense
import scripts.DocRoles

set_option doc.verso true

/-!
# The unbroken configurations along a homotopy are dense

Let $`X_0` and $`X_1` be Morse–Smale pseudo-gradients adapted to Morse functions $`f_0` on $`M` and
$`f_1` on $`M'`, compact boundaryless manifolds, and let $`\Phi : [0, 1] \times M \to M'` be a
homotopy which agrees on $`[0, 1] \times M` with a smooth family $`\Psi : \mathbb{R} \to M \to M'`,
Morse–Smale as a homotopy ({name}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap`) and
with Morse–Smale ends $`\Psi 0` and $`\Psi 1`
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`). The parametrized space $`H(p, r)` along
$`\Phi` ({name}`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpace`) is made of the triples of a
parameter $`\lambda \in [0, 1]`, a broken half-trajectory of $`X_0` leaving $`p` and a broken
half-trajectory of $`-X_1` leaving $`r`, the end of the second being the image under
$`\Phi(\lambda)` of the end of the first. Its unbroken interior, the configurations with
$`0 < \lambda < 1` and neither half-trajectory broken, is a copy of the parametrized intersection
$`\{(\lambda, y) \mid 0 < \lambda < 1,\ y \in W^u_{X_0}(p),\ \Phi(\lambda, y) \in W^s_{X_1}(r)\}`.

This file proves that the unbroken interior is dense in $`H(p, r)`, in every dimension, when the
configurations are recorded on levels containing no critical point
({forward}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap.dense_compl_morseParametrizedSpaceBoundary`):
every configuration, broken or not, at an end of the homotopy or not, is a limit of unbroken
configurations with parameters in $`(0, 1)`. Its parameter and the chains of its two
half-trajectories are glued by the gluing theorem along a Morse–Smale homotopy
({name}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap.exists_seq_tendsto_broken`),
which produces points $`(\lambda(n), w(n))` of the parametrized intersection tending to the
parameter and the end of the configuration, whose orbits under $`X_0`, and those of their images
$`\Phi(\lambda(n), w(n))` under $`X_1`, pass near the components of the chains. Along these points
the records on the levels converge
({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_upperLevelPoint_of_tendsto_broken`), so the unbroken
configurations they define converge to the given one. This is the counterpart along a homotopy of
the density of the unbroken configurations of the continuation spaces along a Morse–Smale map
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.dense_compl_morseContinuationSpaceBoundary`).

Applied to the parametrized spaces of the faces at the source and at the target, it makes the
interiors of the faces dense in the boundary of $`H(x, r)`
({forward}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap.dense_morseParametrizedSpaceFaceInterior`),
which {name}`TauCeti.IsAdaptedPseudoGradient.dense_morseParametrizedSpaceFaceInterior` reduces to
this density. That is the density hypothesis of the existence theorem for representing
parametrized chain systems
({name (scope := "TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FundamentalChainSystem")}`TauCeti.ParametrizedChainSystem.exists_isRepresenting_of_subsingleton_units`)
for the parametrized spaces, whose parametrized cocycles are the chain homotopies between the
continuation maps of DG Morse complexes along $`\Phi 0` and along $`\Phi 1`.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap.dense_compl_morseParametrizedSpaceBoundary)}`dense_compl_morseParametrizedSpaceBoundary`:
  the unbroken configurations are dense in the parametrized spaces along a smooth Morse–Smale
  homotopy with Morse–Smale ends.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap.dense_morseParametrizedSpaceFaceInterior)}`dense_morseParametrizedSpaceFaceInterior`:
  the interiors of the faces are dense in the boundary of each parametrized space.

## References

* J.-F. Barraud, O. Cornea, _Lagrangian intersections and the Serre spectral sequence_, Ann. of
  Math. 166 (2007), 657–722, Section 2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the parametrized spaces
  of continuation trajectories and the chain homotopies between continuation maps).
-/

public section

open Filter Function Set Topology unitInterval
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {ι : Type*}

namespace IsAdaptedPseudoGradient

namespace IsParametrizedMorseSmaleMap

variable {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {Ψ : ℝ → M → M'} {Φ : C(I × M, M')}

/-- *The unbroken configurations along a Morse–Smale homotopy are dense.* Let {lean}`X₀` and
{lean}`X₁` be Morse–Smale pseudo-gradients adapted to Morse functions {lean}`f₀` and {lean}`f₁`,
{lean}`Φ` a homotopy agreeing on $`[0, 1] \times M` with a smooth family {lean}`Ψ` which is a
Morse–Smale homotopy whose ends {lean}`Ψ 0` and {lean}`Ψ 1` are Morse–Smale maps, and record the
configurations on levels {lean}`c₀` and {lean}`c₁` containing no critical point of {lean}`f₀` and of
{lean}`f₁` respectively. Then the unbroken configurations with parameters in $`(0, 1)`, a copy of
the parametrized intersection from {lean}`p` to {lean}`r`, are dense in the parametrized space
$`H(p, r)` along {lean}`Φ`, in every dimension: every configuration, broken or at an end of the
homotopy, is a limit of them. -/
theorem dense_compl_morseParametrizedSpaceBoundary (h : IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ)
    (hΨΦ : ∀ (t : I) (y : M), Ψ t y = Φ (t, y)) (h0 : IsMorseSmaleMap hX₀ hX₁ (Ψ 0))
    (h1 : IsMorseSmaleMap hX₀ hX₁ (Ψ 1)) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') ∞ (uncurry Ψ)) {c₀ c₁ : ι → ℝ}
    (hreg₀ : ∀ i y, f₀ y = c₀ i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ y ≠ 0)
    (hreg₁ : ∀ i y, f₁ y = c₁ i → mfderiv 𝓘(ℝ, E') 𝓘(ℝ) f₁ y ≠ 0) (p : M) (r : M') :
    Dense (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p r)ᶜ := by
  rintro ⟨⟨t, ⟨⟨y, w₀⟩, hu⟩, ⟨⟨y', w₁⟩, hv⟩⟩, hyy'⟩
  obtain rfl : Φ (t, y) = y' := mem_morseParametrizedSpace.1 hyy'
  -- The chains of the two broken half-trajectories.
  obtain ⟨k, x, z, rfl, -, hxne, hz, hy, hw₀⟩ :=
    hX₀.mem_morseBrokenUnstableRecords.1 (mem_morseLatourCell.1 hu)
  obtain ⟨l, x', z', rfl, -, hxne', hz', hy', hw₁⟩ :=
    (hX₁.neg hf₁).mem_morseBrokenUnstableRecords.1 (mem_morseLatourCell.1 hv)
  -- Read forwards, the chain of `-X₁` is a chain of trajectories of `X₁` arriving at `x' 0`.
  have hz₁ (j : Fin l) :
      z' j ∈ hX₁.flow.unstableSet (x' j.succ) ∩ hX₁.flow.stableSet (x' j.castSucc) := by
    rw [hX₁.unstableSet_eq_stableSet_neg hf₁, hX₁.stableSet_eq_unstableSet_neg hf₁]
    exact ⟨(hz' j).2, (hz' j).1⟩
  have hy₁ : y ∈ hX₀.flow.unstableSet (x (Fin.last k)) ∩
      Ψ t ⁻¹' hX₁.flow.stableSet (x' (Fin.last l)) :=
    ⟨hy, by rw [mem_preimage, hΨΦ, hX₁.stableSet_eq_unstableSet_neg hf₁]; exact hy'⟩
  -- Glue the parameter and both chains: pairs `q n` of the parametrized intersection from `x 0` to
  -- `x' 0`, with parameters in `(0, 1)`, tending to `(t, y)`, whose orbits, and those of their
  -- images, pass near the components.
  obtain ⟨q, s, s', hq, hqlim, hs, hs'⟩ := h.exists_seq_tendsto_broken h0 h1 h₀ h₁ hf₀ hf₁ hΨ
    hxne hz (fun j ↦ (hxne' j).symm) hz₁ t.property hy₁
  let τ (n : ℕ) : I := ⟨(q n).1, Ioo_subset_Icc_self (hq n).1.1⟩
  have hΦq (n : ℕ) : Φ (τ n, (q n).2) = Ψ (q n).1 (q n).2 := (hΨΦ _ _).symm
  have hw₁' (n : ℕ) : Φ (τ n, (q n).2) ∈ (hX₁.neg hf₁).flow.unstableSet (x' 0) := by
    rw [hΦq, ← hX₁.stableSet_eq_unstableSet_neg hf₁]
    exact (hq n).2
  have hτ : Tendsto τ atTop (𝓝 t) := tendsto_subtype_rng.2 ((continuous_fst.tendsto _).comp hqlim)
  have hwy : Tendsto (fun n ↦ (q n).2) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hqlim
  have hΦwy : Tendsto (fun n ↦ Φ (τ n, (q n).2)) atTop (𝓝 (Φ (t, y))) :=
    (Φ.continuous.tendsto _).comp (hτ.prodMk_nhds hwy)
  -- So the unbroken configurations through the `q n` converge to the given one.
  refine mem_closure_of_tendsto (b := atTop) (f := fun n : ℕ ↦
    ⟨(τ n, ⟨hX₀.morseLatourCellOfMemUnstableSet c₀ (hq n).1.2,
      (hX₁.neg hf₁).morseLatourCellOfMemUnstableSet (-c₁) (hw₁' n)⟩),
      mem_morseParametrizedSpace.2 (by simp only [coe_morseLatourCellOfMemUnstableSet])⟩) ?_
    (Eventually.of_forall fun n ↦ mem_morseParametrizedSpaceBoundary.not.2 (not_or.2
      ⟨fun h ↦ (hq n).1.1.1.ne' (congrArg Subtype.val h), not_or.2
        ⟨fun h ↦ (hq n).1.1.2.ne (congrArg Subtype.val h), not_or.2
          ⟨hX₀.morseLatourCellOfMemUnstableSet_notMem_morseLatourCellBoundary c₀ (hq n).1.2,
            (hX₁.neg hf₁).morseLatourCellOfMemUnstableSet_notMem_morseLatourCellBoundary (-c₁)
              (hw₁' n)⟩⟩⟩))
  exact tendsto_subtype_rng.2 (hτ.prodMk_nhds
    (tendsto_morseLatourCellOfMemUnstableSet_of_tendsto_broken hf₁ hreg₀ hreg₁ hxne hz hy hw₀ hu
      hxne' hz' hy' hw₁ hv (fun n ↦ (hq n).1.2) hw₁' hwy hΦwy hs fun j ↦
        by simpa only [hΦq] using hs' j))

/-- *The interiors of the faces along a Morse–Smale homotopy are dense in the boundary.* Under the
hypotheses of {name}`IsParametrizedMorseSmaleMap.dense_compl_morseParametrizedSpaceBoundary`, for
levels containing no critical value and dense between the critical values, the interiors of the
faces of the boundary of the parametrized space $`H(x, r)` along {lean}`Φ` are dense in it: the
parametrized spaces of the faces are the closures of their unbroken configurations. -/
theorem dense_morseParametrizedSpaceFaceInterior (h : IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ)
    (hΨΦ : ∀ (t : I) (y : M), Ψ t y = Φ (t, y)) (h0 : IsMorseSmaleMap hX₀ hX₁ (Ψ 0))
    (h1 : IsMorseSmaleMap hX₀ hX₁ (Ψ 1)) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') ∞ (uncurry Ψ)) {c₀ c₁ : ι → ℝ}
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
    {x : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hdense₀ : ∀ z : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ z) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ w : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ r) (f₁ w) ⊆ closure (range c₁)) :
    Dense (hX₀.morseParametrizedSpaceFaceInterior Φ hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r) :=
  IsAdaptedPseudoGradient.dense_morseParametrizedSpaceFaceInterior hc₀ hc₁ hdense₀ hdense₁
    (fun z _ ↦ h.dense_compl_morseParametrizedSpaceBoundary hΨΦ h0 h1 h₀ h₁ hf₀ hf₁ hΨ
      (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) z r)
    (fun w _ ↦ h.dense_compl_morseParametrizedSpaceBoundary hΨΦ h0 h1 h₀ h₁ hf₀ hf₁ hΨ
      (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) x w)

end IsParametrizedMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
