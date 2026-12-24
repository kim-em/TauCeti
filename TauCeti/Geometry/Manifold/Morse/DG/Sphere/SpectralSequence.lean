/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sphere.Fibration
public import TauCeti.Geometry.Manifold.Morse.DG.SpectralSequence
public import TauCeti.Topology.CWComplex.Classical.Sphere.Subtype
import scripts.DocRoles

set_option doc.verso true

/-!
# The index spectral sequence of the height function of the sphere

Let $`X` be a pseudo-gradient adapted to the height function $`\operatorname{sphereHeight}(v)` on
the unit sphere $`S^n`, $`n = m + 2`, with its maximum at the north pole $`p = v` and its minimum at
the south pole $`q = -v`, and let $`\theta : S^n \to S^n`, homotopic to the identity, send both
critical points to the pole $`b = \operatorname{spherePolePoint}(h)` of the two-cell decomposition
of the sphere as a space ({name}`TauCeti.sphereSpaceCWComplex`). For a twisting chain system
representing a fundamental class of the trajectory space $`L(p, q) \cong S^{n-1}`, the fibration
theorem for the sphere
({name (full := TauCeti.IsAdaptedPseudoGradient.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeight)}`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeight`)
rests on the path-loop hypothesis of the Morse Brown model, which holds
({name (full := TauCeti.IsAdaptedPseudoGradient.exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_sphereHeight_of_homotopic)}`exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_sphereHeight_of_homotopic`).
This file adds the comparison of spectral sequences: for every map $`p' : Z \to S^n`, the index
spectral sequence of the DG Morse complex with coefficients in the chains on the fibre of the
Moore-path replacement of $`p'` is the Serre spectral sequence of $`Z' \to S^n` for the two-cell
decomposition, from the first page on
({forward (full := TauCeti.IsAdaptedPseudoGradient.isIso_serreSpectralSequenceMap_morseBrownModel_sphereHeight)}`isIso_serreSpectralSequenceMap_morseBrownModel_sphereHeight`).

The height function has a single minimum ({name}`TauCeti.sphereHeight_le_of_coe_eq_neg`), of index
$`0`, and its only other critical point has index $`n`
({name}`TauCeti.manifoldMorseIndex_sphereHeight_of_ne`); the two-cell decomposition has the pole as
its $`(n - 1)`-skeleton ({name}`TauCeti.skeletonLT_sphereSpaceCWComplex`) and everything as its
$`n`-skeleton ({name}`TauCeti.skeletonLT_sphereSpaceCWComplex_eq_univ`). These are the hypotheses of
the comparison for Morse functions with a single minimum and all other critical points of one index
({name}`TauCeti.IsAdaptedPseudoGradient.isIso_serreSpectralSequenceMap_morseBrownModel`).

The declarations named without namespace above are in the namespace
{name}`TauCeti.IsAdaptedPseudoGradient`.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.isIso_serreSpectralSequenceMap_morseBrownModel_sphereHeight)}`isIso_serreSpectralSequenceMap_morseBrownModel_sphereHeight`:
  the index spectral sequence of the DG Morse complex of the sphere is the Serre spectral sequence.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

open CategoryTheory Metric Module Set Topology Topology.RelCWComplex
open scoped Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {ι : Type} [Fintype ι] {m : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ ι) = m + 2 + 1)]
  {v : sphere (0 : EuclideanSpace ℝ ι) 1}
  {p q : criticalPoints (𝓡 (m + 2)) (sphereHeight v)} (hp : (p : sphere _ 1) = v)
  (hq : (q : sphere _ 1) = -v)
  (h : Fintype.card ι = m + 3)
  {X : (x : sphere (0 : EuclideanSpace ℝ ι) 1) → TangentSpace (𝓡 (m + 2)) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {κ : Type} [Countable κ] {c : κ → ℝ}
  (hc : ∀ i (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)), c i ≠ sphereHeight v x)
  (hdense : ∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
    Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c))
  [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))] {k : Type} [CommRing k]
  {θ : C(sphere (0 : EuclideanSpace ℝ ι) 1, sphere (0 : EuclideanSpace ℝ ι) 1)}
  (hθ : ∀ x : criticalPoints (𝓡 (m + 2)) (sphereHeight v), θ x = spherePolePoint h)
  (S : TwistingChainSystem
    (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k)
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)

include hp hq in
/-- *The index spectral sequence of the DG Morse complex of the sphere is the Serre spectral
sequence* (Barraud, Damian, Humilière and Oancea, Theorem 7.2.1, the comparison of spectral
sequences, for $`B = S^n`, $`n = m + 2`). Let {lean}`p` and {lean}`q` be the north and south poles,
as critical points, and {lean}`θ` a map homotopic to the identity and sending them to the pole
$`b = \operatorname{spherePolePoint}(h)`. Suppose that the chain of {lean}`S` on the trajectory
space $`L(p, q) \cong S^{n-1}` represents a class generating its local homology at some trajectory,
as a fundamental class does, and that the chain of the Latour cell of the south pole has unit
augmentation. Give the sphere its two-cell decomposition, with Moore paths {lean}`τ` from the pole
to the centres of its cells. Then for every map $`p' : Z \to S^n` the fibration comparison induces
an isomorphism from the index spectral sequence of the DG Morse complex with coefficients in the
chains on the fibre $`F'_b` of the Moore-path replacement of {lean}`p'` to the Serre spectral
sequence on cubical chains of $`Z' \to S^n`, on every page from the first one on. -/
theorem isIso_serreSpectralSequenceMap_morseBrownModel_sphereHeight
    (hθh : θ.Homotopic (ContinuousMap.id _))
    {μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c p q))
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ →
        hX.morseBrokenTrajectorySpace c p q))ᶜ).cubicalChainComplex k).homology (m + 1)}
    (hμS : IsRepresentingChain (S.chain p q) μ)
    (t : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ)
    (hμ : (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self t)) (m + 1)
        ((TopPair.singularCubicalHomologyIso k _ (m + 1)).inv.hom μ)) = ⊤)
    (hΓ : IsUnit (NormalizedCubicalChain.augment _ k (Γ.chain q 0)))
    (τ : letI := sphereSpaceCWComplex h
      ∀ (n : ℕ) (j : cell (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) n),
        MoorePathBetween (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) (map n j 0))
    {Z : Type} [TopologicalSpace Z] (p' : C(Z, sphere (0 : EuclideanSpace ℝ ι) 1)) :
    letI := sphereSpaceCWComplex h
    IsIso ((hX.morseBrownModel hX.isMorseSmale_sphereHeight (isMorse_sphereHeight v) hc hdense hθ
        K Γ
      (exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_sphereHeight_of_homotopic
          hp hq h hX hc hdense hθ S K Γ hθh hμS t hμ hΓ)).serreSpectralSequenceMap p'
      (hX.morseBrownModel_comparison_mem_pathFromChainSkeleton _ _ hc hdense hθ K Γ _ (n := m + 2)
        (sphereHeight_le_of_coe_eq_neg hq)
        (natCast_manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq)
        (fun _ ↦ natCast_manifoldMorseIndex_sphereHeight_of_ne hq)
        (spherePolePoint_mem_skeletonLT_one h) (skeletonLT_sphereSpaceCWComplex_eq_univ h))
      (fun _ _ ↦ hX.morseBrownModel_cocycle_m_eq_zero _ _ hc hdense hθ K Γ _)) :=
  letI := sphereSpaceCWComplex h
  hX.isIso_serreSpectralSequenceMap_morseBrownModel _ _ hc hdense hθ K Γ _ p'
    (sphereHeight_le_of_coe_eq_neg hq) (natCast_manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq)
    (fun _ ↦ natCast_manifoldMorseIndex_sphereHeight_of_ne hq) hΓ
    (fun j hj hjn ↦ skeletonLT_sphereSpaceCWComplex h (by exact_mod_cast hj)
      (by exact_mod_cast hjn))
    (skeletonLT_sphereSpaceCWComplex_eq_univ h) τ

end IsAdaptedPseudoGradient

end TauCeti
