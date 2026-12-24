/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the orientations of the Morse complex with local coefficients

Let $`f` be a Morse function on a compact boundaryless manifold $`M`, $`X` a pseudo-gradient adapted
to $`f`, $`\mathfrak{o}` (written 𝔬), a term of {name}`TauCeti.MorseOrientation` for $`f` and $`X`,
giving orientations of the unstable manifolds, and $`L` a local coefficient system on $`M`. The
Morse boundary with coefficients in $`L`
({name}`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundary`) weighs each trajectory by its sign,
which depends on $`\mathfrak{o}`. This file shows that reversing the orientations at the critical
points of a set $`S` ({name}`TauCeti.MorseOrientation.reverse`) conjugates the boundary by the
involution of the chains which negates their values at the points of $`S`
({forward}`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundary_reverse`), so that for a Morse–Smale
pseudo-gradient the two Morse complexes with coefficients in $`L` are isomorphic through this
involution ({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexReverseIso`).
Any two choices of orientations in the same Morse charts differ by such a reversal
({name}`TauCeti.MorseOrientation.exists_reverse_eq`), so the Morse homology with coefficients in
$`L` does not depend on the orientations.

This is the local-coefficient form of
{name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.OrientationChange")}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIso`,
for orientation data with the same charts. It is the change of orientation trivializations of the
critical fibres under which the second page of the index spectral sequence of a bundle is natural
({module -checked}`TauCeti.Geometry.Manifold.Morse.Bott.Bundle.LocalCoefficient`).

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundary_reverse)}`twistedMorseBoundary_reverse`:
  reversing the orientations on $`S` conjugates the twisted boundary by the negation of the values
  on $`S`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexReverseIso)}`IsMorseSmale.twistedMorseComplexReverseIso`:
  the isomorphism of the Morse complexes with coefficients in $`L` for $`\mathfrak{o}` and for
  {name}`TauCeti.MorseOrientation.reverse` applied to 𝔬 and $`S`, described on chains by
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexXEquiv_twistedMorseComplexReverseIso_hom_f)}`IsMorseSmale.twistedMorseComplexXEquiv_twistedMorseComplexReverseIso_hom_f`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexXEquiv_twistedMorseComplexReverseIso_inv_f)}`IsMorseSmale.twistedMorseComplexXEquiv_twistedMorseComplexReverseIso_inv_f`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations and the Morse complex over $`\mathbb{Z}`).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 4 (the independence of the Morse complex from the choice of orientations).
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {R : Type u} [Ring R]

section Boundary

variable (hX : IsAdaptedPseudoGradient f X) (𝔬 : MorseOrientation f X)
  (L : LocalCoefficientSystem.{u, v, w} R (TopCat.of M)) (hf : IsMorse 𝓘(ℝ, E) f)
  (S : Set (criticalPoints 𝓘(ℝ, E) f)) [DecidablePred (· ∈ S)]

/-- *Reversing orientations conjugates the twisted boundary.* Reversing the orientations at the
critical points of {lean}`S` and negating the values of a chain at the points of {lean}`S` before
taking the boundary gives the boundary for {lean}`𝔬` with its values at the points of {lean}`S`
negated. -/
theorem twistedMorseBoundary_reverse
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    hX.twistedMorseBoundary (𝔬.reverse S) L hf (fun p ↦ (if p ∈ S then -1 else 1 : ℤ) • c p) =
      fun q ↦ (if q ∈ S then -1 else 1 : ℤ) • hX.twistedMorseBoundary 𝔬 L hf c q := by
  have := hf.finite_criticalPoints.to_subtype
  funext q
  rw [twistedMorseBoundary_apply, twistedMorseBoundary_apply, smul_finsum' _ (toFinite _)]
  refine finsum_congr fun p ↦ ?_
  rw [twistedMorseBoundaryMap_reverse, LinearMap.smul_apply, map_zsmul, smul_smul]
  -- the sign of `p` appears twice and cancels
  congr 1
  by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;> simp [hp, hq]

/-- *The reversed boundary through the original one.* The twisted boundary for the orientations
reversed on {lean}`S` is the boundary for {lean}`𝔬` conjugated by the negation of the values on
{lean}`S`. -/
theorem twistedMorseBoundary_reverse_apply
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    hX.twistedMorseBoundary (𝔬.reverse S) L hf c =
      fun q ↦ (if q ∈ S then -1 else 1 : ℤ) •
        hX.twistedMorseBoundary 𝔬 L hf (fun p ↦ (if p ∈ S then -1 else 1 : ℤ) • c p) q := by
  rw [← twistedMorseBoundary_reverse]
  congr 1
  funext p
  by_cases hp : p ∈ S <;> simp [hp]

variable {hf}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The negation of the values on {lean}`S` preserves each degree of the Morse-index grading. -/
private theorem map_reverse_twistedMorseGrading (n : ℤ) :
    (twistedMorseGrading (E := E) f L n).map (LinearEquiv.piCongrRight fun p ↦
      DistribMulAction.toLinearEquiv R _ (if p ∈ S then -1 else 1 : ℤˣ)).toLinearMap =
      twistedMorseGrading f L n := by
  ext c
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, mem_twistedMorseGrading_iff,
    mem_twistedMorseGrading_iff]
  refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ ?_
  by_cases hp : p ∈ S <;> simp [hp, LinearEquiv.piCongrRight_symm]

end Boundary

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (𝔬 : MorseOrientation f X) (L : LocalCoefficientSystem.{u, v, w} R (TopCat.of M))
  (S : Set (criticalPoints 𝓘(ℝ, E) f)) [DecidablePred (· ∈ S)]

/-- The components of {forward}`twistedMorseComplexReverseIso`: the negation of the values on
{lean}`S`, read on the terms of degree {lean}`n`. -/
private noncomputable def reverseXIso (n : ℤ) :
    (h.twistedMorseComplex hf 𝔬 L).X n ≅
      (h.twistedMorseComplex hf (𝔬.reverse S) L).X n :=
  (((h.twistedMorseComplexXEquiv hf 𝔬 L n).trans
      ((LinearEquiv.piCongrRight fun p ↦
        DistribMulAction.toLinearEquiv R _ (if p ∈ S then -1 else 1 : ℤˣ)).ofSubmodules _ _
        (map_reverse_twistedMorseGrading L S n))).trans
    (h.twistedMorseComplexXEquiv hf (𝔬.reverse S) L n).symm).toModuleIso

private theorem twistedMorseComplexXEquiv_reverseXIso_hom (n : ℤ)
    (c : (h.twistedMorseComplex hf 𝔬 L).X n) (p : criticalPoints 𝓘(ℝ, E) f) :
    (h.twistedMorseComplexXEquiv hf (𝔬.reverse S) L n ((reverseXIso h hf 𝔬 L S n).hom.hom c) :
        (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) p =
      (if p ∈ S then -1 else 1 : ℤ) •
        (h.twistedMorseComplexXEquiv hf 𝔬 L n c :
          (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) p := by
  by_cases hp : p ∈ S <;> simp [reverseXIso, LinearEquiv.toModuleIso, hp]

private theorem twistedMorseComplexXEquiv_reverseXIso_inv (n : ℤ)
    (c : (h.twistedMorseComplex hf (𝔬.reverse S) L).X n) (p : criticalPoints 𝓘(ℝ, E) f) :
    (h.twistedMorseComplexXEquiv hf 𝔬 L n ((reverseXIso h hf 𝔬 L S n).inv.hom c) :
        (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) p =
      (if p ∈ S then -1 else 1 : ℤ) •
        (h.twistedMorseComplexXEquiv hf (𝔬.reverse S) L n c :
          (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) p := by
  by_cases hp : p ∈ S <;>
    simp [reverseXIso, LinearEquiv.toModuleIso, LinearEquiv.ofSubmodules_symm_apply,
      LinearEquiv.piCongrRight_symm, hp]

/-- *Reversing orientations gives isomorphic Morse complexes with coefficients in {lean}`L`.*
Negating the values of the chains at the critical points of {lean}`S` is an isomorphism from the
Morse complex with coefficients in {lean}`L` for {lean}`𝔬` to the one for the orientations reversed
on {lean}`S`. This covers any two orientations with the same Morse charts, since they differ by such
a reversal ({name}`TauCeti.MorseOrientation.exists_reverse_eq`). -/
noncomputable def twistedMorseComplexReverseIso :
    h.twistedMorseComplex hf 𝔬 L ≅
      h.twistedMorseComplex hf (𝔬.reverse S) L :=
  HomologicalComplex.Hom.isoOfComponents (reverseXIso h hf 𝔬 L S) fun n n' hn ↦ by
    ext c : 2
    refine (h.twistedMorseComplexXEquiv hf (𝔬.reverse S) L n').injective
      (Subtype.ext (funext fun q ↦ ?_))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [twistedMorseComplexXEquiv_reverseXIso_hom,
      h.twistedMorseComplexXEquiv_d_of_add_one_eq hf hn,
      h.twistedMorseComplexXEquiv_d_of_add_one_eq hf hn,
      ← congrFun (twistedMorseBoundary_reverse hX 𝔬 L hf S _) q]
    exact congrArg (hX.twistedMorseBoundary (𝔬.reverse S) L hf · q)
      (funext (twistedMorseComplexXEquiv_reverseXIso_hom h hf 𝔬 L S n c))

/-- Under {name}`twistedMorseComplexXEquiv`, the orientation-change isomorphism negates the values
of a chain at the critical points of {lean}`S`. -/
@[simp]
theorem twistedMorseComplexXEquiv_twistedMorseComplexReverseIso_hom_f (n : ℤ)
    (c : (h.twistedMorseComplex hf 𝔬 L).X n) (p : criticalPoints 𝓘(ℝ, E) f) :
    (h.twistedMorseComplexXEquiv hf (𝔬.reverse S) L n
        (((h.twistedMorseComplexReverseIso hf 𝔬 L S).hom.f n).hom c) :
          (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) p =
      (if p ∈ S then -1 else 1 : ℤ) •
        (h.twistedMorseComplexXEquiv hf 𝔬 L n c :
          (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) p :=
  twistedMorseComplexXEquiv_reverseXIso_hom h hf 𝔬 L S n c p

/-- Under {name}`twistedMorseComplexXEquiv`, the inverse of the orientation-change isomorphism also
negates the values of a chain at the critical points of {lean}`S`. -/
@[simp]
theorem twistedMorseComplexXEquiv_twistedMorseComplexReverseIso_inv_f (n : ℤ)
    (c : (h.twistedMorseComplex hf (𝔬.reverse S) L).X n) (p : criticalPoints 𝓘(ℝ, E) f) :
    (h.twistedMorseComplexXEquiv hf 𝔬 L n
        (((h.twistedMorseComplexReverseIso hf 𝔬 L S).inv.f n).hom c) :
          (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) p =
      (if p ∈ S then -1 else 1 : ℤ) •
        (h.twistedMorseComplexXEquiv hf (𝔬.reverse S) L n c :
          (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) p :=
  twistedMorseComplexXEquiv_reverseXIso_inv h hf 𝔬 L S n c p

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
