/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedChainComplex
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of coefficients in the integral Morse complex

Let $`f` be a Morse function on a compact boundaryless manifold, $`X` a pseudo-gradient adapted to
$`f`, and $`𝔬` orientations of the unstable manifolds (a term of
{name}`TauCeti.MorseOrientation` for $`f` and $`X`). The
coefficients of the integral Morse boundary
{name}`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary` are integers, the signed counts of
trajectories, so for a Morse–Smale pseudo-gradient the Morse chain complexes
{name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplex` with coefficients in
different rings are determined by a single integral matrix. This file makes this precise.

* *$`\partial^2 = 0` passes along ring homomorphisms.* If the boundary with coefficients in $`R`
  squares to zero, so does the boundary with coefficients in any ring $`S` receiving a ring
  homomorphism from $`R`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_ringHom)}`signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_ringHom`).
  In particular $`\partial^2 = 0` over $`\mathbb{Z}` gives $`\partial^2 = 0` with coefficients in
  every ring, along {name}`Int.castRingHom`.
* *The complex with coefficients in $`S` is the extension of scalars of the complex with
  coefficients in $`R`.* For a homomorphism $`g` from $`R` to $`S` of commutative rings, extending
  the scalars of the Morse complex with coefficients in $`R` along $`g` gives the Morse complex with
  coefficients in $`S`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexBaseChangeIso)}`signedMorseComplexBaseChangeIso`):
  the term of degree $`n` of the first is $`S \otimes_R (R\text{-chains of index } n)`, and
  $`s \otimes c` corresponds to $`s` times the chain $`c` with $`g` applied to its coefficients. The
  ring $`S` may be in any universe above that of $`R`, so for $`R = \mathbb{Z}` this says that the
  Morse complex with coefficients in any commutative ring $`S` is
  $`S \otimes_{\mathbb{Z}} CM_*(f; \mathbb{Z})`.
* *Reduction modulo two.* Extending the scalars of the integral Morse complex to {lean}`ZMod 2`
  gives the mod-two Morse complex {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseComplex`,
  whatever the orientations
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexBaseChangeIsoMorseComplex)}`IsMorseSmale.signedMorseComplexBaseChangeIsoMorseComplex`).

## Main declarations

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_ringHom)}`signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_ringHom`:
  $`\partial^2 = 0` passes along ring homomorphisms.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexBaseChangeIso)}`IsMorseSmale.signedMorseComplexBaseChangeIso`:
  the extension of scalars of the Morse complex.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexBaseChangeIso_hom_f_tmul)}`IsMorseSmale.signedMorseComplexBaseChangeIso_hom_f_tmul`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexBaseChangeIso_hom_f_one_tmul)}`IsMorseSmale.signedMorseComplexBaseChangeIso_hom_f_one_tmul`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexBaseChangeIso_inv_f_single)}`IsMorseSmale.signedMorseComplexBaseChangeIso_inv_f_single`:
  its values on $`s \otimes c` and $`1 \otimes c` and, for its inverse, on $`s \cdot p`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexBaseChangeIsoMorseComplex)}`IsMorseSmale.signedMorseComplexBaseChangeIsoMorseComplex`:
  the reduction modulo two, with values
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexBaseChangeIsoMorseComplex_hom_f_tmul)}`IsMorseSmale.signedMorseComplexBaseChangeIsoMorseComplex_hom_f_tmul`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexBaseChangeIsoMorseComplex_inv_f_single)}`IsMorseSmale.signedMorseComplexBaseChangeIsoMorseComplex_inv_f_single`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (the Morse complex over $`\mathbb{Z}` and with other
  coefficients).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 4 (the Morse complex with integer coefficients).
-/

public section

open CategoryTheory
open scoped ContDiff Manifold TensorProduct ChangeOfRings

universe u v

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X}
  {hf : IsMorse 𝓘(ℝ, E) f}

/-- *$`\partial^2 = 0` passes along ring homomorphisms.* If the integral Morse boundary with
coefficients in {lean}`R` squares to zero, then so does the boundary with coefficients in {lean}`S`,
for any ring homomorphism {lean}`g : R →+* S`. The boundary of the chain $`a \cdot p` with
coefficients in {lean}`S` is $`a` times the image under {lean}`g` of the boundary of $`p` with
coefficients in {lean}`R`. In particular $`\partial^2 = 0` over $`\mathbb{Z}` gives
$`\partial^2 = 0` with coefficients in every ring, along {name}`Int.castRingHom`. -/
theorem signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_ringHom {R S : Type*} [Ring R]
    [Ring S] (g : R →+* S)
    (hsq : hX.signedMorseBoundary 𝔬 hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0) :
    hX.signedMorseBoundary 𝔬 hf S ∘ₗ hX.signedMorseBoundary 𝔬 hf S = 0 := by
  refine Finsupp.lhom_ext fun p a ↦ ?_
  -- `mapRange g` intertwines `∂ ∘ ∂` with coefficients in `R` and in `S`, and `single p a` is
  -- `a` times the image of `single p 1`.
  have := congrArg (Finsupp.mapRange g (map_zero g)) (LinearMap.congr_fun hsq (Finsupp.single p 1))
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.mapRange_zero,
    mapRange_signedMorseBoundary, Finsupp.mapRange_single, map_one] at this
  rw [LinearMap.comp_apply, ← Finsupp.smul_single_one, map_smul, map_smul, this, smul_zero,
    LinearMap.zero_apply]

namespace IsMorseSmale

variable (h : hX.IsMorseSmale)

section BaseChange

variable {R : Type u} {S : Type (max u v)} [CommRing R] [CommRing S] (g : R →+* S)

variable (𝔬 hf) in
/-- *Change of coefficients in the Morse complex.* For a homomorphism {lean}`g : R →+* S` of
commutative rings, extending the scalars of the integral Morse complex with coefficients in
{lean}`R` along {lean}`g` gives the integral Morse complex with coefficients in {lean}`S`. In each
degree it is {name}`ModuleCat.extendScalarsFinsuppIso`, which sends $`s \otimes c` to
$`s \cdot g(c)`, where $`g(c)` applies {lean}`g` to the coefficients of the chain $`c`; these
commute with the differentials, because both differentials are given by the same integral matrix.
The ring {lean}`S` may be in any universe above that of {lean}`R`, so for $`R = \mathbb{Z}` the
Morse complex with coefficients in any commutative ring {lean}`S` is
$`S \otimes_{\mathbb{Z}} CM_*(f; \mathbb{Z})`. -/
noncomputable def signedMorseComplexBaseChangeIso :
    ((ModuleCat.extendScalars g).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (h.signedMorseComplex 𝔬 hf R) ≅
      h.signedMorseComplex 𝔬 hf S :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ ModuleCat.extendScalarsFinsuppIso g _) <| by
    rintro _ n rfl
    rw [Functor.mapHomologicalComplex_obj_d, signedMorseComplex_d, signedMorseComplex_d]
    exact (ModuleCat.extendScalarsFinsuppIso_hom_naturality g
      (mapRange_signedMorseBoundaryAt hf g)).symm

/-- The change of coefficients {name}`signedMorseComplexBaseChangeIso` sends $`s \otimes c` to
$`s \cdot g(c)`, where the chain $`g(c)` is obtained by applying {lean}`g` to the coefficients of
{lean}`c`. -/
-- Not `@[simp]`: `simp` rewrites the terms of the extended complex inside the type of the
-- left-hand side (`Functor.mapHomologicalComplex_obj_X`), so it is not in simp-normal form.
theorem signedMorseComplexBaseChangeIso_hom_f_tmul (n : ℕ) (s : S)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) :
    (h.signedMorseComplexBaseChangeIso 𝔬 hf g).hom.f n (s ⊗ₜ[R,g] c) =
      s • Finsupp.mapRange g (map_zero g) c :=
  ModuleCat.extendScalarsFinsuppIso_hom_tmul g s c

/-- The change of coefficients {name}`signedMorseComplexBaseChangeIso` sends $`1 \otimes c` to the
chain $`g(c)` obtained by applying {lean}`g` to the coefficients of {lean}`c`. -/
-- Not `@[simp]`, for the same reason as `signedMorseComplexBaseChangeIso_hom_f_tmul`.
theorem signedMorseComplexBaseChangeIso_hom_f_one_tmul (n : ℕ)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) :
    (h.signedMorseComplexBaseChangeIso 𝔬 hf g).hom.f n ((1 : S) ⊗ₜ[R,g] c) =
      Finsupp.mapRange g (map_zero g) c :=
  ModuleCat.extendScalarsFinsuppIso_hom_one_tmul g c

/-- The inverse of the change of coefficients {name}`signedMorseComplexBaseChangeIso` sends the
chain $`s \cdot p` with coefficients in {lean}`S` to $`s \otimes p`. -/
-- Not `@[simp]`, for the same reason as `signedMorseComplexBaseChangeIso_hom_f_tmul`.
theorem signedMorseComplexBaseChangeIso_inv_f_single (n : ℕ)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) (s : S) :
    (h.signedMorseComplexBaseChangeIso 𝔬 hf g).inv.f n (Finsupp.single p s) =
      s ⊗ₜ[R,g] (Finsupp.single p 1 : (h.signedMorseComplex 𝔬 hf R).X n) :=
  ModuleCat.extendScalarsFinsuppIso_inv_single g p s

end BaseChange

variable (𝔬 hf) in
/-- *The reduction of the integral Morse complex modulo two.* Extending the scalars of the
integral Morse complex to {lean}`ZMod 2` gives the mod-two Morse complex, whatever the orientations:
modulo two the signs of the trajectories disappear, and the signed counts become the numbers of
trajectories. -/
noncomputable def signedMorseComplexBaseChangeIsoMorseComplex :
    ((ModuleCat.extendScalars (algebraMap ℤ (ZMod 2))).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (h.signedMorseComplex 𝔬 hf ℤ) ≅ h.morseComplex hf :=
  h.signedMorseComplexBaseChangeIso 𝔬 hf (algebraMap ℤ (ZMod 2)) ≪≫
    eqToIso h.signedMorseComplex_zmod_two

/-- The reduction modulo two {name}`signedMorseComplexBaseChangeIsoMorseComplex` sends
$`s \otimes c` to {lean}`s` times the chain {lean}`c` reduced modulo two. -/
-- Not `@[simp]`, for the same reason as `signedMorseComplexBaseChangeIso_hom_f_tmul`. The
-- right-hand side is stated in `_ →₀ ZMod 2`: with the module structure of the term of the
-- mod-two complex, checking the proof would compare the two complexes, differentials included.
theorem signedMorseComplexBaseChangeIsoMorseComplex_hom_f_tmul (n : ℕ) (s : ZMod 2)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) :
    (h.signedMorseComplexBaseChangeIsoMorseComplex 𝔬 hf).hom.f n
        (s ⊗ₜ[ℤ, algebraMap ℤ (ZMod 2)] c) =
      (s • Finsupp.mapRange (algebraMap ℤ (ZMod 2)) (map_zero _) c :
        {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ZMod 2) := by
  simp only [signedMorseComplexBaseChangeIsoMorseComplex, Iso.trans_hom, eqToIso.hom,
    HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f, ModuleCat.hom_comp]
  exact h.signedMorseComplexBaseChangeIso_hom_f_tmul (algebraMap ℤ (ZMod 2)) n s c

/-- The inverse of the reduction modulo two {name}`signedMorseComplexBaseChangeIsoMorseComplex`
sends the chain $`s \cdot p` with coefficients in {lean}`ZMod 2` to $`s \otimes p`. -/
-- Not `@[simp]`, for the same reason as `signedMorseComplexBaseChangeIso_hom_f_tmul`.
theorem signedMorseComplexBaseChangeIsoMorseComplex_inv_f_single (n : ℕ)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) (s : ZMod 2) :
    (h.signedMorseComplexBaseChangeIsoMorseComplex 𝔬 hf).inv.f n (Finsupp.single p s) =
      s ⊗ₜ[ℤ, algebraMap ℤ (ZMod 2)]
        (Finsupp.single p 1 : (h.signedMorseComplex 𝔬 hf ℤ).X n) := by
  simp only [signedMorseComplexBaseChangeIsoMorseComplex, Iso.trans_inv, eqToIso.inv,
    HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f, ModuleCat.hom_comp]
  exact h.signedMorseComplexBaseChangeIso_inv_f_single (algebraMap ℤ (ZMod 2)) n p s

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
