/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Cochain
public import TauCeti.Geometry.Manifold.Morse.Boundary.OrientationChange
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedChainComplex
public import TauCeti.LinearAlgebra.Finsupp.IntLinearMap
import TauCeti.Data.Finsupp.MapDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral Morse cochain complex

Let $`f` be a Morse function on a compact boundaryless manifold $`M`, $`X` a Morse–Smale
pseudo-gradient adapted to $`f`, and $`\mathfrak{o}` : {name}`TauCeti.MorseOrientation` $`f` $`X`
orientations of the unstable manifolds, with integral Morse chain complex $`CM_*(f; \mathbb{Z})`
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplex`). For a ring $`R`, the
*Morse cochain complex with coefficients in $`R`*
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex`) is

$`C^n_M(f; R) = \operatorname{Hom}_{\mathbb{Z}}(CM_n(f; \mathbb{Z}), R)`, with coboundary
$`\delta a = a \circ \partial`.

Its cohomology is the Morse cohomology of $`(f, X)` with coefficients in $`R`. The cochains are the
additive maps on the integral chains, so the construction uses $`\partial^2 = 0` over $`\mathbb{Z}`
only, and the signs of the trajectories enter through the integral boundary. It makes no
orientability assumption on $`M`. The cochains of index $`n` form an $`R`-module through the values,
and the coboundary from index $`n` to index $`n + 1` is the transpose of the graded integral
boundary {name}`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryAt`.

*Change of coefficients.* For a commutative ring $`R`, an additive map on the free abelian group on
the critical points of index $`n` is determined by its values on the critical points, and so is an
$`R`-linear form on the free $`R`-module on them. This identifies the integral cochains with the
$`R`-linear forms on the Morse chains with coefficients in $`R`, compatibly with the coboundaries,
because the boundary with coefficients in $`R` is the integral boundary with its coefficients cast
into $`R` ({name}`TauCeti.IsAdaptedPseudoGradient.mapRange_signedMorseBoundaryAt`). So the integral
Morse cochain complex is the $`R`-dual of the Morse chain complex with coefficients in $`R`
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexIso`). With
coefficients in {lean}`ZMod 2`, it is the mod-two Morse cochain complex
{name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainComplex`, whatever the orientations
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexIsoMorseCochainComplex`).

The cochains, and so the Morse cohomology, vanish above the dimension of $`M`.

*Changing the orientation data.* For two choices $`\mathfrak{o}` and $`\mathfrak{o}'` of orientation
data the integral boundaries are conjugate by the sign reversal of the chains on the reversal set of
$`\mathfrak{o}` and $`\mathfrak{o}'`
({name}`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryAt_eq_signReversal_comp`), so composing
cochains with that sign reversal is an isomorphism of Morse cochain complexes
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexOrientationIso`),
the transpose of the isomorphism
{name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIso` of chain complexes. These
isomorphisms form a transitive system, so the Morse cohomology of $`(f, X)` is determined, up to
canonical isomorphism, by $`f` and $`X` alone.

*Cochains as linear forms on all Morse chains.* For a commutative ring $`R`, an integral cochain of
index $`i` extends to the $`R`-linear form on all Morse chains with coefficients in $`R` which
vanishes on the critical points of other indices ({forward}`TauCeti.signedMorseCochainExtension`),
and an $`R`-linear form on all Morse chains restricts to an integral cochain of each index
({forward}`TauCeti.signedMorseCochainRestriction`); restriction undoes extension. Both intertwine
the coboundary $`\delta a = a \circ \partial` with the total boundary with coefficients in $`R`.
Products of cochains, such as the cup product of
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Cohomology`, are built
from products of linear forms on all Morse chains through them.

## Main declarations

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex)}`signedMorseCochainComplex`:
  the Morse cochain complex $`\operatorname{Hom}_{\mathbb{Z}}(CM_*(f; \mathbb{Z}), R)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex_X)}`signedMorseCochainComplex_X`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex_d_apply)}`signedMorseCochainComplex_d_apply`:
  its terms and its coboundary $`\delta a = a \circ \partial`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex_d_eq_zero_of_signedMorseBoundaryAt_eq_zero)}`signedMorseCochainComplex_d_eq_zero_of_signedMorseBoundaryAt_eq_zero`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex_d_eq_zero_of_signedMorseBoundary_eq_zero)}`signedMorseCochainComplex_d_eq_zero_of_signedMorseBoundary_eq_zero`:
  the coboundary vanishes where the integral boundary does.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isZero_homology_signedMorseCochainComplex_of_finrank_lt)}`isZero_homology_signedMorseCochainComplex_of_finrank_lt`:
  the Morse cohomology vanishes above the dimension.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_linearEquiv_homology_zero_signedMorseCochainComplex)}`nonempty_linearEquiv_homology_zero_signedMorseCochainComplex`:
  with a unique minimum and zero boundary into degree $`0`, the Morse cohomology in degree $`0` is
  $`R`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexIso)}`signedMorseCochainComplexIso`:
  over a commutative ring $`R`, the integral Morse cochain complex is the $`R`-dual of the Morse
  chain complex with coefficients in $`R`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexIso_hom_f_apply_single)}`signedMorseCochainComplexIso_hom_f_apply_single`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexIso_inv_f_apply_single)}`signedMorseCochainComplexIso_inv_f_apply_single`:
  its values on the critical points.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexIsoMorseCochainComplex)}`signedMorseCochainComplexIsoMorseCochainComplex`:
  with coefficients in {lean}`ZMod 2` it is the mod-two Morse cochain complex, with the value lemmas
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexIsoMorseCochainComplex_hom_f_apply_single)}`signedMorseCochainComplexIsoMorseCochainComplex_hom_f_apply_single`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexIsoMorseCochainComplex_inv_f_apply_single)}`signedMorseCochainComplexIsoMorseCochainComplex_inv_f_apply_single`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexOrientationIso)}`signedMorseCochainComplexOrientationIso`:
  the isomorphism of Morse cochain complexes for two choices of orientation data, with
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexOrientationIso_self)}`signedMorseCochainComplexOrientationIso_self`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexOrientationIso_trans)}`signedMorseCochainComplexOrientationIso_trans`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexOrientationIso_symm)}`signedMorseCochainComplexOrientationIso_symm`.

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.intLinearMapEquiv_signedMorseBoundaryAt)}`intLinearMapEquiv_signedMorseBoundaryAt`:
  over a commutative ring $`R`, the $`R`-linear form of an integral cochain composed with the
  boundary is the $`R`-linear form of its coboundary.

In the namespace TauCeti:

* {forward (full := TauCeti.signedMorseCochainExtension)}`signedMorseCochainExtension`,
  {forward (full := TauCeti.signedMorseCochainRestriction)}`signedMorseCochainRestriction`: integral
  cochains as linear forms on all Morse chains, and back, with
  {forward (full := TauCeti.signedMorseCochainRestriction_signedMorseCochainExtension)}`signedMorseCochainRestriction_signedMorseCochainExtension`
  and, for linear forms of one degree,
  {forward (full := TauCeti.signedMorseCochainExtension_signedMorseCochainRestriction)}`signedMorseCochainExtension_signedMorseCochainRestriction`.
* {forward (full := TauCeti.signedMorseCochainExtension_comp_signReversal)}`signedMorseCochainExtension_comp_signReversal`,
  {forward (full := TauCeti.signedMorseCochainRestriction_comp_signReversal)}`signedMorseCochainRestriction_comp_signReversal`:
  compatibility with sign reversals of the chains.

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCochainExtension_comp_signedMorseBoundaryAt)}`signedMorseCochainExtension_comp_signedMorseBoundaryAt`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCochainRestriction_comp_signedMorseBoundaryAt)}`signedMorseCochainRestriction_comp_signedMorseBoundaryAt`:
  compatibility with the coboundary.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff)}`signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff`:
  a cochain is a cocycle exactly when its extension vanishes on boundaries, and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainRestriction_comp_signedMorseBoundary_mem_range)}`IsMorseSmale.signedMorseCochainRestriction_comp_signedMorseBoundary_mem_range`:
  the restriction of a form composed with the total Morse boundary is a coboundary.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.comp_signedMorseBoundary_eq_zero_of_finrank_le)}`comp_signedMorseBoundary_eq_zero_of_finrank_le`:
  a linear form of top degree vanishes on boundaries.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (Morse cohomology as the homology of the dual complex).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 4 (the Morse complex with integer coefficients and Morse cohomology).
-/

public section

universe u v

open CategoryTheory Limits Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X}
  {hf : IsMorse 𝓘(ℝ, E) f} {R : Type v} [Ring R]

namespace IsMorseSmale

variable (h : hX.IsMorseSmale)

variable (𝔬 hf R) in
/-- *The Morse cochain complex with coefficients in a ring {lean}`R`.* For a Morse–Smale adapted
pseudo-gradient, the cochain complex of {lean}`R`-modules whose term in degree $`n` is the module
$`\operatorname{Hom}_{\mathbb{Z}}(CM_n(f; \mathbb{Z}), R)` of additive maps from the integral Morse
chains of index $`n` to {lean}`R`, with coboundary $`\delta a = a \circ \partial` given by
precomposition with the graded integral Morse boundary. Its cohomology is the Morse cohomology of
{lean}`f` and the pseudo-gradient with coefficients in {lean}`R`. -/
-- The body is exposed so that the terms of the complex compute to the modules of additive maps on
-- the integral Morse chains, which the statements of `signedMorseCochainComplex_X` and
-- `signedMorseCochainComplex_d` need.
@[expose]
noncomputable def signedMorseCochainComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of
    (fun n ↦ ModuleCat.of R
      (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R))
    (fun n ↦ ModuleCat.ofHom (LinearMap.lcomp R R (hX.signedMorseBoundaryAt 𝔬 hf ℤ n)))
    fun n ↦ by
      have hsq := (signedMorseBoundaryAt_comp_signedMorseBoundaryAt_eq_zero_iff hf).2
        (h.signedMorseBoundary_comp_signedMorseBoundary hf 𝔬 (R := ℤ)) n
      ext a p
      -- The composite sends `a` to `a ∘ ∂ ∘ ∂ = 0`.
      exact (congrArg a (LinearMap.congr_fun hsq _)).trans (map_zero a)

/-- The term of the Morse cochain complex in degree {lean}`n` is the module of additive maps from
the integral Morse chains of index {lean}`n` to {lean}`R`. -/
@[simp]
theorem signedMorseCochainComplex_X (n : ℕ) :
    (h.signedMorseCochainComplex 𝔬 hf R).X n = ModuleCat.of R
      (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :=
  (rfl)

/-- The coboundary of the Morse cochain complex from degree {lean}`n` to degree $`n + 1` is the
transpose of the graded integral Morse boundary from index $`n + 1` to index {lean}`n`. -/
theorem signedMorseCochainComplex_d (n : ℕ) :
    (h.signedMorseCochainComplex 𝔬 hf R).d n (n + 1) =
      ModuleCat.ofHom (LinearMap.lcomp R R (hX.signedMorseBoundaryAt 𝔬 hf ℤ n)) := by
  simp [signedMorseCochainComplex]

/-- The Morse coboundary of a cochain {lean}`a` of index {lean}`n` is $`a \circ \partial`, its
composite with the graded integral Morse boundary from index $`n + 1`. -/
@[simp]
theorem signedMorseCochainComplex_d_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    (h.signedMorseCochainComplex 𝔬 hf R).d n (n + 1) a =
      a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ n := by
  rw [signedMorseCochainComplex_d]
  -- As in `signedMorseComplex_d_apply`, the morphism is typed between the terms of the complex,
  -- which are the modules of additive maps only by definition, so `simp` does not fire.
  exact ModuleCat.ofHom_apply _ a

/-- If the graded integral Morse boundary from index $`n + 1` vanishes, so does the coboundary of
the Morse cochain complex from degree {lean}`n` to degree $`n + 1`. -/
theorem signedMorseCochainComplex_d_eq_zero_of_signedMorseBoundaryAt_eq_zero (n : ℕ)
    (h0 : hX.signedMorseBoundaryAt 𝔬 hf ℤ n = 0) :
    (h.signedMorseCochainComplex 𝔬 hf R).d n (n + 1) = 0 := by
  rw [signedMorseCochainComplex_d, h0]
  ext a c
  -- Both sides are zero; the zero morphism is typed between the terms of the complex.
  simp only [ModuleCat.hom_ofHom, LinearMap.lcomp_apply', LinearMap.comp_zero]
  rfl

/-- If the total integral Morse boundary vanishes, every coboundary of the Morse cochain complex is
zero. -/
theorem signedMorseCochainComplex_d_eq_zero_of_signedMorseBoundary_eq_zero
    (h0 : hX.signedMorseBoundary 𝔬 hf ℤ = 0) (i j : ℕ) :
    (h.signedMorseCochainComplex 𝔬 hf R).d i j = 0 := by
  by_cases hij : (ComplexShape.up ℕ).Rel i j
  · obtain rfl : i + 1 = j := hij
    exact h.signedMorseCochainComplex_d_eq_zero_of_signedMorseBoundaryAt_eq_zero i
      (signedMorseBoundaryAt_eq_zero_of_signedMorseBoundary_eq_zero h0 i)
  · exact (h.signedMorseCochainComplex 𝔬 hf R).shape i j hij

/-- The Morse cochain complex vanishes above the dimension of {lean}`M`. -/
theorem isZero_signedMorseCochainComplex_X_of_finrank_lt {n : ℕ} (hn : finrank ℝ E < n) :
    IsZero ((h.signedMorseCochainComplex 𝔬 hf R).X n) := by
  rw [signedMorseCochainComplex_X, ModuleCat.isZero_iff_subsingleton]
  have : IsEmpty {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} :=
    ⟨fun p ↦ (manifoldMorseIndex_le_finrank.trans_lt hn).ne p.property⟩
  infer_instance

/-- The Morse cohomology vanishes above the dimension of {lean}`M`. -/
theorem isZero_homology_signedMorseCochainComplex_of_finrank_lt {n : ℕ}
    (hn : finrank ℝ E < n) :
    IsZero ((h.signedMorseCochainComplex 𝔬 hf R).homology n) :=
  (HomologicalComplex.ExactAt.of_isZero
    (h.isZero_signedMorseCochainComplex_X_of_finrank_lt hn)).isZero_homology

/-- *$`H^0 = R` with a unique minimum.* If {lean}`f` has a unique critical point {lean}`p` of index
$`0` and the graded integral Morse boundary into index $`0` vanishes, the Morse cohomology in degree
$`0` with coefficients in {lean}`R` is {lean}`R`: the coboundary out of degree $`0` is the transpose
of that boundary, and a cochain of index $`0` is its value at {lean}`p`. -/
theorem nonempty_linearEquiv_homology_zero_signedMorseCochainComplex
    (h0 : hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 = 0)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 0})
    (hp : ∀ q : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 0}, q = p) :
    Nonempty ((h.signedMorseCochainComplex 𝔬 hf R).homology 0 ≃ₗ[R] R) := by
  let : Unique {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 0} := ⟨⟨p⟩, hp⟩
  set K := h.signedMorseCochainComplex 𝔬 hf R
  -- No coboundary enters degree `0`, and the coboundary out of it is the transpose of the
  -- boundary into degree `0`, which vanishes.
  have h₁ : K.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := K.shape _ _ (by simp)
  have h₂ : K.d 0 ((ComplexShape.up ℕ).next 0) = 0 := by
    rw [CochainComplex.next]
    exact h.signedMorseCochainComplex_d_eq_zero_of_signedMorseBoundaryAt_eq_zero 0 h0
  exact ⟨(K.XIsoHomologyOfDEqZero 0 h₁ h₂).toLinearEquiv.symm.trans
    ((Finsupp.llift R ℤ R _).symm.trans (LinearEquiv.funUnique _ R R))⟩

end IsMorseSmale

/-! ### Change of coefficients -/

section CommRing

variable {R : Type v} [CommRing R]

/-- *The {lean}`R`-linear form of a coboundary.* The {lean}`R`-linear form associated with an
integral cochain {lean}`a`, evaluated on the graded boundary of a chain {lean}`c` with coefficients
in {lean}`R`, is the value at {lean}`c` of the {lean}`R`-linear form associated with the coboundary
$`a \circ \partial`. -/
theorem intLinearMapEquiv_signedMorseBoundaryAt {n : ℕ}
    (a : ({q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = n} →₀ ℤ) →ₗ[ℤ] R)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1} →₀ R) :
    Finsupp.intLinearMapEquiv _ R R a (hX.signedMorseBoundaryAt 𝔬 hf R n c) =
      Finsupp.intLinearMapEquiv _ R R (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ n) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add]
  | single p r =>
    -- The boundary of `r • p` is `r` times the integral boundary of `p`, cast into `R`.
    have hp : hX.signedMorseBoundaryAt 𝔬 hf R n (Finsupp.single p r) =
        r • Finsupp.mapRange (Int.castAddHom R) (map_zero _)
          (hX.signedMorseBoundaryAt 𝔬 hf ℤ n (Finsupp.single p 1)) := by
      rw [mapRange_signedMorseBoundaryAt, ← map_smul]
      simp
    rw [hp, map_smul, Finsupp.intLinearMapEquiv_apply_mapRange,
      Finsupp.intLinearMapEquiv_apply_single, LinearMap.comp_apply]

/-- {name}`intLinearMapEquiv_signedMorseBoundaryAt` for the {name}`ModuleCat` form
{name}`Finsupp.intLinearMapEquivModuleCat`, whose values are lifted to the universe of the chains.
-/
private theorem intLinearMapEquivModuleCat_signedMorseBoundaryAt {n : ℕ}
    (a : ({q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = n} →₀ ℤ) →ₗ[ℤ] R)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1} →₀ R) :
    (Finsupp.intLinearMapEquivModuleCat _ R a (hX.signedMorseBoundaryAt 𝔬 hf R n c)).down =
      (Finsupp.intLinearMapEquivModuleCat _ R (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ n) c).down :=
  (Finsupp.intLinearMapEquivModuleCat_apply _ _).trans
    ((intLinearMapEquiv_signedMorseBoundaryAt a c).trans
      (Finsupp.intLinearMapEquivModuleCat_apply _ _).symm)

namespace IsMorseSmale

variable (h : hX.IsMorseSmale)

variable (𝔬 hf R) in
/-- *The integral Morse cochains are the {lean}`R`-dual of the Morse chains with coefficients in
{lean}`R`.* For a commutative ring {lean}`R`, reading an additive map from the integral Morse chains
to {lean}`R` as the {lean}`R`-linear form on the Morse chains with coefficients in {lean}`R` with
the same values on the critical points is an isomorphism from the Morse cochain complex
$`\operatorname{Hom}_{\mathbb{Z}}(CM_*(f; \mathbb{Z}), R)` to the {lean}`R`-dual
$`\operatorname{Hom}_R(CM_*(f; R), R)` of the Morse chain complex with coefficients in {lean}`R`.
Here {lean}`R` is lifted to the universe of the chains. -/
noncomputable def signedMorseCochainComplexIso :
    h.signedMorseCochainComplex 𝔬 hf R ≅
      (h.signedMorseComplex 𝔬 hf R).linearYonedaObj R
        (ModuleCat.of R (ULift.{u} R)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Finsupp.intLinearMapEquivModuleCat
      {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} R).toModuleIso)
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      rw [ChainComplex.linearYonedaObj_d, signedMorseComplex_d, signedMorseCochainComplex_d]
      ext a : 2
      refine ModuleCat.hom_ext (Finsupp.lhom_ext fun p r ↦ ULift.ext ?_)
      -- The terms of both complexes are the modules of `Finsupp.intLinearMapEquivModuleCat` only by
      -- definition (`signedMorseCochainComplex_X`, `signedMorseComplex_X`), so the elementwise
      -- identity is applied with `exact` rather than rewritten into the goal.
      exact intLinearMapEquivModuleCat_signedMorseBoundaryAt a (Finsupp.single p r)

/-- The {lean}`R`-linear form associated with an integral cochain {lean}`a` of index {lean}`n` takes
the value $`r \cdot a(p)` at $`r \cdot p`, for every critical point {lean}`p` of index {lean}`n`. -/
-- The value of the isomorphism is a morphism of modules out of the chains with coefficients in `R`,
-- which are the terms of `signedMorseComplex` only by definition, so the source and target of the
-- morphism applied are named.
@[simp]
theorem signedMorseCochainComplexIso_hom_f_apply_single {n : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) (r : R) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier]
    (ConcreteCategory.hom (X := ModuleCat.of R (_ →₀ R)) (Y := ModuleCat.of R (ULift.{u} R))
      ((h.signedMorseCochainComplexIso 𝔬 hf R).hom.f n a) (Finsupp.single p r)).down =
      r * a (Finsupp.single p 1) :=
  (Finsupp.intLinearMapEquivModuleCat_apply a _).trans
    (Finsupp.intLinearMapEquiv_apply_single a p r)

/-- The integral cochain associated with an {lean}`R`-linear form {lean}`φ` on the Morse chains of
index {lean}`n` with coefficients in {lean}`R` takes the value $`k \cdot \varphi p` at $`k \cdot p`,
for every critical point {lean}`p` of index {lean}`n`. -/
-- The value of the inverse is an additive map on the integral chains, which are the terms of
-- `signedMorseCochainComplex` only by definition, so the target of the morphism applied is named.
@[simp]
theorem signedMorseCochainComplexIso_inv_f_apply_single {n : ℕ}
    (φ : ModuleCat.of R
        ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) ⟶
      ModuleCat.of R (ULift.{u} R))
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) (k : ℤ) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier]
    ConcreteCategory.hom (Y := ModuleCat.of R (_ →ₗ[ℤ] R))
      ((h.signedMorseCochainComplexIso 𝔬 hf R).inv.f n) φ (Finsupp.single p k) =
      k • (φ (Finsupp.single p 1)).down :=
  Finsupp.intLinearMapEquivModuleCat_symm_apply_single φ p k

end IsMorseSmale

end CommRing

namespace IsMorseSmale

variable (h : hX.IsMorseSmale)

variable (𝔬 hf) in
/-- *The integral Morse cochain complex modulo two is the mod-two Morse cochain complex.* Under the
Morse–Smale condition, the Morse cochain complex
$`\operatorname{Hom}_{\mathbb{Z}}(CM_*(f; \mathbb{Z}), \operatorname{ZMod} 2)` is isomorphic to the
mod-two Morse cochain complex
$`\operatorname{Hom}(CM_*(f; \operatorname{ZMod} 2), \operatorname{ZMod} 2)`, whatever the
orientations of the unstable manifolds. -/
-- The components are those of `signedMorseCochainComplexIso`. The isomorphism is built from them
-- rather than composed with an `eqToIso` along `IsMorseSmale.signedMorseComplex_zmod_two`, so that
-- its values compute by definition, as in the value lemmas below.
noncomputable def signedMorseCochainComplexIsoMorseCochainComplex :
    h.signedMorseCochainComplex 𝔬 hf (ZMod 2) ≅ h.morseCochainComplex hf :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Finsupp.intLinearMapEquivModuleCat
      {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} (ZMod 2)).toModuleIso)
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      unfold morseCochainComplex
      rw [ChainComplex.linearYonedaObj_d, morseComplex_d,
        ← h.signedMorseBoundaryAt_eq_morseBoundaryAt (𝔬 := 𝔬), signedMorseCochainComplex_d]
      ext a : 2
      refine ModuleCat.hom_ext (Finsupp.lhom_ext fun p r ↦ ULift.ext ?_)
      -- As in `signedMorseCochainComplexIso`, the mod-two boundary being the integral one cast
      -- into `ZMod 2`.
      exact intLinearMapEquivModuleCat_signedMorseBoundaryAt a (Finsupp.single p r)

/-- The mod-two linear form associated with an integral cochain {lean}`a` of index {lean}`n` takes
the value $`r \cdot a(p)` at $`r \cdot p`, for every critical point {lean}`p` of index {lean}`n`. -/
-- As for `signedMorseCochainComplexIso_hom_f_apply_single`, the source and target of the morphism
-- applied are named.
@[simp]
theorem signedMorseCochainComplexIsoMorseCochainComplex_hom_f_apply_single {n : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] ZMod 2)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) (r : ZMod 2) :
    (ConcreteCategory.hom (X := ModuleCat.of (ZMod 2) (_ →₀ ZMod 2))
      (Y := ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))
      ((h.signedMorseCochainComplexIsoMorseCochainComplex 𝔬 hf).hom.f n a)
        (Finsupp.single p r)).down =
      r * a (Finsupp.single p 1) :=
  (Finsupp.intLinearMapEquivModuleCat_apply a _).trans
    (Finsupp.intLinearMapEquiv_apply_single a p r)

/-- The integral cochain associated with a mod-two linear form {lean}`φ` on the Morse chains of
index {lean}`n` takes the value $`k \cdot \varphi p` at $`k \cdot p`, for every critical point
{lean}`p` of index {lean}`n`. -/
-- As for `signedMorseCochainComplexIso_inv_f_apply_single`, the target of the morphism applied is
-- named.
@[simp]
theorem signedMorseCochainComplexIsoMorseCochainComplex_inv_f_apply_single {n : ℕ}
    (φ : ModuleCat.of (ZMod 2)
        ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ZMod 2) ⟶
      ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) (k : ℤ) :
    ConcreteCategory.hom (Y := ModuleCat.of (ZMod 2) (_ →ₗ[ℤ] ZMod 2))
      ((h.signedMorseCochainComplexIsoMorseCochainComplex 𝔬 hf).inv.f n) φ (Finsupp.single p k) =
      k • (φ (Finsupp.single p 1)).down :=
  Finsupp.intLinearMapEquivModuleCat_symm_apply_single φ p k

end IsMorseSmale

end IsAdaptedPseudoGradient

/-! ### Cochains as linear forms on all Morse chains -/

section Extension

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

variable {R : Type v} [CommRing R]

variable (f R) in
/-- *An integral Morse cochain as a linear form on all Morse chains.* For a commutative ring
{lean}`R`, an additive map $`a` from the integral Morse chains of index {lean}`i` to {lean}`R`,
extended to the {lean}`R`-linear form on all Morse chains with coefficients in {lean}`R` whose value
on a chain is the value of $`a` on its part of index {lean}`i`
({forward}`TauCeti.signedMorseCochainExtension_apply`): it takes the value $`a(p)` at a critical
point $`p` of index {lean}`i` and vanishes at the critical points of other indices. -/
noncomputable def signedMorseCochainExtension (i : ℕ) :
    (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) →ₗ[R]
      ((criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R) :=
  LinearMap.lcomp R R (Finsupp.lsubtypeDomain
      {p : criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f p = i}) ∘ₗ
    (Finsupp.intLinearMapEquiv _ R R).toLinearMap

/-- The value of the extension of an integral cochain {lean}`a` of index {lean}`i` on a chain
{lean}`c` is the value of the {lean}`R`-linear form associated with {lean}`a` on the part of index
{lean}`i` of {lean}`c`. -/
theorem signedMorseCochainExtension_apply (i : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R)
    (c : criticalPoints 𝓘(ℝ, E) f →₀ R) :
    signedMorseCochainExtension f R i a c = Finsupp.intLinearMapEquiv _ R R a
      (c.subtypeDomain fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p = i) :=
  (rfl)

/-- The extension of an integral cochain {lean}`a` of index {lean}`i` takes at $`r \cdot q`, for a
critical point {lean}`q` of index {lean}`i`, the value $`r \cdot a(q)`. -/
@[simp]
theorem signedMorseCochainExtension_single_of_eq (i : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R)
    {q : criticalPoints 𝓘(ℝ, E) f} (hq : manifoldMorseIndex 𝓘(ℝ, E) f q = i) (r : R) :
    signedMorseCochainExtension f R i a (Finsupp.single q r) =
      r * a (Finsupp.single ⟨q, hq⟩ 1) := by
  rw [signedMorseCochainExtension_apply, Finsupp.subtypeDomain_single_of_pos
    (p := fun x : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f x = i) hq,
    Finsupp.intLinearMapEquiv_apply_single, smul_eq_mul]

/-- The extension of an integral cochain of index {lean}`i` vanishes at the critical points of index
other than {lean}`i`. -/
@[simp]
theorem signedMorseCochainExtension_single_of_ne (i : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R)
    {q : criticalPoints 𝓘(ℝ, E) f} (hq : manifoldMorseIndex 𝓘(ℝ, E) f q ≠ i) (r : R) :
    signedMorseCochainExtension f R i a (Finsupp.single q r) = 0 := by
  rw [signedMorseCochainExtension_apply, Finsupp.subtypeDomain_single_of_neg
    (p := fun x : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f x = i) hq, map_zero]

/-- On a chain of index {lean}`i`, read as a chain on all critical points, the extension of an
integral cochain {lean}`a` of index {lean}`i` is the {lean}`R`-linear form associated with
{lean}`a`. -/
theorem signedMorseCochainExtension_mapDomain (i : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ R) :
    signedMorseCochainExtension f R i a (c.mapDomain Subtype.val) =
      Finsupp.intLinearMapEquiv _ R R a c := by
  rw [signedMorseCochainExtension_apply, Finsupp.subtypeDomain_mapDomain_subtype]

variable (f R) in
/-- *A linear form on all Morse chains as an integral Morse cochain.* For a commutative ring
{lean}`R`, an {lean}`R`-linear form $`\varphi` on the Morse chains with coefficients in {lean}`R`,
restricted to the chains of index {lean}`n` and read as the additive map on the integral chains of
index {lean}`n` with the same values on the critical points
({forward}`TauCeti.signedMorseCochainRestriction_single`). -/
noncomputable def signedMorseCochainRestriction (n : ℕ) :
    ((criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R) →ₗ[R]
      (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :=
  (Finsupp.intLinearMapEquiv _ R R).symm.toLinearMap ∘ₗ
    LinearMap.lcomp R R (Finsupp.lmapDomain R R Subtype.val)

/-- The restriction of a linear form {lean}`φ` takes on an integral chain {lean}`c` of index
{lean}`n` the value of {lean}`φ` on {lean}`c`, with its coefficients cast into {lean}`R` and read as
a chain on all critical points. -/
theorem signedMorseCochainRestriction_apply (n : ℕ)
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) :
    signedMorseCochainRestriction f R n φ c =
      φ ((Finsupp.mapRange (Int.castAddHom R) (map_zero _) c).mapDomain Subtype.val) := by
  rw [← Finsupp.intLinearMapEquiv_apply_mapRange (R := R)]
  simp [signedMorseCochainRestriction]

/-- The restriction of a linear form {lean}`φ` takes at $`k \cdot p`, for a critical point {lean}`p`
of index {lean}`n`, the value $`k \cdot \varphi p`. -/
@[simp]
theorem signedMorseCochainRestriction_single (n : ℕ)
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) (k : ℤ) :
    signedMorseCochainRestriction f R n φ (Finsupp.single p k) =
      k • φ (Finsupp.single p.val 1) := by
  simp [signedMorseCochainRestriction, Finsupp.intLinearMapEquiv_symm_apply_single]

/-- *Restriction undoes extension.* Restricting to the chains of index {lean}`i` the extension of an
integral cochain {lean}`a` of index {lean}`i` gives back {lean}`a`. -/
@[simp]
theorem signedMorseCochainRestriction_signedMorseCochainExtension (i : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainRestriction f R i (signedMorseCochainExtension f R i a) = a :=
  Finsupp.lhom_ext fun p k ↦ by
    rw [signedMorseCochainRestriction_single,
      signedMorseCochainExtension_single_of_eq _ _ p.property, one_mul,
      Finsupp.map_single_int a p k]

/-- *Extension undoes restriction* on linear forms of degree {lean}`n`. Extending the restriction to
the chains of index {lean}`n` of an {lean}`R`-linear form {lean}`φ` on all Morse chains which
vanishes at the critical points of index other than {lean}`n` gives back {lean}`φ`. -/
theorem signedMorseCochainExtension_signedMorseCochainRestriction (n : ℕ)
    {φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R}
    (hφ : ∀ p : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p ≠ n →
      φ (Finsupp.single p 1) = 0) :
    signedMorseCochainExtension f R n (signedMorseCochainRestriction f R n φ) = φ :=
  Finsupp.lhom_ext fun p r ↦ by
    by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f p = n
    · rw [signedMorseCochainExtension_single_of_eq _ _ hp, signedMorseCochainRestriction_single,
        one_smul, ← smul_eq_mul, ← map_smul, Finsupp.smul_single_one]
    · rw [signedMorseCochainExtension_single_of_ne _ _ hp, ← Finsupp.smul_single_one, map_smul,
        hφ p hp, smul_zero]

end Extension

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X} {hf : IsMorse 𝓘(ℝ, E) f}
  {R : Type v} [CommRing R]

/-- *Extension and the coboundary.* The extension of the coboundary $`a \circ \partial` of an
integral cochain {lean}`a` of index {lean}`i` is the extension of {lean}`a` composed with the total
Morse boundary with coefficients in {lean}`R`. -/
theorem signedMorseCochainExtension_comp_signedMorseBoundaryAt (i : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainExtension f R (i + 1) (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ i) =
      signedMorseCochainExtension f R i a ∘ₗ hX.signedMorseBoundary 𝔬 hf R := by
  refine LinearMap.ext fun c ↦ ?_
  rw [LinearMap.comp_apply, signedMorseCochainExtension_apply, signedMorseCochainExtension_apply,
    ← signedMorseBoundaryAt_subtypeDomain, intLinearMapEquiv_signedMorseBoundaryAt]

/-- *Restriction and the coboundary.* The coboundary $`\varphi| \circ \partial` of the restriction
of a linear form {lean}`φ` to the chains of index {lean}`n` is the restriction of
$`\varphi \circ \partial` to the chains of index $`n + 1`. -/
theorem signedMorseCochainRestriction_comp_signedMorseBoundaryAt (n : ℕ)
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R) :
    signedMorseCochainRestriction f R n φ ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ n =
      signedMorseCochainRestriction f R (n + 1) (φ ∘ₗ hX.signedMorseBoundary 𝔬 hf R) := by
  refine LinearMap.ext fun c ↦ ?_
  rw [LinearMap.comp_apply, signedMorseCochainRestriction_apply,
    signedMorseCochainRestriction_apply, LinearMap.comp_apply, mapRange_signedMorseBoundaryAt,
    mapDomain_signedMorseBoundaryAt]

/-- *Restricting to index zero kills boundaries.* The restriction to the integral chains of index
$`0` of a linear form composed with the total Morse boundary vanishes, since the Morse boundary of a
critical point of index $`0` is zero. -/
@[simp]
theorem signedMorseCochainRestriction_zero_comp_signedMorseBoundary
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R) :
    signedMorseCochainRestriction f R 0 (φ ∘ₗ hX.signedMorseBoundary 𝔬 hf R) = 0 :=
  Finsupp.lhom_ext fun p k ↦ by
    rw [signedMorseCochainRestriction_single, LinearMap.comp_apply,
      signedMorseBoundary_single_eq_zero_of_morseIndex_eq_zero hf p.property, map_zero, smul_zero,
      LinearMap.zero_apply]

/-- *Cocycles extend to forms vanishing on boundaries.* The extension of an integral cochain
{lean}`a` of index {lean}`i` vanishes on boundaries exactly when $`a \circ \partial` vanishes on the
integral chains of index $`i + 1`. -/
theorem signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff {i : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainExtension f R i a ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0 ↔
      a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ i = 0 := by
  rw [← signedMorseCochainExtension_comp_signedMorseBoundaryAt]
  exact ⟨fun h0 ↦ by rw [← signedMorseCochainRestriction_signedMorseCochainExtension (i + 1)
    (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ i), h0, map_zero], fun h0 ↦ by rw [h0, map_zero]⟩

/-- *Forms of top degree kill boundaries.* On a manifold of dimension at most {lean}`n`, a linear
form on the Morse chains vanishing at the critical points of index other than {lean}`n` vanishes on
boundaries, since there is no critical point of index $`n + 1`. -/
theorem comp_signedMorseBoundary_eq_zero_of_finrank_le {n : ℕ} (hn : finrank ℝ E ≤ n)
    {φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R}
    (hφ : ∀ p : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p ≠ n →
      φ (Finsupp.single p 1) = 0) :
    φ ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0 := by
  rw [← signedMorseCochainExtension_signedMorseCochainRestriction n hφ,
    signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff]
  have : IsEmpty {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1} :=
    ⟨fun p ↦ by
      have := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := p.val.val)
      have := p.property
      omega⟩
  exact LinearMap.ext fun c ↦ by rw [Subsingleton.elim c 0, map_zero, LinearMap.zero_apply]

/-- *Restrictions of forms composed with the boundary are coboundaries.* The restriction to the
integral chains of index {lean}`n` of a linear form composed with the total Morse boundary is the
coboundary of a cochain of degree $`n - 1`; for $`n = 0` it vanishes. -/
theorem IsMorseSmale.signedMorseCochainRestriction_comp_signedMorseBoundary_mem_range
    (h : hX.IsMorseSmale) (n : ℕ)
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R) :
    signedMorseCochainRestriction f R n (φ ∘ₗ hX.signedMorseBoundary 𝔬 hf R) ∈
      LinearMap.range ((h.signedMorseCochainComplex 𝔬 hf R).d (n - 1) n).hom := by
  rcases n with _ | n
  · rw [signedMorseCochainRestriction_zero_comp_signedMorseBoundary]
    exact Submodule.zero_mem _
  · exact ⟨signedMorseCochainRestriction f R n φ,
      (h.signedMorseCochainComplex_d_apply n _).trans
        (signedMorseCochainRestriction_comp_signedMorseBoundaryAt n φ)⟩

end IsAdaptedPseudoGradient

/-! ### Cochains as linear forms, and sign reversals -/

section SignReversal

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

variable {R : Type v} [CommRing R] (S : Set (criticalPoints 𝓘(ℝ, E) f)) [DecidablePred (· ∈ S)]

/-- *Extension and sign reversal.* Extending to all Morse chains an integral cochain of index
{lean}`i` composed with the sign reversal on the points of {lean}`S` of index {lean}`i` gives the
extension of the cochain composed with the sign reversal on {lean}`S`. -/
theorem signedMorseCochainExtension_comp_signReversal (i : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainExtension f R i (a ∘ₗ (Finsupp.signReversal ℤ
        {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} |
          ↑p ∈ S}).toLinearMap) =
      signedMorseCochainExtension f R i a ∘ₗ (Finsupp.signReversal R S).toLinearMap := by
  refine Finsupp.lhom_ext fun q r ↦ ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.signReversal_single]
  by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f q = i
  · rw [signedMorseCochainExtension_single_of_eq _ _ hq,
      signedMorseCochainExtension_single_of_eq _ _ hq, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,
      Finsupp.signReversal_single]
    by_cases hS : q ∈ S <;> simp [hS]
  · rw [signedMorseCochainExtension_single_of_ne _ _ hq,
      signedMorseCochainExtension_single_of_ne _ _ hq]

/-- *Restriction and sign reversal.* Restricting to the chains of index {lean}`n` a linear form
composed with the sign reversal on {lean}`S` gives the restriction of the form composed with the
sign reversal on the points of {lean}`S` of index {lean}`n`. -/
theorem signedMorseCochainRestriction_comp_signReversal (n : ℕ)
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R) :
    signedMorseCochainRestriction f R n (φ ∘ₗ (Finsupp.signReversal R S).toLinearMap) =
      signedMorseCochainRestriction f R n φ ∘ₗ (Finsupp.signReversal ℤ
        {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
          ↑p ∈ S}).toLinearMap :=
  Finsupp.lhom_ext fun p k ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.signReversal_single,
      signedMorseCochainRestriction_single, signedMorseCochainRestriction_single,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.signReversal_single]
    by_cases hS : ↑p ∈ S <;> simp [hS]

end SignReversal

namespace IsAdaptedPseudoGradient

/-! ### Changing the orientation data -/

namespace IsMorseSmale

section OrientationChange

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {𝔬 𝔬' : MorseOrientation f X}
  {hf : IsMorse 𝓘(ℝ, E) f} {R : Type v} [Ring R]

variable (𝔬 𝔬' hf R) in
/-- *The integral Morse cochain complex does not depend on the orientation data.* For a Morse–Smale
pseudo-gradient and two choices {lean}`𝔬` and {lean}`𝔬'` of orientation data, the Morse cochain
complexes $`\operatorname{Hom}_{\mathbb{Z}}(CM_*(f; \mathbb{Z}), R)` are isomorphic. In each degree
the isomorphism composes a cochain with the sign reversal of the integral chains on the reversal set
of {lean}`𝔬` and {lean}`𝔬'` ({forward}`signedMorseCochainComplexOrientationIso_hom_f_apply`), the
transpose of the orientation-change isomorphism
{name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIso` of chain complexes.
-/
noncomputable def signedMorseCochainComplexOrientationIso [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')] :
    h.signedMorseCochainComplex 𝔬 hf R ≅ h.signedMorseCochainComplex 𝔬' hf R :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (LinearEquiv.ofInvolutive (LinearMap.lcomp R R (Finsupp.signReversal ℤ
      {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
        ↑p ∈ 𝔬.reversalSet 𝔬'}).toLinearMap) fun a ↦ LinearMap.ext fun c ↦ by
          simp).toModuleIso) <| by
    rintro n _ rfl
    rw [signedMorseCochainComplex_d, signedMorseCochainComplex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun (a : ({p : criticalPoints 𝓘(ℝ, E) f //
      manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) ↦ ?_)
    -- The terms of the cochain complexes are the modules of additive maps on the integral chains
    -- only by definition (`signedMorseCochainComplex_X`), so the goal is stated on those maps.
    change (a ∘ₗ (Finsupp.signReversal ℤ _).toLinearMap) ∘ₗ hX.signedMorseBoundaryAt 𝔬' hf ℤ n =
      (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ n) ∘ₗ (Finsupp.signReversal ℤ _).toLinearMap
    rw [signedMorseBoundaryAt_eq_signReversal_comp 𝔬 𝔬' hf ℤ n]
    refine LinearMap.ext fun c ↦ ?_
    simp

variable [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')]

/-- The orientation-change isomorphism composes a cochain with the sign reversal of the integral
chains on the reversal set. -/
@[simp]
theorem signedMorseCochainComplexOrientationIso_hom_f_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    (h.signedMorseCochainComplexOrientationIso 𝔬 𝔬' hf R).hom.f n a =
      a ∘ₗ (Finsupp.signReversal ℤ
        {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
          ↑p ∈ 𝔬.reversalSet 𝔬'}).toLinearMap :=
  (rfl)

/-- The inverse of the orientation-change isomorphism also composes a cochain with the sign
reversal of the integral chains on the reversal set. -/
@[simp]
theorem signedMorseCochainComplexOrientationIso_inv_f_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    (h.signedMorseCochainComplexOrientationIso 𝔬 𝔬' hf R).inv.f n a =
      a ∘ₗ (Finsupp.signReversal ℤ
        {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
          ↑p ∈ 𝔬.reversalSet 𝔬'}).toLinearMap :=
  (rfl)

/-- *The orientation-change isomorphism from orientation data to themselves is the identity.* -/
@[simp]
theorem signedMorseCochainComplexOrientationIso_self [DecidablePred (· ∈ 𝔬.reversalSet 𝔬)] :
    h.signedMorseCochainComplexOrientationIso 𝔬 𝔬 hf R = Iso.refl _ := by
  ext n : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun (a : ({p : criticalPoints 𝓘(ℝ, E) f //
    manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) ↦ LinearMap.ext fun c ↦ ?_)
  -- The component in degree `n` composes a cochain with the sign reversal of the integral chains
  -- on the empty reversal set.
  exact congrArg a (DFunLike.congr_fun (Finsupp.signReversal_eq_refl (R := ℤ) (A := ℤ)
    (S := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬.reversalSet 𝔬}) fun p hp ↦ by simp at hp) c)

/-- *The orientation-change isomorphisms compose.* For three choices {lean}`𝔬`, {lean}`𝔬'` and
{lean}`𝔬''` of orientation data, the isomorphism of Morse cochain complexes from {lean}`𝔬` to
{lean}`𝔬'` followed by that from {lean}`𝔬'` to {lean}`𝔬''` is the isomorphism from {lean}`𝔬` to
{lean}`𝔬''`. -/
theorem signedMorseCochainComplexOrientationIso_trans {𝔬'' : MorseOrientation f X}
    [DecidablePred (· ∈ 𝔬'.reversalSet 𝔬'')] [DecidablePred (· ∈ 𝔬.reversalSet 𝔬'')] :
    h.signedMorseCochainComplexOrientationIso 𝔬 𝔬' hf R ≪≫
        h.signedMorseCochainComplexOrientationIso 𝔬' 𝔬'' hf R =
      h.signedMorseCochainComplexOrientationIso 𝔬 𝔬'' hf R := by
  ext n : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun (a : ({p : criticalPoints 𝓘(ℝ, E) f //
    manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) ↦ LinearMap.ext fun c ↦ ?_)
  -- The composite composes a cochain with the sign reversals of the integral chains on the
  -- reversal sets of `𝔬'` and `𝔬''` and of `𝔬` and `𝔬'`, which compose by symmetric difference.
  have h := Finsupp.signReversal_trans_signReversal (R := ℤ) (A := ℤ)
    (S := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬'.reversalSet 𝔬''})
    (T := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬.reversalSet 𝔬'})
    (U := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬.reversalSet 𝔬''})
    fun _ ↦ by rw [xor_comm]; exact MorseOrientation.mem_reversalSet_iff_xor hX hf
  exact congrArg a (DFunLike.congr_fun h c)

/-- *The orientation-change isomorphisms are inverse to each other.* -/
theorem signedMorseCochainComplexOrientationIso_symm [DecidablePred (· ∈ 𝔬'.reversalSet 𝔬)] :
    (h.signedMorseCochainComplexOrientationIso 𝔬 𝔬' hf R).symm =
      h.signedMorseCochainComplexOrientationIso 𝔬' 𝔬 hf R := by
  ext n : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun (a : ({p : criticalPoints 𝓘(ℝ, E) f //
    manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) ↦ LinearMap.ext fun c ↦ ?_)
  -- Both components compose a cochain with the sign reversal of the integral chains on the same
  -- reversal set.
  exact congrArg a (DFunLike.congr_fun (Finsupp.signReversal_congr (R := ℤ) (A := ℤ)
    (S := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬.reversalSet 𝔬'})
    (T := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬'.reversalSet 𝔬})
    fun _ ↦ by rw [MorseOrientation.reversalSet_comm hX hf]) c)

end OrientationChange

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
