/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Cochain
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex
import scripts.DocRoles

set_option doc.verso true

/-!
# Morse cochains with values in a constant local system

Let $`f` be a Morse function on a compact boundaryless manifold $`M`, $`X` an adapted
pseudo-gradient satisfying the Morse–Smale condition, and $`\mathfrak{o}` orientations of the
unstable manifolds. Two Morse cochain complexes with coefficients in a ring $`R` are defined from
these data:

* the Morse cochain complex with values in a local system $`L`
  ({name}`TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainComplex`), a cochain complex indexed by
  $`\mathbb{Z}` whose term in degree $`k` is the families $`a` with $`a p \in L(p)` supported on the
  critical points of Morse index $`k`, with the coboundary built from the signed transports along
  the reversed trajectories; it is the complex of the Poincaré duality with local coefficients
  {name (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseCochainCohomologyEquivNegTensorSignHomology)}`IsMorseSmale.twistedMorseCochainCohomologyEquivNegTensorSignHomology`;
* the integral Morse cochain complex
  ({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex`), a cochain
  complex indexed by $`\mathbb{N}` whose term in degree $`n` is
  $`\operatorname{Hom}_{\mathbb{Z}}(CM_n(f; \mathbb{Z}), R)`, with coboundary
  $`\delta a = a \circ \partial`.

This file identifies the first, for the constant local system with fibre $`R`, with the second
extended along $`\mathbb{N} \to \mathbb{Z}` ({name}`ComplexShape.embeddingUpNat`). It is the cochain
counterpart of
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Constant.Basic`, which
does the same for the Morse chains, and it ties the local-coefficient cochains to the integral ones
on which the constant-coefficient results, such as the Morse cup product, are built.

* *The cochains.* In degree $`n`, an integral cochain $`a`, an additive map on the integral chains
  of index $`n`, corresponds to the family of its values $`a(p)` on the critical points $`p` of
  index $`n`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseCochainComplexConstantXEquiv)}`IsMorseSmale.twistedMorseCochainComplexConstantXEquiv`):
  an additive map on a free abelian group is determined by its values on the basis, and these can be
  arbitrary.
* *The coboundary.* With constant coefficients the coboundary with values in $`R` is
  $`a \mapsto a \circ \partial` for the integral boundary
  ({name (full := TauCeti.IsAdaptedPseudoGradient.twistedMorseCoboundary_constant)}`twistedMorseCoboundary_constant`),
  so the families of values intertwine the two coboundaries.
* *The complexes.* The Morse cochain complex with values in the constant system $`R` is the integral
  Morse cochain complex extended along $`\mathbb{N} \to \mathbb{Z}`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseCochainComplexConstantIso)}`IsMorseSmale.twistedMorseCochainComplexConstantIso`);
  in negative degrees both vanish.
* *Cohomology.* Its cohomology in degree $`n` is the integral Morse cohomology of degree $`n` with
  coefficients in $`R`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseCochainComplexConstantCohomologyIso)}`IsMorseSmale.twistedMorseCochainComplexConstantCohomologyIso`).

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseCochainComplexConstantXEquiv)}`twistedMorseCochainComplexConstantXEquiv`:
  the cochains of degree $`n` with values in the constant system $`R` are the additive maps from the
  integral chains of index $`n` to $`R`, with the value lemmas
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseCochainComplexXEquiv_twistedMorseCochainComplexConstantXEquiv_apply)}`twistedMorseCochainComplexXEquiv_twistedMorseCochainComplexConstantXEquiv_apply`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseCochainComplexConstantXEquiv_symm_apply_single)}`twistedMorseCochainComplexConstantXEquiv_symm_apply_single`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseCochainComplexConstantIso)}`twistedMorseCochainComplexConstantIso`:
  the Morse cochain complex with constant coefficients is the extension of the integral Morse
  cochain complex along $`\mathbb{N} \to \mathbb{Z}`, with components described by
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseCochainComplexConstantIso_hom_f)}`twistedMorseCochainComplexConstantIso_hom_f`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseCochainComplexConstantIso_inv_f)}`twistedMorseCochainComplexConstantIso_inv_f`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseCochainComplexConstantCohomologyIso)}`twistedMorseCochainComplexConstantCohomologyIso`:
  its cohomology.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (Morse cohomology as the homology of the dual complex).
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, §3.H (cohomology with local
  coefficients, which for a constant system is ordinary cohomology).
-/

public section

open CategoryTheory Limits Set
open scoped ContDiff Manifold

universe u v

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {𝔬 : MorseOrientation f X}
  {hf : IsMorse 𝓘(ℝ, E) f} {R : Type u} [Ring R]

/-! ### The cochains -/

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The family of values of an integral cochain $`a` of index {lean}`n`: its value at a critical
point $`p` of index {lean}`n` is $`a(p)`, and it vanishes at the other critical points. -/
private noncomputable def cochainValues (n : ℕ) :
    (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) →ₗ[R]
      (criticalPoints 𝓘(ℝ, E) f → R) :=
  Function.ExtendByZero.linearMap R R Subtype.val ∘ₗ (Finsupp.llift R ℤ R _).symm.toLinearMap

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem cochainValues_apply_val {n : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) :
    cochainValues n a p = a (Finsupp.single p 1) := by
  rw [cochainValues, LinearMap.comp_apply, Function.ExtendByZero.linearMap_apply,
    Subtype.val_injective.extend_apply, LinearEquiv.coe_toLinearMap, Finsupp.llift_symm_apply]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem cochainValues_apply_of_ne {n : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R)
    {p : criticalPoints 𝓘(ℝ, E) f} (hp : manifoldMorseIndex 𝓘(ℝ, E) f p ≠ n) :
    cochainValues n a p = 0 := by
  rw [cochainValues, LinearMap.comp_apply, Function.ExtendByZero.linearMap_apply,
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hp (hq ▸ q.property), Pi.zero_apply]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The family of values of an integral cochain of index {lean}`n`, read as a cochain with values in
the constant system {lean}`R` (whose fibre at each point is {lean}`R`), lies in degree {lean}`n` of
the Morse-index grading. -/
private theorem cochainValues_mem {n : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    (cochainValues n a : (p : criticalPoints 𝓘(ℝ, E) f) →
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)).obj
          (FundamentalGroupoid.mk (p : M))) ∈
      twistedMorseCochainGrading f
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) n :=
  mem_twistedMorseCochainGrading_iff.2 fun _ hp ↦
    cochainValues_apply_of_ne a fun h ↦ hp (by rw [h])

/-- *The integral coboundary on values.* The value at a critical point {lean}`p` of the integral
coboundary $`a \circ \partial` of an integral cochain {lean}`a` of index {lean}`n` is the sum over
the critical points $`q` of the coefficient of $`q` in the boundary of {lean}`p` times the value of
{lean}`a` at $`q`. -/
private theorem finsum_signedMorseBoundaryCoeff_smul_cochainValues (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R)
    (p : criticalPoints 𝓘(ℝ, E) f) :
    ∑ᶠ q, hX.signedMorseBoundaryCoeff 𝔬 p q • cochainValues n a q =
      cochainValues (n + 1) (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ n) p := by
  have := hf.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  rw [finsum_eq_sum_of_fintype]
  by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1
  · -- Only the critical points `q` of index `n` contribute, and there the sum is the value of `a`
    -- on the boundary of `p`, expanded in the basis of the chains of index `n`.
    rw [cochainValues_apply_val (p := ⟨p, hp⟩), LinearMap.comp_apply,
      apply_signedMorseBoundaryAt_single, finsum_eq_sum_of_fintype,
      ← Fintype.sum_subtype_add_sum_subtype fun q : criticalPoints 𝓘(ℝ, E) f ↦
        manifoldMorseIndex 𝓘(ℝ, E) f q = n,
      Finset.sum_eq_zero fun (q : {q : criticalPoints 𝓘(ℝ, E) f //
        ¬manifoldMorseIndex 𝓘(ℝ, E) f q = n}) _ ↦ by
          rw [cochainValues_apply_of_ne a q.property, smul_zero],
      add_zero]
    exact Fintype.sum_congr _ _ fun q ↦ by rw [cochainValues_apply_val, zsmul_eq_mul']
  · rw [cochainValues_apply_of_ne _ hp]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f q = n
    · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (by omega), zero_smul]
    · rw [cochainValues_apply_of_ne a hq, smul_zero]

/-- *The coboundary of the values of an integral cochain.* With constant coefficients, the
coboundary of the values of an integral cochain {lean}`a` of index {lean}`n` is the family of values
of {lean}`a` precomposed with {name}`signedMorseBoundaryAt`. For Morse–Smale data this is the
coboundary $`a \circ \partial`. -/
private theorem twistedMorseCoboundary_cochainValues (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    hX.twistedMorseCoboundary 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (cochainValues n a) =
      cochainValues (n + 1) (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ n) :=
  -- The fibres of the constant system are `R` only up to unfolding `constantFunctor`, so the
  -- `R`-valued identity on the families of values is applied by `Eq.trans`.
  funext fun p ↦
    (twistedMorseCoboundary_constant (hX := hX) (𝔬 := 𝔬) hf (ModuleCat.of R R) _ p).trans
      (finsum_signedMorseBoundaryCoeff_smul_cochainValues n a p)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The integral cochain of index {lean}`n` with given values: the additive map on the integral
chains of index {lean}`n` taking the value $`v(p)` on each critical point $`p` of index {lean}`n`.
-/
private noncomputable def ofCochainValues (n : ℕ) :
    (criticalPoints 𝓘(ℝ, E) f → R) →ₗ[R]
      (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :=
  (Finsupp.llift R ℤ R _).toLinearMap ∘ₗ LinearMap.funLeft R R Subtype.val

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem ofCochainValues_apply_single {n : ℕ} (v : criticalPoints 𝓘(ℝ, E) f → R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) :
    ofCochainValues n v (Finsupp.single p 1) = v p := by
  simp [ofCochainValues]

include h in
variable (𝔬 hf) in
/-- *The cochains of degree {lean}`n` with constant coefficients.* The term of degree {lean}`n` of
the Morse cochain complex with values in the constant local system with fibre {lean}`R` is the
module $`\operatorname{Hom}_{\mathbb{Z}}(CM_n(f; \mathbb{Z}), R)` of additive maps on the integral
Morse chains of index {lean}`n`, the term of degree {lean}`n` of the integral Morse cochain complex:
an additive map $`a` is sent to the family of its values $`a(p)` on the critical points $`p` of
index {lean}`n`. -/
noncomputable def twistedMorseCochainComplexConstantXEquiv (n : ℕ) :
    (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) ≃ₗ[R]
      (hX.twistedMorseCochainComplex 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero hf
          (ModuleCat.of R R))).X n :=
  { toLinearMap := (twistedMorseCochainComplexXEquiv hf _ n).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict (twistedMorseCochainGrading f
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) n)
        (cochainValues n) cochainValues_mem
    invFun x := ofCochainValues n (twistedMorseCochainComplexXEquiv hf _ n x :
      (q : criticalPoints 𝓘(ℝ, E) f) →
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)).obj
          (FundamentalGroupoid.mk (q : M)))
    left_inv a := Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring <| by
      simp only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        LinearMap.comp_apply, Finsupp.lsingle_apply]
      exact (ofCochainValues_apply_single _ p).trans (cochainValues_apply_val a p)
    right_inv x := (twistedMorseCochainComplexXEquiv hf _ n).injective <| Subtype.ext <|
      funext fun p ↦ by
        simp only [LinearMap.toFun_eq_coe, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
          Function.comp_apply, LinearEquiv.apply_symm_apply]
        by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f p = n
        · exact (cochainValues_apply_val (R := R) (p := ⟨p, hp⟩) _).trans
            (ofCochainValues_apply_single (R := R) _ ⟨p, hp⟩)
        · refine (cochainValues_apply_of_ne (R := R) _ hp).trans ?_
          refine (mem_twistedMorseCochainGrading_iff.1
            (twistedMorseCochainComplexXEquiv hf _ n x).property p ?_).symm
          exact_mod_cast hp }

/-- Read among all families, the cochain of degree {lean}`n` of an integral cochain {lean}`a` of
index {lean}`n` is the family of values of {lean}`a`. -/
private theorem twistedMorseCochainComplexXEquiv_constantXEquiv (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    (twistedMorseCochainComplexXEquiv hf _ n
        (h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n a) :
      (p : criticalPoints 𝓘(ℝ, E) f) →
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)).obj
          (FundamentalGroupoid.mk (p : M))) =
      cochainValues n a := by
  simp only [twistedMorseCochainComplexConstantXEquiv, LinearEquiv.coe_mk, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, Function.comp_apply, LinearEquiv.apply_symm_apply]
  exact LinearMap.codRestrict_apply _ _ a

/-- At a critical point {lean}`p` of index {lean}`n`, the cochain of degree {lean}`n` with constant
coefficients of an integral cochain {lean}`a` of index {lean}`n` takes the value $`a(p)`. -/
theorem twistedMorseCochainComplexXEquiv_twistedMorseCochainComplexConstantXEquiv_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) :
    (twistedMorseCochainComplexXEquiv hf _ n
        (h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n a) :
      (p : criticalPoints 𝓘(ℝ, E) f) →
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)).obj
          (FundamentalGroupoid.mk (p : M))) p =
      a (Finsupp.single p 1) := by
  rw [twistedMorseCochainComplexXEquiv_constantXEquiv]
  exact cochainValues_apply_val a p

/-- The integral cochain corresponding to a cochain {lean}`x` of degree {lean}`n` with constant
coefficients takes on each critical point {lean}`p` of index {lean}`n` the value of {lean}`x` at
{lean}`p`. -/
@[simp]
theorem twistedMorseCochainComplexConstantXEquiv_symm_apply_single (n : ℕ)
    (x : (hX.twistedMorseCochainComplex 𝔬
      ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
      (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero hf
        (ModuleCat.of R R))).X n)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) :
    (h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n).symm x (Finsupp.single p 1) =
      (twistedMorseCochainComplexXEquiv hf _ n x :
        (p : criticalPoints 𝓘(ℝ, E) f) →
          ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)).obj
            (FundamentalGroupoid.mk (p : M))) p :=
  ofCochainValues_apply_single (R := R) _ p

/-! ### The complex and its cohomology -/

variable (𝔬 hf R) in
/-- The integral Morse cochain complex is the restriction along $`\mathbb{N} \to \mathbb{Z}` of the
Morse cochain complex with values in the constant local system {lean}`R`. -/
private noncomputable def restrictionIso :
    h.signedMorseCochainComplex 𝔬 hf R ≅
      (hX.twistedMorseCochainComplex 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero hf
          (ModuleCat.of R R))).restriction ComplexShape.embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n).toModuleIso) <| by
    rintro n _ rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ (twistedMorseCochainComplexXEquiv hf _
      ((n + 1 : ℕ) : ℤ)).injective (Subtype.ext ?_))
    -- Both sides are the cochain of the integral coboundary `a ∘ ∂`; the differential of the
    -- restriction is that of the Morse cochain complex from degree `n` to degree `n + 1`.
    have key (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ]
        R) :
        (twistedMorseCochainComplexXEquiv hf _ ((n + 1 : ℕ) : ℤ)
          (((hX.twistedMorseCochainComplex 𝔬
            ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
            (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero hf
              (ModuleCat.of R R))).d (n : ℤ) ((n + 1 : ℕ) : ℤ)).hom
            (h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n a)) :
          (p : criticalPoints 𝓘(ℝ, E) f) →
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)).obj
          (FundamentalGroupoid.mk (p : M))) =
        twistedMorseCochainComplexXEquiv hf _ ((n + 1 : ℕ) : ℤ)
          (h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf (n + 1)
            (((h.signedMorseCochainComplex 𝔬 hf R).d n (n + 1)).hom a)) := by
      rw [twistedMorseCochainComplexXEquiv_d_of_add_one_eq hf _ (by push_cast; ring),
        h.twistedMorseCochainComplexXEquiv_constantXEquiv n a,
        twistedMorseCoboundary_cochainValues n a, signedMorseCochainComplex_d_apply]
      exact (h.twistedMorseCochainComplexXEquiv_constantXEquiv (n + 1) _).symm
    -- The goal is `key a` by definition: the components of `isoOfComponents` are the
    -- `LinearEquiv.toModuleIso` of `twistedMorseCochainComplexConstantXEquiv`, and the
    -- differential `(K.restriction e).d n (n + 1)` of the restriction is
    -- `K.d (e.f n) (e.f (n + 1))`, where `ComplexShape.embeddingUpNat.f k = k`.
    exact key a

variable (𝔬 hf R) in
/-- *The Morse cochain complex with constant coefficients is the integral Morse cochain complex.*
Under the Morse–Smale condition, the Morse cochain complex with values in the constant local system
with fibre {lean}`R`, indexed by $`\mathbb{Z}`, is isomorphic to the integral Morse cochain complex
$`\operatorname{Hom}_{\mathbb{Z}}(CM_*(f; \mathbb{Z}), R)`, indexed by $`\mathbb{N}`, extended along
$`\mathbb{N} \to \mathbb{Z}`. In degree $`n` it sends the cochain of an integral cochain $`a` of
index $`n` to $`a` ({forward}`twistedMorseCochainComplexConstantIso_hom_f`). -/
noncomputable def twistedMorseCochainComplexConstantIso :
    hX.twistedMorseCochainComplex 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero hf
          (ModuleCat.of R R)) ≅
      (h.signedMorseCochainComplex 𝔬 hf R).extend ComplexShape.embeddingUpNat :=
  -- The cochains vanish in negative degrees, so the complex is its stupid truncation along
  -- `ℕ → ℤ`, the extension of its restriction, which is the integral Morse cochain complex.
  have : (hX.twistedMorseCochainComplex 𝔬
      ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
      (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero hf
        (ModuleCat.of R R))).IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ 0).2 fun _ hi ↦
      isZero_twistedMorseCochainComplex_X_of_neg hf _ hi
  ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso (restrictionIso h 𝔬 hf R) ≪≫
    asIso (HomologicalComplex.ιStupidTrunc _ ComplexShape.embeddingUpNat)).symm

/-- In degree {lean}`n`, the inverse of {name}`twistedMorseCochainComplexConstantIso` sends an
integral cochain {lean}`a` of index {lean}`n`, in the term of degree {lean}`n` of the extended
integral Morse cochain complex, to its cochain with constant coefficients
({name}`twistedMorseCochainComplexConstantXEquiv`). -/
@[simp]
theorem twistedMorseCochainComplexConstantIso_inv_f (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    ((h.twistedMorseCochainComplexConstantIso 𝔬 hf R).inv.f (n : ℤ)).hom
        ((((h.signedMorseCochainComplex 𝔬 hf R).extendXIso ComplexShape.embeddingUpNat
          (i' := (n : ℤ)) (i := n) rfl).inv).hom a) =
      h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n a := by
  -- The inverse is the extension of `restrictionIso` followed by the inclusion of the stupid
  -- truncation, which in degree `n` are the equivalence of cochains and identities.
  have key : ((h.signedMorseCochainComplex 𝔬 hf R).extendXIso ComplexShape.embeddingUpNat
      (i' := (n : ℤ)) (i := n) rfl).inv ≫ (h.twistedMorseCochainComplexConstantIso 𝔬 hf R).inv.f n =
      (h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n).toModuleIso.hom := by
    simp only [twistedMorseCochainComplexConstantIso, ComplexShape.Embedding.extendFunctor_obj,
      restrictionIso, Iso.trans_symm, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom,
      ComplexShape.Embedding.extendFunctor_map, asIso_hom, HomologicalComplex.comp_f,
      HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl,
      HomologicalComplex.restriction_X, ComplexShape.embeddingUpNat_f,
      HomologicalComplex.ιStupidTrunc_f,
      HomologicalComplex.ιStupidTruncf'_eq _ ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ))
        rfl,
      HomologicalComplex.restrictionXIso, eqToIso_refl, Iso.refl_hom, Category.comp_id,
      Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, ModuleCat.of_coe]
    -- What remains is the degree-`n` component of `restrictionIso`. `simp` cannot rewrite it with
    -- `isoOfComponents_hom_f`, since its source and target match the `ModuleCat.of` objects of
    -- `toModuleIso` only by unfolding, but the lemma applies directly.
    exact HomologicalComplex.Hom.isoOfComponents_hom_f _ _ n
  exact congrArg (fun φ ↦ φ.hom a) key

/-- In degree {lean}`n`, the isomorphism {name}`twistedMorseCochainComplexConstantIso` sends the
cochain of an integral cochain {lean}`a` of index {lean}`n`
({name}`twistedMorseCochainComplexConstantXEquiv`) to {lean}`a`, in the term of degree {lean}`n` of
the extended integral Morse cochain complex. -/
@[simp]
theorem twistedMorseCochainComplexConstantIso_hom_f (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    ((h.twistedMorseCochainComplexConstantIso 𝔬 hf R).hom.f (n : ℤ)).hom
        (h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n a) =
      (((h.signedMorseCochainComplex 𝔬 hf R).extendXIso ComplexShape.embeddingUpNat
        (i := n) rfl).inv).hom a := by
  rw [← h.twistedMorseCochainComplexConstantIso_inv_f n a, ← ModuleCat.comp_apply,
    ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f, ModuleCat.id_apply]

variable (𝔬 hf R) in
/-- *Morse cohomology with constant coefficients.* Under the Morse–Smale condition, the cohomology
in degree {lean}`n` of the Morse cochain complex with values in the constant local system with fibre
{lean}`R` is the integral Morse cohomology of degree {lean}`n` with coefficients in {lean}`R`, the
cohomology of $`\operatorname{Hom}_{\mathbb{Z}}(CM_*(f; \mathbb{Z}), R)`. -/
noncomputable def twistedMorseCochainComplexConstantCohomologyIso (n : ℕ) :
    (hX.twistedMorseCochainComplex 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero hf
          (ModuleCat.of R R))).homology (n : ℤ) ≅
      (h.signedMorseCochainComplex 𝔬 hf R).homology n :=
  HomologicalComplex.homologyMapIso (h.twistedMorseCochainComplexConstantIso 𝔬 hf R) (n : ℤ) ≪≫
    (h.signedMorseCochainComplex 𝔬 hf R).extendHomologyIso ComplexShape.embeddingUpNat rfl

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
