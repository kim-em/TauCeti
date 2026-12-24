/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.HomologySequence
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex
import TauCeti.Algebra.Homology.Linear
import TauCeti.Algebra.Homology.ModuleCat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of coefficients and the Bockstein map in Morse cohomology

Let $`f` be a Morse function on a compact boundaryless manifold, $`X` a Morse–Smale adapted
pseudo-gradient and $`\mathfrak{o}` orientations of its unstable manifolds, with Morse cochain
complexes $`C^*_M(f; R) = \operatorname{Hom}_{\mathbb{Z}}(CM_*(f; \mathbb{Z}), R)`
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex`) for every ring
$`R`.

*Change of coefficients.* A ring homomorphism $`\varphi` from $`R` to $`S` acts on cochains by
postcomposition, $`a \mapsto \varphi \circ a`. This map is $`\varphi`-semilinear, so it is a cochain
map from $`C^*_M(f; R)` to the restriction of scalars of $`C^*_M(f; S)` along $`\varphi`
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexCoeffMap`).
Restriction of scalars is exact, so it commutes with cohomology, and the cochain map induces the
*change of coefficients* $`H^n_M(f; R) \to H^n_M(f; S)` on Morse cohomology, a $`\varphi`-semilinear
map ({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap`). For a
cocycle $`a`, the cochain $`\varphi \circ a` is again a cocycle
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_iCycles_eq_toIntLinearMap_comp_iCycles`),
and the change of coefficients sends the class of $`a` to the class of $`\varphi \circ a`
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_homologyπ`).
The change of coefficients is functorial: it is the identity along the identity ring homomorphism,
and along a composite $`\psi \circ \varphi` it is the change along $`\varphi` followed by the change
along $`\psi`
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_id` and
{forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_comp`, with the
cochain-level
{forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexCoeffMap_id_f_apply`
and
{forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexCoeffMap_comp_f_apply`).

*The Bockstein map.* For $`n \ne 0`, the coefficient sequence
$`0 \to \mathbb{Z} --n-\to \mathbb{Z} \to \mathbb{Z}/n \to 0` stays exact after applying
$`\operatorname{Hom}_{\mathbb{Z}}(CM_k(f; \mathbb{Z}), -)`, because the integral Morse chains are
free. So

$`0 \to C^*_M(f; \mathbb{Z}) \xrightarrow{n} C^*_M(f; \mathbb{Z}) \xrightarrow{\rho} C^*_M(f; \mathbb{Z}/n) \to 0`

is a short exact sequence of cochain complexes of abelian groups
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.shortExact_signedMorseBocksteinShortComplex`),
where $`\rho` is the reduction modulo $`n`. Its connecting map is the *Bockstein map*
$`\beta \colon H^i_M(f; \mathbb{Z}/n) \to H^{i+1}_M(f; \mathbb{Z})`
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBockstein`). It sends the class
of a cocycle {forward_lean}`ā` to the class of $`\frac{1}{n} \delta a` for an integral lift $`a` of
{forward_lean}`ā`
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBockstein_homologyπ`). The long
exact cohomology sequence of the coefficient sequence reads

$`H^i_M(f; \mathbb{Z}) \xrightarrow{n} H^i_M(f; \mathbb{Z}) \xrightarrow{\rho} H^i_M(f; \mathbb{Z}/n) \xrightarrow{\beta} H^{i+1}_M(f; \mathbb{Z}) \xrightarrow{n} H^{i+1}_M(f; \mathbb{Z})`

({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_eq_zero_iff`,
{forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBockstein_eq_zero_iff` and
{forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_signedMorseBockstein_eq_iff`): the
integral classes which reduce to zero are the multiples of $`n`, the classes modulo $`n` which are
reductions of integral classes are those with vanishing Bockstein, and the Bocksteins are the
integral classes killed by $`n`. So the Bockstein map measures the $`n`-torsion of integral Morse
cohomology. This is the Morse counterpart of the Bockstein map of singular cohomology,
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.Bockstein")}`TopCat.singularCohomologyBockstein`.

## Main definitions

* {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexCoeffMap`: change
  of coefficients on Morse cochains along a ring homomorphism.
* {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap`: change of
  coefficients on Morse cohomology.
* {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBocksteinShortComplex`: the
  short exact sequence of Morse cochain complexes of
  $`0 \to \mathbb{Z} --n-\to \mathbb{Z} \to \mathbb{Z}/n \to 0`.
* {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBockstein`: the Bockstein map
  $`H^i_M(f; \mathbb{Z}/n) \to H^{i+1}_M(f; \mathbb{Z})`.

## Main results

* {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_iCycles_eq_toIntLinearMap_comp_iCycles`:
  change of coefficients on cocycles.
* {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_homologyπ`:
  change of coefficients on classes of cocycles.
* {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_id` and
  {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_comp`:
  functoriality of the change of coefficients.
* {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBockstein_homologyπ`: the
  Bockstein map on classes of cocycles.
* {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_eq_zero_iff`,
  {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBockstein_eq_zero_iff` and
  {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_signedMorseBockstein_eq_iff`: the
  long exact cohomology sequence of the coefficient sequence.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.E (Bockstein
  homomorphisms).
-/

public section

open CategoryTheory
open scoped ContDiff Manifold

universe u v

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X}
  {hf : IsMorse 𝓘(ℝ, E) f} (hMS : hX.IsMorseSmale)

namespace IsMorseSmale

/-! ### Change of coefficients -/

section ChangeOfCoefficients

variable {R S : Type v} [Ring R] [Ring S] (φ : R →+* S)

variable (𝔬 hf) in
/-- *Change of coefficients on Morse cochains.* A ring homomorphism {lean}`φ : R →+* S` sends a
Morse cochain $`a \colon CM_n(f; \mathbb{Z}) \to R` to $`\varphi \circ a`. These maps commute with
the coboundaries $`\delta a = a \circ \partial`, so they form a cochain map from the Morse cochain
complex with coefficients in {lean}`R` to the restriction of scalars along {lean}`φ` of the Morse
cochain complex with coefficients in {lean}`S`. -/
noncomputable def signedMorseCochainComplexCoeffMap :
    hMS.signedMorseCochainComplex 𝔬 hf R ⟶
      ((ModuleCat.restrictScalars φ).mapHomologicalComplex _).obj
        (hMS.signedMorseCochainComplex 𝔬 hf S) where
  f n := ModuleCat.semilinearMapAddEquiv φ _ _
    ({ toFun a := φ.toAddMonoidHom.toIntLinearMap ∘ₗ a
       map_add' a b := by ext; simp
       map_smul' r a := by ext; simp } :
      (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) →ₛₗ[φ]
        (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] S))
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [Functor.mapHomologicalComplex_obj_d, IsMorseSmale.signedMorseCochainComplex_d,
      IsMorseSmale.signedMorseCochainComplex_d]
    -- Both sides send a cochain `a` to `φ ∘ a ∘ ∂`, by definition of the composites.
    exact ModuleCat.hom_ext (LinearMap.ext fun a ↦ LinearMap.ext fun c ↦ rfl)

/-- The change of coefficients along {lean}`φ` sends a Morse cochain {lean}`a` to
$`\varphi \circ a`. -/
-- `simp` writes the terms of the restriction of scalars of a complex as the restrictions of scalars
-- of its terms, so the target of the morphism applied is named in that form.
@[simp]
theorem signedMorseCochainComplexCoeffMap_f_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    ConcreteCategory.hom
        (Y := (ModuleCat.restrictScalars φ).obj ((hMS.signedMorseCochainComplex 𝔬 hf S).X n))
        ((hMS.signedMorseCochainComplexCoeffMap 𝔬 hf φ).f n) a =
      φ.toAddMonoidHom.toIntLinearMap ∘ₗ a :=
  (rfl)

-- Not `@[simp]`: `signedMorseCochainComplexCoeffMap_f_apply` already rewrites the left-hand side.
/-- The change of coefficients along the identity ring homomorphism fixes every Morse cochain. -/
theorem signedMorseCochainComplexCoeffMap_id_f_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    ConcreteCategory.hom
        (Y := (ModuleCat.restrictScalars (RingHom.id R)).obj
          ((hMS.signedMorseCochainComplex 𝔬 hf R).X n))
        ((hMS.signedMorseCochainComplexCoeffMap 𝔬 hf (RingHom.id R)).f n) a = a :=
  (rfl)

-- Not `@[simp]`: `signedMorseCochainComplexCoeffMap_f_apply` already rewrites both sides.
/-- The change of coefficients along a composite {lean}`ψ.comp φ` of ring homomorphisms is the
change of coefficients along {lean}`φ` followed by the change of coefficients along {lean}`ψ`. -/
theorem signedMorseCochainComplexCoeffMap_comp_f_apply {T : Type v} [Ring T] (ψ : S →+* T)
    (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    ConcreteCategory.hom
        (Y := (ModuleCat.restrictScalars (ψ.comp φ)).obj
          ((hMS.signedMorseCochainComplex 𝔬 hf T).X n))
        ((hMS.signedMorseCochainComplexCoeffMap 𝔬 hf (ψ.comp φ)).f n) a =
      ConcreteCategory.hom
        (Y := (ModuleCat.restrictScalars ψ).obj ((hMS.signedMorseCochainComplex 𝔬 hf T).X n))
        ((hMS.signedMorseCochainComplexCoeffMap 𝔬 hf ψ).f n)
        (ConcreteCategory.hom
          (Y := (ModuleCat.restrictScalars φ).obj ((hMS.signedMorseCochainComplex 𝔬 hf S).X n))
          ((hMS.signedMorseCochainComplexCoeffMap 𝔬 hf φ).f n) a) :=
  (rfl)

variable (𝔬 hf) in
/-- *Change of coefficients on Morse cohomology.* The map $`H^n_M(f; R) \to H^n_M(f; S)` induced by
a ring homomorphism {lean}`φ : R →+* S`, as a morphism of {lean}`R`-modules into the restriction of
scalars of $`H^n_M(f; S)` along {lean}`φ`, that is, as a {lean}`φ`-semilinear map. Restriction of
scalars is exact, so it commutes with cohomology. -/
noncomputable def signedMorseCohomologyCoeffMap (n : ℕ) :
    (hMS.signedMorseCochainComplex 𝔬 hf R).homology n ⟶
      (ModuleCat.restrictScalars φ).obj ((hMS.signedMorseCochainComplex 𝔬 hf S).homology n) :=
  HomologicalComplex.homologyMap (hMS.signedMorseCochainComplexCoeffMap 𝔬 hf φ) n ≫
    ((ModuleCat.restrictScalars φ).mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app _

/-- The change of coefficients is the map induced on cohomology by the cochain map
{name}`signedMorseCochainComplexCoeffMap`, followed by the identification of the cohomology of the
restriction of scalars of $`C^*_M(f; S)` with the restriction of scalars of its cohomology. -/
theorem signedMorseCohomologyCoeffMap_apply {n : ℕ}
    (y : (hMS.signedMorseCochainComplex 𝔬 hf R).homology n) :
    hMS.signedMorseCohomologyCoeffMap 𝔬 hf φ n y =
      ((ModuleCat.restrictScalars φ).mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app _
        (HomologicalComplex.homologyMap (hMS.signedMorseCochainComplexCoeffMap 𝔬 hf φ) n y) :=
  (rfl)

/-- *Change of coefficients on cocycles.* For a cocycle {lean}`z` of the Morse cochain complex with
coefficients in {lean}`R`, the cochain $`\varphi \circ z` is a cocycle with coefficients in
{lean}`S`: its coboundary is $`\varphi \circ z \circ \partial = \varphi \circ \delta z = 0`. -/
theorem exists_iCycles_eq_toIntLinearMap_comp_iCycles {n : ℕ}
    (z : (hMS.signedMorseCochainComplex 𝔬 hf R).cycles n) :
    ∃ z' : (hMS.signedMorseCochainComplex 𝔬 hf S).cycles n,
      (hMS.signedMorseCochainComplex 𝔬 hf S).iCycles n z' =
        φ.toAddMonoidHom.toIntLinearMap ∘ₗ
          (hMS.signedMorseCochainComplex 𝔬 hf R).iCycles n z := by
  have h0 := (hMS.signedMorseCochainComplex_d_apply n _).symm.trans
    ((hMS.signedMorseCochainComplex 𝔬 hf R).moduleCat_d_iCycles_apply n (n + 1) z)
  exact ⟨_, HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ (n + 1) (by simp)
    ((hMS.signedMorseCochainComplex_d_apply n _).trans
      (LinearMap.ext fun c ↦ (congrArg φ (LinearMap.congr_fun h0 c)).trans (map_zero φ)))⟩

/-- *Change of coefficients on classes.* If the cocycle {lean}`z'` with coefficients in {lean}`S` is
the cocycle {lean}`z` with coefficients in {lean}`R` composed with {lean}`φ`, the change of
coefficients sends the class of {lean}`z` to the class of {lean}`z'`. -/
theorem signedMorseCohomologyCoeffMap_homologyπ {n : ℕ}
    (z : (hMS.signedMorseCochainComplex 𝔬 hf R).cycles n)
    (z' : (hMS.signedMorseCochainComplex 𝔬 hf S).cycles n)
    (h : (hMS.signedMorseCochainComplex 𝔬 hf S).iCycles n z' =
      φ.toAddMonoidHom.toIntLinearMap ∘ₗ (hMS.signedMorseCochainComplex 𝔬 hf R).iCycles n z) :
    hMS.signedMorseCohomologyCoeffMap 𝔬 hf φ n
        ((hMS.signedMorseCochainComplex 𝔬 hf R).homologyπ n z) =
      (hMS.signedMorseCochainComplex 𝔬 hf S).homologyπ n z' := by
  -- The change of coefficients of a class is restriction of scalars applied to the class map of
  -- the cochains with coefficients in `S`, at the cocycle `cyclesMap z` transported along the
  -- identification `mapCyclesIso` of the cocycles.
  have key := congrArg (fun g ↦ g z)
    (congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyπ_naturality_assoc
      (hMS.signedMorseCochainComplexCoeffMap 𝔬 hf φ) n
      (((ModuleCat.restrictScalars.{max u v} φ).mapHomologicalComplexCompHomologyFunctorIso _
        n).hom.app (hMS.signedMorseCochainComplex 𝔬 hf S))))
  rw [Functor.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app] at key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at key
  rw [signedMorseCohomologyCoeffMap, ModuleCat.comp_apply]
  refine key.trans (congrArg _ ?_)
  -- The transported cocycle is `z'`, since both have underlying cochain `φ ∘ z`.
  refine (hMS.signedMorseCochainComplex 𝔬 hf S).moduleCat_iCycles_injective n ?_
  have hi := congrArg (fun g ↦ ModuleCat.Hom.hom g
      (HomologicalComplex.cyclesMap (hMS.signedMorseCochainComplexCoeffMap 𝔬 hf φ) n z))
    (Functor.mapCyclesIso_hom_comp_map_iCycles (ModuleCat.restrictScalars.{max u v} φ)
      (ComplexShape.up ℕ) n (hMS.signedMorseCochainComplex 𝔬 hf S))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hi
  refine hi.trans ?_
  rw [h]
  -- The cochain map sends `iCycles z` to `φ ∘ iCycles z`
  -- (`signedMorseCochainComplexCoeffMap_f_apply`).
  exact congrArg (fun g ↦ ModuleCat.Hom.hom g z)
    (HomologicalComplex.cyclesMap_i (hMS.signedMorseCochainComplexCoeffMap 𝔬 hf φ) n)

/-- *Change of coefficients along the identity.* The change of coefficients along the identity
ring homomorphism is the identity of Morse cohomology. -/
theorem signedMorseCohomologyCoeffMap_id {n : ℕ}
    (y : (hMS.signedMorseCochainComplex 𝔬 hf R).homology n) :
    hMS.signedMorseCohomologyCoeffMap 𝔬 hf (RingHom.id R) n y = y := by
  obtain ⟨z, rfl⟩ := (hMS.signedMorseCochainComplex 𝔬 hf R).moduleCat_homologyπ_surjective n y
  exact hMS.signedMorseCohomologyCoeffMap_homologyπ _ z z rfl

/-- *Change of coefficients along a composite.* The change of coefficients along a composite
{lean}`ψ.comp φ` of ring homomorphisms is the change of coefficients along {lean}`φ` followed by the
change of coefficients along {lean}`ψ`. -/
theorem signedMorseCohomologyCoeffMap_comp {T : Type v} [Ring T] (ψ : S →+* T) {n : ℕ}
    (y : (hMS.signedMorseCochainComplex 𝔬 hf R).homology n) :
    hMS.signedMorseCohomologyCoeffMap 𝔬 hf (ψ.comp φ) n y =
      hMS.signedMorseCohomologyCoeffMap 𝔬 hf ψ n
        (hMS.signedMorseCohomologyCoeffMap 𝔬 hf φ n y) := by
  obtain ⟨z, rfl⟩ := (hMS.signedMorseCochainComplex 𝔬 hf R).moduleCat_homologyπ_surjective n y
  -- The cocycles `φ ∘ z` and `(ψ.comp φ) ∘ z`.
  obtain ⟨z₁, hz₁⟩ := hMS.exists_iCycles_eq_toIntLinearMap_comp_iCycles φ z
  obtain ⟨z₂, hz₂⟩ := hMS.exists_iCycles_eq_toIntLinearMap_comp_iCycles (ψ.comp φ) z
  rw [hMS.signedMorseCohomologyCoeffMap_homologyπ φ z z₁ hz₁,
    hMS.signedMorseCohomologyCoeffMap_homologyπ (ψ.comp φ) z z₂ hz₂]
  -- Both cocycles have underlying cochain `ψ ∘ φ ∘ z`.
  exact (hMS.signedMorseCohomologyCoeffMap_homologyπ ψ z₁ z₂
    (hz₂.trans (congrArg (ψ.toAddMonoidHom.toIntLinearMap ∘ₗ ·) hz₁.symm))).symm

end ChangeOfCoefficients

/-! ### The Bockstein map -/

section Bockstein

variable (n : ℕ)

variable (𝔬 hf) in
/-- The sequence
$`C^*_M(f; \mathbb{Z}) \xrightarrow{n} C^*_M(f; \mathbb{Z}) \xrightarrow{\rho} C^*_M(f; \mathbb{Z}/n)`
of Morse cochain complexes of abelian groups, where $`\rho` is the reduction of the coefficients
modulo {lean}`n`, induced by the coefficient sequence
$`0 \to \mathbb{Z} --n-\to \mathbb{Z} \to \mathbb{Z}/n \to 0`. -/
noncomputable abbrev signedMorseBocksteinShortComplex :
    ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk ((n : ℤ) • 𝟙 (hMS.signedMorseCochainComplex 𝔬 hf ℤ))
    (hMS.signedMorseCochainComplexCoeffMap 𝔬 hf (Int.castRingHom (ZMod n))) <| by
      refine HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun
        (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} →₀ ℤ) →ₗ[ℤ] ℤ) ↦
          ?_)
      -- In degree `k` the composite sends a cochain `a` to the reduction `ρ ∘ (n • a)` of `n • a`
      -- by definition of the composite, and this is `n • (ρ ∘ a) = 0`.
      exact (hMS.signedMorseCochainComplexCoeffMap_f_apply _ k ((n : ℤ) • a)).trans
        (LinearMap.ext fun c ↦ by simp :
          (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap ∘ₗ ((n : ℤ) • a) = 0)

/-- The first map of the Bockstein sequence induces multiplication by {lean}`n` on cohomology. -/
private theorem homologyMap_signedMorseBocksteinShortComplex_f_apply {i : ℕ}
    (y : (hMS.signedMorseCochainComplex 𝔬 hf ℤ).homology i) :
    HomologicalComplex.homologyMap (hMS.signedMorseBocksteinShortComplex 𝔬 hf n).f i y =
      n • y := by
  rw [HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id, natCast_zsmul]
  simp

variable [NeZero n]

variable (𝔬 hf) in
/-- *The Bockstein sequence is short exact.* Since the integral Morse chains are free abelian
groups, $`\operatorname{Hom}_{\mathbb{Z}}(CM_k(f; \mathbb{Z}), -)` keeps the coefficient sequence
$`0 \to \mathbb{Z} --n-\to \mathbb{Z} \to \mathbb{Z}/n \to 0` exact, so
$`0 \to C^*_M(f; \mathbb{Z}) \xrightarrow{n} C^*_M(f; \mathbb{Z}) \xrightarrow{\rho} C^*_M(f; \mathbb{Z}/n) \to 0`
is a short exact sequence of cochain complexes. -/
theorem shortExact_signedMorseBocksteinShortComplex :
    (hMS.signedMorseBocksteinShortComplex 𝔬 hf n).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k ↦ ?_
  -- In degree `k` the sequence is `Hom_ℤ(C, ℤ) --n--> Hom_ℤ(C, ℤ) → Hom_ℤ(C, ℤ/n)` for the free
  -- abelian group `C` on the critical points of index `k`; additive maps on `C` are determined by,
  -- and can be prescribed through, their values on the critical points.
  let ρ := (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap
  have hinj (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} →₀ ℤ)
      →ₗ[ℤ] ℤ) (h : (n : ℤ) • a = 0) : a = 0 :=
    LinearMap.ext fun c ↦ by
      simpa [NeZero.ne n] using LinearMap.congr_fun h c
  have hexact (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} →₀ ℤ)
      →ₗ[ℤ] ℤ) (h : ρ ∘ₗ a = 0) : ∃ b, (n : ℤ) • b = a := by
    refine ⟨Finsupp.linearCombination ℤ fun p ↦ a (Finsupp.single p 1) / n,
      Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_⟩
    have hp : (n : ℤ) ∣ a (Finsupp.single p 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (LinearMap.congr_fun h (Finsupp.single p 1))
    simpa using Int.mul_ediv_cancel' hp
  have hsurj (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} →₀ ℤ)
      →ₗ[ℤ] ZMod n) : ∃ b, ρ ∘ₗ b = a :=
    ⟨Finsupp.linearCombination ℤ fun p ↦ ((a (Finsupp.single p 1)).cast : ℤ),
      Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring (by simp [ρ])⟩
  -- By definition, the maps of the sequence in degree `k` are `a ↦ n • a` and `a ↦ ρ ∘ a`, so the
  -- three facts above apply to them directly.
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · -- A cochain reducing to zero modulo `n` is divisible by `n`.
    exact (ShortComplex.moduleCat_exact_iff _).2 fun a ha ↦ hexact a ha
  · -- Multiplication by `n` is injective on integral cochains.
    refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun a ha ↦ ?_)
    exact hinj a ha
  · -- Every cochain modulo `n` lifts to an integral cochain.
    exact (ModuleCat.epi_iff_surjective _).2 fun a ↦ hsurj a

variable (𝔬 hf) in
/-- *The Bockstein map* $`H^i_M(f; \mathbb{Z}/n) \to H^j_M(f; \mathbb{Z})`, for $`i + 1 = j`: the
connecting map of the short exact sequence
$`0 \to C^*_M(f; \mathbb{Z}) \xrightarrow{n} C^*_M(f; \mathbb{Z}) \to C^*_M(f; \mathbb{Z}/n) \to 0`
of Morse cochain complexes, as a morphism of abelian groups. -/
noncomputable def signedMorseBockstein (i j : ℕ) (hij : i + 1 = j) :
    (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))).obj
        ((hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)).homology i) ⟶
      (hMS.signedMorseCochainComplex 𝔬 hf ℤ).homology j :=
  (Functor.mapHomologicalComplexCompHomologyFunctorIso
      (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))) _ i).inv.app _ ≫
    (hMS.shortExact_signedMorseBocksteinShortComplex 𝔬 hf n).δ i j hij

/-- *The Bockstein map on classes.* Let {lean}`z` be a cocycle of degree {lean}`i` with coefficients
in $`\mathbb{Z}/n`, {lean}`a` an integral cochain lifting it, and {lean}`b` an integral cocycle of
degree {lean}`j` with $`n \cdot b = \delta a`. Then the Bockstein map sends the class of {lean}`z`
to the class of {lean}`b`. -/
theorem signedMorseBockstein_homologyπ {i j : ℕ} (hij : i + 1 = j)
    (z : (hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)).cycles i)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] ℤ)
    (ha : (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap ∘ₗ a =
      (hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)).iCycles i z)
    (b : (hMS.signedMorseCochainComplex 𝔬 hf ℤ).cycles j)
    (hb : (n : ℤ) • (hMS.signedMorseCochainComplex 𝔬 hf ℤ).iCycles j b =
      (hMS.signedMorseCochainComplex 𝔬 hf ℤ).d i j a) :
    hMS.signedMorseBockstein 𝔬 hf n i j hij
        ((hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)).homologyπ i z) =
      (hMS.signedMorseCochainComplex 𝔬 hf ℤ).homologyπ j b := by
  -- Transported to the restriction of scalars, the class of `z` is the class of the cocycle `z`
  -- seen through the identification `mapCyclesIso` of the cocycles.
  have h₁ := Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_apply
    (ModuleCat.restrictScalars.{u} (Int.castRingHom (ZMod n))) (ComplexShape.up ℕ) i
    (hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)) z
  have h₂ := Functor.mapCyclesIso_inv_comp_iCycles_apply
    (ModuleCat.restrictScalars.{u} (Int.castRingHom (ZMod n))) (ComplexShape.up ℕ) i
    (hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)) z
  -- The Bockstein map is the connecting map after this transport, and `a` lifts the transported
  -- cocycle.
  exact (congrArg (ConcreteCategory.hom
      ((hMS.shortExact_signedMorseBocksteinShortComplex 𝔬 hf n).δ i j hij)) h₁).trans
    ((hMS.shortExact_signedMorseBocksteinShortComplex 𝔬 hf n).moduleCat_δ_homologyπ i j hij _ a
      (ha.trans h₂.symm) b hb)

/-- The Bockstein map is the connecting map of the Bockstein sequence after the identification of
the restriction of scalars of the cohomology of $`C^*_M(f; \mathbb{Z}/n)` with the cohomology of its
restriction of scalars. -/
theorem signedMorseBockstein_eq_δ {i j : ℕ} (hij : i + 1 = j)
    (x : (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))).obj
      ((hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)).homology i)) :
    hMS.signedMorseBockstein 𝔬 hf n i j hij x =
      (hMS.shortExact_signedMorseBocksteinShortComplex 𝔬 hf n).δ i j hij
        ((Functor.mapHomologicalComplexCompHomologyFunctorIso
          (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))) _ i).inv.app _ x) :=
  (rfl)

/-- *Exactness at $`H^i_M(f; \mathbb{Z})` after multiplication by {lean}`n`.* An integral class
reduces to zero modulo {lean}`n` exactly when it is divisible by {lean}`n`. -/
theorem signedMorseCohomologyCoeffMap_eq_zero_iff {i : ℕ}
    (y : (hMS.signedMorseCochainComplex 𝔬 hf ℤ).homology i) :
    hMS.signedMorseCohomologyCoeffMap 𝔬 hf (Int.castRingHom (ZMod n)) i y = 0 ↔
      ∃ y', n • y' = y := by
  have hex := (ShortComplex.moduleCat_exact_iff _).1
    ((hMS.shortExact_signedMorseBocksteinShortComplex 𝔬 hf n).homology_exact₂ i)
  rw [signedMorseCohomologyCoeffMap_apply]
  constructor
  · intro h
    obtain ⟨y', hy'⟩ := hex y ((ModuleCat.mono_iff_injective _).1 inferInstance
      (h.trans (map_zero _).symm))
    exact ⟨y', (hMS.homologyMap_signedMorseBocksteinShortComplex_f_apply n y').symm.trans hy'⟩
  · rintro ⟨y', rfl⟩
    refine (congrArg _ ?_).trans (map_zero _)
    rw [← homologyMap_signedMorseBocksteinShortComplex_f_apply, ← ModuleCat.comp_apply,
      ← HomologicalComplex.homologyMap_comp, ShortComplex.zero,
      HomologicalComplex.homologyMap_zero]
    simp

/-- *Exactness at $`H^i_M(f; \mathbb{Z}/n)`.* A class modulo {lean}`n` is the reduction of an
integral class exactly when its Bockstein vanishes. -/
theorem signedMorseBockstein_eq_zero_iff {i j : ℕ} (hij : i + 1 = j)
    (x : (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))).obj
      ((hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)).homology i)) :
    hMS.signedMorseBockstein 𝔬 hf n i j hij x = 0 ↔
      ∃ y, hMS.signedMorseCohomologyCoeffMap 𝔬 hf (Int.castRingHom (ZMod n)) i y = x := by
  have hS := hMS.shortExact_signedMorseBocksteinShortComplex 𝔬 hf n
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₃ i j hij) _
      ((hMS.signedMorseBockstein_eq_δ n hij x).symm.trans h)
    refine ⟨y, ?_⟩
    rw [signedMorseCohomologyCoeffMap_apply]
    exact (congrArg _ hy).trans (Iso.inv_hom_id_app_apply _ _ _)
  · rintro ⟨y, rfl⟩
    rw [signedMorseBockstein_eq_δ, signedMorseCohomologyCoeffMap_apply, Iso.hom_inv_id_app_apply,
      ← ModuleCat.comp_apply, hS.comp_δ]
    simp

/-- *Exactness at $`H^j_M(f; \mathbb{Z})` before multiplication by {lean}`n`.* The Bocksteins of
classes modulo {lean}`n` are exactly the integral classes killed by {lean}`n`. -/
theorem exists_signedMorseBockstein_eq_iff {i j : ℕ} (hij : i + 1 = j)
    (y : (hMS.signedMorseCochainComplex 𝔬 hf ℤ).homology j) :
    (∃ x, hMS.signedMorseBockstein 𝔬 hf n i j hij x = y) ↔ n • y = 0 := by
  have hS := hMS.shortExact_signedMorseBocksteinShortComplex 𝔬 hf n
  constructor
  · rintro ⟨x, rfl⟩
    rw [signedMorseBockstein_eq_δ, ← homologyMap_signedMorseBocksteinShortComplex_f_apply,
      ← ModuleCat.comp_apply, hS.δ_comp]
    simp
  · intro h
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₁ i j hij) y
      ((hMS.homologyMap_signedMorseBocksteinShortComplex_f_apply n y).trans h)
    refine ⟨(Functor.mapHomologicalComplexCompHomologyFunctorIso
      (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))) _ i).hom.app _ x, ?_⟩
    rw [signedMorseBockstein_eq_δ, Iso.hom_inv_id_app_apply]
    exact hx

end Bockstein

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
