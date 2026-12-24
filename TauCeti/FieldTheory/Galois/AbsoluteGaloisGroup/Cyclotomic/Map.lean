/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.FiniteExtension
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Orientation
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.Galois.FixingSubgroupModel
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the cyclotomic character and of the cyclotomic orientation

For a field extension $`L/K`, Mathlib's map {name}`Field.absoluteGaloisGroup.mapOfAlgebra`
$`(K, L) : G_L \to G_K` restricts automorphisms along an embedding $`K^{alg} \to L^{alg}` of
algebraic closures. The embedding identifies the $`p`-power roots of unity of $`K^{alg}` with those
of $`L^{alg}`, so the cyclotomic character is natural:

$$`\chi_K(\operatorname{mapOfAlgebra}(K, L, g)) = \chi_L(g).`

If $`K` contains a primitive $`p`th root of unity, so does $`L`, and both maximal pro-$`p` Galois
groups carry the cyclotomic orientation {forward_lean (ns := TauCeti)}`cyclotomicOrientation`. A
continuous homomorphism $`f : G_L \to G_K` compatible with the two cyclotomic characters induces
{name}`TauCeti.maximalProPQuotient.map` $`f : G_L(p) \to G_K(p)`, and the orientation of $`G_K(p)`
pulls back to that of $`G_L(p)` along it. This applies to $`\operatorname{mapOfAlgebra}(K, L)` for
an arbitrary extension, and to the embedding
$`\operatorname{absoluteGaloisGroupExtend}(K, L, \sigma) : G_L \to G_K` of a finite extension.

For an isomorphism of fields $`e : K \simeq_{+*} L`, the map of absolute Galois groups is an
isomorphism $`\operatorname{absoluteGaloisGroupMapEquiv}(e) : G_L \simeq_{\mathrm{t}*} G_K`, hence
so is the induced map {name}`TauCeti.maximalProPQuotient.congr`
$`(\operatorname{absoluteGaloisGroupMapEquiv}(e)) : G_L(p) \simeq_{\mathrm{t}*} G_K(p)`, and it
carries the cyclotomic orientation of $`G_L(p)` to that of $`G_K(p)`. A marked presentation of
$`G_K(p)`, that is, an isomorphism $`m : G_K(p) \simeq_{\mathrm{t}*} P` onto a presented group
together with the values $`\operatorname{cyclotomicOrientation}(p, K, \mathit{hmu}, m^{-1}(x))` on
its generators, therefore transports to the marked presentation
$`m \circ \operatorname{maximalProPQuotient.congr}(\operatorname{absoluteGaloisGroupMapEquiv}(e))`
of $`G_L(p)` with the same values
({forward (full := TauCeti.cyclotomicOrientation_maximalProPQuotient_congr_symm)}`cyclotomicOrientation_maximalProPQuotient_congr_symm`).
When $`e` is an isomorphism of finite extensions of $`\mathbb{Q}_p`, the degree and the number of
$`p`-power roots of unity, which determine the relator, are also preserved
({name}`LinearEquiv.finrank_eq`,
{name (scope := "TauCeti.NumberTheory.LocalField.RootsOfUnity.Tower")}`TauCeti.localRootOfUnityOrder_eq_of_ringEquiv`).

The cyclotomic character is also preserved by the model
{name}`AlgEquiv.restrictScalarsAutCongr` $`(K, \iota)` of $`\operatorname{Gal}(\Omega/K)` inside
$`\operatorname{Gal}(\Omega'/F)` given by an isomorphism
$`\iota : \Omega \simeq_{F\text{-alg}} \Omega'`; for $`\Omega = \operatorname{AlgebraicClosure}(K)`
the character of $`\sigma` is $`\operatorname{localCyclotomicCharacter}(p, K, \sigma)`.

## Main results

* {forward}`TauCeti.cyclotomicCharacter_absoluteGaloisGroupMap`: the cyclotomic character of $`G_L`
  is that of $`G_K` read through the map $`\operatorname{absoluteGaloisGroupMap}(\tau)` of absolute
  Galois groups defined by an embedding of separable closures.
* {forward}`TauCeti.cyclotomicOrientation_maximalProPQuotient_map`: the cyclotomic orientation is
  natural along any continuous homomorphism of absolute Galois groups compatible with the cyclotomic
  characters.
* {forward}`TauCeti.cyclotomicOrientation_maximalProPQuotient_map_mapOfAlgebra`,
  {forward}`TauCeti.cyclotomicOrientation_maximalProPQuotient_map_absoluteGaloisGroupExtend`: its
  instances along an arbitrary extension and along a finite extension.
* {forward}`TauCeti.cyclotomicOrientation_maximalProPQuotient_congr`,
  {forward}`TauCeti.cyclotomicOrientation_maximalProPQuotient_congr_symm`: an isomorphism of fields
  induces an isomorphism of maximal pro-$`p` Galois groups preserving the cyclotomic orientation.
* {forward}`TauCeti.cyclotomicCharacter_restrictScalarsAutCongr`: the model of
  $`\operatorname{Gal}(\Omega/K)` inside $`\operatorname{Gal}(\Omega'/F)` preserves the cyclotomic
  character.
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

section Map

variable {K L : Type*} [Field K] [Field L]

/-- *The cyclotomic character along a map of absolute Galois groups.* For a {lean}`K`-embedding
$`\tau` from $`K^s` to $`L^s` of separable closures, the cyclotomic character of
$`g \in \operatorname{Gal}(L^s/L)` is that of its image {lean}`absoluteGaloisGroupMap τ g` in
$`\operatorname{Gal}(K^s/K)`. -/
theorem cyclotomicCharacter_absoluteGaloisGroupMap [Algebra K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (g : AbsoluteGaloisGroup L) :
    cyclotomicCharacter (SeparableClosure K) p (absoluteGaloisGroupMap τ g).toRingEquiv =
      cyclotomicCharacter (SeparableClosure L) p g.toRingEquiv :=
  (cyclotomicCharacter_eq_of_injective p (f := τ.toRingHom) τ.injective
    (fun _ x _ ↦ (absoluteGaloisGroupMap_commutes τ g x).symm)
    fun H i ↦ let ⟨_, hζ⟩ := H i; hζ.exists_isPrimitiveRoot_of_isSepClosed K).symm

/-! ### The cyclotomic orientation -/

/-- *Naturality of the cyclotomic orientation.* If a continuous homomorphism $`f : G_L \to G_K`
intertwines the cyclotomic characters, then the cyclotomic orientation of $`G_K(p)` pulls back along
the induced map $`G_L(p) \to G_K(p)` to the cyclotomic orientation of $`G_L(p)`. -/
theorem cyclotomicOrientation_maximalProPQuotient_map (hmuK : ∃ ζ : K, IsPrimitiveRoot ζ p)
    (hmuL : ∃ ζ : L, IsPrimitiveRoot ζ p)
    (f : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) (hf : Continuous f)
    (hχ : ∀ g, localCyclotomicCharacter p K (f g) = localCyclotomicCharacter p L g)
    (x : absoluteGaloisGroupProP p L) :
    cyclotomicOrientation p K hmuK (maximalProPQuotient.map f hf x) =
      cyclotomicOrientation p L hmuL x := by
  induction x using QuotientGroup.induction_on with
  | H g => simp [hχ]

/-- *The cyclotomic orientation is preserved by an isomorphism of fields* {lean}`e : K ≃+* L`: the
induced isomorphism $`G_L(p) \simeq_{\mathrm{t}*} G_K(p)` carries the cyclotomic orientation of
$`G_L(p)` to that of $`G_K(p)`. -/
@[simp]
theorem cyclotomicOrientation_maximalProPQuotient_congr (e : K ≃+* L)
    (hmu : ∃ ζ : K, IsPrimitiveRoot ζ p) (x : absoluteGaloisGroupProP p L) :
    cyclotomicOrientation p K hmu
        (maximalProPQuotient.congr (absoluteGaloisGroupMapEquiv e) x) =
      cyclotomicOrientation p L (hmu.elim fun _ hζ ↦ ⟨_, hζ.map_of_injective e.injective⟩) x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [maximalProPQuotient.congr_mk, maximalProPQuotient.mk_apply, cyclotomicOrientation_mk,
      cyclotomicOrientation_mk, absoluteGaloisGroupMapEquiv_apply, localCyclotomicCharacter_map]

/-- *The cyclotomic orientation is preserved by an isomorphism of fields*, read through the inverse
of the induced isomorphism $`G_L(p) \simeq_{\mathrm{t}*} G_K(p)`. This is the form in which the
values of the orientation on the generators of a marked presentation of $`G_K(p)` transport to
$`G_L(p)`. -/
@[simp]
theorem cyclotomicOrientation_maximalProPQuotient_congr_symm (e : K ≃+* L)
    (hmu : ∃ ζ : L, IsPrimitiveRoot ζ p) (x : absoluteGaloisGroupProP p K) :
    cyclotomicOrientation p L hmu
        ((maximalProPQuotient.congr (absoluteGaloisGroupMapEquiv e)).symm x) =
      cyclotomicOrientation p K
        (hmu.elim fun _ hζ ↦ ⟨_, hζ.map_of_injective e.symm.injective⟩) x := by
  rw [← cyclotomicOrientation_maximalProPQuotient_congr p e, ContinuousMulEquiv.apply_symm_apply]

end Map

section Extension

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- *The cyclotomic orientation along a field extension*: it pulls back along the map
$`G_L(p) \to G_K(p)` induced by {lean}`Field.absoluteGaloisGroup.mapOfAlgebra K L`. -/
@[simp]
theorem cyclotomicOrientation_maximalProPQuotient_map_mapOfAlgebra
    [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]
    (hmu : ∃ ζ : K, IsPrimitiveRoot ζ p) (x : absoluteGaloisGroupProP p L) :
    cyclotomicOrientation p K hmu
        (maximalProPQuotient.map (Field.absoluteGaloisGroup.mapOfAlgebra K L)
          (Field.absoluteGaloisGroup.mapOfAlgebra K L).continuous x) =
      cyclotomicOrientation p L
        (hmu.elim fun _ hζ ↦ ⟨_, hζ.map_of_injective (algebraMap K L).injective⟩) x :=
  cyclotomicOrientation_maximalProPQuotient_map p hmu _ _ _
    (localCyclotomicCharacter_mapOfAlgebra p K L) x

/-- *The cyclotomic orientation along a finite extension*: for $`L/K` finite embedded in $`K^s` by
{lean}`σ`, it pulls back along the map $`G_L(p) \to G_K(p)` induced by the embedding
{lean}`absoluteGaloisGroupExtend K L σ` of $`G_L` into $`G_K`. -/
@[simp]
theorem cyclotomicOrientation_maximalProPQuotient_map_absoluteGaloisGroupExtend
    [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K)
    (hmu : ∃ ζ : K, IsPrimitiveRoot ζ p) (x : absoluteGaloisGroupProP p L) :
    cyclotomicOrientation p K hmu
        (maximalProPQuotient.map (absoluteGaloisGroupExtend K L σ)
          (continuous_absoluteGaloisGroupExtend K L σ) x) =
      cyclotomicOrientation p L
        (hmu.elim fun _ hζ ↦ ⟨_, hζ.map_of_injective (algebraMap K L).injective⟩) x :=
  cyclotomicOrientation_maximalProPQuotient_map p hmu _ _ _
    (localCyclotomicCharacter_absoluteGaloisGroupExtend p K L σ) x

end Extension

section FixingSubgroupModel

variable {F : Type*} (K : Type*) {Ω Ω' : Type*} [Field F] [Field K] [Field Ω] [Field Ω']
  [Algebra F K] [Algebra K Ω] [Algebra F Ω] [IsScalarTower F K Ω] [Algebra F Ω']
  [Algebra.IsAlgebraic F Ω]

/-- *The model preserves the cyclotomic character*: the {lean}`p`-adic cyclotomic character of
{lean}`ι.restrictScalarsAutCongr K σ`, acting on {lean}`Ω'`, is that of {lean}`σ`, acting on
{lean}`Ω`. -/
theorem cyclotomicCharacter_restrictScalarsAutCongr (ι : Ω ≃ₐ[F] Ω') (σ : Gal(Ω/K)) :
    cyclotomicCharacter Ω' p (ι.restrictScalarsAutCongr K σ : Gal(Ω'/F)).toRingEquiv =
      cyclotomicCharacter Ω p σ.toRingEquiv := by
  rw [AlgEquiv.coe_restrictScalarsAutCongr_apply, cyclotomicCharacter_autCongr,
    AlgEquiv.toRingEquiv_restrictScalars]

end FixingSubgroupModel

end TauCeti
