/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Conjugation
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.Frobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation of ring class fields and the dihedral relation

Let $`O` be an order of a number field $`K`, with ring class field
$`H = \operatorname{ringClassField}(O)`, and let $`\sigma` be an automorphism of $`K` preserving
$`O`. If $`\tau` is a ring automorphism of $`H` restricting to $`\sigma` on $`K`, then ring-class
reciprocity $`\operatorname{Art} : \operatorname{Pic}(O) \simeq_{*} \operatorname{Gal}(H/K)` is
equivariant
({forward (full := TauCeti.ClassFieldTheory.ringClassArtinEquiv_picClass_smul)}`ringClassArtinEquiv_picClass_smul`):
for every ideal $`J` of $`\mathcal{O} K` prime to the conductor,

$`\operatorname{Art}([\sigma J \cap O]) = \tau \circ \operatorname{Art}([J \cap O]) \circ \tau^{-1}`,

the right side being {name}`RingEquiv.algAutCongr` of $`\sigma` and $`\tau` applied to
$`\operatorname{Art}([J \cap O])`. For a
prime $`J` both sides are arithmetic Frobenius elements at the prime $`\tau Q` above $`\sigma J`,
for any prime $`Q` of $`H` above $`J`, and $`H/K` is unramified there; both sides are multiplicative
in $`J`. This follows the equivariance of the Artin isomorphism of the Hilbert class field
({name (scope := "TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Conjugation")}`TauCeti.ClassFieldTheory.hilbertClassArtinEquiv_conj`),
with Picard classes of contractions to $`O` in place of ideal classes.

For a quadratic field $`K` and the nontrivial $`\sigma \in \operatorname{Gal}(K/\mathbb{Q})`, which
preserves every order, $`\sigma` inverts Picard classes
({name (full := TauCeti.GlobalNumberFields.NumberFieldOrder.picClass_smul_eq_inv)}`NumberFieldOrder.picClass_smul_eq_inv`).
So every lift $`\tau` of $`\sigma` conjugates each $`g \in \operatorname{Gal}(H/K)` to its inverse
({forward (full := TauCeti.ClassFieldTheory.algAutCongr_ringClassField_eq_inv)}`algAutCongr_ringClassField_eq_inv`):
$`\tau g \tau^{-1} = g^{-1}`. Since $`H/\mathbb{Q}` is Galois
({name (scope := "TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.QuadraticGalois")}`TauCeti.ClassFieldTheory.isGalois_ringClassField_of_finrank_eq_two`),
$`\operatorname{Gal}(H/\mathbb{Q})` acts on $`\operatorname{Gal}(H/K)` through
$`\operatorname{Gal}(K/\mathbb{Q})` by inversion: in $`\operatorname{Gal}(H/\mathbb{Q})`, every
$`\tau` not fixing $`K` pointwise satisfies $`\tau g \tau^{-1} = g^{-1}` for all
$`g \in \operatorname{Gal}(H/K)`
({forward (full := TauCeti.ClassFieldTheory.mul_restrictScalars_mul_inv_eq_of_ringClassField)}`mul_restrictScalars_mul_inv_eq_of_ringClassField`).
For $`K` imaginary quadratic, this applies to complex conjugation with respect to any complex
embedding of $`H`
({forward (full := TauCeti.ClassFieldTheory.mul_restrictScalars_mul_inv_eq_of_ringClassField_of_isConj)}`mul_restrictScalars_mul_inv_eq_of_ringClassField_of_isConj`).
No ring class field is asserted to be a CM field.

The dihedral relation is the input that makes Kolyvagin's derivative classes for Heegner points
eigenvectors for complex conjugation.

## Main results

* {forward}`TauCeti.ClassFieldTheory.ringClassArtinEquiv_picClass_smul`: ring-class reciprocity is
  equivariant for automorphisms of $`K` preserving $`O`.
* {forward}`TauCeti.ClassFieldTheory.algAutCongr_ringClassField_eq_inv`: in a quadratic field, any
  lift of the nontrivial automorphism of $`K` conjugates $`g \in \operatorname{Gal}(H/K)` to
  $`g^{-1}`.
* {forward}`TauCeti.ClassFieldTheory.mul_restrictScalars_mul_inv_eq_of_ringClassField`: the same
  relation in $`\operatorname{Gal}(H/\mathbb{Q})`, for every element not fixing $`K`.
* {forward}`TauCeti.ClassFieldTheory.mul_restrictScalars_mul_inv_eq_of_ringClassField_of_isConj`:
  the relation for complex conjugation when $`K` is imaginary quadratic.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §9, Lemma 9.3 and its proof.
* B. H. Gross, _Kolyvagin's work on modular elliptic curves_, L-functions and arithmetic (Durham,
  1989), §3, p. 238.
* R. Sharifi, _Iwasawa Theory_, lecture notes, Proposition 1.3.2.
-/

public section

open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped Pointwise

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {O : NumberFieldOrder K} {σ : Gal(K/ℚ)}

section Equivariance

variable (hσ : ∀ x : K, σ x ∈ O.toSubalgebra ↔ x ∈ O.toSubalgebra)
  {τ : ringClassField O ≃+* ringClassField O}
  (hτ : ∀ x : K, τ (algebraMap K (ringClassField O) x) = algebraMap K (ringClassField O) (σ x))

/-- Equivariance of ring-class reciprocity at a prime {lean}`J`: both sides are arithmetic Frobenius
elements at the image under {lean}`τ` of any prime of the ring class field above {lean}`J`, a prime
above $`\sigma J` at which the ring class field is unramified. -/
private theorem ringClassArtinEquiv_picClass_smul_of_isPrime
    (J : integralIdealsPrimeTo O.conductorModulus) (hJ : (J : Ideal (𝓞 K)).IsPrime) :
    ringClassArtinEquiv O (O.picClass ⟨σ • (J : Ideal (𝓞 K)),
        O.smul_mem_integralIdealsPrimeTo_conductorModulus σ hσ J⟩) =
      RingEquiv.algAutCongr (σ : K ≃+* K) τ hτ (ringClassArtinEquiv O (O.picClass J)) := by
  set J' : integralIdealsPrimeTo O.conductorModulus :=
    ⟨σ • (J : Ideal (𝓞 K)), O.smul_mem_integralIdealsPrimeTo_conductorModulus σ hσ J⟩
  obtain ⟨hne, -⟩ := O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp J.property
  obtain ⟨hne', hcop'⟩ := O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp J'.property
  have := hJ.isMaximal hne
  have hJ' : (J' : Ideal (𝓞 K)) =
      (J : Ideal (𝓞 K)).map (RingOfIntegers.mapRingEquiv (σ : K ≃+* K)) :=
    smul_ideal_eq_map_mapRingEquiv σ _
  have hJ'prime : (J' : Ideal (𝓞 K)).IsPrime := hJ' ▸ Ideal.map_isPrime_of_equiv _
  obtain ⟨Q, _, _⟩ :=
    (inferInstance : Nonempty ((J : Ideal (𝓞 K)).primesOver (𝓞 (ringClassField O))))
  -- The prime `τ Q` lies over `σ J`, which does not divide the conductor.
  let Q' := Q.comap ((RingOfIntegers.mapRingEquiv τ).symm :
    𝓞 (ringClassField O) →+* 𝓞 (ringClassField O))
  have : Q'.LiesOver (J' : Ideal (𝓞 K)) :=
    ⟨by rw [hJ', RingEquiv.under_comap_mapRingEquiv_symm (σ : K ≃+* K) τ hτ,
      ← Ideal.over_def Q (J : Ideal (𝓞 K))]⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) Q' :=
    isUnramifiedAt_ringClassField O (v := ⟨J', hJ'prime, hne'⟩)
      (fun h ↦ hJ'prime.ne_top ((sup_eq_left.mpr (Ideal.le_of_dvd h)).symm.trans hcop')) Q'
  exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt
    (isArithFrobAt_ringClassArtinEquiv_picClass O J' Q')
    (RingEquiv.isArithFrobAt_algAutCongr (σ : K ≃+* K) τ hτ
      (isArithFrobAt_ringClassArtinEquiv_picClass O J Q))

/-- *Equivariance of ring-class reciprocity.* Let {lean}`σ` be an automorphism of {lean}`K`
preserving the order {lean}`O`, and {lean}`τ` a ring automorphism of the ring class field $`H` of
{lean}`O` restricting to {lean}`σ` on {lean}`K`. For every ideal {lean}`J` of {lean}`𝓞 K` prime to
the conductor of {lean}`O`, the Artin symbol of the Picard class of $`\sigma J` is the conjugate
$`\tau \circ \operatorname{Art}([J]) \circ \tau^{-1}` of the Artin symbol of the Picard class of
{lean}`J`, whose underlying ring automorphism is the composite of $`\tau^{-1}`, then
$`\operatorname{Art}([J])`, then $`\tau`, formed with {name}`RingEquiv.symm` and
{name}`RingEquiv.trans` ({name}`RingEquiv.toRingEquiv_algAutCongr`). -/
theorem ringClassArtinEquiv_picClass_smul (J : integralIdealsPrimeTo O.conductorModulus) :
    ringClassArtinEquiv O (O.picClass ⟨σ • (J : Ideal (𝓞 K)),
        O.smul_mem_integralIdealsPrimeTo_conductorModulus σ hσ J⟩) =
      RingEquiv.algAutCongr (σ : K ≃+* K) τ hτ (ringClassArtinEquiv O (O.picClass J)) := by
  -- Both sides are monoid homomorphisms in `J`, so it suffices to compare them on primes.
  let smulHom : integralIdealsPrimeTo O.conductorModulus →*
      integralIdealsPrimeTo O.conductorModulus :=
    MonoidHom.restrict (f := MulDistribMulAction.toMonoidHom (Ideal (𝓞 K)) σ)
      fun J hJ ↦ O.smul_mem_integralIdealsPrimeTo_conductorModulus σ hσ ⟨J, hJ⟩
  have h := NumberFieldArithmetic.integralIdealsAway_hom_ext
    (f := (ringClassArtinEquiv O).toMonoidHom.comp (O.picClass.comp smulHom))
    (g := (RingEquiv.algAutCongr (σ : K ≃+* K) τ hτ).toMonoidHom.comp
      ((ringClassArtinEquiv O).toMonoidHom.comp O.picClass))
    fun v hv ↦ ringClassArtinEquiv_picClass_smul_of_isPrime hσ hτ ⟨v.asIdeal, hv⟩ v.isPrime
  exact DFunLike.congr_fun h J

end Equivariance

section Dihedral

/-- *The dihedral relation for a ring class field.* Let {lean}`O` be an order of a quadratic number
field {lean}`K`, {lean}`σ` the nontrivial element of $`\operatorname{Gal}(K/\mathbb{Q})` and
{lean}`τ` a ring automorphism of the ring class field $`H` of {lean}`O` restricting to {lean}`σ` on
{lean}`K`. Then {lean}`τ` conjugates every $`g \in \operatorname{Gal}(H/K)` to its inverse:
$`\tau \circ g \circ \tau^{-1} = g^{-1}`. -/
theorem algAutCongr_ringClassField_eq_inv (hK : Module.finrank ℚ K = 2) (hσ : σ ≠ 1)
    {τ : ringClassField O ≃+* ringClassField O}
    (hτ : ∀ x : K, τ (algebraMap K (ringClassField O) x) = algebraMap K (ringClassField O) (σ x))
    (g : Gal(ringClassField O/K)) : RingEquiv.algAutCongr (σ : K ≃+* K) τ hτ g = g⁻¹ := by
  obtain ⟨c, rfl⟩ := (ringClassArtinEquiv O).surjective g
  obtain ⟨J, rfl⟩ := O.picClass_surjective c
  rw [← ringClassArtinEquiv_picClass_smul (O.apply_mem_iff_of_finrank_eq_two hK σ) hτ J,
    picClass_smul_eq_inv O hK hσ J, map_inv]

/-- *Elements of $`\operatorname{Gal}(H/\mathbb{Q})` outside $`\operatorname{Gal}(H/K)` act on
$`\operatorname{Gal}(H/K)` by inversion.* Let {lean}`O` be an order of a quadratic number field
{lean}`K` with ring class field $`H`. If $`\tau \in \operatorname{Gal}(H/\mathbb{Q})` does not fix
{lean}`K` pointwise, then $`\tau g \tau^{-1} = g^{-1}` in $`\operatorname{Gal}(H/\mathbb{Q})` for
every $`g \in \operatorname{Gal}(H/K)`. -/
theorem mul_restrictScalars_mul_inv_eq_of_ringClassField (hK : Module.finrank ℚ K = 2)
    {τ : Gal(ringClassField O/ℚ)}
    (hτ : ∃ x : K, τ (algebraMap K (ringClassField O) x) ≠ algebraMap K (ringClassField O) x)
    (g : Gal(ringClassField O/K)) :
    τ * g.restrictScalars ℚ * τ⁻¹ = (g⁻¹).restrictScalars ℚ := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  -- The restriction of `τ` to `K` is the nontrivial automorphism of `K`.
  let σ' : Gal(K/ℚ) := τ.restrictNormal K
  have hσ' (x : K) : (τ : ringClassField O ≃+* ringClassField O) (algebraMap K _ x) =
      algebraMap K _ (σ' x) :=
    (τ.restrictNormal_commutes K x).symm
  have hσ'1 : σ' ≠ 1 := by
    rintro h
    obtain ⟨x, hx⟩ := hτ
    exact hx (by simpa [h] using hσ' x)
  ext y
  simpa [RingEquiv.algAutCongr_apply] using
    DFunLike.congr_fun (algAutCongr_ringClassField_eq_inv hK hσ'1 hσ' g) y

/-- *Complex conjugation acts on $`\operatorname{Gal}(H/K)` by inversion.* Let {lean}`O` be an order
of an imaginary quadratic field {lean}`K` with ring class field $`H`, and let
$`\tau \in \operatorname{Gal}(H/\mathbb{Q})` induce complex conjugation under a complex embedding
{lean}`φ` of $`H`. Then $`\tau g \tau^{-1} = g^{-1}` in $`\operatorname{Gal}(H/\mathbb{Q})` for
every $`g \in \operatorname{Gal}(H/K)`. -/
theorem mul_restrictScalars_mul_inv_eq_of_ringClassField_of_isConj
    (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] {φ : ringClassField O →+* ℂ}
    {τ : Gal(ringClassField O/ℚ)}
    (hφ : ComplexEmbedding.IsConj φ τ) (g : Gal(ringClassField O/K)) :
    τ * g.restrictScalars ℚ * τ⁻¹ = (g⁻¹).restrictScalars ℚ := by
  -- If `τ` fixed `K`, the embedding `φ` would be real on `K`.
  refine mul_restrictScalars_mul_inv_eq_of_ringClassField hK ?_ g
  by_contra! h
  apply IsTotallyComplex.complexEmbedding_not_isReal (φ.comp (algebraMap K _))
  rw [ComplexEmbedding.isReal_iff]
  ext x
  simpa [h] using (hφ.eq (algebraMap K _ x)).symm

end Dihedral

end TauCeti.ClassFieldTheory
