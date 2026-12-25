/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.FieldTheory.Galois.Abelian.Equiv
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.InfinitePlace.Transport
import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation of the Hilbert class field

Let $`K` be a number field with Hilbert class field $`H` inside $`K^s`, and let $`\sigma` be a ring
automorphism of $`K`, acting covariantly on ideal classes by
$`\sigma [\mathfrak{a}] = [\sigma \mathfrak{a}]`. The case of interest is
$`\sigma \in \operatorname{Gal}(K/F)` for a finite Galois extension $`K/F`, but no base field $`F`
is needed.

* $`\sigma` extends to a ring automorphism $`\tau` of $`H`
  ({forward}`RingEquiv.exists_ringEquiv_hilbertClassField_extends`). Indeed every ring automorphism
  of $`K^s` preserving $`K` preserves $`H` ({forward}`RingEquiv.apply_mem_hilbertClassField_iff`):
  it carries $`H` onto an abelian extension of $`K` that is unramified at every finite and infinite
  place, which lies in $`H` by maximality. For $`K/F` Galois this says that $`H` is Galois over
  $`F`.
* The Artin isomorphism $`\operatorname{Cl}(\mathcal{O}_K) \simeq_{*} \operatorname{Gal}(H/K)` is
  equivariant
  ({forward (full := TauCeti.ClassFieldTheory.hilbertClassArtinEquiv_conj)}`hilbertClassArtinEquiv_conj`):
  for every lift $`\tau` of $`\sigma` and every class $`c`,
  $`\operatorname{Art}(\sigma c) = \tau \circ \operatorname{Art}(c) \circ \tau^{-1}`, the
  conjugation {name}`RingEquiv.algAutCongr` applied to $`\sigma` and $`\tau`. The right side does
  not depend on the lift, since two lifts differ by an element of the abelian group
  $`\operatorname{Gal}(H/K)`. On the class of a
  prime $`\mathfrak{p}` both sides are arithmetic Frobenius elements at the prime
  $`\tau \mathfrak{P}` above $`\sigma \mathfrak{p}`, for any prime $`\mathfrak{P}` of $`H` above
  $`\mathfrak{p}` ({name}`RingEquiv.isArithFrobAt_algAutCongr`); these agree because $`H/K` is
  unramified, and the classes of primes generate the class group.

For $`K/F` Galois, the two results together say that $`\operatorname{Gal}(K/F)` acts on the abelian
group $`\operatorname{Gal}(H/K)` by conjugation through lifts, and that the Artin isomorphism is
equivariant for this action and the action on ideal classes.

## Main results

* {forward}`RingEquiv.apply_mem_hilbertClassField_iff`: a ring automorphism of $`K^s` restricting to
  an automorphism of $`K` preserves the Hilbert class field.
* {forward}`RingEquiv.exists_ringEquiv_hilbertClassField_extends`: every ring automorphism of $`K`
  extends to the Hilbert class field.
* {forward}`TauCeti.ClassFieldTheory.hilbertClassArtinEquiv_conj`: the Artin isomorphism carries the
  action of $`\sigma` on classes to conjugation by any lift of $`\sigma`.

## References

* R. Sharifi, _Iwasawa Theory_, lecture notes, Propositions 1.3.1 and 1.3.2.
-/

public noncomputable section

open IsDedekindDomain NumberField TauCeti.ClassFieldTheory

namespace RingEquiv

variable {K : Type} [Field K] [NumberField K]

/-- A ring automorphism {lean}`ρ` of $`K^s` restricting to a ring automorphism {lean}`σ` of
{lean}`K` maps the Hilbert class field into itself: the image is an abelian extension of {lean}`K`,
unramified at every finite and infinite place because {lean}`ρ` transports these properties along
{lean}`σ`, so it lies in the Hilbert class field by maximality. -/
private theorem apply_mem_hilbertClassField_of_mem (ρ : SeparableClosure K ≃+* SeparableClosure K)
    (σ : K ≃+* K)
    (hρ : ∀ x : K,
      ρ (algebraMap K (SeparableClosure K) x) = algebraMap K (SeparableClosure K) (σ x))
    {x : SeparableClosure K} (hx : x ∈ hilbertClassField K) : ρ x ∈ hilbertClassField K := by
  let H := hilbertClassField K
  let M : IntermediateField K (SeparableClosure K) := ρ.mapIntermediateField σ hρ H
  let g : H ≃+* M := ρ.intermediateFieldMap σ hρ H
  have hcomp : (algebraMap K M).comp (σ : K →+* K) = (g : H →+* M).comp (algebraMap K H) :=
    RingHom.ext fun c ↦ (ρ.intermediateFieldMap_algebraMap σ hρ H c).symm
  have : NumberField M := .of_ringEquiv _ _ g
  have hle := (fieldRange_le_hilbertClassField_iff M.val).2
    ⟨(RingEquiv.forall_heightOneSpectrum_ringOfIntegers_isUnramifiedAt_iff σ g hcomp).1
        (isUnramifiedAt_hilbertClassField K),
      IsUnramifiedAtInfinitePlaces.of_equiv_equiv σ g hcomp⟩
  exact hle ⟨g ⟨x, hx⟩, ρ.coe_intermediateFieldMap σ hρ H ⟨x, hx⟩⟩

/-- *The Hilbert class field is stable under automorphisms of $`K^s` preserving {lean}`K`.* If a
ring automorphism {lean}`ρ` of $`K^s` restricts on {lean}`K` to a ring automorphism {lean}`σ` of
{lean}`K`, then {lean}`ρ` maps the Hilbert class field of {lean}`K` onto itself. -/
theorem apply_mem_hilbertClassField_iff (ρ : SeparableClosure K ≃+* SeparableClosure K)
    (σ : K ≃+* K)
    (hρ : ∀ x : K,
      ρ (algebraMap K (SeparableClosure K) x) = algebraMap K (SeparableClosure K) (σ x))
    {x : SeparableClosure K} : ρ x ∈ hilbertClassField K ↔ x ∈ hilbertClassField K := by
  refine ⟨fun hx ↦ ?_, apply_mem_hilbertClassField_of_mem ρ σ hρ⟩
  simpa using
    apply_mem_hilbertClassField_of_mem ρ.symm σ.symm (symm_apply_algebraMap_of_compat hρ) hx

/-- *Automorphisms extend to the Hilbert class field* (Sharifi, Proposition 1.3.1). Every ring
automorphism {lean}`σ` of a number field {lean}`K` extends to a ring automorphism $`\tau` of the
Hilbert class field of {lean}`K`. For $`\sigma \in \operatorname{Gal}(K/F)` with $`K/F` finite
Galois, this is the extension property behind the Hilbert class field of {lean}`K` being Galois over
$`F`. The extension is unique only up to {lean}`Gal(hilbertClassField K / K)`. -/
theorem exists_ringEquiv_hilbertClassField_extends (σ : K ≃+* K) :
    ∃ τ : hilbertClassField K ≃+* hilbertClassField K,
      ∀ x : K, τ (algebraMap K (hilbertClassField K) x) =
        algebraMap K (hilbertClassField K) (σ x) := by
  -- Extend `σ` to `Kˢ`, an algebraic closure of `K` since `K` is perfect, and restrict.
  let ρ := IsAlgClosure.equivOfEquiv (SeparableClosure K) (SeparableClosure K) σ
  have hρ (x : K) := IsAlgClosure.equivOfEquiv_algebraMap (SeparableClosure K)
    (SeparableClosure K) σ x
  exact ⟨ρ.restrict (hilbertClassField K) (hilbertClassField K)
    fun _ ↦ (apply_mem_hilbertClassField_iff ρ σ hρ).symm, fun x ↦ Subtype.ext (hρ x)⟩

end RingEquiv

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

variable {σ : K ≃+* K} {τ : hilbertClassField K ≃+* hilbertClassField K}

/-- Equivariance of the Artin isomorphism on the class of a prime {lean}`v`: both sides are
arithmetic Frobenius elements at the image under {lean}`τ` of any prime of the Hilbert class field
above {lean}`v`. -/
private theorem hilbertClassArtinEquiv_conj_classGroupMk
    (hτ : ∀ x : K,
      τ (algebraMap K (hilbertClassField K) x) = algebraMap K (hilbertClassField K) (σ x))
    (v : HeightOneSpectrum (𝓞 K)) :
    hilbertClassArtinEquiv K (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ) v.classGroupMk) =
      RingEquiv.algAutCongr σ τ hτ (hilbertClassArtinEquiv K v.classGroupMk) := by
  have := v.isMaximal
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 (hilbertClassField K))))
  -- The prime `τ Q` lies over `σ v`, and `Hilbert / K` is unramified there.
  let Q' := Q.comap ((RingOfIntegers.mapRingEquiv τ).symm :
    𝓞 (hilbertClassField K) →+* 𝓞 (hilbertClassField K))
  have hQ' : Q'.LiesOver (v.asIdeal.map (RingOfIntegers.mapRingEquiv σ : 𝓞 K →+* 𝓞 K)) :=
    ⟨by rw [RingEquiv.under_comap_mapRingEquiv_symm σ τ hτ, ← Ideal.over_def Q v.asIdeal]⟩
  have hσv : v.asIdeal.map (RingOfIntegers.mapRingEquiv σ : 𝓞 K →+* 𝓞 K) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (RingEquiv.injective _)).not.2 v.ne_bot
  have : Algebra.IsUnramifiedAt (𝓞 K) Q' :=
    isUnramifiedAt_hilbertClassField K
      ⟨Q', inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot hσv Q'⟩
  rw [v.classGroupMk_eq_mk0, ClassGroup.mulEquiv_mk0]
  exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt
    (isArithFrobAt_hilbertClassArtinEquiv_mk0 _ Q')
    (RingEquiv.isArithFrobAt_algAutCongr σ τ hτ (isArithFrobAt_hilbertClassArtinEquiv_mk0 _ Q))

/-- *Equivariance of the Artin isomorphism of the Hilbert class field* (Sharifi, Proposition 1.3.2).
Let {lean}`σ` be a ring automorphism of {lean}`K`, acting on ideal classes by
$`\sigma [\mathfrak{a}] = [\sigma \mathfrak{a}]`, and {lean}`τ` any ring automorphism of the Hilbert
class field restricting to {lean}`σ` (one exists by
{name}`RingEquiv.exists_ringEquiv_hilbertClassField_extends`). Then the Artin symbol of $`\sigma c`
is the conjugate $`\tau \circ \operatorname{Art}(c) \circ \tau^{-1}` of the Artin symbol of
{lean}`c`, whose underlying ring automorphism is {lean}`τ.symm` followed by the
{name}`RingEquiv.trans` of $`\operatorname{Art}(c)` and {lean}`τ`
({name}`RingEquiv.toRingEquiv_algAutCongr`). -/
theorem hilbertClassArtinEquiv_conj
    (hτ : ∀ x : K,
      τ (algebraMap K (hilbertClassField K) x) = algebraMap K (hilbertClassField K) (σ x))
    (c : ClassGroup (𝓞 K)) :
    hilbertClassArtinEquiv K (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ) c) =
      RingEquiv.algAutCongr σ τ hτ (hilbertClassArtinEquiv K c) := by
  -- Both sides are homomorphisms in `c`, and the classes of primes generate the class group.
  obtain ⟨T, -, hT⟩ := ClassGroup.exists_finite_closure_classGroupMk_image_eq_top (R := 𝓞 K)
  have h := MonoidHom.eq_of_eqOn_dense hT
    (f := (hilbertClassArtinEquiv K).toMonoidHom.comp
      (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ)).toMonoidHom)
    (g := (RingEquiv.algAutCongr σ τ hτ).toMonoidHom.comp (hilbertClassArtinEquiv K).toMonoidHom)
    (by rintro _ ⟨v, -, rfl⟩; exact hilbertClassArtinEquiv_conj_classGroupMk hτ v)
  exact DFunLike.congr_fun h c

end TauCeti.ClassFieldTheory
