/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Belyi.Descent
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.FieldTheory.FunctionField.Belyi.FiniteDescent
import scripts.DocRoles

set_option doc.verso true

/-!
# Rigid Belyi pairs are defined over their field of moduli

An algebraic Belyi pair $`X = (F, t)` over a field $`k` of characteristic zero is *rigid* when its
only automorphism over $`k(t)` is the identity, that is when the type of $`k(t)`-algebra
isomorphisms from $`F` to $`F` is a subsingleton. Then every pair has at most one isomorphism onto
$`X` ({name}`AlgEquiv.subsingleton_of_subsingleton_aut`).

Let $`L / K` be a Galois extension, finite or infinite, and suppose that every
$`\sigma \in \operatorname{Gal}(L/K)` fixes the isomorphism class of a rigid pair $`X` over $`L`, so
that there is an isomorphism $`f_{\sigma} : X^{\sigma} \simeq X` from the conjugate pair. Each
$`f_{\sigma}` is then unique, and so the family $`(f_{\sigma})` satisfies the cocycle condition
$`f_{\sigma\tau} = f_{\sigma} \circ \sigma(f_{\tau})` automatically: both sides are isomorphisms
from $`X^{\sigma\tau}` to $`X`. It is a descent datum
({forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.ofSubsingleton`). Moreover, since $`X` already
admits a model $`M_0` over a finite intermediate extension $`E_0 / K` inside $`L`
({name}`TauCeti.AlgebraicBelyiPair.exists_finiteDimensional_model`), uniqueness forces $`f_{\sigma}`
to coincide with the model automorphism {name}`TauCeti.AlgebraicBelyiPair.Model.conjAlgEquiv` of M₀
for every $`\sigma \in \operatorname{Gal}(L/E_0)`, which fixes $`M_0` pointwise. Thus the descent
datum of a rigid pair is automatically continuous, and Weil descent
({name}`TauCeti.AlgebraicBelyiPair.DescentDatum.model`) produces a model of $`X` over $`K`
({forward}`TauCeti.AlgebraicBelyiPair.nonempty_model_of_subsingleton`).

For an algebraic extension $`k` of $`\mathbb{Q}` and the field of moduli $`M` of the class of $`X`,
the automorphisms of $`k` fixing $`M` are precisely the stabilizer of the class
({name}`TauCeti.AlgebraicBelyiPair.IsoClass.fixingSubgroup_fieldOfModuli`), and $`k` is
automatically Galois over $`M` ({name}`TauCeti.AlgebraicBelyiPair.IsoClass.isGalois_fieldOfModuli`).
A rigid pair over any algebraic extension of $`\mathbb{Q}` — in particular over
{lean}`AlgebraicClosure ℚ`, any Galois extension of $`\mathbb{Q}`, or any finite extension of
$`\mathbb{Q}` — is therefore defined over its field of moduli
({forward}`TauCeti.AlgebraicBelyiPair.IsoClass.isDefinedOver_fieldOfModuli`). Since every field of
definition $`K \subseteq k` with $`k / K` Galois contains the field of moduli, the field of moduli
is the smallest field of definition among the subfields over which $`k` is Galois
({forward}`TauCeti.AlgebraicBelyiPair.IsoClass.isDefinedOver_iff_fieldOfModuli_le`).

Rigidity is what makes the family $`(f_{\sigma})` a cocycle. When $`X` has nontrivial automorphisms,
the isomorphisms $`f_{\sigma}` are determined only up to them, a cocycle need not exist, and there
are Belyi pairs that are not defined over their field of moduli. The model need not be a map from
the projective line over the smaller field, even in genus zero: a Belyi pair over $`K` is a function
field over $`K`, which can be the function field of a conic without a rational point.

## Main definitions

* {forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.ofSubsingleton`: the continuous descent datum of
  a rigid pair whose class is fixed by $`\operatorname{Gal}(L/K)`.

## Main results

* {forward}`TauCeti.AlgebraicBelyiPair.nonempty_model_of_subsingleton`: a rigid pair over $`L` whose
  class is fixed by $`\operatorname{Gal}(L/K)` has a model over $`K`, for any Galois extension
  $`L / K` of characteristic zero.
* {forward}`TauCeti.AlgebraicBelyiPair.IsoClass.isDefinedOver_of_fixingSubgroup_le`: a rigid pair
  over $`k` is defined over every subfield $`K` with $`k / K` Galois whose automorphism group fixes
  its class.
* {forward}`TauCeti.AlgebraicBelyiPair.IsoClass.isDefinedOver_fieldOfModuli`: over any algebraic
  extension $`k` of $`\mathbb{Q}` (such as {lean}`AlgebraicClosure ℚ` or any finite extension of
  $`\mathbb{Q}`), a rigid pair is defined over its field of moduli.
* {forward}`TauCeti.AlgebraicBelyiPair.IsoClass.isDefinedOver_iff_fieldOfModuli_le`: over any
  algebraic extension of $`\mathbb{Q}`, a rigid pair is defined over a subfield over which the
  extension is Galois if and only if that subfield contains its field of moduli.

## References

* A. Weil, _The field of definition of a variety_, American Journal of Mathematics 78 (1956),
  509–524.
* J.-M. Couveignes, _Calcul et rationalité de fonctions de Belyi en genre 0_, Annales de
  l'Institut Fourier 44 (1994), Théorème 3 (critère de Weil) and Théorème 8.
* B. Köck, _Belyi's theorem revisited_, Beiträge zur Algebra und Geometrie 45 (2004), 253–265,
  (1.9) Theorem.
-/

public section

universe u

namespace TauCeti

namespace AlgebraicBelyiPair

variable {K L : Type u} [Field K] [Field L] [CharZero L] [Algebra K L] {X : AlgebraicBelyiPair L}

/-- Isomorphisms from conjugates onto a rigid pair compose: the isomorphism from the conjugate along
{lean}`ρ₂` followed by {lean}`ρ₁` is the one from the conjugate along {lean}`ρ₂`, conjugated along
{lean}`ρ₁`, then followed by the one from the conjugate along {lean}`ρ₁`. -/
private theorem apply_conjRingEquiv_eq_of_subsingleton [Subsingleton (X ≃ₐ[RatFunc L] X)]
    {ρ₁ ρ₂ ρ : L ≃+* L} (hρ : ρ₂.trans ρ₁ = ρ) (f₁ : X.conj ρ₁ ≃ₐ[RatFunc L] X)
    (f₂ : X.conj ρ₂ ≃ₐ[RatFunc L] X) (f : X.conj ρ ≃ₐ[RatFunc L] X) (x : X) :
    f (conjRingEquiv ρ X x) = f₁ (conjRingEquiv ρ₁ X (f₂ (conjRingEquiv ρ₂ X x))) := by
  subst hρ
  have := AlgEquiv.subsingleton_of_subsingleton_aut (R := RatFunc L)
    (A := X.conj (ρ₂.trans ρ₁)) (B := X)
  rw [Subsingleton.elim f ((conjTrans ρ₂ X ρ₁).symm.trans ((conjAlgEquiv ρ₁ f₂).trans f₁)),
    ← conjTrans_conjRingEquiv ρ₂ X ρ₁ x]
  simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, conjAlgEquiv_conjRingEquiv]

variable (K) in
/-- *The descent datum of a rigid pair.* If an algebraic Belyi pair {lean}`X` over {lean}`L` has no
nontrivial automorphisms and each $`\sigma \in \operatorname{Gal}(L/K)` fixes its isomorphism class,
then the isomorphisms $`f_{\sigma} : X^{\sigma} \simeq X` are unique, so they satisfy the cocycle
condition and form a descent datum. -/
noncomputable def DescentDatum.ofSubsingleton [Subsingleton (X ≃ₐ[RatFunc L] X)]
    (h : ∀ σ : L ≃ₐ[K] L, Nonempty (X.conj (σ : L ≃+* L) ≃ₐ[RatFunc L] X)) : DescentDatum K X where
  iso σ := (h σ).some
  iso_mul σ τ :=
    apply_conjRingEquiv_eq_of_subsingleton (AlgEquiv.toRingEquiv_mul σ τ).symm _ _ _

/-- Over an algebraic extension $`L / K`, the descent datum of a rigid pair is automatically
continuous: {lean}`X` admits a model $`M_0` over a finite intermediate extension $`E_0 / K`, and
uniqueness of isomorphisms onto {lean}`X` forces $`f_{\sigma}` to agree with
{name}`TauCeti.AlgebraicBelyiPair.Model.conjAlgEquiv` of M₀ on the open subgroup
$`\operatorname{Gal}(L/E_0)`, which fixes $`M_0` pointwise. -/
instance [Algebra.IsAlgebraic K L] [Subsingleton (X ≃ₐ[RatFunc L] X)]
    (h : ∀ σ : L ≃ₐ[K] L, Nonempty (X.conj (σ : L ≃+* L) ≃ₐ[RatFunc L] X)) :
    (DescentDatum.ofSubsingleton K h).IsContinuous := by
  obtain ⟨E₀, hE₀_fin, ⟨M₀⟩⟩ := X.exists_finiteDimensional_model K
  have : Algebra.IsAlgebraic E₀ L := .tower_top (K := K) E₀
  refine DescentDatum.IsContinuous.of_openSubgroup_fixes_embedding
    (DescentDatum.ofSubsingleton K h) M₀ E₀.fixingSubgroup_isOpen fun σ hσ y ↦ ?_
  let σ' : L ≃ₐ[E₀] L := AlgEquiv.ofCommutes (e := (σ : L ≃+* L))
    fun c ↦ (IntermediateField.mem_fixingSubgroup_iff E₀ σ).mp hσ c c.property
  have : Subsingleton (X.conj (σ : L ≃+* L) ≃ₐ[RatFunc L] X) :=
    AlgEquiv.subsingleton_of_subsingleton_aut
  rw [Subsingleton.elim ((DescentDatum.ofSubsingleton K h).iso σ) (M₀.conjAlgEquiv σ')]
  exact (M₀.conjAlgEquiv_conjRingEquiv σ' (M₀.embedding y)).trans
    (M₀.baseChangeAut_embedding σ' y)

/-- *Rigid pairs descend.* Let $`L / K` be a Galois extension of fields of characteristic zero. If
an algebraic Belyi pair {lean}`X` over {lean}`L` has no nontrivial automorphisms and each
$`\sigma \in \operatorname{Gal}(L/K)` fixes its isomorphism class, then {lean}`X` has a model over
{lean}`K`. -/
theorem nonempty_model_of_subsingleton [CharZero K] [IsGalois K L]
    [Subsingleton (X ≃ₐ[RatFunc L] X)]
    (h : ∀ σ : L ≃ₐ[K] L, Nonempty (X.conj (σ : L ≃+* L) ≃ₐ[RatFunc L] X)) :
    Nonempty (Model K X) := by
  let : Algebra K X := ((algebraMap L X).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L X := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨(DescentDatum.ofSubsingleton K h).model⟩

namespace IsoClass

variable {k : Type u} [Field k] [CharZero k] {X : AlgebraicBelyiPair k}
  [Subsingleton (X ≃ₐ[RatFunc k] X)]

/-- *Rigid pairs are defined over fields fixing their class.* If an algebraic Belyi pair {lean}`X`
over {lean}`k` has no nontrivial automorphisms, then its class is defined over every subfield
{lean}`K` of {lean}`k` with $`k / K` Galois such that the automorphisms of {lean}`k` fixing
{lean}`K` fix the class. -/
theorem isDefinedOver_of_fixingSubgroup_le {K : IntermediateField ℚ k} [IsGalois K k]
    (h : K.fixingSubgroup ≤ MulAction.stabilizer (k ≃ₐ[ℚ] k) (mk X)) :
    (mk X).IsDefinedOver K :=
  isDefinedOver_mk_iff.mpr <| nonempty_model_of_subsingleton fun σ ↦ by
    have hσ : σ.restrictScalars ℚ ∈ K.fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff K _).mpr fun x hx ↦ σ.commutes ⟨x, hx⟩
    -- `σ.restrictScalars ℚ` has the ring automorphism of `σ`
    -- (`AlgEquiv.toRingEquiv_restrictScalars` is `rfl`), so the conjugates agree.
    exact smul_mk_eq_mk_iff.mp (h hσ)

variable [Algebra.IsAlgebraic ℚ k]

/-- *A rigid pair is defined over its field of moduli.* Over any algebraic extension {lean}`k` of
$`\mathbb{Q}` — such as {lean}`AlgebraicClosure ℚ`, any Galois extension of $`\mathbb{Q}`, or any
finite extension of $`\mathbb{Q}` — an algebraic Belyi pair with no nontrivial automorphisms is
defined over its field of moduli. -/
theorem isDefinedOver_fieldOfModuli :
    (mk X).IsDefinedOver (mk X).fieldOfModuli :=
  isDefinedOver_of_fixingSubgroup_le (fixingSubgroup_fieldOfModuli _).le

/-- *The field of moduli of a rigid pair is its smallest field of definition over which {lean}`k` is
Galois.* Over an algebraic extension {lean}`k` of $`\mathbb{Q}`, an algebraic Belyi pair with no
nontrivial automorphisms is defined over a subfield {lean}`K` of {lean}`k` over which {lean}`k` is
Galois (in particular, over any subfield of {lean}`AlgebraicClosure ℚ`) if and only if {lean}`K`
contains its field of moduli. -/
theorem isDefinedOver_iff_fieldOfModuli_le {K : IntermediateField ℚ k} [IsGalois K k] :
    (mk X).IsDefinedOver K ↔ (mk X).fieldOfModuli ≤ K :=
  ⟨IsDefinedOver.fieldOfModuli_le, fun hK ↦ isDefinedOver_of_fixingSubgroup_le <|
    (IntermediateField.fixingSubgroup_antitone hK).trans
      (fixingSubgroup_fieldOfModuli _).le⟩

end IsoClass

end AlgebraicBelyiPair

end TauCeti
