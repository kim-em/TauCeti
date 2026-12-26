/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Cyclotomic.Completion
public import TauCeti.RingTheory.RootsOfUnity.Henselian
import scripts.DocRoles

set_option doc.verso true

/-!
# The splitting modular system at a place of a cyclotomic field

Let $`e` be a nonzero natural number, $`\mathcal{l}` a prime and {forward_lean}`e' = ordCompl[ℓ] e`
the part of $`e` prime to $`\mathcal{l}`. Let
$`F = \mathbb{Q}(\operatorname{complexRoot}(e)) \subseteq \mathbb{C}` and let $`v` be a finite place
of $`F` over $`\mathcal{l}`. Write $`K = F_v` for the completion at $`v`, $`O` for its valuation
ring and $`k_0 = \operatorname{ResidueField}(O)` for its residue field.

The triple $`(K, O, k_0)` is a splitting $`\mathcal{l}`-modular system at the exponent $`e`: $`O` is
a complete discrete valuation ring with fraction field $`K` of characteristic zero and residue field
$`k_0` of characteristic $`\mathcal{l}` (these are instances, together with
{forward (full := TauCeti.Cyclotomic.IsSplittingModularSystem.charP_residueField)}`IsSplittingModularSystem.charP_residueField`
below), $`K` contains a primitive $`e`-th root of unity, the residue field $`k_0` is generated over
its prime field by the reduction of
{forward_lean (ns := TauCeti.Cyclotomic.IsSplittingModularSystem)}`complexRoot e'`, reduction modulo
the maximal ideal of $`O` is a bijection from the $`e'`-th roots of unity of $`O` onto those of
$`k_0`, and $`K` splits every finite group whose exponent divides $`e`. Applied with
$`e = \operatorname{exponent}(\Delta)` for a finite group $`\Delta`, this is the splitting
$`\mathcal{l}`-modular system for $`\Delta`: every subgroup, centralizer and quotient of $`\Delta`
has exponent dividing $`e`, so the one system at $`v` splits them all.

Splitting is asserted over $`K` only. That the residue field $`k_0` also splits $`\Delta` and its
subgroups is a separate step and is not part of this bundle.

This file bundles these properties, each proved elsewhere for the completion of a cyclotomic field,
into the single package {forward}`TauCeti.Cyclotomic.IsSplittingModularSystem`, with
{forward}`TauCeti.Cyclotomic.isSplittingModularSystem` producing it at every place over
$`\mathcal{l}`.

## References

* Peter Webb, _A Course in Finite Group Representation Theory_, Section 9.4, p. 148, for
  $`p`-modular systems and splitting systems, and Lemma 10.1.1, p. 170, for the bijection of
  roots of unity.
-/

public section

open IsDedekindDomain NumberField IsLocalRing CategoryTheory

namespace TauCeti.Cyclotomic

variable {e : ℕ} [NeZero e]
  (v : HeightOneSpectrum (𝓞 (complexField e)))

local notation "F" => complexField e
local notation "O" => v.adicCompletionIntegers (complexField e)

/-- *The splitting {lean}`ℓ`-modular system at the exponent {lean}`e` at a place {lean}`v` over
{lean}`ℓ`.*

Let {forward_lean}`e' = ordCompl[ℓ] e` be the part of {lean}`e` prime to {lean}`ℓ`,
$`F = \mathbb{Q}(\operatorname{complexRoot}(e)) \subseteq \mathbb{C}`, $`K = F_v` the completion of
$`F` at {lean}`v`, $`O` its valuation ring and $`k_0` its residue field. The bundled data say that
$`(K, O, k_0)` is a splitting {lean}`ℓ`-modular system at the exponent {lean}`e`:

* $`k_0` has characteristic {lean}`ℓ`;
* $`K` contains the primitive {lean}`e`-th root of unity {lean}`complexRoot e`, under the canonical
  map $`F \to K`;
* $`k_0` is generated, as a ring, by the reduction of {forward_lean}`complexRoot e'`; since the
  prime ring of $`k_0` is its prime field $`\mathbb{F}_{\mathcal{l}}`, this says $`k_0` is generated
  over $`\mathbb{F}_{\mathcal{l}}` by that reduction;
* reduction modulo the maximal ideal of $`O` is a bijection from the $`e'`-th roots of unity
  of $`O` onto those of $`k_0`, multiplicative and compatible with powers, as the reduction
  map {name}`TauCeti.rootsOfUnityResidue` is a monoid homomorphism;
* $`K` splits every finite group $`G` whose exponent divides {lean}`e`: every simple representation
  of $`G` over an algebraically closed extension $`L` of $`K` is the scalar extension of an
  absolutely irreducible representation of $`G` over $`K`. For a finite group $`\Delta` with
  {lean}`∀ (Δ : Type) [Group Δ], e = Monoid.exponent Δ` this covers every subgroup, centralizer and
  quotient of $`\Delta`, whose exponents all divide {lean}`e`.

Splitting is asserted over $`K` only; that $`k_0` also splits the groups in question is a
separate step and is not claimed here.

The remaining axioms of a modular system are instances for the completion: $`O` is a
complete discrete valuation ring ({name}`IsDiscreteValuationRing` and {name}`IsAdicComplete`
instances), its fraction field is $`K`, and $`K` has characteristic zero. -/
structure IsSplittingModularSystem (ℓ : ℕ) : Prop where
  /-- The residue field $`k_0` of the system has characteristic {lean}`ℓ`. -/
  charP_residueField : CharP (ResidueField O) ℓ
  /-- The completion $`K` contains the primitive {lean}`e`-th root of unity {lean}`complexRoot e`.
-/
  isPrimitiveRoot_embedding_zeta :
    IsPrimitiveRoot (FinitePlace.embedding v (complexField.zeta e)) e
  /-- The residue field $`k_0` is generated by the reduction of {forward_lean}`complexRoot e'`,
  where {forward_lean}`e' = ordCompl[ℓ] e` is the part of {lean}`e` prime to {lean}`ℓ` and
  {forward_lean}`complexRoot e'` is the algebraic integer
  {lean}`complexField.zetaInteger e ^ ordProj[ℓ] e`. -/
  closure_residue_zetaInteger_pow_ordProj_eq_top :
    Subring.closure
      {residue O (algebraMap (𝓞 F) O
        (complexField.zetaInteger e ^ ordProj[ℓ] e))} = ⊤
  /-- Reduction modulo the maximal ideal of $`O` is a bijection from the $`e'`-th roots of
  unity of $`O` onto those of the residue field $`k_0`. -/
  rootsOfUnityResidue_bijective :
    Function.Bijective (TauCeti.rootsOfUnityResidue (R := O) (ordCompl[ℓ] e))
  /-- The completion $`K` splits every finite group whose exponent divides {lean}`e`. -/
  splits_of_exponent_dvd : ∀ {G : Type*} [Group G] [Finite G],
    Monoid.exponent G ∣ e →
    ∀ {L : Type} [Field L] [IsAlgClosed L]
      [Algebra (v.adicCompletion (complexField e)) L]
      (W : FDRep L G) [CategoryTheory.Simple W],
      ∃ V : FDRep (v.adicCompletion (complexField e)) G,
        CategoryTheory.Simple V ∧
          Module.finrank (v.adicCompletion (complexField e)) (V ⟶ V) = 1 ∧
            Nonempty (FDRep.of (Representation.baseChange L V.ρ) ≅ W)

/-- *The completion of $`\mathbb{Q}(\zeta_e)` at a place over {lean}`ℓ` is a splitting
{lean}`ℓ`-modular system at the exponent {lean}`e`*: the residue field of the completion has
characteristic {lean}`ℓ`, the completion contains a primitive {lean}`e`-th root of unity, its
residue field is generated by the reduction of {forward_lean}`complexRoot e'`, reduction is a
bijection on $`e'`-th roots of unity, and the completion splits every finite group of exponent
dividing {lean}`e`. -/
theorem isSplittingModularSystem {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : (ℓ : 𝓞 (complexField e)) ∈ v.asIdeal) :
    IsSplittingModularSystem v ℓ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact v.charP_residueField_adicCompletionIntegers (K := F) ℓ hℓ
  · exact isPrimitiveRoot_embedding_zeta v
  · exact closure_residue_zetaInteger_pow_ordProj_eq_top v ℓ hℓ
  · exact rootsOfUnityResidue_bijective
      (v.isUnit_natCast_adicCompletionIntegers (K := F) ℓ hℓ
        (Nat.not_dvd_ordCompl Fact.out (NeZero.ne e)))
  · intro G _ _ hG L _ _ _ W _
    exact exists_simple_nonempty_iso_baseChange_adicCompletion v hG W

end TauCeti.Cyclotomic
