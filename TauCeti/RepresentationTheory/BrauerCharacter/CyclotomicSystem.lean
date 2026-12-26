/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Completion
public import TauCeti.RepresentationTheory.BrauerCharacter.Lattice
import scripts.DocRoles

set_option doc.verso true

/-!
# Brauer characters at the cyclotomic $`p`-modular system

Let $`F = \mathbb{Q}(\operatorname{complexRoot}(e)) \subseteq \mathbb{C}` and let $`v` be a finite
place of $`F`, with completion $`F_v`, valuation ring $`O` and residue field $`k`. For $`m \mid e`
invertible in $`O`, Brauer characters over $`k` are read in $`\mathbb{C}` through the root bijection
of the system {name}`TauCeti.Cyclotomic.residueRootsOfUnityEquivComplex` applied to $`v` and the
hypotheses hm and hmv, from the $`m`-th roots of unity of $`k` to those of $`\mathbb{C}`. It sends
the reduction of an $`m`-th root of unity $`x` of $`\mathcal{O} F` to $`x` read in $`\mathbb{C}`
({name}`TauCeti.Cyclotomic.residueRootsOfUnityEquivComplex_residue`). With $`m = e'`, the part of
$`e` prime to $`p`, it is the default identification under which Brauer characters over $`k` are
read.

For a $`G`-stable lattice $`M` over $`O` and a $`p`-regular element $`g` whose order divides $`m`,
the Brauer character of the reduction $`k \otimes_{O} M` at $`g` is the ordinary character
$`\operatorname{tr}(g \mid M)`, an element of $`O`, read in $`\mathbb{C}` through $`F`: there is
$`c \in F` mapping to $`\operatorname{tr}(g \mid M)` in $`F_v`, and the Brauer character is
$`c \in \mathbb{C}` ({forward}`TauCeti.Cyclotomic.exists_brauerCharacter_baseChange_eq`).

## Main results

* {forward}`TauCeti.Cyclotomic.exists_brauerCharacter_baseChange_eq`: Brauer characters of
  reductions of lattices are the ordinary characters read in $`\mathbb{C}` through $`F`.

## References

* P. Webb, _A Course in Finite Group Representation Theory_, Cambridge Studies in Advanced
  Mathematics 161, Cambridge University Press, 2016, Lemma 10.1.1, p. 170, and Proposition 10.1.3,
  pp. 170–171.
-/

public section

noncomputable section

open IsDedekindDomain NumberField IsLocalRing HeightOneSpectrum

namespace TauCeti.Cyclotomic

variable {e : ℕ} [NeZero e] (v : HeightOneSpectrum (𝓞 (complexField e))) {m : ℕ} [NeZero m]

local notation "F" => complexField e
local notation "O" => v.adicCompletionIntegers (complexField e)
local notation "Fv" => v.adicCompletion (complexField e)

/-- *Brauer characters of reductions of lattices at the cyclotomic system.* Let {lean}`σ` be a
representation of {lean}`G` on a finite free $`O`-module {lean}`M` (a {lean}`G`-stable lattice), and
let {lean}`g` be a {lean}`p`-regular element whose order divides {lean}`m`. Then the ordinary
character $`tr(\sigma(g))` comes from an element $`c` of $`F`, and the Brauer character of the
reduction $`k \otimes_{O} M` at {lean}`g`, read through the root bijection of the system, is $`c` in
$`\mathbb{C}`. -/
theorem exists_brauerCharacter_baseChange_eq {G M : Type*} [Monoid G] [AddCommGroup M]
    [Module O M] [Module.Free O M] [Module.Finite O M] (σ : Representation O G M) (p : ℕ)
    (hm : m ∣ e) (hmv : (m : 𝓞 F) ∉ v.asIdeal) {g : G} (hg : p.Coprime (orderOf g))
    (hgm : orderOf g ∣ m) :
    ∃ c : F, algebraMap F Fv c = algebraMap O Fv (LinearMap.trace O M (σ g)) ∧
      (σ.baseChange (ResidueField O)).brauerCharacter p
        (residueRootsOfUnityEquivComplex v hm hmv) g = (c : ℂ) := by
  have := hasEnoughRootsOfUnity_adicCompletionIntegers_of_dvd v hm
  refine ⟨(σ.baseChange (ResidueField O)).brauerCharacter p
    (residueRootsOfUnityEquivField v hm hmv) g, ?_, ?_⟩
  · -- Read in `F_v`, the Brauer character with values in `F` is the one with values in `F_v`,
    -- which is the trace.
    rw [← Representation.brauerCharacter_eq_map p _ _ (algebraMap F Fv)
      (residueRootsOfUnityEquivAdicCompletion v hm hmv)
      (fun ζ ↦ (algebraMap_residueRootsOfUnityEquivField v hm hmv ζ).symm) g,
      Representation.brauerCharacter_baseChange_eq_character p _ σ (algebraMap O Fv)
        (fun x hx ↦ ?_) hg hgm]
    rw [TauCeti.rootsOfUnityLift_of_pow_eq_one _
      (by rw [← map_pow, hx, map_one] : (algebraMap O (ResidueField O) x) ^ m = 1),
      IsLocalRing.ResidueField.algebraMap_eq, residueRootsOfUnityEquivAdicCompletion_residue v hm
        hmv hx]
  · -- Read in `ℂ`, the Brauer character with values in `F` is the one for the root bijection.
    exact Representation.brauerCharacter_eq_map p _ _ (complexField e).val.toRingHom _
      (coe_residueRootsOfUnityEquivComplex v hm hmv) g

end TauCeti.Cyclotomic
