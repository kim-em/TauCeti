/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Ideal.ArtinMap
public import TauCeti.RingTheory.FractionalIdeal.RelNorm
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of base field for the ideal-theoretic Artin map

Let $`F` be a number field, $`H / F` a finite abelian extension and $`K / F` a finite extension.
Their compositum $`L = H K` is presented abstractly: $`L` is a Galois extension of $`K` containing
$`H`, over $`F`, such that restriction $`\sigma \mapsto \sigma|_H` is injective on
$`\operatorname{Gal}(L/K)`. That restriction is Mathlib's
{name}`IntermediateField.restrictRestrictAlgEquivMapHom` applied to $`F`, $`H`, $`K`, $`L`, a group
homomorphism $`\operatorname{Gal}(L/K) \to \operatorname{Gal}(H/F)`, and
{name}`IntermediateField.restrictRestrictAlgEquivMapHom_injective` gives its injectivity when $`H`
and $`K` are intermediate fields of a common extension whose supremum is everything.

Let $`S` be a finite set of primes of $`\mathcal{O} F` outside which $`H / F` is unramified, and
$`T` a finite set of primes of $`\mathcal{O} K` containing every prime over a prime of $`S`. Then:

* $`L / K` is abelian and unramified at every prime outside $`T`, so the Artin map
  $`\operatorname{artinHomAway}(T)` of $`L / K` is defined; neither is assumed. A prime of
  $`\mathcal{O} L` is unramified over $`\mathcal{O} K` as soon as the prime below it in
  $`\mathcal{O} H` is unramified over $`\mathcal{O} F`, because restriction carries inertia into
  inertia and is injective;
* for every fractional ideal $`\mathfrak{a}` of $`K` away from $`T`,

  ```
  (artinHomAway T (L/K) 𝔞)|_H = artinHomAway S (H/F) (N_{K/F} 𝔞),
  ```

  where $`N_{K/F}` is the relative norm of fractional ideals {name}`FractionalIdeal.relNorm`.

Nothing is assumed of $`K / F`: it need not be Galois, and primes of $`K` outside $`T` may ramify
over $`F`. Taking for $`T` exactly the primes over $`S` gives the classical statement.

The identity reduces to a prime $`\mathfrak{P}` of $`K` outside $`T`, over $`\mathfrak{p}` in $`F`
with residue degree $`f`, whose norm is $`\mathfrak{p}^f`. An arithmetic Frobenius of $`L / K` at a
prime $`Q` over $`\mathfrak{P}` acts on the residues of $`\mathcal{O} L` modulo $`Q` as the power
$`N\mathfrak{p}^f`, so its restriction to $`H` acts on the residues of $`\mathcal{O} H` modulo
$`Q \cap \mathcal{O} H` as the $`f`-th power of a Frobenius of $`H / F` does; since $`H / F` is
unramified there, the two automorphisms agree
({name}`NumberField.restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg`).

The two facts about restriction used here, transfer of unramifiedness
({name}`NumberField.isUnramifiedAt_of_injective_restrictRestrictAlgEquivMapHom`) and the Frobenius
power, live in {module}`TauCeti.NumberTheory.NumberField.Frobenius.Restriction`.

## Main results

* {forward}`TauCeti.NumberFieldArithmetic.isUnramifiedAway_of_injective_restrictRestrictAlgEquivMapHom`:
  $`L / K` is unramified outside $`T`.
* {forward}`TauCeti.NumberFieldArithmetic.restrictRestrictAlgEquivMapHom_comp_artinHomAway`: the
  Artin map of $`L / K` restricts to the Artin map of $`H / F` composed with the relative norm;
  {forward}`TauCeti.NumberFieldArithmetic.restrictRestrictAlgEquivMapHom_artinHomAway` is its
  pointwise form.

## References

* J. S. Milne, _Class Field Theory_, v4.03, Chapter V, Proposition 3.3, which treats the case
  $`K \subseteq H`; the residue-degree argument given there is the one used here for the compositum.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField
open scoped NumberField nonZeroDivisors

namespace TauCeti.NumberFieldArithmetic

variable {F K H L : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field H] [NumberField H] [Field L] [NumberField L]
  [Algebra F K] [Algebra F H] [Algebra F L] [Algebra K L] [Algebra H L]
  [IsScalarTower F K L] [IsScalarTower F H L] [IsGalois F H] [IsGalois K L]
  (hinj : Function.Injective (restrictRestrictAlgEquivMapHom F H K L))
  (hab : ∀ σ τ : H ≃ₐ[F] H, Commute σ τ)
  {S : Finset (HeightOneSpectrum (𝓞 F))}
  (hur : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
    ∀ (Q : Ideal (𝓞 H)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 F) Q)
  {T : Finset (HeightOneSpectrum (𝓞 K))}
  (hST : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) ∈ S → w ∈ T)

omit [NumberField F] [NumberField K] in
include hinj hur hST in
/-- *The compositum is unramified over {lean}`K` outside {lean}`T`.* If $`H / F` is unramified
outside {lean}`S`, restriction $`\operatorname{Gal}(L/K) \to \operatorname{Gal}(H/F)` is injective,
and {lean}`T` contains every prime of {lean}`𝓞 K` over a prime of {lean}`S`, then $`L / K` is
unramified at every prime of {lean}`𝓞 L` over a prime of {lean}`𝓞 K` outside {lean}`T`. This is the
hypothesis under which $`\operatorname{artinHomAway}(T)` is defined for $`L / K`. -/
theorem isUnramifiedAway_of_injective_restrictRestrictAlgEquivMapHom :
    ∀ w : HeightOneSpectrum (𝓞 K), w ∉ T →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver w.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q := by
  intro w hw Q _ _
  have : (Q.under (𝓞 H)).LiesOver (w.under (𝓞 F)).asIdeal := by rw [under_asIdeal]; infer_instance
  have := hur _ (fun h ↦ hw (hST w h)) (Q.under (𝓞 H))
  exact NumberField.isUnramifiedAt_of_injective_restrictRestrictAlgEquivMapHom hinj Q

/-- *Change of base field for the Artin map.* Let $`H / F` be a finite abelian extension of number
fields, unramified outside {lean}`S`, and $`L \supseteq H` a Galois extension of a finite extension
$`K / F` such that restriction $`\operatorname{Gal}(L/K) \to \operatorname{Gal}(H/F)` is injective,
as for the compositum $`L = H K`. Let {lean}`T` contain every prime of {lean}`𝓞 K` over a prime of
{lean}`S`. Then for every fractional ideal $`\mathfrak{a}` of {lean}`K` away from {lean}`T`, the
restriction to {lean}`H` of the Artin symbol of $`\mathfrak{a}` in $`L / K` is the Artin symbol in
$`H / F` of the relative norm $`N_{K/F} \mathfrak{a}`.

The commutativity and unramifiedness hypotheses for $`L / K` are derived from those for $`H / F`. -/
theorem restrictRestrictAlgEquivMapHom_comp_artinHomAway :
    (restrictRestrictAlgEquivMapHom F H K L).comp
        (artinHomAway (L := L) (fun _ _ ↦ (hab _ _).of_map hinj) T
          (isUnramifiedAway_of_injective_restrictRestrictAlgEquivMapHom hinj hur hST)) =
      (artinHomAway (L := H) hab S hur).comp (idealsAwayRelNorm F hST) := by
  refine idealsAway_hom_ext fun I w hw hI ↦ ?_
  have hv : w.under (𝓞 F) ∉ S := fun h ↦ hw (hST w h)
  -- A Frobenius `σ` of `L / K` at a prime `Q` over `w`, and a Frobenius `τ` of `H / F` at
  -- `Q ∩ 𝓞 H`, which lies over the prime `w ∩ 𝓞 F` outside `S`.
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 L)))
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q)
  have : (Q.under (𝓞 H)).LiesOver (w.under (𝓞 F)).asIdeal := by rw [under_asIdeal]; infer_instance
  have := hur _ hv (Q.under (𝓞 H))
  obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt F (Q.under (𝓞 H))
    (Ideal.ne_bot_of_liesOver_of_ne_bot (w.under (𝓞 F)).ne_bot _)
  -- The norm of `w` is `(w ∩ 𝓞 F) ^ f`.
  let J : idealsAway F S := ⟨(w.under (𝓞 F)).unitOfPrime F,
    (idealsAway_eq_closure_primes S).ge
      (Subgroup.subset_closure ⟨_, hv, coe_unitOfPrime _ _⟩)⟩
  have hIw : (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = w.unitOfPrime K :=
    Units.ext (hI.trans (coe_unitOfPrime w K).symm)
  have hN : idealsAwayRelNorm F hST I = J ^ w.asIdeal.inertiaDeg (𝓞 F) := Subtype.ext <| by
    rw [coe_idealsAwayRelNorm, hIw, FractionalIdeal.relNorm_unitOfPrime_eq_pow,
      SubgroupClass.coe_pow]
  have hQw : Q.under (𝓞 K) = w.asIdeal := (Ideal.over_def Q w.asIdeal).symm
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hN, map_pow,
    artinHomAway_apply_prime _ T _ I w hI Q σ hσ,
    artinHomAway_apply_prime hab S hur J _ (coe_unitOfPrime _ _) (Q.under (𝓞 H)) τ hτ,
    NumberField.restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg hσ hτ, hQw]

/-- *Change of base field for the Artin map, pointwise.* For a fractional ideal $`\mathfrak{a}` of
{lean}`K` away from {lean}`T`,
$`\operatorname{artinHomAway}_T(L/K)(\mathfrak{a})|_H = \operatorname{artinHomAway}_S(H/F)(N_{K/F} \mathfrak{a})`;
see {name}`TauCeti.NumberFieldArithmetic.restrictRestrictAlgEquivMapHom_comp_artinHomAway`. -/
theorem restrictRestrictAlgEquivMapHom_artinHomAway (I : idealsAway K T) :
    restrictRestrictAlgEquivMapHom F H K L
        (artinHomAway (L := L) (fun _ _ ↦ (hab _ _).of_map hinj) T
          (isUnramifiedAway_of_injective_restrictRestrictAlgEquivMapHom hinj hur hST) I) =
      artinHomAway (L := H) hab S hur (idealsAwayRelNorm F hST I) :=
  DFunLike.congr_fun (restrictRestrictAlgEquivMapHom_comp_artinHomAway hinj hab hur hST) I

end TauCeti.NumberFieldArithmetic
