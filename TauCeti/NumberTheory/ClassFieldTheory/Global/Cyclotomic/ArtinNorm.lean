/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Range
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Cyclotomic
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Units
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.NumberField.Global.Places.Semilocal
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.DedekindDomain.SelmerGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The cyclotomic character of local Artin symbols along the norm

Let $`L/K` be an extension of number fields, $`p` a prime and $`x \in L^x`. At every place $`w` of
$`L` the local Artin symbol $`\operatorname{Art}_w(x)` of the image of $`x` in the completion $`L_w`
acts on the roots of unity of $`p`-power order through the $`p`-adic cyclotomic character
$`\chi_p = \operatorname{abelianizedLocalCyclotomicCharacter}(p, L_w)`. This file proves that these
values are carried to $`K` by the norm, place by place and then globally:

```
∏_{w ∣ v} χ_p(Art_w(x)) = χ_p(Art_v(N_{L/K} x))      for every place v of K,
∏_w χ_p(Art_w(x))       = ∏_v χ_p(Art_v(N_{L/K} x)),
```

the second over the finite and over the infinite places separately. Since the action of a Galois
automorphism on the $`m`-th roots of unity is read off from its $`p`-adic cyclotomic characters for
the primes $`p \mid m`, this transfers the product formula $`\prod_v \operatorname{Art}_v(a) = 1`
for the local Artin symbols on the cyclotomic extensions $`K(\mu_m)/K` from $`N_{L/K} x` to $`x`.
Taking $`K = \mathbb{Q}`, this reduces the product formula for the cyclotomic extensions of every
number field to the one over $`\mathbb{Q}`, where the local symbols are explicit; that product
formula is the input from which the sum of the local invariants of a global Brauer class is shown to
vanish.

At a finite place $`v` the identity is the local norm functoriality
{name}`TauCeti.ClassFieldTheory.abelianizedLocalCyclotomicCharacter_artinMap_norm` at each
$`w \mid v`, combined with the factorization $`N_{L/K}(x) = \prod_{w \mid v} N_{L_w/K_v}(x)` in
$`K_v` ({name}`IsDedekindDomain.HeightOneSpectrum.algebraMap_norm_eq_prod_norm_adicCompletion`); at
an infinite place it is the archimedean norm functoriality
{name}`TauCeti.ClassFieldTheory.infiniteArtinAt_norm` with the archimedean factorization
{name}`TauCeti.GlobalNumberFields.algebraMap_norm_eq_prod_norm_infiniteCompletion`. The global
finite identity regroups the places of $`L` by the place below. This needs the finiteness of the
support of $`w \mapsto \chi_p(\operatorname{Art}_w(x))`: at a place not above $`p` where $`x` is a
unit, the unramified formula $`\chi_p(\operatorname{Art}_w(x)) = q_w^{v_w(x)}`
({name}`TauCeti.ClassFieldTheory.abelianizedLocalCyclotomicCharacter_artinMap`) gives $`1`.

The same functoriality controls the Artin symbols of local norms. If $`L` contains a primitive
$`p^n`-th root of unity, every completion $`L_w` does, so
$`\chi_p(\operatorname{Art}_w(u)) \equiv 1 \bmod p^n` for every $`u \in L_w^x`; hence
$`\chi_p(\operatorname{Art}_v(a)) \equiv 1 \bmod p^n` for every local norm $`a` from
$`K_v \otimes_{K} L`, at finite and at infinite places alike.

## Main results

* {forward}`TauCeti.ClassFieldTheory.abelianizedLocalCyclotomicCharacter_artinMap_normUnits_eq_finprod`
  and
  {forward (full := TauCeti.ClassFieldTheory.abelianizedLocalCyclotomicCharacter_infiniteArtinAt_normUnits_eq_finprod)}`abelianizedLocalCyclotomicCharacter_infiniteArtinAt_normUnits_eq_finprod`:
  the value at a place $`v` of $`K` on the norm is the product of the values at the places
  $`w \mid v`.
* {forward}`TauCeti.ClassFieldTheory.abelianizedLocalCyclotomicCharacter_artinMap_mem_unitsPrincipal`
  and
  {forward (full := TauCeti.ClassFieldTheory.abelianizedLocalCyclotomicCharacter_infiniteArtinAt_mem_unitsPrincipal)}`abelianizedLocalCyclotomicCharacter_infiniteArtinAt_mem_unitsPrincipal`:
  if $`L` contains a primitive $`p^n`-th root of unity, the character of the Artin symbol of a local
  norm from $`K_v \otimes_{K} L` lies in $`U^n = 1 + p^n \mathbb{Z}_p`.
* {forward}`TauCeti.ClassFieldTheory.hasFiniteMulSupport_abelianizedLocalCyclotomicCharacter_artinMap`:
  for $`x \in K^x`, $`\chi_p(\operatorname{Art}_v(x)) = 1` at all but finitely many finite places
  $`v`.
* {forward}`TauCeti.ClassFieldTheory.finprod_abelianizedLocalCyclotomicCharacter_artinMap_normUnits`
  and
  {forward (full := TauCeti.ClassFieldTheory.prod_abelianizedLocalCyclotomicCharacter_infiniteArtinAt_normUnits)}`prod_abelianizedLocalCyclotomicCharacter_infiniteArtinAt_normUnits`:
  the products over all finite, respectively all infinite, places agree.

## References

* J. S. Milne, _Class Field Theory_, Chapter VII, Lemma 8.4.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open Function IsDedekindDomain NumberField
open _root_.ValuativeRel
open scoped AdicCompletionExtension TensorProduct
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

variable (p : ℕ) [Fact p.Prime]
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-! ### Place by place -/

/-- *Norm functoriality at a finite place.* For $`x \in L^x` and a finite place {lean}`v` of
{lean}`K`, the {lean}`p`-adic cyclotomic character of the local Artin symbol of $`N_{L/K} x` at
{lean}`v` is the product of those of the local Artin symbols of {lean}`x` at the places of {lean}`L`
above {lean}`v`. -/
theorem abelianizedLocalCyclotomicCharacter_artinMap_normUnits_eq_finprod
    (v : HeightOneSpectrum (𝓞 K)) (x : Lˣ) :
    abelianizedLocalCyclotomicCharacter p (v.adicCompletion K)
        (artinMap (v.adicCompletion K)
          (Units.map (algebraMap K (v.adicCompletion K)) (Algebra.normUnits K x))) =
      ∏ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
        abelianizedLocalCyclotomicCharacter p (w.val.adicCompletion L)
          (artinMap (w.val.adicCompletion L)
            (Units.map (algebraMap L (w.val.adicCompletion L)) x)) := by
  classical
  let _ : Fintype {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} :=
    Fintype.ofFinite _
  -- Each factor is the character of the Artin symbol of the local norm `N_{L_w/K_v} x`.
  have h (w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}) :
      abelianizedLocalCyclotomicCharacter p (w.val.adicCompletion L)
          (artinMap (w.val.adicCompletion L) (Units.map (algebraMap L (w.val.adicCompletion L)) x))
              =
        abelianizedLocalCyclotomicCharacter p (v.adicCompletion K)
          (artinMap (v.adicCompletion K) (Algebra.normUnits (v.adicCompletion K)
            (Units.map (algebraMap L (w.val.adicCompletion L) : L →* w.val.adicCompletion L) x)))
                := by
    have := w.property
    exact abelianizedLocalCyclotomicCharacter_artinMap_norm (v.adicCompletion K) p _
  rw [finprod_eq_prod_of_fintype]
  simp only [h, ← map_prod]
  congr 2
  refine Units.ext ?_
  simp only [Units.coe_prod, Algebra.coe_normUnits, Units.coe_map, MonoidHom.coe_ofClass]
  exact v.algebraMap_norm_eq_prod_norm_adicCompletion (B := 𝓞 L) (x : L)

omit [NumberField K] in
/-- *Norm functoriality at an infinite place.* For $`x \in L^x` and an infinite place {lean}`v` of
{lean}`K`, the {lean}`p`-adic cyclotomic character of the archimedean Artin symbol of $`N_{L/K} x`
at {lean}`v` is the product of those of the archimedean Artin symbols of {lean}`x` at the places of
{lean}`L` above {lean}`v`. -/
theorem abelianizedLocalCyclotomicCharacter_infiniteArtinAt_normUnits_eq_finprod
    (v : InfinitePlace K) (x : Lˣ) :
    abelianizedLocalCyclotomicCharacter p v.Completion
        (infiniteArtinAt v (Units.map (algebraMap K v.Completion) (Algebra.normUnits K x))) =
      ∏ᶠ w : {w : InfinitePlace L // w.LiesOver v},
        abelianizedLocalCyclotomicCharacter p w.val.Completion
          (infiniteArtinAt w.val (Units.map (algebraMap L w.val.Completion) x)) := by
  classical
  -- Each factor is the character of the Artin symbol of the local norm `N_{L_w/K_v} x`.
  have h (w : {w : InfinitePlace L // w.LiesOver v}) :
      abelianizedLocalCyclotomicCharacter p w.val.Completion
          (infiniteArtinAt w.val (Units.map (algebraMap L w.val.Completion) x)) =
        abelianizedLocalCyclotomicCharacter p v.Completion
          (infiniteArtinAt v (Algebra.normUnits v.Completion
            (Units.map (algebraMap L w.val.Completion : L →* w.val.Completion) x))) := by
    have := w.property
    exact abelianizedLocalCyclotomicCharacter_infiniteArtinAt_norm p v w.val _
  rw [finprod_eq_prod_of_fintype]
  simp only [h, ← map_prod]
  congr 2
  refine Units.ext ?_
  simp only [Units.coe_prod, Algebra.coe_normUnits, Units.coe_map, MonoidHom.coe_ofClass]
  exact GlobalNumberFields.algebraMap_norm_eq_prod_norm_infiniteCompletion L v (x : L)

/-! ### Local norms from an extension containing roots of unity -/

/-- *Local norms from an extension containing $`\mu_{p^n}`, at a finite place.* If {lean}`L`
contains a primitive $`p^n`-th root of unity, then for every local norm {lean}`a` from
$`K_v \otimes_{K} L` at a finite place {lean}`v` of {lean}`K`, the {lean}`p`-adic cyclotomic
character of $`\operatorname{Art}_v(a)` is $`\equiv 1 \bmod p^n`. -/
theorem abelianizedLocalCyclotomicCharacter_artinMap_mem_unitsPrincipal {n : ℕ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) (v : HeightOneSpectrum (𝓞 K)) {a : (v.adicCompletion K)ˣ}
    (ha : a ∈ (Algebra.normUnits (v.adicCompletion K) (S := v.adicCompletion K ⊗[K] L)).range) :
    abelianizedLocalCyclotomicCharacter p (v.adicCompletion K)
        (artinMap (v.adicCompletion K) a) ∈ unitsPrincipal p n := by
  classical
  obtain ⟨u, rfl⟩ := (mem_range_normUnits_adicCompletion_iff K L v a).1 ha
  let _ : Fintype {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} :=
    Fintype.ofFinite _
  rw [finprod_eq_prod_of_fintype, map_prod, map_prod]
  refine Subgroup.prod_mem _ fun w _ ↦ ?_
  have := w.property
  rw [← abelianizedLocalCyclotomicCharacter_artinMap_norm (v.adicCompletion K) p (u w)]
  exact abelianizedLocalCyclotomicCharacter_mem_unitsPrincipal
    ⟨_, hζ.map_of_injective (algebraMap L (w.val.adicCompletion L)).injective⟩ _

/-- *Local norms from an extension containing $`\mu_{p^n}`, at an infinite place.* If {lean}`L`
contains a primitive $`p^n`-th root of unity, then for every local norm {lean}`a` from
$`K_v \otimes_{K} L` at an infinite place {lean}`v` of {lean}`K`, the {lean}`p`-adic cyclotomic
character of the archimedean Artin symbol $`\operatorname{Art}_v(a)` is $`\equiv 1 \bmod p^n`. -/
theorem abelianizedLocalCyclotomicCharacter_infiniteArtinAt_mem_unitsPrincipal {n : ℕ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) (v : InfinitePlace K) {a : v.Completionˣ}
    (ha : a ∈ (Algebra.normUnits v.Completion (S := v.Completion ⊗[K] L)).range) :
    abelianizedLocalCyclotomicCharacter p v.Completion (infiniteArtinAt v a) ∈
      unitsPrincipal p n := by
  classical
  obtain ⟨u, rfl⟩ := (mem_range_normUnits_completion_iff K L v a).1 ha
  rw [finprod_eq_prod_of_fintype, map_prod, map_prod]
  refine Subgroup.prod_mem _ fun w _ ↦ ?_
  have := w.property
  rw [← abelianizedLocalCyclotomicCharacter_infiniteArtinAt_norm p v w.val (u w)]
  exact abelianizedLocalCyclotomicCharacter_mem_unitsPrincipal
    ⟨_, hζ.map_of_injective (algebraMap L w.val.Completion).injective⟩ _

/-! ### Over all places -/

/-- For $`x \in K^x`, the {lean}`p`-adic cyclotomic character of the local Artin symbol of {lean}`x`
is $`1` at all but finitely many finite places of {lean}`K`: at a place not above {lean}`p` where
{lean}`x` is a unit, it is $`q^v(x) = 1` for the residue cardinality $`q`. -/
theorem hasFiniteMulSupport_abelianizedLocalCyclotomicCharacter_artinMap (x : Kˣ) :
    HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      abelianizedLocalCyclotomicCharacter p (v.adicCompletion K)
        (artinMap (v.adicCompletion K) (Units.map (algebraMap K (v.adicCompletion K)) x)) := by
  have hp := (Fact.out : p.Prime)
  refine ((HeightOneSpectrum.finite_setOfPred_valuation_ne_one x.ne_zero).union
    (HeightOneSpectrum.finite_setOfPred_valuation_ne_one
      (Nat.cast_ne_zero.2 hp.ne_zero : (p : K) ≠ 0))).subset fun v hv ↦ ?_
  by_contra hvS
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hvS
  refine hv ?_
  dsimp only
  have hval (k : K) : Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k := by
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply]
  -- `p` is a unit of `𝒪[K_v]`, so it is prime to the residue cardinality `q` of `K_v`.
  have hpunit : IsUnit (p : 𝒪[v.adicCompletion K]) := by
    rw [v.isUnit_natCast_integer_adicCompletion_iff, ← HeightOneSpectrum.intValuation_eq_one_iff,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := K)]
    exact_mod_cast hvS.2
  have hcop : p.Coprime (Nat.card 𝓀[v.adicCompletion K]) := by
    let _ := Fintype.ofFinite 𝓀[v.adicCompletion K]
    obtain ⟨n, hℓ, hcard⟩ :=
      FiniteField.card 𝓀[v.adicCompletion K] (ringChar 𝓀[v.adicCompletion K])
    rw [Nat.card_eq_fintype_card, hcard]
    refine Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hℓ).2 fun hpℓ ↦ ?_)
    have h0 : (p : 𝓀[v.adicCompletion K]) = 0 := hpℓ ▸ ringChar.Nat.cast_ringChar
    rw [← map_natCast (IsLocalRing.residue 𝒪[v.adicCompletion K]),
      IsLocalRing.residue_eq_zero_iff] at h0
    exact h0 hpunit
  have hq : IsUnit (Nat.card 𝓀[v.adicCompletion K] : ℤ_[p]) :=
    PadicInt.isUnit_natCast_of_coprime hcop
  -- By the unramified formula the character is `q ^ v(x)`, and `v(x) = 0`.
  have hx : normalizedValuation (v.adicCompletion K)
      (Units.map (algebraMap K (v.adicCompletion K)) x) = 1 := by
    rw [← WithZero.coe_inj, ← normalizedValuationWithZero_coe, WithZero.coe_one,
      HeightOneSpectrum.normalizedValuationWithZero_adicCompletion, Units.coe_map,
      MonoidHom.coe_ofClass, hval, hvS.1, inv_one]
  rw [abelianizedLocalCyclotomicCharacter_artinMap (v.adicCompletion K) (u := hq.unit) rfl, hx,
    toAdd_one, zpow_zero]

/-- *Norm functoriality over the finite places.* For $`x \in L^x`, the product over the finite
places $`v` of {lean}`K` of the {lean}`p`-adic cyclotomic characters of the local Artin symbols of
$`N_{L/K} x` is the corresponding product for {lean}`x` over the finite places of {lean}`L`. -/
theorem finprod_abelianizedLocalCyclotomicCharacter_artinMap_normUnits (x : Lˣ) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), abelianizedLocalCyclotomicCharacter p (v.adicCompletion K)
        (artinMap (v.adicCompletion K)
          (Units.map (algebraMap K (v.adicCompletion K)) (Algebra.normUnits K x))) =
      ∏ᶠ w : HeightOneSpectrum (𝓞 L), abelianizedLocalCyclotomicCharacter p (w.adicCompletion L)
        (artinMap (w.adicCompletion L) (Units.map (algebraMap L (w.adicCompletion L)) x)) := by
  rw [← TauCeti.finprod_fiberwise (HeightOneSpectrum.under (𝓞 K)) _
    (hasFiniteMulSupport_abelianizedLocalCyclotomicCharacter_artinMap p x)]
  refine finprod_congr fun v ↦ ?_
  rw [abelianizedLocalCyclotomicCharacter_artinMap_normUnits_eq_finprod]
  let e : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v} ≃
      {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} :=
    Equiv.subtypeEquivRight fun w ↦
      ⟨fun hw ↦ hw ▸ inferInstance,
        fun hw ↦ HeightOneSpectrum.asIdeal_injective hw.over.symm⟩
  exact (finprod_comp_equiv e).symm

/-- *Norm functoriality over the infinite places.* For $`x \in L^x`, the product over the infinite
places $`v` of {lean}`K` of the {lean}`p`-adic cyclotomic characters of the archimedean Artin
symbols of $`N_{L/K} x` is the corresponding product for {lean}`x` over the infinite places of
{lean}`L`. -/
theorem prod_abelianizedLocalCyclotomicCharacter_infiniteArtinAt_normUnits (x : Lˣ) :
    ∏ v : InfinitePlace K, abelianizedLocalCyclotomicCharacter p v.Completion
        (infiniteArtinAt v (Units.map (algebraMap K v.Completion) (Algebra.normUnits K x))) =
      ∏ w : InfinitePlace L, abelianizedLocalCyclotomicCharacter p w.Completion
        (infiniteArtinAt w (Units.map (algebraMap L w.Completion) x)) := by
  rw [InfinitePlace.prod_eq_prod_finprod_liesOver (K := L) K]
  exact Finset.prod_congr rfl fun v _ ↦
    abelianizedLocalCyclotomicCharacter_infiniteArtinAt_normUnits_eq_finprod p v x

end TauCeti.ClassFieldTheory
