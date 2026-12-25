/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.SemilocalUnits
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteSIdeles
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The Tate cohomology of the finite $`S`-ideles

Let $`L/K` be a cyclic extension of number fields and $`S` a finite set of finite places of $`K`
containing every place ramified in $`L`. The finite $`S`-ideles of $`L` are, as a representation of
$`\operatorname{Gal}(L/K)`, the product of the semi-local factors $`\prod_{w \mid v} L_w^x` for
$`v \in S` and $`\prod_{w \mid v} \mathcal{O}_w^x` for $`v \notin S`
({name}`TauCeti.finiteSIdelesPiIso`). The factors of the second kind have no Tate cohomology,
because $`v` is unramified. Since Tate cohomology commutes with products
({name}`TauCeti.TateCohomology.linearEquivPi`), the Tate cohomology of the finite $`S`-ideles is, in
every degree,

```
H-hat^n(Gal(L/K), I_{L,S}^f) ≃ ∏_{v ∈ S} H-hat^n(Gal(L/K), (K_v ⊗[K] L)ˣ),
```

and by Shapiro's lemma each factor is $`\hat{H}^n(\operatorname{Gal}(L_w/K_v), L_w^\times)` for a
place $`w` above $`v` ({forward}`TauCeti.ClassFieldTheory.semilocalUnitsTateCohomologyIso`). In
degree $`2` this is the finite part of the description of $`H^2(\operatorname{Gal}(L/K), I_L)` by
the local Brauer groups $`\operatorname{Br}(L_w/K_v)` (Milne, _Class Field Theory_, VII, Proposition
2.5), through which the local invariants of an idele class are read.

A factor of the first kind has Herbrand quotient the local degree $`[L_w : K_v]`, and the Herbrand
quotient of a product is the product of the Herbrand quotients of the factors outside a
cohomologically trivial part ({name}`TauCeti.TateCohomology.herbrandQuotient_pi`), so

```
h(I_{L,S}^f) = ∏_{v ∈ S} [L_w : K_v].
```

Together with the factors at the infinite places, this is the Herbrand quotient of the $`S`-ideles
$`I_{L,S}`, the idelic half of the computation $`h(C_L) = [L : K]` of the Herbrand quotient of the
idele classes, from which the first fundamental inequality for cyclic extensions follows.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.placeAbove`: a choice of a place of $`L` above each place of
  $`S`.
* {forward}`TauCeti.ClassFieldTheory.finiteSIdelesTateCohomologyEquiv`: for $`L/K` cyclic and
  unramified outside $`S`,
  $`\hat{H}^n(\operatorname{Gal}(L/K), I_{L,S}^f) \simeq \prod_{v \in S} \hat{H}^n(\operatorname{Gal}(L/K), (K_v \otimes_K L)^\times)`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.finiteSIdelesTateCohomologyEquiv_apply`: its component at
  $`v \in S` is induced by the semi-local component at $`v`.
* {forward}`TauCeti.ClassFieldTheory.herbrandQuotient_finiteSIdelesRep`: for $`L/K` cyclic and
  unramified outside $`S`, $`h(I_{L,S}^f) = \prod_{v \in S} [L_w : K_v]`, for any choice of places
  $`w` above the places of $`S`.
* {forward}`TauCeti.ClassFieldTheory.finite_tateCohomology_finiteSIdelesRep`: the Tate cohomology of
  the finite $`S`-ideles is finite in degrees $`0` and $`-1`.

## References

* J. S. Milne, _Class Field Theory_, Chapter VII, Lemma 2.4 and Proposition 2.7.
* J. Tate, _Global class field theory_, in J. W. S. Cassels and A. Fröhlich (eds.),
  _Algebraic Number Theory_, Chapter VII, §§6–7.
-/

public section
noncomputable section

open CategoryTheory Limits IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module
open scoped AdicCompletionExtension

namespace TauCeti.ClassFieldTheory

local notation "𝒪" => _root_.NumberField.RingOfIntegers

variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]

omit [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] in
variable (L) in
/-- A choice of a place of {lean}`L` above each place of a finite set {lean}`S` of finite places of
{lean}`K`. -/
def placeAbove (S : Finset (HeightOneSpectrum (𝒪 K))) (v : S) :
    {w : HeightOneSpectrum (𝒪 L) // w.asIdeal.LiesOver v.val.asIdeal} :=
  have hw : ∃ w : HeightOneSpectrum (𝒪 L), w.asIdeal.LiesOver v.val.asIdeal := by
    obtain ⟨w, hw⟩ := under_surjective (𝒪 K) (𝒪 L) v.val
    exact ⟨w, ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩⟩
  ⟨hw.choose, hw.choose_spec⟩

/-- The integral semi-local units at a place $`v \notin S` have no Tate cohomology when $`L/K` is
unramified outside {lean}`S`. -/
private theorem isZero_tateCohomology_semilocalIntegralUnitsRep_of_notMem
    {S : Finset (HeightOneSpectrum (𝒪 K))}
    (hS : ∀ w : HeightOneSpectrum (𝒪 L), w.under (𝒪 K) ∉ S →
      Algebra.IsUnramifiedAt (𝒪 K) w.asIdeal)
    {v : HeightOneSpectrum (𝒪 K)} (hv : v ∉ S) (n : ℤ) :
    IsZero (tateCohomology (semilocalIntegralUnitsRep L v) n) := by
  obtain ⟨w', rfl⟩ := under_surjective (𝒪 K) (𝒪 L) v
  have := hS w' hv
  exact isZero_tateCohomology_semilocalIntegralUnitsRep (w'.under (𝒪 K)) w' n

/-- *The Tate cohomology of the finite {lean}`S`-ideles is the product of the semi-local Tate
cohomologies at the places of {lean}`S`.* For a cyclic extension $`L/K` of number fields and a
finite set {lean}`S` of finite places of {lean}`K` outside which $`L/K` is unramified,

$`\hat{H}^n(\operatorname{Gal}(L/K), I_{L,S}^f) \simeq \prod_{v \in S} \hat{H}^n(\operatorname{Gal}(L/K), (K_v \otimes_K L)^\times)`

in every degree $`n : \mathbb{Z}`, the component at $`v` being induced by the semi-local component
at $`v` ({forward}`finiteSIdelesTateCohomologyEquiv_apply`). The factors at the places outside
{lean}`S` drop out, having no Tate cohomology. By Shapiro's lemma
({name}`semilocalUnitsTateCohomologyIso`) each factor is the Tate cohomology
$`\hat{H}^n(\operatorname{Gal}(L_w/K_v), L_w^\times)` of the completion at a place $`w` above $`v`.
-/
def finiteSIdelesTateCohomologyEquiv (S : Finset (HeightOneSpectrum (𝒪 K)))
    (hS : ∀ w : HeightOneSpectrum (𝒪 L), w.under (𝒪 K) ∉ S →
      Algebra.IsUnramifiedAt (𝒪 K) w.asIdeal) (n : ℤ) :
    tateCohomology (finiteSIdelesRep L S) n ≃+
      ∀ v : S, tateCohomology (semilocalUnitsRep L v.val) n :=
  -- the factors at the places outside `S` vanish, so dropping them is an isomorphism
  have (v : {v : HeightOneSpectrum (𝒪 K) // v ∉ S}) : Subsingleton (tateCohomology
      (Sum.elim (fun v : S ↦ semilocalUnitsRep L v.val)
        (fun v : {v : HeightOneSpectrum (𝒪 K) // v ∉ S} ↦ semilocalIntegralUnitsRep L v.val)
        (Sum.inr v)) n) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_tateCohomology_semilocalIntegralUnitsRep_of_notMem hS v.property n)
  have : Unique (∀ v : {v : HeightOneSpectrum (𝒪 K) // v ∉ S},
      tateCohomology (Sum.elim (fun v : S ↦ semilocalUnitsRep L v.val)
        (fun v : {v : HeightOneSpectrum (𝒪 K) // v ∉ S} ↦ semilocalIntegralUnitsRep L v.val)
        (Sum.inr v)) n) :=
    { default := 0, uniq := fun _ ↦ Subsingleton.elim _ _ }
  let e := TateCohomology.linearEquivPi (Sum.elim (fun v : S ↦ semilocalUnitsRep L v.val)
    (fun v : {v : HeightOneSpectrum (𝒪 K) // v ∉ S} ↦ semilocalIntegralUnitsRep L v.val)) n
  ((tateCohomologyFunctor n).mapIso (finiteSIdelesPiIso L S)).toLinearEquiv.toAddEquiv.trans <|
    { e.toEquiv.trans ((Equiv.sumPiEquivProdPi _).trans (Equiv.prodUnique _ _)) with
      map_add' := fun x y ↦ funext fun v ↦ congrFun (map_add e x y) (Sum.inl v) }

/-- The component at $`v \in S` of {name}`finiteSIdelesTateCohomologyEquiv` is induced by the
semi-local component at {lean}`v`, the factor at {lean}`v` of {name}`finiteSIdelesPiIso`. -/
@[simp]
theorem finiteSIdelesTateCohomologyEquiv_apply (S : Finset (HeightOneSpectrum (𝒪 K)))
    (hS : ∀ w : HeightOneSpectrum (𝒪 L), w.under (𝒪 K) ∉ S →
      Algebra.IsUnramifiedAt (𝒪 K) w.asIdeal) (n : ℤ)
    (x : tateCohomology (finiteSIdelesRep L S) n) (v : S) :
    finiteSIdelesTateCohomologyEquiv S hS n x v =
      ((tateCohomologyFunctor n).map
        ((finiteSIdelesPiIso L S).hom ≫ Rep.piProj _ (Sum.inl v))).hom x := by
  rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    ← TateCohomology.linearEquivPi_apply]
  -- the definition of `finiteSIdelesTateCohomologyEquiv`, read at the component `Sum.inl v`
  rfl

/-- *The Herbrand quotient of the finite {lean}`S`-ideles.* For a cyclic extension $`L/K` of number
fields and a finite set {lean}`S` of finite places of {lean}`K` outside which $`L/K` is unramified,
the finite {lean}`S`-ideles of {lean}`L` have Herbrand quotient $`\prod_{v \in S} [L_w : K_v]` as a
representation of $`\operatorname{Gal}(L/K)`, for any choice of a place {lean}`w` of {lean}`L` above
each $`v \in S`. -/
theorem herbrandQuotient_finiteSIdelesRep (S : Finset (HeightOneSpectrum (𝒪 K)))
    (hS : ∀ w : HeightOneSpectrum (𝒪 L), w.under (𝒪 K) ∉ S →
      Algebra.IsUnramifiedAt (𝒪 K) w.asIdeal)
    (w : ∀ v : S, {w : HeightOneSpectrum (𝒪 L) // w.asIdeal.LiesOver v.val.asIdeal}) :
    TateCohomology.herbrandQuotient (finiteSIdelesRep L S) =
      ∏ v : S, (finrank (v.val.adicCompletion K) ((w v).val.adicCompletion L) : ℚ) := by
  -- the integral factors at the places outside `S` have no Tate cohomology
  have hzero (v : HeightOneSpectrum (𝒪 K)) (hv : v ∉ S) (n : ℤ) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_tateCohomology_semilocalIntegralUnitsRep_of_notMem hS hv n)
  have hS' (i : S ⊕ {v : HeightOneSpectrum (𝒪 K) // v ∉ S})
      (hi : i ∉ Finset.univ.map (Function.Embedding.inl)) :
      ∃ v : {v : HeightOneSpectrum (𝒪 K) // v ∉ S}, i = Sum.inr v := by
    rcases i with v | v
    · exact absurd (Finset.mem_map_of_mem _ (Finset.mem_univ v)) hi
    · exact ⟨v, rfl⟩
  rw [TateCohomology.herbrandQuotient_eq_of_iso (finiteSIdelesPiIso L S),
    TateCohomology.herbrandQuotient_pi _ (Finset.univ.map Function.Embedding.inl)
      (fun i hi ↦ by obtain ⟨v, rfl⟩ := hS' i hi; exact hzero v.val v.property 0)
      (fun i hi ↦ by obtain ⟨v, rfl⟩ := hS' i hi; exact hzero v.val v.property (-1)),
    Finset.prod_map]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have := (w v).property
  exact herbrandQuotient_semilocalUnitsRep v.val (w v).val

/-- For a cyclic extension $`L/K` of number fields unramified outside a finite set {lean}`S` of
finite places of {lean}`K`, the Herbrand quotient of the finite {lean}`S`-ideles is nonzero: by
{name}`herbrandQuotient_finiteSIdelesRep` it is a product of local degrees. -/
theorem herbrandQuotient_finiteSIdelesRep_ne_zero (S : Finset (HeightOneSpectrum (𝒪 K)))
    (hS : ∀ w : HeightOneSpectrum (𝒪 L), w.under (𝒪 K) ∉ S →
      Algebra.IsUnramifiedAt (𝒪 K) w.asIdeal) :
    TateCohomology.herbrandQuotient (finiteSIdelesRep L S) ≠ 0 := by
  rw [herbrandQuotient_finiteSIdelesRep S hS (placeAbove L S), Finset.prod_ne_zero_iff]
  intro v _
  have := (placeAbove L S v).property
  rw [Nat.cast_ne_zero, ← card_stabilizer_eq_finrank_adicCompletion v.val]
  exact Nat.card_pos.ne'

/-- *The Tate cohomology of the finite {lean}`S`-ideles is finite* in degrees $`0` and $`-1`, for a
cyclic extension $`L/K` of number fields unramified outside a finite set {lean}`S` of finite places
of {lean}`K`. -/
theorem finite_tateCohomology_finiteSIdelesRep (S : Finset (HeightOneSpectrum (𝒪 K)))
    (hS : ∀ w : HeightOneSpectrum (𝒪 L), w.under (𝒪 K) ∉ S →
      Algebra.IsUnramifiedAt (𝒪 K) w.asIdeal) :
    Finite (tateCohomology (finiteSIdelesRep L S) 0) ∧
      Finite (tateCohomology (finiteSIdelesRep L S) (-1)) :=
  TateCohomology.finite_tateCohomology_of_herbrandQuotient_ne_zero
    (herbrandQuotient_finiteSIdelesRep_ne_zero S hS)

end TauCeti.ClassFieldTheory
