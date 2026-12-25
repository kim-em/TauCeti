/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Archimedean
public import TauCeti.NumberTheory.LocalField.UnitFiltration.HerbrandQuotient
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Unramified
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.GaloisAction
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.InfiniteGaloisAction
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.IntegralUnits
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Shapiro
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# The Tate cohomology of the semi-local units

Let $`L/K` be a finite Galois extension of number fields and $`v` a place of $`K`. This file
computes the semi-local factors in the cohomology of the $`S`-ideles of $`L`. For cyclic
extensions, their Herbrand quotients together with that of the $`S`-units give the first
fundamental inequality. For arbitrary Galois extensions, their first cohomology vanishes,
supplying the placewise input to Hilbert 90 for ideles.

For cyclic $`L/K`, the local factors have the following properties:

* For a finite place $`v \in S`, the factor is the Galois module $`\prod_{w \mid v} L_w^x`, realized
  as the units of the semi-local algebra $`K_v \otimes_{K} L` ({name}`TauCeti.semilocalUnitsRep`).
  Its Tate cohomology is that of $`L_w^x` as a representation of $`\operatorname{Gal}(L_w/K_v)`, for
  any place $`w` above $`v`, and its Herbrand quotient is the local degree $`[L_w : K_v]`.
* For a finite place $`v \notin S`, and $`v` unramified in $`L`, the factor is
  $`\prod_{w \mid v} \mathcal{O}_w^x`, realized as the integral semi-local units
  ({name}`TauCeti.semilocalIntegralUnitsRep`). Its Tate cohomology vanishes in every degree, so it
  contributes nothing.
* For an infinite place $`v`, which always lies in $`S`, the factor is again
  $`\prod_{w \mid v} L_w^x`, the units of $`K_v \otimes_{K} L`
  ({name}`TauCeti.GlobalNumberFields.infiniteSemilocalUnitsRep`). Its Herbrand quotient is the local
  degree $`[L_w : K_v]`: $`2` when $`v` is real and the places above it are complex, and $`1`
  otherwise.
* Without cyclicity, at every finite and infinite place, the first Tate cohomology of the
  semi-local units vanishes for any finite Galois extension, by positive-degree Shapiro
  ({name}`TauCeti.TateCohomology.coindIsoPos`) and field Hilbert 90
  ({name}`groupCohomology.H1ofAutOnUnitsUnique`).

The cyclic computations combine three identifications. The semi-local units are coinduced from the
units of $`L_w` as a representation of the decomposition group $`D_w`
({name}`TauCeti.semilocalUnitsCoindIso`, {name}`TauCeti.semilocalIntegralUnitsCoindIso` for the
integral units, and {name}`TauCeti.GlobalNumberFields.infiniteSemilocalUnitsCoindIso` at the
infinite places), so by Shapiro's lemma ({name}`TauCeti.TateCohomology.herbrandQuotient_coind` and
{name}`TauCeti.TateCohomology.coindIso`) the computation takes place over $`D_w`. The decomposition
group is the Galois group of $`L_w/K_v`
({name}`IsDedekindDomain.HeightOneSpectrum.decompositionEquiv` and
{name}`NumberField.InfinitePlace.decompositionEquiv`). Finally, for the cyclic local extension
$`L_w/K_v` the Herbrand quotient of $`L_w^x` is $`[L_w : K_v]`
({name}`TauCeti.herbrandQuotient_units_eq_finrank` at a finite place; at an infinite place
{name}`TauCeti.herbrandQuotient_units_eq_finrank_of_ringEquiv` over $`K_v \simeq \mathbb{R}`, and
{name}`TauCeti.herbrandQuotient_units_eq_one_of_isAlgClosed` over $`K_v \simeq \mathbb{C}`), and
when $`L_w/K_v` is unramified the units of its ring of integers have no Tate cohomology
({name}`TauCeti.TateCohomology.isZero_tateCohomology_unitFiltration_zero_of_isUnramified`).

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.semilocalUnitsTateCohomologyIso`: Shapiro's lemma for the
  semi-local units at a finite place,
  $`\hat{H}^n(\operatorname{Gal}(L/K), (K_v \otimes_{K} L)^\times) \cong \hat{H}^n(\operatorname{Gal}(L_w/K_v), L_w^\times)`
  for $`L/K` cyclic.
* {forward}`IsDedekindDomain.HeightOneSpectrum.semilocalUnitsTateCohomologyIsoPos`,
  {forward}`NumberField.InfinitePlace.infiniteSemilocalUnitsTateCohomologyIsoPos`: Shapiro
  isomorphisms at finite and infinite places in every positive degree, without cyclicity.

## Main results

* {forward}`IsDedekindDomain.HeightOneSpectrum.isZero_tateCohomology_one_semilocalUnitsRep`,
  {forward}`NumberField.InfinitePlace.isZero_tateCohomology_one_infiniteSemilocalUnitsRep`: first
  cohomology vanishes at every place, for any finite Galois extension, by Shapiro and field
  Hilbert 90.
* {forward}`TauCeti.ClassFieldTheory.herbrandQuotient_semilocalUnitsRep`:
  $`h((K_v \otimes_{K} L)^x) = [L_w : K_v]` for $`L/K` cyclic and $`v` finite.
* {forward}`TauCeti.ClassFieldTheory.isZero_tateCohomology_semilocalIntegralUnitsRep`:
  $`\hat{H}^n(\operatorname{Gal}(L/K), \prod_{w \mid v} \mathcal{O}_w^\times) = 0` for $`L/K` cyclic
  and $`v` unramified in $`L`; for an arbitrary Galois extension,
  {forward (full := TauCeti.ClassFieldTheory.isZero_tateCohomology_semilocalIntegralUnitsRep_of_neZero)}`isZero_tateCohomology_semilocalIntegralUnitsRep_of_neZero`
  gives the same in every positive degree.
* {forward}`TauCeti.ClassFieldTheory.herbrandQuotient_units_eq_finrank_completion`:
  $`h(L_w^x) = [L_w : K_v]` for an infinite place $`w`, as a representation of
  $`\operatorname{Aut}(L_w/K_v)`.
* {forward}`TauCeti.ClassFieldTheory.herbrandQuotient_infiniteSemilocalUnitsRep`:
  $`h((K_v \otimes_{K} L)^x) = [L_w : K_v]` for $`L/K` cyclic and $`v` infinite.

## References

* J. S. Milne, _Class Field Theory_, v4.03, Chapter VII, Lemma 2.4, Corollary 2.6
  and Proposition 2.7.

The first-cohomology computations reuse Mathlib's {name}`groupCohomology.H1ofAutOnUnitsUnique`.
-/

public section
noncomputable section

open CategoryTheory IsDedekindDomain Limits Module
open scoped NumberField AdicCompletionExtension

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain.HeightOneSpectrum

local notation "𝒪" => _root_.NumberField.RingOfIntegers

variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] (v : HeightOneSpectrum (𝒪 K))

/-- *Shapiro's lemma for the semi-local units.* For a cyclic extension $`L/K` of number fields, a
finite place {lean}`v` of {lean}`K` and a place {lean}`w` of {lean}`L` above {lean}`v`, the Tate
cohomology of the units of $`K_v \otimes_{K} L \simeq \prod_{w' \mid v} L_{w'}` as a representation
of $`\operatorname{Gal}(L/K)` is the Tate cohomology of $`L_w^x` as a representation of
$`\operatorname{Gal}(L_w/K_v)`, in every degree $`n : \mathbb{Z}`. -/
def semilocalUnitsTateCohomologyIso (w : HeightOneSpectrum (𝒪 L)) [w.asIdeal.LiesOver v.asIdeal]
    (n : ℤ) :
    tateCohomology (semilocalUnitsRep L v) n ≅
      tateCohomology (Rep.ofAlgebraAutOnUnits (v.adicCompletion K) (w.adicCompletion L)) n :=
  (tateCohomologyFunctor n).mapIso (semilocalUnitsCoindIso v w) ≪≫
    TateCohomology.coindIso _ _ n ≪≫
    -- `decompositionUnitsRep v w` is by definition the restriction along `decompositionHom v w`,
    -- the underlying hom of this equivalence
    (TateCohomology.resIso (MulEquiv.ofBijective (decompositionHom v w)
      ⟨decompositionHom_injective v w, decompositionHom_surjective v w⟩) n).app _

/-- *The Herbrand quotient of the semi-local units.* For a cyclic extension $`L/K` of number fields
and a finite place {lean}`v` of {lean}`K`, the units of
$`K_v \otimes_{K} L \simeq \prod_{w \mid v} L_w` have Herbrand quotient $`[L_w : K_v]` as a
representation of $`\operatorname{Gal}(L/K)`, for any place {lean}`w` of {lean}`L` above {lean}`v`.
-/
theorem herbrandQuotient_semilocalUnitsRep (w : HeightOneSpectrum (𝒪 L))
    [w.asIdeal.LiesOver v.asIdeal] :
    TateCohomology.herbrandQuotient (semilocalUnitsRep L v) =
      finrank (v.adicCompletion K) (w.adicCompletion L) := by
  have : IsCyclic (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) :=
    isCyclic_of_surjective _ (decompositionHom_surjective v w)
  rw [TateCohomology.herbrandQuotient_eq_of_iso (semilocalUnitsCoindIso v w),
    TateCohomology.herbrandQuotient_coind,
    TateCohomology.herbrandQuotient_res_of_bijective
      ⟨decompositionHom_injective v w, decompositionHom_surjective v w⟩]
  exact herbrandQuotient_units_eq_finrank _ _

/-- *The integral semi-local units at an unramified place have no Tate cohomology.* For a cyclic
extension $`L/K` of number fields and a finite place {lean}`v` of {lean}`K` unramified in {lean}`L`,
the units of $`K_v \otimes_{K} L \simeq \prod_{w \mid v} L_w` whose every component is a unit of
$`\mathcal{O}_w` have vanishing Tate cohomology $`\hat{H}^n(\operatorname{Gal}(L/K), -)` in every
degree $`n : \mathbb{Z}`. Unramifiedness is asked of one place {lean}`w` above {lean}`v`; the Galois
group permutes the places above {lean}`v` transitively, so they are then all unramified. -/
theorem isZero_tateCohomology_semilocalIntegralUnitsRep (w : HeightOneSpectrum (𝒪 L))
    [w.asIdeal.LiesOver v.asIdeal] [Algebra.IsUnramifiedAt (𝒪 K) w.asIdeal] (n : ℤ) :
    IsZero (tateCohomology (semilocalIntegralUnitsRep L v) n) :=
  (TateCohomology.isZero_tateCohomology_unitFiltration_zero_of_isUnramified n).of_iso <|
    (tateCohomologyFunctor n).mapIso (semilocalIntegralUnitsCoindIso v w) ≪≫
      TateCohomology.coindIso _ _ n ≪≫
      -- `decompositionIntegralUnitsRep v w` is by definition the restriction along
      -- `decompositionHom v w`, the underlying hom of this equivalence
      (TateCohomology.resIso (MulEquiv.ofBijective (decompositionHom v w)
        ⟨decompositionHom_injective v w, decompositionHom_surjective v w⟩) n).app _

omit [IsCyclic (L ≃ₐ[K] L)] in
/-- *The integral semi-local units at an unramified place have no cohomology in positive degrees*,
for an arbitrary Galois extension $`L/K` of number fields: for a finite place {lean}`v` of {lean}`K`
unramified in {lean}`L`,
$`\hat{H}^n(\operatorname{Gal}(L/K), \prod_{w \mid v} \mathcal{O}_w^\times) = 0` for every $`n > 0`.
For a cyclic extension this holds in every degree
({name}`isZero_tateCohomology_semilocalIntegralUnitsRep`). -/
theorem isZero_tateCohomology_semilocalIntegralUnitsRep_of_neZero (w : HeightOneSpectrum (𝒪 L))
    [w.asIdeal.LiesOver v.asIdeal] [Algebra.IsUnramifiedAt (𝒪 K) w.asIdeal] (n : ℕ) [NeZero n] :
    IsZero (tateCohomology (semilocalIntegralUnitsRep L v) n) :=
  (TateCohomology.isZero_tateCohomology_unitFiltration_zero_of_isUnramified n).of_iso <|
    (tateCohomologyFunctor n).mapIso (semilocalIntegralUnitsCoindIso v w) ≪≫
      TateCohomology.coindIsoPos _ _ n ≪≫
      -- `decompositionIntegralUnitsRep v w` is by definition the restriction along
      -- `decompositionHom v w`, the underlying hom of this equivalence
      (TateCohomology.resIso (MulEquiv.ofBijective (decompositionHom v w)
        ⟨decompositionHom_injective v w, decompositionHom_surjective v w⟩) n).app _

section InfinitePlace

open _root_.NumberField _root_.NumberField.InfinitePlace
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

/-- *The Herbrand quotient of an archimedean completion.* For an infinite place {lean}`w` of
{lean}`L` above the infinite place {lean}`v` of {lean}`K`, the units of $`L_w` have Herbrand
quotient $`[L_w : K_v]` as a representation of $`\operatorname{Aut}(L_w/K_v)`: it is $`2` when
{lean}`w` is complex above a real {lean}`v`, and $`1` otherwise. -/
theorem herbrandQuotient_units_eq_finrank_completion {K L : Type} [Field K] [Field L]
    [Algebra K L] (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    TateCohomology.herbrandQuotient (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) =
      finrank v.Completion w.Completion := by
  rcases v.isReal_or_isComplex with hv | hv
  · exact herbrandQuotient_units_eq_finrank_of_ringEquiv
      (Completion.ringEquivRealOfIsReal hv).symm _
  · -- over the algebraically closed field `K_v ≃ ℂ` both sides are `1`
    have : IsAlgClosed v.Completion :=
      IsAlgClosed.of_ringEquiv ℂ _ (Completion.ringEquivComplexOfIsComplex hv).symm
    have hw : w.IsUnramified K := isUnramified_iff.mpr (.inr (by rwa [LiesOver.comap_eq w v]))
    rw [IsUnramified.finrank_eq_one v hw, Nat.cast_one]
    exact herbrandQuotient_units_eq_one_of_isAlgClosed _ _

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]

/-- *The Herbrand quotient of the semi-local units at an infinite place.* For a cyclic extension
$`L/K` of number fields and an infinite place {lean}`v` of {lean}`K`, the units of
$`K_v \otimes_{K} L \simeq \prod_{w \mid v} L_w` have Herbrand quotient $`[L_w : K_v]` as a
representation of $`\operatorname{Gal}(L/K)`, for any place {lean}`w` of {lean}`L` above {lean}`v`.
-/
theorem herbrandQuotient_infiniteSemilocalUnitsRep (v : InfinitePlace K) (w : InfinitePlace L)
    [w.LiesOver v] :
    TateCohomology.herbrandQuotient (GlobalNumberFields.infiniteSemilocalUnitsRep L v) =
      finrank v.Completion w.Completion := by
  classical
  rw [TateCohomology.herbrandQuotient_eq_of_iso
      (GlobalNumberFields.infiniteSemilocalUnitsCoindIso v w),
    TateCohomology.herbrandQuotient_coind,
    TateCohomology.herbrandQuotient_res_of_bijective
      ⟨decompositionHom_injective v w, decompositionHom_surjective v w⟩]
  exact herbrandQuotient_units_eq_finrank_completion v w

end InfinitePlace

end TauCeti.ClassFieldTheory

open TauCeti TauCeti.ClassFieldTheory
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

namespace IsDedekindDomain.HeightOneSpectrum

/-- *Shapiro's lemma for semi-local units in positive degrees.* For any finite Galois extension
$`L/K` of number fields and a place {lean}`w` above a finite place {lean}`v`, the semi-local Tate
cohomology at {lean}`v` is the cohomology of $`L_w^x` over $`\operatorname{Gal}(L_w/K_v)` in every
degree $`n > 0`. -/
def semilocalUnitsTateCohomologyIsoPos (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] (n : ℕ) [NeZero n] :
    tateCohomology (semilocalUnitsRep L v) n ≅
      tateCohomology (Rep.ofAlgebraAutOnUnits (v.adicCompletion K) (w.adicCompletion L)) n :=
  (tateCohomologyFunctor n).mapIso (semilocalUnitsCoindIso v w) ≪≫
    TauCeti.TateCohomology.coindIsoPos _ _ n ≪≫
    -- The decomposition representation is restriction along the hom of this equivalence.
    (TauCeti.TateCohomology.resIso (MulEquiv.ofBijective (decompositionHom v w)
      ⟨decompositionHom_injective v w, decompositionHom_surjective v w⟩) n).app _

/-- The first Tate cohomology of the semi-local units at a finite place vanishes, for any
finite Galois extension of number fields. -/
theorem isZero_tateCohomology_one_semilocalUnitsRep (v : HeightOneSpectrum (𝓞 K)) :
    IsZero (tateCohomology (semilocalUnitsRep L v) 1) := by
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
  let A := Rep.ofAlgebraAutOnUnits ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion L)
  have hA : IsZero (groupCohomology A 1) := ModuleCat.isZero_of_subsingleton _
  exact hA.of_iso <| semilocalUnitsTateCohomologyIsoPos _ w 1 ≪≫
    (_root_.TateCohomology.isoGroupCohomology 1).app A

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField.InfinitePlace

/-- *Shapiro's lemma for infinite semi-local units in positive degrees.* For any finite Galois
extension $`L/K` of number fields and an infinite place {lean}`w` above {lean}`v`, the semi-local
Tate cohomology at {lean}`v` is the cohomology of $`L_w^x` over $`\operatorname{Gal}(L_w/K_v)` in
every degree $`n > 0`. -/
def infiniteSemilocalUnitsTateCohomologyIsoPos (v : InfinitePlace K) (w : InfinitePlace L)
    [w.LiesOver v] (n : ℕ) [NeZero n] :
    tateCohomology (GlobalNumberFields.infiniteSemilocalUnitsRep L v) n ≅
      tateCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) n := by
  classical
  let : Fintype (MulAction.stabilizer (L ≃ₐ[K] L) w) := Fintype.ofFinite _
  exact (tateCohomologyFunctor n).mapIso
      (GlobalNumberFields.infiniteSemilocalUnitsCoindIso v w) ≪≫
    TauCeti.TateCohomology.coindIsoPos _ _ n ≪≫
    -- The decomposition representation is restriction along the hom of this equivalence.
    (TauCeti.TateCohomology.resIso (MulEquiv.ofBijective (decompositionHom v w)
      ⟨decompositionHom_injective v w, decompositionHom_surjective v w⟩) n).app _

/-- The first Tate cohomology of the semi-local units at an infinite place vanishes, including
at real places that become complex in the extension. -/
theorem isZero_tateCohomology_one_infiniteSemilocalUnitsRep (v : InfinitePlace K) :
    IsZero (tateCohomology (GlobalNumberFields.infiniteSemilocalUnitsRep L v) 1) := by
  classical
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
  let A := Rep.ofAlgebraAutOnUnits (w.comap (algebraMap K L)).Completion w.Completion
  have hA : IsZero (groupCohomology A 1) := ModuleCat.isZero_of_subsingleton _
  exact hA.of_iso <| infiniteSemilocalUnitsTateCohomologyIsoPos _ w 1 ≪≫
    (_root_.TateCohomology.isoGroupCohomology 1).app A

end NumberField.InfinitePlace
