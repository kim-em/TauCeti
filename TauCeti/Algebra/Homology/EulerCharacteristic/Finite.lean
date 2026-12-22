/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Finrank
public import TauCeti.Algebra.Category.FGModuleCat.Homology
public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.Algebra.Homology.EulerCharacteristic.Basic
public import TauCeti.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.CategoryTheory.GrothendieckGroup.EulerCharacteristic

import TauCeti.Algebra.Homology.EulerCharacteristic.ComplexShape
import TauCeti.CategoryTheory.ObjectProperty.ContainsZero
import scripts.DocRoles

set_option doc.verso true

/-!
# Euler--Poincaré for complexes of finitely generated modules

Mathlib defines the Euler characteristic of a homological complex using {name}`finsum`. That
definition is intentionally total: it returns zero when the summand has infinite support, and
{name (full := Module.finrank)}`finrank` itself is the natural-number conversion of
{name}`Module.rank`, so it returns zero for modules of infinite rank. This file identifies those
totalized definitions with honest finite sums for bounded cochain complexes of finitely generated
modules, and proves that the term and homology Euler characteristics agree.

The coefficient ring $`R` is Noetherian and satisfies the rank-nullity theorem
({name}`HasRankNullity`). This covers division rings, where finrank is dimension, and Noetherian
commutative domains such as $`\mathbb{Z}`, where finrank is the rank of the free part of a finitely
generated abelian group, so that torsion in the terms or in the homology contributes nothing.
Noetherianity keeps the homology finitely generated, and rank-nullity makes finrank additive on
short exact sequences.

Finite generation is encoded either by taking the original complex in {name}`FGModuleCat` $`R`, with
the characteristics evaluated after applying the forgetful functor to {name}`ModuleCat` $`R` as
required by Mathlib's definitions, or by an explicit hypothesis on the terms of a complex in
{name}`ModuleCat` $`R`. Finite generation ensures that every term and every homology object has
finite rank, without requiring freeness, and boundedness is retained as explicit lower and upper
bounds. Thus neither possible junk value is used in the Euler--Poincaré identity.

## Main results

* {forward}`HomologicalComplex.eulerChar_forgetFG_eq_sum_finrank`: Mathlib's term Euler
  characteristic is the finite sum over any finite set containing the bounding interval.
* {forward}`HomologicalComplex.homologyEulerChar_forgetFG_eq_sum_finrank`: Mathlib's homology Euler
  characteristic is the corresponding finite sum of the homology finranks in {name}`FGModuleCat`
  $`R`.
* {forward}`HomologicalComplex.eulerChar_forgetFG_eq_homologyEulerChar`: the Euler--Poincaré
  identity for a bounded complex in {name}`FGModuleCat` $`R`, in Mathlib's Euler-characteristic API.
* {forward}`HomologicalComplex.eulerChar_forgetFG_eq_homologyEulerChar_of_finset`: the same identity
  for a complex of arbitrary shape vanishing outside a finite set.
* {forward}`CochainComplex.eulerChar_eq_homologyEulerChar` and
  {forward}`HomologicalComplex.eulerChar_eq_homologyEulerChar_of_finset`: the same identities for a
  complex in {name}`ModuleCat` $`R` whose terms are finitely generated.

## References

* Charles A. Weibel, _An Introduction to Homological Algebra_, Sections 1.3 and 1.6.
* Charles A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter II,
  Proposition 6.6.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

section Ring

variable {R : Type u} [Ring R] [Nontrivial R]

/-- The finrank support of a complex of modules vanishing outside {lean}`s` is contained in
{lean}`s`. -/
lemma finrankSupport_X_subset_of_isZero {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c)
    (s : Finset ι) (hs : ∀ i : ι, i ∉ s → IsZero (K.X i)) :
    GradedObject.finrankSupport K.X ⊆ s := by
  rw [GradedObject.finrankSupport_subset_iff]
  intro i hi
  exact ModuleCat.finrank_eq_zero_of_isZero (hs i (fun h ↦ hi (Finset.mem_coe.2 h)))

/-- The finrank support of the homology of a complex of modules vanishing outside {lean}`s` is
contained in {lean}`s`. -/
lemma finrankSupport_homology_subset_of_isZero {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c)
    (s : Finset ι) (hs : ∀ i : ι, i ∉ s → IsZero (K.X i)) :
    GradedObject.finrankSupport (fun i ↦ K.homology i) ⊆ s := by
  rw [GradedObject.finrankSupport_subset_iff]
  intro i hi
  exact ModuleCat.finrank_eq_zero_of_isZero
    ((K.sc i).isZero_homology_of_isZero_X₂ (hs i (fun h ↦ hi (Finset.mem_coe.2 h))))

/-- The finrank support of a strictly bounded complex of modules lies in any interval
supplied by its bounds. -/
theorem finrankSupport_X_subset_Icc (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b] :
    GradedObject.finrankSupport K.X ⊆ Finset.Icc a b :=
  finrankSupport_X_subset_of_isZero K (Finset.Icc a b)
    (fun _ hn ↦ K.isZero_X_of_notMem_Icc a b hn)

/-- The finrank support of the homology of a cohomologically bounded complex of modules lies
in any interval supplied by its bounds. -/
theorem finrankSupport_homology_subset_Icc
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ)
    [K.IsGE a] [K.IsLE b] :
    GradedObject.finrankSupport (fun n => K.homology n) ⊆ Finset.Icc a b := by
  rw [GradedObject.finrankSupport_subset_iff]
  intro n hn
  exact ModuleCat.finrank_eq_zero_of_isZero
    (K.isZero_homology_of_notMem_Icc a b (fun h => hn (Finset.mem_coe.2 h)))

/-- Mathlib's {name}`finsum` Euler characteristic of a bounded complex of finitely generated modules
is the honest finite sum of its term finranks over any finite set containing the bounding interval
{lean}`Finset.Icc a b`.
-/
theorem eulerChar_forgetFG_eq_sum_finrank (K : CochainComplex (FGModuleCat.{v} R) ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] {s : Finset ℤ} (hs : Finset.Icc a b ⊆ s) :
    eulerChar (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K) =
      ∑ n ∈ s, (n.negOnePow : ℤ) * Module.finrank R (K.X n) := by
  rw [eulerChar_eq_sum_finSet_of_finrankSupport_subset
    (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K) s]
  · simp only [Functor.mapHomologicalComplex_obj_X, ComplexShape.eulerCharSignsUpInt_χ,
      FGModuleCat.finrank_forget₂_obj]
  · exact (finrankSupport_X_subset_Icc
      (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K)
      a b).trans hs

end Ring

variable {R : Type u} [Ring R] [IsNoetherianRing R]

/-- Forgetting an {name}`FGModuleCat` complex before taking homology does not change homology
finrank. -/
@[simp]
theorem finrank_homology_forget {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (FGModuleCat.{v} R) c) (i : ι) :
    Module.finrank R
      ((((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex c).obj
        K).homology i) =
      Module.finrank R (K.homology i) :=
  ((K.sc i).mapHomologyIso
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))).toLinearEquiv.finrank_eq.trans
    (FGModuleCat.finrank_forget₂_obj (K.homology i))

/-- *Euler--Poincaré for a finitely supported complex of finitely generated modules of arbitrary
shape*, in Mathlib's {name}`HomologicalComplex.eulerChar` API. Over a Noetherian ring with the
rank-nullity property (such as a division ring or $`\mathbb{Z}`), the term and homology Euler
characteristics agree for any complex in {lean}`FGModuleCat R` vanishing outside a finite set. -/
theorem eulerChar_forgetFG_eq_homologyEulerChar_of_finset {ι : Type*} {c : ComplexShape ι}
    [HasRankNullity.{v} R] [c.EulerCharSigns]
    (K : HomologicalComplex (FGModuleCat.{v} R) c) (s : Finset ι)
    (hs : ∀ i : ι, i ∉ s → IsZero (K.X i)) :
    eulerChar (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex c).obj K) =
      homologyEulerChar
        (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex c).obj K) := by
  have hsF : ∀ i : ι, i ∉ s →
      IsZero ((((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex c).obj
        K).X i) := fun i hi ↦
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map_isZero (hs i hi)
  rw [eulerChar_eq_sum_finSet_of_finrankSupport_subset _ s
        (finrankSupport_X_subset_of_isZero _ s hsF),
      homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset _ s
        (finrankSupport_homology_subset_of_isZero _ s hsF)]
  have h := K.sum_χ_smul_obj_X_eq_sum_χ_smul_obj_homology
    (TauCeti.AbelianK0.AdditiveInvariant.finrank R) s hs
  simpa only [Functor.mapHomologicalComplex_obj_X, FGModuleCat.finrank_forget₂_obj,
    finrank_homology_forget, TauCeti.AbelianK0.AdditiveInvariant.finrank_obj, smul_eq_mul] using h

/-- *Euler--Poincaré for a finitely supported complex in {lean}`ModuleCat R` of arbitrary shape.*
Over a Noetherian ring with the rank-nullity property (such as a division ring or $`\mathbb{Z}`), a
complex of {lean}`R`-modules vanishing outside a finite set {lean}`s` whose terms in {lean}`s` are
finitely generated has the same {name}`eulerChar` and {name}`homologyEulerChar`. -/
theorem eulerChar_eq_homologyEulerChar_of_finset {ι : Type*} {c : ComplexShape ι}
    [HasRankNullity.{v} R] [c.EulerCharSigns]
    (K : HomologicalComplex (ModuleCat.{v} R) c) (s : Finset ι)
    (hs : ∀ i : ι, i ∉ s → IsZero (K.X i)) (hK : ∀ i ∈ s, Module.Finite R (K.X i)) :
    K.eulerChar = K.homologyEulerChar := by
  let F := forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)
  have hFG := (ModuleCat.isFG R).prop_of_mem_or_isZero hs
    fun i hi ↦ (ModuleCat.isFG_iff _).2 (hK i hi)
  have hall : ∀ i : ι, Module.Finite R (K.X i) := fun i ↦ (ModuleCat.isFG_iff _).1 (hFG i)
  let L : HomologicalComplex (FGModuleCat.{v} R) c :=
    K.liftObjectProperty (ModuleCat.isFG R) hFG
  let e : (F.mapHomologicalComplex c).obj L ≅ K := K.liftFGModuleCatIso hall
  have hsL : ∀ i : ι, i ∉ s → IsZero (L.X i) := fun i hi ↦
    IsZero.of_full_of_faithful_of_isZero F (L.X i) (hs i hi)
  rw [← eulerChar_eq_of_iso e, ← homologyEulerChar_eq_of_iso e]
  exact L.eulerChar_forgetFG_eq_homologyEulerChar_of_finset s hsL

section CochainComplex

variable (K : CochainComplex (FGModuleCat.{v} R) ℤ)

/-- Mathlib's {name}`finsum` homology Euler characteristic of a bounded complex of finitely
generated modules is the honest finite sum of the finranks of its homology objects. The homology on
the right is computed in {lean}`FGModuleCat R`; exactness of the forgetful functor identifies it
with the homology used on the left. -/
theorem homologyEulerChar_forgetFG_eq_sum_finrank [Nontrivial R] (a b : ℤ) [K.IsGE a]
    [K.IsLE b] {s : Finset ℤ} (hs : Finset.Icc a b ⊆ s) :
    homologyEulerChar
      (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K) =
      ∑ n ∈ s, (n.negOnePow : ℤ) * Module.finrank R (K.homology n) := by
  let F := forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)
  let _ : CochainComplex.IsGE ((F.mapHomologicalComplex _).obj K) a := by
    rw [CochainComplex.isGE_iff]
    intro i hi
    exact (K.exactAt_of_isGE a i hi).map F
  let _ : CochainComplex.IsLE ((F.mapHomologicalComplex _).obj K) b := by
    rw [CochainComplex.isLE_iff]
    intro i hi
    exact (K.exactAt_of_isLE b i hi).map F
  rw [homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset
    (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K) s]
  · apply Finset.sum_congr rfl
    intro n _
    rw [finrank_homology_forget K n]
    simp only [ComplexShape.eulerCharSignsUpInt_χ]
  · exact (finrankSupport_homology_subset_Icc
      (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K)
      a b).trans hs

/-- *Euler--Poincaré for a bounded cochain complex of finitely generated modules.* Over a Noetherian
ring with the rank-nullity property, Mathlib's Euler characteristic of the terms agrees with its
homology Euler characteristic after forgetting a bounded complex from {lean}`FGModuleCat R` to
{lean}`ModuleCat R`.

The source category makes every term and homology object finitely generated, hence of finite rank,
while the explicit bounds make both {name}`finsum`s finite. Consequently this equality does not rely
on either totalized junk value.
-/
theorem eulerChar_forgetFG_eq_homologyEulerChar [HasRankNullity.{v} R] (a b : ℤ)
    [K.IsStrictlyGE a]
    [K.IsStrictlyLE b] :
    eulerChar
        (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K) =
      homologyEulerChar
        (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex _).obj K) :=
  K.eulerChar_forgetFG_eq_homologyEulerChar_of_finset (Finset.Icc a b)
    (fun _ hn ↦ K.isZero_X_of_notMem_Icc a b hn)

end CochainComplex

end HomologicalComplex

namespace CochainComplex

variable {R : Type u} [Ring R] [IsNoetherianRing R] [HasRankNullity.{v} R]

/-- *Euler--Poincaré for a bounded cochain complex of finitely generated modules.* Over a Noetherian
ring with the rank-nullity property, such as $`\mathbb{Z}`, a strictly bounded cochain complex in
{lean}`ModuleCat R` whose terms are finitely generated has the same Euler characteristic as its
homology. -/
theorem eulerChar_eq_homologyEulerChar (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (hK : ∀ n, Module.Finite R (K.X n)) (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b] :
    K.eulerChar = K.homologyEulerChar :=
  K.eulerChar_eq_homologyEulerChar_of_finset (Finset.Icc a b)
    (fun _ hn ↦ K.isZero_X_of_notMem_Icc a b hn) (fun n _ ↦ hK n)

end CochainComplex
