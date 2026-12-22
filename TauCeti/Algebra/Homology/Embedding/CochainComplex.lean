/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Data.Int.Interval
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounded cochain complexes and their canonical truncations

Mathlib records the boundedness of a cochain complex indexed by $`\mathbb{Z}` in the classes
{name}`CochainComplex.IsStrictlyGE` and {name}`CochainComplex.IsStrictlyLE`, and converts them into
vanishing statements one strict inequality at a time. An argument that runs over the degrees of a
bounded complex instead wants the two bounds packaged as a single finite interval
{forward_lean}`Finset.Icc (a : ℤ) b`, so that membership in the summation range is the only case
distinction left.

This file records the resulting two statements: outside {forward_lean}`Finset.Icc (a : ℤ) b`, the
terms of a strictly bounded complex vanish, while its cohomology vanishes under the corresponding
cohomological bounds. They are the finiteness input to alternating-sum (Euler characteristic)
computations over a bounded complex. It also records that a strict upper bound passes along a
morphism which is an epimorphism in each degree, and that the canonical truncation
{name}`CochainComplex.truncGE` of $`K` at $`a` keeps an upper bound of $`K`. It describes the
canonical truncation $`\tau_{\le n} K` of a complex strictly bounded below by $`n`, and the cokernel
sequence {name}`CochainComplex.shortComplexTruncLE` (at $`K` and $`n`) of the inclusion
$`\tau^{\le n} K \to K`: the inclusion is a
quasi-isomorphism when $`K` is exact in degrees $`> n`, and the cokernel is exact in degrees at most
$`n` and keeps the strict bounds of $`K`. The canonical maps between lower truncations at different
bounds are {forward}`CochainComplex.truncGETransition`. In the lowest degree $`n` of a complex
strictly bounded below by $`n`, the cohomology is the kernel of the differential.

## Main results

* {forward}`CochainComplex.isZero_X_of_notMem_Icc`: the terms vanish outside the bounding interval.
* {forward}`CochainComplex.isZero_homology_of_notMem_Icc`: the cohomology vanishes outside the
  bounding interval.
* {forward}`CochainComplex.isStrictlyLE_of_epi`: a strict upper bound passes along a morphism which
  is an epimorphism in each degree.
* {forward}`CochainComplex.isStrictlyLE_truncGE`: the truncation {name}`CochainComplex.truncGE` of
  $`K` at $`a` is strictly bounded above by any strict upper bound of $`K`.
* {forward}`CochainComplex.isZero_truncLE_X_of_ne`, {forward}`CochainComplex.truncLEXIsoHomology`:
  if $`K` is strictly bounded below by $`n`, then {name}`CochainComplex.truncLE` of $`K` at $`n` is
  concentrated in degree $`n`, where it is the cohomology {name}`HomologicalComplex.homology` of
  $`K` in degree $`n`, naturally in $`K`.
* {forward}`CochainComplex.truncGETruncLEXIsoHomologyNatIso`: for any complex $`K`, the degree $`n`
  term of $`\tau^{\le n} \tau^{\ge n} K` is the cohomology {name}`HomologicalComplex.homology` of
  $`K` in degree $`n`, naturally in $`K`;
  {forward}`CochainComplex.truncGETruncLEXIsoHomologyNatIso_hom_app_homologyMap_πTruncGE` describes
  its components.
* {forward}`CochainComplex.isGE_shortComplexTruncLE_X₃`,
  {forward}`CochainComplex.isStrictlyGE_shortComplexTruncLE_X₃`: the cokernel of
  $`\tau^{\le n} K \to K` is exact in degrees at most $`n` and keeps the strict lower bounds of
  $`K`.
* {forward}`CochainComplex.quasiIso_shortComplexTruncLE_f`,
  {forward}`CochainComplex.isStrictlyLE_shortComplexTruncLE_X₃`: the inclusion
  $`\tau^{\le n} K \to K` is a quasi-isomorphism when $`K` is exact in degrees $`> n`, and its
  cokernel keeps the strict upper bounds of $`K`.
* {forward}`CochainComplex.truncGETransition`: canonical maps between lower truncations at different
  bounds.
* {forward}`CochainComplex.homologyIsoKernel`: the cohomology of a complex strictly bounded below by
  $`n` in degree $`n` is the kernel of its differential out of degree $`n`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]

/-- A strictly bounded cochain complex is zero outside any interval supplied by its bounds. -/
theorem isZero_X_of_notMem_Icc (K : CochainComplex A ℤ) (a b : ℤ) [K.IsStrictlyGE a]
    [K.IsStrictlyLE b] {n : ℤ} (hn : n ∉ Finset.Icc a b) : IsZero (K.X n) := by
  obtain h | h : n < a ∨ b < n := by simp only [Finset.mem_Icc] at hn; omega
  exacts [K.isZero_of_isStrictlyGE a n h, K.isZero_of_isStrictlyLE b n h]

/-- The homology of a cochain complex is zero outside any interval supplied by its cohomological
bounds. -/
theorem isZero_homology_of_notMem_Icc (K : CochainComplex A ℤ) (a b : ℤ) [K.IsGE a]
    [K.IsLE b] {n : ℤ} [K.HasHomology n] (hn : n ∉ Finset.Icc a b) :
    IsZero (K.homology n) := by
  obtain h | h : n < a ∨ b < n := by simp only [Finset.mem_Icc] at hn; omega
  exacts [K.isZero_of_isGE a n h, K.isZero_of_isLE b n h]

/-- A cochain complex receiving a morphism that is an epimorphism in each degree from a complex
strictly bounded above by {lean}`n` is strictly bounded above by {lean}`n`. -/
theorem isStrictlyLE_of_epi {K L : CochainComplex A ℤ} (f : K ⟶ L) [∀ i, Epi (f.f i)] (n : ℤ)
    [K.IsStrictlyLE n] : L.IsStrictlyLE n :=
  (L.isStrictlyLE_iff n).2 fun i hi ↦ (K.isZero_of_isStrictlyLE n i hi).of_epi (f.f i)

/-- The canonical truncation {lean}`K.truncGE a` of a complex strictly bounded above by {lean}`b` is
still strictly bounded above by {lean}`b`: its terms are those of {lean}`K` in degrees $`> a`, a
quotient of {lean}`K.X a` in degree {lean}`a`, and zero below. -/
instance isStrictlyLE_truncGE [HasZeroObject A] (K : CochainComplex A ℤ) [∀ i, K.HasHomology i]
    (a b : ℤ) [K.IsStrictlyLE b] : (K.truncGE a).IsStrictlyLE b := by
  rw [isStrictlyLE_iff]
  intro i hi
  rcases lt_trichotomy a i with h | rfl | h
  · exact (K.isZero_of_isStrictlyLE b i).of_iso (K.truncGEXIso a i)
  · exact ((K.isZero_of_isStrictlyLE b a).of_epi (K.pOpcycles a)).of_iso
      (K.truncGEXIsoOpcycles a)
  · exact (K.truncGE a).isZero_of_isStrictlyGE a i

section HomologyIsoKernel

variable (K : CochainComplex A ℤ) (n : ℤ) [K.IsStrictlyGE n] [K.HasHomology n]
  [HasKernel (K.d n (n + 1))]

/-- The cohomology in degree {lean}`n` of a cochain complex strictly bounded below by {lean}`n` is
the kernel of its differential {lean}`K.d n (n + 1)`, as no differential enters degree {lean}`n`. -/
noncomputable def homologyIsoKernel : K.homology n ≅ kernel (K.d n (n + 1)) :=
  (K.isoHomologyπ (n - 1) n (by simp)
      ((K.isZero_of_isStrictlyGE n (n - 1) (by omega)).eq_of_src _ _)).symm ≪≫
    (K.cyclesIsKernel n (n + 1) (by simp)).conePointUniqueUpToIso
      (t := KernelFork.ofι _ (kernel.condition _)) (kernelIsKernel _)

/-- Under {name}`CochainComplex.homologyIsoKernel`, the projection of the cycles onto the cohomology
in degree {lean}`n` is the identification of the cycles with the kernel of {lean}`K.d n (n + 1)`. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_homologyIsoKernel_hom :
    K.homologyπ n ≫ (K.homologyIsoKernel n).hom =
      kernel.lift (K.d n (n + 1)) (K.iCycles n) (by simp) := by
  refine (cancel_mono (kernel.ι (K.d n (n + 1)))).1 ?_
  simp only [homologyIsoKernel, Iso.trans_hom, Iso.symm_hom, Category.assoc, kernel.lift_ι]
  have h := IsLimit.conePointUniqueUpToIso_hom_comp (K.cyclesIsKernel n (n + 1) (by simp))
    (kernelIsKernel (K.d n (n + 1))) WalkingParallelPair.zero
  simp only [Fork.ofι_π_app] at h
  simp [h]

end HomologyIsoKernel

section Truncation

variable [HasZeroObject A] (K : CochainComplex A ℤ) [∀ i, K.HasHomology i]

/-- The canonical truncation {lean}`K.truncLE n` of a complex strictly bounded below by {lean}`n` is
concentrated in degree {lean}`n`. -/
lemma isZero_truncLE_X_of_ne (n : ℤ) [K.IsStrictlyGE n] (i : ℤ) (hi : i ≠ n) :
    IsZero ((K.truncLE n).X i) := by
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact (K.truncLE n).isZero_of_isStrictlyGE n i hi
  · exact (K.truncLE n).isZero_of_isStrictlyLE n i hi

/-- The cycles of the canonical truncation {lean}`K.truncLE n` in degree {lean}`n` are its whole
degree {lean}`n` term, since its degree $`n + 1` term vanishes. -/
instance isIso_truncLE_iCycles (n : ℤ) : IsIso ((K.truncLE n).iCycles n) :=
  (K.truncLE n).isIso_iCycles n (n + 1) (by simp)
    (((K.truncLE n).isZero_of_isStrictlyLE n (n + 1) (by omega)).eq_of_tgt _ _)

/-- The degree {lean}`n` term of the canonical truncation {lean}`K.truncLE n` of a complex strictly
bounded below by {lean}`n` is the cohomology {lean}`K.homology n`: it is concentrated in degree
{lean}`n`, and the truncation does not change the cohomology in degree {lean}`n`. -/
noncomputable def truncLEXIsoHomology (n : ℤ) [K.IsStrictlyGE n] :
    (K.truncLE n).X n ≅ K.homology n :=
  have := (K.truncLE n).isIso_homologyπ (n - 1) n (by simp)
    ((K.isZero_truncLE_X_of_ne n (n - 1) (by omega)).eq_of_src _ _)
  (asIso ((K.truncLE n).iCycles n)).symm ≪≫ asIso ((K.truncLE n).homologyπ n) ≪≫
    asIso (HomologicalComplex.homologyMap (K.ιTruncLE n) n)

/-- On cycles, {name}`CochainComplex.truncLEXIsoHomology` is the projection to cohomology followed
by the map induced on cohomology by the truncation morphism {lean}`K.ιTruncLE n`. -/
@[reassoc (attr := simp)]
lemma iCycles_truncLEXIsoHomology_hom (n : ℤ) [K.IsStrictlyGE n] :
    (K.truncLE n).iCycles n ≫ (K.truncLEXIsoHomology n).hom =
      (K.truncLE n).homologyπ n ≫ HomologicalComplex.homologyMap (K.ιTruncLE n) n := by
  simp [truncLEXIsoHomology]

/-- The isomorphism {name}`CochainComplex.truncLEXIsoHomology` is natural. -/
@[reassoc]
lemma truncLEXIsoHomology_hom_naturality {L : CochainComplex A ℤ} [∀ i, L.HasHomology i]
    (φ : K ⟶ L) (n : ℤ) [K.IsStrictlyGE n] [L.IsStrictlyGE n] :
    (truncLEMap φ n).f n ≫ (L.truncLEXIsoHomology n).hom =
      (K.truncLEXIsoHomology n).hom ≫ HomologicalComplex.homologyMap φ n := by
  rw [← cancel_epi ((K.truncLE n).iCycles n)]
  simp [← HomologicalComplex.cyclesMap_i_assoc, ← HomologicalComplex.cyclesMap_comp_assoc]

end Truncation

section TruncGETruncLE

variable (A) [HasZeroObject A] [CategoryWithHomology A]

/-- The degree {lean}`n` term of the canonical truncation $`\tau^{\le n} \tau^{\ge n} K` is the
cohomology {name}`HomologicalComplex.homology` of $`K` in degree $`n`, naturally in $`K`:
{name}`CochainComplex.truncGE` of $`K` at $`n` is strictly bounded below by {lean}`n`, so this is
{name}`CochainComplex.truncLEXIsoHomology` for {name}`CochainComplex.truncGE` of $`K` at $`n`,
followed by the inverse of the map induced on cohomology in degree {lean}`n` by the projection
$`K \to \tau^{\ge n} K`. -/
noncomputable def truncGETruncLEXIsoHomologyNatIso (n : ℤ) :
    (ComplexShape.embeddingUpIntGE n).truncGEFunctor A ⋙
        (ComplexShape.embeddingUpIntLE n).truncLEFunctor A ⋙
          HomologicalComplex.eval A (ComplexShape.up ℤ) n ≅
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n :=
  have (K : CochainComplex A ℤ) : IsIso (HomologicalComplex.homologyMap (K.πTruncGE n) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 (K.quasiIsoAt_πTruncGE n n le_rfl)
  NatIso.ofComponents
    (fun (K : CochainComplex A ℤ) ↦ (K.truncGE n).truncLEXIsoHomology n ≪≫
      (asIso (HomologicalComplex.homologyMap (K.πTruncGE n) n)).symm)
    fun {K L : CochainComplex A ℤ} f ↦ by
      dsimp
      rw [reassoc_of% truncLEXIsoHomology_hom_naturality (K.truncGE n) (L := L.truncGE n)
        (truncGEMap f n) n, Category.assoc]
      refine (cancel_epi ((K.truncGE n).truncLEXIsoHomology n).hom).2 ?_
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp,
        ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
      congr 1
      exact πTruncGE_naturality f n

/-- Followed by the map induced on cohomology by the projection {lean}`K ⟶ K.truncGE n`, the
component of {name}`CochainComplex.truncGETruncLEXIsoHomologyNatIso` at {lean}`K` is
{name}`CochainComplex.truncLEXIsoHomology` for {lean}`K.truncGE n`. -/
@[reassoc (attr := simp)]
lemma truncGETruncLEXIsoHomologyNatIso_hom_app_homologyMap_πTruncGE (n : ℤ)
    (K : CochainComplex A ℤ) :
    (truncGETruncLEXIsoHomologyNatIso A n).hom.app K ≫
        HomologicalComplex.homologyMap (K.πTruncGE n) n =
      ((K.truncGE n).truncLEXIsoHomology n).hom := by
  simp [truncGETruncLEXIsoHomologyNatIso]

end TruncGETruncLE

section Abelian

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ)

/-- The cokernel of {lean}`K.truncLE n ⟶ K` is exact in degrees at most {lean}`n`. -/
instance isGE_shortComplexTruncLE_X₃ (n : ℤ) : (K.shortComplexTruncLE n).X₃.IsGE (n + 1) :=
  ((ComplexShape.Embedding.embeddingUpInt_areComplementary n (n + 1) rfl).isSupportedOutside₁_iff
    _).1 (K.shortComplexTruncLE_X₃_isSupportedOutside _)

/-- The cokernel of {lean}`K.truncLE n ⟶ K`, a quotient of {lean}`K` in each degree, is strictly
bounded below by any strict lower bound of {lean}`K`. -/
instance isStrictlyGE_shortComplexTruncLE_X₃ (m n : ℤ) [K.IsStrictlyGE m] :
    (K.shortComplexTruncLE n).X₃.IsStrictlyGE m := by
  rw [isStrictlyGE_iff]
  intro i hi
  have := ((K.shortComplexTruncLE_shortExact n).map_of_exact
    (HomologicalComplex.eval C (ComplexShape.up ℤ) i)).epi_g
  exact IsZero.of_epi ((K.shortComplexTruncLE n).g.f i) (K.isZero_of_isStrictlyGE m i hi)

/-- The inclusion {lean}`K.truncLE n ⟶ K` of the canonical truncation, the first map of
{lean}`K.shortComplexTruncLE n`, is a quasi-isomorphism when {lean}`K` is exact in degrees $`> n`.
-/
instance quasiIso_shortComplexTruncLE_f (n : ℤ) [K.IsLE n] :
    QuasiIso (K.shortComplexTruncLE n).f := by
  dsimp [HomologicalComplex.shortComplexTruncLE]
  exact (K.quasiIso_ιTruncLE_iff n).2 inferInstance

/-- The cokernel of the inclusion {lean}`K.truncLE n ⟶ K` is a quotient of {lean}`K`, so it is
strictly bounded above by any strict upper bound of {lean}`K`. -/
instance isStrictlyLE_shortComplexTruncLE_X₃ (n b : ℤ) [K.IsStrictlyLE b] :
    (K.shortComplexTruncLE n).X₃.IsStrictlyLE b :=
  isStrictlyLE_of_epi (K := K) (K.shortComplexTruncLE n).g b

end Abelian

/-- The canonical transition from a lower truncation bound to a higher one. -/
noncomputable def truncGETransition [HasZeroObject A] (K : CochainComplex A ℤ)
    [∀ i, K.HasHomology i] (a b : ℤ) (hab : a ≤ b) : K.truncGE a ⟶ K.truncGE b :=
  have : (K.truncGE b).IsStrictlyGE a := (K.truncGE b).isStrictlyGE_of_ge a b hab
  truncGEMap (K.πTruncGE b) a ≫ inv ((K.truncGE b).πTruncGE a)

/-- The truncation projections commute with the transition between truncation bounds. -/
@[reassoc (attr := simp)]
lemma πTruncGE_truncGETransition [HasZeroObject A] (K : CochainComplex A ℤ)
    [∀ i, K.HasHomology i] (a b : ℤ) (hab : a ≤ b) :
    K.πTruncGE a ≫ K.truncGETransition a b hab = K.πTruncGE b := by
  have : (K.truncGE b).IsStrictlyGE a := (K.truncGE b).isStrictlyGE_of_ge a b hab
  rw [truncGETransition, ← Category.assoc, πTruncGE_naturality, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

section TruncGETransition

variable [HasZeroObject A] (K : CochainComplex A ℤ) [∀ i, K.HasHomology i]

instance (a : ℤ) : Epi (K.πTruncGE a) :=
  inferInstanceAs (Epi (HomologicalComplex.πTruncGE K (ComplexShape.embeddingUpIntGE a)))

/-- Transitioning between equal truncation bounds is the identity. -/
@[simp]
lemma truncGETransition_self (a : ℤ) : K.truncGETransition a a le_rfl = 𝟙 _ := by
  apply (cancel_epi (K.πTruncGE a)).1
  simp

/-- Transitions between truncation bounds compose. -/
@[reassoc (attr := simp)]
lemma truncGETransition_comp (a b d : ℤ) (hab : a ≤ b) (hbd : b ≤ d) :
    K.truncGETransition a b hab ≫ K.truncGETransition b d hbd =
      K.truncGETransition a d (hab.trans hbd) := by
  apply (cancel_epi (K.πTruncGE a)).1
  simp

/-- Transitions between truncation bounds are natural in the complex. -/
@[reassoc]
lemma truncGETransition_naturality {L : CochainComplex A ℤ} [∀ i, L.HasHomology i]
    (f : K ⟶ L) (a b : ℤ) (hab : a ≤ b) :
    K.truncGETransition a b hab ≫ truncGEMap f b =
      truncGEMap f a ≫ L.truncGETransition a b hab := by
  apply (cancel_epi (K.πTruncGE a)).1
  simp only [πTruncGE_truncGETransition_assoc, πTruncGE_naturality_assoc,
    πTruncGE_naturality, πTruncGE_truncGETransition]

end TruncGETransition

end CochainComplex
