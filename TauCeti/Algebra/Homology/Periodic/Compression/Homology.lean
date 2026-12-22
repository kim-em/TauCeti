/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.ModuleCat.Finrank
public import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Homology.Periodic.Compression.Acyclic
import scripts.DocRoles

set_option doc.verso true

/-!
# Homology of the periodic compression

Let $`K` be a strictly bounded cochain complex in a preadditive category with homology, and let
$`\Delta_n K` be its $`n`-periodic compression,
$`(\Delta_n K)^r = \bigoplus_{i \equiv r \bmod n} K^i`. The homology of $`\Delta_n K` in residue
$`r` is the direct sum of the homology objects of $`K` in the degrees congruent to $`r`:

$`H^r(\Delta_n K) \cong \bigoplus_{i \equiv r \bmod n} H^i(K)`.

The summand inclusions {forward}`TauCeti.PeriodicComplex.ιCompressionHomology` and projections
{forward}`TauCeti.PeriodicComplex.πCompressionHomology` are the maps induced on homology by the
inclusions and projections of the summands of $`\Delta_n K`. Over the degrees of the residue class
$`r` in an interval $`[a, b]` containing the support of $`K`, they form a biproduct bicone
({forward}`TauCeti.PeriodicComplex.isBilimitCompressionHomologyBicone`), which gives the isomorphism
{forward}`TauCeti.PeriodicComplex.compressionHomologyIso`. In particular, $`H^r(\Delta_n K)`
vanishes when the homology of $`K` vanishes in every degree congruent to $`r`
({forward}`TauCeti.PeriodicComplex.isZero_homology_compression`), and it is the homology of $`K` in
degree $`p` when that is the only degree of the class of $`r` where the homology of $`K` may be
nonzero ({forward}`TauCeti.PeriodicComplex.compressionHomologyIsoOfIsZero`). These two cases compute
the compression of complexes whose homology is spread out more sparsely than the period.

For complexes of vector spaces with finite-dimensional homology this computes dimensions. The
dimension of $`H^r(\Delta_n K)` is the sum of the dimensions of the $`H^i(K)` with $`i \equiv r`
({forward}`TauCeti.PeriodicComplex.finrank_homology_compression`), so for positive $`n` the total
dimension of the homology of $`\Delta_n K` is the total dimension of the homology of $`K`
({forward}`TauCeti.PeriodicComplex.sum_finrank_homology_compression`). Hence a
{forward_lean}`ZMod n`-graded complex of finite-dimensional vector spaces whose homology is
isomorphic to that of $`\Delta_n K`, for instance one chain homotopy equivalent to $`\Delta_n K`
(through {name}`HomotopyEquiv.toHomologyIso`), has total dimension at least the total dimension of
the homology of $`K` ({forward}`TauCeti.PeriodicComplex.sum_finrank_homology_le_sum_finrank_X`).

This is the rank inequality behind lower bounds for the number of generators of cyclically graded
complexes, such as Hamiltonian Floer complexes graded modulo twice the minimal Chern number: when
such a complex is chain homotopy equivalent to the compression of an integer-graded complex, its
number of generators is at least the total Betti number of that complex.

## References

* T. Stai, _The triangulated hull of periodic complexes_, Mathematical Research Letters *25*
  (2018), 199–236, Section 3.3.
* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in _The Floer memorial volume_,
  Progress in Mathematics *133* (1995), 483–524.
-/

public section

open CategoryTheory Limits Module

universe v u

namespace TauCeti.PeriodicComplex

variable {C : Type u} [Category.{v} C]

section HasZeroMorphisms

variable [HasZeroMorphisms C] [CategoryWithHomology C] (n : ℕ) (K : CochainComplex C ℤ)
  [HasCompression n K]

/-- The inclusion of the homology of {lean}`K` in degree {lean}`i` into the homology of its
{lean}`n`-periodic compression in residue {lean}`r`, induced by the inclusion of the summand of
degree {lean}`i`. It is zero when {lean}`i` does not lie in the residue class {lean}`r`. -/
noncomputable def ιCompressionHomology (r : ZMod n) (i : ℤ) :
    K.homology i ⟶ (compression n K).homology r :=
  (K.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp)).hom ≫
    ShortComplex.homologyMap (compressionScι n K r i) ≫
      ((compression n K).homologyIsoSc' (r - 1) r (r + 1) (by simp) (by simp)).inv

/-- The projection of the homology of the {lean}`n`-periodic compression of {lean}`K` in residue
{lean}`r` onto the homology of {lean}`K` in degree {lean}`i`, induced by the projection onto the
summand of degree {lean}`i`. It is zero when {lean}`i` does not lie in the residue class {lean}`r`.
-/
noncomputable def πCompressionHomology (r : ZMod n) (i : ℤ) :
    (compression n K).homology r ⟶ K.homology i :=
  ((compression n K).homologyIsoSc' (r - 1) r (r + 1) (by simp) (by simp)).hom ≫
    ShortComplex.homologyMap (compressionScπ n K r i) ≫
      (K.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp)).inv

/-- The inclusion of the homology in a degree outside the residue class {lean}`r` is zero. -/
@[simp]
lemma ιCompressionHomology_eq_zero (r : ZMod n) (i : ℤ) (hi : (i : ZMod n) ≠ r) :
    ιCompressionHomology n K r i = 0 := by
  simp [ιCompressionHomology, compressionScι_eq_zero n K r i hi]

/-- The projection onto the homology in a degree outside the residue class {lean}`r` is zero. -/
@[simp]
lemma πCompressionHomology_eq_zero (r : ZMod n) (i : ℤ) (hi : (i : ZMod n) ≠ r) :
    πCompressionHomology n K r i = 0 := by
  simp [πCompressionHomology, compressionScπ_eq_zero n K r i hi]

/-- The homology of {lean}`K` in a degree of the residue class {lean}`r` is a retract of the
homology of the compression in residue {lean}`r`. -/
@[reassoc (attr := simp)]
lemma ιCompressionHomology_πCompressionHomology (r : ZMod n) (i : ℤ) (hi : (i : ZMod n) = r) :
    ιCompressionHomology n K r i ≫ πCompressionHomology n K r i = 𝟙 _ := by
  have h : ShortComplex.homologyMap (compressionScι n K r i) ≫
      ShortComplex.homologyMap (compressionScπ n K r i) = 𝟙 _ := by
    rw [← ShortComplex.homologyMap_comp, compressionScι_compressionScπ n K r i hi,
      ShortComplex.homologyMap_id]
  simp [ιCompressionHomology, πCompressionHomology, reassoc_of% h]

/-- The retractions of the homology of {lean}`K` in two different degrees onto the homology of the
compression are orthogonal. -/
@[reassoc]
lemma ιCompressionHomology_πCompressionHomology_of_ne (r : ZMod n) {i j : ℤ} (hij : i ≠ j) :
    ιCompressionHomology n K r i ≫ πCompressionHomology n K r j = 0 := by
  have h : ShortComplex.homologyMap (compressionScι n K r i) ≫
      ShortComplex.homologyMap (compressionScπ n K r j) = 0 := by
    rw [← ShortComplex.homologyMap_comp, compressionScι_compressionScπ_of_ne n K r hij,
      ShortComplex.homologyMap_zero]
  simp [ιCompressionHomology, πCompressionHomology, reassoc_of% h]

/-- The *homology bicone of the compression* in residue {lean}`r`: the homology of the compression
in residue {lean}`r`, with the inclusions and projections of the homology of {lean}`K` in the
degrees of $`[a, b]` congruent to {lean}`r`. It is a biproduct bicone when {lean}`K` is supported in
$`[a, b]` ({forward}`TauCeti.PeriodicComplex.isBilimitCompressionHomologyBicone`). -/
@[expose, simps]
noncomputable def compressionHomologyBicone (a b : ℤ) (r : ZMod n) :
    Bicone fun i : ({i ∈ Finset.Icc a b | (i : ZMod n) = r} : Finset ℤ) ↦ K.homology i where
  pt := (compression n K).homology r
  π i := πCompressionHomology n K r i
  ι i := ιCompressionHomology n K r i
  ι_π i j := by
    split_ifs with h
    · subst h
      simpa using ιCompressionHomology_πCompressionHomology n K r i
          (Finset.mem_filter.1 i.property).2
    · exact ιCompressionHomology_πCompressionHomology_of_ne n K r fun h' ↦ h (Subtype.ext h')

end HasZeroMorphisms

section Preadditive

variable [Preadditive C] [CategoryWithHomology C] (n : ℕ) (K : CochainComplex C ℤ)
  [HasCompression n K] (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]

/-- For a complex supported in $`[a, b]`, the identity of the homology of the compression in residue
{lean}`r` is the sum, over the degrees of $`[a, b]` congruent to {lean}`r`, of the projections onto
the homology of {lean}`K` followed by the inclusions. -/
lemma sum_πCompressionHomology_ιCompressionHomology (r : ZMod n) :
    ∑ i ∈ ({i ∈ Finset.Icc a b | (i : ZMod n) = r} : Finset ℤ),
      πCompressionHomology n K r i ≫ ιCompressionHomology n K r i = 𝟙 _ := by
  -- Outside `[a, b]` the homology of `K` vanishes, so the sum may run over `[a - 1, b + 1]`, where
  -- it is induced by the decomposition of the identity of the short complex of the compression.
  rw [Finset.sum_filter_of_ne fun i _ h ↦ by_contra fun hi ↦ h (by simp [hi]),
    Finset.sum_subset (Finset.Icc_subset_Icc (by omega : a - 1 ≤ a) (by omega : b ≤ b + 1))
      fun i _ hi ↦ ?_]
  · have hsum : ∑ i ∈ Finset.Icc (a - 1) (b + 1),
        ShortComplex.homologyMap (compressionScπ n K r i ≫ compressionScι n K r i) = 𝟙 _ := by
      have := (ShortComplex.homologyFunctor C).map_sum
        (fun i ↦ compressionScπ n K r i ≫ compressionScι n K r i) (Finset.Icc (a - 1) (b + 1))
      rw [sum_compressionScπ_compressionScι n K a b r, CategoryTheory.Functor.map_id] at this
      simp only [ShortComplex.homologyFunctor_map] at this
      exact this.symm
    have hsum' : ∑ i ∈ Finset.Icc (a - 1) (b + 1),
        ShortComplex.homologyMap (compressionScπ n K r i) ≫
          ShortComplex.homologyMap (compressionScι n K r i) ≫
            ((compression n K).homologyIsoSc' (r - 1) r (r + 1) (by simp) (by simp)).inv =
        ((compression n K).homologyIsoSc' (r - 1) r (r + 1) (by simp) (by simp)).inv := by
      simp_rw [← Category.assoc, ← ShortComplex.homologyMap_comp]
      rw [← Preadditive.sum_comp, hsum, Category.id_comp]
    simp only [πCompressionHomology, ιCompressionHomology, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Preadditive.comp_sum, hsum', Iso.hom_inv_id]
  · rw [(K.isZero_homology_of_notMem_Icc a b hi).eq_of_tgt (πCompressionHomology n K r i) 0,
      zero_comp]

/-- For a complex supported in $`[a, b]`, the homology of the compression in residue {lean}`r` is
the biproduct of the homology objects of {lean}`K` in the degrees of $`[a, b]` congruent to
{lean}`r`. -/
noncomputable def isBilimitCompressionHomologyBicone (r : ZMod n) :
    (compressionHomologyBicone n K a b r).IsBilimit :=
  isBilimitOfTotal _ <| by
    simp only [compressionHomologyBicone_π, compressionHomologyBicone_ι]
    exact (Finset.sum_coe_sort _ fun i ↦ πCompressionHomology n K r i ≫
      ιCompressionHomology n K r i).trans (sum_πCompressionHomology_ιCompressionHomology n K a b r)

include a b in
/-- For a complex supported in $`[a, b]` whose homology vanishes in every degree of the residue
class {lean}`r`, the homology of its {lean}`n`-periodic compression in residue {lean}`r` vanishes.
-/
lemma isZero_homology_compression (r : ZMod n)
    (h : ∀ i : ℤ, (i : ZMod n) = r → IsZero (K.homology i)) :
    IsZero ((compression n K).homology r) := by
  rw [IsZero.iff_id_eq_zero, ← sum_πCompressionHomology_ιCompressionHomology n K a b r]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [(h i (Finset.mem_filter.1 hi).2).eq_of_tgt (πCompressionHomology n K r i) 0, zero_comp]

include a b in
/-- For a complex supported in $`[a, b]` whose homology vanishes in the degrees of the residue class
{lean}`r` other than {lean}`p`, the projection of the homology of the compression in residue
{lean}`r` onto the homology of {lean}`K` in degree {lean}`p`, followed by the inclusion back, is the
identity. -/
@[reassoc]
lemma πCompressionHomology_ιCompressionHomology_of_isZero (r : ZMod n) (p : ℤ)
    (h : ∀ i : ℤ, (i : ZMod n) = r → i ≠ p → IsZero (K.homology i)) :
    πCompressionHomology n K r p ≫ ιCompressionHomology n K r p = 𝟙 _ := by
  rw [← sum_πCompressionHomology_ιCompressionHomology n K a b r, Finset.sum_eq_single p]
  · intro i hi hip
    rw [(h i (Finset.mem_filter.1 hi).2 hip).eq_of_tgt (πCompressionHomology n K r i) 0,
      zero_comp]
  · intro hp
    by_cases hpr : (p : ZMod n) = r
    · have hp' : p ∉ Finset.Icc a b := fun h' ↦ hp (Finset.mem_filter.2 ⟨h', hpr⟩)
      rw [(K.isZero_homology_of_notMem_Icc a b hp').eq_of_tgt (πCompressionHomology n K r p) 0,
        zero_comp]
    · rw [πCompressionHomology_eq_zero n K r p hpr, zero_comp]

/-- For a complex supported in $`[a, b]` whose homology vanishes in the degrees of the residue class
{lean}`r` other than {lean}`p`, the homology of its {lean}`n`-periodic compression in residue
{lean}`r` is the homology of {lean}`K` in degree {lean}`p`: $`H^r(\Delta_n K) \cong H^p(K)`. The
isomorphism is the projection {name}`πCompressionHomology` onto the summand of degree {lean}`p`,
with inverse the inclusion {name}`ιCompressionHomology`. -/
noncomputable def compressionHomologyIsoOfIsZero (r : ZMod n) (p : ℤ) (hp : (p : ZMod n) = r)
    (h : ∀ i : ℤ, (i : ZMod n) = r → i ≠ p → IsZero (K.homology i)) :
    (compression n K).homology r ≅ K.homology p where
  hom := πCompressionHomology n K r p
  inv := ιCompressionHomology n K r p
  hom_inv_id := πCompressionHomology_ιCompressionHomology_of_isZero n K a b r p h
  inv_hom_id := ιCompressionHomology_πCompressionHomology n K r p hp

@[simp]
lemma compressionHomologyIsoOfIsZero_hom (r : ZMod n) (p : ℤ) (hp : (p : ZMod n) = r)
    (h : ∀ i : ℤ, (i : ZMod n) = r → i ≠ p → IsZero (K.homology i)) :
    (compressionHomologyIsoOfIsZero n K a b r p hp h).hom = πCompressionHomology n K r p :=
  (rfl)

@[simp]
lemma compressionHomologyIsoOfIsZero_inv (r : ZMod n) (p : ℤ) (hp : (p : ZMod n) = r)
    (h : ∀ i : ℤ, (i : ZMod n) = r → i ≠ p → IsZero (K.homology i)) :
    (compressionHomologyIsoOfIsZero n K a b r p hp h).inv = ιCompressionHomology n K r p :=
  (rfl)

/-- For a complex supported in $`[a, b]`, the homology of its {lean}`n`-periodic compression in
residue {lean}`r` is isomorphic to the biproduct of the homology objects of {lean}`K` in the degrees
of $`[a, b]` congruent to {lean}`r`: $`H^r(\Delta_n K) \cong \bigoplus_{i \equiv r} H^i(K)`. -/
noncomputable def compressionHomologyIso [HasFiniteBiproducts C] (r : ZMod n) :
    (compression n K).homology r ≅
      ⨁ fun i : ({i ∈ Finset.Icc a b | (i : ZMod n) = r} : Finset ℤ) ↦ K.homology i :=
  biproduct.uniqueUpToIso _ (isBilimitCompressionHomologyBicone n K a b r)

/-- The isomorphism {name}`compressionHomologyIso`, followed by the projection onto the summand of
degree {lean}`i`, is the projection {name}`πCompressionHomology`. -/
@[reassoc (attr := simp)]
lemma compressionHomologyIso_hom_π [HasFiniteBiproducts C] (r : ZMod n)
    (i : ({i ∈ Finset.Icc a b | (i : ZMod n) = r} : Finset ℤ)) :
    (compressionHomologyIso n K a b r).hom ≫ biproduct.π _ i = πCompressionHomology n K r i :=
  biproduct.lift_π _ _

/-- The inclusion of the summand of degree {lean}`i`, followed by the inverse of
{name}`compressionHomologyIso`, is the inclusion {name}`ιCompressionHomology`. -/
@[reassoc (attr := simp)]
lemma ι_compressionHomologyIso_inv [HasFiniteBiproducts C] (r : ZMod n)
    (i : ({i ∈ Finset.Icc a b | (i : ZMod n) = r} : Finset ℤ)) :
    biproduct.ι _ i ≫ (compressionHomologyIso n K a b r).inv = ιCompressionHomology n K r i :=
  biproduct.ι_desc _ _

end Preadditive

section ModuleCat

variable {k : Type u} [DivisionRing k] (n : ℕ) (K : CochainComplex (ModuleCat.{v} k) ℤ)
  [HasCompression n K] (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]

/-- For a complex of vector spaces supported in $`[a, b]` with finite-dimensional homology, the
dimension of the homology of its {lean}`n`-periodic compression in residue {lean}`r` is the sum of
the dimensions of its homology in the degrees congruent to {lean}`r`. -/
theorem finrank_homology_compression [∀ i, Module.Finite k (K.homology i)] (r : ZMod n) :
    finrank k ((compression n K).homology r) =
      ∑ i ∈ ({i ∈ Finset.Icc a b | (i : ZMod n) = r} : Finset ℤ), finrank k (K.homology i) := by
  rw [(compressionHomologyIso n K a b r ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv.finrank_eq,
    Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort _ fun i ↦ finrank k (K.homology i)

/-- For positive {lean}`n` and a complex of vector spaces supported in $`[a, b]` with
finite-dimensional homology, the total dimension of the homology of its {lean}`n`-periodic
compression is the total dimension of its homology. -/
theorem sum_finrank_homology_compression [NeZero n] [∀ i, Module.Finite k (K.homology i)] :
    ∑ r : ZMod n, finrank k ((compression n K).homology r) =
      ∑ i ∈ Finset.Icc a b, finrank k (K.homology i) := by
  simp_rw [finrank_homology_compression n K a b]
  exact Finset.sum_fiberwise _ _ _

/-- *The rank inequality for cyclically graded complexes.* Let {lean}`K` be a complex of vector
spaces supported in $`[a, b]`, and let {lean}`D` be a {lean}`ZMod n`-graded complex of
finite-dimensional vector spaces, for positive {lean}`n`, whose homology is isomorphic in each
residue to that of the {lean}`n`-periodic compression of {lean}`K`. Then the total dimension of
{lean}`D` is at least the total dimension of the homology of {lean}`K`, which is finite-dimensional
in each degree. A chain homotopy equivalence {lean}`e` between {lean}`D` and the compression
supplies the isomorphisms as {name}`HomotopyEquiv.toHomologyIso` applied to $`e`. -/
theorem sum_finrank_homology_le_sum_finrank_X [NeZero n]
    (D : HomologicalComplex (ModuleCat.{v} k) (ComplexShape.up (ZMod n)))
    [∀ r, Module.Finite k (D.X r)] (e : ∀ r, D.homology r ≅ (compression n K).homology r) :
    ∑ i ∈ Finset.Icc a b, finrank k (K.homology i) ≤ ∑ r : ZMod n, finrank k (D.X r) := by
  -- The homology of `K` in degree `i` is a retract of that of `D` in residue `i`, which is a
  -- subquotient of the finite-dimensional `D.X i`.
  have : ∀ i, Module.Finite k (K.homology i) := fun i ↦ by
    have : Module.Finite k (D.sc i).X₂ := inferInstanceAs (Module.Finite k (D.X i))
    have : Module.Finite k (D.homology i) := (D.sc i).finite_homology
    have h : (ιCompressionHomology n K i i ≫ (e i).inv) ≫
        ((e i).hom ≫ πCompressionHomology n K i i) = 𝟙 _ := by
      simp
    exact Module.Finite.of_injective _
      (Function.LeftInverse.injective (g := ((e i).hom ≫ πCompressionHomology n K i i).hom)
        fun x ↦ congr(ModuleCat.Hom.hom $h x))
  rw [← sum_finrank_homology_compression n K a b]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [← (e r).toLinearEquiv.finrank_eq]
  exact D.finrank_homology_le_finrank_X r

end ModuleCat

end TauCeti.PeriodicComplex
