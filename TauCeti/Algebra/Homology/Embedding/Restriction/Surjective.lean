/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Boundary
public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.Algebra.Homology.Embedding.Restriction.Homology
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction along surjective embeddings of complex shapes

An embedding of complex shapes {forward_lean}`(e : ComplexShape.Embedding c c')` which reflects the
relations ({name}`ComplexShape.Embedding.IsRelIff`) and whose index map
{name}`ComplexShape.Embedding.f` of $`e` is surjective identifies the two shapes: it carries
previous and next indices of $`c` to those of $`c'`
({forward}`ComplexShape.Embedding.prev_f_of_surjective`,
{forward}`ComplexShape.Embedding.next_f_of_surjective`). So the restriction of a complex along $`e`
has, at every index $`j`, the homology of the complex at the image of $`j` under
{name}`ComplexShape.Embedding.f` of $`e`
({forward}`HomologicalComplex.restrictionHomologyIsoOfSurjective`), naturally in the complex
({forward}`HomologicalComplex.homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom`)
and sending the class of a cycle to the class of the same cycle
({forward}`HomologicalComplex.liftCycles_homologyπ_restrictionHomologyIsoOfSurjective_hom`). This is
Mathlib's {name}`HomologicalComplex.restrictionHomologyIso`, whose compatibility hypotheses on
previous and next indices then hold at every index. It is the map in homology of the identification
of the short complexes of the restriction at $`j` and of the complex at the image of $`j` under
{name}`ComplexShape.Embedding.f` of $`e`
({forward}`HomologicalComplex.restrictionScIsoOfSurjective`,
{forward}`HomologicalComplex.homologyMap_restrictionScIsoOfSurjective_hom`). In particular,
restriction along such an embedding preserves and reflects quasi-isomorphisms
({forward}`HomologicalComplex.quasiIso_restrictionMap_iff_of_surjective`). Such embeddings are given
by bijections of indices compatible with the relations ({name}`ComplexShape.Embedding.mk'`); they
are used to read a complex, or the pages of a spectral sequence, in other coordinates.

The renumbering $`n \mapsto n + k` of chain complexes indexed by $`\mathbb{Z}` is such an embedding
({forward}`ComplexShape.embeddingDown'Add_f_surjective`). For it, the comparison is stated with the
transports {name}`HomologicalComplex.XIsoOfEq` between degrees $`n + k` and $`n'` with $`n + k = n'`
({forward}`ChainComplex.restrictionAddHomologyIso`), so that it applies to the shifted complexes
that appear in long exact sequences, such as $`n \mapsto n + 2` and $`n \mapsto n - 2`.

## Main definitions

* {forward}`HomologicalComplex.restrictionScIsoOfSurjective`: the short complexes of a restriction
  along a surjective embedding of complex shapes.
* {forward}`HomologicalComplex.restrictionHomologyIsoOfSurjective`: the homology of a restriction
  along a surjective embedding of complex shapes.
* {forward}`ChainComplex.restrictionAddHomologyIso`: the homology of the restriction of a chain
  complex indexed by $`\mathbb{Z}` along $`n \mapsto n + k`, in degree $`n`, is its homology in
  degree $`n + k`.
-/

public section

open CategoryTheory Limits

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  [e.IsRelIff]

/-- An embedding of complex shapes which is surjective and reflects the relations carries previous
indices to previous indices. -/
lemma prev_f_of_surjective (he : Function.Surjective e.f) (j : ι) :
    c'.prev (e.f j) = e.f (c.prev j) :=
  have : e.IsTruncLE := { mem_prev := fun {i' _} _ ↦ he i' }
  e.prev_f rfl

/-- An embedding of complex shapes which is surjective and reflects the relations carries next
indices to next indices. -/
lemma next_f_of_surjective (he : Function.Surjective e.f) (j : ι) :
    c'.next (e.f j) = e.f (c.next j) :=
  have : e.IsTruncGE := { mem_next := fun {_ k'} _ ↦ he k' }
  e.next_f rfl

end ComplexShape.Embedding

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι ι' : Type*} {c : ComplexShape ι}
  {c' : ComplexShape ι'} (e : c.Embedding c') [e.IsRelIff] (he : Function.Surjective e.f)

/-- The homology of the restriction of a complex along a surjective embedding of complex shapes
which reflects the relations is the homology of the complex at the corresponding index {lean}`j'`,
the image of {lean}`j`. -/
noncomputable def restrictionHomologyIsoOfSurjective (K : HomologicalComplex C c') (j : ι)
    (j' : ι') (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j] :
    (K.restriction e).homology j ≅ K.homology j' :=
  K.restrictionHomologyIso e _ j _ rfl rfl rfl hj rfl
    (by rw [← hj, e.prev_f_of_surjective he j]) (by rw [← hj, e.next_f_of_surjective he j])

/-- The comparison {name}`restrictionHomologyIsoOfSurjective` is natural in the complex. -/
@[reassoc (attr := simp)]
lemma homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom
    {K L : HomologicalComplex C c'} (φ : K ⟶ L) (j : ι) (j' : ι') (hj : e.f j = j')
    [K.HasHomology j'] [L.HasHomology j'] [(K.restriction e).HasHomology j]
    [(L.restriction e).HasHomology j] :
    homologyMap (restrictionMap φ e) j ≫ (L.restrictionHomologyIsoOfSurjective e he j j' hj).hom =
      (K.restrictionHomologyIsoOfSurjective e he j j' hj).hom ≫ homologyMap φ j' :=
  restrictionHomologyIso_hom_naturality φ e ..

include he in
/-- Restriction along a surjective embedding of complex shapes which reflects the relations
preserves and reflects quasi-isomorphisms. -/
lemma quasiIso_restrictionMap_iff_of_surjective [CategoryWithHomology C]
    {K L : HomologicalComplex C c'} (φ : K ⟶ L) :
    QuasiIso (restrictionMap φ e) ↔ QuasiIso φ := by
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨fun h j' ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := he j'
    have hφ := homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom e he φ j _ rfl
    rw [← Iso.inv_comp_eq] at hφ
    rw [← hφ]
    infer_instance
  · have hφ := homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom e he φ j _ rfl
    rw [← Iso.eq_comp_inv] at hφ
    rw [hφ]
    infer_instance

/-- The comparison {name}`restrictionHomologyIsoOfSurjective` on cycles: the class of a cycle
{lean}`x` of the restriction at {lean}`j` is sent to the class of the same cycle of the complex at
{lean}`j' = e.f j`. -/
@[reassoc]
lemma liftCycles_homologyπ_restrictionHomologyIsoOfSurjective_hom (K : HomologicalComplex C c')
    (j : ι) (j' : ι') (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j]
    {A : C} (x : A ⟶ (K.restriction e).X j) (k : ι) (hk : c.next j = k)
    (hx : x ≫ (K.restriction e).d j k = 0) :
    (K.restriction e).liftCycles x k hk hx ≫ (K.restriction e).homologyπ j ≫
        (K.restrictionHomologyIsoOfSurjective e he j j' hj).hom =
      K.liftCycles (x ≫ (K.restrictionXIso e hj).hom) (e.f k)
          (by rw [← hj, ← hk, e.next_f_of_surjective he j])
          (by rw [← cancel_mono (K.restrictionXIso e (rfl : e.f k = e.f k)).inv, zero_comp,
            Category.assoc, Category.assoc, ← K.restriction_d_eq e hj rfl, hx]) ≫
        K.homologyπ j' := by
  rw [restrictionHomologyIsoOfSurjective, homologyπ_restrictionHomologyIso_hom,
    ← Category.assoc]
  congr 1
  rw [← cancel_mono (K.iCycles j')]
  simp

/-- The short complex of the restriction of {lean}`K` at {lean}`j` is the short complex of {lean}`K`
at {lean}`j' = e.f j`, through the identifications {name}`HomologicalComplex.restrictionXIso` of the
three objects: Mathlib's {name}`HomologicalComplex.restriction.sc'Iso` at the previous and next
indices, which {lean}`e` preserves. -/
noncomputable def restrictionScIsoOfSurjective (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') : (K.restriction e).sc j ≅ K.sc j' :=
  (K.restriction e).isoSc' _ j _ rfl rfl ≪≫
    restriction.sc'Iso K e _ j _ rfl hj rfl (by rw [← hj, e.prev_f_of_surjective he j])
      (by rw [← hj, e.next_f_of_surjective he j]) ≪≫
    (K.isoSc' _ j' _ (by rw [← hj, e.prev_f_of_surjective he j])
      (by rw [← hj, e.next_f_of_surjective he j])).symm

/-- On the middle objects, {name}`restrictionScIsoOfSurjective` is {name}`restrictionXIso`. -/
@[simp]
lemma restrictionScIsoOfSurjective_hom_τ₂ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).hom.τ₂ = (K.restrictionXIso e hj).hom := by
  simp [restrictionScIsoOfSurjective]

/-- On the middle objects, the inverse of {name}`restrictionScIsoOfSurjective` is the inverse of
{name}`restrictionXIso`. -/
@[simp]
lemma restrictionScIsoOfSurjective_inv_τ₂ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).inv.τ₂ = (K.restrictionXIso e hj).inv := by
  simp [restrictionScIsoOfSurjective]

/-- On the left objects, {name}`restrictionScIsoOfSurjective` is {name}`restrictionXIso` at the
previous indices. -/
@[simp]
lemma restrictionScIsoOfSurjective_hom_τ₁ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).hom.τ₁ =
      (K.restrictionXIso e (by rw [← hj, e.prev_f_of_surjective he j])).hom := by
  simp [restrictionScIsoOfSurjective, restrictionXIso, XIsoOfEq]

/-- On the left objects, the inverse of {name}`restrictionScIsoOfSurjective` is the inverse of
{name}`restrictionXIso` at the previous indices. -/
@[simp]
lemma restrictionScIsoOfSurjective_inv_τ₁ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).inv.τ₁ =
      (K.restrictionXIso e (by rw [← hj, e.prev_f_of_surjective he j])).inv := by
  simp [restrictionScIsoOfSurjective, restrictionXIso, XIsoOfEq]

/-- On the right objects, {name}`restrictionScIsoOfSurjective` is {name}`restrictionXIso` at the
next indices. -/
@[simp]
lemma restrictionScIsoOfSurjective_hom_τ₃ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).hom.τ₃ =
      (K.restrictionXIso e (by rw [← hj, e.next_f_of_surjective he j])).hom := by
  simp [restrictionScIsoOfSurjective, restrictionXIso, XIsoOfEq]

/-- On the right objects, the inverse of {name}`restrictionScIsoOfSurjective` is the inverse of
{name}`restrictionXIso` at the next indices. -/
@[simp]
lemma restrictionScIsoOfSurjective_inv_τ₃ (K : HomologicalComplex C c') (j : ι) (j' : ι')
    (hj : e.f j = j') :
    (K.restrictionScIsoOfSurjective e he j j' hj).inv.τ₃ =
      (K.restrictionXIso e (by rw [← hj, e.next_f_of_surjective he j])).inv := by
  simp [restrictionScIsoOfSurjective, restrictionXIso, XIsoOfEq]

/-- The map in homology of {name}`restrictionScIsoOfSurjective` is the comparison
{name}`restrictionHomologyIsoOfSurjective`. -/
@[simp]
lemma homologyMap_restrictionScIsoOfSurjective_hom (K : HomologicalComplex C c') (j : ι)
    (j' : ι') (hj : e.f j = j') [K.HasHomology j'] [(K.restriction e).HasHomology j] :
    ShortComplex.homologyMap (K.restrictionScIsoOfSurjective e he j j' hj).hom =
      (K.restrictionHomologyIsoOfSurjective e he j j' hj).hom := by
  rw [← cancel_epi ((K.restriction e).homologyπ j), restrictionHomologyIsoOfSurjective,
    homologyπ_restrictionHomologyIso_hom]
  refine (ShortComplex.homologyπ_naturality _).trans (congrArg (· ≫ _) ?_)
  rw [← cancel_mono (K.iCycles j')]
  refine (ShortComplex.cyclesMap_i _).trans ?_
  -- `HomologicalComplex.iCycles` is defined as the `iCycles` of the short complex `sc`.
  rw [restrictionScIsoOfSurjective_hom_τ₂, restrictionCyclesIso_hom_iCycles,
    Iso.cancel_iso_hom_right, HomologicalComplex.iCycles]

end HomologicalComplex

namespace ComplexShape

/-- The renumbering $`n \mapsto n + k` of the shape {lean}`ComplexShape.down' a` is surjective. -/
lemma embeddingDown'Add_f_surjective {A : Type*} [AddCommGroup A] (a k : A) :
    Function.Surjective (embeddingDown'Add a k).f :=
  fun n ↦ ⟨n - k, by simp⟩

end ComplexShape

namespace ChainComplex

open HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (K : ChainComplex C ℤ) (k : ℤ)

/-- The differential of the restriction of {lean}`K` along the renumbering $`n \mapsto n + k`, from
degree {lean}`n` to degree {lean}`m`, is that of {lean}`K` from degree $`n + k` to degree $`m + k`.
-/
lemma restriction_embeddingDown'Add_d (n m : ℤ) :
    (K.restriction (ComplexShape.embeddingDown'Add 1 k)).d n m = K.d (n + k) (m + k) :=
  (rfl)

/-- A morphism to $`K_{n + k}` is a cycle of the restriction of {lean}`K` along $`n \mapsto n + k`
in degree {lean}`n` exactly when its transport to $`K_{n'}`, for $`n' = n + k`, is a cycle of
{lean}`K` in degree {lean}`n'`. -/
lemma comp_restriction_embeddingDown'Add_d_eq_zero_iff {n n' m m' : ℤ} (hn : n + k = n')
    (hm : m + k = m') {A : C} (z : A ⟶ K.X (n + k)) :
    z ≫ (K.restriction (ComplexShape.embeddingDown'Add 1 k)).d n m = 0 ↔
      (z ≫ (K.XIsoOfEq hn).hom) ≫ K.d n' m' = 0 := by
  rw [restriction_embeddingDown'Add_d, Category.assoc, XIsoOfEq_hom_comp_d,
    ← K.d_comp_XIsoOfEq_hom hm, ← Category.assoc, ← cancel_mono (K.XIsoOfEq hm).hom, zero_comp]

variable [CategoryWithHomology C]

/-- The homology of the restriction of {lean}`K` along the renumbering $`n \mapsto n + k` in degree
{lean}`n` is the homology of {lean}`K` in degree $`n' = n + k`. -/
noncomputable def restrictionAddHomologyIso (n n' : ℤ) (hn : n + k = n') :
    (K.restriction (ComplexShape.embeddingDown'Add 1 k)).homology n ≅ K.homology n' :=
  K.restrictionHomologyIsoOfSurjective (ComplexShape.embeddingDown'Add 1 k)
    (ComplexShape.embeddingDown'Add_f_surjective 1 k) n n' hn

/-- The identification {name}`restrictionAddHomologyIso` sends the class of a cycle {lean}`z` of the
restriction in degree {lean}`n` to the class of its transport to $`K_{n'}`. -/
@[reassoc]
lemma liftCycles_homologyπ_restrictionAddHomologyIso_hom {n n' : ℤ} (hn : n + k = n')
    {A : C} (z : A ⟶ K.X (n + k)) (m m' : ℤ) (hm : (ComplexShape.down ℤ).next n = m)
    (hm' : (ComplexShape.down ℤ).next n' = m')
    (hz : z ≫ (K.restriction (ComplexShape.embeddingDown'Add 1 k)).d n m = 0) :
    (K.restriction (ComplexShape.embeddingDown'Add 1 k)).liftCycles z m hm hz ≫
        (K.restriction (ComplexShape.embeddingDown'Add 1 k)).homologyπ n ≫
        (K.restrictionAddHomologyIso k n n' hn).hom =
      K.liftCycles (z ≫ (K.XIsoOfEq hn).hom) m' hm'
          ((K.comp_restriction_embeddingDown'Add_d_eq_zero_iff k hn (m' := m')
            (by simp at hm hm'; omega) z).1 hz) ≫ K.homologyπ n' :=
  -- `restrictionXIso` is an `eqToIso`, which agrees with `XIsoOfEq` by definition
  liftCycles_homologyπ_restrictionHomologyIsoOfSurjective_hom
    (ComplexShape.embeddingDown'Add 1 k) (ComplexShape.embeddingDown'Add_f_surjective 1 k) K n n' hn
    z m hm hz

/-- The identification {name}`restrictionAddHomologyIso` sends the class of a cycle {lean}`z` of
{lean}`K` in degree {lean}`n'` to the class of its transport to $`K_{n + k}`, a cycle of the
restriction in degree {lean}`n`. -/
@[reassoc]
lemma liftCycles_homologyπ_restrictionAddHomologyIso_inv {n n' : ℤ} (hn : n + k = n')
    {A : C} (z : A ⟶ K.X n') (m m' : ℤ) (hm : (ComplexShape.down ℤ).next n = m)
    (hm' : (ComplexShape.down ℤ).next n' = m') (hz : z ≫ K.d n' m' = 0) :
    K.liftCycles z m' hm' hz ≫ K.homologyπ n' ≫ (K.restrictionAddHomologyIso k n n' hn).inv =
      (K.restriction (ComplexShape.embeddingDown'Add 1 k)).liftCycles
          (z ≫ (K.XIsoOfEq hn.symm).hom) m hm
          ((K.comp_restriction_embeddingDown'Add_d_eq_zero_iff k hn (m' := m')
            (by simp at hm hm'; omega) _).2 (by simpa using hz)) ≫
        (K.restriction (ComplexShape.embeddingDown'Add 1 k)).homologyπ n := by
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc,
    liftCycles_homologyπ_restrictionAddHomologyIso_hom (m' := m') (hm' := hm')]
  congr 1
  simp

variable {K} {L : ChainComplex C ℤ}

/-- The identification {name}`restrictionAddHomologyIso` is natural in the complex. -/
@[reassoc (attr := simp)]
lemma homologyMap_restrictionMap_restrictionAddHomologyIso_hom (φ : K ⟶ L) (n n' : ℤ)
    (hn : n + k = n') :
    homologyMap (restrictionMap φ (ComplexShape.embeddingDown'Add 1 k)) n ≫
        (L.restrictionAddHomologyIso k n n' hn).hom =
      (K.restrictionAddHomologyIso k n n' hn).hom ≫ homologyMap φ n' :=
  homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom
    (ComplexShape.embeddingDown'Add 1 k) (ComplexShape.embeddingDown'Add_f_surjective 1 k) φ n n' hn

/-- The inverse of the identification {name}`restrictionAddHomologyIso` is natural in the complex.
-/
@[reassoc (attr := simp)]
lemma homologyMap_restrictionAddHomologyIso_inv (φ : K ⟶ L) (n n' : ℤ) (hn : n + k = n') :
    homologyMap φ n' ≫ (L.restrictionAddHomologyIso k n n' hn).inv =
      (K.restrictionAddHomologyIso k n n' hn).inv ≫
        homologyMap (restrictionMap φ (ComplexShape.embeddingDown'Add 1 k)) n := by
  rw [Iso.comp_inv_eq, Category.assoc, homologyMap_restrictionMap_restrictionAddHomologyIso_hom,
    Iso.inv_hom_id_assoc]

end ChainComplex
