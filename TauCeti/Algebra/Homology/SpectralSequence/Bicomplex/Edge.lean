/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Edge
import scripts.DocRoles

set_option doc.verso true

/-!
# The edge map of the spectral sequence of a first-quadrant bicomplex

Let $`K` be a first-quadrant bicomplex in an abelian category, with the spectral sequence
{name}`HomologicalComplex₂.rowFiltrationSpectralSequence` of the filtration of its total complex by
its rows. The row $`0` contributes to the total homology in degree $`k` through the object at
$`(-k, 0)` of each page $`r \ge 2`: since the filtration starts with the row $`0`, this object maps
onto the limit object, which is the bottom piece of the filtration of $`H_k(\operatorname{Tot} K)`,
the image of the homology of the row $`0`. This is the *edge map*
$`\operatorname{rowFiltrationEdge}(r, hr, pq, k, hpq) : E_r^{-k,0} \to H_k(\operatorname{Tot} K)`.

On the first page, whose object at $`(-k, 0)` is the homology of the row $`0` in degree $`k`, the
edge map is the map induced on homology by the inclusion of the row $`0` into the total complex
({forward}`HomologicalComplex₂.rowFiltrationSpectralSequenceFirstPageXIso_inv_rowFiltrationEdge`),
and the edge maps of consecutive pages are compatible with the passage from a page to its homology
({forward}`HomologicalComplex₂.homologyπ_iso_hom_rowFiltrationEdge`).

For the column filtration, {forward}`HomologicalComplex₂.columnFiltrationEdge` is the edge map of
the row filtration of the flip of $`K` ({name}`HomologicalComplex₂.flip`), followed by the
comparison of the total complexes of this flip and $`K`. Its object at $`(-k, 0)` on the first page
is the homology of the column
{name}`HomologicalComplex.X` of $`K` at $`0`, and there the edge map is induced by the inclusion of
the column $`0` into the total complex
({forward}`HomologicalComplex₂.columnFiltrationSpectralSequenceFirstPageXIso_inv_columnFiltrationEdge`).
For an augmentation $`\varepsilon : K_0 \to E` of the column $`0`, the edge map followed by the map
induced by the augmentation of the total complex is the map induced by $`\varepsilon` (the variant
{name}`HomologicalComplex₂` of the previous lemma).

*Collapse.* The differentials of the page $`r` change the row by $`r - 1`. If a page $`r \ge s + 1`
vanishes in the rows $`\ge s`, no differential from the page $`r` on reaches or leaves the rows
$`0 \le q < s`, so their objects on the page $`r` are the limit objects
({name}`HomologicalComplex₂.isIso_rowFiltrationSpectralSequencePageXToEInfty_of_isZero`), and the
limit objects vanish in the rows $`\ge s`, so the rows $`< s` give the whole homology of the total
complex ({name}`HomologicalComplex₂.isIso_rowFiltration_abutmentFiltrationι_of_isZero`); both are
proved in {module}`TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.Basic`, from the vanishing
along a single total degree, and are applied here to a page vanishing in all the rows $`\ge s`. This
is used for $`s = 1` and $`s = 2`. The main application is to the second page, numbered $`r = 3`.

* If a page $`r \ge 2` vanishes in the rows $`\ge 1`, the edge map from the page $`r` is an
  isomorphism ({forward}`HomologicalComplex₂.isIso_rowFiltrationEdge_of_isZero`).
* If a page $`r \ge 3` vanishes in the rows $`\ge 2`, the homology of the total complex in degree
  $`k` is an extension of the object $`E_r^{-k-1,1}` of the row $`1` by the object $`E_r^{-k,0}` of
  the row $`0`: with the map {forward}`HomologicalComplex₂.rowFiltrationToRowOne` onto the row $`1`,
  characterized by
  {forward}`HomologicalComplex₂.rowFiltrationToRowOne_comp_spectralSequencePageXToEInfty`, the
  sequence $`0 \to E_r^{-k,0} \to H_k(\operatorname{Tot} K) \to E_r^{-k-1,1} \to 0` is short exact
  ({forward}`HomologicalComplex₂.rowFiltrationEdge_shortExact`).

The same holds for the column filtration
({forward}`HomologicalComplex₂.isIso_columnFiltrationEdge_of_isZero`,
{forward}`HomologicalComplex₂.columnFiltrationEdge_shortExact`).

## Relation to the general results

The results of this file specialize general results on spectral objects and filtered complexes
to the row filtration of a bicomplex.

* {module}`TauCeti.Algebra.Homology.SpectralObject.Edge`
  (https://github.com/TauCetiProject/TauCeti/pull/45685): the maps
  {name (full := CategoryTheory.Abelian.SpectralObject.spectralSequencePageXToEInfty)}`spectralSequencePageXToEInfty`,
  {name (full := CategoryTheory.Abelian.SpectralObject.EInftyToAbutment)}`EInftyToAbutment` and
  {name (full := CategoryTheory.Abelian.SpectralObject.abutmentToEInfty)}`abutmentToEInfty` of a
  spectral object,
  {name (full := CategoryTheory.Abelian.SpectralObject.isIso_EInftyToAbutment)}`isIso_EInftyToAbutment`
  and the short exact sequence
  {name (full := CategoryTheory.Abelian.SpectralObject.EInftyToAbutment_shortExact)}`EInftyToAbutment_shortExact`.
  They give {forward}`HomologicalComplex₂.rowFiltrationEdge`,
  {forward}`HomologicalComplex₂.rowFiltrationToRowOne`,
  {forward}`HomologicalComplex₂.isIso_rowFiltrationEdge_of_isZero` and
  {forward}`HomologicalComplex₂.rowFiltrationEdge_shortExact`.
* {module}`TauCeti.Algebra.Homology.SpectralObject.PageHomology`: the compatibility of
  {name (full := CategoryTheory.Abelian.SpectralObject.spectralSequencePageXToEInfty)}`spectralSequencePageXToEInfty`
  with the passage to the homology of a page, specialized in
  {forward}`HomologicalComplex₂.homologyπ_iso_hom_rowFiltrationEdge`, and the stabilization
  {name (full := CategoryTheory.Abelian.SpectralObject.isIso_spectralSequencePageXToEInfty_of_isZero)}`isIso_spectralSequencePageXToEInfty_of_isZero`,
  used for collapse.
* {module}`TauCeti.Algebra.Homology.SpectralObject.Abutment`: the exhaustion of the filtration of
  the abutment from the vanishing of limit objects, used for collapse and for the two-row sequence.
* {module}`TauCeti.Algebra.Homology.SpectralSequence.Filtered.Edge`: the edge map of a filtered
  complex on the first page, specialized in
  {forward}`HomologicalComplex₂.rowFiltrationSpectralSequenceFirstPageXIso_inv_rowFiltrationEdge`.

## Main definitions and results

* {forward}`HomologicalComplex₂.rowFiltrationEdge`,
  {forward}`HomologicalComplex₂.columnFiltrationEdge`: the edge maps of the spectral sequences of
  the row and column filtrations.
* {forward}`HomologicalComplex₂.rowFiltrationSpectralSequenceFirstPageXIso_inv_rowFiltrationEdge`,
  {forward}`HomologicalComplex₂.columnFiltrationSpectralSequenceFirstPageXIso_inv_columnFiltrationEdge`
  and its variant {name}`HomologicalComplex₂` after an augmentation: the edge maps on the first
  page.
* {forward}`HomologicalComplex₂.homologyπ_iso_hom_rowFiltrationEdge`,
  {forward}`HomologicalComplex₂.homologyπ_iso_hom_columnFiltrationEdge`: compatibility of the edge
  maps of consecutive pages.
* {forward}`HomologicalComplex₂.isIso_rowFiltrationEdge_of_isZero`,
  {forward}`HomologicalComplex₂.isIso_columnFiltrationEdge_of_isZero`: collapse onto the row or
  column $`0`.
* {forward}`HomologicalComplex₂.rowFiltrationToRowOne`,
  {forward}`HomologicalComplex₂.columnFiltrationToColumnOne`,
  {forward}`HomologicalComplex₂.rowFiltrationEdge_shortExact`,
  {forward}`HomologicalComplex₂.columnFiltrationEdge_shortExact`: the short exact sequence when only
  the rows or columns $`0` and $`1` are nonzero on a page $`r \ge 3`;
  {forward (full := HomologicalComplex₂.rowFiltrationToRowOne)}`rowFiltrationToRowOne` is described
  by {forward}`HomologicalComplex₂.rowFiltrationToRowOne_def`.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge University Press, 1994,
  Section 5.2, for collapse, edge maps and the two-row and two-column spectral sequences, and
  Section 5.6, for the spectral sequences of a bicomplex.
* J. McCleary, _A User's Guide to Spectral Sequences_, 2nd ed., Cambridge University Press, 2001,
  Theorem 2.15.
-/

public section

noncomputable section

open CategoryTheory Limits ComplexShape

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C] (K : HomologicalComplex₂ C (down ℕ) (down ℕ))

/-- *The edge map of the spectral sequence of the row filtration.* The object at
{lean}`pq = (-(k : ℤ), 0)` on the page $`r \ge 2` maps onto the limit object
$`E^{-k}(\bot \le 0 \le 1 \le \top)`, which is the bottom piece of the filtration of the abutment
since the rows $`< 0` vanish; this piece embeds in the abutment, the homology of the total complex
in degree {lean}`k` ({name}`HomologicalComplex₂.rowFiltrationAbutmentIso`). -/
def rowFiltrationEdge (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (k : ℕ) (hpq : pq = (-(k : ℤ), 0)) :
    (K.rowFiltrationSpectralSequence.page r).X pq ⟶ (K.total (down ℕ)).homology k :=
  K.rowFiltrationSpectralObject.spectralSequencePageXToEInfty r hr pq (-(k : ℤ))
      (by subst hpq; simp)
      (K.isZero_rowFiltrationSpectralObject_H_bot _ _ (by subst hpq; dsimp; omega)) ≫
    K.rowFiltrationSpectralObject.EInftyToAbutment pq.2 (-(k : ℤ))
      (K.isZero_rowFiltration_abutmentFiltration _ (by subst hpq; simp) _) ≫
    (K.rowFiltrationAbutmentIso k).hom

/-- The edge map {name}`HomologicalComplex₂.rowFiltrationEdge` is the map onto the limit object,
followed by its embedding in the abutment and the identification
{name}`HomologicalComplex₂.rowFiltrationAbutmentIso` of the abutment with the homology of the total
complex. -/
lemma rowFiltrationEdge_def (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (k : ℕ)
    (hpq : pq = (-(k : ℤ), 0)) :
    K.rowFiltrationEdge r hr pq k hpq =
      K.rowFiltrationSpectralObject.spectralSequencePageXToEInfty r hr pq (-(k : ℤ))
          (by subst hpq; simp)
          (K.isZero_rowFiltrationSpectralObject_H_bot _ _ (by subst hpq; dsimp; omega)) ≫
        K.rowFiltrationSpectralObject.EInftyToAbutment pq.2 (-(k : ℤ))
          (K.isZero_rowFiltration_abutmentFiltration _ (by subst hpq; simp) _) ≫
        (K.rowFiltrationAbutmentIso k).hom :=
  (rfl)

/-- The edge map {name}`HomologicalComplex₂.rowFiltrationEdge`, with the degree $`-k` of the
abutment given as any {lean}`n = pq.1 + pq.2`: the components of
{name}`HomologicalComplex₂.rowFiltrationAbutmentIso` are then taken in the degree {lean}`n`. -/
private lemma rowFiltrationEdge_eq (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (k : ℕ)
    (hpq : pq = (-(k : ℤ), 0)) (n : ℤ) (hn : n = pq.1 + pq.2) :
    K.rowFiltrationEdge r hr pq k hpq =
      K.rowFiltrationSpectralObject.spectralSequencePageXToEInfty r hr pq n hn
          (K.isZero_rowFiltrationSpectralObject_H_bot _ _ (by subst hpq; dsimp; omega)) ≫
        K.rowFiltrationSpectralObject.EInftyToAbutment pq.2 n
          (K.isZero_rowFiltration_abutmentFiltration _ (by subst hpq; simp) _) ≫
        (CochainComplex.filtrationAbutmentIso _ K.monotone_rowFiltration n).hom ≫
        ((K.total (down ℕ)).extendHomologyIso embeddingDownNat
          (by subst hpq; simp [hn])).hom := by
  obtain rfl : n = -(k : ℤ) := by subst hpq; simpa using hn
  rw [rowFiltrationEdge_def, rowFiltrationAbutmentIso_hom]

open CochainComplex in
/-- *The edge map of the row filtration on the first page.* On the first page, whose object at
$`(-k, 0)` is the homology of the row $`0` in degree {lean}`k`, the edge map is the map induced on
homology by the inclusion {name}`HomologicalComplex₂.rowZeroι` of the row $`0` into the total
complex. -/
@[reassoc]
theorem rowFiltrationSpectralSequenceFirstPageXIso_inv_rowFiltrationEdge (p : ℤ) (k : ℕ)
    (hp : p + 2 * ((0 : ℕ) : ℤ) + k = 0) :
    (K.rowFiltrationSpectralSequenceFirstPageXIso p 0 k hp).inv ≫
      K.rowFiltrationEdge 2 le_rfl (p, ((0 : ℕ) : ℤ)) k (Prod.ext (by simp; omega) (by simp)) =
    HomologicalComplex.homologyMap K.rowZeroι k := by
  have hG := K.π_rowFiltrationGradedIso_hom_totalRowι 0
  rw [toTotalRowsGE_zero, HomologicalComplex.extendMap_id, Category.comp_id] at hG
  -- the inclusion of the bottom piece of the filtration, read on the graded piece, is the
  -- inclusion of the row `0`
  have h : ∀ w, (K.rowFiltrationGradedIso 0).inv ≫ cokernel.desc _
      (CochainComplex.filtrationFunctorArrow K.rowFiltration K.monotone_rowFiltration
        ((((0 : ℕ) : ℤ) + 1 : ℤ) : EInt)) w =
      HomologicalComplex.extendMap (K.totalRowι 0) embeddingDownNat := fun w ↦ by
    rw [Iso.inv_comp_eq]
    -- the `rfl` closing the `rw` uses that the abbreviation `filtrationFunctorArrow` unfolds to
    -- the identification of the object of the functor with the subcomplex, then its inclusion
    exact coequalizer.hom_ext (by rw [cokernel.π_desc, hG])
  simp only [rowFiltrationSpectralSequenceFirstPageXIso_eq,
    rowFiltrationSpectralSequenceFirstPageXIsoTotalRow_eq, Iso.trans_inv, totalRowHomologyIso_zero,
    Iso.refl_inv, HomologicalComplex.homologyMapIso_inv, Category.assoc,
    K.rowFiltrationEdge_eq 2 le_rfl (p, ((0 : ℕ) : ℤ)) k _ (p + ((0 : ℕ) : ℤ)) rfl]
  rw [spectralSequenceFirstPageXIsoCokernel_inv_spectralSequencePageXToEInfty_EInftyToAbutment_assoc
      _ _ _ _ rfl (K.rowFiltration_eq_bot _ (by simp)),
    ← HomologicalComplex.homologyMap_comp_assoc, h,
    HomologicalComplex.extendHomologyIso_hom_naturality, Iso.inv_hom_id_assoc, totalRowι_zero]
  -- `k + 0` is `k` by definition
  exact Category.id_comp _

/-- *The edge maps of consecutive pages.* On the cycles of the page {name}`r`, the projection onto
the homology of the page {name}`r`, followed by its identification with the page $`r + 1` and the
edge map of the page $`r + 1`, is the edge map of the page {name}`r`. -/
@[reassoc]
lemma homologyπ_iso_hom_rowFiltrationEdge (r r' : ℤ) (hrr' : r + 1 = r') (hr : 2 ≤ r)
    (pq : ℤ × ℤ) (k : ℕ) (hpq : pq = (-(k : ℤ), 0)) :
    (K.rowFiltrationSpectralSequence.page r).homologyπ pq ≫
        (K.rowFiltrationSpectralSequence.iso r r' pq hrr' hr).hom ≫
        K.rowFiltrationEdge r' (by omega) pq k hpq =
      (K.rowFiltrationSpectralSequence.page r).iCycles pq ≫ K.rowFiltrationEdge r hr pq k hpq := by
  rw [← Abelian.SpectralObject.iCycles_spectralSequencePageXToPageX_assoc _ r r' hrr' hr pq
      (-(k : ℤ)) (by subst hpq; simp)
      (K.isZero_rowFiltrationSpectralObject_H_bot _ _ (by subst hpq; dsimp; omega))
      (K.isZero_rowFiltrationSpectralObject_H_bot _ _ (by subst hpq; dsimp; omega)),
    rowFiltrationEdge_def, rowFiltrationEdge_def,
    Abelian.SpectralObject.spectralSequencePageXToPageX_spectralSequencePageXToEInfty_assoc]

/-! ### Collapse -/

/-- *Collapse onto the row $`0`.* If the page $`r \ge 2` of the spectral sequence of the row
filtration vanishes in the rows $`\ge 1`, the edge map from the page {name}`r` is an isomorphism:
the homology of the total complex is the object of the row $`0` of the page {name}`r`. -/
theorem isIso_rowFiltrationEdge_of_isZero (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (k : ℕ)
    (hpq : pq = (-(k : ℤ), 0))
    (h : ∀ pq' : ℤ × ℤ, 1 ≤ pq'.2 → IsZero ((K.rowFiltrationSpectralSequence.page r).X pq')) :
    IsIso (K.rowFiltrationEdge r hr pq k hpq) := by
  have := K.isIso_rowFiltrationSpectralSequencePageXToEInfty_of_isZero r 1 (by omega) pq
    (-(k : ℤ)) (by subst hpq; simp) (by subst hpq; simp) (by subst hpq; simp) (fun _ hq ↦ h _ hq)
  have := K.isIso_rowFiltration_abutmentFiltrationι_of_isZero r hr (pq.2 + 1) (-(k : ℤ))
    (fun _ hq ↦ h _ (by subst hpq; dsimp at hq; omega))
  have := K.rowFiltrationSpectralObject.isIso_EInftyToAbutment pq.2 (-(k : ℤ))
    (K.isZero_rowFiltration_abutmentFiltration _ (by subst hpq; simp) _)
  rw [rowFiltrationEdge_def]
  infer_instance

/-- Exhaustion for the two-row sequence: if the page $`r \ge 3` vanishes in the rows $`\ge 2`, the
piece of the filtration of the abutment in degree $`-k` coming from the rows $`<`
{lean}`pq.2 + 1 + 1` $`= 2` is everything. -/
private lemma isIso_rowFiltration_abutmentFiltrationι_rowTwo (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (k : ℕ) (hpq : pq = (-(k : ℤ), 0))
    (h : ∀ pq' : ℤ × ℤ, 2 ≤ pq'.2 → IsZero ((K.rowFiltrationSpectralSequence.page r).X pq')) :
    IsIso (K.rowFiltrationSpectralObject.abutmentFiltrationι (pq.2 + 1 + 1) (-(k : ℤ))) :=
  K.isIso_rowFiltration_abutmentFiltrationι_of_isZero r (by omega) _ _
    (fun _ hq ↦ h _ (by subst hpq; dsimp at hq; omega))

/-- Stabilization of the row $`0` for the two-row sequence: if the page $`r \ge 3` vanishes in the
rows $`\ge 2`, the object at {lean}`pq = (-(k : ℤ), 0)` of the page {name}`r` is its limit object.
-/
private lemma isIso_rowFiltrationSpectralSequencePageXToEInfty_rowZero (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (k : ℕ) (hpq : pq = (-(k : ℤ), 0))
    (h : ∀ pq' : ℤ × ℤ, 2 ≤ pq'.2 → IsZero ((K.rowFiltrationSpectralSequence.page r).X pq')) :
    IsIso (K.rowFiltrationSpectralObject.spectralSequencePageXToEInfty r (by omega) pq (-(k : ℤ))
      (by subst hpq; simp)
      (K.isZero_rowFiltrationSpectralObject_H_bot _ _ (by subst hpq; dsimp; omega))) :=
  K.isIso_rowFiltrationSpectralSequencePageXToEInfty_of_isZero r 2 (by omega) pq (-(k : ℤ))
    (by subst hpq; simp) (by subst hpq; simp) (by subst hpq; simp) (fun _ hq ↦ h _ hq)

/-- Stabilization of the row $`1` for the two-row sequence: if the page $`r \ge 3` vanishes in the
rows $`\ge 2`, the object at {lean}`(pq.1 - 1, pq.2 + 1)` $`= (-k - 1, 1)` of the page {name}`r` is
its limit object. -/
private lemma isIso_rowFiltrationSpectralSequencePageXToEInfty_rowOne (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (k : ℕ) (hpq : pq = (-(k : ℤ), 0))
    (h : ∀ pq' : ℤ × ℤ, 2 ≤ pq'.2 → IsZero ((K.rowFiltrationSpectralSequence.page r).X pq')) :
    IsIso (K.rowFiltrationSpectralObject.spectralSequencePageXToEInfty r (by omega)
      (pq.1 - 1, pq.2 + 1) (-(k : ℤ)) (by subst hpq; simp)
      (K.isZero_rowFiltrationSpectralObject_H_bot _ _ (by subst hpq; dsimp; omega))) :=
  K.isIso_rowFiltrationSpectralSequencePageXToEInfty_of_isZero r 2 (by omega)
    (pq.1 - 1, pq.2 + 1) (-(k : ℤ)) (by subst hpq; simp) (by subst hpq; simp)
    (by subst hpq; simp) (fun _ hq ↦ h _ hq)

/-- *The map onto the row $`1`.* If the page $`r \ge 3` of the spectral sequence of the row
filtration vanishes in the rows $`\ge 2`, the homology of the total complex in degree {lean}`k` maps
onto the object at $`(-k - 1, 1)` of the page {name}`r`: it is the projection onto the graded piece
$`F_2 H_k / F_1 H_k`, identified with the limit object of the row $`1`, which is the object of the
page {name}`r`. -/
def rowFiltrationToRowOne (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) (k : ℕ) (hpq : pq = (-(k : ℤ), 0))
    (h : ∀ pq' : ℤ × ℤ, 2 ≤ pq'.2 → IsZero ((K.rowFiltrationSpectralSequence.page r).X pq')) :
    (K.total (down ℕ)).homology k ⟶
      (K.rowFiltrationSpectralSequence.page r).X (pq.1 - 1, pq.2 + 1) :=
  have := K.isIso_rowFiltration_abutmentFiltrationι_rowTwo r hr pq k hpq h
  have := K.isIso_rowFiltrationSpectralSequencePageXToEInfty_rowOne r hr pq k hpq h
  (K.rowFiltrationAbutmentIso k).inv ≫
    K.rowFiltrationSpectralObject.abutmentToEInfty (pq.2 + 1) (-(k : ℤ)) ≫
    -- the limit object of the row `(pq.1 - 1, pq.2 + 1).2` is by definition that of the row
    -- `pq.2 + 1`; the proof arguments are those of the instance found above
    inv (K.rowFiltrationSpectralObject.spectralSequencePageXToEInfty r _
      (pq.1 - 1, pq.2 + 1) (-(k : ℤ)) _ _)

/-- The map {name}`HomologicalComplex₂.rowFiltrationToRowOne` is the identification of the homology
of the total complex with the abutment, followed by the projection
{name (full := CategoryTheory.Abelian.SpectralObject.abutmentToEInfty)}`abutmentToEInfty` onto the
graded piece of the row $`1` and the inverse of the isomorphism
{name (full := CategoryTheory.Abelian.SpectralObject.spectralSequencePageXToEInfty)}`spectralSequencePageXToEInfty`
from the object of the row $`1` to its limit object. -/
@[reassoc]
lemma rowFiltrationToRowOne_def (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) (k : ℕ)
    (hpq : pq = (-(k : ℤ), 0))
    (h : ∀ pq' : ℤ × ℤ, 2 ≤ pq'.2 → IsZero ((K.rowFiltrationSpectralSequence.page r).X pq')) :
    haveI := K.isIso_rowFiltration_abutmentFiltrationι_of_isZero r (by omega) (pq.2 + 1 + 1)
      (-(k : ℤ)) (fun _ hq ↦ h _ (by subst hpq; dsimp at hq; omega))
    haveI := K.isIso_rowFiltrationSpectralSequencePageXToEInfty_of_isZero r 2 (by omega)
      (pq.1 - 1, pq.2 + 1) (-(k : ℤ)) (by subst hpq; simp) (by subst hpq; simp)
      (by subst hpq; simp) (fun _ hq ↦ h _ hq)
    K.rowFiltrationToRowOne r hr pq k hpq h =
      (K.rowFiltrationAbutmentIso k).inv ≫
        K.rowFiltrationSpectralObject.abutmentToEInfty (pq.2 + 1) (-(k : ℤ)) ≫
        inv (K.rowFiltrationSpectralObject.spectralSequencePageXToEInfty r (by omega)
          (pq.1 - 1, pq.2 + 1) (-(k : ℤ)) (by subst hpq; simp)
          (K.isZero_rowFiltrationSpectralObject_H_bot _ _ (by subst hpq; dsimp; omega))) :=
  (rfl)

/-- The map {name}`HomologicalComplex₂.rowFiltrationToRowOne`, followed by the isomorphism
{name (full := CategoryTheory.Abelian.SpectralObject.spectralSequencePageXToEInfty)}`spectralSequencePageXToEInfty`
from the object of the row $`1` to its limit object, is the identification of the homology of the
total complex with the abutment, followed by the projection
{name (full := CategoryTheory.Abelian.SpectralObject.abutmentToEInfty)}`abutmentToEInfty` onto the
graded piece of the row $`1`. -/
@[reassoc]
lemma rowFiltrationToRowOne_comp_spectralSequencePageXToEInfty (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (k : ℕ) (hpq : pq = (-(k : ℤ), 0))
    (h : ∀ pq' : ℤ × ℤ, 2 ≤ pq'.2 → IsZero ((K.rowFiltrationSpectralSequence.page r).X pq')) :
    haveI := K.isIso_rowFiltration_abutmentFiltrationι_of_isZero r (by omega) (pq.2 + 1 + 1)
      (-(k : ℤ)) (fun _ hq ↦ h _ (by subst hpq; dsimp at hq; omega))
    K.rowFiltrationToRowOne r hr pq k hpq h ≫
        K.rowFiltrationSpectralObject.spectralSequencePageXToEInfty r (by omega)
          (pq.1 - 1, pq.2 + 1) (-(k : ℤ)) (by subst hpq; simp)
          (K.isZero_rowFiltrationSpectralObject_H_bot _ _ (by subst hpq; dsimp; omega)) =
      (K.rowFiltrationAbutmentIso k).inv ≫
        K.rowFiltrationSpectralObject.abutmentToEInfty (pq.2 + 1) (-(k : ℤ)) := by
  simp only [rowFiltrationToRowOne_def, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The edge map followed by the map onto the row $`1` vanishes. -/
@[reassoc (attr := simp)]
lemma rowFiltrationEdge_rowFiltrationToRowOne (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) (k : ℕ)
    (hpq : pq = (-(k : ℤ), 0))
    (h : ∀ pq' : ℤ × ℤ, 2 ≤ pq'.2 → IsZero ((K.rowFiltrationSpectralSequence.page r).X pq')) :
    K.rowFiltrationEdge r (by omega) pq k hpq ≫ K.rowFiltrationToRowOne r hr pq k hpq h = 0 := by
  simp [rowFiltrationEdge_def, rowFiltrationToRowOne_def]

/-- *The two-row short exact sequence.* If the page $`r \ge 3` of the spectral sequence of the row
filtration vanishes in the rows $`\ge 2`, the sequence
$`0 \to E^{-k,0} \to H_k(\operatorname{Tot} K) \to E^{-k-1,1} \to 0` of the edge map and of the map
onto the row $`1` is short exact. -/
theorem rowFiltrationEdge_shortExact (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) (k : ℕ)
    (hpq : pq = (-(k : ℤ), 0))
    (h : ∀ pq' : ℤ × ℤ, 2 ≤ pq'.2 → IsZero ((K.rowFiltrationSpectralSequence.page r).X pq')) :
    (ShortComplex.mk _ _
      (K.rowFiltrationEdge_rowFiltrationToRowOne r hr pq k hpq h)).ShortExact := by
  have := K.isIso_rowFiltration_abutmentFiltrationι_rowTwo r hr pq k hpq h
  have h₀ := K.isIso_rowFiltrationSpectralSequencePageXToEInfty_rowZero r hr pq k hpq h
  have h₁ := K.isIso_rowFiltrationSpectralSequencePageXToEInfty_rowOne r hr pq k hpq h
  -- the proof arguments of the two maps `spectralSequencePageXToEInfty` are left to unification
  -- with the instances `h₀` and `h₁`
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (asIso (K.rowFiltrationSpectralObject.spectralSequencePageXToEInfty r _ pq (-(k : ℤ)) _
      _)).symm
    (K.rowFiltrationAbutmentIso k)
    (asIso (K.rowFiltrationSpectralObject.spectralSequencePageXToEInfty r _
      (pq.1 - 1, pq.2 + 1) (-(k : ℤ)) _ _)).symm ?_ ?_)
    (K.rowFiltrationSpectralObject.EInftyToAbutment_shortExact pq.2 (-(k : ℤ))
      (K.isZero_rowFiltration_abutmentFiltration _ (by subst hpq; simp) _))
  · simp [rowFiltrationEdge_def]
  · simp [rowFiltrationToRowOne_def]

/-! ### The column filtration -/

/-- *The edge map of the spectral sequence of the column filtration*: the edge map
{name}`HomologicalComplex₂.rowFiltrationEdge` of the flipped bicomplex, followed by the signed
isomorphism {name}`HomologicalComplex₂.totalFlipIso` between the total complexes of {lean}`K.flip`
and {lean}`K`. -/
def columnFiltrationEdge (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (k : ℕ) (hpq : pq = (-(k : ℤ), 0)) :
    (K.columnFiltrationSpectralSequence.page r).X pq ⟶ (K.total (down ℕ)).homology k :=
  K.flip.rowFiltrationEdge r hr pq k hpq ≫
    HomologicalComplex.homologyMap (K.totalFlipIso (down ℕ)).hom k

/-- The edge map {name}`HomologicalComplex₂.columnFiltrationEdge` is the edge map of the row
filtration of {lean}`K.flip`, followed by the map induced by
{name}`HomologicalComplex₂.totalFlipIso`. -/
lemma columnFiltrationEdge_def (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (k : ℕ)
    (hpq : pq = (-(k : ℤ), 0)) :
    K.columnFiltrationEdge r hr pq k hpq = K.flip.rowFiltrationEdge r hr pq k hpq ≫
      HomologicalComplex.homologyMap (K.totalFlipIso (down ℕ)).hom k :=
  (rfl)

/-- *The edge maps of consecutive pages of the column filtration* are compatible with the
passage from a page to its homology. -/
@[reassoc]
lemma homologyπ_iso_hom_columnFiltrationEdge (r r' : ℤ) (hrr' : r + 1 = r') (hr : 2 ≤ r)
    (pq : ℤ × ℤ) (k : ℕ) (hpq : pq = (-(k : ℤ), 0)) :
    (K.columnFiltrationSpectralSequence.page r).homologyπ pq ≫
        (K.columnFiltrationSpectralSequence.iso r r' pq hrr' hr).hom ≫
        K.columnFiltrationEdge r' (by omega) pq k hpq =
      (K.columnFiltrationSpectralSequence.page r).iCycles pq ≫
        K.columnFiltrationEdge r hr pq k hpq := by
  simp only [columnFiltrationEdge_def,
    K.flip.homologyπ_iso_hom_rowFiltrationEdge_assoc r r' hrr' hr]

/-- *The edge map of the column filtration on the first page.* On the first page, whose object at
$`(-k, 0)` is the homology of the column {lean}`K.X 0` in degree {lean}`k`, the edge map is the map
induced on homology by the inclusion of the column $`0` into the total complex: the identification
{name}`HomologicalComplex₂.flipRowIso` of the column with the row $`0` of {lean}`K.flip`, its
inclusion {name}`HomologicalComplex₂.rowZeroι` into the total complex of {lean}`K.flip`, and the
comparison {name}`HomologicalComplex₂.totalFlipIso` of the total complexes of {lean}`K.flip` and
{lean}`K`. -/
@[reassoc]
theorem columnFiltrationSpectralSequenceFirstPageXIso_inv_columnFiltrationEdge (k : ℕ) :
    (K.columnFiltrationSpectralSequenceFirstPageXIso 0 k).inv ≫
      K.columnFiltrationEdge 2 le_rfl (-(k : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) k
        (Prod.ext (by simp) (by simp)) =
    HomologicalComplex.homologyMap
      ((K.flipRowIso 0).inv ≫ K.flip.rowZeroι ≫ (K.totalFlipIso (down ℕ)).hom) k := by
  rw [columnFiltrationSpectralSequenceFirstPageXIso_eq, Iso.trans_inv,
    HomologicalComplex.homologyMapIso_inv, Category.assoc, columnFiltrationEdge_def,
    K.flip.rowFiltrationSpectralSequenceFirstPageXIso_inv_rowFiltrationEdge_assoc]
  simp only [← HomologicalComplex.homologyMap_comp]

/-- *The edge map of the column filtration on the first page, after an augmentation.* Let
{lean}`ε : K.X 0 ⟶ E` be an augmentation of the column $`0` with {lean}`K.d 1 0 ≫ ε = 0`. On the
first page, whose object at $`(-k, 0)` is the homology of the column {lean}`K.X 0` in degree
{lean}`k`, the edge map followed by the map induced by the augmentation
{name}`HomologicalComplex₂.totalAugmentation` of the total complex is the map induced by {name}`ε`.
-/
theorem
columnFiltrationSpectralSequenceFirstPageXIso_inv_columnFiltrationEdge_homologyMap_totalAugmentation
    {E : ChainComplex C ℕ} (ε : K.X 0 ⟶ E) (hε : K.d 1 0 ≫ ε = 0) (k : ℕ) :
    (K.columnFiltrationSpectralSequenceFirstPageXIso 0 k).inv ≫
      K.columnFiltrationEdge 2 le_rfl (-(k : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) k
        (Prod.ext (by simp) (by simp)) ≫
      HomologicalComplex.homologyMap (K.totalAugmentation ε hε) k =
    HomologicalComplex.homologyMap ε k := by
  have h : (K.flipRowIso 0).inv ≫ K.flip.rowZeroι ≫ (K.totalFlipIso (down ℕ)).hom ≫
      K.totalAugmentation ε hε = ε := by
    ext n
    simp [ιTotal_totalFlipIso_f_hom_assoc]
  rw [K.columnFiltrationSpectralSequenceFirstPageXIso_inv_columnFiltrationEdge_assoc]
  simp only [← HomologicalComplex.homologyMap_comp, Category.assoc, h]

/-- *Collapse onto the column $`0`.* If the page $`r \ge 2` of the spectral sequence of the column
filtration vanishes in the columns $`\ge 1`, the edge map from the page {name}`r` is an isomorphism.
-/
theorem isIso_columnFiltrationEdge_of_isZero (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (k : ℕ)
    (hpq : pq = (-(k : ℤ), 0))
    (h : ∀ pq' : ℤ × ℤ, 1 ≤ pq'.2 → IsZero ((K.columnFiltrationSpectralSequence.page r).X pq')) :
    IsIso (K.columnFiltrationEdge r hr pq k hpq) := by
  have := K.flip.isIso_rowFiltrationEdge_of_isZero r hr pq k hpq h
  rw [columnFiltrationEdge_def]
  infer_instance

/-- *The map onto the column $`1`.* If the page $`r \ge 3` of the spectral sequence of the column
filtration vanishes in the columns $`\ge 2`, the homology of the total complex in degree {lean}`k`
maps onto the object at $`(-k - 1, 1)` of the page {name}`r`: it is the map
{name}`HomologicalComplex₂.rowFiltrationToRowOne` of the flipped bicomplex, after the comparison of
the total complexes of {lean}`K` and {lean}`K.flip`. -/
def columnFiltrationToColumnOne (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) (k : ℕ)
    (hpq : pq = (-(k : ℤ), 0))
    (h : ∀ pq' : ℤ × ℤ, 2 ≤ pq'.2 → IsZero ((K.columnFiltrationSpectralSequence.page r).X pq')) :
    (K.total (down ℕ)).homology k ⟶
      (K.columnFiltrationSpectralSequence.page r).X (pq.1 - 1, pq.2 + 1) :=
  HomologicalComplex.homologyMap (K.totalFlipIso (down ℕ)).inv k ≫
    K.flip.rowFiltrationToRowOne r hr pq k hpq h

/-- The map {name}`HomologicalComplex₂.columnFiltrationToColumnOne` is the map induced on homology
by the inverse of {name}`HomologicalComplex₂.totalFlipIso`, followed by the map onto the row $`1` of
the row filtration of {lean}`K.flip`. -/
lemma columnFiltrationToColumnOne_def (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) (k : ℕ)
    (hpq : pq = (-(k : ℤ), 0))
    (h : ∀ pq' : ℤ × ℤ, 2 ≤ pq'.2 → IsZero ((K.columnFiltrationSpectralSequence.page r).X pq')) :
    K.columnFiltrationToColumnOne r hr pq k hpq h =
      HomologicalComplex.homologyMap (K.totalFlipIso (down ℕ)).inv k ≫
        K.flip.rowFiltrationToRowOne r hr pq k hpq h :=
  (rfl)

/-- The edge map of the column filtration followed by the map onto the column $`1` vanishes. -/
@[reassoc (attr := simp)]
lemma columnFiltrationEdge_columnFiltrationToColumnOne (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) (k : ℕ)
    (hpq : pq = (-(k : ℤ), 0))
    (h : ∀ pq' : ℤ × ℤ, 2 ≤ pq'.2 → IsZero ((K.columnFiltrationSpectralSequence.page r).X pq')) :
    K.columnFiltrationEdge r (by omega) pq k hpq ≫ K.columnFiltrationToColumnOne r hr pq k hpq h =
      0 := by
  simp [columnFiltrationEdge_def, columnFiltrationToColumnOne_def,
    ← HomologicalComplex.homologyMap_comp_assoc]

/-- *The two-column short exact sequence.* If the page $`r \ge 3` of the spectral sequence of the
column filtration vanishes in the columns $`\ge 2`, the sequence
$`0 \to E^{-k,0} \to H_k(\operatorname{Tot} K) \to E^{-k-1,1} \to 0` of the edge map and of the map
onto the column $`1` is short exact. -/
theorem columnFiltrationEdge_shortExact (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) (k : ℕ)
    (hpq : pq = (-(k : ℤ), 0))
    (h : ∀ pq' : ℤ × ℤ, 2 ≤ pq'.2 → IsZero ((K.columnFiltrationSpectralSequence.page r).X pq')) :
    (ShortComplex.mk _ _
      (K.columnFiltrationEdge_columnFiltrationToColumnOne r hr pq k hpq h)).ShortExact := by
  -- the sequence of `K.flip`, with its middle term replaced along the isomorphism induced by
  -- `HomologicalComplex₂.totalFlipIso`; its two maps become the defining equations of the maps
  -- of the column filtration
  refine ShortComplex.shortExact_of_iso ?_ (K.flip.rowFiltrationEdge_shortExact r hr pq k hpq h)
  refine ShortComplex.isoMk (Iso.refl _)
    (HomologicalComplex.homologyMapIso (K.totalFlipIso (down ℕ)) k) (Iso.refl _) ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, columnFiltrationEdge_def,
      HomologicalComplex.homologyMapIso_hom]
  · simp only [Iso.refl_hom, Category.comp_id, columnFiltrationToColumnOne_def,
      HomologicalComplex.homologyMapIso_hom, ← HomologicalComplex.homologyMap_comp_assoc,
      Iso.hom_inv_id, HomologicalComplex.homologyMap_id, Category.id_comp]

end HomologicalComplex₂
