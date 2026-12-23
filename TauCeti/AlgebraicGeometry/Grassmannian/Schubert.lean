/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.RankLocus
public import TauCeti.RingTheory.Grassmannian.Schubert.Field

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Grassmannian.Proper
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# Schubert cells and Schubert rank subschemes of the Grassmannian

Let $`M` be a free module over a commutative ring $`R` with a basis $`b` indexed by
{forward_lean}`Fin n`, and let $`F_j`, the $`j`-th step of the flag of $`b`, be the complete flag
spanned by its first $`j` basis vectors. For strictly increasing zero-based pivot positions
$`p : \operatorname{Fin}(r) \to \operatorname{Fin}(n)`,
{name}`Module.Grassmannian.schemeSchubertLocus` cuts out the determinantal Schubert rank subscheme
$`X_p` of $`G(k, M)` = {name}`Module.Grassmannian.scheme` where each $`F_{p i + 1}` maps to the
universal quotient with rank at most $`p(i) - i`.

This file establishes the scheme-theoretic properties of Schubert rank subschemes and Schubert
cells:

* *Full-flag presentation and Bruhat order:* $`\operatorname{schemeSchubertLocus}(k, b, p)` agrees
  with the rank-condition subscheme imposing the rank bounds at all $`n + 1` steps of
  the flag {name (full := Module.Basis.flag)}`flag` of $`b`
  ({forward (full := Module.Grassmannian.schemeSchubertLocus_eq_schemeRankLocus_flag)}`schemeSchubertLocus_eq_schemeRankLocus_flag`),
  is antitone in $`p` as an ideal sheaf
  ({forward (full := Module.Grassmannian.schemeSchubertLocus_anti)}`schemeSchubertLocus_anti`),
  satisfies
  $`\operatorname{schemeSchubertLocus}(k, b, p) \le \operatorname{schemeSchubertLocus}(k, b, p') \iff \forall i,\ p'(i) \le p(i)`
  under {name}`Nontrivial` $`R` and $`r + k = n`
  ({forward (full := Module.Grassmannian.schemeSchubertLocus_le_iff)}`schemeSchubertLocus_le_iff`),
  and vanishes whenever $`k \le (p i : \mathbb{N}) - i` for all $`i`
  ({forward (full := Module.Grassmannian.schemeSchubertLocus_eq_bot_of_le)}`schemeSchubertLocus_eq_bot_of_le`).
* *Schubert cell scheme and open immersion:* when $`r + k = n`, the affine space
  $`\operatorname{Spec}(\operatorname{MvPolynomial}(\operatorname{echelonFreeEntries}(\operatorname{image}(p)), R))`
  embeds as a closed subscheme of the adapted standard chart
  ({forward (full := Module.Grassmannian.schubertCellToChart)}`schubertCellToChart`) and as an open
  subscheme of $`\operatorname{subscheme}(\operatorname{schemeSchubertLocus}(k, b, p))`
  ({forward (full := Module.Grassmannian.schubertCellToLocus)}`schubertCellToLocus`), forming a
  Cartesian square over $`G(k, M)`
  ({forward (full := Module.Grassmannian.isPullback_schubertCellToChart_schubertCellToLocus)}`isPullback_schubertCellToChart_schubertCellToLocus`).
* *Zariski closure and reduced schematic image:* the Zariski closure of the Schubert cell
  {forward}`Module.Grassmannian.schubertCellι` of $`b`, $`\mathit{hp}` and $`\mathit{hnk}` in
  $`G(k, M)` is the support of $`\operatorname{schemeSchubertLocus}(k, b, p)` over any commutative
  ring $`R`
  ({forward (full := Module.Grassmannian.closure_range_schubertCellι)}`closure_range_schubertCellι`).
  Consequently, the schematic image ideal sheaf
  $`\ker(\operatorname{schubertCell}_\iota(b, \mathit{hp}, \mathit{hnk}))` and
  $`\operatorname{schemeSchubertLocus}(k, b, p)` have the same radical
  ({forward (full := Module.Grassmannian.radical_ker_schubertCellι)}`radical_ker_schubertCellι`),
  and when $`R` is reduced the schematic image ideal sheaf of the Schubert cell equals the radical
  ideal sheaf {name (full := AlgebraicGeometry.Scheme.IdealSheafData.radical)}`radical` of
  $`\operatorname{schemeSchubertLocus}(k, b, p)`
  ({forward (full := Module.Grassmannian.ker_schubertCellι_eq_radical)}`ker_schubertCellι_eq_radical`).
  Whenever {name}`PrimeSpectrum` of $`R` is irreducible, the support is irreducible
  ({forward (full := Module.Grassmannian.isIrreducible_support_schemeSchubertLocus)}`isIrreducible_support_schemeSchubertLocus`)
  and the reduced Schubert subscheme
  {name (full := AlgebraicGeometry.Scheme.IdealSheafData.subscheme)}`subscheme` of the radical of
  $`\operatorname{schemeSchubertLocus}(k, b, p)` is integral
  ({forward (full := Module.Grassmannian.isIntegral_subscheme_radical_schemeSchubertLocus)}`isIntegral_subscheme_radical_schemeSchubertLocus`).

## Main definitions

* {forward}`Module.Grassmannian.schubertCellToChart` of $`b`, $`\mathit{hp}` and $`\mathit{hnk}`:
  the closed immersion from the Schubert cell affine space into the adapted standard chart.
* {forward}`Module.Grassmannian.schubertCellι` of $`b`, $`\mathit{hp}` and $`\mathit{hnk}`: the
  immersion of the Schubert cell into $`G(k, M)`.
* {forward}`Module.Grassmannian.schubertCellToLocus` of $`b`, $`\mathit{hp}` and $`\mathit{hnk}`:
  the open immersion of the Schubert cell into
  {name (full := AlgebraicGeometry.Scheme.IdealSheafData.subscheme)}`subscheme` of
  $`\operatorname{schemeSchubertLocus}(k, b, p)`.

## Main results

* {forward}`Module.Grassmannian.schemeSchubertLocus_eq_schemeRankLocus_flag`,
  {forward}`Module.Grassmannian.schemeSchubertLocus_anti`,
  {forward}`Module.Grassmannian.schemeSchubertLocus_le_iff`, and
  {forward}`Module.Grassmannian.schemeSchubertLocus_eq_bot_of_le`: full-flag presentation and Bruhat
  order.
* {forward}`Module.Grassmannian.isPullback_schubertCellToChart_schubertCellToLocus`: the Schubert
  cell is the intersection of $`\operatorname{schemeSchubertLocus}(k, b, p)` with the adapted chart,
  hence an open subscheme of
  $`\operatorname{subscheme}(\operatorname{schemeSchubertLocus}(k, b, p))`.
* {forward}`Module.Grassmannian.closure_range_schubertCellι`: the Zariski closure of the Schubert
  cell is {name (full := AlgebraicGeometry.Scheme.IdealSheafData.support)}`support` of
  $`\operatorname{schemeSchubertLocus}(k, b, p)`.
* {forward}`Module.Grassmannian.radical_ker_schubertCellι` and
  {forward}`Module.Grassmannian.ker_schubertCellι_eq_radical`: comparison of the schematic image of
  the Schubert cell with the radical of $`\operatorname{schemeSchubertLocus}(k, b, p)`.
* {forward}`Module.Grassmannian.isIrreducible_support_schemeSchubertLocus` and
  {forward}`Module.Grassmannian.isIntegral_subscheme_radical_schemeSchubertLocus`: irreducibility of
  the support and integrality of the reduced Schubert subscheme when {name}`PrimeSpectrum` of $`R`
  is irreducible.

## References

* W. Fulton, _Young tableaux_, London Mathematical Society Student Texts 35, Cambridge University
  Press (1997), §9.4.
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique I_ (Springer, 1971), 9.7.
* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., Mathematical Surveys and
  Monographs 107, American Mathematical Society (2003), Part II, Chapter 13.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module Finset Scheme.IdealSheafData

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {k : ℕ}

/-! ### Full-flag presentation and Bruhat order of Schubert rank subschemes -/

section Bruhat

variable {n r : ℕ}

/-- *Full-flag presentation of the Schubert rank subscheme.* For strictly increasing pivot positions
{lean}`p : Fin r → Fin n`, the Schubert rank locus {lean}`schemeSchubertLocus k b p` cut out by the
{lean}`r` jump conditions agrees with the rank-condition subscheme imposing the rank bounds at all
$`n + 1` subspaces of the complete flag {lean}`b.flag`. -/
theorem schemeSchubertLocus_eq_schemeRankLocus_flag (b : Basis (Fin n) R M)
    {p : Fin r → Fin n} (hp : StrictMono p) :
    schemeSchubertLocus k b p =
      schemeRankLocus k b.flag (fun j ↦ (j : ℕ) - #{i : Fin r | (p i).castSucc < j}) := by
  rw [schemeSchubertLocus_def]
  exact le_antisymm
    (schemeRankLocus_le_of_iSup_le _ _ _ _ fun _ ↦ (iSup_rankLocus_flag_succ_eq b hp _).le)
    (schemeRankLocus_le_of_iSup_le _ _ _ _ fun _ ↦ (iSup_rankLocus_flag_succ_eq b hp _).ge)

/-- *Bruhat monotonicity of Schubert rank subschemes.* If $`p' i \le p i` for every {lean}`i`, then
the ideal sheaf {lean}`schemeSchubertLocus k b p` is contained in
{lean}`schemeSchubertLocus k b p'`, so the closed subscheme $`X_{p'}` is a closed subscheme of
$`X_p`. -/
theorem schemeSchubertLocus_anti (b : Basis (Fin n) R M) {p p' : Fin r → Fin n}
    (hp : StrictMono p) (hp' : StrictMono p') (hle : ∀ i, p' i ≤ p i) :
    schemeSchubertLocus k b p ≤ schemeSchubertLocus k b p' := by
  rw [schemeSchubertLocus_def, schemeSchubertLocus_def]
  exact schemeRankLocus_le_of_iSup_le _ _ _ _ fun _ ↦
    iSup_rankLocus_flag_succ_anti b hp hp' hle _

/-- *Bruhat order characterization of Schubert rank subschemes.* Over a nontrivial ring {lean}`R`,
when $`r + k = n`, {lean}`schemeSchubertLocus k b p ≤ schemeSchubertLocus k b p'` holds if and only
if $`p' i \le p i` for every $`i`. -/
theorem schemeSchubertLocus_le_iff [Nontrivial R] (b : Basis (Fin n) R M) {p p' : Fin r → Fin n}
    (hp : StrictMono p) (hp' : StrictMono p') (hnk : r + k = n) :
    schemeSchubertLocus k b p ≤ schemeSchubertLocus k b p' ↔ ∀ i, p' i ≤ p i := by
  refine ⟨fun h ↦ ?_, schemeSchubertLocus_anti b hp hp'⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let _ := Ideal.Quotient.field m
  let c := (schubertCellEquiv b hp' hnk (R ⧸ m)).symm 0
  have hc' : schemeSchubertLocus k b p' ≤ (toSchemeHom c.val.val).ker := by
    rw [schemeSchubertLocus_def, schemeRankLocus_le_ker_toSchemeHom_iff]
    exact c.property
  have hc : ∀ i, c.val.val.rankLocus (b.flag (p i).succ) ((p i : ℕ) - i) = ⊥ := by
    have hker := h.trans hc'
    rwa [schemeSchubertLocus_def, schemeRankLocus_le_ker_toSchemeHom_iff] at hker
  obtain ⟨p₁, hp₁, hpiv₁, hle₁⟩ :=
    (forall_rankLocus_eq_bot_iff_exists_flagPivots b hp hnk c.val.val).mp hc
  have hpiv' : (b.baseChange (R ⧸ m)).flagPivots c.val.val.toSubmodule = univ.image p' :=
    (mem_chart_and_rankLocus_eq_bot_iff_flagPivots b hp' hnk c.val.val).mp ⟨c.val.property,
        c.property⟩
  have heq : p' = p₁ := (hp'.range_inj_of_wellFoundedLT hp₁).mp <| by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      congrArg (↑· : Finset (Fin n) → Set (Fin n)) (hpiv'.symm.trans hpiv₁)
  exact heq ▸ hle₁

/-- Whenever every rank bound $`(p i : \mathbb{N}) - i` is at least {lean}`k`, the Schubert rank
ideal sheaf vanishes identically, so the corresponding closed subscheme is the whole Grassmannian
$`G(k, M)`. -/
theorem schemeSchubertLocus_eq_bot_of_le (b : Basis (Fin n) R M) {p : Fin r → Fin n}
    (hp : ∀ i, k ≤ (p i : ℕ) - i) :
    schemeSchubertLocus k b p = ⊥ :=
  le_bot_iff.mp <| idealSheafData_le_of_comap_chartι fun x ↦ by
    rw [schemeSchubertLocus_def, comap_chartι_schemeRankLocus,
      iSup_rankLocus_flag_succ_eq_bot_of_le b hp, Ideal.map_bot, comap_bot, le_bot_iff,
      ofIdealTop_eq_bot_iff]

end Bruhat

/-! ### Schubert cell scheme and open immersion into {name}`schemeSchubertLocus` -/

section Cell

variable {n r : ℕ} (b : Basis (Fin n) R M) {p : Fin r → Fin n} (hp : StrictMono p)
  (hnk : r + k = n)

/-- The closed immersion from the Schubert cell affine space
$`\operatorname{Spec}(\operatorname{MvPolynomial}(\operatorname{echelonFreeEntries}(\operatorname{image}(p)), R))`
into the adapted standard chart of $`G(k, M)`, induced by
{name}`Module.Grassmannian.schubertChartAlgHom`. -/
noncomputable def schubertCellToChart :
    Spec (.of (MvPolynomial (Finset.univ.image p).echelonFreeEntries R)) ⟶
      Spec (.of (ChartAlgebra R (fun j ↦ schubertChartBasis b hp hnk (.inr j)))) :=
  Spec.map (CommRingCat.ofHom (schubertChartAlgHom b hp hnk : _ →+* _))

/-- The closed immersion {name}`schubertCellToChart` is the spectrum map of
{name}`schubertChartAlgHom`. -/
theorem schubertCellToChart_def :
    schubertCellToChart b hp hnk =
      Spec.map (CommRingCat.ofHom (schubertChartAlgHom b hp hnk : _ →+* _)) :=
  (rfl)

instance isClosedImmersion_schubertCellToChart :
    IsClosedImmersion (schubertCellToChart b hp hnk) :=
  IsClosedImmersion.spec_of_surjective _ (schubertChartAlgHom_surjective b hp hnk)

/-- The immersion of the Schubert cell $`C_p \cong \mathbb{A}^{\sum_i (p(i) - i)}_R` into the
Grassmannian scheme $`G(k, M)`, obtained by composing {name}`schubertCellToChart` with the adapted
chart open immersion.
-/
noncomputable def schubertCellι :
    Spec (.of (MvPolynomial (Finset.univ.image p).echelonFreeEntries R)) ⟶ scheme R M k :=
  schubertCellToChart b hp hnk ≫ chartι R (fun j ↦ schubertChartBasis b hp hnk (.inr j))

/-- Composing {name}`schubertCellToChart` with the adapted chart immersion yields
{name}`schubertCellι`. -/
@[reassoc (attr := simp)]
theorem schubertCellToChart_chartι :
    schubertCellToChart b hp hnk ≫ chartι R (fun j ↦ schubertChartBasis b hp hnk (.inr j)) =
      schubertCellι b hp hnk :=
  (rfl)

instance isPreimmersion_schubertCellι : IsPreimmersion (schubertCellι b hp hnk) := by
  rw [← schubertCellToChart_chartι]
  infer_instance

/-- {name}`schubertCellι` is a morphism over $`\operatorname{Spec} R`. -/
@[reassoc (attr := simp)]
theorem schubertCellι_toSpec :
    schubertCellι b hp hnk ≫ toSpec R M k =
      Spec.map (CommRingCat.ofHom
        (algebraMap R (MvPolynomial (Finset.univ.image p).echelonFreeEntries R))) := by
  rw [← schubertCellToChart_chartι, schubertCellToChart_def, Category.assoc, chartι_toSpec,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun r ↦ (schubertChartAlgHom b hp hnk).commutes r)

/-- The morphism $`\operatorname{Spec} A \longrightarrow G(k, M)` classifying the Schubert cell
point associated to an {lean}`R`-algebra map {lean}`g` is
{lean}`Spec.map (CommRingCat.ofHom (g : _ →+* A)) ≫ schubertCellι b hp hnk`. -/
@[simp]
theorem toSchemeHom_schubertCellHomEquiv {A : Type u} [CommRing A] [Algebra R A]
    (g : MvPolynomial (Finset.univ.image p).echelonFreeEntries R →ₐ[R] A) :
    toSchemeHom (schubertCellHomEquiv b hp hnk A g).val.val =
      Spec.map (CommRingCat.ofHom (g : _ →+* A)) ≫ schubertCellι b hp hnk := by
  rw [← chartHomEquiv_comp_schubertChartAlgHom, toSchemeHom_chartHomEquiv,
    ← schubertCellToChart_chartι, schubertCellToChart_def, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp, AlgHom.comp_toRingHom]

/-- *Scheme-theoretic intersection of {name}`schemeSchubertLocus` with the adapted chart.* Pulling
back {lean}`schemeSchubertLocus k b p` along the adapted chart open immersion gives the kernel ideal
sheaf of the closed immersion {lean}`schubertCellToChart b hp hnk`. -/
theorem comap_chartι_schemeSchubertLocus :
    (schemeSchubertLocus k b p).comap
      (chartι R (fun j ↦ schubertChartBasis b hp hnk (.inr j))) =
      (schubertCellToChart b hp hnk).ker := by
  rw [schemeSchubertLocus_def, comap_chartι_schemeRankLocus, ← ker_schubertChartAlgHom b hp hnk,
    schubertCellToChart_def, Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom]

/-- The open immersion of the Schubert cell
$`\operatorname{Spec}(\operatorname{MvPolynomial}(\ldots, R))` into the Schubert rank subscheme
{lean}`(schemeSchubertLocus k b p).subscheme`. -/
noncomputable def schubertCellToLocus :
    Spec (.of (MvPolynomial (Finset.univ.image p).echelonFreeEntries R)) ⟶
      (schemeSchubertLocus k b p).subscheme :=
  chartToLocus (comap_chartι_schemeSchubertLocus b hp hnk).le

/-- Composing {name}`schubertCellToLocus` with {name}`subschemeι` yields {name}`schubertCellι`. -/
@[reassoc (attr := simp)]
theorem schubertCellToLocus_subschemeι :
    schubertCellToLocus b hp hnk ≫ (schemeSchubertLocus k b p).subschemeι =
      schubertCellι b hp hnk :=
  (chartToLocus_subschemeι (comap_chartι_schemeSchubertLocus b hp hnk).le).trans
    (schubertCellToChart_chartι b hp hnk)

/-- *The Schubert cell is the pullback of {name}`schemeSchubertLocus` to the adapted chart.* -/
theorem isPullback_schubertCellToChart_schubertCellToLocus :
    IsPullback (schubertCellToChart b hp hnk) (schubertCellToLocus b hp hnk)
      (chartι R (fun j ↦ schubertChartBasis b hp hnk (.inr j)))
      (schemeSchubertLocus k b p).subschemeι :=
  isPullback_chartToLocus (comap_chartι_schemeSchubertLocus b hp hnk)

/-- *The Schubert cell embeds as an open subscheme of
{lean}`(schemeSchubertLocus k b p).subscheme`.* -/
instance isOpenImmersion_schubertCellToLocus : IsOpenImmersion (schubertCellToLocus b hp hnk) :=
  isOpenImmersion_chartToLocus (comap_chartι_schemeSchubertLocus b hp hnk)

/-- *Functor-of-points characterization of {name}`schubertCellι`.* A morphism
$`\operatorname{Spec} A \longrightarrow G(k, M)` classifying $`N \in G(k, A \otimes_R M; A)` factors
through {lean}`schubertCellι b hp hnk` if and only if {lean}`N` lies in the adapted chart and all
Schubert rank loci of {lean}`p` vanish on {lean}`N`. -/
theorem exists_comp_schubertCellι_eq_toSchemeHom_iff {A : Type u} [CommRing A] [Algebra R A]
    (N : G(k, A ⊗[R] M; A)) :
    (∃ f : Spec (.of A) ⟶ Spec (.of (MvPolynomial (Finset.univ.image p).echelonFreeEntries R)),
      f ≫ schubertCellι b hp hnk = toSchemeHom N) ↔
      N ∈ chart A (fun j ↦ (1 : A) ⊗ₜ[R] schubertChartBasis b hp hnk (.inr j)) ∧
        ∀ i : Fin r, N.rankLocus (b.flag (p i).succ) ((p i : ℕ) - i) = ⊥ := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective f
    have hR : CommRingCat.ofHom
        (algebraMap R (MvPolynomial (Finset.univ.image p).echelonFreeEntries R)) ≫ φ =
        CommRingCat.ofHom (algebraMap R A) :=
      Spec.map_injective <| by
        rw [Spec.map_comp, ← schubertCellι_toSpec b hp hnk, ← Category.assoc, hf,
          toSchemeHom_toSpec]
    let g : MvPolynomial (Finset.univ.image p).echelonFreeEntries R →ₐ[R] A :=
      { φ.hom with commutes' := fun r ↦ congr(($hR).hom r) }
    have hN : N = (schubertCellHomEquiv b hp hnk A g).val.val :=
      toSchemeHom_injective (hf.symm.trans (toSchemeHom_schubertCellHomEquiv b hp hnk g).symm)
    rw [hN]
    exact ⟨(schubertCellHomEquiv b hp hnk A g).val.property, (schubertCellHomEquiv b hp hnk A
        g).property⟩
  · rintro ⟨hchart, hrank⟩
    let g := (schubertCellHomEquiv b hp hnk A).symm ⟨⟨N, hchart⟩, hrank⟩
    refine ⟨Spec.map (CommRingCat.ofHom (g : _ →+* A)), ?_⟩
    rw [← toSchemeHom_schubertCellHomEquiv b hp hnk g]
    simp [g]

/-- *Field points of {name}`schubertCellι` via
{name (full := Module.Basis.flagPivots)}`flagPivots`.* Over a field {lean}`K`, the morphism
classifying $`N \in G(k, K \otimes_R M; K)` factors through {lean}`schubertCellι b hp hnk` if and
only if {lean}`(b.baseChange K).flagPivots N.toSubmodule = Finset.univ.image p`. -/
theorem exists_comp_schubertCellι_eq_toSchemeHom_iff_flagPivots {K : Type u} [Field K]
    [Algebra R K] (N : G(k, K ⊗[R] M; K)) :
    (∃ f : Spec (.of K) ⟶ Spec (.of (MvPolynomial (Finset.univ.image p).echelonFreeEntries R)),
      f ≫ schubertCellι b hp hnk = toSchemeHom N) ↔
      (b.baseChange K).flagPivots N.toSubmodule = Finset.univ.image p :=
  (exists_comp_schubertCellι_eq_toSchemeHom_iff b hp hnk N).trans
    (mem_chart_and_rankLocus_eq_bot_iff_flagPivots b hp hnk N)

/-- *Field points of {name}`schemeSchubertLocus` via
{name (full := Module.Basis.flagPivots)}`flagPivots`.* Over a field {lean}`K` (with $`r + k = n`),
the morphism classifying $`N \in G(k, K \otimes_R M; K)` factors through
{lean}`schemeSchubertLocus k b p` if and only if the strictly increasing pivot tuple $`p'` of
{lean}`N.toSubmodule` satisfies $`p' \le p` coordinatewise. -/
theorem schemeSchubertLocus_le_ker_toSchemeHom_iff_exists_flagPivots (hp : StrictMono p)
    (hnk : r + k = n) {K : Type u} [Field K] [Algebra R K] (N : G(k, K ⊗[R] M; K)) :
    schemeSchubertLocus k b p ≤ (toSchemeHom N).ker ↔
      ∃ p' : Fin r → Fin n, StrictMono p' ∧
        (b.baseChange K).flagPivots N.toSubmodule = Finset.univ.image p' ∧
        ∀ i : Fin r, p' i ≤ p i := by
  rw [schemeSchubertLocus_def]
  exact (schemeRankLocus_le_ker_toSchemeHom_iff _ _ N).trans
    (forall_rankLocus_eq_bot_iff_exists_flagPivots b hp hnk N)

end Cell

/-! ### Zariski closure, irreducibility, and reduced schematic image -/

section Closure

variable {n r : ℕ} (b : Basis (Fin n) R M) {p : Fin r → Fin n} (hp : StrictMono p)
  (hnk : r + k = n)

/-- Induction on the Bruhat gap $`\sum_i (p(i) - p'(i))` using one-step $`\mathbb{A}^1`-families
shows that every field-valued point with pivot tuple $`p' \le p` lands in the Zariski closure of
{lean}`schubertCellι b hp hnk`. -/
private theorem range_toSchemeHom_subset_closure_aux :
    ∀ (d : ℕ) {K : Type u} [Field K] [Algebra R K] (N : G(k, K ⊗[R] M; K))
      {p' : Fin r → Fin n}, StrictMono p' → (∀ i, p' i ≤ p i) →
      (b.baseChange K).flagPivots N.toSubmodule = Finset.univ.image p' →
      ∑ i, ((p i : ℕ) - p' i) = d →
      Set.range (toSchemeHom N) ⊆ closure (Set.range (schubertCellι b hp hnk)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro K _ _ N p' hp' hle hpiv hd
    by_cases hne : p' = p
    · subst hne
      obtain ⟨f, hf⟩ :=
        (exists_comp_schubertCellι_eq_toSchemeHom_iff_flagPivots b hp hnk N).mpr hpiv
      rintro _ ⟨q, rfl⟩
      rw [← hf, Scheme.Hom.comp_apply]
      exact subset_closure ⟨f q, rfl⟩
    · obtain ⟨N_poly, p'', hp'', _, hp''_le, hsum, hN₀, hpiv_gen⟩ :=
        exists_sum_sub_lt_and_map_aeval_zero_eq_of_flagPivots_eq b hp hp' hle hne N hpiv
      let P := Polynomial K; let L := FractionRing P
      let ev₀ : P →ₐ[R] K := (Polynomial.aeval (0 : K)).restrictScalars R
      let ι : P →ₐ[R] L := IsScalarTower.toAlgHom R P L
      have hgen := ih _ (hd ▸ hsum) (map ι N_poly) hp'' hp''_le hpiv_gen rfl
      rintro _ ⟨q, rfl⟩
      let q_L : Spec (.of L) := (⊥ : PrimeSpectrum L)
      let q_gen : PrimeSpectrum P := Spec.map (CommRingCat.ofHom (ι : P →+* L)) q_L
      let q₀ : PrimeSpectrum P := Spec.map (CommRingCat.ofHom (ev₀ : P →+* K)) q
      have hle_spec : q_gen ≤ q₀ := by
        rw [← PrimeSpectrum.asIdeal_le_asIdeal]; dsimp only [q_gen]
        rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal, CommRingCat.hom_ofHom]; dsimp only [q_L]
        rw [PrimeSpectrum.asIdeal_bot, ← RingHom.ker_eq_comap_bot,
          (RingHom.injective_iff_ker_eq_bot (ι : P →+* L)).mp (IsFractionRing.injective P L)]
        exact bot_le
      have hspec : toSchemeHom N_poly (q_gen : Spec (.of P)) ⤳
          toSchemeHom N_poly (q₀ : Spec (.of P)) :=
        ((PrimeSpectrum.le_iff_specializes q_gen q₀).mp hle_spec).map
          (toSchemeHom N_poly).continuous
      have heq_gen : toSchemeHom N_poly (q_gen : Spec (.of P)) =
          toSchemeHom (map ι N_poly) q_L := by rw [toSchemeHom_map, Scheme.Hom.comp_apply]
      have heq₀ : toSchemeHom N_poly (q₀ : Spec (.of P)) = toSchemeHom N q := by
        rw [← hN₀, toSchemeHom_map, Scheme.Hom.comp_apply]
      exact heq₀ ▸ hspec.mem_closed isClosed_closure (heq_gen ▸ hgen ⟨q_L, rfl⟩)

/-- Every field-valued point of {lean}`schemeSchubertLocus k b p` lands in the Zariski closure of
the Schubert cell {lean}`schubertCellι b hp hnk`. -/
theorem range_toSchemeHom_subset_closure_range_schubertCellι {K : Type u} [Field K] [Algebra R K]
    (N : G(k, K ⊗[R] M; K)) (hN : schemeSchubertLocus k b p ≤ (toSchemeHom N).ker) :
    Set.range (toSchemeHom N) ⊆ closure (Set.range (schubertCellι b hp hnk)) := by
  obtain ⟨p', hp', hpiv, hle⟩ :=
    (schemeSchubertLocus_le_ker_toSchemeHom_iff_exists_flagPivots b hp hnk N).mp hN
  exact range_toSchemeHom_subset_closure_aux b hp hnk _ N hp' hle hpiv rfl

/-- *The Zariski closure of the Schubert cell is the Schubert rank locus.* Over any commutative ring
{lean}`R`, when $`r + k = n`, the closure of {lean}`Set.range (schubertCellι b hp hnk)` in
$`G(k, M)` equals the underlying closed subset {lean}`(schemeSchubertLocus k b p).support`. -/
theorem closure_range_schubertCellι :
    closure (Set.range (schubertCellι b hp hnk)) = (schemeSchubertLocus k b p).support := by
  refine Set.Subset.antisymm ?_ fun z hz ↦ ?_
  · rw [(schemeSchubertLocus k b p).support.isClosed.closure_subset_iff,
      ← schubertCellToLocus_subschemeι b hp hnk, ← range_subschemeι]
    rintro _ ⟨x, rfl⟩; exact ⟨schubertCellToLocus b hp hnk x, rfl⟩
  · obtain ⟨z₀, rfl⟩ := (range_subschemeι (schemeSchubertLocus k b p)).symm ▸ hz
    let Z := (schemeSchubertLocus k b p).subscheme
    let K : Type u := IsLocalRing.ResidueField (Z.presheaf.stalk z₀)
    let g : Spec (.of K) ⟶ scheme R M k :=
      Z.fromSpecResidueField z₀ ≫ (schemeSchubertLocus k b p).subschemeι
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ toSpec R M k)
    let : Algebra R K := φ.hom.toAlgebra
    obtain ⟨N, hN⟩ := exists_toSchemeHom_eq (A := K) g hφ.symm
    have hker : schemeSchubertLocus k b p ≤ (toSchemeHom N).ker := by
      rw [hN, ← (schemeSchubertLocus k b p).ker_subschemeι]; exact Scheme.Hom.le_ker_comp _ _
    have hpt : (schemeSchubertLocus k b p).subschemeι z₀ ∈ Set.range (toSchemeHom N) :=
      ⟨(default : Spec (Z.residueField z₀)), by
        rw [hN]; exact congrArg (schemeSchubertLocus k b p).subschemeι
          (Z.fromSpecResidueField_apply z₀ default)⟩
    exact range_toSchemeHom_subset_closure_range_schubertCellι b hp hnk N hker hpt

/-- The support of the schematic image of {lean}`schubertCellι b hp hnk` equals the support of
{lean}`schemeSchubertLocus k b p`. -/
theorem support_ker_schubertCellι :
    (schubertCellι b hp hnk).ker.support = (schemeSchubertLocus k b p).support := by
  ext1
  exact (Scheme.Hom.support_ker (schubertCellι b hp hnk)).trans
    (closure_range_schubertCellι b hp hnk)

/-- *Over any commutative ring {lean}`R`, the schematic image of the Schubert cell and the
determinantal Schubert locus have the same radical.* -/
theorem radical_ker_schubertCellι :
    (schubertCellι b hp hnk).ker.radical = (schemeSchubertLocus k b p).radical := by
  rw [← vanishingIdeal_support, ← vanishingIdeal_support, support_ker_schubertCellι]

/-- *When {lean}`R` is reduced, the schematic image ideal sheaf of the Schubert cell equals the
radical of {lean}`schemeSchubertLocus k b p`.* -/
theorem ker_schubertCellι_eq_radical [_root_.IsReduced R] :
    (schubertCellι b hp hnk).ker = (schemeSchubertLocus k b p).radical := by
  refine le_antisymm ?_ ?_
  · rw [← radical_ker_schubertCellι b hp hnk]
    exact le_radical _
  · rw [← vanishingIdeal_support]
    exact vanishingIdeal_le_ker_of_range_subset (schubertCellι b hp hnk)
      (subset_closure.trans_eq (closure_range_schubertCellι b hp hnk))

/-- Whenever {lean}`PrimeSpectrum R` is irreducible, the support of
{lean}`schemeSchubertLocus k b p` is irreducible. -/
theorem isIrreducible_support_schemeSchubertLocus [IrreducibleSpace (PrimeSpectrum R)]
    (hp : StrictMono p) (hnk : r + k = n) :
    IsIrreducible ((schemeSchubertLocus k b p).support : Set (scheme R M k)) := by
  have : (nilradical R).IsPrime := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp ‹_›
  have hnil : nilradical (MvPolynomial (univ.image p).echelonFreeEntries R) =
      Ideal.comap (MvPolynomial.map (Ideal.Quotient.mk (nilradical R))) ⊥ := by
    ext f
    simp [mem_nilradical, MvPolynomial.isNilpotent_iff, MvPolynomial.ext_iff,
      MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  have : IrreducibleSpace (Spec (.of (MvPolynomial (univ.image p).echelonFreeEntries R))) :=
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr
      (hnil ▸ Ideal.isPrime_bot.comap _)
  rw [← closure_range_schubertCellι b hp hnk, ← Set.image_univ]
  exact ((IrreducibleSpace.isIrreducible_univ _).image _
    (schubertCellι b hp hnk).continuous.continuousOn).closure

/-- Whenever {lean}`PrimeSpectrum R` is irreducible, the reduced Schubert subscheme
{lean}`(schemeSchubertLocus k b p).radical.subscheme` is an integral scheme. -/
theorem isIntegral_subscheme_radical_schemeSchubertLocus [IrreducibleSpace (PrimeSpectrum R)]
    (hp : StrictMono p) (hnk : r + k = n) :
    IsIntegral (schemeSchubertLocus k b p).radical.subscheme := by
  rw [← vanishingIdeal_support]
  exact isIntegral_subscheme_vanishingIdeal (isIrreducible_support_schemeSchubertLocus b hp hnk)

end Closure

end Module.Grassmannian
