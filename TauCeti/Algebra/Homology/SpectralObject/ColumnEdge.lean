/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.Edge
public import TauCeti.Algebra.Homology.SpectralObject.SpectralSequenceMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The edge map from the abutment to the first page

Let $`X` be a spectral object in an abelian category, indexed by {name}`EInt`, with its $`E_2`
cohomological spectral sequence, whose first page (numbered $`2`) has at $`(p, q)` the object
$`H^n(q \le q + 1)`, $`n = p + q`. Suppose that $`H^{n-1}(q + 1 \le \top)` and
$`H^n(q + 1 \le \top)` vanish: no differential reaches the object at $`(p, q)` on any page, and the
piece $`F_{q+1} H^n` of the filtration of the abutment is the whole abutment. For a first-quadrant
spectral object this is the case of the column $`p = 0`, that is $`q = n`.

Then $`H^n(q \le q + 1) \longrightarrow H^n(q \le \top)` is an isomorphism, and the *edge map*
{forward (full := CategoryTheory.Abelian.SpectralObject.abutmentToFirstPageX)}`abutmentToFirstPageX`
of $`X`, $`pq` and $`n` from the abutment $`H^n(\bot \le \top)` to the object at $`pq = (p, q)` on
the first page is the map $`H^n(\bot \le \top) \longrightarrow H^n(q \le \top)` followed by the
inverse of this isomorphism and by the identification of $`H^n(q \le q + 1)` with the first page. On
the classes coming from $`H^n(\bot \le q + 1)` it is the map
$`H^n(\bot \le q + 1) \longrightarrow H^n(q \le q + 1)`
({forward (full := CategoryTheory.Abelian.SpectralObject.H_map_comp_abutmentToFirstPageX)}`H_map_comp_abutmentToFirstPageX`),
its kernel is the piece $`F_q H^n` of the filtration
({forward (full := CategoryTheory.Abelian.SpectralObject.abutmentToFirstPageX_exact)}`abutmentToFirstPageX_exact`),
and it is natural in $`X`
({forward (full := CategoryTheory.Abelian.SpectralObject.abutmentToFirstPageX_naturality)}`abutmentToFirstPageX_naturality`).

It factors as the projection
{name (full := CategoryTheory.Abelian.SpectralObject.abutmentToEInfty)}`abutmentToEInfty` of $`X`,
$`q` and $`n` from the abutment onto the graded piece $`E_{\infty} = F_{q+1} H^n / F_q H^n`,
followed by a monomorphism
{forward (full := CategoryTheory.Abelian.SpectralObject.EInftyToFirstPageX)}`EInftyToFirstPageX` of
$`X`, $`pq` and $`n` from $`E_{\infty}` to the first page
({forward (full := CategoryTheory.Abelian.SpectralObject.abutmentToEInfty_EInftyToFirstPageX)}`abutmentToEInfty_EInftyToFirstPageX`):
this is the classical description
$`H^n \twoheadrightarrow E_{\infty}^{p,q} \hookrightarrow E_2^{p,q}` of the edge map onto a column
which no differential reaches.

This is the edge map dual to the edge map
{name (scope := "TauCeti.Algebra.Homology.SpectralObject.Edge")}`CategoryTheory.Abelian.SpectralObject.EInftyToAbutment`
of $`X` from the bottom row into the abutment, of
{module}`TauCeti.Algebra.Homology.SpectralObject.Edge`.

## Main definitions and results

* {forward}`CategoryTheory.Abelian.SpectralObject.abutmentToFirstPageX`: the edge map
  $`H^n(\bot \le \top) \longrightarrow E_2^{p,q}`, characterized by
  {forward (full := CategoryTheory.Abelian.SpectralObject.H_map_comp_abutmentToFirstPageX)}`H_map_comp_abutmentToFirstPageX`.
* {forward}`CategoryTheory.Abelian.SpectralObject.abutmentToFirstPageX_exact`: the sequence
  $`F_q H^n \longrightarrow H^n(\bot \le \top) \longrightarrow E_2^{p,q}` is exact.
* {forward}`CategoryTheory.Abelian.SpectralObject.abutmentToFirstPageX_naturality`: naturality.
* {forward}`CategoryTheory.Abelian.SpectralObject.EInftyToFirstPageX`: the monomorphism
  $`E_{\infty}^{p,q} \longrightarrow E_2^{p,q}` through which the edge map factors.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge University Press, 1994,
  Section 5.2, for the edge maps of a first-quadrant spectral sequence.
-/

public section

namespace CategoryTheory.Abelian.SpectralObject

open ComposableArrows Limits

variable {C : Type*} [Category* C] [Abelian C] (X : SpectralObject C EInt)

section

variable (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2)
  (h₀ : IsZero ((X.H (n - 1)).obj (mk₁ (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)))))
  (h₁ : IsZero ((X.H n).obj (mk₁ (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)))))

include h₀ h₁ in
/-- When $`H^{n-1}(q + 1 \le \top)` and $`H^n(q + 1 \le \top)` vanish, the map
$`H^n(q \le q + 1) \longrightarrow H^n(q \le \top)` is an isomorphism. -/
private lemma isIso_H_map_twoδ₂Toδ₁_of_isZero :
    IsIso ((X.H n).map (twoδ₂Toδ₁ (homOfLE (coe_le_coe_add_one pq.2))
      (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (homOfLE le_top) (Subsingleton.elim _ _))) :=
  X.isIso_H_map_twoδ₂Toδ₁ (n - 1) n (by omega) _ _ _ _ h₀ h₁

/-- *The edge map from the abutment to the first page.* When $`H^{n-1}(q + 1 \le \top)` and
$`H^n(q + 1 \le \top)` vanish, the map
$`H^n(\bot \le \top) \longrightarrow H^n(q \le \top) \cong H^n(q \le q + 1)` to the object at
$`pq = (p, q)`, $`n = p + q`, on the first page (numbered $`2`) of the spectral sequence. -/
noncomputable def abutmentToFirstPageX :
    X.abutment n ⟶ ((X.spectralSequence coreE₂Cohomological).page 2).X pq :=
  have := X.isIso_H_map_twoδ₂Toδ₁_of_isZero pq n h₀ h₁
  (X.H n).map (twoδ₁Toδ₀ (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2))
      (homOfLE (le_top : (pq.2 : EInt) ≤ ⊤)) (homOfLE bot_le) (Subsingleton.elim _ _)) ≫
    CategoryTheory.inv ((X.H n).map (twoδ₂Toδ₁ (homOfLE (coe_le_coe_add_one pq.2))
      (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (homOfLE le_top) (Subsingleton.elim _ _))) ≫
    (X.spectralSequenceFirstPageXIso coreE₂Cohomological pq pq.2 ((pq.2 + 1 : ℤ) : EInt)
      rfl rfl n hn).inv

/-- The edge map {lean}`X.abutmentToFirstPageX`, followed by the identification of the first page
with $`H^n(q \le q + 1)` and by $`H^n(q \le q + 1) \longrightarrow H^n(q \le \top)`, is the map
$`H^n(\bot \le \top) \longrightarrow H^n(q \le \top)`. -/
@[reassoc]
lemma abutmentToFirstPageX_comp_spectralSequenceFirstPageXIso_hom_comp_H_map :
    X.abutmentToFirstPageX pq n hn h₀ h₁ ≫
        (X.spectralSequenceFirstPageXIso coreE₂Cohomological pq pq.2 ((pq.2 + 1 : ℤ) : EInt)
          rfl rfl n hn).hom ≫
        (X.H n).map (twoδ₂Toδ₁ (homOfLE (coe_le_coe_add_one pq.2))
          (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (homOfLE le_top)
          (Subsingleton.elim _ _)) =
      (X.H n).map (twoδ₁Toδ₀ (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2))
        (homOfLE (le_top : (pq.2 : EInt) ≤ ⊤)) (homOfLE bot_le) (Subsingleton.elim _ _)) := by
  simp [abutmentToFirstPageX]

/-- *The edge map on the classes coming from $`H^n(\bot \le q + 1)`.* The map
$`H^n(\bot \le q + 1) \longrightarrow H^n(\bot \le \top)` followed by the edge map
{lean}`X.abutmentToFirstPageX` is the map $`H^n(\bot \le q + 1) \longrightarrow H^n(q \le q + 1)`
followed by the identification with the first page. Since the first map is an epimorphism
($`F_{q+1} H^n` is the whole abutment), this characterizes the edge map. -/
@[reassoc]
lemma H_map_comp_abutmentToFirstPageX :
    (X.H n).map (twoδ₂Toδ₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 + 1 : ℤ) : EInt)))
        (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (homOfLE bot_le)
        (Subsingleton.elim _ _)) ≫ X.abutmentToFirstPageX pq n hn h₀ h₁ =
      (X.H n).map (twoδ₁Toδ₀ (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2))
        (homOfLE (coe_le_coe_add_one pq.2)) (homOfLE bot_le) (Subsingleton.elim _ _)) ≫
      (X.spectralSequenceFirstPageXIso coreE₂Cohomological pq pq.2 ((pq.2 + 1 : ℤ) : EInt)
        rfl rfl n hn).inv := by
  have := X.isIso_H_map_twoδ₂Toδ₁_of_isZero pq n h₀ h₁
  rw [← cancel_mono ((X.spectralSequenceFirstPageXIso coreE₂Cohomological pq pq.2
      ((pq.2 + 1 : ℤ) : EInt) rfl rfl n hn).hom ≫ (X.H n).map (twoδ₂Toδ₁
        (homOfLE (coe_le_coe_add_one pq.2)) (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤))
        (homOfLE le_top) (Subsingleton.elim _ _))), Category.assoc,
    abutmentToFirstPageX_comp_spectralSequenceFirstPageXIso_hom_comp_H_map, Category.assoc,
    Iso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_comp]
  -- both sides are induced by the unique morphism from `⊥ ≤ q + 1` to `q ≤ ⊤`
  congr 1

/-- The edge map {lean}`X.abutmentToFirstPageX` vanishes on the piece $`F_q H^n` of the filtration.
-/
@[reassoc (attr := simp)]
lemma abutmentFiltrationι_abutmentToFirstPageX :
    X.abutmentFiltrationι pq.2 n ≫ X.abutmentToFirstPageX pq n hn h₀ h₁ = 0 := by
  rw [← cancel_epi (X.pOpcycles (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2))
    (homOfLE (le_top : (pq.2 : EInt) ≤ ⊤)) n), pOpcycles_abutmentFiltrationι_assoc,
    abutmentToFirstPageX, X.zero₂_assoc, zero_comp, comp_zero]

/-- *The kernel of the edge map.* The sequence
$`F_q H^n \longrightarrow H^n(\bot \le \top) \longrightarrow E_2^{p,q}`, the embedding of the piece
$`F_q H^n` of the filtration followed by the edge map {lean}`X.abutmentToFirstPageX`, is exact. -/
theorem abutmentToFirstPageX_exact :
    (ShortComplex.mk _ _ (X.abutmentFiltrationι_abutmentToFirstPageX pq n hn h₀ h₁)).Exact := by
  have := X.isIso_H_map_twoδ₂Toδ₁_of_isZero pq n h₀ h₁
  exact ShortComplex.exact_of_iso
    (S₁ := X.kernelSequenceOpcycles (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2))
      (homOfLE (le_top : (pq.2 : EInt) ≤ ⊤)) (homOfLE bot_le) (Subsingleton.elim _ _) n)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      ((asIso ((X.H n).map (twoδ₂Toδ₁ (homOfLE (coe_le_coe_add_one pq.2))
        (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (homOfLE le_top)
        (Subsingleton.elim _ _)))).symm ≪≫
        (X.spectralSequenceFirstPageXIso coreE₂Cohomological pq pq.2 ((pq.2 + 1 : ℤ) : EInt)
          rfl rfl n hn).symm)
      (by simp [abutmentFiltrationι_eq]) (by simp [abutmentToFirstPageX]))
    (X.kernelSequenceOpcycles_exact (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2))
      (homOfLE (le_top : (pq.2 : EInt) ≤ ⊤)) (homOfLE bot_le) (Subsingleton.elim _ _) n)

variable {Y : SpectralObject C EInt} (φ : X ⟶ Y)
  (h₀' : IsZero ((Y.H (n - 1)).obj (mk₁ (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)))))
  (h₁' : IsZero ((Y.H n).obj (mk₁ (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)))))

/-- *Naturality of the edge map.* The edge maps {name}`abutmentToFirstPageX` commute with the maps
induced by a morphism {lean}`φ` of spectral objects on the abutments and on the first pages. -/
@[reassoc]
lemma abutmentToFirstPageX_naturality :
    (φ.hom n).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        Y.abutmentToFirstPageX pq n hn h₀' h₁' =
      X.abutmentToFirstPageX pq n hn h₀ h₁ ≫
        spectralSequencePageXMap coreE₂Cohomological φ 2 le_rfl pq := by
  have := Y.isIso_H_map_twoδ₂Toδ₁_of_isZero pq n h₀' h₁'
  rw [← cancel_mono ((Y.spectralSequenceFirstPageXIso coreE₂Cohomological pq pq.2
      ((pq.2 + 1 : ℤ) : EInt) rfl rfl n hn).hom ≫ (Y.H n).map (twoδ₂Toδ₁
        (homOfLE (coe_le_coe_add_one pq.2)) (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤))
        (homOfLE le_top) (Subsingleton.elim _ _))), Category.assoc,
    abutmentToFirstPageX_comp_spectralSequenceFirstPageXIso_hom_comp_H_map, Category.assoc,
    spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom_assoc,
    ← (φ.hom n).naturality, ← (φ.hom n).naturality,
    abutmentToFirstPageX_comp_spectralSequenceFirstPageXIso_hom_comp_H_map_assoc]

end

section EInfty

variable (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2)
  (h₀ : IsZero ((X.H (n - 1)).obj (mk₁ (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)))))
  (h₁ : IsZero ((X.H n).obj (mk₁ (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)))))

/-- The monomorphism $`E_{\infty}^{p,q} \longrightarrow E_2^{p,q}` from the graded piece
$`F_{q+1} H^n / F_q H^n` of the abutment to the first page, when $`H^{n-1}(q + 1 \le \top)`
vanishes: invert the top-index comparison, then apply the bottom-index monomorphism. -/
noncomputable def EInftyToFirstPageX :
    X.EInfty pq.2 n ⟶ ((X.spectralSequence coreE₂Cohomological).page 2).X pq :=
  (X.isoMapFourδ₄Toδ₃' ⊥ pq.2 ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt) ⊤
    bot_le (coe_le_coe_add_one pq.2) le_rfl le_top (n - 1) n (n + 1) h₀).inv ≫
    X.mapFourδ₁Toδ₀' ⊥ pq.2 pq.2 ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt)
      bot_le le_rfl (coe_le_coe_add_one pq.2) le_rfl (n - 1) n (n + 1) ≫
    (X.spectralSequencePageXIso coreE₂Cohomological 2 le_rfl pq pq.2 pq.2
      ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt) (congrArg _ (by omega)) rfl rfl
      (congrArg _ (by omega)) (n - 1) n (n + 1) hn).inv

/-- The inclusion from $`E_{\infty}` to the first page is the inverse top-index comparison followed
by the bottom-index comparison and the page identification, assuming only
$`H^{n-1}(q + 1 \le \top) = 0`.
-/
lemma EInftyToFirstPageX_def :
    X.EInftyToFirstPageX pq n hn h₀ =
      (X.isoMapFourδ₄Toδ₃' ⊥ pq.2 ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt) ⊤
        bot_le (coe_le_coe_add_one pq.2) le_rfl le_top (n - 1) n (n + 1) h₀).inv ≫
        X.mapFourδ₁Toδ₀' ⊥ pq.2 pq.2 ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt)
          bot_le le_rfl (coe_le_coe_add_one pq.2) le_rfl (n - 1) n (n + 1) ≫
        (X.spectralSequencePageXIso coreE₂Cohomological 2 le_rfl pq pq.2 pq.2
          ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt) (congrArg _ (by omega)) rfl rfl
          (congrArg _ (by omega)) (n - 1) n (n + 1) hn).inv := (rfl)

/-- The map {lean}`X.EInftyToFirstPageX` from $`E_{\infty}^{p,q}` to the first page is a
monomorphism. -/
instance mono_EInftyToFirstPageX : Mono (X.EInftyToFirstPageX pq n hn h₀) := by
  dsimp [EInftyToFirstPageX]
  infer_instance

/-- *The edge map factors through $`E_{\infty}`.* The edge map {lean}`X.abutmentToFirstPageX` is the
projection {name (full := CategoryTheory.Abelian.SpectralObject.abutmentToEInfty)}`abutmentToEInfty`
of the abutment onto $`E_{\infty}^{p,q}`, followed by the monomorphism
{lean}`X.EInftyToFirstPageX` into the first page. -/
@[reassoc]
lemma abutmentToEInfty_EInftyToFirstPageX :
    have := X.isIso_abutmentFiltrationι h₁
    X.abutmentToEInfty pq.2 n ≫ X.EInftyToFirstPageX pq n hn h₀ =
      X.abutmentToFirstPageX pq n hn h₀ h₁ := by
  have := X.isIso_abutmentFiltrationι h₁
  have := X.epi_H_map_twoδ₂Toδ₁ n
    (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 + 1 : ℤ) : EInt)))
    (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (homOfLE bot_le)
    (Subsingleton.elim _ _) h₁
  -- Test on classes from `H^n(⊥ ≤ q + 1)`, which surject onto the abutment.
  rw [← cancel_epi ((X.H n).map (twoδ₂Toδ₁
    (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 + 1 : ℤ) : EInt)))
    (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (homOfLE bot_le)
    (Subsingleton.elim _ _)))]
  rw [H_map_comp_abutmentToFirstPageX, ← pOpcycles_abutmentFiltrationι, Category.assoc,
    abutmentFiltrationι_abutmentToEInfty_assoc, ← opcyclesToE_EInftyIsoCokernel_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  -- The projection to the graded piece is induced by the top-index comparison on cycles.
  rw [X.p_opcyclesToE_assoc (n₀ := n - 1) (n₁ := n) (n₂ := n + 1), EInftyToFirstPageX]
  have hmap := X.πE_map _ _ _ _ _ _
    (fourδ₄Toδ₃' (⊥ : EInt) pq.2 ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt) ⊤
      bot_le (coe_le_coe_add_one pq.2) le_rfl le_top) (𝟙 _) (n - 1) n (n + 1)
  simp only [cyclesMap_id, Category.id_comp] at hmap
  rw [← reassoc_of% hmap]
  simp only [isoMapFourδ₄Toδ₄'_hom_inv_id_assoc]
  -- The remaining bottom-index comparison is the first-page map on these classes.
  exact (X.H_map_comp_spectralSequenceFirstPageXIso_inv pq n hn).symm

/-- The edge map from $`E_{\infty}^{n-a,a}` into the abutment, for $`a < q` with $`F_a H^n = 0`,
followed by the edge map {lean}`X.abutmentToFirstPageX` to $`E_2^{p,q}`, vanishes. -/
@[reassoc (attr := simp)]
lemma EInftyToAbutment_abutmentToFirstPageX (a : ℤ) (h : IsZero (X.abutmentFiltration a n))
    (ha : a < pq.2) :
    X.EInftyToAbutment a n h ≫ X.abutmentToFirstPageX pq n hn h₀ h₁ = 0 := by
  have := X.isIso_cokernel_π_abutmentFiltrationMap_of_isZero h
  rw [EInftyToAbutment_eq, Category.assoc, Category.assoc,
    ← X.abutmentFiltrationMapOfLE_ι (a + 1) pq.2 n (by omega)]
  simp only [Category.assoc, abutmentFiltrationι_abutmentToFirstPageX, comp_zero]

/-- *Exactness at the abutment of the two edge maps.* Let $`a < q` be such that the piece $`F_a H^n`
of the filtration vanishes, and the objects $`E_2^{n-s,s}` of the first page vanish for
$`a < s < q`. Then the edge map $`E_{\infty}^{n-a,a} \longrightarrow H^n(\bot \le \top)`
({lean}`X.EInftyToAbutment`), followed by the edge map
$`H^n(\bot \le \top) \longrightarrow E_2^{p,q}` ({lean}`X.abutmentToFirstPageX`), is exact. For a
first-quadrant spectral object, with $`a = 0` and $`q = n \ge 1`, this is the exactness of
$`E_{\infty}^{n,0} \longrightarrow H^n \longrightarrow E_2^{0,n}` when $`E_2^{n-s,s} = 0` for
$`0 < s < n`. -/
theorem EInftyToAbutment_abutmentToFirstPageX_exact (a : ℤ)
    (h : IsZero (X.abutmentFiltration a n)) (ha : a < pq.2)
    (hE : ∀ s : ℤ, a < s → s < pq.2 →
      IsZero (((X.spectralSequence coreE₂Cohomological).page 2).X (n - s, s))) :
    (ShortComplex.mk _ _ (X.EInftyToAbutment_abutmentToFirstPageX pq n hn h₀ h₁ a h ha)).Exact := by
  have := X.isIso_cokernel_π_abutmentFiltrationMap_of_isZero h
  -- `F_{a+1} H^n ⟶ F_q H^n` is an isomorphism, since the graded pieces in between vanish
  have := X.isIso_abutmentFiltrationMapOfLE_of_isZero_EInfty (a := a + 1) (b := pq.2) (n := n)
    (by omega) fun s hs hs' ↦
      X.isZero_EInfty_of_isZero_page_two (n - s, s) n (by simp) (hE s (by omega) hs')
  -- so `E_∞^{n-a,a} ≅ F_{a+1} H^n ≅ F_q H^n` identifies the sequence with
  -- `F_q H^n ⟶ H^n(⊥ ≤ ⊤) ⟶ E₂^{p,q}`
  let ψ : ShortComplex.mk _ _ (X.EInftyToAbutment_abutmentToFirstPageX pq n hn h₀ h₁ a h ha) ⟶
      ShortComplex.mk _ _ (X.abutmentFiltrationι_abutmentToFirstPageX pq n hn h₀ h₁) :=
    ShortComplex.homMk ((X.EInftyIsoCokernel a n).hom ≫
        CategoryTheory.inv (cokernel.π (X.abutmentFiltrationMap a n)) ≫
        X.abutmentFiltrationMapOfLE (a + 1) pq.2 n (by omega)) (𝟙 _) (𝟙 _)
      (by simp [EInftyToAbutment_eq]) (by simp)
  have : IsIso ψ.τ₁ := inferInstanceAs (IsIso (_ ≫ _ ≫ _))
  have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso ψ.τ₃ := inferInstanceAs (IsIso (𝟙 _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2
    (X.abutmentToFirstPageX_exact pq n hn h₀ h₁)

end EInfty

end CategoryTheory.Abelian.SpectralObject
