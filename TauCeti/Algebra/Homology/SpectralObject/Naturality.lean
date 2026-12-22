/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.Abutment
public import TauCeti.Algebra.Homology.SpectralObject.SpectralSequenceMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the abutment and of the limit objects of spectral objects indexed by {name}`EInt`

Let $`\varphi : X \longrightarrow Y` be a morphism of spectral objects indexed by {name}`EInt`. On
the abutments $`H^n(\bot \le \top)` it is the component $`\varphi_n` at $`\bot \le \top`, and on the
pieces $`F_q H^n = \operatorname{opZ}^n(\bot \le q, q \le \top)` of their filtrations it is
$`\operatorname{opcyclesMapOfHom}(\varphi)`. These maps are compatible with the embeddings of the
pieces and with the inclusions $`F_q H^n \longrightarrow F_{q+1} H^n`
({forward (full := CategoryTheory.Abelian.SpectralObject.abutmentFiltrationι_naturality)}`abutmentFiltrationι_naturality`,
{forward (full := CategoryTheory.Abelian.SpectralObject.abutmentFiltrationMap_naturality)}`abutmentFiltrationMap_naturality`),
so $`\varphi` induces maps $`\operatorname{abutmentGradedMap}(\varphi, q, n)` on the graded pieces
$`F_{q+1} H^n / F_q H^n`.

The convergence data of the spectral sequence are natural in $`\varphi`, with the morphism of
spectral sequences
$`\operatorname{spectralSequencePageXMap}(\operatorname{coreE_2Cohomological}, \varphi)` on the
pages and $`\operatorname{EInftyMap}(\varphi, q, n)`, the map $`\operatorname{EMap}(\varphi)` on the
limit objects $`E^n(\bot \le q \le q + 1 \le \top)`:

* the identification of $`E^n(\bot \le q \le q + 1 \le \top)` with the graded piece
  ({forward (full := CategoryTheory.Abelian.SpectralObject.EInftyIsoCokernel_hom_naturality)}`EInftyIsoCokernel_hom_naturality`);
* the identification of a page object with $`E^n(\bot \le q \le q + 1 \le q + r - 1)` when the
  filtration is bounded below
  ({forward (full := CategoryTheory.Abelian.SpectralObject.spectralSequencePageXIsoEBot_hom_naturality)}`spectralSequencePageXIsoEBot_hom_naturality`);
* the epimorphisms from the pages onto $`E^n(\bot \le q \le q + 1 \le \top)` and the maps to the
  later pages
  ({forward (full := CategoryTheory.Abelian.SpectralObject.spectralSequencePageXToEInfty_naturality)}`spectralSequencePageXToEInfty_naturality`,
  {forward (full := CategoryTheory.Abelian.SpectralObject.spectralSequencePageXToPageX_naturality)}`spectralSequencePageXToPageX_naturality`).

## Main definitions

* $`\operatorname{EInftyMap}(\varphi, q, n)`: the map
  $`\operatorname{EInfty}(X, q, n) \longrightarrow \operatorname{EInfty}(Y, q, n)` on the limit
  objects.
* $`\operatorname{abutmentGradedMap}(\varphi, q, n)`: the map
  $`F_{q+1} H^n / F_q H^n \longrightarrow F_{q+1} H^n / F_q H^n` on the graded pieces of the
  abutments.

## Main results

* {forward}`CategoryTheory.Abelian.SpectralObject.EInftyIsoCokernel_hom_naturality`: $`E_\infty` is
  naturally the graded piece of the abutment.
* {forward}`CategoryTheory.Abelian.SpectralObject.spectralSequencePageXToEInfty_naturality`: the
  maps from the pages onto $`E_\infty` are natural.
* {forward (full := CategoryTheory.Abelian.SpectralObject.spectralSequencePageXToEInfty_comp_EInftyIsoCokernel_hom_naturality)}`spectralSequencePageXToEInfty_comp_EInftyIsoCokernel_hom_naturality`:
  the maps from the pages onto the graded pieces are natural.
* {forward}`CategoryTheory.Abelian.SpectralObject.spectralSequencePageXToPageX_naturality`: the maps
  to the later pages are natural.
-/

public section

namespace CategoryTheory.Abelian.SpectralObject

open ComposableArrows Limits

variable {C : Type*} [Category* C] [Abelian C] {X Y Z : SpectralObject C EInt} (φ : X ⟶ Y)
  (ψ : Y ⟶ Z)

section Abutment

/-- The embeddings $`F_q H^n \longrightarrow H^n(\bot \le \top)` of the pieces of the filtrations of
the abutments are natural. -/
@[reassoc]
lemma abutmentFiltrationι_naturality (q n : ℤ) :
    opcyclesMapOfHom φ (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤))
        n ≫ Y.abutmentFiltrationι q n =
      X.abutmentFiltrationι q n ≫ (φ.hom n).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) := by
  rw [abutmentFiltrationι_eq, abutmentFiltrationι_eq, opcyclesMapOfHom_fromOpcycles]

/-- The inclusions $`F_q H^n \longrightarrow F_{q+1} H^n` of the pieces of the filtrations of the
abutments are natural. -/
@[reassoc]
lemma abutmentFiltrationMap_naturality (q n : ℤ) :
    X.abutmentFiltrationMap q n ≫
        opcyclesMapOfHom φ (homOfLE (bot_le : (⊥ : EInt) ≤ ((q + 1 : ℤ) : EInt)))
          (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤)) n =
      opcyclesMapOfHom φ (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤))
          n ≫ Y.abutmentFiltrationMap q n := by
  rw [← cancel_mono (Y.abutmentFiltrationι (q + 1) n), Category.assoc, Category.assoc,
    abutmentFiltrationι_naturality, abutmentFiltrationMap_ι_assoc, abutmentFiltrationMap_ι,
    abutmentFiltrationι_naturality]

/-- The map $`F_{q+1} H^n / F_q H^n \longrightarrow F_{q+1} H^n / F_q H^n` on the graded pieces of
the filtrations of the abutments induced by a morphism of spectral objects. -/
noncomputable def abutmentGradedMap (q n : ℤ) :
    cokernel (X.abutmentFiltrationMap q n) ⟶ cokernel (Y.abutmentFiltrationMap q n) :=
  cokernel.map _ _ _ _ (abutmentFiltrationMap_naturality φ q n).symm

/-- The map on the graded pieces is induced by the map on the pieces $`F_{q+1} H^n`. -/
@[reassoc (attr := simp)]
lemma π_abutmentGradedMap (q n : ℤ) :
    cokernel.π (X.abutmentFiltrationMap q n) ≫ abutmentGradedMap φ q n =
      opcyclesMapOfHom φ (homOfLE (bot_le : (⊥ : EInt) ≤ ((q + 1 : ℤ) : EInt)))
          (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤)) n ≫
        cokernel.π (Y.abutmentFiltrationMap q n) :=
  cokernel.π_desc _ _ _

/-- The identity induces the identity on the graded pieces. -/
@[simp]
lemma abutmentGradedMap_id (q n : ℤ) : abutmentGradedMap (𝟙 X) q n = 𝟙 _ :=
  coequalizer.hom_ext (by simp)

/-- The map on the graded pieces induced by a composite is the composite of the induced maps. -/
@[reassoc, simp]
lemma abutmentGradedMap_comp (q n : ℤ) :
    abutmentGradedMap (φ ≫ ψ) q n = abutmentGradedMap φ q n ≫ abutmentGradedMap ψ q n :=
  coequalizer.hom_ext (by simp)

/-- The map {lean}`X.EInfty q n ⟶ Y.EInfty q n` on the limit objects
$`E^n(\bot \le q \le q + 1 \le \top)` induced by a morphism of spectral objects. -/
noncomputable abbrev EInftyMap (q n : ℤ) : X.EInfty q n ⟶ Y.EInfty q n :=
  EMap φ (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (coe_le_coe_add_one q))
    (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤)) (n - 1) n (n + 1) (sub_add_cancel n 1) rfl

/-- *$`E_\infty` is naturally the graded piece of the abutment.* Through {name}`EInftyIsoCokernel`,
the map induced by {lean}`φ` on $`E^n(\bot \le q \le q + 1 \le \top)` is the map on the graded
pieces $`F_{q+1} H^n / F_q H^n`. -/
@[reassoc]
lemma EInftyIsoCokernel_hom_naturality (q n : ℤ) :
    EInftyMap φ q n ≫ (Y.EInftyIsoCokernel q n).hom =
      (X.EInftyIsoCokernel q n).hom ≫ abutmentGradedMap φ q n := by
  rw [← cancel_epi (X.opcyclesToE (homOfLE (bot_le : (⊥ : EInt) ≤ q))
      (homOfLE (coe_le_coe_add_one q)) (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤))
      (homOfLE bot_le) (Subsingleton.elim _ _) (n - 1) n (n + 1) (sub_add_cancel n 1) rfl),
    ← opcyclesMapOfHom_opcyclesToE_assoc, opcyclesToE_EInftyIsoCokernel_hom,
    opcyclesToE_EInftyIsoCokernel_hom_assoc, π_abutmentGradedMap]

end Abutment

section Pages

variable (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2)

/-- The identification {name}`spectralSequencePageXIsoEBot` of the object at {lean}`pq` $`= (p, q)`
on page {lean}`r` with $`E^n(\bot \le q \le q + 1 \le q + r - 1)` is natural. -/
@[reassoc]
lemma spectralSequencePageXIsoEBot_hom_naturality
    (hX₀ : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r + 2 : ℤ) : EInt))))))
    (hY₀ : IsZero ((Y.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r + 2 : ℤ) : EInt)))))) :
    spectralSequencePageXMap coreE₂Cohomological φ r hr pq ≫
        (Y.spectralSequencePageXIsoEBot r hr pq n hn hY₀).hom =
      (X.spectralSequencePageXIsoEBot r hr pq n hn hX₀).hom ≫
        EMap φ (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2)) (homOfLE (coe_le_coe_add_one pq.2))
          (homOfLE (show ((pq.2 + 1 : ℤ) : EInt) ≤ ((pq.2 + r - 1 : ℤ) : EInt) by simp; lia))
          (n - 1) n (n + 1) (sub_add_cancel n 1) rfl := by
  -- the indices of the recipe `coreE₂Cohomological`, as hypotheses with their syntactic types
  have e₀ : ((pq.2 - r + 2 : ℤ) : EInt) = coreE₂Cohomological.i₀ r pq hr := rfl
  have e₁ : ((pq.2 : ℤ) : EInt) = coreE₂Cohomological.i₁ pq := rfl
  have e₂ : ((pq.2 + 1 : ℤ) : EInt) = coreE₂Cohomological.i₂ pq := rfl
  have e₃ : ((pq.2 + r - 1 : ℤ) : EInt) = coreE₂Cohomological.i₃ r pq hr := rfl
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv, spectralSequencePageXIsoEBot_inv,
    spectralSequencePageXIsoEBot_inv, Category.assoc,
    spectralSequencePageXMap_eq coreE₂Cohomological φ r hr pq _ _ _ _ e₀ e₁ e₂ e₃ (n - 1) n
      (n + 1) hn (sub_add_cancel n 1) rfl, Iso.inv_hom_id_assoc, map_EMap_assoc]

/-- *The maps from the pages onto $`E_\infty` are natural.* When $`H^{n+1}(\bot \le q - r + 2)`
vanishes for {lean}`X` and {lean}`Y`, the epimorphisms {name}`spectralSequencePageXToEInfty` from
the objects at {lean}`pq` $`= (p, q)` on page {lean}`r` onto $`E^n(\bot \le q \le q + 1 \le \top)`
commute with the maps induced by {lean}`φ`. -/
@[reassoc]
lemma spectralSequencePageXToEInfty_naturality
    (hX₀ : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r + 2 : ℤ) : EInt))))))
    (hY₀ : IsZero ((Y.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r + 2 : ℤ) : EInt)))))) :
    spectralSequencePageXMap coreE₂Cohomological φ r hr pq ≫
        Y.spectralSequencePageXToEInfty r hr pq n hn hY₀ =
      X.spectralSequencePageXToEInfty r hr pq n hn hX₀ ≫ EInftyMap φ pq.2 n := by
  rw [spectralSequencePageXToEInfty_def, spectralSequencePageXToEInfty_def,
    spectralSequencePageXIsoEBot_hom_naturality_assoc φ r hr pq n hn hX₀ hY₀, Category.assoc,
    map_EMap]

/-- *The maps from the pages onto the graded pieces are natural.* When
$`H^{n+1}(\bot \le q - r + 2)` vanishes for {lean}`X` and {lean}`Y`, the epimorphisms
{name}`spectralSequencePageXToEInfty` followed by {name}`EInftyIsoCokernel`, from the objects at
{lean}`pq` $`= (p, q)` on page {lean}`r` onto the graded pieces $`F_{q+1} H^n / F_q H^n`, intertwine
{lean}`spectralSequencePageXMap coreE₂Cohomological φ` with {lean}`abutmentGradedMap φ`. -/
@[reassoc]
lemma spectralSequencePageXToEInfty_comp_EInftyIsoCokernel_hom_naturality
    (hX₀ : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r + 2 : ℤ) : EInt))))))
    (hY₀ : IsZero ((Y.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r + 2 : ℤ) : EInt)))))) :
    spectralSequencePageXMap coreE₂Cohomological φ r hr pq ≫
        Y.spectralSequencePageXToEInfty r hr pq n hn hY₀ ≫ (Y.EInftyIsoCokernel pq.2 n).hom =
      X.spectralSequencePageXToEInfty r hr pq n hn hX₀ ≫ (X.EInftyIsoCokernel pq.2 n).hom ≫
        abutmentGradedMap φ pq.2 n := by
  rw [spectralSequencePageXToEInfty_naturality_assoc φ r hr pq n hn hX₀ hY₀,
    EInftyIsoCokernel_hom_naturality]

/-- *The maps to the later pages are natural.* When $`H^{n+1}(\bot \le q - r + 2)` and
$`H^{n+1}(\bot \le q - r' + 2)` vanish for {lean}`X` and {lean}`Y`, the maps
{name}`spectralSequencePageXToPageX` from the objects at {lean}`pq` $`= (p, q)` on page {lean}`r` to
those on page $`r' \ge r` commute with the maps induced by {lean}`φ`. -/
@[reassoc]
lemma spectralSequencePageXToPageX_naturality (r' : ℤ) (hrr' : r ≤ r')
    (hX₀ : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r + 2 : ℤ) : EInt))))))
    (hX₀' : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r' + 2 : ℤ) : EInt))))))
    (hY₀ : IsZero ((Y.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r + 2 : ℤ) : EInt))))))
    (hY₀' : IsZero ((Y.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r' + 2 : ℤ) : EInt)))))) :
    spectralSequencePageXMap coreE₂Cohomological φ r hr pq ≫
        Y.spectralSequencePageXToPageX r r' hr hrr' pq n hn hY₀ hY₀' =
      X.spectralSequencePageXToPageX r r' hr hrr' pq n hn hX₀ hX₀' ≫
        spectralSequencePageXMap coreE₂Cohomological φ r' (hr.trans hrr') pq := by
  have h := spectralSequencePageXIsoEBot_hom_naturality φ r' (hr.trans hrr') pq n hn hX₀' hY₀'
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h
  rw [spectralSequencePageXToPageX_def, spectralSequencePageXToPageX_def,
    spectralSequencePageXIsoEBot_hom_naturality_assoc φ r hr pq n hn hX₀ hY₀]
  simp only [Category.assoc]
  rw [h, map_EMap_assoc]

end Pages

end CategoryTheory.Abelian.SpectralObject
