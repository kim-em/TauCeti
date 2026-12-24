/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Resolution.Basic
public import Mathlib.Algebra.Homology.Additive
import scripts.DocRoles

set_option doc.verso true

/-!
# The chain complex of a finite resolution

A finite $`P`-resolution of $`X` in an exact category is a chain of conflations

```
K₁ ↪ Q₀ ↠ X,   K₂ ↪ Q₁ ↠ K₁,   …,   Kₙ ↪ Qₙ₋₁ ↠ Kₙ₋₁
```

ending at a syzygy $`K_n` satisfying $`P`. Splicing the conflations together gives the bounded
chain complex

```
0 ⟶ Kₙ ⟶ Qₙ₋₁ ⟶ ⋯ ⟶ Q₁ ⟶ Q₀
```

augmented by the deflation $`Q_0 \twoheadrightarrow X`: the differential
$`Q_{k+1} \longrightarrow Q_k` is the composite
$`Q_{k+1} \twoheadrightarrow K_{k+1} \hookrightarrow Q_k`, and the terms beyond $`K_n` are zero.
This file constructs that complex from the recursive data, so that the comparison theory of
resolutions can be phrased with Mathlib's chain maps and chain homotopies.

The construction commutes with conflation-exact functors: the complex of the image of a
resolution under such a functor $`F` is the image under $`F` of its complex. This is what makes the
comparison theory functorial, and in particular compatible with the grading shift of a graded
exact category.

## Main definitions

* {forward}`TauCeti.ExactStructure.FiniteResolution.term`: the $`n`-th term $`Q_n` of the complex,
  with $`K_n` in degree $`n` and zero beyond.
* {forward}`TauCeti.ExactStructure.FiniteResolution.aug`: the augmentation $`Q_0 \longrightarrow X`.
* {forward}`TauCeti.ExactStructure.FiniteResolution.d`: the differential
  $`Q_{n+1} \longrightarrow Q_n`.
* {forward}`TauCeti.ExactStructure.FiniteResolution.toChainComplex`: the $`\mathbb{N}`-indexed chain
  complex of the terms and differentials.
* {forward}`TauCeti.ExactStructure.FiniteResolution.termMapIso` and
  {forward}`TauCeti.ExactStructure.FiniteResolution.toChainComplexMapIso`: the terms and the complex
  of the image of a resolution under a conflation-exact functor are the images of the terms and of
  the complex.

## Main results

* {forward}`TauCeti.ExactStructure.FiniteResolution.d_comp_d` and
  {forward}`TauCeti.ExactStructure.FiniteResolution.d_comp_aug`: the differentials square to zero
  and the augmentation kills the first differential.
* {forward}`TauCeti.ExactStructure.FiniteResolution.isDeflation_aug`: the augmentation is a
  deflation.
* {forward}`TauCeti.ExactStructure.FiniteResolution.prop_term_of_le_length` and
  {forward}`TauCeti.ExactStructure.FiniteResolution.isZero_term_of_length_lt`: the terms up to the
  length satisfy $`P`, and the terms beyond it are zero.
* {forward}`TauCeti.ExactStructure.FiniteResolution.aug_map` and
  {forward}`TauCeti.ExactStructure.FiniteResolution.d_map`: the augmentation and the differentials
  of an image resolution are the images of the augmentation and the differentials.

## Implementation notes

{forward}`TauCeti.ExactStructure.FiniteResolution.term` is exposed, for the same reason as
{name}`TauCeti.ExactStructure.FiniteResolution.syzygy`: it is the type index of the augmentation, of
the differential, and of every family of morphisms between the complexes of two resolutions, and the
recursive constructions of those families only typecheck when
{forward}`TauCeti.ExactStructure.FiniteResolution.term` at index $`n + 1` of the resolution
{forward}`TauCeti.ExactStructure.FiniteResolution.step` … $`r` reduces to
{forward}`TauCeti.ExactStructure.FiniteResolution.term` of $`r` at index $`n`. It is moreover
reducible, so that {tactic}`simp` and {tactic}`rw` unify a morphism typed with
{forward}`TauCeti.ExactStructure.FiniteResolution.term` at index $`n + 1` of the resolution
{forward}`TauCeti.ExactStructure.FiniteResolution.step` … $`r` against one typed with
{forward}`TauCeti.ExactStructure.FiniteResolution.term` of $`r` at index $`n`; without this every
lemma mixing the two would need an explicit {name}`rfl` step. The price is that the equation lemmas
of {forward (full := TauCeti.ExactStructure.FiniteResolution.term)}`term` are not simp lemmas:
{tactic}`simp` indexes left-hand sides at reducible transparency, so
{forward}`TauCeti.ExactStructure.FiniteResolution.term` at index $`0` of
{forward}`TauCeti.ExactStructure.FiniteResolution.base` applied to hX is unfolded before it could be
matched and the lemmas would never fire. They are stated for {tactic}`rw` and term-mode use. The
augmentation and the differential are sealed behind their equations.
{forward (full := TauCeti.ExactStructure.FiniteResolution.toChainComplex)}`toChainComplex` is an
abbreviation, exactly as Mathlib's {name}`ChainComplex.of` is, so that its terms are the terms of
the resolution definitionally; {tactic}`simp` therefore computes its differentials through
{name}`ChainComplex.of_d`, and
{forward (full := TauCeti.ExactStructure.FiniteResolution.toChainComplex_d)}`toChainComplex_d` is
the {tactic}`rw` form of that lemma.

## References

* Theo Bühler, _Exact categories_, Expositiones Mathematicae *28* (2010), 1--69, Section 12,
  for resolutions in a Quillen exact category as acyclic complexes.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

namespace ExactStructure

variable {E : ExactStructure C} {P : ObjectProperty C}

namespace FiniteResolution

/-- The $`n`-th term of the chain complex of a finite resolution: the resolving term $`Q_n` for
$`n` below the length, the last syzygy $`K_n` in degree $`n` equal to the length, and a zero object
beyond. -/
@[expose, reducible] noncomputable def term : ∀ {X : C}, FiniteResolution E P X → ℕ → C
  | X, .base _, 0 => X
  | _, .base _, _ + 1 => 0
  | _, .step (Q := Q) _ _ _ _ _ _, 0 => Q
  | _, .step _ _ _ _ _ r, n + 1 => r.term n

theorem term_base_zero {X : C} (hX : P X) : (base (E := E) hX).term 0 = X := rfl

theorem term_base_succ {X : C} (hX : P X) (n : ℕ) :
    (base (E := E) hX).term (n + 1) = 0 := rfl

theorem term_step_zero {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X)
    (zero : i ≫ p = 0) (hp : E.Conflation (ShortComplex.mk i p zero))
    (r : FiniteResolution E P K) : (step hQ i p zero hp r).term 0 = Q := rfl

theorem term_step_succ {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X)
    (zero : i ≫ p = 0) (hp : E.Conflation (ShortComplex.mk i p zero))
    (r : FiniteResolution E P K) (n : ℕ) :
    (step hQ i p zero hp r).term (n + 1) = r.term n := rfl

/-- Every term of index at most the length satisfies {lean}`P`. -/
theorem prop_term_of_le_length {X : C} (r : FiniteResolution E P X) {n : ℕ}
    (hn : n ≤ r.length) : P (r.term n) := by
  induction r generalizing n with
  | base hX =>
      obtain rfl : n = 0 := by simpa using hn
      exact hX
  | step hQ i p zero hp r ih =>
      cases n with
      | zero => exact hQ
      | succ n => exact ih (by simpa using hn)

/-- Every term of index beyond the length is a zero object. -/
theorem isZero_term_of_length_lt {X : C} (r : FiniteResolution E P X) {n : ℕ}
    (hn : r.length < n) : IsZero (r.term n) := by
  induction r generalizing n with
  | base hX =>
      cases n with
      | zero => simp at hn
      | succ n => exact isZero_zero C
  | step hQ i p zero hp r ih =>
      cases n with
      | zero => simp at hn
      | succ n => exact ih (by simpa using hn)

/-- The augmentation of the complex of a resolution: the deflation $`Q_0 \twoheadrightarrow X` of
its first conflation, or the identity of {lean}`X` for the empty chain. -/
noncomputable def aug : ∀ {X : C} (r : FiniteResolution E P X), r.term 0 ⟶ X
  | _, .base _ => 𝟙 _
  | _, .step _ _ p _ _ _ => p

@[simp] theorem aug_base {X : C} (hX : P X) : (base (E := E) hX).aug = 𝟙 X := (rfl)

@[simp] theorem aug_step {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X) (zero : i ≫ p = 0)
    (hp : E.Conflation (ShortComplex.mk i p zero)) (r : FiniteResolution E P K) :
    (step hQ i p zero hp r).aug = p := (rfl)

/-- The augmentation is a deflation. -/
theorem isDeflation_aug {X : C} (r : FiniteResolution E P X) : E.IsDeflation r.aug := by
  cases r with
  | base hX => exact E.isDeflation_id _
  | step hQ i p zero hp r => exact E.isDeflation_g hp

/-- The differential $`Q_{n+1} \longrightarrow Q_n` of the complex of a resolution: the composite of
the deflation $`Q_{n+1} \twoheadrightarrow K_{n+1}` with the inflation
$`K_{n+1} \hookrightarrow Q_n`. -/
noncomputable def d : ∀ {X : C} (r : FiniteResolution E P X) (n : ℕ), r.term (n + 1) ⟶ r.term n
  | _, .base _, _ => 0
  | _, .step _ i _ _ _ r, 0 => r.aug ≫ i
  | _, .step _ _ _ _ _ r, n + 1 => r.d n

@[simp] theorem d_base {X : C} (hX : P X) (n : ℕ) : (base (E := E) hX).d n = 0 := (rfl)

@[simp] theorem d_step_zero {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X) (zero : i ≫ p = 0)
    (hp : E.Conflation (ShortComplex.mk i p zero)) (r : FiniteResolution E P K) :
    (step hQ i p zero hp r).d 0 = r.aug ≫ i := (rfl)

@[simp] theorem d_step_succ {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X) (zero : i ≫ p = 0)
    (hp : E.Conflation (ShortComplex.mk i p zero)) (r : FiniteResolution E P K) (n : ℕ) :
    (step hQ i p zero hp r).d (n + 1) = r.d n := (rfl)

/-- The augmentation kills the first differential. -/
@[reassoc (attr := simp)]
theorem d_comp_aug {X : C} (r : FiniteResolution E P X) : r.d 0 ≫ r.aug = 0 := by
  cases r with
  | base hX => simp
  | step hQ i p zero hp r => simp [zero]

/-- The differentials square to zero. -/
@[reassoc (attr := simp)]
theorem d_comp_d {X : C} (r : FiniteResolution E P X) (n : ℕ) : r.d (n + 1) ≫ r.d n = 0 := by
  induction r generalizing n with
  | base hX => simp
  | step hQ i p zero hp r ih =>
      cases n with
      | zero => simp
      | succ n => simpa using ih n

/-- The chain complex of a finite resolution: the resolving terms with the spliced
differentials, $`K_n` in degree $`n` equal to the length, and zero beyond. -/
noncomputable abbrev toChainComplex {X : C} (r : FiniteResolution E P X) : ChainComplex C ℕ :=
  ChainComplex.of r.term r.d r.d_comp_d

/-- The differential of the complex in consecutive degrees. Not a simp lemma, since {tactic}`simp`
proves it from {name}`ChainComplex.of_d` through the abbreviation; it is the form {tactic}`rw` can
use, which does not see {name}`ChainComplex.of.d` through the abbreviation, and unifies with offset
degrees such as {lean}`r.toChainComplex.d (n + 2) (n + 1)`. -/
theorem toChainComplex_d {X : C} (r : FiniteResolution E P X) (n : ℕ) :
    r.toChainComplex.d (n + 1) n = r.d n :=
  ChainComplex.of_d _ _ n

section Map

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  {E' : ExactStructure D} {P' : ObjectProperty D} {F : C ⥤ D} [F.Additive]
  (hF : E.IsConflationExact E' F) (hPP' : P ≤ P'.inverseImage F)

/-- The terms of the image of a resolution under a conflation-exact functor {lean}`F` are the images
of its terms: the identity in degrees up to the length, and the isomorphism $`0 \cong F 0` beyond
it. -/
noncomputable def termMapIso : ∀ {X : C} (r : FiniteResolution E P X) (n : ℕ),
    (r.map hF hPP').term n ≅ F.obj (r.term n)
  | X, .base _, 0 => Iso.refl (F.obj X)
  | _, .base _, _ + 1 => F.mapZeroObject.symm
  | _, .step (Q := Q) _ _ _ _ _ _, 0 => Iso.refl (F.obj Q)
  | _, .step _ _ _ _ _ r, n + 1 => termMapIso r n

@[simp] theorem termMapIso_base_zero {X : C} (hX : P X) :
    termMapIso hF hPP' (base (E := E) hX) 0 = Iso.refl (F.obj X) := (rfl)

@[simp] theorem termMapIso_base_succ {X : C} (hX : P X) (n : ℕ) :
    termMapIso hF hPP' (base (E := E) hX) (n + 1) = F.mapZeroObject.symm := (rfl)

@[simp] theorem termMapIso_step_zero {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X)
    (zero : i ≫ p = 0) (hp : E.Conflation (ShortComplex.mk i p zero))
    (r : FiniteResolution E P K) :
    termMapIso hF hPP' (step hQ i p zero hp r) 0 = Iso.refl (F.obj Q) := (rfl)

@[simp] theorem termMapIso_step_succ {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X)
    (zero : i ≫ p = 0) (hp : E.Conflation (ShortComplex.mk i p zero))
    (r : FiniteResolution E P K) (n : ℕ) :
    termMapIso hF hPP' (step hQ i p zero hp r) (n + 1) = termMapIso hF hPP' r n := (rfl)

/-- The augmentation of the image of a resolution is the image of its augmentation. -/
@[simp]
theorem aug_map {X : C} (r : FiniteResolution E P X) :
    (r.map hF hPP').aug = (termMapIso hF hPP' r 0).hom ≫ F.map r.aug := by
  -- `dsimp only [map]` unfolds the image of a constructor, which `simp [map_base]` cannot do
  -- here: the type of the augmentation depends on the resolution.
  cases r <;> dsimp only [map] <;> simp [termMapIso]

/-- The differentials of the image of a resolution are the images of its differentials. -/
@[simp]
theorem d_map {X : C} (r : FiniteResolution E P X) (n : ℕ) :
    (r.map hF hPP').d n =
      (termMapIso hF hPP' r (n + 1)).hom ≫ F.map (r.d n) ≫ (termMapIso hF hPP' r n).inv := by
  induction r generalizing n with
  | base hX => dsimp only [map]; simp
  | step hQ i p zero hp r ih =>
      dsimp only [map]
      cases n with
      | zero => simp [termMapIso, aug_map]
      | succ n => simpa [termMapIso] using ih n

/-- The complex of the image of a resolution under a conflation-exact functor {lean}`F` is the image
of its complex under {lean}`F`. -/
noncomputable def toChainComplexMapIso {X : C} (r : FiniteResolution E P X) :
    (r.map hF hPP').toChainComplex ≅ (F.mapHomologicalComplex _).obj r.toChainComplex :=
  HomologicalComplex.Hom.isoOfComponents (termMapIso hF hPP' r) (by
    rintro _ n rfl
    simp [d_map])

@[simp]
theorem toChainComplexMapIso_hom_f {X : C} (r : FiniteResolution E P X) (n : ℕ) :
    (toChainComplexMapIso hF hPP' r).hom.f n = (termMapIso hF hPP' r n).hom := (rfl)

@[simp]
theorem toChainComplexMapIso_inv_f {X : C} (r : FiniteResolution E P X) (n : ℕ) :
    (toChainComplexMapIso hF hPP' r).inv.f n = (termMapIso hF hPP' r n).inv := (rfl)

end Map

end FiniteResolution

end ExactStructure

end TauCeti
