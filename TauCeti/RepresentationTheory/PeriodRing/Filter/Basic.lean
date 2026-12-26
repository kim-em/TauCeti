/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Admissible

import TauCeti.RepresentationTheory.PeriodRing.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Filter-based period invariants and admissibility along filters

For a representation $`\rho` of a monoid $`G` on an $`F`-vector space $`V`, a period ring $`B`, a
subring $`E` of $`G`-invariant scalars, and a filter {forward_lean}`(l : Filter G)`,
{forward}`Representation.periodInvariantsFilter` collects the elements of $`B \otimes_{F} V` fixed
by $`\operatorname{periodAction}_{\rho}(B, g)` for $`l`-almost all $`g`. Here $`l = \top` recovers
ordinary global admissibility ({name}`Representation.periodComparison`), while taking $`l` to be the
neighbourhood filter of $`1` models admissibility after restriction to an open subgroup (as used for
potential admissibility).
{forward (full := Representation.periodInvariantsFilter)}`periodInvariantsFilter` is antitone in
$`l` and sends binary suprema to intersections, so admissibility (surjectivity of
{forward (full := Representation.periodComparisonFilter)}`periodComparisonFilter`) along $`l`
implies admissibility along every finer filter $`l' \le l`, and global admissibility ($`\top`)
implies admissibility along every $`l`. Along a compatible monoid homomorphism $`\varphi` from $`G'`
to $`G`, filter-based invariants and admissibility for $`\rho \circ \varphi` along $`l'` equal those
for $`\rho` along $`\operatorname{map}(\varphi, l')`.

## Main definitions and results

* {forward}`Representation.periodInvariantsFilter`,
  {forward}`Representation.mem_periodInvariantsFilter_iff`,
  {forward}`Representation.coe_periodInvariantsFilter`,
  {forward}`Representation.periodInvariantsFilter_top`,
  {forward}`Representation.periodInvariantsFilter_antitone`,
  {forward}`Representation.periodInvariantsFilter_sup`
* {forward}`Representation.periodComparisonFilter`,
  {forward}`Representation.periodComparisonFilter_tmul`,
  {forward}`Representation.range_periodComparisonFilter`,
  {forward}`Representation.periodComparisonFilter_surjective_iff_span_eq_top`
* {forward}`Representation.periodComparisonFilter_surjective_of_le`,
  {forward}`Representation.periodComparisonFilter_injective_top_iff`,
  {forward}`Representation.periodComparisonFilter_surjective_top_iff`,
  {forward}`Representation.periodComparisonFilter_bijective_top_iff`,
  {forward}`Representation.periodComparisonFilter_surjective_of_periodComparison_surjective`
* {forward}`Representation.periodInvariantsFilter_comp`,
  {forward}`Representation.periodComparisonFilter_surjective_comp_iff`,
  {forward}`Representation.periodComparisonFilter_surjective_comp_of_tendsto`,
  {forward}`Representation.eq_of_periodComparisonFilter_surjective_of_tendsto`

## References

* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009), Chapter 5;
  J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque *223* (1994), 113–184.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), [src/Lib/PadicHodge/Crystalline/Basic.lean][Basic] (the source's definition
  New.Period.fixedPeriods, the source's monotonicity lemma New.Period.IsAdmissible.mono, the
  source's lemma New.Period.IsCrystalline.isPotentiallyCrystalline, the source's lemma
  characterizing admissibility of a composition, the source's lemma
  New.Period.IsPotentiallyCrystalline.comp).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/Basic.lean
-/

public section

open Filter Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G : Type*} (B E : Type*) {V : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- The {lean}`E`-submodule of $`B \otimes_{F} V` fixed by
$`\operatorname{periodAction}_{\rho}(B, g)` for {lean}`l`-almost all $`g`. -/
def periodInvariantsFilter (ρ : Representation F G V) (l : Filter G) : Submodule E (B ⊗[F] V) where
  carrier := {x | ∀ᶠ g in l, ρ.periodAction B g x = x}
  add_mem' hx hy := (hx.and hy).mono fun _ ⟨hx', hy'⟩ ↦ by simp [hx', hy']
  zero_mem' := Eventually.of_forall fun _ ↦ map_zero _
  smul_mem' e x hx := hx.mono fun _ hg ↦ by
    rw [← algebraMap_smul B e x, map_smulₛₗ, MulSemiringAction.toRingHom_apply, smul_algebraMap, hg]

variable {B E}

/-- Membership in {lean}`ρ.periodInvariantsFilter B E l`. -/
@[simp] theorem mem_periodInvariantsFilter_iff (ρ : Representation F G V) (l : Filter G)
    {x : B ⊗[F] V} :
    x ∈ ρ.periodInvariantsFilter B E l ↔ ∀ᶠ g in l, ρ.periodAction B g x = x := Iff.rfl

/-- The underlying set of {lean}`ρ.periodInvariantsFilter B E l`. -/
@[simp] theorem coe_periodInvariantsFilter (ρ : Representation F G V) (l : Filter G) :
    (ρ.periodInvariantsFilter B E l : Set (B ⊗[F] V)) =
      {x : B ⊗[F] V | ∀ᶠ g in l, ρ.periodAction B g x = x} := by rfl

/-- At $`\top`, {name}`periodInvariantsFilter` recovers {name}`periodInvariants`. -/
@[simp] theorem periodInvariantsFilter_top (ρ : Representation F G V) :
    ρ.periodInvariantsFilter B E ⊤ = ρ.periodInvariants B E := by ext x; simp

/-- {name}`periodInvariantsFilter` is antitone in the filter $`l`. -/
theorem periodInvariantsFilter_antitone (ρ : Representation F G V) :
    Antitone (ρ.periodInvariantsFilter B E) := fun _ _ hle _ hx ↦ hx.filter_mono hle

/-- Periods fixed along $`l_1 \sqcup l_2` are those fixed along both {lean}`l₁` and {lean}`l₂`. -/
theorem periodInvariantsFilter_sup (ρ : Representation F G V) (l₁ l₂ : Filter G) :
    ρ.periodInvariantsFilter B E (l₁ ⊔ l₂) =
      ρ.periodInvariantsFilter B E l₁ ⊓ ρ.periodInvariantsFilter B E l₂ := by ext x; simp

variable (B E) in
/-- Fontaine's comparison map $`B \otimes_{E} D_{B,l}(V) \to B \otimes_{F} V` for periods fixed
along {lean}`l`. -/
def periodComparisonFilter (ρ : Representation F G V) (l : Filter G) :
    B ⊗[E] ρ.periodInvariantsFilter B E l →ₗ[B] B ⊗[F] V :=
  (ρ.periodInvariantsFilter B E l).subtype.liftBaseChange B

/-- Evaluation of {name}`periodComparisonFilter` on pure tensors. -/
@[simp] theorem periodComparisonFilter_tmul (ρ : Representation F G V) (l : Filter G) (b : B)
    (x : ρ.periodInvariantsFilter B E l) :
    ρ.periodComparisonFilter B E l (b ⊗ₜ x) = b • (x : B ⊗[F] V) :=
  LinearMap.liftBaseChange_tmul _ _ _ _

/-- The range of {lean}`ρ.periodComparisonFilter B E l` is the {lean}`B`-span of the
{lean}`l`-invariant periods. -/
theorem range_periodComparisonFilter (ρ : Representation F G V) (l : Filter G) :
    LinearMap.range (ρ.periodComparisonFilter B E l) =
      Submodule.span B (ρ.periodInvariantsFilter B E l : Set (B ⊗[F] V)) := by
  rw [periodComparisonFilter, LinearMap.range_liftBaseChange, Submodule.range_subtype]

/-- Surjectivity of {lean}`ρ.periodComparisonFilter B E l` equals {lean}`l`-invariant periods
spanning $`B \otimes V`. -/
theorem periodComparisonFilter_surjective_iff_span_eq_top (ρ : Representation F G V)
    (l : Filter G) : Function.Surjective (ρ.periodComparisonFilter B E l) ↔
      Submodule.span B (ρ.periodInvariantsFilter B E l : Set (B ⊗[F] V)) = ⊤ := by
  rw [← LinearMap.range_eq_top, range_periodComparisonFilter]

/-- Admissibility along {lean}`l` implies admissibility along every finer filter $`l' \le l`. -/
theorem periodComparisonFilter_surjective_of_le (ρ : Representation F G V) {l l' : Filter G}
    (hle : l' ≤ l) (h : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    Function.Surjective (ρ.periodComparisonFilter B E l') := by
  rw [← LinearMap.range_eq_top, range_periodComparisonFilter] at h ⊢
  exact eq_top_mono (Submodule.span_mono (ρ.periodInvariantsFilter_antitone hle)) h

/-- Injectivity of {lean}`ρ.periodComparisonFilter B E ⊤` equals injectivity of
$`\operatorname{periodComparison}(B, E)`. -/
theorem periodComparisonFilter_injective_top_iff (ρ : Representation F G V) :
    Function.Injective (ρ.periodComparisonFilter B E ⊤) ↔
      Function.Injective (ρ.periodComparison B E) := by
  rw [periodComparisonFilter, periodComparison_def, periodInvariantsFilter_top]

/-- Surjectivity of {lean}`ρ.periodComparisonFilter B E ⊤` equals surjectivity of
$`\operatorname{periodComparison}(B, E)`. -/
theorem periodComparisonFilter_surjective_top_iff (ρ : Representation F G V) :
    Function.Surjective (ρ.periodComparisonFilter B E ⊤) ↔
      Function.Surjective (ρ.periodComparison B E) := by
  rw [← LinearMap.range_eq_top, range_periodComparisonFilter, periodInvariantsFilter_top,
    ← LinearMap.range_eq_top, range_periodComparison]

/-- Bijectivity of {lean}`ρ.periodComparisonFilter B E ⊤` equals bijectivity of
$`\operatorname{periodComparison}(B, E)`. -/
theorem periodComparisonFilter_bijective_top_iff (ρ : Representation F G V) :
    Function.Bijective (ρ.periodComparisonFilter B E ⊤) ↔
      Function.Bijective (ρ.periodComparison B E) :=
  and_congr (periodComparisonFilter_injective_top_iff ρ)
    (periodComparisonFilter_surjective_top_iff ρ)

/-- Global admissibility implies admissibility along every filter {lean}`l`. -/
theorem periodComparisonFilter_surjective_of_periodComparison_surjective
    (ρ : Representation F G V) (l : Filter G) (h : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective (ρ.periodComparisonFilter B E l) :=
  ρ.periodComparisonFilter_surjective_of_le le_top
    (ρ.periodComparisonFilter_surjective_top_iff.mpr h)

section Pullback

variable {G' : Type*} [Monoid G'] [MulSemiringAction G' B] [SMulCommClass G' F B]
  [SMulCommClass G' E B]

/-- {lean}`l'`-invariant periods of {lean}`ρ.comp φ` equal {lean}`(l'.map φ)`-invariant periods of
{lean}`ρ`. -/
theorem periodInvariantsFilter_comp (ρ : Representation F G V) (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) (l' : Filter G') :
    periodInvariantsFilter B E (ρ.comp φ) l' = ρ.periodInvariantsFilter B E (l'.map φ) := by
  ext x; simp [periodAction_comp ρ φ hφ, eventually_map]

/-- {lean}`ρ.comp φ` is admissible along {lean}`l'` iff {lean}`ρ` is admissible along
{lean}`l'.map φ`. -/
theorem periodComparisonFilter_surjective_comp_iff (ρ : Representation F G V) (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) (l' : Filter G') :
    Function.Surjective (periodComparisonFilter B E (ρ.comp φ) l') ↔
      Function.Surjective (ρ.periodComparisonFilter B E (l'.map φ)) := by
  simp only [← LinearMap.range_eq_top, range_periodComparisonFilter,
    periodInvariantsFilter_comp ρ φ hφ]

/-- If {lean}`φ` tends from {lean}`l'` to {lean}`l` and {lean}`ρ` is admissible along {lean}`l`, so
is {lean}`ρ.comp φ` along {lean}`l'`. -/
theorem periodComparisonFilter_surjective_comp_of_tendsto (ρ : Representation F G V)
    (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) {l : Filter G} {l' : Filter G'}
    (hφl : Tendsto φ l' l) (h : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    Function.Surjective (periodComparisonFilter B E (ρ.comp φ) l') :=
  (periodComparisonFilter_surjective_comp_iff ρ φ hφ l').mpr
    (ρ.periodComparisonFilter_surjective_of_le hφl h)

/-- If {lean}`φ : G' →* G` tends from {lean}`l'` to {lean}`l`, {lean}`ρ` is {lean}`B`-admissible
along {lean}`l`, and two {lean}`B`-linear maps {lean}`β'` and {lean}`β` out of $`B \otimes_{F} V`
agree with the same map {lean}`T` on the {lean}`l'`-invariant periods of {lean}`ρ.comp φ` and the
{lean}`l`-invariant periods of {lean}`ρ` respectively, then $`\beta' = \beta`. -/
theorem eq_of_periodComparisonFilter_surjective_of_tendsto {W : Type*} [AddCommMonoid W]
    [Module B W] (ρ : Representation F G V) (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) {l : Filter G} {l' : Filter G'}
    (hφl : Tendsto φ l' l) (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    {T : B ⊗[F] V → W} {β' β : B ⊗[F] V →ₗ[B] W}
    (hβ' : ∀ x ∈ periodInvariantsFilter B E (ρ.comp φ) l', β' x = T x)
    (hβ : ∀ x ∈ ρ.periodInvariantsFilter B E l, β x = T x) : β' = β := by
  refine LinearMap.ext_on ((ρ.periodComparisonFilter_surjective_iff_span_eq_top l).mp hsurj)
    fun x hx ↦ ?_
  have hx' : x ∈ periodInvariantsFilter B E (ρ.comp φ) l' := by
    rw [periodInvariantsFilter_comp ρ φ hφ l']
    exact ρ.periodInvariantsFilter_antitone hφl hx
  rw [hβ' x hx', hβ x hx]

end Pullback

end Representation
