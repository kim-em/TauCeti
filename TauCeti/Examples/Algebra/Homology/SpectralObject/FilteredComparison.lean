/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.ConvergingComparison
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Comparison
import scripts.DocRoles

set_option doc.verso true

/-!
# Check: the comparison theorem for finitely filtered complexes

The spectral object of a finite increasing filtration $`F` of a cochain complex ($`F_a = \bot`,
$`F_b = \top`) has convergence bounds $`a, b` in every degree
({name}`CochainComplex.hasConvergenceBounds_spectralObject`). For a filtered quasi-isomorphism
$`\alpha` between two finitely filtered complexes (a quasi-isomorphism on every piece), the induced
morphism of spectral sequences is an isomorphism on every page $`r \ge 2`
({name}`CochainComplex.isIso_spectralSequenceMap_hom_f_of_quasiIso`), so the comparison theorem
deduced from the converging spectral sequences
({name}`CategoryTheory.Abelian.SpectralObject.isIso_filteredAbutmentFunctor_map_of_isIso_page`)
makes $`\alpha` an isomorphism of filtered abutments
({forward (full := TauCeti.Examples.FilteredComparison.isIso_filteredAbutmentFunctor_map_of_quasiIso)}`isIso_filteredAbutmentFunctor_map_of_quasiIso`).
On the abutments $`H^n(\bot \le \top)` and then in cohomology, this recovers the statement of Tau
Ceti's {name}`CochainComplex.isIso_homologyMap_of_isIso_spectralSequence_page` for filtered
quasi-isomorphisms
({forward (full := TauCeti.Examples.FilteredComparison.isIso_homologyMap_app_top_of_quasiIso)}`isIso_homologyMap_app_top_of_quasiIso`);
the two filtrations may have different bounds.
-/

public section

open CategoryTheory Limits ComposableArrows Abelian.SpectralObject CochainComplex

namespace TauCeti.Examples.FilteredComparison

variable {C : Type*} [Category* C] [Abelian C] {K L : CochainComplex C ℤ}

/-- A filtered quasi-isomorphism between finitely filtered complexes induces an isomorphism of
the filtered abutments of their spectral objects in every degree. -/
theorem isIso_filteredAbutmentFunctor_map_of_quasiIso (F : ℤ → Subobject K) (hF : Monotone F)
    (G : ℤ → Subobject L) (hG : Monotone G) (α : filtrationFunctor F hF ⟶ filtrationFunctor G hG)
    {a b a' b' : ℤ} (hFa : F a = ⊥) (hGa : G a' = ⊥) (hFb : F b = ⊤) (hGb : G b' = ⊤)
    (h : ∀ q : ℤ, QuasiIso (α.app q)) (n : ℤ) :
    IsIso ((filteredAbutmentFunctor n).map (spectralObjectMap α)) :=
  isIso_filteredAbutmentFunctor_map_of_isIso_page (spectralObjectMap α)
    (hasConvergenceBounds_spectralObject F hF hFa hFb n)
    (hasConvergenceBounds_spectralObject G hG hGa hGb n) 2 le_rfl
    (isIso_spectralSequenceMap_hom_f_of_quasiIso α h 2 le_rfl)

/-- *The deduced statement for filtered complexes.* A filtered quasi-isomorphism {lean}`α` between
finitely filtered complexes induces isomorphisms in cohomology $`H^n(K) \cong H^n(L)`, through the
comparison theorem for converging spectral sequences. -/
theorem isIso_homologyMap_app_top_of_quasiIso (F : ℤ → Subobject K) (hF : Monotone F)
    (G : ℤ → Subobject L) (hG : Monotone G) (α : filtrationFunctor F hF ⟶ filtrationFunctor G hG)
    {a b a' b' : ℤ} (hFa : F a = ⊥) (hGa : G a' = ⊥) (hFb : F b = ⊤) (hGb : G b' = ⊤)
    (h : ∀ q : ℤ, QuasiIso (α.app q)) (n : ℤ) :
    IsIso (HomologicalComplex.homologyMap (α.app ⊤) n) := by
  have := isIso_filteredAbutmentFunctor_map_of_quasiIso F hF G hG α hFa hGa hFb hGb h n
  refine isIso_homologyMap_app_top_of_isIso_abutment α n ?_
  rw [← filteredAbutmentFunctor_map_hom, ← FilteredObject.forget_map]
  infer_instance

end TauCeti.Examples.FilteredComparison
