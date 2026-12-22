/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Completion.Homeomorph
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Homeomorph
import TauCeti.Topology.Homeomorph.SetCongr
import scripts.DocRoles

set_option doc.verso true

/-!
# The adic spectrum of $`A\langle T/s\rangle` is the rational subset

For a rational subset $`R(T/s)` of $`\operatorname{Spa}(A, A^+)`, pullback along the structure map
$`\rho : A \to A\langle T/s\rangle` is a homeomorphism

```
Spa (A⟨T/s⟩, A_U⁺) ≃ₜ R(T/s).
```

Here $`A_U^+` is the plus ring
{name (full := TauCeti.Huber.PairOfDefinition.completedPlusSubring)}`completedPlusSubring` puts on
$`A\langle T/s\rangle`: the closure of the image of $`C`, the integral closure of $`A^+[T/s]` in
$`A(T/s)`. It agrees with the plus ring Proposition 7.48 puts on a completion, which is what
{name (full := TauCeti.ValuationSpectrum.completedPlusSubring_eq_completionPlus)}`completedPlusSubring_eq_completionPlus`
records.

{module}`TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Homeomorph` treats the _uncompleted_
topological localization $`A(T/s)`; this file supplies the completed coordinate ring, and with it
the first assertion of Proposition 8.2 (2).

No completeness, Tate or Noetherian hypothesis is needed, and $`A^+` is an arbitrary subring subject
only to the hypothesis $`A_0 \le A^+` that
{name (full := TauCeti.ValuationSpectrum.spaLocalizationHomeomorph)}`spaLocalizationHomeomorph`
already carries.

## Main definitions

* {forward}`TauCeti.ValuationSpectrum.spaCompletedLocalizationHomeomorph`: the homeomorphism
  between $`\operatorname{Spa}(A\langle T/s\rangle, A_U^+)` and $`R(T/s)`.

## Main results

* {forward}`TauCeti.ValuationSpectrum.spaCompletedLocalizationHomeomorph_apply` and
  {forward}`TauCeti.ValuationSpectrum.coe_spaCompletedLocalizationHomeomorph`: the homeomorphism is
  the canonical map
  {name (full := TauCeti.ValuationSpectrum.spaLocToRationalSubset)}`spaLocToRationalSubset`, so it
  is that map which is a homeomorphism.
* {forward}`TauCeti.ValuationSpectrum.val_comp_spaCompletedLocalizationHomeomorph`: composing the
  homeomorphism with the inclusion of $`R(T/s)` into $`\operatorname{Spa}(A, A^+)` is
  {name (full := TauCeti.ValuationSpectrum.spaComapLoc)}`spaComapLoc`.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Proposition 8.2 (2), first
  assertion, and Proposition 7.48.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Localization UniformSpace

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- *The adic spectrum of $`A\langle T/s\rangle` is the rational subset $`R(T/s)`* — Wedhorn
Proposition 8.2 (2), first assertion. Pullback along the structure map $`A \to A\langle T/s\rangle`
is a homeomorphism onto $`R(T/s)`. -/
noncomputable def spaCompletedLocalizationHomeomorph (P : PairOfDefinition A) (Aplus : Subring A)
    (hP : P.ringOfDefinition ≤ Aplus) (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    spa (completedPlusSubring P Aplus T s S hden) ≃ₜ
      (Subtype.val ⁻¹' rationalSubset Aplus T s : Set (spa Aplus)) :=
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_locUniformSpace P T s S hden
  -- `ρ` factors as `A → A(T/s) → A⟨T/s⟩`: the second map is a homeomorphism on adic spectra by
  -- Proposition 7.48, the first is `spaLocalizationHomeomorph`. The two `setCongr` steps only
  -- rename the plus ring and move the middle adic spectrum between the topology
  -- `locUniformSpace` induces and `locTopology`. Both are equations of subsets of the valuation
  -- spectrum, which the ring structure alone topologizes, so neither moves a point.
  (Homeomorph.setCongr (by rw [completedPlusSubring_eq_completionPlus])).trans <|
    (spaCompletionHomeomorph (integralClosure ↥(Algebra.adjoin Aplus
        (Set.range fun t : T ↦ (divBy (t : A) s : S))) S).toSubring).trans <|
      (Homeomorph.setCongr (by rw [locUniformSpace_toTopologicalSpace])).trans
        (spaLocalizationHomeomorph P Aplus hP T s S hden)

/-- The homeomorphism is the canonical map {name}`spaLocToRationalSubset`: pullback along the
structure map $`\rho : A \to A\langle T/s\rangle`. This is what makes
{name}`spaCompletedLocalizationHomeomorph` a statement about $`A\langle T/s\rangle` itself rather
than about some homeomorphic replacement of it. -/
@[simp]
theorem spaCompletedLocalizationHomeomorph_apply (P : PairOfDefinition A) (Aplus : Subring A)
    (hP : P.ringOfDefinition ≤ Aplus) (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ v : spa (completedPlusSubring P Aplus T s S hden),
      spaCompletedLocalizationHomeomorph P Aplus hP T s S hden v =
        spaLocToRationalSubset P Aplus T s S hden v := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_locUniformSpace P T s S hden
  -- the structure map is the localisation map followed by the completion map, so pulling back
  -- along it is pulling back along the two in turn
  have hrho : toCompletionLoc P T s S hden = Completion.coeRingHom.comp (algebraMap A S) :=
    RingHom.ext (toCompletionLoc_apply P T s S hden)
  refine fun v ↦ Subtype.ext <| Subtype.ext ?_
  simp [spaCompletedLocalizationHomeomorph, hrho]

/-- The homeomorphism, as a function, is pullback along the structure map
$`\rho : A \to A\langle T/s\rangle`. This is the functional companion of the pointwise
{name}`spaCompletedLocalizationHomeomorph_apply`, in the form that rewrites under
{name}`Set.preimage` and {name}`Set.image`. -/
@[simp]
theorem coe_spaCompletedLocalizationHomeomorph (P : PairOfDefinition A) (Aplus : Subring A)
    (hP : P.ringOfDefinition ≤ Aplus) (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ⇑(spaCompletedLocalizationHomeomorph P Aplus hP T s S hden) =
      spaLocToRationalSubset P Aplus T s S hden :=
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  funext (spaCompletedLocalizationHomeomorph_apply P Aplus hP T s S hden)

/-- The homeomorphism, followed by the inclusion of $`R(T/s)` into $`\operatorname{Spa}(A, A^+)`, is
pullback along the structure map $`\rho : A \to A\langle T/s\rangle`. This is the form that turns a
statement about the homeomorphism into one about {name}`spaComapLoc`, where the plus ring is visible
and the map factors through the uncompleted localization. -/
theorem val_comp_spaCompletedLocalizationHomeomorph (P : PairOfDefinition A) (Aplus : Subring A)
    (hP : P.ringOfDefinition ≤ Aplus) (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Subtype.val ∘ ⇑(spaCompletedLocalizationHomeomorph P Aplus hP T s S hden) =
      spaComapLoc P Aplus T s S hden := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  funext v
  rw [Function.comp_apply, coe_spaCompletedLocalizationHomeomorph, spaLocToRationalSubset_val]

/-- The inverse of the homeomorphism, followed by {name}`spaComapLoc`, is the inclusion of $`R(T/s)`
into $`\operatorname{Spa}(A, A^+)`: the point of $`\operatorname{Spa}(A\langle T/s\rangle, A_U^+)`
lying over {lean}`x` pulls back to {lean}`x`.
-/
@[simp]
theorem spaComapLoc_spaCompletedLocalizationHomeomorph_symm (P : PairOfDefinition A)
    (Aplus : Subring A) (hP : P.ringOfDefinition ≤ Aplus) (T : Finset A) (s : A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ x : (Subtype.val ⁻¹' rationalSubset Aplus T s : Set (spa Aplus)),
      spaComapLoc P Aplus T s S hden
        ((spaCompletedLocalizationHomeomorph P Aplus hP T s S hden).symm x) = x.val := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro x
  rw [← val_comp_spaCompletedLocalizationHomeomorph P Aplus hP T s S hden, Function.comp_apply,
    Homeomorph.apply_symm_apply]

end TauCeti.ValuationSpectrum

end
