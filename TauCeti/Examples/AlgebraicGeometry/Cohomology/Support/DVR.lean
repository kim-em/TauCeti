/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Support.BasicOpen
public import TauCeti.AlgebraicGeometry.Cohomology.Support.Integral
public import TauCeti.AlgebraicGeometry.Cohomology.Support.LocalCohomology
public import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
public import TauCeti.RingTheory.Spectrum.Prime.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Example: local cohomology of a discrete valuation ring

Let $`R` be a discrete valuation ring with fraction field $`K`, uniformizer $`\varpi` and maximal
ideal $`\mathfrak{m} = (\varpi)`. On $`\operatorname{Spec} R` the closed point $`V(\mathfrak{m})` is
the complement $`V(\varpi)` of the basic open $`D(\varpi)`, which is the generic point. Then
$`H^0_{\mathfrak{m}}(\operatorname{Spec} R, \mathcal{O}) = 0`, since $`\operatorname{Spec} R` is
integral and the closed point is not everything, and
$`H^1_{\mathfrak{m}}(\operatorname{Spec} R, \mathcal{O}) \cong K / R`: $`\operatorname{Spec} R` is
affine, so the long exact sequence of supports identifies $`H^1_{V(\varpi)}` with the cokernel of
$`R \to R_{\varpi}`, and $`R_{\varpi} = K`. Since $`R` is Noetherian, the comparison of geometric
and native local cohomology ({name}`TauCeti.AlgebraicGeometry.cohomologyWithSupportTildeAddEquiv`)
carries this to Mathlib's native local cohomology module: $`H^1_{\mathfrak{m}}(R) \cong K / R`,
where $`H^1_{\mathfrak{m}}(R)` is the object of {name}`localCohomology` $`\mathfrak{m}` $`1` at
$`R`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.SupportDVRExample.mem_compl_basicOpen_uniformizer_iff`:
  $`V(\varpi)` is the closed point.
* {forward}`TauCeti.AlgebraicGeometry.SupportDVRExample.subsingleton_cohomologyWithSupport_zero`:
  $`H^0_{\mathfrak{m}}(\operatorname{Spec} R, \mathcal{O}) = 0`.
* {forward}`TauCeti.AlgebraicGeometry.SupportDVRExample.cohomologyWithSupportOneAddEquiv`:
  $`H^1_{\mathfrak{m}}(\operatorname{Spec} R, \mathcal{O}) \cong K / R`.
* {forward}`TauCeti.AlgebraicGeometry.SupportDVRExample.localCohomologyOneAddEquiv`: the native
  $`H^1_{\mathfrak{m}}(R) \cong K / R`.
-/

public section

open AlgebraicGeometry IsLocalRing

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.SupportDVRExample

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}

variable (ϖ) in
/-- The uniformizer {lean}`ϖ`, as a global function on $`\operatorname{Spec} R`. -/
abbrev uniformizer : Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).inv ϖ

/-- The complement $`V(\varpi)` of the basic open $`D(\varpi)` of $`\operatorname{Spec} R` is the
closed point $`V(\mathfrak{m})`. -/
theorem mem_compl_basicOpen_uniformizer_iff (hϖ : Irreducible ϖ) (x : PrimeSpectrum R) :
    x ∈ ((Spec (.of R)).basicOpen (uniformizer ϖ)).compl ↔ x = closedPoint R := by
  -- Mathlib has no membership lemma for `Opens.compl`: `U.compl` is the closed set `⟨Uᶜ, _⟩`, so
  -- membership in it is `x ∉ U` by definition.
  change x ∉ (Spec (.of R)).basicOpen (uniformizer ϖ) ↔ _
  rw [basicOpen_eq_of_affine]
  refine (PrimeSpectrum.mem_basicOpen ϖ x).not.trans ?_
  rw [not_not, ← Ideal.span_singleton_le_iff_mem,
    ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]
  exact x.maximalIdeal_le_asIdeal_iff

/-- The complement $`V(\varpi)` of the basic open $`D(\varpi)` of $`\operatorname{Spec} R` is the
zero locus $`V(\mathfrak{m})` of the maximal ideal. -/
theorem coe_compl_basicOpen_uniformizer (hϖ : Irreducible ϖ) :
    (((Spec (.of R)).basicOpen (uniformizer ϖ)).compl : Set (Spec (.of R))) =
      PrimeSpectrum.zeroLocus (maximalIdeal R : Set R) :=
  Set.ext fun (x : PrimeSpectrum R) ↦ ((mem_compl_basicOpen_uniformizer_iff hϖ x).trans
    (x.maximalIdeal_le_asIdeal_iff).symm).trans (PrimeSpectrum.mem_zeroLocus x _).symm

/-- *$`H^0_{\mathfrak{m}}(\operatorname{Spec} R, \mathcal{O}) = 0`* for a discrete valuation ring
{lean}`R`: the generic point is not the closed point $`V(\varpi)`, and $`\operatorname{Spec} R` is
integral. -/
theorem subsingleton_cohomologyWithSupport_zero (hϖ : Irreducible ϖ) :
    Subsingleton ((Scheme.Modules.unit (Spec (.of R))).cohomologyWithSupport
      ((Spec (.of R)).basicOpen (uniformizer ϖ)).compl ⊤ 0) := by
  refine Scheme.Modules.subsingleton_cohomologyWithSupport_zero_unit _ fun h ↦ ?_
  -- The generic point `(0)` is not the closed point, since `ϖ ≠ 0` lies in `𝔪`.
  have := (mem_compl_basicOpen_uniformizer_iff hϖ ⟨⊥, Ideal.isPrime_bot⟩).1
    ((Set.eq_univ_iff_forall.1 h) _)
  rw [PrimeSpectrum.ext_iff] at this
  have h𝔪 : ϖ ∈ (closedPoint R).asIdeal := (mem_maximalIdeal ϖ).2 hϖ.not_isUnit
  rw [← this] at h𝔪
  exact hϖ.ne_zero (Ideal.mem_bot.1 h𝔪)

variable (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- *$`H^1_{\mathfrak{m}}(\operatorname{Spec} R, \mathcal{O}) \cong K / R`* for a discrete valuation
ring {lean}`R` with fraction field {lean}`K`: the first cohomology of the structure sheaf with
supports in the closed point $`V(\varpi)` is the quotient of {lean}`K` by the image of {lean}`R`,
since {lean}`K` is the localization of {lean}`R` away from {lean}`ϖ`. -/
abbrev cohomologyWithSupportOneAddEquiv (hϖ : Irreducible ϖ) :
    (Scheme.Modules.unit (Spec (.of R))).cohomologyWithSupport
        ((Spec (.of R)).basicOpen (uniformizer ϖ)).compl ⊤ 1 ≃+
      K ⧸ (algebraMap R K).toAddMonoidHom.range :=
  have : IsLocalization.Away ϖ K := hϖ.isLocalizationAway_fractionRing
  Scheme.Modules.cohomologyWithSupportOneComplBasicOpenSpecUnitAddEquiv ϖ K

/-- *The native $`H^1_{\mathfrak{m}}(R) \cong K / R`* for a discrete valuation ring {lean}`R` with
fraction field {lean}`K`: Mathlib's local cohomology module the object of {name}`localCohomology`
$`\mathfrak{m}` $`1` at $`R`, a colimit of $`\operatorname{Ext}` groups, is identified with the
geometric $`H^1_{\mathfrak{m}}(\operatorname{Spec} R, \mathcal{O})` because {lean}`R` is Noetherian,
and the latter is $`K / R` ({name}`cohomologyWithSupportOneAddEquiv`). -/
def localCohomologyOneAddEquiv (hϖ : Irreducible ϖ) :
    (localCohomology (maximalIdeal R) 1).obj (ModuleCat.of R R) ≃+
      K ⧸ (algebraMap R K).toAddMonoidHom.range :=
  -- `tilde R` is the structure sheaf `𝒪_{Spec R}` by definition (`AlgebraicGeometry.tildeSelf`)
  (cohomologyWithSupportTildeAddEquiv (A := .of R) (maximalIdeal R) _
    (coe_compl_basicOpen_uniformizer hϖ) (ModuleCat.of R R) 1).symm.trans
    (cohomologyWithSupportOneAddEquiv K hϖ)

end TauCeti.AlgebraicGeometry.SupportDVRExample

end
