/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Support
public import TauCeti.AlgebraicGeometry.Modules.Unit
public import TauCeti.Examples.Algebra.Homology.LocalCohomology.DegreeZero

set_option doc.verso true

/-!
# Example: geometric and native $`H^0` differ on a non-Noetherian ring

Let $`k` be a nonzero commutative ring, $`A = k[x_0, x_1, \ldots] / (x_j^{j + 2})` and
$`I = (x_0, x_1, \ldots)` ({name}`TauCeti.LocalCohomologyDegreeZeroExample.TruncatedRing`,
{name (full := TauCeti.LocalCohomologyDegreeZeroExample.ideal)}`ideal`). Every $`x_j` is nilpotent,
so $`V(I) = \operatorname{Spec} A`, and the geometric degree-zero cohomology with supports in
$`V(I)` is
$`H^0_{V(I)}(\operatorname{Spec} A, \mathcal{O}) = \Gamma(\operatorname{Spec} A, \mathcal{O}) = A \ne 0`
({name (full := AlgebraicGeometry.Scheme.Modules.cohomologyWithSupportZeroLinearEquivOfEqUniv)}`Scheme.Modules.cohomologyWithSupportZeroLinearEquivOfEqUniv`).
The native local cohomology $`H^0_I(A)`, the $`I`-power torsion of $`A`, vanishes
({name}`TauCeti.LocalCohomologyDegreeZeroExample.isZero_localCohomology_zero`), and $`A` is not
Noetherian ({name}`TauCeti.LocalCohomologyDegreeZeroExample.not_isNoetherianRing`), so the geometric
and native degree-zero groups cannot be identified without a hypothesis such as Noetherianity.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti.LocalCohomologyDegreeZeroExample

namespace TauCeti.AlgebraicGeometry.SupportWholeSpectrumExample

universe u

variable (k : Type u) [CommRing k]

/-- The zero locus $`V(I) = \operatorname{Spec} A` of $`I = (x_0, x_1, \ldots)` in
$`\operatorname{Spec} A`, as a closed subset. -/
noncomputable abbrev zeroLocusIdeal : Closeds (Spec (.of (TruncatedRing k))) :=
  ⟨PrimeSpectrum.zeroLocus (ideal k : Set (TruncatedRing k)), PrimeSpectrum.isClosed_zeroLocus _⟩

/-- *Geometric $`H^0_{V(I)}(\operatorname{Spec} A, \mathcal{O}) = A`.* Since $`V(I)` is all of
$`\operatorname{Spec} A`, the degree-zero cohomology of the structure sheaf with supports in $`V(I)`
is the ring $`A` of global functions. -/
noncomputable def cohomologyWithSupportZeroAddEquiv :
    (Scheme.Modules.unit (Spec (.of (TruncatedRing k)))).cohomologyWithSupport
      (zeroLocusIdeal k) ⊤ 0 ≃+ TruncatedRing k :=
  ((Scheme.Modules.unit _).cohomologyWithSupportZeroLinearEquivOfEqUniv _
    (zeroLocus_ideal (k := k))).toAddEquiv.trans
    (Scheme.ΓSpecIso (.of (TruncatedRing k))).commRingCatIsoToRingEquiv.toAddEquiv

@[simp]
lemma cohomologyWithSupportZeroAddEquiv_apply
    (x : (Scheme.Modules.unit (Spec (.of (TruncatedRing k)))).cohomologyWithSupport
      (zeroLocusIdeal k) ⊤ 0) :
    cohomologyWithSupportZeroAddEquiv k x =
      (Scheme.ΓSpecIso (.of (TruncatedRing k))).commRingCatIsoToRingEquiv
        ((Scheme.Modules.unit _).cohomologyWithSupportZeroLinearEquivOfEqUniv _
          (zeroLocus_ideal (k := k)) x) :=
  (rfl)

/-- *Geometric $`H^0_{V(I)}(\operatorname{Spec} A, \mathcal{O}) \ne 0`* for a nonzero ring
{lean}`k`, whereas the native $`H^0_I(A)` vanishes ({name}`isZero_localCohomology_zero`). -/
theorem nontrivial_cohomologyWithSupport_zero [Nontrivial k] :
    Nontrivial ((Scheme.Modules.unit (Spec (.of (TruncatedRing k)))).cohomologyWithSupport
      (zeroLocusIdeal k) ⊤ 0) := by
  have : Nontrivial (TruncatedRing k) :=
    Ideal.Quotient.nontrivial_iff.2 fun h ↦ one_notMem_relations (k := k) (h ▸ Submodule.mem_top)
  exact (cohomologyWithSupportZeroAddEquiv k).toEquiv.nontrivial

end TauCeti.AlgebraicGeometry.SupportWholeSpectrumExample
