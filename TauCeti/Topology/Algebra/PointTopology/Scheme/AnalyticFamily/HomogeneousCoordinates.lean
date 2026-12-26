/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily
import scripts.DocRoles

set_option doc.verso true

/-!
# Quotients of homogeneous coordinates along an analytic family

Let $`M` be a line bundle on a scheme $`X` with global sections $`s_i`, and let $`\varphi` be a
family of points of $`X` with values in a nontrivially normed field, analytic at a parameter $`w`.
Homogeneous coordinates of the points $`\varphi z` are only defined up to a factor at each $`z`, so
they need not depend analytically on $`z`; but their quotients do: where $`s_i` does not vanish at
$`\varphi w`, the quotient of the coordinates of indices $`j` and $`i` is the value along $`\varphi`
of the function $`s_j / s_i` on the locus where $`s_i` does not vanish.

## Main results

* {forward}`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.analyticAt_div_of_isHomogeneousCoordinates`:
  quotients of homogeneous coordinates along an analytic family of points are analytic.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace TauCeti.SchemePointTopology.IsAnalyticFamilyAt

variable {k 𝕜 : Type u} [CommRing k] [NontriviallyNormedField 𝕜] [Algebra k 𝕜]
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {φ : P → Points (R := 𝕜) f} {w : P} {M : X.Modules} {ι : Type*} {s : ι → Γ(M, ⊤)}

/-- *Quotients of homogeneous coordinates along an analytic family are analytic.* Let {lean}`φ` be a
family of points of {lean}`X` analytic at {lean}`w`, let {lean}`M` be a line bundle on {lean}`X`
with global sections {lean}`s i`, and let $`v(z)` be a vector of homogeneous coordinates of
$`\varphi z` for every $`z`. If {lean}`v w i ≠ 0`, then $`z \mapsto v z j / v z i` is analytic at
{lean}`w` for every {lean}`j`. -/
theorem analyticAt_div_of_isHomogeneousCoordinates
    [AlgebraicGeometry.SheafOfModules.isInvertible X M] (hφ : IsAnalyticFamilyAt φ w)
    {v : P → ι → 𝕜}
    (hv : ∀ z, (φ z).val.IsHomogeneousCoordinates M s fun i ↦
      (Scheme.ΓSpecIso (.of 𝕜)).inv (v z i))
    {i : ι} (hi : v w i ≠ 0) (j : ι) : AnalyticAt 𝕜 (fun z ↦ v z j / v z i) w := by
  -- on the locus where `s i` does not vanish, `s j` is a multiple `r • s i`
  obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
    (s := M.presheaf.map (homOfLE (le_top : M.nonvanishingLocus (s i) ≤ ⊤)).op (s i))
    (by simp) (M.presheaf.map (homOfLE le_top).op (s j))
  have hw : (φ w).val (closedPoint 𝕜) ∈ M.nonvanishingLocus (s i) :=
    closed_point_mem_iff.2 (((hv w).preimage_nonvanishingLocus_eq_top_iff i).2 hi)
  refine (isAnalyticFamilyAt_iff.1 hφ _ hw r).congr ?_
  filter_upwards [hφ.eventually_mem hw] with z hz
  have hz' := Scheme.preimage_eq_top_of_closedPoint_mem _ hz
  have h := congrArg (Scheme.ΓSpecIso (.of 𝕜)).hom ((hv z).apply_eq_appLE_mul hz'.ge hr.symm)
  rw [eq_div_iff (((hv z).preimage_nonvanishingLocus_eq_top_iff i).1 hz'),
    Scheme.Hom.sectionValue_of_preimage_eq_top _ hz']
  simpa using h.symm

end TauCeti.SchemePointTopology.IsAnalyticFamilyAt
