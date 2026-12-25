/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Basic
public import TauCeti.Topology.Homotopy.AmbientIsotopyConj
public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import TauCeti.Topology.Homotopy.Isotopy.Radial

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Geometry.Manifold.Instances.Torus
import TauCeti.Topology.Homotopy.Isotopy.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Isotopies of the boundary torus extend over the solid torus

A homeomorphism of the boundary torus $`S^1 \times S^1` of the solid torus $`V = D^2 \times S^1`
which is the final homeomorphism of an ambient isotopy extends to a homeomorphism of $`V`: the
isotopy is run along the radial coordinate of the disc factor, in the collar
$`1 / 2 \le \|w\| \le 1`, and the extension is the identity on the core solid torus
$`\|w\| \le 1 / 2` ({forward}`TauCeti.AmbientIsotopy.solidTorusHomeomorph`). This is the case
$`D \times Z = D^2 \times S^1` of {name}`TauCeti.AmbientIsotopy.closedBallProdHomeomorph`, read
through the identification {lean}`Circle ≃ₜ Metric.sphere (0 : ℂ) 1`.

Consequently the torus homeomorphisms extending over $`V` are closed under composition with
homeomorphisms isotopic to the identity
({forward}`TauCeti.SolidTorus.exists_homeomorph_boundaryInclusion_comp_final`). This is the isotopy
step of the classical proof that a Dehn filling depends only on its slope (Rolfsen, _Knots and
Links_, Section 9F): two fillings of a knot exterior whose gluings $`g`, $`g'` differ by a torus
homeomorphism $`g'^{-1} \circ g` extending over the filling solid torus are homeomorphic, by the
identity on the exterior and that extension on the solid torus, so a gluing may be replaced by any
gluing isotopic to it. Here the isotopy is absorbed into a collar inside the filling solid torus, so
no collar of the exterior is needed.

Since the torus is a compact connected surface, an isotopy of a homeomorphism of $`S^1 \times S^1`
in the general sense of {name}`TauCeti.Isotopic`, through embeddings, is an ambient isotopy
({name}`TauCeti.isotopic_iff_ambientIsotopic`). So whenever two homeomorphisms $`g`, $`k` of the
boundary torus are isotopic, $`g^{-1} \circ k` extends over the solid torus
({forward}`TauCeti.SolidTorus.exists_homeomorph_boundaryInclusion_symm_apply_of_isotopic`).

## Main definitions

* {forward}`TauCeti.AmbientIsotopy.solidTorusHomeomorph`: the homeomorphism of the solid torus
  extending the final homeomorphism of an ambient isotopy of its boundary torus.

## Main results

* {forward}`TauCeti.AmbientIsotopy.solidTorusHomeomorph_boundaryInclusion`: on the boundary torus it
  is the final homeomorphism of the isotopy.
* {forward}`TauCeti.AmbientIsotopy.solidTorusHomeomorph_of_norm_le`: it is the identity on the core
  $`\|w\| \le 1 / 2`.
* {forward}`TauCeti.SolidTorus.exists_homeomorph_boundaryInclusion_comp_final`: if a homeomorphism
  $`h` of the boundary torus extends over the solid torus, so does $`h \circ \Phi_1` for every
  ambient isotopy $`\Phi` of the torus.
* {forward}`TauCeti.SolidTorus.exists_homeomorph_boundaryInclusion_symm_apply_of_isotopic`: if two
  homeomorphisms $`g`, $`k` of the boundary torus are isotopic, then $`g^{-1} \circ k` extends over
  the solid torus.

## References

* D. Rolfsen, _Knots and Links_, Publish or Perish (1976), Section 9F (the result of a Dehn
  filling depends only on the isotopy class of the gluing).
-/

public section

noncomputable section

namespace TauCeti

open Metric Set

namespace AmbientIsotopy

variable (Φ : AmbientIsotopy (Circle × Circle))

/-- The *extension of an ambient isotopy of the boundary torus over the solid torus*
$`V = D^2 \times S^1`: the isotopy {lean}`Φ` of $`S^1 \times S^1` is run along the radial coordinate
$`\|w\| \in [1 / 2, 1]` of the disc factor. It is the identity on the core $`\|w\| \le 1 / 2`
({forward}`solidTorusHomeomorph_of_norm_le`) and the final homeomorphism of {lean}`Φ` on the
boundary torus ({forward}`solidTorusHomeomorph_boundaryInclusion`). -/
def solidTorusHomeomorph : SolidTorus ≃ₜ SolidTorus :=
  (Φ.transport
    (Circle.homeomorphSphere.prodCongr (Homeomorph.refl Circle))).closedBallProdHomeomorph

/-- The boundary inclusion of the solid torus, read through {lean}`Circle ≃ₜ sphere (0 : ℂ) 1`, is
the inclusion of the unit sphere into the closed unit ball. -/
private theorem boundaryInclusion_eq (q : Circle × Circle) :
    SolidTorus.boundaryInclusion q =
      (inclusion sphere_subset_closedBall
          ((Circle.homeomorphSphere.prodCongr (Homeomorph.refl Circle)) q).1,
        ((Circle.homeomorphSphere.prodCongr (Homeomorph.refl Circle)) q).2) :=
  Prod.ext (Subtype.ext (by simp [Circle.coe_homeomorphSphere_apply])) (by simp)

/-- On the boundary torus the extension of {lean}`Φ` is the final homeomorphism of {lean}`Φ`. -/
@[simp]
theorem solidTorusHomeomorph_boundaryInclusion (q : Circle × Circle) :
    Φ.solidTorusHomeomorph (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion (Φ.final q) := by
  rw [boundaryInclusion_eq, boundaryInclusion_eq, solidTorusHomeomorph,
    closedBallProdHomeomorph_inclusion, final_transport, Homeomorph.symm_apply_apply]

/-- The extension of {lean}`Φ` over the solid torus is the identity on the core $`\|w\| \le 1 / 2`.
-/
theorem solidTorusHomeomorph_of_norm_le {p : SolidTorus} (hp : ‖(p.1 : ℂ)‖ ≤ 1 / 2) :
    Φ.solidTorusHomeomorph p = p :=
  closedBallProdHomeomorph_of_norm_le _ hp

end AmbientIsotopy

/-- *Isotopies are absorbed by the solid torus.* If a homeomorphism {lean}`h` of the boundary torus
extends to a homeomorphism {lean}`ψ` of the solid torus, then so does $`h \circ \Phi_1` for every
ambient isotopy {lean}`Φ` of the torus: so whether a torus homeomorphism extends over the solid
torus only depends on it up to isotopy. -/
theorem SolidTorus.exists_homeomorph_boundaryInclusion_comp_final
    {h : Circle × Circle → Circle × Circle} (ψ : SolidTorus ≃ₜ SolidTorus)
    (hψ : ∀ q, ψ (SolidTorus.boundaryInclusion q) = SolidTorus.boundaryInclusion (h q))
    (Φ : AmbientIsotopy (Circle × Circle)) :
    ∃ ψ' : SolidTorus ≃ₜ SolidTorus,
      ∀ q, ψ' (SolidTorus.boundaryInclusion q) = SolidTorus.boundaryInclusion (h (Φ.final q)) :=
  ⟨Φ.solidTorusHomeomorph.trans ψ, fun q => by
    rw [Homeomorph.trans_apply, AmbientIsotopy.solidTorusHomeomorph_boundaryInclusion, hψ]⟩

/-- *Isotopic torus homeomorphisms differ by a map extending over the solid torus.* If two
homeomorphisms {lean}`g`, {lean}`k` of the boundary torus $`S^1 \times S^1` are isotopic, then
$`g^{-1} \circ k` is the restriction of a homeomorphism of the solid torus $`D^2 \times S^1`. -/
theorem SolidTorus.exists_homeomorph_boundaryInclusion_symm_apply_of_isotopic
    {g k : Circle × Circle ≃ₜ Circle × Circle}
    (hgk : Isotopic g.toContinuousMap k.toContinuousMap) :
    ∃ ψ : SolidTorus ≃ₜ SolidTorus,
      ∀ q, ψ (SolidTorus.boundaryInclusion q) = SolidTorus.boundaryInclusion (g.symm (k q)) := by
  let := torusChartedSpace
  -- The torus is a compact connected manifold, so the isotopy is ambient: `k = Φ₁ ∘ g`.
  obtain ⟨Φ, hΦ⟩ := ambientIsotopic_def.1
    ((isotopic_iff_ambientIsotopic (E := EuclideanSpace ℝ (Fin 2)) g k.toContinuousMap).1 hgk)
  -- Then `g⁻¹ ∘ k = g⁻¹ ∘ Φ₁ ∘ g` is the final homeomorphism of `Φ` read through `g`.
  refine ⟨(Φ.transport g.symm).solidTorusHomeomorph, fun q ↦ ?_⟩
  rw [AmbientIsotopy.solidTorusHomeomorph_boundaryInclusion, AmbientIsotopy.final_transport,
    Homeomorph.symm_symm]
  simpa using congrArg (SolidTorus.boundaryInclusion ∘ g.symm) (DFunLike.congr_fun hΦ q)

end TauCeti
