/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.SmoothComparison
public import Mathlib.RingTheory.Noetherian.Defs

import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Rueckert
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.StalkPullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphic stalks are Noetherian

The ring $`\mathcal{O}_{X, x}` of germs of holomorphic functions at a point of a finite-dimensional
complex manifold without boundary is Noetherian. In a chart this is the ring of convergent power
series in $`n` variables, and the proof is the classical induction on $`n` through Weierstrass
preparation and division.

In dimension zero the stalk is $`\mathbb{C}`. For the inductive step from {forward_lean}`Fin n → ℂ`
to {forward_lean}`(Fin n → ℂ) × ℂ` at $`(0, 0)`, vertical polynomial evaluation satisfies the
Rückert hypotheses with respect to distinguished polynomials
({name}`TauCeti.holomorphicStructureSheaf.isRueckert_evalVertical`), and Rückert's Noetherian
descent ({name}`RingHom.IsRueckert.isNoetherianRing`) passes Noetherianity from
$`\mathcal{O}_{\operatorname{Fin}(n) \to \mathbb{C}, 0}` to
$`\mathcal{O}_{(\operatorname{Fin}(n) \to \mathbb{C}) \times \mathbb{C}, (0, 0)}`.

Dimension induction and chart pullback ({name}`TauCeti.holomorphicStructureSheaf.stalk_induction`)
then extend the result to every finite-dimensional complex manifold without boundary. Through the
comparison of holomorphic and complex-smooth germs, the same holds for the stalks of Mathlib's
complex-smooth structure sheaf.

## Main declarations

* {forward}`TauCeti.holomorphicStructureSheaf.stalkIsNoetherianRing`: holomorphic stalks are
  Noetherian.
* {forward}`TauCeti.holomorphicStructureSheaf.smoothStalkIsNoetherianRing`: so are the stalks of the
  complex-smooth structure sheaf.

## References

* L. Hörmander, _An Introduction to Complex Analysis in Several Variables_, Chapter VI.
* R. C. Gunning, H. Rossi, _Analytic Functions of Several Complex Variables_, Ch. II, §B.
* H. Grauert, R. Remmert, _Coherent Analytic Sheaves_, Ch. 2.
* S. Bosch, U. Güntzer and R. Remmert, _Non-Archimedean Analysis_, §5.2.5.
-/

public noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]

/-- The stalk of holomorphic functions at any point of a finite-dimensional complex manifold
without boundary is a Noetherian ring. -/
instance stalkIsNoetherianRing (x : X) :
    IsNoetherianRing ((holomorphicStructureSheaf I X).presheaf.stalk x) :=
  stalk_induction (fun R _ ↦ IsNoetherianRing R)
    (fun e _ ↦ isNoetherianRing_of_ringEquiv _ e) inferInstance
    (fun n hV ↦ have := hV; (isRueckert_evalVertical (0 : Fin n → ℂ) 0).isNoetherianRing) x

/-- A stalk of Mathlib's complex-smooth structure sheaf on a finite-dimensional complex manifold
without boundary is a Noetherian ring, via its comparison with holomorphic germs. -/
instance smoothStalkIsNoetherianRing (x : X) :
    IsNoetherianRing ((smoothSheafCommRing I 𝓘(ℂ) X ℂ).presheaf.stalk x) :=
  isNoetherianRing_of_ringEquiv _ (smoothStalkIso I X x).commRingCatIsoToRingEquiv

end TauCeti.holomorphicStructureSheaf
