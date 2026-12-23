/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.Depth.Basic
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.CohenMacaulay.Normal
import scripts.DocRoles

set_option doc.verso true

/-!
# Depth of the local rings of a scheme on an affine chart

Let $`f : \operatorname{Spec} R \longrightarrow X` be an open immersion. It identifies the local
ring $`\mathcal{O}_{X,f(\mathfrak{p})}` with the stalk of $`\operatorname{Spec} R` at
$`\mathfrak{p}`, which is the localization $`R_{\mathfrak{p}}`. So depth conditions on the local
rings of $`X` at points of the chart are depth conditions on localizations of $`R`.

On a normal locally Noetherian scheme, every point of coheight at least two has local ring of
depth at least two ({forward}`TauCeti.AlgebraicGeometry.IsNormalScheme.two_le_depth_stalk`).

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.depth_stalk_eq_depth_localization`: for an open immersion
  $`f : \operatorname{Spec} R \longrightarrow X`,
  $`\operatorname{depth}(\mathcal{O}_{X,f(\mathfrak{p})}) = \operatorname{depth}(R_{\mathfrak{p}})`.
* {forward}`TauCeti.AlgebraicGeometry.IsNormalScheme.two_le_depth_stalk`: on a normal locally
  Noetherian scheme, $`\operatorname{depth}(\mathcal{O}_{X,x}) \ge 2` whenever
  $`\operatorname{coheight}(x) \ge 2`.
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Let {lean}`f : Spec R ⟶ X` be an open immersion. The local ring of {lean}`X` at the image of a
prime $`\mathfrak{p}` of {lean}`R` has the same depth as $`R_{\mathfrak{p}}`. -/
theorem depth_stalk_eq_depth_localization {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : Spec R ⟶ X) [IsOpenImmersion f] (p : PrimeSpectrum R) :
    depth (ModuleCat.of (X.presheaf.stalk (f p)) (X.presheaf.stalk (f p))) =
      depth (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) :=
  have := (IsOpenImmersion.iff_isIso_stalkMap (f := f)).mp inferInstance |>.2 p
  (asIso (f.stalkMap p) ≪≫ Spec.stalkIso R p).commRingCatIsoToRingEquiv.symm.depth_self_eq.symm

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- On a normal locally Noetherian scheme, the local ring at any point of coheight at least two
has depth at least two (Serre's condition $`(S_2)` for normal schemes). -/
theorem IsNormalScheme.two_le_depth_stalk {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormalScheme X] (x : X) (hx : 2 ≤ Order.coheight x) :
    2 ≤ depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) := by
  have hdim : 2 ≤ ringKrullDim (X.presheaf.stalk x) := by
    rw [ringKrullDim_stalk_eq_coheight]
    exact WithBot.coe_le_coe.mpr hx
  exact two_le_depth_of_isIntegrallyClosed hdim

end TauCeti.AlgebraicGeometry
