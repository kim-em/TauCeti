/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Cohomology
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# The surface intersection pairing under pullback along a point blowup

The surface intersection number
$`L \cdot M = \chi(\mathcal{O}) - \chi(L^{-1}) - \chi(M^{-1}) + \chi(L^{-1} \otimes M^{-1})` is
built from the truncated Euler characteristics $`\chi = \Sigma_{i<3} (-1)^i \dim_k H^i` of line
bundles, that is the truncated Euler characteristic Scheme.Modules.eulerCharBelow over $`k` in
degrees below $`3`. These are defined on arbitrary schemes over a field; they agree with the
ordinary Euler characteristics only when the cohomology groups are finite-dimensional and vanish in
degrees $`\ge 3`, for instance on a proper scheme of dimension at most two. A morphism
$`f : X \longrightarrow Y` over a field with $`\mathcal{O}_Y \cong f_* \mathcal{O}_X` and vanishing
positive higher direct images of $`\mathcal{O}_X` preserves these truncated Euler characteristics,
so pulling back along $`f` preserves the intersection pairing: $`f^*L \cdot f^*M = L \cdot M`. No
finiteness hypothesis is needed.

The blowup $`\pi : X' \longrightarrow X` of a locally Noetherian scheme at a closed point whose
local ring is regular of dimension two is such a morphism. Hence the pullback $`\pi^*` along the
blowup of a regular surface at a closed point is an isometry from the Picard group of the surface
into that of its blowup. This is the pullback half of the description of the intersection form of a
blowup, $`\operatorname{Pic} X' = \pi^* \operatorname{Pic} X \oplus \mathbb{Z} E` with $`E^2 = -1`
and $`E` orthogonal to $`\pi^* \operatorname{Pic} X`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_pullback_of_isIso_app`: pullback
  along a morphism with trivial direct images of the structure sheaf preserves the intersection
  pairing.
* {forward}`TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_pullback_blowupToBase`: pullback
  along the blowup of a regular closed point of local dimension two preserves the intersection
  pairing.

## References

* R. Hartshorne, _Algebraic Geometry_, V, Proposition 3.2 ($`\pi^*C \cdot \pi^*D = C \cdot D` for
  the blowup of a nonsingular surface at a point).
* The Stacks Project, [Tag 0AGS](https://stacks.math.columbia.edu/tag/0AGS), the structure sheaf
  of the blowup of a two-dimensional regular local ring.
* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  [QPainleve/AlgebraicGeometry/Blowup/Intersection.lean](https://github.com/q-painleve-lean/QPainleve/blob/main/QPainleve/AlgebraicGeometry/Blowup/Intersection.lean).
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Chow

universe u

variable {k : Type u} [Field k]

/-- *Pullback along a morphism with trivial direct images preserves the intersection pairing.* Let
$`f : X \longrightarrow Y` be a morphism over a field which induces isomorphisms on functions over
every open of {lean}`Y` and has no positive higher direct images of the structure sheaf. Then
$`f^*a \cdot f^*b = a \cdot b` for all line-bundle classes {lean}`a`, {lean}`b` on {lean}`Y`. -/
theorem classIntersectionNumber_pullback_of_isIso_app {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
    [Y.Over (Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (hf : ∀ U, IsIso (f.app U))
    (hR : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules)))
    (a b : LineBundleClass Y) :
    classIntersectionNumber k X (LineBundleClass.pullback f a) (LineBundleClass.pullback f b) =
      classIntersectionNumber k Y a b :=
  classIntersectionNumber_pullback_of_eulerCharBelow f
    (fun c ↦ LineBundleClass.eulerCharBelow_pullback_of_isIso_app k f hf hR c 3) a b

/-- *The pullback along a point blowup is an isometry.* Let {lean}`p` be a closed point of a locally
Noetherian scheme {lean}`X` over a field {lean}`k` whose local ring is regular of dimension two, and
let $`\pi : X' \longrightarrow X` be the blowup of {lean}`X` at {lean}`p` with its reduced
structure, viewed over {lean}`k` through {lean}`X`. Then $`\pi^*a \cdot \pi^*b = a \cdot b` for all
line-bundle classes {lean}`a`, {lean}`b` on {lean}`X`. -/
theorem classIntersectionNumber_pullback_blowupToBase {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsLocallyNoetherian X] {p : X} (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    [(Scheme.IdealSheafData.vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowup.Over
      (Spec (.of k))]
    [(Scheme.IdealSheafData.vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase.IsOver
      (Spec (.of k))]
    (a b : LineBundleClass X) :
    classIntersectionNumber k
        (Scheme.IdealSheafData.vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowup
        (LineBundleClass.pullback
          (Scheme.IdealSheafData.vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase a)
        (LineBundleClass.pullback
          (Scheme.IdealSheafData.vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase b) =
      classIntersectionNumber k X a b :=
  classIntersectionNumber_pullback_of_isIso_app _
    (Scheme.IdealSheafData.isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim)
    (Scheme.IdealSheafData.isZero_higherDirectImage_blowupToBase_vanishingIdeal_closure_singleton
      hp hdim) a b

end TauCeti.AlgebraicGeometry.Chow
