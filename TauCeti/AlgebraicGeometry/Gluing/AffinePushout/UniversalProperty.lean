/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Gluing.AffinePushout.Basic
public import TauCeti.AlgebraicGeometry.Limits.GeometricPushout

import TauCeti.AlgebraicGeometry.Gluing.AffinePushout.Sections
import scripts.DocRoles

set_option doc.verso true

/-!
# The affine Ferrand square is a pushout of schemes

Let $`p : B \to C` be a surjective ring map and $`q : D \to C` any ring map. The square of affine
schemes

```
Spec C ──▶ Spec B
   │          │
   ▼          ▼
Spec D ──▶ Spec (B ×_C D)
```

is a pushout in the category of _all_ schemes, not only of affine schemes
({forward}`RingHom.isPushout_SpecMap_pullback`): two morphisms
$`\operatorname{Spec} B \longrightarrow T` and $`\operatorname{Spec} D \longrightarrow T` to an
arbitrary scheme $`T` which agree on $`\operatorname{Spec} C` glue uniquely to a morphism
$`\operatorname{Spec}(B \times_C D) \longrightarrow T`. Together with
{name}`RingHom.isPullback_SpecMap_pullback`, the square is both a pushout and a pullback of schemes.
When $`q` is finite the map
$`\operatorname{Spec} B \longrightarrow \operatorname{Spec}(B \times_C D)` is finite
({name}`RingHom.isFinite_SpecMap_pullbackFst`) and
$`\operatorname{Spec} D \longrightarrow \operatorname{Spec}(B \times_C D)` is a closed immersion
({name}`RingHom.isClosedImmersion_SpecMap_pullbackSnd`), so this is the affine case of Ferrand's
pinching of $`\operatorname{Spec} B` along the closed subscheme $`\operatorname{Spec} C` by the
finite map $`\operatorname{Spec} C \longrightarrow \operatorname{Spec} D`.

## Implementation notes

The square is a geometric pushout ({forward}`RingHom.isGeometricPushout_SpecMap_pullback`): the
underlying square of spaces is a pushout ({name}`RingHom.isPushout_base_SpecMap_pullback`) and the
section rings over every open form a pullback
({name}`RingHom.isPullback_SpecMap_pullback_sections`). A geometric pushout is a pushout of schemes
({name}`TauCeti.AlgebraicGeometry.IsGeometricPushout.isPushout`).

## References

* [D. Ferrand, _Conducteur, descente et pincement_][ferrand], Théorème 5.1.
* The Stacks Project, [Lemma 15.6.2][stacks-0B7J], for the ring fibre product.

[ferrand]: https://www.numdam.org/articles/10.24033/bsmf.2455/
[stacks-0B7J]: https://stacks.math.columbia.edu/tag/0B7J
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace RingHom

variable {B C D : Type u} [CommRing B] [CommRing C] [CommRing D]
variable (p : B →+* C) (q : D →+* C)

/-- For a surjective ring map $`p : B \to C` and any ring map $`q : D \to C`, the spectrum of the
fibre product $`B \times_C D` is the geometric pushout of
$`\operatorname{Spec} B \leftarrow \operatorname{Spec} C \to \operatorname{Spec} D`: it is their
pushout as a topological space, and its structure sheaf is the fibre product of the direct images.
-/
theorem isGeometricPushout_SpecMap_pullback (hp : Function.Surjective p) :
    TauCeti.AlgebraicGeometry.IsGeometricPushout (Spec.map (CommRingCat.ofHom p))
      (Spec.map (CommRingCat.ofHom q)) (Spec.map (CommRingCat.ofHom (p.pullbackFst q)))
      (Spec.map (CommRingCat.ofHom (p.pullbackSnd q))) where
  toCommSq := p.commSq_SpecMap_pullback q
  isPushout_base := p.isPushout_base_SpecMap_pullback q hp
  isPullback_app := p.isPullback_SpecMap_pullback_sections q

/-- *Affine Ferrand pushout.* For a surjective ring map $`p : B \to C` and any ring map
$`q : D \to C`, the spectrum of the fibre product $`B \times_C D` is the pushout of
$`\operatorname{Spec} B \leftarrow \operatorname{Spec} C \to \operatorname{Spec} D` in the category
of all schemes. -/
theorem isPushout_SpecMap_pullback (hp : Function.Surjective p) :
    IsPushout (Spec.map (CommRingCat.ofHom p)) (Spec.map (CommRingCat.ofHom q))
      (Spec.map (CommRingCat.ofHom (p.pullbackFst q)))
      (Spec.map (CommRingCat.ofHom (p.pullbackSnd q))) :=
  (p.isGeometricPushout_SpecMap_pullback q hp).isPushout

end RingHom
