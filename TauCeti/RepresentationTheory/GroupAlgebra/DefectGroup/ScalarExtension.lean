/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Center
public import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar extension of defect groups

Let $`f \colon R \to S` be an injective homomorphism of commutative semirings, for instance a field
extension $`k \subseteq k'`, and $`\operatorname{mapRingHom}(G, f) : R[G] \to S[G]` the induced map
of group algebras. It commutes with the Brauer projection
({name}`TauCeti.brauerProjection_mapRingHom`), and $`\operatorname{Br}_P(f x) = 0` exactly when
$`\operatorname{Br}_P(x) = 0` ({name}`TauCeti.brauerProjection_mapRingHom_eq_zero_iff`), so $`x` and
$`f(x)` have the same defect groups: the defect groups of $`e \in R[G]` do not change under scalar
extension. In particular a block idempotent of $`k[G]` whose image in $`k'[G]` is still a block
idempotent has the same defect groups over $`k` and over $`k'`.

Over a field $`k` that splits $`G`, the blocks of $`k[G]` stay blocks over every extension; this
needs central characters and is not proved here. In general the image of a block is only a sum of
blocks
({name (scope := "TauCeti.RepresentationTheory.GroupAlgebra.Block.ScalarExtension")}`TauCeti.exists_centerMapRingHom_eq_sum`).

## Main results

* {forward}`TauCeti.isDefectGroup_mapRingHom_iff`,
  {forward}`TauCeti.isDefectGroup_centerMapRingHom_iff`: for injective $`f`, $`P` is a defect group
  of $`f(e)` exactly when it is one of $`e`.

## References

* P. Webb, _A Course in Finite Group Representation Theory_, §12.5, p. 243.
-/

public section

namespace TauCeti

open MonoidAlgebra

variable {R S G : Type*} [CommSemiring R] [CommSemiring S] [Group G] {f : R →+* S}

/-- *Defect groups are invariant under scalar extension.* For injective {lean}`f : R →+* S`, a
subgroup {lean}`P` is a defect group of $`f e \in S[G]` exactly when it is a defect group of
$`e \in R[G]`. -/
theorem isDefectGroup_mapRingHom_iff (hf : Function.Injective f) {p : ℕ}
    {e : MonoidAlgebra R G} {P : Subgroup G} :
    IsDefectGroup S p (mapRingHom G f e) P ↔ IsDefectGroup R p e P := by
  simp only [isDefectGroup_iff, ne_eq, brauerProjection_mapRingHom_eq_zero_iff hf]

/-- *Defect groups of central elements are invariant under scalar extension.* For injective
{lean}`f : R →+* S` and $`b \in Z(R[G])`, for instance a block idempotent whose image is again a
block idempotent, {lean}`P` is a defect group of the image of {lean}`b` in $`Z(S[G])` exactly when
it is a defect group of {lean}`b`. -/
theorem isDefectGroup_centerMapRingHom_iff (hf : Function.Injective f) {p : ℕ}
    {b : Subalgebra.center R (MonoidAlgebra R G)} {P : Subgroup G} :
    IsDefectGroup S p (centerMapRingHom G f b : MonoidAlgebra S G) P ↔
      IsDefectGroup R p (b : MonoidAlgebra R G) P := by
  rw [coe_centerMapRingHom, isDefectGroup_mapRingHom_iff hf]

end TauCeti
