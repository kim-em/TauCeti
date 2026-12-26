/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.PiCore
public import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.Basic
import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.NormalPSubgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Normal $`p`-subgroups lie in every defect group

Let $`k` be a field of characteristic $`p`, $`G` a finite group and $`Q` a normal $`p`-subgroup of
$`G`, for instance $`O_p(G)` ({name}`TauCeti.piCore` applied to $`\{p\}` and $`G`). Then $`Q` lies
in every defect group of every block of $`k[G]` (Webb, Corollary 12.3.4, pp. 236–237; Martínez,
Corollary 3.9, p. 21, proves this over an algebraically closed field). The proof avoids vertices.

* A nonzero idempotent $`e` of $`k[G]` fixed by conjugation by $`Q` has
  $`\operatorname{Br}_Q(e) \ne 0` ({name}`TauCeti.brauerProjection_ne_zero_of_isPGroup_of_normal`),
  since otherwise $`e` acts as $`0` on every simple module and so lies in the Jacobson radical.
* A defect group $`D` of a block idempotent $`e` is minimal with
  $`e \in \operatorname{Tr}_D^G(k[G]^D)` ({name}`TauCeti.isDefectGroup_iff_minimal`), so the
  $`p`-subgroup $`Q` with $`\operatorname{Br}_Q(e) \ne 0` lies in a conjugate of $`D`
  ({name}`TauCeti.exists_le_conj_of_mem_relTraceIdeal`). As $`Q` is normal, $`Q \le D`
  ({forward}`TauCeti.IsBlockIdempotent.le_of_isDefectGroup_of_isPGroup_of_normal`).

Normality is needed: for $`S_3` at $`p = 2`, $`\langle(12)\rangle` is a $`2`-subgroup, but the
defect group of the block $`r + r^2` is $`1`.

## Main results

* {forward}`TauCeti.IsDefectGroup.le_of_normal`: a normal $`p`-subgroup lies in every defect group
  of a primitive idempotent of $`Z(k[G])`.
* {forward}`TauCeti.IsBlockIdempotent.le_of_isDefectGroup_of_isPGroup_of_normal`: a normal
  $`p`-subgroup lies in every defect group of a block.
* {forward}`TauCeti.IsBlockIdempotent.piCore_le_of_isDefectGroup`: $`O_p(G)` lies in every defect
  group of a block.
* {forward}`TauCeti.IsBlockIdempotent.zpowers_le_of_isDefectGroup_centralizer`: for a $`p`-element
  $`x`, $`\langle x\rangle` lies in every defect group of every block of $`k[C_G(x)]`.
* {forward}`TauCeti.IsBlockIdempotent.subgroupOf_le_of_isDefectGroup`: for a $`p`-subgroup $`P` and
  $`P \le H \le N_G(P)`, $`P` lies in every defect group of every block of $`k[H]`.

## References

* P. Webb, _A Course in Finite Group Representation Theory_, Corollary 12.3.4, pp. 236–237.
* A. Martínez, _Modular representation theory of finite groups_, Corollary 3.9, p. 21 (over an
  algebraically closed field).
-/

public section

namespace TauCeti

open MonoidAlgebra
open scoped Pointwise

variable {k G : Type*} [Field k] [Group G] [Finite G] {p : ℕ} [Fact p.Prime] [CharP k p]
  {Q : Subgroup G} [Q.Normal]

/-- *A normal {lean}`p`-subgroup lies in every defect group.* Let {lean}`e` be a primitive
idempotent of $`k[G]^G = Z(k[G])`, {lean}`k` a field of characteristic {lean}`p`. Every normal
{lean}`p`-subgroup {lean}`Q` of {lean}`G` lies in every defect group {lean}`D` of {lean}`e` (Webb,
Corollary 12.3.4, pp. 236–237): $`\operatorname{Br}_Q(e) \ne 0` by
{name}`TauCeti.brauerProjection_ne_zero_of_isPGroup_of_normal`, so {lean}`Q` lies in a conjugate of
{lean}`D`, hence in {lean}`D`. -/
theorem IsDefectGroup.le_of_normal {e : conjInvariants k (⊤ : Subgroup G)}
    (he : IsPrimitiveIdempotent e) {D : Subgroup G}
    (hD : IsDefectGroup k p (e : MonoidAlgebra k G) D) (hQ : IsPGroup p Q) : Q ≤ D := by
  have hQe : brauerProjection Q (e : MonoidAlgebra k G) ≠ 0 :=
    brauerProjection_ne_zero_of_isPGroup_of_normal hQ (conjInvariants_anti le_top e.property)
      (he.isIdempotentElem.map (conjInvariants k ⊤).val) (fun h => he.ne_zero (Subtype.ext h))
  obtain ⟨g, hg⟩ :=
    exists_le_conj_of_mem_relTraceIdeal ((isDefectGroup_iff_minimal he).1 hD).prop hQ hQe
  rw [← Subgroup.Normal.conj_smul_eq_self g Q] at hg
  exact Subgroup.pointwise_smul_le_pointwise_smul_iff.1 hg

namespace IsBlockIdempotent

variable {b : Subalgebra.center k (MonoidAlgebra k G)}

/-- *A normal {lean}`p`-subgroup lies in every defect group of a block* (Webb, Corollary 12.3.4, pp.
236–237). Let {lean}`Q` be a normal {lean}`p`-subgroup of a finite group {lean}`G` and {lean}`k` a
field of characteristic {lean}`p`. Then {lean}`Q` lies in every defect group of every block
idempotent of $`k[G]`. -/
theorem le_of_isDefectGroup_of_isPGroup_of_normal (hb : IsBlockIdempotent b) (hQ : IsPGroup p Q)
    {D : Subgroup G} (hD : IsDefectGroup k p (b : MonoidAlgebra k G) D) : Q ≤ D :=
  IsDefectGroup.le_of_normal hb.isPrimitiveIdempotent_conjInvariants hD hQ

/-- *$`O_p(G)` lies in every defect group of a block* (Webb, Corollary 12.3.4, pp. 236–237;
Martínez, Corollary 3.9, p. 21, over an algebraically closed field): for a finite group {lean}`G`
and a field {lean}`k` of characteristic {lean}`p`, the {lean}`p`-core
$`O_p(G)` $`=` {lean}`TauCeti.piCore {p} G` lies in every defect group of every block of $`k[G]`. -/
theorem piCore_le_of_isDefectGroup (hb : IsBlockIdempotent b) {D : Subgroup G}
    (hD : IsDefectGroup k p (b : MonoidAlgebra k G) D) : piCore {p} G ≤ D :=
  hb.le_of_isDefectGroup_of_isPGroup_of_normal
    ((isPiGroup_singleton_iff Fact.out).1 (isPiGroup_piCore {p} G)) hD

/-- *A central {lean}`p`-element lies in every defect group.* If {lean}`x` is central in a finite
group {lean}`G` and $`\langle x\rangle` is a {lean}`p`-group, then $`\langle x\rangle`, a normal
{lean}`p`-subgroup, lies in every defect group of every block of $`k[G]`, {lean}`k` a field of
characteristic {lean}`p`. -/
theorem zpowers_le_of_isDefectGroup (hb : IsBlockIdempotent b) {x : G}
    (hx : x ∈ Subgroup.center G) (hxp : IsPGroup p (Subgroup.zpowers x)) {D : Subgroup G}
    (hD : IsDefectGroup k p (b : MonoidAlgebra k G) D) : Subgroup.zpowers x ≤ D :=
  have : (Subgroup.zpowers x).Normal :=
    Subgroup.normal_of_le_center ((Subgroup.zpowers_le (H := Subgroup.center G)).2 hx)
  hb.le_of_isDefectGroup_of_isPGroup_of_normal hxp hD

/-- *A {lean}`p`-element lies in every defect group of every block of its centralizer* (Webb,
Corollary 12.3.4, pp. 236–237): for a {lean}`p`-element {lean}`x` of a finite group {lean}`G` and a
field {lean}`k` of characteristic {lean}`p`, $`\langle x\rangle` lies in every defect group of every
block of $`k[C_G(x)]`. -/
theorem zpowers_le_of_isDefectGroup_centralizer {x : G} (hxp : IsPGroup p (Subgroup.zpowers x))
    {b : Subalgebra.center k (MonoidAlgebra k (Subgroup.centralizer {x}))}
    (hb : IsBlockIdempotent b) {D : Subgroup (Subgroup.centralizer {x})}
    (hD : IsDefectGroup k p (b : MonoidAlgebra k (Subgroup.centralizer {x})) D) :
    Subgroup.zpowers (⟨x, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ :
      Subgroup.centralizer {x}) ≤ D := by
  refine hb.zpowers_le_of_isDefectGroup (Subgroup.mem_center_iff.2 fun g => ?_) ?_ hD
  · exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 g.property)
  · have hmap : IsPGroup p ((Subgroup.zpowers (⟨x, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ :
        Subgroup.centralizer {x})).map (Subgroup.centralizer {x}).subtype) := by
      rwa [MonoidHom.map_zpowers]
    exact hmap.of_equiv (Subgroup.equivMapOfInjective _ _ Subtype.val_injective).symm

/-- *A {lean}`p`-subgroup lies in every defect group of every block of a subgroup normalizing it*:
for a {lean}`p`-subgroup {lean}`P` of a finite group {lean}`G`, a subgroup {lean}`H` with
$`P \le H \le N_G(P)` and a field {lean}`k` of characteristic {lean}`p`, {lean}`P` lies in every
defect group of every block of $`k[H]`. -/
theorem subgroupOf_le_of_isDefectGroup {P H : Subgroup G} (hP : IsPGroup p P) (hPH : P ≤ H)
    (hHN : H ≤ Subgroup.normalizer (P : Set G)) {b : Subalgebra.center k (MonoidAlgebra k H)}
    (hb : IsBlockIdempotent b) {D : Subgroup H}
    (hD : IsDefectGroup k p (b : MonoidAlgebra k H) D) : P.subgroupOf H ≤ D :=
  have : (P.subgroupOf H).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hPH).2 hHN
  hb.le_of_isDefectGroup_of_isPGroup_of_normal (Q := P.subgroupOf H)
    (hP.comap_of_injective H.subtype H.subtype_injective) hD

end IsBlockIdempotent

end TauCeti
