/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Jacobson.Semilocal
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.Algebra.MonoidAlgebra.Jacobson
import TauCeti.RingTheory.Jacobson.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Jacobson radical of a completed group algebra

Let $`\Gamma` be a topological group whose quotients by open normal subgroups are finite, for
instance a profinite group, and let $`U` be an open normal subgroup of $`\Gamma` that is pro-$`p`.
Let $`R` be a commutative ring with a surjection $`\varphi : R \to k` onto a field of characteristic
$`p` whose kernel lies in the Jacobson radical of $`R`: for instance the ring of integers $`O` of a
finite extension of $`\mathbb{Q}_p` with its residue map, or $`k` itself with the identity.
Reduction of coefficients followed by the projection to the finite level $`\Gamma / U` is a
surjective ring homomorphism $`q : R[[\Gamma]] \to k[\Gamma / U]`, and its kernel lies in the
Jacobson radical of $`R[[\Gamma]]`. Consequently the Jacobson radical of $`R[[\Gamma]]` is the
preimage under $`q` of the Jacobson radical of the finite-dimensional algebra $`k[\Gamma / U]`, and
$`R[[\Gamma]]` is semilocal, with the same radical quotient as $`k[\Gamma / U]`
({name (scope := "TauCeti.RingTheory.Jacobson.Quotient")}`RingHom.quotientJacobsonEquivOfSurjective`).

A compact $`p`-adic analytic group has an open normal pro-$`p` subgroup
({name (scope := "TauCeti.Topology.Algebra.Group.Profinite.PAdicAnalytic")}`TauCeti.IsCompactPAdicAnalytic.exists_isProP`),
so this describes the Jacobson radicals of the Iwasawa algebras $`O[[G]]` and $`k[[G]]` of such a
group and shows that they are semilocal. No analyticity, finite generation or countability is needed
for the radical formula itself.

The proof reduces to the finite levels: an element is a unit when all its projections to the group
algebras $`R[\Gamma / V]` are ({name}`TauCeti.completedGroupAlgebra.isUnit_iff_forall_isUnit_proj`),
and for $`V \le U` the kernel of $`R[\Gamma / V] \to k[\Gamma / U]` is radical, since the kernel of
$`\Gamma / V \to \Gamma / U` is a finite $`p`-group
({name}`TauCeti.MonoidAlgebra.ker_mapDomainRingHom_comp_mapRingHom_le_jacobson`).

## Main results

* {forward}`TauCeti.completedGroupAlgebra.ker_mapRingHom_comp_proj_le_jacobson`: the kernel of
  $`q : R[[\Gamma]] \to k[\Gamma / U]` lies in the Jacobson radical of $`R[[\Gamma]]`.
* {forward}`TauCeti.completedGroupAlgebra.jacobson_eq_comap_mapRingHom_comp_proj`: the Jacobson
  radical of $`R[[\Gamma]]` is the preimage under $`q` of the Jacobson radical of $`k[\Gamma / U]`.
* {forward}`TauCeti.completedGroupAlgebra.jacobson_eq_comap_proj`: over the field $`k` itself, the
  Jacobson radical of $`k[[\Gamma]]` is the preimage of that of $`k[\Gamma / U]` under the
  projection.
* {forward}`TauCeti.completedGroupAlgebra.isSemilocalRing`: $`R[[\Gamma]]` is semilocal when
  $`\Gamma` has an open normal pro-$`p` subgroup.

## References

* M. Lazard, _Groupes analytiques p-adiques_, Publ. Math. IHÉS 26 (1965), Chapitre II, (2.2.2).
* J. Coates, T. Fukaya, K. Kato, R. Sujatha, O. Venjakob, *The GL₂ main conjecture for elliptic
  curves without complex multiplication*, Publ. Math. IHÉS 101 (2005), §2.
-/

public section

namespace TauCeti.completedGroupAlgebra

variable {R : Type*} [CommRing R] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {φ : R →+* k}
  [∀ U : OpenNormalSubgroup Γ, Finite (Γ ⧸ U.toSubgroup)]

/-- *The kernel of reduction to a finite pro-{lean}`p` level is radical.* Let {lean}`φ : R →+* k` be
a surjection onto a field of characteristic {lean}`p` whose kernel lies in the Jacobson radical of
{lean}`R`, and let {lean}`U` be an open normal subgroup of {lean}`Γ` that is pro-{lean}`p`. Then the
kernel of the reduction $`R[[\Gamma]] \to k[\Gamma / U]`, reducing the coefficients along {lean}`φ`
and projecting to the level {lean}`U`, lies in the Jacobson radical of $`R[[\Gamma]]`. -/
theorem ker_mapRingHom_comp_proj_le_jacobson (hφ : Function.Surjective φ)
    (hφJ : RingHom.ker φ ≤ Ring.jacobson R) {U : OpenNormalSubgroup Γ}
    (hU : IsProP p U.toSubgroup) :
    RingHom.ker ((MonoidAlgebra.mapRingHom (Γ ⧸ U.toSubgroup) φ).comp (proj R Γ U).toRingHom) ≤
      Ring.jacobson (completedGroupAlgebra R Γ) := by
  intro x hx
  rw [Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  intro y
  rw [isUnit_iff_forall_isUnit_proj]
  intro V
  -- It suffices to work at the level `V ⊓ U`, below both `V` and `U`.
  rw [← mapDomain_mapOfLE_proj (inf_le_left : V ⊓ U ≤ V), ← MonoidAlgebra.mapDomainRingHom_apply]
  refine IsUnit.map _ ?_
  -- There the kernel of `Γ ⧸ (V ⊓ U) → Γ ⧸ U` is the image of `U`, a finite `p`-group, so the
  -- kernel of `R[Γ ⧸ (V ⊓ U)] → k[Γ ⧸ U]` is radical and contains the projection of `x * y`.
  have hWU : V ⊓ U ≤ U := inf_le_right
  have hp : IsPGroup p (QuotientGroup.mapOfLE hWU).ker := by
    rw [QuotientGroup.ker_mapOfLE]
    exact hU.isPGroup_map_mk' (V ⊓ U)
  have hmem : proj R Γ (V ⊓ U) (x * y) ∈ RingHom.ker
      ((MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mapOfLE hWU)).comp
        (MonoidAlgebra.mapRingHom _ φ)) := by
    have hx' : MonoidAlgebra.mapRingHom _ φ (proj R Γ U x) = 0 := by simpa using hx
    rw [← MonoidAlgebra.mapRingHom_comp_mapDomainRingHom, RingHom.mem_ker, RingHom.comp_apply,
      MonoidAlgebra.mapDomainRingHom_apply, mapDomain_mapOfLE_proj, map_mul, map_mul, hx', zero_mul]
  have hJ := MonoidAlgebra.ker_mapDomainRingHom_comp_mapRingHom_le_jacobson hφ hφJ _ hp hmem
  simpa using Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hJ 1

/-- *The Jacobson radical of a completed group algebra.* Let {lean}`φ : R →+* k` be a surjection
onto a field of characteristic {lean}`p` whose kernel lies in the Jacobson radical of {lean}`R`, and
let {lean}`U` be an open normal subgroup of {lean}`Γ` that is pro-{lean}`p`. Then the Jacobson
radical of $`R[[\Gamma]]` is the preimage of the Jacobson radical of the finite-dimensional algebra
$`k[\Gamma / U]` under the reduction $`R[[\Gamma]] \to k[\Gamma / U]`. -/
theorem jacobson_eq_comap_mapRingHom_comp_proj (hφ : Function.Surjective φ)
    (hφJ : RingHom.ker φ ≤ Ring.jacobson R) {U : OpenNormalSubgroup Γ}
    (hU : IsProP p U.toSubgroup) :
    Ring.jacobson (completedGroupAlgebra R Γ) =
      (Ring.jacobson (MonoidAlgebra k (Γ ⧸ U.toSubgroup))).comap
        ((MonoidAlgebra.mapRingHom (Γ ⧸ U.toSubgroup) φ).comp (proj R Γ U).toRingHom) :=
  (Ring.comap_jacobson_of_ker_le (mapRingHom_comp_proj_surjective hφ U)
    (ker_mapRingHom_comp_proj_le_jacobson hφ hφJ hU)).symm

/-- *The Jacobson radical of a completed group algebra over a field.* Over a field {lean}`k` of
characteristic {lean}`p`, if {lean}`U` is an open normal subgroup of {lean}`Γ` that is
pro-{lean}`p`, the Jacobson radical of $`k[[\Gamma]]` is the preimage of the Jacobson radical of
$`k[\Gamma / U]` under the projection. -/
theorem jacobson_eq_comap_proj {U : OpenNormalSubgroup Γ} (hU : IsProP p U.toSubgroup) :
    Ring.jacobson (completedGroupAlgebra k Γ) =
      (Ring.jacobson (MonoidAlgebra k (Γ ⧸ U.toSubgroup))).comap (proj k Γ U).toRingHom := by
  have hker : RingHom.ker (RingHom.id k) ≤ Ring.jacobson k := fun x hx ↦ by
    rw [RingHom.mem_ker, RingHom.id_apply] at hx
    exact hx ▸ zero_mem _
  simpa using jacobson_eq_comap_mapRingHom_comp_proj Function.surjective_id hker hU

/-- *Completed group algebras are semilocal.* Let {lean}`φ : R →+* k` be a surjection onto a field
of characteristic {lean}`p` whose kernel lies in the Jacobson radical of {lean}`R`. If {lean}`Γ` has
an open normal pro-{lean}`p` subgroup $`U`, as every compact {lean}`p`-adic analytic group does,
then $`R[[\Gamma]]` is semilocal: its radical quotient is that of the finite-dimensional algebra
$`k[\Gamma / U]`. -/
theorem isSemilocalRing (hφ : Function.Surjective φ) (hφJ : RingHom.ker φ ≤ Ring.jacobson R)
    (hΓ : ∃ U : OpenNormalSubgroup Γ, IsProP p U.toSubgroup) :
    IsSemilocalRing (completedGroupAlgebra R Γ) := by
  obtain ⟨U, hU⟩ := hΓ
  have : IsArtinianRing (MonoidAlgebra k (Γ ⧸ U.toSubgroup)) := IsArtinianRing.of_finite k _
  exact IsSemilocalRing.of_surjective_of_ker_le_jacobson _
    (mapRingHom_comp_proj_surjective hφ U) (ker_mapRingHom_comp_proj_le_jacobson hφ hφJ hU)

end TauCeti.completedGroupAlgebra
