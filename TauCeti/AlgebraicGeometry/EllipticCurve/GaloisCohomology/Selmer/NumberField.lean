/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.EmbeddingIndependence
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
-- Proof-only: finiteness of the Selmer group cut out at the finite places.
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# The Shafarevich–Tate group of an elliptic curve over a number field

For a Weierstrass curve $`W` over a number field $`K`, the Shafarevich–Tate group
$`\operatorname{Sha}(E/K)` is the group of classes in $`H^1(G_K, E(K^s))` that become trivial over
the completion $`K_v` at every place $`v` of $`K`, finite and infinite (Silverman X.4). Here it is
{name}`WeierstrassCurve.shafarevichTateGroup` for the family of all completions
{name}`TauCeti.GlobalNumberFields.Place.Completion`, with a fixed choice of embeddings of separable
closures; by {name}`WeierstrassCurve.shafarevichTateGroup_eq_shafarevichTateGroup` the subgroup does
not depend on that choice, so {forward}`WeierstrassCurve.sha` is an invariant of $`W`.

The $`m`-Selmer group with local conditions at all places is contained in the one with conditions at
the finite places only, which is finite ({name}`WeierstrassCurve.finite_selmerGroup`). Through the
surjection $`\operatorname{Sel}_m(E/K) \to \operatorname{Sha}(E/K)[m]` of the $`m`-descent sequence,
the $`m`-torsion of $`\operatorname{Sha}(E/K)` is finite for every $`m \ne 0`. Finiteness of
$`\operatorname{Sha}(E/K)` itself is conjectural; it is the hypothesis under which the order of
$`\operatorname{Sha}(E/K)` enters the arithmetic side of the Birch–Swinnerton-Dyer conjecture.

## Main definitions

* {forward}`WeierstrassCurve.sha`: the Shafarevich–Tate group $`\operatorname{Sha}(E/K)`, local
  triviality being required at every finite and infinite place of $`K`.

## Main results

* {forward}`WeierstrassCurve.sha_eq_shafarevichTateGroup` and
  {forward}`WeierstrassCurve.mem_sha_iff`: any family of embeddings of separable closures computes
  $`\operatorname{Sha}(E/K)`; membership is local triviality at every place.
* {forward}`WeierstrassCurve.finite_selmerGroup_place`: the $`m`-Selmer group with local conditions
  at all places is finite for $`m \ne 0`.
* {forward}`WeierstrassCurve.finite_torsionBy_sha`: $`\operatorname{Sha}(E/K)[m]` is finite for
  $`m \ne 0`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], X.4.2.
-/

public section

noncomputable section

namespace WeierstrassCurve

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology TauCeti.GlobalNumberFields
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)

/-- *The Shafarevich–Tate group* $`\operatorname{Sha}(E/K)` of a Weierstrass curve over a number
field: the classes in $`H^1(G_K, E(K^s))` whose restriction to the completion of {lean}`K` at every
place, finite and infinite, vanishes. The embeddings of separable closures are a fixed choice, on
which the subgroup does not depend ({forward}`WeierstrassCurve.sha_eq_shafarevichTateGroup`). -/
def sha : AddSubgroup (H1 (AbsoluteGaloisGroup K) W.PointCoeff) :=
  W.shafarevichTateGroup (L := Place.Completion (K := K)) fun _ ↦ IsSepClosed.lift

/-- Every family of embeddings of separable closures at all places computes
$`\operatorname{Sha}(E/K)`. -/
theorem sha_eq_shafarevichTateGroup
    (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion) :
    W.sha = W.shafarevichTateGroup τ :=
  W.shafarevichTateGroup_eq_shafarevichTateGroup _ τ

/-- *Membership in $`\operatorname{Sha}(E/K)`*: a class lies in the Shafarevich–Tate group exactly
when it restricts to zero at every place of {lean}`K`, for any choice of embeddings of separable
closures. -/
theorem mem_sha_iff
    (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion)
    {c : H1 (AbsoluteGaloisGroup K) W.PointCoeff} :
    c ∈ W.sha ↔ ∀ v, W.pointRes (τ v) c = 0 := by
  rw [W.sha_eq_shafarevichTateGroup τ, mem_shafarevichTateGroup_iff]

/-- *The {lean}`m`-Selmer group with local conditions at all places is finite* for $`m \ne 0`, the
local conditions being the images of the Kummer maps over the completions at every finite and
infinite place (Silverman X.4.2). -/
theorem finite_selmerGroup_place [W.IsElliptic] (m : ℕ) [NeZero m]
    (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion) :
    Finite (W.selmerGroup τ m) :=
  have := W.finite_selmerGroup m fun v ↦ τ (.inl v)
  Finite.of_injective _ (AddSubgroup.inclusion_injective (W.selmerGroup_le_comp τ m Sum.inl))

/-- *The {lean}`m`-torsion $`\operatorname{Sha}(E/K)[m]` of the Shafarevich–Tate group is finite*
for every $`m \ne 0`. -/
theorem finite_torsionBy_sha [W.IsElliptic] (m : ℕ) [NeZero m] :
    Finite (AddSubgroup.torsionBy W.sha m) := by
  have hm : IsUnit (m : K) := (Nat.cast_ne_zero.2 (NeZero.ne m)).isUnit
  have := W.finite_selmerGroup_place m fun _ ↦ IsSepClosed.lift
  rw [W.sha_eq_shafarevichTateGroup fun _ ↦ IsSepClosed.lift]
  exact Finite.of_surjective _ (W.selmerShaMap_surjective _ hm)

end WeierstrassCurve
