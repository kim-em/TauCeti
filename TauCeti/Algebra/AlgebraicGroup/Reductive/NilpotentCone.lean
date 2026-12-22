/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone
import scripts.DocRoles

set_option doc.verso true

/-!
# The nilpotent cone of a reductive group

Let $`G = \operatorname{Spec} H` be a reductive affine group over an algebraically closed field $`k`
of characteristic zero, with Lie algebra $`\mathfrak{g}`. Then $`\mathfrak{g}` is reductive,
$`\mathfrak{g} = Z(\mathfrak{g}) \oplus [\mathfrak{g}, \mathfrak{g}]`, and the invariant polynomial
functions on $`\mathfrak{g}` include the linear functions vanishing on
$`[\mathfrak{g}, \mathfrak{g}]`. So the nilpotent cone, the zero fibre of the adjoint quotient
({name}`TauCeti.nilpotentConeIdeal`), has zero central coordinate: its $`k`-points are the
{name}`LieAlgebra.ad`-nilpotent elements of the derived ideal.

This is smaller than the set of {name}`LieAlgebra.ad`-nilpotent elements of $`\mathfrak{g}` as soon
as the center of $`\mathfrak{g}` is nonzero: every central element is
{name}`LieAlgebra.ad`-nilpotent, and the {name}`LieAlgebra.ad`-nilpotent elements are the sums of a
central element and a point of the cone. When the Killing form of $`\mathfrak{g}` is nondegenerate
the two sets agree ({name}`TauCeti.nilpotentConeIdeal_le_ker_lift_eval_iff`).

## Main results

* {forward (full := TauCeti.reductiveCommHopfAlgProperty.nilpotentConeIdeal_le_ker_lift_eval_iff_mem_derivedSeries_and_isNilpotent_ad)}`nilpotentConeIdeal_le_ker_lift_eval_iff_mem_derivedSeries_and_isNilpotent_ad`,
  in the namespace {name}`TauCeti.reductiveCommHopfAlgProperty`: the $`k`-points of the nilpotent
  cone of a reductive group are the {name}`LieAlgebra.ad`-nilpotent elements of
  $`[\mathfrak{g}, \mathfrak{g}]`.
* {forward (full := TauCeti.reductiveCommHopfAlgProperty.nilpotentConeIdeal_le_ker_lift_eval_add_iff)}`nilpotentConeIdeal_le_ker_lift_eval_add_iff`:
  for $`z` central and $`y \in [\mathfrak{g}, \mathfrak{g}]`, the point $`z + y` lies on the cone
  exactly when $`z = 0` and $`\operatorname{ad}(y)` is nilpotent.
* {forward (full := TauCeti.reductiveCommHopfAlgProperty.isNilpotent_ad_iff_exists_mem_center_add_nilpotentConeIdeal_le_ker_lift_eval)}`isNilpotent_ad_iff_exists_mem_center_add_nilpotentConeIdeal_le_ker_lift_eval`:
  the {name}`LieAlgebra.ad`-nilpotent elements of $`\mathfrak{g}` are the sums of a central element
  and a point of the cone.

## References

* D. H. Collingwood and W. M. McGovern, _Nilpotent Orbits in Semisimple Lie Algebras_, Van
  Nostrand Reinhold, 1993, §1.3.
* B. Kostant, _Lie group representations on polynomial rings_, Amer. J. Math. 85 (1963),
  327–404.
-/

public section

namespace TauCeti.reductiveCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k}

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

/-- *The rational points of the nilpotent cone of a reductive group.* For a reductive affine group
over an algebraically closed field of characteristic zero, an element {lean}`x` of the Lie algebra
$`\mathfrak{g}` lies on the nilpotent cone, that is evaluation at {lean}`x` kills its ideal, exactly
when {lean}`x` lies in the derived ideal $`[\mathfrak{g}, \mathfrak{g}]` and $`\operatorname{ad}(x)`
is nilpotent. In particular a nonzero central element of $`\mathfrak{g}` does not lie on the cone.
-/
theorem nilpotentConeIdeal_le_ker_lift_eval_iff_mem_derivedSeries_and_isNilpotent_ad
    (hH : reductiveCommHopfAlgProperty k H) {x : 𝔤} :
    nilpotentConeIdeal k H ≤
      RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 x) : _ →+* k) ↔
      x ∈ LieAlgebra.derivedSeries k 𝔤 1 ∧ IsNilpotent (LieAlgebra.ad k 𝔤 x) :=
  have := hH.geometricallyConnected.connectedSpace
  have := hH.hasCentralRadical_dual_cotangentSpace
  TauCeti.nilpotentConeIdeal_le_ker_lift_eval_iff_mem_derivedSeries_and_isNilpotent_ad

/-- *The nilpotent cone of a reductive group has zero central coordinate.* For a reductive affine
group over an algebraically closed field of characteristic zero, let {lean}`z` be a central element
of the Lie algebra $`\mathfrak{g}` and $`y \in [\mathfrak{g}, \mathfrak{g}]`. Then $`z + y` lies on
the nilpotent cone exactly when the central coordinate {lean}`z` is zero and $`\operatorname{ad}(y)`
is nilpotent. -/
theorem nilpotentConeIdeal_le_ker_lift_eval_add_iff (hH : reductiveCommHopfAlgProperty k H)
    {z y : 𝔤} (hz : z ∈ LieAlgebra.center k 𝔤) (hy : y ∈ LieAlgebra.derivedSeries k 𝔤 1) :
    nilpotentConeIdeal k H ≤
      RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 (z + y)) : _ →+* k) ↔
      z = 0 ∧ IsNilpotent (LieAlgebra.ad k 𝔤 y) :=
  have := hH.geometricallyConnected.connectedSpace
  have := hH.hasCentralRadical_dual_cotangentSpace
  TauCeti.nilpotentConeIdeal_le_ker_lift_eval_add_iff hz hy

/-- *The {name}`LieAlgebra.ad`-nilpotent elements of the Lie algebra of a reductive group.* For a
reductive affine group over an algebraically closed field of characteristic zero,
$`\operatorname{ad}(x)` is nilpotent exactly when $`x = z + y` with $`z` central and $`y` on the
nilpotent cone. -/
theorem isNilpotent_ad_iff_exists_mem_center_add_nilpotentConeIdeal_le_ker_lift_eval
    (hH : reductiveCommHopfAlgProperty k H) {x : 𝔤} :
    IsNilpotent (LieAlgebra.ad k 𝔤 x) ↔
      ∃ z ∈ LieAlgebra.center k 𝔤, ∃ y : 𝔤,
        nilpotentConeIdeal k H ≤
          RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 y) : _ →+* k) ∧
          z + y = x :=
  have := hH.geometricallyConnected.connectedSpace
  have := hH.hasCentralRadical_dual_cotangentSpace
  TauCeti.isNilpotent_ad_iff_exists_mem_center_add_nilpotentConeIdeal_le_ker_lift_eval

end TauCeti.reductiveCommHopfAlgProperty
