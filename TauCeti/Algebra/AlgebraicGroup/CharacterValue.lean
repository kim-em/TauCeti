/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
public import TauCeti.Topology.Algebra.PointTopology.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Values of characters on points

Let $`G = \operatorname{Spec} H` be an affine group scheme over a commutative ring $`k`, given by a
Hopf algebra $`H`. A character of $`G` defined over $`k`, that is a homomorphism
$`G \to \mathbb{G}_m` over $`k`, is a group-like element $`\chi \in H`
($`\Delta \chi = \chi \otimes \chi`, $`\varepsilon \chi = 1`). Its value at a point $`x`, a
$`k`-algebra homomorphism from $`H` to $`A`, with coefficients in a commutative $`k`-algebra $`A` is
$`x \chi`, a unit of $`A` whose inverse is $`x(S(\chi))`. This file bundles the value as a group
homomorphism {forward}`GroupLike.characterValue`,
$`\chi.\operatorname{characterValue}(A) : G(A) \to A^\times`, on the convolution group of points.

The value is multiplicative in the character as well as in the point, it is natural in the group and
in the coefficient algebra, and it is continuous for Tau Ceti's point topology on $`G(A)` and the
topology of $`A^x` as a unit group (the embedding $`u \mapsto (u, u^{-1})` into
$`A \times A^{mop}`). Continuity needs no assumption on the topology of $`A`: both $`x \chi` and
$`x(S(\chi))` are evaluations of $`x`.

## Main declarations

* {forward}`GroupLike.characterValue`: the value $`x \mapsto x \chi` of a character as a
  homomorphism to $`A^x`.
* {forward}`GroupLike.val_characterValue`, {forward}`GroupLike.val_inv_characterValue`: its value
  and the value of its inverse.
* {forward}`GroupLike.characterValue_one`, {forward}`GroupLike.characterValue_mul`,
  {forward}`GroupLike.characterValue_inv`, {forward}`GroupLike.characterValue_prod`: the value is
  multiplicative in the character.
* {forward}`GroupLike.characterValue_mapValue`: the value is natural in the coefficient algebra.
* {forward}`GroupLike.characterValue_mapDomain`: the value is natural in the group.
* {forward}`GroupLike.continuous_characterValue`: the value is continuous.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Chapter 12.
* J. Arthur, _An introduction to the trace formula_, Clay Math. Proc. 4 (2005), §3, p. 16.
-/

public section

open HopfAlgebra WithConv

namespace GroupLike

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable (A : Type*) [CommSemiring A] [Algebra k A]

/-- The value $`\chi(x) = x \chi \in A^x` of a character {lean}`χ` of $`G = \operatorname{Spec} H`
at a point $`x`, a $`k`-algebra homomorphism from $`H` to $`A`,, as a homomorphism from the
convolution group of points to the units of {lean}`A`. The inverse of $`\chi(x)` is $`x(S(\chi))`.
-/
def characterValue (χ : GroupLike k H) : WithConv (H →ₐ[k] A) →* Aˣ where
  toFun x := Units.map x.ofConv.toMonoidHom (GroupLike.toUnits k χ)
  map_one' := Units.ext <| by simp [AlgHom.convOne_apply]
  map_mul' x y := Units.ext <| by
    simp [AlgHom.convMul_apply, χ.isGroupLikeElem_val.comul_eq_tmul_self]

variable {A}

/-- The value of a character {lean}`χ` at a point {lean}`x` is {lean}`x χ`. -/
@[simp]
theorem val_characterValue (χ : GroupLike k H) (x : WithConv (H →ₐ[k] A)) :
    (χ.characterValue A x : A) = x.ofConv χ :=
  (rfl)

/-- The inverse of the value of a character {lean}`χ` at a point {lean}`x` is $`x(S(\chi))`. -/
@[simp]
theorem val_inv_characterValue (χ : GroupLike k H) (x : WithConv (H →ₐ[k] A)) :
    ((χ.characterValue A x)⁻¹ : Aˣ) = x.ofConv (antipode k (χ : H)) :=
  (rfl)

/-- The trivial character has value $`1` at every point. -/
@[simp]
theorem characterValue_one (x : WithConv (H →ₐ[k] A)) :
    (1 : GroupLike k H).characterValue A x = 1 :=
  Units.ext <| by simp

/-- The value of a product of characters is the product of the values. -/
@[simp]
theorem characterValue_mul (χ ψ : GroupLike k H) (x : WithConv (H →ₐ[k] A)) :
    (χ * ψ).characterValue A x = χ.characterValue A x * ψ.characterValue A x :=
  Units.ext <| by simp

/-- The value of the inverse character is the inverse of the value. -/
@[simp]
theorem characterValue_inv (χ : GroupLike k H) (x : WithConv (H →ₐ[k] A)) :
    χ⁻¹.characterValue A x = (χ.characterValue A x)⁻¹ :=
  Units.ext <| by simp

/-- The value of a power of a character is the power of the value. -/
@[simp]
theorem characterValue_zpow (χ : GroupLike k H) (n : ℤ) (x : WithConv (H →ₐ[k] A)) :
    (χ ^ n).characterValue A x = χ.characterValue A x ^ n :=
  map_zpow (MonoidHom.mk' (fun ψ : GroupLike k H ↦ ψ.characterValue A x) fun ψ ψ' ↦
    characterValue_mul ψ ψ' x) χ n

/-- The value of a finite product of characters of a commutative Hopf algebra is the product of
the values. -/
@[simp]
theorem characterValue_prod {H : Type*} [CommSemiring H] [HopfAlgebra k H] {ι : Type*}
    (s : Finset ι) (χ : ι → GroupLike k H) (x : WithConv (H →ₐ[k] A)) :
    (∏ i ∈ s, χ i).characterValue A x = ∏ i ∈ s, (χ i).characterValue A x :=
  map_prod (MonoidHom.mk' (fun ψ : GroupLike k H ↦ ψ.characterValue A x) fun ψ ψ' ↦
    characterValue_mul ψ ψ' x) χ s

/-- *Naturality in the coefficients.* Changing the coefficients of a point along an algebra
map {lean}`φ : A →ₐ[k] B` changes the value of a character by {lean}`φ`. -/
theorem characterValue_mapValue {B : Type*} [CommSemiring B] [Algebra k B] (χ : GroupLike k H)
    (φ : A →ₐ[k] B) (x : WithConv (H →ₐ[k] A)) :
    χ.characterValue B (AlgHom.mapValue φ x) = Units.map φ.toMonoidHom (χ.characterValue A x) :=
  Units.ext <| by simp

/-- *Naturality in the group.* For a homomorphism $`G \to G'` with coordinate map
$`\varphi : H' \to H`, the value of a character {lean}`χ'` of $`G'` at the image $`\varphi_*(x)` of
a point {lean}`x` of $`G` is the value of its pullback {lean}`φ χ'` at {lean}`x`. -/
theorem characterValue_mapDomain {H' : Type*} [Semiring H'] [HopfAlgebra k H']
    (φ : H' →ₐc[k] H) (χ' : GroupLike k H') (x : WithConv (H →ₐ[k] A)) :
    χ'.characterValue A (φ.mapDomain x) = (φ.mapGroupLike χ').characterValue A x :=
  Units.ext <| by simp

open TauCeti.PointTopology in
/-- The value of a character is continuous for the point topology on the points and the topology of
the unit group $`A^x`. No assumption on the topology of {lean}`A` is needed: the value and its
inverse are the evaluations at {lean}`χ` and $`S \chi`. -/
@[fun_prop]
theorem continuous_characterValue [TopologicalSpace A] (χ : GroupLike k H) :
    Continuous (χ.characterValue A) :=
  Units.continuous_iff.2 ⟨continuous_eval_ofConv (χ : H), continuous_eval_ofConv _⟩

end GroupLike
