/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeOperator.Basic
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
import scripts.DocRoles

set_option doc.verso true

/-!
# Double coset operators and invariant sesquilinear forms

Let $`\rho` be a representation of a group $`G` on a module $`W` over a commutative semiring $`A`
with an involution, $`K` a subgroup of $`G` and $`B` a $`\rho`-invariant sesquilinear form on $`W`.
On the $`K`-invariant vectors $`x`, $`y`, pairing the double coset operator $`[K g K]` with $`B` in
either variable gives $`[K : K \cap g K g^{-1}]` times the pairing with the translate by $`g`
({forward}`Representation.sesqForm_doubleCosetOperator_left`,
{forward}`Representation.sesqForm_doubleCosetOperator_right`), as pairing with a $`K`-invariant
vector is a $`K`-invariant additive map ({name}`Representation.map_doubleCosetOperator_apply`).
Hence $`[K g K]` and $`[K g^{-1} K]` are adjoint on $`W^K` when $`[K : K \cap g K g^{-1}]` and
$`[K : K \cap g^{-1} K g]` are equal: when $`K g K` and $`K g^{-1} K` are unions of the same finite
number of left cosets of $`K`, or both of infinitely many
({forward}`Representation.sesqForm_doubleCosetOperator_left_eq_right_inv`). For a unitary
representation $`B` is the inner product.

## Main results

* {forward}`Representation.sesqForm_doubleCosetOperator_left`,
  {forward}`Representation.sesqForm_doubleCosetOperator_right`: $`B([K g K] x, y)` and
  $`B(x, [K g K] y)`.
* {forward}`Representation.sesqForm_doubleCosetOperator_left_eq_right_inv`: adjointness of
  $`[K g K]` and $`[K g^{-1} K]`.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press, 1971, ch. 3.

The statements follow grh-lean ({url}`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright
2026 Anthropic PBC),
[Lib/Adelic/TraceFormula/LineStabiliser.lean](https://github.com/lsernau/grh-lean/blob/main/Lib/Adelic/TraceFormula/LineStabiliser.lean)
(the source's lemma New.inner\_lineRaise).
-/

public section

open scoped Pointwise

namespace Representation

variable {A G W : Type*} [CommSemiring A] [Group G] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G W} {K : Subgroup G} {g : G}

variable [StarRing A] {B : W →ₗ⋆[A] W →ₗ[A] A}

/-- For a {lean}`ρ`-invariant sesquilinear form {lean}`B` and {lean}`K`-invariant vectors {lean}`x`,
{lean}`y`, pairing the double coset operator $`[K g K]` in the first variable:
$`B([K g K] x, y) = [K : K \cap g K g^{-1}] \bullet B(g x, y)`. -/
theorem sesqForm_doubleCosetOperator_left (hB : ρ.IsInvariantSesqForm B) {x y : W}
    (hx : x ∈ weightSpace (ρ.comp K.subtype) 1) (hy : y ∈ weightSpace (ρ.comp K.subtype) 1) :
    B (ρ.doubleCosetOperator K g x) y = (ConjAct.toConjAct g • K).relIndex K • B (ρ g x) y := by
  refine map_doubleCosetOperator_apply (B.flip y).toAddMonoidHom (fun k hk ↦ ?_) hx
  have hyk : ρ k y = y := by simpa using mem_weightSpace.1 hy ⟨k, hk⟩
  simpa [hyk] using hB.apply k (ρ g x) y

/-- For a {lean}`ρ`-invariant sesquilinear form {lean}`B` and {lean}`K`-invariant vectors {lean}`x`,
{lean}`y`, pairing the double coset operator $`[K g K]` in the second variable:
$`B(x, [K g K] y) = [K : K \cap g K g^{-1}] \bullet B(x, g y)`. -/
theorem sesqForm_doubleCosetOperator_right (hB : ρ.IsInvariantSesqForm B) {x y : W}
    (hx : x ∈ weightSpace (ρ.comp K.subtype) 1) (hy : y ∈ weightSpace (ρ.comp K.subtype) 1) :
    B x (ρ.doubleCosetOperator K g y) = (ConjAct.toConjAct g • K).relIndex K • B x (ρ g y) := by
  refine map_doubleCosetOperator_apply (B x).toAddMonoidHom (fun k hk ↦ ?_) hy
  have hxk : ρ k x = x := by simpa using mem_weightSpace.1 hx ⟨k, hk⟩
  simpa [hxk] using hB.apply k x (ρ g y)

/-- *Adjointness of $`[K g K]` and $`[K g^{-1} K]`.* If $`[K : K \cap g K g^{-1}]` and
$`[K : K \cap g^{-1} K g]` are equal, that is $`K g K` and $`K g^{-1} K` are unions of the same
finite number of left cosets of {lean}`K` or both of infinitely many (the index of infinite index
being $`0`), then for every {lean}`ρ`-invariant sesquilinear form {lean}`B` the double coset
operators $`[K g K]` and $`[K g^{-1} K]` are adjoint on the {lean}`K`-invariant vectors:
$`B([K g K] x, y) = B(x, [K g^{-1} K] y)`. For a unitary representation {lean}`B` is the inner
product.
-/
theorem sesqForm_doubleCosetOperator_left_eq_right_inv (hB : ρ.IsInvariantSesqForm B)
    (hdeg : (ConjAct.toConjAct g⁻¹ • K).relIndex K = (ConjAct.toConjAct g • K).relIndex K)
    {x y : W} (hx : x ∈ weightSpace (ρ.comp K.subtype) 1)
    (hy : y ∈ weightSpace (ρ.comp K.subtype) 1) :
    B (ρ.doubleCosetOperator K g x) y = B x (ρ.doubleCosetOperator K g⁻¹ y) := by
  rw [sesqForm_doubleCosetOperator_left hB hx hy, sesqForm_doubleCosetOperator_right hB hx hy,
    hdeg, ← hB.apply g x, self_inv_apply]

end Representation
