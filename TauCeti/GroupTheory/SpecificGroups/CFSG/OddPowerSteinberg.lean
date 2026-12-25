/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.IterateOneParameter
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Closure
public import TauCeti.GroupTheory.SpecificGroups.CFSG.HalfFrobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# The odd power of a half-Frobenius on a group

The Steinberg endomorphism of a Suzuki, Ree or Tits group is not a Frobenius but an odd power of a
_half-Frobenius_: an endomorphism $`\tau` of the ambient group whose square is the prime-field
Frobenius $`\varphi`. A {name}`TauCeti.SuzukiReeIndex` records the exponent of that power, its field
exponent $`2 \cdot m + 1` with $`m` the {name}`TauCeti.SuzukiReeIndex.halfExponent`, so the
Steinberg endomorphism of such a branch is $`\tau^{2 \cdot m + 1}`.

Everything that passes from $`\tau` to that odd power is independent of the carrier the branch is
built on. This file states it once, for an arbitrary $`G` with a multiplication and a unit, an
arbitrary $`\tau` in {name}`Monoid.End` $`G` and an arbitrary $`\varphi` in {name}`Monoid.End` $`G`
with $`\tau \circ \tau = \varphi`:

```
τ ^ (2m+1) (τ ^ (2m+1) g) = φ ^ (2m+1) g,        τ (τ ^ (2m+1) g) = φ ^ (m+1) g.
```

The first is the relation $`\operatorname{steinberg}^2 = \operatorname{Frob}_q` that names the field
order of the finite group, the $`q`-power Frobenius being the $`(2m+1)`-st power of the prime-field
one; the second is the half-step between two such relations.

Beside them is the action of the odd power on a numbered family of one-parameter maps. A
half-Frobenius exchanges the long and short simple root subgroups of its carrier, raising the
parameter of the $`i`-th one to the $`e_i`-th power. Its square then fixes each of them and raises
the parameter to the $`p`-th power, which follows from the index data
({name}`TauCeti.SuzukiReeIndex.lengthPerm_lengthPerm` and
{name}`TauCeti.SuzukiReeIndex.exponent_mul_exponent_lengthPerm`) and need not be supplied. The odd
power therefore moves the family exactly once, and

```
τ ^ (2m+1) (x_i(t)) = x_{σ i}(t ^ (p ^ m * e_i)),
```

where $`\sigma` and $`e_i` are read off the index itself, as
{name}`TauCeti.SuzukiReeIndex.lengthPerm` and {name}`TauCeti.SuzukiReeIndex.exponent`, and $`p` is
its defining characteristic. The family equation needs only the half-Frobenius action on the family,
so a branch supplies that action on its carrier's root subgroups and reads the Steinberg equation
off.

Nothing here constructs a half-Frobenius, and nothing asserts that one exists on a given carrier
or that it is unique; $`\tau` is a bare endomorphism throughout.

## Main results

* {forward}`TauCeti.SuzukiReeIndex.pow_fieldExponent_pow_fieldExponent`: the odd power of a
  half-Frobenius squares to the same power of the square of the half-Frobenius.
* {forward}`TauCeti.SuzukiReeIndex.apply_pow_fieldExponent`: one further application of the
  half-Frobenius gives the $`(m+1)`-st power of its square.
* {forward}`TauCeti.SuzukiReeIndex.pow_fieldExponent_apply_pow`: the odd power on a one-parameter
  map that the half-Frobenius carries to a second one.
* {forward}`TauCeti.SuzukiReeIndex.pow_fieldExponent_apply_lengthPerm`: the same equation on a
  family of one-parameter maps numbered by the simple roots, against the index's own length
  permutation and exponents.

## References

* R. W. Carter, _Simple Groups of Lie Type_, §§12--13.
* R. Steinberg, _Endomorphisms of linear algebraic groups_, Memoirs AMS *80* (1968), §11.
-/

public section

namespace TauCeti.SuzukiReeIndex

variable {G : Type*} [MulOneClass G] {A : Type*} [Monoid A] (e : SuzukiReeIndex)

/-- *The odd power of a half-Frobenius squares to the same power of its square.* If
$`\tau \circ \tau = \varphi` then $`\tau^{2m+1}` composed with itself is $`\varphi^{2m+1}`, which on
a Suzuki--Ree branch is the $`q`-power Frobenius. -/
theorem pow_fieldExponent_pow_fieldExponent {τ φ : Monoid.End G} (hsq : ∀ g, τ (τ g) = φ g)
    (g : G) :
    (τ ^ e.val.fieldExponent) ((τ ^ e.val.fieldExponent) g) = (φ ^ e.val.fieldExponent) g := by
  rw [Monoid.End.coe_pow (M := G) τ, Monoid.End.coe_pow (M := G) φ]
  exact iterate_iterate_apply hsq e.val.fieldExponent g

/-- *One further half-Frobenius after the odd power gives the $`(m+1)`-st power of its square.*
The exponent $`2m+1` becomes the even number $`2(m+1)`, which halves. -/
theorem apply_pow_fieldExponent {τ φ : Monoid.End G} (hsq : ∀ g, τ (τ g) = φ g) (g : G) :
    τ ((τ ^ e.val.fieldExponent) g) = (φ ^ (e.halfExponent + 1)) g := by
  rw [Monoid.End.coe_pow (M := G) τ, Monoid.End.coe_pow (M := G) φ,
    e.fieldExponent_eq_two_mul_halfExponent_add_one]
  exact apply_iterate_two_mul_add_one hsq e.halfExponent g

/-- *The odd power of a half-Frobenius on a one-parameter map.* Let {lean}`τ` carry the
one-parameter map {lean}`x` to the one-parameter map {lean}`y`, raising the parameter to its
{lean}`c`-th power, and let $`\tau \circ \tau` raise the parameter of {lean}`y` to the $`p`-th power
for $`p` the defining characteristic of the index. Then $`\tau^{2m+1}` carries {lean}`x` to
{lean}`y` and raises the parameter to its $`(p^m \cdot c)`-th power: the passage from {lean}`x` to
{lean}`y` happens exactly once however large $`m` is. -/
theorem pow_fieldExponent_apply_pow {τ : Monoid.End G} {x y : A → G} {c : ℕ}
    (hxy : ∀ t, τ (x t) = y (t ^ c))
    (hyy : ∀ t, τ (τ (y t)) = y (t ^ e.val.characteristic)) (t : A) :
    (τ ^ e.val.fieldExponent) (x t) = y (t ^ (e.val.characteristic ^ e.halfExponent * c)) := by
  rw [Monoid.End.coe_pow (M := G) τ, e.fieldExponent_eq_two_mul_halfExponent_add_one]
  exact iterate_two_mul_add_one_apply_pow hxy hyy e.halfExponent t

/-- *The odd power of a half-Frobenius on a numbered family of one-parameter maps.* This is the
Steinberg equation of a Suzuki--Ree branch on its numbered simple root subgroups: the length
permutation of the index exchanges the numbers exactly as the half-Frobenius does, and the odd
power multiplies the pinned exponent of the half-Frobenius by the remaining even power $`p^m` of
the characteristic. -/
theorem pow_fieldExponent_apply_lengthPerm {τ : Monoid.End G}
    {x : Fin e.val.rank → Multiplicative e.val.Closure → G}
    (hτ : ∀ i u, τ (x i u) =
      x (e.lengthPerm i) (Multiplicative.ofAdd (Multiplicative.toAdd u ^ e.exponent i)))
    (i : Fin e.val.rank) (u : Multiplicative e.val.Closure) :
    (τ ^ e.val.fieldExponent) (x i u) =
      x (e.lengthPerm i) (Multiplicative.ofAdd (Multiplicative.toAdd u ^
        (e.val.characteristic ^ e.halfExponent * e.exponent i))) :=
  e.pow_fieldExponent_apply_pow
    (x := fun a => x i (Multiplicative.ofAdd a))
    (y := fun a => x (e.lengthPerm i) (Multiplicative.ofAdd a))
    (fun a => hτ i (Multiplicative.ofAdd a))
    (fun a => by
      simp only [hτ, toAdd_ofAdd, lengthPerm_lengthPerm, ← pow_mul]
      rw [mul_comm, exponent_mul_exponent_lengthPerm])
    (Multiplicative.toAdd u)

end TauCeti.SuzukiReeIndex
