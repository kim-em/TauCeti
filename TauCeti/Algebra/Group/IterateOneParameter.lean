/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import TauCeti.Logic.Function.Iterate
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterates of a self-map on one-parameter maps

A _one-parameter map_ into a type $`G`, with parameters in a monoid $`A`, is a map $`x : A \to G`,
and a self-map $`f` of $`G` _raises its parameter to the $`p`-th power_ when

$$`f(x(t)) = x(t^p)`

for every parameter $`t`, the power being taken in $`A`. This file records what the iterates of such
an $`f` do, and what the odd iterates of an $`f` do when only its square raises the parameter that
way, together with two bookkeeping identities for the iterates of a square root of a self-map,
which is the shape a Suzuki--Ree Steinberg endomorphism has:

```
f^[n] (x t)         = x (t ^ p ^ n),
f^[2 * n + 1] (x t) = y (t ^ (p ^ n * e)).
```

In the second equation $`f` is allowed to carry the one-parameter map $`x` to another one-parameter
map $`y` and to raise the parameter to its $`e`-th power, while $`f \circ f` is assumed to raise the
parameter of $`y` to the $`p`-th power without moving $`y`. An odd iterate is then $`f` once
followed by $`n` iterates of $`f \circ f`, so the passage from $`x` to $`y` happens exactly once
however large $`n` is.

The application is a Steinberg endomorphism of Suzuki--Ree type. There $`x` and $`y` are two of the
numbered simple root subgroups of an ambient group in characteristic $`p`, each a monoid
homomorphism from $`\operatorname{Multiplicative}(A)` to $`G`, read below as the one-parameter map
$`a \mapsto x(\operatorname{Multiplicative.ofAdd}(a))`; $`f` is the exceptional isogeny with
$`f \circ f = \operatorname{Frob}_p`, which exchanges the long and short simple roots and raises the
parameter to its first power on a long root and to its $`p`-th on a short one, and the odd iterate
{forward_lean}`f^[2 * n + 1]` is the Steinberg endomorphism whose fixed points are taken. None of
that structure is assumed below: $`G` is a bare type, $`x` and $`y` are bare maps into it, and $`A`
carries only the multiplication raising the parameters to powers.

## Main results

* {forward}`TauCeti.iterate_apply_pow`: the $`n`-th iterate of a map raising a parameter to its
  $`p`-th power raises that parameter to its $`p^n`-th power.
* {forward}`TauCeti.iterate_two_mul_add_one_apply_pow`: the odd iterates of a square root of such a
  map, on a one-parameter map it may carry to another.
* {forward}`TauCeti.iterate_iterate_apply` and {forward}`TauCeti.apply_iterate_two_mul_add_one`: the
  iterates of a square root of a self-map, in terms of the iterates of that self-map.

## References

* R. W. Carter, _Simple Groups of Lie Type_, §§12--13, for the Suzuki--Ree endomorphisms these
  equations are abstracted from.
* R. Steinberg, _Endomorphisms of linear algebraic groups_, Memoirs AMS *80* (1968), §11.
-/

public section

namespace TauCeti

variable {G : Type*} {A : Type*} [Monoid A]

/-- *The iterates of a map that raises a parameter to its {lean}`p`-th power.* If
{lean}`f (x t) = x (t ^ p)` for every parameter {lean}`t` of the one-parameter map {lean}`x`, then
{lean}`f^[n] (x t) = x (t ^ p ^ n)`. -/
theorem iterate_apply_pow {f : G → G} {x : A → G} {p : ℕ} (hf : ∀ t, f (x t) = x (t ^ p)) (n : ℕ)
    (t : A) : f^[n] (x t) = x (t ^ p ^ n) := by
  rw [← (Function.Semiconj.iterate_right (f := x) (ga := (· ^ p)) (gb := f)
    (fun s ↦ (hf s).symm) n).eq, pow_iterate]

/-- *The iterates of a square root of a self-map.* If $`f \circ f = g` then applying the
{lean}`n`-th iterate of {lean}`f` twice is the {lean}`n`-th iterate of {lean}`g`. -/
theorem iterate_iterate_apply {f g : G → G} (h : ∀ a, f (f a) = g a) (n : ℕ) (a : G) :
    f^[n] (f^[n] a) = g^[n] a := by
  rw [← Function.iterate_add_apply, ← Nat.two_mul, Function.iterate_mul,
    (Function.iterate_two f).trans (funext h)]

/-- *One further application of a square root of a self-map after an odd iterate.* If
$`f \circ f = g` then {lean}`f` after {lean}`f^[2 * n + 1]` is {lean}`g^[n + 1]`, the odd exponent
becoming the even one $`2 \cdot (n + 1)`. -/
theorem apply_iterate_two_mul_add_one {f g : G → G} (h : ∀ a, f (f a) = g a) (n : ℕ) (a : G) :
    f (f^[2 * n + 1] a) = g^[n + 1] a := by
  have hn : (2 * n + 1).succ = 2 * (n + 1) := by omega
  rw [← Function.iterate_succ_apply' f, hn, Function.iterate_mul,
    (Function.iterate_two f).trans (funext h)]

/-- *The odd iterates of a square root of a map that raises a parameter to its {lean}`p`-th power.*
Let {lean}`f` carry the one-parameter map {lean}`x` to the one-parameter map {lean}`y`, raising the
parameter to its {lean}`e`-th power, and let $`f \circ f` raise the parameter of {lean}`y` to its
{lean}`p`-th power without moving {lean}`y`. Then

```leanTerm
f^[2 * n + 1] (x t) = y (t ^ (p ^ n * e))
```
-/
theorem iterate_two_mul_add_one_apply_pow {f : G → G} {x y : A → G} {e p : ℕ}
    (hf : ∀ t, f (x t) = y (t ^ e)) (hsq : ∀ t, f (f (y t)) = y (t ^ p)) (n : ℕ) (t : A) :
    f^[2 * n + 1] (x t) = y (t ^ (p ^ n * e)) := by
  rw [Function.iterate_succ_apply, hf, Function.iterate_mul, Function.iterate_two,
    iterate_apply_pow (f := f ∘ f) hsq, ← pow_mul, Nat.mul_comm e]

end TauCeti
