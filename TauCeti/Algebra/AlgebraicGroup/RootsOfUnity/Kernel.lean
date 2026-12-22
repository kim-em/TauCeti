/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Inclusion
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\mu_n` is the kernel of the $`n`th power endomorphism of $`\mathbb{G}_m`

The group scheme of $`n`th roots of unity $`\mu_n = D(\mathbb{Z}/n)` sits inside the multiplicative
group $`\mathbb{G}_m = D(\mathbb{Z})` through the inclusion
{name}`TauCeti.RootsOfUnityGroup.inclusion`, the contravariant image of the quotient
$`\mathbb{Z} \twoheadrightarrow \mathbb{Z}/n`. On the other side,
{name}`TauCeti.DiagonalizableGroup.powEnd` applied to $`n` is the $`n`th power endomorphism
$`u \mapsto u^n` of $`\mathbb{G}_m`. This file identifies $`\mu_n` with the kernel of that
endomorphism: on every commutative $`R`-algebra $`A`, the image of $`\mu_n(A) \to \mathbb{G}_m(A)`
is exactly the set of points killed by the $`n`th power, so $`\mu_n` is the (scheme-theoretic)
kernel $`\ker(\mathbb{G}_m --u \mapsto u^n-\to \mathbb{G}_m)`.

The mechanism is the worked-example points dictionary. A point of
$`\mathbb{G}_m = D(\operatorname{Multiplicative}(\mathbb{Z}))` is determined by the unit it reads
off on the generator {lean}`Multiplicative.ofAdd 1`
({name (full := TauCeti.DiagonalizableGroup.pointsMulEquiv_ext)}`DiagonalizableGroup.pointsMulEquiv_ext`).
The $`n`th power endomorphism raises that unit to the $`n`th power
({name (full := TauCeti.DiagonalizableGroup.pointsMulEquiv_powEnd)}`DiagonalizableGroup.pointsMulEquiv_powEnd`),
while an included $`\mu_n`-point reads off the underlying unit of an $`n`th root of unity
({name (full := TauCeti.RootsOfUnityGroup.charOfPoint_inclusion_ofAdd_one)}`RootsOfUnityGroup.charOfPoint_inclusion_ofAdd_one`),
whose $`n`th power is $`1`. Conversely a $`\mathbb{G}_m`-point read off as a unit $`u` with
$`u^n = 1` is $`u \in \operatorname{rootsOfUnity}(n, A)`, hence the image of the $`\mu_n`-point
attached to it.

This assembles the $`\mu_n` inclusion {name}`TauCeti.RootsOfUnityGroup.inclusion` and the power
endomorphism {name}`TauCeti.DiagonalizableGroup.powEnd` of the character/cocharacter file into the
classical description of $`\mu_n` as a kernel.

## Main results

* {forward}`TauCeti.RootsOfUnityGroup.powEnd_comp_inclusion`: the $`n`th power endomorphism
  annihilates $`\mu_n`, i.e. $`\operatorname{powEnd}(n) \circ \operatorname{inclusion}(n)` is
  trivial.
* {forward}`TauCeti.RootsOfUnityGroup.mem_range_inclusion_iff`: a $`\mathbb{G}_m`-point lies in the
  image of the $`\mu_n` inclusion iff the $`n`th power endomorphism kills it.
* {forward}`TauCeti.RootsOfUnityGroup.range_inclusion`: as subgroups of the $`\mathbb{G}_m`-points,
  the image of $`\mu_n \hookrightarrow \mathbb{G}_m` is the kernel of the $`n`th power endomorphism
  of $`\mathbb{G}_m`.

## References

The $`\mu_n` inclusion and $`\mathbb{G}_m` points calculation are Tau Ceti's
{name}`TauCeti.RootsOfUnityGroup.inclusion` and {name}`TauCeti.RootsOfUnityGroup.pointsMulEquiv`;
the power endomorphism of $`\mathbb{G}_m` is {name}`TauCeti.DiagonalizableGroup.powEnd`. The
subgroup of $`n`th roots of unity and {name}`mem_rootsOfUnity` are Mathlib's
({module}`Mathlib.RingTheory.RootsOfUnity.Basic`), and the one-generator extensionality
{name}`MonoidHom.ext_mint` is from {module}`Mathlib.Data.Int.Cast.Lemmas`.
-/

public section

open WithConv

namespace TauCeti

namespace RootsOfUnityGroup

universe u v

variable {R : Type u} {A : Type v} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- *The {lean}`n`th power endomorphism of $`\mathbb{G}_m` annihilates $`\mu_n`.* Composing the
power endomorphism {lean}`DiagonalizableGroup.powEnd (R := R) (A := A) (n : ℤ)` after the inclusion
$`\mu_n \hookrightarrow \mathbb{G}_m` is the trivial homomorphism of group functors: every
$`\mu_n`-point maps to a root of unity, whose {lean}`n`th power is $`1`. -/
theorem powEnd_comp_inclusion (n : ℕ) :
    (DiagonalizableGroup.powEnd (R := R) (A := A) (n : ℤ)).comp (inclusion n) = 1 := by
  refine MonoidHom.ext fun f => ?_
  rw [MonoidHom.comp_apply, MonoidHom.one_apply]
  apply DiagonalizableGroup.pointsMulEquiv_ext
  rw [DiagonalizableGroup.pointsMulEquiv_powEnd, DiagonalizableGroup.pointsMulEquiv_apply,
    charOfPoint_inclusion_ofAdd_one, map_one, MonoidHom.one_apply, zpow_natCast]
  exact (mem_rootsOfUnity n _).mp (SetLike.coe_mem (pointsMulEquiv (R := R) (A := A) n f))

/-- The {lean}`n`th power endomorphism annihilates every $`\mu_n`-point, in element form. This is
not a {tactic}`simp` lemma: when the power-endomorphism API is also imported,
{name (scope := "TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.PowerEndomorphism")}`TauCeti.DiagonalizableGroup.powEnd_apply`
rewrites the left-hand side to {lean}`inclusion n f ^ n`, so the statement below is never in
{tactic}`simp`-normal form in that import context. -/
theorem powEnd_inclusion (n : ℕ)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    DiagonalizableGroup.powEnd (R := R) (A := A) (n : ℤ) (inclusion n f) = 1 := by
  have := DFunLike.congr_fun (powEnd_comp_inclusion (R := R) (A := A) n) f
  simpa using this

/-- *A $`\mathbb{G}_m`-point killed by the {lean}`n`th power lies in the image of $`\mu_n`.* If the
{lean}`n`th power endomorphism sends {lean}`g` to the identity, then {lean}`g` reads off a unit $`u`
with $`u^n = 1`, i.e. an {lean}`n`th root of unity, and {lean}`g` is the image of the $`\mu_n`-point
attached to it. -/
private theorem mem_range_inclusion (n : ℕ)
    {g : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)}
    (hg : DiagonalizableGroup.powEnd (R := R) (A := A) (n : ℤ) g = 1) :
    g ∈ MonoidHom.range (G := WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A))
      (N := WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A))
      (inclusion (R := R) (A := A) n) := by
  have hun : DiagonalizableGroup.pointsMulEquiv g (Multiplicative.ofAdd (1 : ℤ)) ^ n = 1 := by
    have h1 :
        DiagonalizableGroup.pointsMulEquiv g (Multiplicative.ofAdd (1 : ℤ)) ^ (n : ℤ) = 1 := by
      rw [← DiagonalizableGroup.pointsMulEquiv_powEnd, hg, map_one, MonoidHom.one_apply]
    rwa [zpow_natCast] at h1
  refine ⟨(pointsMulEquiv (R := R) (A := A) n).symm
      ⟨DiagonalizableGroup.pointsMulEquiv g (Multiplicative.ofAdd (1 : ℤ)),
        (mem_rootsOfUnity n _).mpr hun⟩, ?_⟩
  apply DiagonalizableGroup.pointsMulEquiv_ext
  rw [DiagonalizableGroup.pointsMulEquiv_apply, charOfPoint_inclusion_ofAdd_one,
    MulEquiv.apply_symm_apply]

/-- *Membership in the image of $`\mu_n \hookrightarrow \mathbb{G}_m`.* A $`\mathbb{G}_m`-point lies
in the image of the $`\mu_n` inclusion exactly when the {lean}`n`th power endomorphism kills it:
{lean}`g` comes from $`\mu_n` iff $`g^n = 1`. -/
theorem mem_range_inclusion_iff (n : ℕ)
    {g : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)} :
    g ∈ MonoidHom.range (G := WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A))
        (N := WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A))
        (inclusion (R := R) (A := A) n) ↔
      DiagonalizableGroup.powEnd (R := R) (A := A) (n : ℤ) g = 1 := by
  refine ⟨?_, mem_range_inclusion n⟩
  rintro ⟨f, rfl⟩
  exact powEnd_inclusion n f

/-- *$`\mu_n` is the kernel of the {lean}`n`th power endomorphism of $`\mathbb{G}_m`.* As subgroups
of the group of $`\mathbb{G}_m`-points, the image of the inclusion
$`\mu_n \hookrightarrow \mathbb{G}_m` equals the kernel of the {lean}`n`th power endomorphism
{lean}`DiagonalizableGroup.powEnd (R := R) (A := A) (n : ℤ)`: a $`\mathbb{G}_m`-point comes from
$`\mu_n` exactly when its {lean}`n`th power is trivial. This realizes
$`\mu_n = \ker(\mathbb{G}_m --u \mapsto u^n-\to \mathbb{G}_m)` on the functor of points. -/
theorem range_inclusion (n : ℕ) :
    MonoidHom.range (G := WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A))
        (N := WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A))
        (inclusion (R := R) (A := A) n) =
      MonoidHom.ker (G := WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A))
        (M := WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A))
        (DiagonalizableGroup.powEnd (R := R) (A := A) (n : ℤ)) := by
  ext g
  rw [MonoidHom.mem_ker, mem_range_inclusion_iff]

end RootsOfUnityGroup

end TauCeti
