/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Weyl.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weyl conjugates of integrally acting elements

Let $`U_{\mathbb{Z}} = \operatorname{kostantForm}(e, h)` act on a rational vector space $`V` through
$`\rho` and preserve an additive subgroup $`M \le V`, and let $`(h_0, e_i, e_j)` be an $`sl_2`
triple of the Lie algebra $`L` whose raising and lowering elements act nilpotently, both on $`L` and
on $`V`. Its Weyl automorphism $`w = \exp(ad(e_i)) \circ \exp(ad(-e_j)) \circ \exp(ad(e_i))` of $`L`
and Chevalley's Weyl element $`n = x_i(1) x_j(-1) x_i(1)` of the lattice are related, for _every_
$`x \in L`, by

```
ρ(w x) = n ρ(x) n⁻¹.
```

Since $`n` and $`n^{-1}` preserve $`M`, the divided power
$`\rho(w x)^{(k)} = n \rho(x)^{(k)} n^{-1}` preserves $`M` whenever $`\rho(x)^{(k)}` does. Then over
every commutative ring of points the truncated exponentials $`u \mapsto \sum_k u^k \rho(x)^{(k)}` of
the two elements are conjugate (both are $`0` if $`\rho(x)` is not nilpotent, and one-parameter
subgroups if it is):

```
n x_x(u) n⁻¹ = x_{w x}(u).
```

These are the statements that produce root subgroups at non-simple roots. A root vector
$`e_{\gamma}` of a Chevalley system is, up to sign, the image of a simple root vector under a
product of Weyl automorphisms of simple roots (Steinberg, Chapter 3). Combined with that
description, stability of divided-power actions under negation
({name}`TauCeti.Associative.dividedPower_neg_smul_mem`) and under each Weyl automorphism
({forward}`TauCeti.UniversalEnvelopingAlgebra.dividedPower_weylAut_smul_mem`) shows that
$`e_{\gamma}` acts on every Kostant-stable lattice with integral divided powers, and the conjugation
formula expresses the root subgroup of $`e_{\gamma}` through the simple ones and the Weyl elements.

Only the generic Weyl-element identity of
{module}`TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Weyl.Basic` is used; the
triple need not be the image of an $`sl_2` triple in $`V`, and $`x` need not be a root vector. The
identities hold over every ring of points, in particular in characteristics two and three.

## Main results

* {forward}`TauCeti.UniversalEnvelopingAlgebra.apply_ι_weylAut_eq_weylUnit_conj`: the action of
  $`w x` is the conjugate of the action of $`x` by the Weyl element.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.dividedPower_weylAut_smul_mem`: a divided power of
  $`w x` preserves $`M` whenever the same divided power of $`x` does.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.kostantWeylPoints_conj_baseChangeExp_weylAut`: on
  points, conjugating the truncated exponential of $`x` by the Weyl element gives that of $`w x`;
  for a nilpotently acting $`x` these are one-parameter subgroups.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, AMS University Lecture Series 66 (2016),
  Chapter 3.
* R. W. Carter, _Simple Groups of Lie Type_, §6.4.
-/

public section

open TensorProduct LieAlgebra

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L]
variable {ι : Type w} {κ : Type*}
variable {V : Type v} [AddCommGroup V] [Module ℚ V]

variable (e : ι → L) (h : κ → L)
variable (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V)
variable (M : AddSubgroup V)
variable (hM : ∀ u ∈ kostantForm e h, ∀ v ∈ M, ρ u v ∈ M)
variable {i j : ι} {h₀ : L}
variable (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
variable (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
variable (t : IsSl2Triple h₀ (e i) (e j))
variable (hai : ∀ y, ∃ k, ((ad ℚ L (e i)) ^ k) y = 0)
  (haj : ∀ y, ∃ k, ((ad ℚ L (e j)) ^ k) y = 0)

/-- *The Weyl element conjugates the action of {lean}`x` to that of its Weyl transform.* For the
Weyl automorphism $`w` of an $`sl_2` triple $`(h_0, e_i, e_j)` of {lean}`L` and every $`x \in L`,
$`\rho(w x) = n \rho(x) n^{-1}`, where
$`n = \exp \rho(e_i) \cdot \exp (-\rho(e_j)) \cdot \exp \rho(e_i)` is the Weyl element of the
Kostant root pair. -/
theorem apply_ι_weylAut_eq_weylUnit_conj (x : L) :
    ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (weylAut t hai haj x)) =
      ((weylUnit hi hj : (Module.End ℚ V)ˣ) : Module.End ℚ V) *
        ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ x) *
          (((weylUnit hi hj)⁻¹ : (Module.End ℚ V)ˣ) : Module.End ℚ V) :=
  (ρ.toLieHom.comp (_root_.UniversalEnvelopingAlgebra.ι ℚ)).map_weylAut_eq_weylUnit_conj t hai
    haj hi hj x

include hM hi hj

/-- *Weyl transforms of integrally acting elements act integrally.* If the {lean}`n`-th divided
power of $`\rho(x)` preserves the Kostant-stable subgroup {lean}`M`, then so does the {lean}`n`-th
divided power of $`\rho(w x)`, for the Weyl automorphism $`w` of an $`sl_2` triple
$`(h_0, e_i, e_j)` of {lean}`L`: it is the conjugate of that of $`\rho(x)` by the Weyl element,
which preserves {lean}`M` together with its inverse. -/
theorem dividedPower_weylAut_smul_mem {x : L} (n : ℕ)
    (hx : ∀ v ∈ M,
      Associative.dividedPower n (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ x)) • v ∈ M) :
    ∀ v ∈ M, Associative.dividedPower n
      (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (weylAut t hai haj x))) • v ∈ M := by
  rw [apply_ι_weylAut_eq_weylUnit_conj e ρ hi hj t hai haj x]
  exact Associative.dividedPower_conj_smul_mem _ (M : Set V) _
    (fun _ hv => weylUnit_smul_mem e h ρ M hM hi hj hv)
    (fun _ hv => inv_weylUnit_smul_mem e h ρ M hM hi hj hv) n hx

variable {A : Type*} [CommRing A] [Algebra ℤ A]

/-- *Conjugating a truncated exponential by the Weyl element.* Over every ring of points,
$`n x_x(u) n^{-1} = x_{w x}(u)` for an element {lean}`x` of {lean}`L` with divided powers of
$`\rho(x)` preserving {lean}`M`, where $`x_y(u) = \sum_k u^k \rho(y)^{(k)}` is the truncated
exponential ({name}`baseChangeExp`) and $`w` is the Weyl automorphism of the $`sl_2` triple
$`(h_0, e_i, e_j)` of {lean}`L`. If $`\rho(x)` is not nilpotent, then neither is $`\rho(w x)`, and
both exponentials are $`0`; when $`\rho(x)` is nilpotent they are one-parameter subgroups.

For $`x = e_i` this recovers $`n x_i(u) n^{-1} = x_j(-u)`
({name}`TauCeti.UniversalEnvelopingAlgebra.kostantWeylPoints_conj_baseChangeExp`), since
$`w e_i = -e_j`. -/
theorem kostantWeylPoints_conj_baseChangeExp_weylAut {x : L}
    (hx : ∀ n, ∀ v ∈ M,
      Associative.dividedPower n (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ x)) • v ∈ M)
    (u : A) :
    (kostantWeylPoints e h ρ M hM hi hj A).toLinearMap *
          baseChangeExp (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ x)) M hx u *
        (kostantWeylPoints e h ρ M hM hi hj A).symm.toLinearMap =
      baseChangeExp (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (weylAut t hai haj x))) M
        (fun n => dividedPower_weylAut_smul_mem e h ρ M hM hi hj t hai haj n (hx n)) u := by
  rw [kostantWeylPoints_toLinearMap, kostantWeylPoints_symm_toLinearMap,
    kostantWeylRestrict_eq_integralUnitRestrict,
    baseChange_integralUnitRestrict_conj_baseChangeExp (R := A) _ M _ _ _ _ u]
  exact baseChangeExp_congr (apply_ι_weylAut_eq_weylUnit_conj e ρ hi hj t hai haj x).symm M _ _ u

end TauCeti.UniversalEnvelopingAlgebra
