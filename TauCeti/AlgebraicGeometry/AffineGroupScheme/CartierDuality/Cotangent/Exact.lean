/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Cotangent
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Cotangent
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariant differentials of an exact sequence of finite locally free groups

Let $`1 \to H' \to H \to H'' \to 1` be a short exact sequence of finite locally free commutative
group schemes over $`\operatorname{Spec} R`, that is, $`H \to H''` is faithfully flat and
$`H' \to H` identifies $`H'` with its scheme-theoretic kernel
({name}`TauCeti.CommHopfAlgCat.IsShortExact` on coordinate Hopf algebras). Then the conormal modules
$`\omega = \operatorname{cotangentSpaceFunctor}(R)` form a right exact sequence

$`\omega_{H''} \to \omega_H \to \omega_{H'} \to 0`.

Only $`H' = \ker(H \to H'')` is used, not the faithful flatness of $`H \to H''`. The first map is
not injective in general, so this is not a short exact sequence of modules: over $`\mathbb{F}_p`,
for $`1 \to \mu_p \to \mu_{p^2} \to \mu_p \to 1` the map $`\omega_{\mu_p} \to \omega_{\mu_{p^2}}` is
zero, although $`\omega_{\mu_p} \cong \mathbb{F}_p`.

## Main results

* {forward}`TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.exact_cotangentSpaceFunctor_map`:
  exactness of $`\omega_{H''} \to \omega_H \to \omega_{H'}`.
* {forward}`TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.cotangentSpaceFunctor_map_surjective`:
  surjectivity of $`\omega_H \to \omega_{H'}` for a closed immersion $`H' \to H`.

## References

* L. Fargues, _La filtration de Harder–Narasimhan des schémas en groupes finis et plats_,
  J. reine angew. Math. 645 (2010), 1–39, §2.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat

universe u

variable {R : Type u} [CommRing R]
  {H' H H'' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}

/-- *Invariant differentials of an exact sequence.* If $`i : H' \longrightarrow H` and
$`\pi : H \longrightarrow H''` form a short exact sequence $`1 \to H' \to H \to H'' \to 1` of finite
locally free commutative groups over $`\operatorname{Spec} R`, then
$`\omega_{H''} \to \omega_H \to \omega_{H'}` is exact. Together with
{forward}`cotangentSpaceFunctor_map_surjective` this is the right exact sequence
$`\omega_{H''} \to \omega_H \to \omega_{H'} \to 0`. Faithful flatness of {lean}`π` is not used; the
general form is {name}`TauCeti.Bialgebra.exact_cotangentSpaceMap`. -/
theorem exact_cotangentSpaceFunctor_map {i : H' ⟶ H} {π : H ⟶ H''}
    (h : CommHopfAlgCat.IsShortExact
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map π.op).hom
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map i.op).hom) :
    Function.Exact ((cotangentSpaceFunctor R).map π.op).hom
      ((cotangentSpaceFunctor R).map i.op).hom := by
  rw [cotangentSpaceFunctor_map_hom, cotangentSpaceFunctor_map_hom]
  exact h.exact_cotangentSpaceMap

/-- A closed immersion $`i : H' \longrightarrow H` of finite locally free commutative groups over
$`\operatorname{Spec} R`, one whose coordinate map is surjective, induces a surjection
$`\omega_H \to \omega_{H'}` of conormal modules. -/
theorem cotangentSpaceFunctor_map_surjective {i : H' ⟶ H}
    (hi : Function.Surjective
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map i.op).hom.hom) :
    Function.Surjective ((cotangentSpaceFunctor R).map i.op).hom := by
  rw [cotangentSpaceFunctor_map_hom]
  exact Bialgebra.cotangentSpaceMap_surjective hi

end TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
