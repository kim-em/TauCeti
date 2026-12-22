/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# The conormal sequence of a short exact sequence of affine groups

For a morphism $`p : O(Q) \longrightarrow O(G)` of commutative Hopf algebras, the scheme-theoretic
kernel of $`G \to Q` is cut out by the kernel Hopf ideal $`O(G) \cdot p(O(Q)^+)`. Its conormal space
at the identity, the image of this ideal in $`\omega_G = (\ker \varepsilon)/(\ker \varepsilon)^2`,
is the image of the cotangent map $`\omega_Q \to \omega_G`. Consequently a short exact sequence
$`1 \to N \to G \to Q \to 1` of affine groups gives a right exact sequence of cotangent spaces at
the identity

$`\omega_Q \to \omega_G \to \omega_N \to 0`

over an arbitrary commutative base ring. Faithful flatness of $`G \to Q` is not used. The first map
is not injective in general: for $`1 \to \mu_p \to \mu_{p^2} \to \mu_p \to 1` over $`\mathbb{F}_p`
it is zero, while $`\omega_{\mu_p} \cong \mathbb{F}_p`.

This is the cotangent-space form of
{name (scope := "TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent")}`TauCeti.CommHopfAlgCat.kernelLieEquiv`,
which identifies the Lie algebra of the kernel with the kernel of the differential. Over a general
base ring the cotangent statement is the stronger one, since dualizing loses torsion: for a finite
flat group over a domain whose fraction field has characteristic zero, such as the ring of integers
$`O_K` of Fargues's theory, the generic fibre is étale, so $`\omega_G` is a torsion module and its
$`R`-dual vanishes. Over a domain of characteristic $`p` this fails: $`\omega_{\mu_p}` is free of
rank one.

## Main results

* {forward}`CommHopfAlgCat.Hom.conormalSubspace_kernelHopfIdeal`: the conormal space of the kernel
  is the image of $`\omega_Q \to \omega_G`.
* {forward}`TauCeti.CommHopfAlgCat.IsShortExact.exact_cotangentSpaceMap`: exactness of
  $`\omega_Q \to \omega_G \to \omega_N` for a short exact sequence; the second map is surjective by
  {name}`TauCeti.Bialgebra.cotangentSpaceMap_surjective`.

## References

* L. Fargues, _La filtration de Harder–Narasimhan des schémas en groupes finis et plats_,
  J. reine angew. Math. 645 (2010), 1–39, §2.
* J. S. Milne, _Algebraic Groups_ (2017), §5.c (exact sequences) and Proposition 4.1 (kernels).
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u v

variable {R : Type u} [CommRing R] {Q G N : _root_.CommHopfAlgCat.{v} R}

/-- The conormal space at the identity of the kernel of $`G \to Q`, cut out by the kernel Hopf ideal
of $`p : O(Q) \longrightarrow O(G)`, is the image of the cotangent map $`\omega_Q \to \omega_G`. -/
theorem _root_.CommHopfAlgCat.Hom.conormalSubspace_kernelHopfIdeal (p : Q ⟶ G) :
    HopfIdeal.conormalSubspace (kernelHopfIdeal p) =
      LinearMap.range (Bialgebra.cotangentSpaceMap p.hom) := by
  rw [p.hom.range_cotangentSpaceMap]
  ext x
  rw [HopfIdeal.mem_conormalSubspace_iff, Submodule.mem_map, kernelHopfIdeal_toIdeal,
    HopfIdeal.augmentation_toIdeal]
  simp only [Submodule.restrictScalars_mem]

/-- *Right exactness of the conormal sequence.* For a short exact sequence
$`1 \to N \to G \to Q \to 1` of affine groups, with coordinate morphisms
$`p : O(Q) \longrightarrow O(G)` and $`i : O(G) \longrightarrow O(N)`, the cotangent spaces at the
identity form an exact sequence $`\omega_Q \to \omega_G \to \omega_N`. The second map is surjective
({name}`TauCeti.Bialgebra.cotangentSpaceMap_surjective` applied to {name}`IsShortExact.surjective`),
while the first need not be injective. -/
theorem IsShortExact.exact_cotangentSpaceMap {p : Q ⟶ G} {i : G ⟶ N} (h : IsShortExact p i) :
    Function.Exact (Bialgebra.cotangentSpaceMap p.hom) (Bialgebra.cotangentSpaceMap i.hom) :=
  Bialgebra.exact_cotangentSpaceMap h.surjective
    (h.ker_eq.trans (by rw [kernelHopfIdeal_toIdeal, HopfIdeal.augmentation_toIdeal]))

end TauCeti.CommHopfAlgCat
