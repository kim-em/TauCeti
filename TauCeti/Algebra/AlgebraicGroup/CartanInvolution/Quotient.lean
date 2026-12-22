/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CartanInvolution
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.Topology.Algebra.PointTopology.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Cartan involutions of stable closed subgroups

Let $`\theta` be an automorphism of a real affine group scheme $`H`, and let $`G \subseteq H` be a
closed subgroup, cut out by a Hopf ideal $`I` of the coordinate Hopf algebra, which $`\theta` maps
onto itself. Then $`\theta` restricts to an automorphism $`\theta_G` of $`G`, given on coordinates
by the automorphism of $`H / I` induced by $`\theta`
({name}`TauCeti.CommHopfAlgCat.quotientIsoOfComapEq`).

A complex point of $`G` is twisted-real for $`\theta_G` exactly when, viewed as a complex point of
$`H`, it is twisted-real for $`\theta`. So the twisted real points of $`\theta_G` are those twisted
real points of $`\theta` that vanish on $`I`: a closed subset of the twisted real points of
$`\theta`. Hence if $`\theta` is a Cartan involution of $`H`, then $`\theta_G` is a Cartan
involution of $`G`.

## Main results

* {forward}`TauCeti.mem_twistedRealPoints_quotientIsoOfComapEq_iff`: a complex point of $`G` is
  twisted-real for $`\theta_G` exactly when its composite with the quotient map is twisted-real for
  $`\theta`.
* {forward}`TauCeti.IsCartanInvolution.quotient`: a Cartan involution of $`H` restricts to a Cartan
  involution of every closed subgroup that it maps onto itself.

## References

* J. S. Milne, _Introduction to Shimura varieties_, notes, version of 16 September 2017, §1,
  definition (9) and Example 1.17(b), p. 15.
-/

public section

open CategoryTheory

namespace TauCeti

universe v


variable {H : _root_.CommHopfAlgCat.{v} ℝ} {θ : H ≅ H} {I : HopfIdeal ℝ H}

/-- *Twisted real points of a stable closed subgroup.* A complex point {lean}`p` of the closed
subgroup cut out by a {lean}`θ`-stable Hopf ideal {lean}`I` is twisted-real for the restriction of
{lean}`θ` exactly when, viewed as the complex point $`p \circ (H \to H / I)` of {lean}`H`, it is
twisted-real for {lean}`θ`. -/
theorem mem_twistedRealPoints_quotientIsoOfComapEq_iff
    (hI : I.comapOfSurjective θ.hom.hom (ConcreteCategory.bijective_of_isIso θ.hom).2 = I)
    (p : H ⧸ I.toIdeal →ₐ[ℝ] ℂ) :
    p ∈ twistedRealPoints (CommHopfAlgCat.quotientIsoOfComapEq θ I hI) ↔
      p.comp (Ideal.Quotient.mkₐ ℝ I.toIdeal) ∈ twistedRealPoints θ := by
  refine mem_twistedRealPoints_iff_comp_of_surjective
    (Ideal.Quotient.mkₐ_surjective ℝ _) fun x ↦ ?_
  simpa only [Ideal.Quotient.mkₐ_eq_mk] using
    CommHopfAlgCat.quotientIsoOfComapEq_hom_mk θ I hI x

open scoped PointTopology in
/-- *A Cartan involution restricts to a Cartan involution of every stable closed subgroup.* If
{lean}`θ` is a Cartan involution of {lean}`H` and the closed subgroup $`G` cut out by the Hopf ideal
{lean}`I` is mapped onto itself by {lean}`θ`, then the automorphism of $`G` induced by {lean}`θ` is
a Cartan involution: its twisted real points are the twisted real points of {lean}`θ` lying in $`G`,
a closed subset of a compact set. -/
theorem IsCartanInvolution.quotient (hθ : IsCartanInvolution θ)
    (hI : I.comapOfSurjective θ.hom.hom (ConcreteCategory.bijective_of_isIso θ.hom).2 = I) :
    IsCartanInvolution (CommHopfAlgCat.quotientIsoOfComapEq θ I hI) := by
  refine isCartanInvolution_iff_isCompact.mpr
    ⟨CommHopfAlgCat.quotientIsoOfComapEq_hom_comp_self hθ.hom_comp_self I hI, ?_⟩
  -- The complex points of `G` form a closed subspace of those of `H`.
  have : twistedRealPoints (CommHopfAlgCat.quotientIsoOfComapEq θ I hI) =
      (fun p ↦ p.comp (Ideal.Quotient.mkₐ ℝ I.toIdeal)) ⁻¹' twistedRealPoints θ :=
    Set.ext (mem_twistedRealPoints_quotientIsoOfComapEq_iff hI)
  rw [this]
  exact (PointTopology.isClosedEmbedding_comap_of_surjective _
    (Ideal.Quotient.mkₐ_surjective ℝ _)).isCompact_preimage
      (isCartanInvolution_iff_isCompact.mp hθ).2

end TauCeti
