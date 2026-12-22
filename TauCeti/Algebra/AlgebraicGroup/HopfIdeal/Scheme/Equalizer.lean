/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Equalizer
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The equalizer of two homomorphisms of affine group schemes

Two morphisms $`f g : H \longrightarrow K` of commutative Hopf algebras are, contravariantly, two
homomorphisms $`\operatorname{Spec} K \longrightarrow \operatorname{Spec} H` of affine group
schemes. The quotient of $`K` by {name}`TauCeti.CommHopfAlgCat.equalizerHopfIdeal` represents the
closed subgroup scheme of $`\operatorname{Spec} K` on which the two agree, and this file records the
resulting cone.

{forward (full := TauCeti.CommHopfAlgCat.equalizerSpecι)}`equalizerSpecι` is a closed immersion
equalizing the two homomorphisms, and it is universal among homomorphisms of affine group schemes
into $`\operatorname{Spec} K` that do so: such a homomorphism factors through
{forward (full := TauCeti.CommHopfAlgCat.equalizerSpec)}`equalizerSpec` in exactly one way. The
factorization is the image under {name (full := AlgebraicGeometry.hopfSpec)}`hopfSpec` of the
coequalizer factorization on coordinate Hopf algebras, and its uniqueness comes from full
faithfulness of {name (full := AlgebraicGeometry.hopfSpec)}`hopfSpec` together with uniqueness of
that factorization.

## Main declarations

* {forward}`TauCeti.CommHopfAlgCat.equalizerSpec` and
  {forward}`TauCeti.CommHopfAlgCat.equalizerSpecι`: the equalizer as a closed subgroup scheme of
  $`\operatorname{Spec} K`, together with its closed immersion.
* {forward}`TauCeti.CommHopfAlgCat.equalizerSpecι_comp_hopfSpec_map`: the equalizing equation.
* {forward}`TauCeti.CommHopfAlgCat.liftEqualizerSpec`, with
  {forward}`TauCeti.CommHopfAlgCat.liftEqualizerSpec_comp_equalizerSpecι` and
  {forward}`TauCeti.CommHopfAlgCat.liftEqualizerSpec_unique`: the universal property of that cone
  among affine group schemes.
## References

The equalizer of two homomorphisms of group schemes is a closed subgroup scheme; see
{cite "milne2017"}[Milne, _Algebraic Groups_], §1.h, and Waterhouse, *Introduction to Affine Group
Schemes*, §15.3.
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

open CategoryTheory AlgebraicGeometry

namespace TauCeti

universe u

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {H K Y : _root_.CommHopfAlgCat.{u} R}

/-- The *equalizer group scheme* of two homomorphisms of affine group schemes: the closed
subgroup scheme of $`\operatorname{Spec} K` cut out by the equalizer Hopf ideal. -/
noncomputable abbrev equalizerSpec (f g : H ⟶ K) : Grp (Over (Spec (CommRingCat.of R))) :=
  quotientSpec K (equalizerHopfIdeal f g)

/-- The inclusion of the equalizer group scheme into $`\operatorname{Spec} K`. -/
noncomputable def equalizerSpecι (f g : H ⟶ K) :
    equalizerSpec f g ⟶ (hopfSpec (CommRingCat.of R)).obj (Opposite.op K) :=
  quotientSpecι K (equalizerHopfIdeal f g)

/-- {name}`equalizerSpecι` is the inclusion of the quotient by the equalizer Hopf ideal. -/
theorem equalizerSpecι_def (f g : H ⟶ K) :
    equalizerSpecι f g = quotientSpecι K (equalizerHopfIdeal f g) :=
  (rfl)

/-- The equalizer is a _closed_ subgroup scheme of $`\operatorname{Spec} K`. -/
instance isClosedImmersion_equalizerSpecι (f g : H ⟶ K) :
    IsClosedImmersion (equalizerSpecι f g).hom.hom.left := by
  rw [equalizerSpecι_def]
  infer_instance

/-- The equalizer group scheme equalizes the two homomorphisms of affine group schemes. -/
theorem equalizerSpecι_comp_hopfSpec_map (f g : H ⟶ K) :
    equalizerSpecι f g ≫ (hopfSpec (CommRingCat.of R)).map f.op =
      equalizerSpecι f g ≫ (hopfSpec (CommRingCat.of R)).map g.op := by
  rw [equalizerSpecι_def, quotientSpecι_def, ← Functor.map_comp, ← Functor.map_comp, ← op_comp,
    ← op_comp, comp_mkQuotient_equalizerHopfIdeal]

/-- A homomorphism of affine group schemes into $`\operatorname{Spec} K` that equalizes {lean}`f`
and {lean}`g` comes from a morphism of coordinate Hopf algebras coequalizing them. -/
private theorem comp_preimage_unop_eq (f g : H ⟶ K)
    (q : (hopfSpec (CommRingCat.of R)).obj (Opposite.op Y) ⟶
      (hopfSpec (CommRingCat.of R)).obj (Opposite.op K))
    (hq : q ≫ (hopfSpec (CommRingCat.of R)).map f.op =
      q ≫ (hopfSpec (CommRingCat.of R)).map g.op) :
    f ≫ ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage q).unop =
      g ≫ ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage q).unop := by
  refine Quiver.Hom.op_inj
    ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_injective ?_)
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, Quiver.Hom.op_unop,
    (hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage]
  exact hq

/-- The universal property of the equalizer: a homomorphism of affine group schemes into
$`\operatorname{Spec} K` equalizing {lean}`f` and {lean}`g` factors through the equalizer group
scheme. -/
noncomputable def liftEqualizerSpec (f g : H ⟶ K)
    (q : (hopfSpec (CommRingCat.of R)).obj (Opposite.op Y) ⟶
      (hopfSpec (CommRingCat.of R)).obj (Opposite.op K))
    (hq : q ≫ (hopfSpec (CommRingCat.of R)).map f.op =
      q ≫ (hopfSpec (CommRingCat.of R)).map g.op) :
    (hopfSpec (CommRingCat.of R)).obj (Opposite.op Y) ⟶ equalizerSpec f g :=
  (hopfSpec (CommRingCat.of R)).map
    (liftEqualizer (f := f) (g := g)
      ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage q).unop
      (comp_preimage_unop_eq f g q hq)).op

/-- The factorization law of the equalizer: {name}`liftEqualizerSpec` followed by the inclusion of
the equalizer is the original homomorphism. -/
@[simp]
theorem liftEqualizerSpec_comp_equalizerSpecι (f g : H ⟶ K)
    (q : (hopfSpec (CommRingCat.of R)).obj (Opposite.op Y) ⟶
      (hopfSpec (CommRingCat.of R)).obj (Opposite.op K))
    (hq : q ≫ (hopfSpec (CommRingCat.of R)).map f.op =
      q ≫ (hopfSpec (CommRingCat.of R)).map g.op) :
    liftEqualizerSpec f g q hq ≫ equalizerSpecι f g = q := by
  rw [liftEqualizerSpec, equalizerSpecι_def, quotientSpecι_def, ← Functor.map_comp, ← op_comp,
    mkQuotient_comp_liftEqualizer, Quiver.Hom.op_unop,
    (hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage]

/-- The uniqueness law of the equalizer: {name}`liftEqualizerSpec` is the only factorization of
{lean}`q` through the inclusion of the equalizer group scheme. -/
theorem liftEqualizerSpec_unique (f g : H ⟶ K)
    (q : (hopfSpec (CommRingCat.of R)).obj (Opposite.op Y) ⟶
      (hopfSpec (CommRingCat.of R)).obj (Opposite.op K))
    (hq : q ≫ (hopfSpec (CommRingCat.of R)).map f.op =
      q ≫ (hopfSpec (CommRingCat.of R)).map g.op)
    (m : (hopfSpec (CommRingCat.of R)).obj (Opposite.op Y) ⟶ equalizerSpec f g)
    (hm : m ≫ equalizerSpecι f g = q) :
    m = liftEqualizerSpec f g q hq := by
  have hn : mkQuotient K (equalizerHopfIdeal f g) ≫
      ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage m).unop =
      ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage q).unop := by
    refine Quiver.Hom.op_inj
      ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_injective ?_)
    rw [op_comp, Functor.map_comp, Quiver.Hom.op_unop, Quiver.Hom.op_unop,
      (hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage,
      (hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage, ← quotientSpecι_def,
      ← equalizerSpecι_def]
    exact hm
  have hpre : ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage m).unop =
      liftEqualizer ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage q).unop
        (comp_preimage_unop_eq f g q hq) :=
    liftEqualizer_unique _ _ _ hn
  rw [liftEqualizerSpec, ← hpre, Quiver.Hom.op_unop,
    (hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage]

end CommHopfAlgCat

end TauCeti
