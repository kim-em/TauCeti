/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Induced
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.LeadingMinor
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Transpose
import scripts.DocRoles

set_option doc.verso true

/-!
# The modules induced to $`\operatorname{GL}_n` from the lower triangular Borel subgroup

Let $`B^-` be the Borel subgroup of lower triangular matrices of $`\operatorname{GL}_n` over a
commutative ring $`R`, the weight parabolic of a strictly increasing ranking $`w` of the indices. An
integer vector $`d` gives the character $`\chi_d : b \mapsto \prod_i b_{ii}^{d_i}` of $`B^-`, and
the module induced from it is

```
∇(d) = {F ∈ O(GLₙ) | F(b g) = χ_d(b) F(g) for b in B⁻},
```

on which $`\operatorname{GL}_n` acts by right translation ({name}`GroupLike.leftWeightSubcomodule`;
it is the comodule induced from $`\chi_d` by {name}`TauCeti.Comodule.inducedGroupLikeHom`). Over a
nonzero ring and for a weakly decreasing $`d`, it is the module whose highest weight is $`d`, with
highest weight vector a product of leading principal minors
({name}`TauCeti.GeneralLinear.leadingMinorFunction`).

Composition with the transposition $`\tau(g) = g^T` is a linear equivalence from $`\nabla(d)` onto
the functions $`f` with $`f(g b) = \chi_d(b) f(g)` for $`b` in the subgroup $`B^+` of upper
triangular matrices ({forward}`TauCeti.GeneralLinear.leftWeightTransposeEquiv`). For an integer $`m`
with $`d_i + m \ge 0` for all $`i`, those are the functions $`p \cdot \det^{-m}` for $`p` a dual
Weyl polynomial of column degrees $`d + m`
({name}`TauCeti.GeneralLinear.UpperTriangular.dualWeylModuleEquiv`). The equivalence is not in
general a morphism of comodules for the translation actions on the two sides: it carries right
translation by $`a` to left translation by the inverse transpose of $`a`. This file transports the
module structure of those functions to $`\nabla(d)`, over every commutative ring $`R`:

* $`\nabla(d)` is zero unless $`d` is weakly decreasing, and when $`R` is nonzero it is nonzero
  exactly when $`d` is weakly decreasing;
* $`\nabla(d)` is a finitely generated free module, and when $`R` is nonzero the rank of
  $`\nabla(\lambda)` for a dominant weight $`\lambda` is the Weyl dimension of $`\lambda`.

In particular over a field $`\nabla(d)` is finite-dimensional, and it is nonzero exactly for the
dominant weights.

## Main declarations

All declarations below are in the TauCeti.GeneralLinear namespace.

* {forward (full := TauCeti.GeneralLinear.transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_weightGroupLike_iff)}`transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_weightGroupLike_iff`:
  $`F` lies in $`\nabla(d)` exactly when $`F \circ \tau` has right weight $`\chi_d` for the upper
  triangular subgroup.
* {forward (full := TauCeti.GeneralLinear.leftWeightTransposeEquiv)}`leftWeightTransposeEquiv`: the
  linear equivalence $`F \mapsto F \circ \tau` from $`\nabla(d)` onto the functions of right weight
  $`\chi_d` for the upper triangular subgroup.
* {forward (full := TauCeti.GeneralLinear.leftWeightSubcomodule_weightParabolicWeightGroupLike_eq_bot_of_not_antitone)}`leftWeightSubcomodule_weightParabolicWeightGroupLike_eq_bot_of_not_antitone`:
  $`\nabla(d)` is zero unless $`d` is weakly decreasing.
* {forward (full := TauCeti.GeneralLinear.leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot_iff)}`leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot_iff`:
  the dominance criterion.
* {forward (full := TauCeti.GeneralLinear.free_leftWeightSubcomodule_weightParabolicWeightGroupLike)}`free_leftWeightSubcomodule_weightParabolicWeightGroupLike`
  and
  {forward (full := TauCeti.GeneralLinear.finite_leftWeightSubcomodule_weightParabolicWeightGroupLike)}`finite_leftWeightSubcomodule_weightParabolicWeightGroupLike`:
  $`\nabla(d)` is free and finitely generated.
* {forward (full := TauCeti.GeneralLinear.finrank_leftWeightSubcomodule_weightParabolicWeightGroupLike)}`finrank_leftWeightSubcomodule_weightParabolicWeightGroupLike`:
  over a nonzero ring, the rank of $`\nabla(\lambda)` is the Weyl dimension of the dominant weight
  $`\lambda`.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., II.2.1 and Proposition II.2.6.
* J. S. Milne, _Algebraic Groups_ (2017), Definition 22.21 and Proposition 22.27.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] {n : ℕ} {α : Type*} [LinearOrder α] {w : Fin n → α}

variable {R} in
/-- *Transposition exchanges the modules induced from the two triangular Borel subgroups.* Let
$`B^-` be the Borel subgroup of lower triangular matrices of $`\operatorname{GL}_n`, the weight
parabolic of a strictly increasing ranking {lean}`w`, and let
$`\chi_d : b \mapsto \prod_i b_{ii}^{d_i}` for an integer vector {lean}`d`. A function {lean}`F` on
$`\operatorname{GL}_n` satisfies $`F(b g) = \chi_d(b) F(g)` for $`b` in $`B^-` exactly when
$`f = F \circ \tau`, for $`\tau` the transposition, satisfies $`f(g b) = \chi_d(b) f(g)` for upper
triangular $`b`. -/
theorem transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_weightGroupLike_iff
    (hw : StrictMono w) {d : Fin n → ℤ} {F : coordinateHopfAlgebra R n} :
    transposeCoordinateAlgEquiv R n F ∈
        (UpperTriangular.weightGroupLike R n d).rightWeightSubcomodule
          (UpperTriangular.coordinateMap R n).hom ↔
      F ∈ (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
        (weightParabolicCoordinateMap R w).hom.toCoalgHom := by
  -- The upper triangular subgroup is the weight parabolic of a strictly decreasing ranking, which
  -- is opposite to `w`.
  rw [UpperTriangular.weightGroupLike_eq_weightParabolicWeightGroupLike]
  exact transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_iff
    (fun i j ↦ by rw [hw.lt_iff_lt, UpperTriangular.weights_lt_weights_iff])
    (UpperTriangular.weights_injective n) hw.injective

/-- *The transposition equivalence for the module induced from the lower triangular Borel subgroup.*
Let $`B^-` be the Borel subgroup of lower triangular matrices of $`\operatorname{GL}_n`, the weight
parabolic of a strictly increasing ranking {lean}`w`, and let
$`\chi_d : b \mapsto \prod_i b_{ii}^{d_i}` for an integer vector {lean}`d`. Composition with the
transposition $`\tau` is a linear equivalence from the module induced from the character $`\chi_d`
of $`B^-`, the functions $`F` on $`\operatorname{GL}_n` with $`F(b g) = \chi_d(b) F(g)` for $`b` in
$`B^-`, onto the functions $`f` with $`f(g b) = \chi_d(b) f(g)` for upper triangular $`b`. It is not
in general a morphism of comodules for the translation actions on the two sides: it carries right
translation by $`a` to left translation by the inverse transpose of $`a`. -/
noncomputable def leftWeightTransposeEquiv (hw : StrictMono w) (d : Fin n → ℤ) :
    (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
        (weightParabolicCoordinateMap R w).hom.toCoalgHom ≃ₗ[R]
      (UpperTriangular.weightGroupLike R n d).rightWeightSubcomodule
        (UpperTriangular.coordinateMap R n).hom :=
  { (transposeCoordinateAlgEquiv R n).toEquiv.subtypeEquiv fun _ ↦
      (transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_weightGroupLike_iff hw).symm with
    map_add' := fun _ _ ↦ Subtype.ext (map_add (transposeCoordinateAlgEquiv R n) _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul (transposeCoordinateAlgEquiv R n) _ _) }

/-- The transposition equivalence sends a function {lean}`F` to $`F \circ \tau`. -/
@[simp]
theorem coe_leftWeightTransposeEquiv_apply (hw : StrictMono w) (d : Fin n → ℤ)
    (F : (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom) :
    (leftWeightTransposeEquiv R hw d F : coordinateHopfAlgebra R n) =
      transposeCoordinateAlgEquiv R n (F : coordinateHopfAlgebra R n) :=
  (rfl)

/-- The inverse of the transposition equivalence sends a function {lean}`f` to $`f \circ \tau`. -/
@[simp]
theorem coe_leftWeightTransposeEquiv_symm_apply (hw : StrictMono w) (d : Fin n → ℤ)
    (f : (UpperTriangular.weightGroupLike R n d).rightWeightSubcomodule
      (UpperTriangular.coordinateMap R n).hom) :
    ((leftWeightTransposeEquiv R hw d).symm f : coordinateHopfAlgebra R n) =
      transposeCoordinateAlgEquiv R n (f : coordinateHopfAlgebra R n) :=
  congr($(transposeCoordinateAlgEquiv_symm R n) f)

/-- *Induction from a non-dominant character vanishes.* Let $`B^-` be the Borel subgroup of lower
triangular matrices of $`\operatorname{GL}_n`, the weight parabolic of a strictly increasing ranking
{lean}`w`. If the integer vector {lean}`d` is not weakly decreasing, the module induced from the
character $`b \mapsto \prod_i b_{ii}^{d_i}` of $`B^-` is zero. -/
theorem leftWeightSubcomodule_weightParabolicWeightGroupLike_eq_bot_of_not_antitone
    (hw : StrictMono w) {d : Fin n → ℤ} (hd : ¬Antitone d) :
    (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom = ⊥ := by
  refine eq_bot_iff.mpr fun F hF ↦ Subcomodule.mem_bot.mpr ?_
  -- The function `F ∘ τ` has right weight `χ_d` for the upper triangular subgroup, so it is zero.
  have hF' := (transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_weightGroupLike_iff hw).mpr hF
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R n)
  rw [UpperTriangular.rightWeightSubcomodule_weightGroupLike_eq_bot_of_not_antitone hd,
    Subcomodule.mem_bot] at hF'
  exact (map_eq_zero_iff _ (transposeCoordinateAlgEquiv R n).injective).mp hF'

/-- *The dominance criterion for induction from the lower triangular Borel subgroup.* Over a nonzero
ring, let $`B^-` be the Borel subgroup of lower triangular matrices of $`\operatorname{GL}_n`, the
weight parabolic of a strictly increasing ranking {lean}`w`. The module induced from the character
$`b \mapsto \prod_i b_{ii}^{d_i}` of $`B^-` is nonzero exactly when the integer vector {lean}`d` is
weakly decreasing. -/
theorem leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot_iff [Nontrivial R]
    (hw : StrictMono w) {d : Fin n → ℤ} :
    (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom ≠ ⊥ ↔ Antitone d :=
  ⟨fun h ↦ by_contra fun hd ↦
      h (leftWeightSubcomodule_weightParabolicWeightGroupLike_eq_bot_of_not_antitone R hw hd),
    leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot R hw⟩

/-- *Induced modules are free.* Let $`B^-` be the Borel subgroup of lower triangular matrices of
$`\operatorname{GL}_n`, the weight parabolic of a strictly increasing ranking {lean}`w`. The module
induced from the character $`b \mapsto \prod_i b_{ii}^{d_i}` of $`B^-` is a free module, over every
commutative ring. -/
theorem free_leftWeightSubcomodule_weightParabolicWeightGroupLike (hw : StrictMono w)
    (d : Fin n → ℤ) :
    Module.Free R ((weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom) :=
  Module.Free.of_equiv (leftWeightTransposeEquiv R hw d).symm

/-- *Induced modules are finitely generated.* Let $`B^-` be the Borel subgroup of lower triangular
matrices of $`\operatorname{GL}_n`, the weight parabolic of a strictly increasing ranking {lean}`w`.
The module induced from the character $`b \mapsto \prod_i b_{ii}^{d_i}` of $`B^-` is a finitely
generated module, over every commutative ring; over a field it is finite-dimensional. -/
theorem finite_leftWeightSubcomodule_weightParabolicWeightGroupLike (hw : StrictMono w)
    (d : Fin n → ℤ) :
    Module.Finite R ((weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom) :=
  Module.Finite.equiv (leftWeightTransposeEquiv R hw d).symm

/-- *The Weyl dimension formula for the induced modules.* Let {lean}`R` be a nonzero commutative
ring, so that it satisfies the strong rank condition, and let $`B^-` be the Borel subgroup of lower
triangular matrices of $`\operatorname{GL}_n`, the weight parabolic of a strictly increasing ranking
{lean}`w`. For a dominant weight $`\lambda` of $`\operatorname{GL}_n`, the rank of the module
induced from the character $`b \mapsto \prod_i b_{ii}^{\lambda_i}` of $`B^-` is the Weyl dimension
of $`\lambda`. -/
theorem finrank_leftWeightSubcomodule_weightParabolicWeightGroupLike [StrongRankCondition R]
    (hw : StrictMono w) (l : DominantWeight n) :
    Module.finrank R ((weightParabolicWeightGroupLike R hw.injective l.val).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom) = weylDimension l := by
  rw [(leftWeightTransposeEquiv R hw l.val).finrank_eq,
    UpperTriangular.finrank_rightWeightSubcomodule_weightGroupLike]

end TauCeti.GeneralLinear
