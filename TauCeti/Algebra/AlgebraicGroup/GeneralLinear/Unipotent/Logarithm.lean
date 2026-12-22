/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Exponential
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Logarithm
public import TauCeti.RingTheory.Nilpotent.Log
import scripts.DocRoles

set_option doc.verso true

/-!
# The logarithm of a unipotent point in a matrix realization

The logarithm {name}`TauCeti.HopfAlgebra.logPoint` of a locally unipotent point of an affine group
is defined from right translation on the coordinate ring, with no matrices. This file compares it
with the logarithm of unipotent matrices, {name}`IsNilpotent.log`.

A point of $`\operatorname{GL}_n` is locally unipotent exactly when its matrix $`g` is unipotent,
that is $`g - 1` is nilpotent, and then the matrix of its logarithm is the matrix logarithm
$`\log g`. Since homomorphisms of affine groups preserve locally unipotent points and commute with
logarithms, the same holds in every representation: if $`f` is a representation of an affine group
$`G` on $`R^n` and $`g` is a locally unipotent point of $`G`, then the matrix $`f(g)` is unipotent
and

```
df (log g) = log (f(g)).
```

So the matrix logarithms computed in all representations of $`G` are the images of one tangent
vector of $`G`. For a closed subgroup of $`\operatorname{GL}_n`, a point is locally unipotent
exactly when its matrix is unipotent.

## Main declarations

* {forward}`TauCeti.GeneralLinear.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_iff`: a
  point of $`\operatorname{GL}_n` is locally unipotent exactly when its matrix is unipotent.
* {forward}`TauCeti.GeneralLinear.tangentMatrix_logPoint`: the matrix of the logarithm of a locally
  unipotent point of $`\operatorname{GL}_n` is the logarithm of its matrix.
* {forward}`TauCeti.GeneralLinear.isNilpotent_pointsMulEquiv_mapDomain_sub_one`: a representation
  sends a locally unipotent point to a unipotent matrix.
* {forward}`TauCeti.GeneralLinear.tangentMatrix_derivationComp_logPoint`: in every representation,
  the differential of the logarithm of a point is the logarithm of the matrix of the point.
* {forward}`TauCeti.GeneralLinear.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_iff_of_surjective`:
  a point of a closed subgroup of $`\operatorname{GL}_n` is locally unipotent exactly when its
  matrix is unipotent.

## References

* J. E. Humphreys, _Linear Algebraic Groups_ (1975), §15.
* J. S. Milne, _Algebraic Groups_ (2017), §14.c.
-/

public section

open WithConv

namespace TauCeti.GeneralLinear

universe u v

variable {R : Type u} [CommRing R] (n : ℕ)

variable [Algebra ℚ (coordinateHopfAlgebra R n)] [Algebra ℚ R]

section Point

variable (p : WithConv (coordinateHopfAlgebra R n →ₐ[R] R))

/-- *A point of $`\operatorname{GL}_n` with unipotent matrix is locally unipotent.* -/
theorem exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_isNilpotent
    (hp : IsNilpotent ((pointsMulEquiv n p : Matrix (Fin n) (Fin n) R) - 1))
    (x : coordinateHopfAlgebra R n) :
    ∃ m : ℕ, (((HopfAlgebra.rightTranslationAlgHom p).toLinearMap - 1) ^ m) x = 0 := by
  -- The point is the exponential of the tangent vector whose matrix is the matrix logarithm.
  obtain ⟨d, hdX⟩ := (tangentLinearEquivMatrix (R := R) (B := R) n).surjective
    (IsNilpotent.log (pointsMulEquiv n p : Matrix (Fin n) (Fin n) R))
  rw [tangentLinearEquivMatrix_apply] at hdX
  have hX : IsNilpotent (tangentMatrix n d) := hdX ▸ IsNilpotent.isNilpotent_log hp
  have hd := exists_iterate_leftInvariantDerivation_eq_zero n d hX
  have hexp : toConv (Bialgebra.expPoint d hd) = p :=
    (pointsMulEquiv n).injective <| Units.ext <| by
      rw [pointsMulEquiv_expPoint n d hd hX, coe_nilpotentExpUnit, hdX, IsNilpotent.exp_log hp]
  rw [← hexp]
  exact HopfAlgebra.exists_pow_rightTranslationAlgHom_expPoint_sub_one_apply_eq_zero d hd x

/-- A locally unipotent point of $`\operatorname{GL}_n` is the matrix exponential of the matrix of
its logarithm. -/
theorem coe_pointsMulEquiv_eq_exp_tangentMatrix_logPoint
    (hp : ∀ x, ∃ m : ℕ, (((HopfAlgebra.rightTranslationAlgHom p).toLinearMap - 1) ^ m) x = 0) :
    (pointsMulEquiv n p : Matrix (Fin n) (Fin n) R) =
      IsNilpotent.exp (tangentMatrix n (HopfAlgebra.logPoint p hp)) := by
  have hd := HopfAlgebra.exists_iterate_leftInvariantDerivation_logPoint_eq_zero p hp
  have hX := isNilpotent_tangentMatrix n _ hd
  rw [← coe_nilpotentExpUnit hX, ← pointsMulEquiv_expPoint n _ hd hX,
    HopfAlgebra.expPoint_logPoint p hp hd, toConv_ofConv]

/-- *A locally unipotent point of $`\operatorname{GL}_n` has a unipotent matrix.* -/
theorem isNilpotent_pointsMulEquiv_sub_one
    (hp : ∀ x, ∃ m : ℕ, (((HopfAlgebra.rightTranslationAlgHom p).toLinearMap - 1) ^ m) x = 0) :
    IsNilpotent ((pointsMulEquiv n p : Matrix (Fin n) (Fin n) R) - 1) := by
  obtain ⟨m, hm⟩ := isNilpotent_tangentMatrix n _
    (HopfAlgebra.exists_iterate_leftInvariantDerivation_logPoint_eq_zero p hp)
  exact ⟨m, by
    rw [coe_pointsMulEquiv_eq_exp_tangentMatrix_logPoint n p hp,
      IsNilpotent.pow_exp_sub_one_eq_zero hm]⟩

/-- *The logarithm of a locally unipotent point of $`\operatorname{GL}_n` is the matrix logarithm*:
the matrix of the tangent vector $`\log p` is the logarithm of the unipotent matrix of {lean}`p`. -/
theorem tangentMatrix_logPoint
    (hp : ∀ x, ∃ m : ℕ, (((HopfAlgebra.rightTranslationAlgHom p).toLinearMap - 1) ^ m) x = 0) :
    tangentMatrix n (HopfAlgebra.logPoint p hp) =
      IsNilpotent.log (pointsMulEquiv n p : Matrix (Fin n) (Fin n) R) := by
  rw [coe_pointsMulEquiv_eq_exp_tangentMatrix_logPoint n p hp,
    IsNilpotent.log_exp (isNilpotent_tangentMatrix n _
      (HopfAlgebra.exists_iterate_leftInvariantDerivation_logPoint_eq_zero p hp))]

/-- *A point of $`\operatorname{GL}_n` is locally unipotent exactly when its matrix is unipotent.*
-/
theorem exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_iff :
    (∀ x, ∃ m : ℕ, (((HopfAlgebra.rightTranslationAlgHom p).toLinearMap - 1) ^ m) x = 0) ↔
      IsNilpotent ((pointsMulEquiv n p : Matrix (Fin n) (Fin n) R) - 1) :=
  ⟨isNilpotent_pointsMulEquiv_sub_one n p,
    exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_isNilpotent n p⟩

end Point

section Representation

variable {H : Type v} [CommRing H] [_root_.HopfAlgebra R H]
  (f : coordinateHopfAlgebra R n →ₐc[R] H) (g : WithConv (H →ₐ[R] R))

/-- *A representation sends a locally unipotent point to a unipotent matrix.* -/
theorem isNilpotent_pointsMulEquiv_mapDomain_sub_one
    (hg : ∀ x, ∃ m : ℕ, (((HopfAlgebra.rightTranslationAlgHom g).toLinearMap - 1) ^ m) x = 0) :
    IsNilpotent
      ((pointsMulEquiv n (BialgHom.mapDomain f g) : Matrix (Fin n) (Fin n) R) - 1) :=
  isNilpotent_pointsMulEquiv_sub_one n _
    (f.exists_pow_rightTranslationAlgHom_mapDomain_sub_one_apply_eq_zero g hg)

/-- *A point of a closed subgroup of $`\operatorname{GL}_n` is locally unipotent exactly when its
matrix is unipotent.* The closed subgroup is given by a surjective bialgebra homomorphism {lean}`f`
from the coordinate ring of $`\operatorname{GL}_n`. -/
theorem exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_iff_of_surjective
    (hf : Function.Surjective f) :
    (∀ x, ∃ m : ℕ, (((HopfAlgebra.rightTranslationAlgHom g).toLinearMap - 1) ^ m) x = 0) ↔
      IsNilpotent
        ((pointsMulEquiv n (BialgHom.mapDomain f g) : Matrix (Fin n) (Fin n) R) - 1) :=
  ⟨isNilpotent_pointsMulEquiv_mapDomain_sub_one n f g, fun h ↦
    f.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_surjective g hf
      (exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_isNilpotent n _ h)⟩

variable [Algebra ℚ H]

/-- *The logarithm of a point is the matrix logarithm in every representation.* For a representation
{lean}`f` of an affine group on $`R^n` and a locally unipotent point {lean}`g` of the group, the
differential of {lean}`f` sends the tangent vector $`\log g` to the logarithm of the unipotent
matrix $`f(g)`. In particular the matrix logarithms of {lean}`g` in two faithful representations are
the images of the same tangent vector. -/
theorem tangentMatrix_derivationComp_logPoint
    (hg : ∀ x, ∃ m : ℕ, (((HopfAlgebra.rightTranslationAlgHom g).toLinearMap - 1) ^ m) x = 0) :
    tangentMatrix n (derivationComp f (HopfAlgebra.logPoint g hg)) =
      IsNilpotent.log (pointsMulEquiv n (BialgHom.mapDomain f g) : Matrix (Fin n) (Fin n) R) := by
  rw [f.derivationComp_logPoint g hg
    (f.exists_pow_rightTranslationAlgHom_mapDomain_sub_one_apply_eq_zero g hg),
    tangentMatrix_logPoint]

end Representation

end TauCeti.GeneralLinear
