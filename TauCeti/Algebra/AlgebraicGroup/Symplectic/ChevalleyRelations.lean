/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.ChevalleyRelations

set_option doc.verso true

/-!
# Chevalley relations for symplectic root subgroups

This file lifts the six multiply-laced rank-two commutator relations from the standard symplectic
matrices to the functor of points of $`\operatorname{Sp}_{2m}`. For distinct $`i` and $`j`, they
include

```
⁅x_{eᵢ-eⱼ}(a), x_{2eⱼ}(b)⁆
  = x_{eᵢ+eⱼ}(ab) x_{2eᵢ}(a²b),
⁅x_{eᵢ-eⱼ}(a), x_{eᵢ+eⱼ}(b)⁆
  = x_{2eᵢ}(2ab).
```

The opposite root string gives

```
⁅x_{eᵢ-eⱼ}(a), x_{-2eᵢ}(b)⁆
  = x_{-eᵢ-eⱼ}(-ab) x_{-2eⱼ}(a²b),
⁅x_{eᵢ-eⱼ}(a), x_{-eᵢ-eⱼ}(b)⁆
  = x_{-2eⱼ}(-2ab).
```

The two complementary strings starting from the sum-root families are

```
⁅x_{eᵢ+eⱼ}(a), x_{-2eⱼ}(b)⁆
  = x_{eᵢ-eⱼ}(ab) x_{2eᵢ}(-a²b),
⁅x_{-eᵢ-eⱼ}(a), x_{2eⱼ}(b)⁆
  = x_{eⱼ-eᵢ}(-ab) x_{-2eᵢ}(-a²b).
```

The parameters on the right are expressed using the algebra structure of the value ring. Thus
{name}`TauCeti.AdditiveGroup.gaPointParamMul` applied to $`f` and $`g` has parameter $`ab`; its
product with itself in the additive group has parameter $`2ab`. These are not statements about
convolution multiplication being the multiplication of the value ring.

The relations supply the rank-two $`C_2` check for the root-subgroup part of the pinned
Chevalley--Demazure interface. In characteristic two, the second relation becomes commutation,
while the first retains the quadratic term used by the $`B_2/C_2` special isogeny.

## References

* R. W. Carter, _Simple Groups of Lie Type_ (1972), §5.2 and §11.3.
* J. E. Humphreys, _Linear Algebraic Groups_ (1975), §26.3.
-/

public section

open WithConv
open scoped commutatorElement

namespace TauCeti.Symplectic

universe u w

variable {R : Type u} [CommRing R]
variable {A : Type w} [CommRing A] [Algebra R A]
variable {m : ℕ} {i j : Fin m}

/-- *The multiply-laced Chevalley relation on algebra-valued points of $`\operatorname{Sp}_{2m}`.*
For distinct {lean}`i` and {lean}`j`, the commutator of the roots $`e_i-e_j` and $`2e_j` is the
product of the root subgroups for $`e_i+e_j` and $`2e_i`, with parameters $`ab` and $`a^2b`. -/
theorem commutatorElement_differenceShortRootSubgroupPoints_positiveLongRootSubgroupPoints
    (hij : i ≠ j)
    (f g : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    ⁅shortRootSubgroupPoints .difference hij f, positiveLongRootSubgroupPoints j g⁆ =
      shortRootSubgroupPoints .positiveSum hij (AdditiveGroup.gaPointParamMul f g) *
        positiveLongRootSubgroupPoints i
          (AdditiveGroup.gaPointParamMul f (AdditiveGroup.gaPointParamMul f g)) := by
  apply (pointsMulEquiv (R := R) (A := A) m).injective
  rw [map_commutatorElement, map_mul, pointsMulEquiv_shortRootSubgroupPoints,
    pointsMulEquiv_positiveLongRootSubgroupPoints,
    pointsMulEquiv_shortRootSubgroupPoints,
    pointsMulEquiv_positiveLongRootSubgroupPoints]
  rw [GLSymplecticFin.ShortRootFamily.hom_difference,
    GLSymplecticFin.differenceShortRootHom_apply,
    GLSymplecticFin.ShortRootFamily.hom_positiveSum,
    GLSymplecticFin.positiveSumShortRootHom_apply]
  rw [AdditiveGroup.toAdd_gaPointsMulEquiv f,
    AdditiveGroup.toAdd_gaPointsMulEquiv g,
    AdditiveGroup.toAdd_gaPointsMulEquiv (AdditiveGroup.gaPointParamMul f g),
    AdditiveGroup.toAdd_gaPointsMulEquiv
      (AdditiveGroup.gaPointParamMul f (AdditiveGroup.gaPointParamMul f g)),
    AdditiveGroup.gaPointParamMul_apply_ι,
    AdditiveGroup.gaPointParamMul_apply_ι,
    AdditiveGroup.gaPointParamMul_apply_ι]
  ring_nf
  exact
    GLSymplecticFin.commutatorElement_differenceShortRootUnit_positiveLongRootTransvectionUnit
      hij
      (f.ofConv (SymmetricAlgebra.ι R R 1))
      (g.ofConv (SymmetricAlgebra.ι R R 1))

/-- *The structure-constant-two Chevalley relation on algebra-valued points of
$`\operatorname{Sp}_{2m}`.* For distinct {lean}`i` and {lean}`j`, the commutator of the roots
$`e_i-e_j` and $`e_i+e_j` is the long-root point $`x_{2e_i}(2ab)`. The square on the right is
convolution multiplication in $`\mathbb{G}_a(A)`, which adds its parameter to itself. -/
theorem commutatorElement_differenceShortRootSubgroupPoints_positiveSumShortRootSubgroupPoints
    (hij : i ≠ j)
    (f g : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    ⁅shortRootSubgroupPoints .difference hij f, shortRootSubgroupPoints .positiveSum hij g⁆ =
      positiveLongRootSubgroupPoints i (AdditiveGroup.gaPointParamMul f g) ^ 2 := by
  apply (pointsMulEquiv (R := R) (A := A) m).injective
  rw [map_commutatorElement, map_pow, pointsMulEquiv_shortRootSubgroupPoints,
    pointsMulEquiv_shortRootSubgroupPoints,
    pointsMulEquiv_positiveLongRootSubgroupPoints]
  rw [GLSymplecticFin.ShortRootFamily.hom_difference,
    GLSymplecticFin.differenceShortRootHom_apply,
    GLSymplecticFin.ShortRootFamily.hom_positiveSum,
    GLSymplecticFin.positiveSumShortRootHom_apply]
  simp only [AdditiveGroup.toAdd_gaPointsMulEquiv,
    AdditiveGroup.gaPointParamMul_apply_ι]
  convert
    GLSymplecticFin.commutatorElement_differenceShortRootUnit_positiveSumShortRootUnit
        hij
        (f.ofConv (SymmetricAlgebra.ι R R 1))
        (g.ofConv (SymmetricAlgebra.ι R R 1)) using 1
  rw [pow_two]
  let c := f.ofConv (SymmetricAlgebra.ι R R 1) *
    g.ofConv (SymmetricAlgebra.ι R R 1)
  have hadd :
      GLSymplecticFin.positiveLongRootTransvectionUnit i c *
          GLSymplecticFin.positiveLongRootTransvectionUnit i c =
        GLSymplecticFin.positiveLongRootTransvectionUnit i (c + c) := by
    simpa only [GLSymplecticFin.positiveLongRootTransvectionHom_apply,
      toAdd_ofAdd, toAdd_mul] using
      ((GLSymplecticFin.positiveLongRootTransvectionHom (R := A) i).map_mul
        (Multiplicative.ofAdd c) (Multiplicative.ofAdd c)).symm
  rw [hadd]
  congr 1
  dsimp only [c]
  ring

/-- *The negative multiply-laced Chevalley relation on algebra-valued points of
$`\operatorname{Sp}_{2m}`.* For distinct {lean}`i` and {lean}`j`, the commutator of the roots
$`e_i-e_j` and $`-2e_i` is the product of the root subgroups for $`-e_i-e_j` and $`-2e_j`, with
parameters $`-ab` and $`a^2b`. -/
theorem commutatorElement_differenceShortRootSubgroupPoints_negativeLongRootSubgroupPoints
    (hij : i ≠ j)
    (f g : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    ⁅shortRootSubgroupPoints .difference hij f, negativeLongRootSubgroupPoints i g⁆ =
      shortRootSubgroupPoints .negativeSum hij
          (AdditiveGroup.gaPointParamMul f g)⁻¹ *
        negativeLongRootSubgroupPoints j
          (AdditiveGroup.gaPointParamMul f (AdditiveGroup.gaPointParamMul f g)) := by
  apply (pointsMulEquiv (R := R) (A := A) m).injective
  rw [map_commutatorElement, map_mul, pointsMulEquiv_shortRootSubgroupPoints,
    pointsMulEquiv_negativeLongRootSubgroupPoints,
    pointsMulEquiv_shortRootSubgroupPoints,
    pointsMulEquiv_negativeLongRootSubgroupPoints]
  rw [GLSymplecticFin.ShortRootFamily.hom_difference,
    GLSymplecticFin.differenceShortRootHom_apply,
    GLSymplecticFin.ShortRootFamily.hom_negativeSum,
    GLSymplecticFin.negativeSumShortRootHom_apply]
  rw [AdditiveGroup.toAdd_gaPointsMulEquiv_inv,
    AdditiveGroup.toAdd_gaPointsMulEquiv]
  simp only [AdditiveGroup.toAdd_gaPointsMulEquiv,
    AdditiveGroup.gaPointParamMul_apply_ι]
  ring_nf
  exact
    GLSymplecticFin.commutatorElement_differenceShortRootUnit_negativeLongRootTransvectionUnit
      hij
      (f.ofConv (SymmetricAlgebra.ι R R 1))
      (g.ofConv (SymmetricAlgebra.ι R R 1))

/-- *The negative structure-constant-two Chevalley relation on algebra-valued points of
$`\operatorname{Sp}_{2m}`.* For distinct {lean}`i` and {lean}`j`, the commutator of the roots
$`e_i-e_j` and $`-e_i-e_j` is the long-root point $`x_{-2e_j}(-2ab)`. The inverse and square on the
right are the inverse and multiplication of $`\operatorname{Sp}_{2m}(A)`; since
$`\operatorname{negativeLongRootSubgroupPoints}(j)` is a group homomorphism out of
$`\mathbb{G}_a(A)`, they correspond to negating and doubling the parameter. -/
theorem commutatorElement_differenceShortRootSubgroupPoints_negativeSumShortRootSubgroupPoints
    (hij : i ≠ j)
    (f g : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    ⁅shortRootSubgroupPoints .difference hij f,
        shortRootSubgroupPoints .negativeSum hij g⁆ =
      (negativeLongRootSubgroupPoints j (AdditiveGroup.gaPointParamMul f g) ^ 2)⁻¹ := by
  apply (pointsMulEquiv (R := R) (A := A) m).injective
  rw [map_commutatorElement, map_inv, map_pow, pointsMulEquiv_shortRootSubgroupPoints,
    pointsMulEquiv_shortRootSubgroupPoints,
    pointsMulEquiv_negativeLongRootSubgroupPoints]
  rw [GLSymplecticFin.ShortRootFamily.hom_difference,
    GLSymplecticFin.differenceShortRootHom_apply,
    GLSymplecticFin.ShortRootFamily.hom_negativeSum,
    GLSymplecticFin.negativeSumShortRootHom_apply]
  simp only [AdditiveGroup.toAdd_gaPointsMulEquiv,
    AdditiveGroup.gaPointParamMul_apply_ι]
  convert
    GLSymplecticFin.commutatorElement_differenceShortRootUnit_negativeSumShortRootUnit
        hij
        (f.ofConv (SymmetricAlgebra.ι R R 1))
        (g.ofConv (SymmetricAlgebra.ι R R 1)) using 1
  rw [pow_two]
  let c := f.ofConv (SymmetricAlgebra.ι R R 1) *
    g.ofConv (SymmetricAlgebra.ι R R 1)
  have hadd :
      GLSymplecticFin.negativeLongRootTransvectionUnit j c *
          GLSymplecticFin.negativeLongRootTransvectionUnit j c =
        GLSymplecticFin.negativeLongRootTransvectionUnit j (c + c) := by
    simpa only [GLSymplecticFin.negativeLongRootTransvectionHom_apply,
      toAdd_ofAdd, toAdd_mul] using
      ((GLSymplecticFin.negativeLongRootTransvectionHom (R := A) j).map_mul
        (Multiplicative.ofAdd c) (Multiplicative.ofAdd c)).symm
  rw [hadd]
  calc
    (GLSymplecticFin.negativeLongRootTransvectionUnit j (c + c))⁻¹ =
        GLSymplecticFin.negativeLongRootTransvectionUnit j (-(c + c)) := by
      simpa only [GLSymplecticFin.negativeLongRootTransvectionHom_apply,
        toAdd_ofAdd, toAdd_inv] using
        (map_inv (GLSymplecticFin.negativeLongRootTransvectionHom (R := A) j)
          (Multiplicative.ofAdd (c + c))).symm
    _ = GLSymplecticFin.negativeLongRootTransvectionUnit j
          (-(2 * f.ofConv (SymmetricAlgebra.ι R R 1) *
            g.ofConv (SymmetricAlgebra.ι R R 1))) := by
      congr 1
      dsimp only [c]
      ring

/-- *The complementary positive-sum multiply-laced relation on algebra-valued points of
$`\operatorname{Sp}_{2m}`.* The inverse long-root point on the right represents the parameter
$`-a^2b`. -/
theorem commutatorElement_positiveSumShortRootSubgroupPoints_negativeLongRootSubgroupPoints
    (hij : i ≠ j)
    (f g : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    ⁅shortRootSubgroupPoints .positiveSum hij f, negativeLongRootSubgroupPoints j g⁆ =
      shortRootSubgroupPoints .difference hij (AdditiveGroup.gaPointParamMul f g) *
        positiveLongRootSubgroupPoints i
          (AdditiveGroup.gaPointParamMul f (AdditiveGroup.gaPointParamMul f g))⁻¹ := by
  apply (pointsMulEquiv (R := R) (A := A) m).injective
  rw [map_commutatorElement, map_mul,
    pointsMulEquiv_shortRootSubgroupPoints,
    pointsMulEquiv_negativeLongRootSubgroupPoints,
    pointsMulEquiv_shortRootSubgroupPoints,
    pointsMulEquiv_positiveLongRootSubgroupPoints]
  rw [GLSymplecticFin.ShortRootFamily.hom_positiveSum,
    GLSymplecticFin.positiveSumShortRootHom_apply,
    GLSymplecticFin.ShortRootFamily.hom_difference,
    GLSymplecticFin.differenceShortRootHom_apply]
  rw [AdditiveGroup.toAdd_gaPointsMulEquiv_inv,
    AdditiveGroup.toAdd_gaPointsMulEquiv]
  simp only [AdditiveGroup.toAdd_gaPointsMulEquiv,
    AdditiveGroup.gaPointParamMul_apply_ι]
  ring_nf
  exact
    GLSymplecticFin.commutatorElement_positiveSumShortRootUnit_negativeLongRootTransvectionUnit
      hij
      (f.ofConv (SymmetricAlgebra.ι R R 1))
      (g.ofConv (SymmetricAlgebra.ι R R 1))

/-- *The complementary negative-sum multiply-laced relation on algebra-valued points of
$`\operatorname{Sp}_{2m}`.* Both inverses on the right encode the negative parameters in the
additive source group. -/
theorem commutatorElement_negativeSumShortRootSubgroupPoints_positiveLongRootSubgroupPoints
    (hij : i ≠ j)
    (f g : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    ⁅shortRootSubgroupPoints .negativeSum hij f, positiveLongRootSubgroupPoints j g⁆ =
      shortRootSubgroupPoints .difference hij.symm
          (AdditiveGroup.gaPointParamMul f g)⁻¹ *
        negativeLongRootSubgroupPoints i
          (AdditiveGroup.gaPointParamMul f (AdditiveGroup.gaPointParamMul f g))⁻¹ := by
  apply (pointsMulEquiv (R := R) (A := A) m).injective
  rw [map_commutatorElement, map_mul,
    pointsMulEquiv_shortRootSubgroupPoints,
    pointsMulEquiv_positiveLongRootSubgroupPoints,
    pointsMulEquiv_shortRootSubgroupPoints,
    pointsMulEquiv_negativeLongRootSubgroupPoints]
  rw [GLSymplecticFin.ShortRootFamily.hom_negativeSum,
    GLSymplecticFin.negativeSumShortRootHom_apply,
    GLSymplecticFin.ShortRootFamily.hom_difference,
    GLSymplecticFin.differenceShortRootHom_apply]
  rw [AdditiveGroup.toAdd_gaPointsMulEquiv_inv,
    AdditiveGroup.toAdd_gaPointsMulEquiv_inv,
    AdditiveGroup.toAdd_gaPointsMulEquiv]
  simp only [AdditiveGroup.toAdd_gaPointsMulEquiv,
    AdditiveGroup.gaPointParamMul_apply_ι]
  ring_nf
  exact
    GLSymplecticFin.commutatorElement_negativeSumShortRootUnit_positiveLongRootTransvectionUnit
      hij
      (f.ofConv (SymmetricAlgebra.ι R R 1))
      (g.ofConv (SymmetricAlgebra.ι R R 1))

end TauCeti.Symplectic
