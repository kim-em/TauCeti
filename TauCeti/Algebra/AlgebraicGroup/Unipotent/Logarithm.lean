/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Commute
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Naturality
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.LocallyNilpotent
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponential and the logarithm of a unipotent group in characteristic zero

Let $`G` be a unipotent affine group over a field $`k` of characteristic zero, with coordinate Hopf
algebra $`H` (so $`H` is a $`\mathbb{Q}`-algebra). Every tangent vector of $`G` at the identity has
a locally nilpotent left-invariant vector field, and every rational point of $`G` is locally
unipotent
({name}`TauCeti.unipotentCommHopfAlgProperty.exists_iterate_leftInvariantDerivation_eq_zero` and
{name (full := TauCeti.unipotentCommHopfAlgProperty.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero)}`exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero`
in the same namespace). So the polynomial exponential {name}`TauCeti.Bialgebra.expPoint` is defined
on the whole Lie algebra of $`G`, the logarithm {name}`TauCeti.HopfAlgebra.logPoint` is defined on
all of $`G(k)`, and they are inverse bijections

```
exp : Lie(G) ≃ G(k) : log.
```

This is the statement on rational points of Milne's Proposition 14.32. No matrix realization of $`G`
enters: the bijection is defined from the group alone, $`G` need not be of finite type, and it is
natural in $`G`. For a homomorphism $`f : G' \to G` of unipotent groups,
$`f(\exp d) = \exp(\operatorname{df}(d))` and $`\operatorname{df}(\log g) = \log(f(g))`; in
particular the exponential is equivariant for conjugation by a rational point,
$`\exp(\operatorname{Ad}(g)(d)) = g \exp(d) g^{-1}`.

The exponential is not additive in general: $`\exp (d + e) = \exp d \cdot \exp e` holds when
$`[d, e] = 0`. When the Lie algebra of $`G` is abelian, in particular when $`G` is commutative, the
exponential is an isomorphism from the additive group of the Lie algebra onto $`G(k)`: a commutative
unipotent group in characteristic zero has the rational points of the vector group of its Lie
algebra.

The same holds for points with values in any commutative $`k`-algebra $`A`. An $`A`-valued tangent
vector of $`G`, a $`k`-derivation $`H \to A` at the identity, is a tangent vector of the base change
$`G_A`, whose left-invariant vector fields are locally nilpotent and whose points are locally
unipotent
({name (full := TauCeti.unipotentCommHopfAlgProperty.exists_iterate_leftInvariantDerivation_baseChange_eq_zero)}`exists_iterate_leftInvariantDerivation_baseChange_eq_zero`
and
{name (full := TauCeti.unipotentCommHopfAlgProperty.exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero)}`exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero`
in the namespace {name}`TauCeti.unipotentCommHopfAlgProperty`). So the exponential and the logarithm
of $`G_A` are inverse bijections

```
exp : Lie(G)(A) ≃ G(A) : log,
```

and they are natural in $`A`: a $`k`-algebra homomorphism
$`\varphi : A \to B` carries the exponential of $`d` to the exponential of $`\varphi \circ d`.
They form an isomorphism between the functor of points of $`G`
and the functor $`A \mapsto \operatorname{Lie}(G)(A)` of $`A`-valued tangent vectors, the form of
Milne's Proposition 14.32 on points in every algebra. To first order this isomorphism is the
identity: for $`s` in $`A` with $`s \cdot s = 0`, the exponential of $`s \cdot d` is the point
$`\varepsilon + s d`. On the $`A`-valued tangent vectors $`a \cdot d` with $`d` a tangent vector
over $`k`, the exponential is the polynomial exponential curve {name}`TauCeti.Bialgebra.expPointAt`
of $`d` at the parameter $`a`; in particular it extends the exponential on rational points. It is
natural in $`G` and multiplicative on commuting tangent vectors, as on rational points.

## Main declarations

* {forward}`TauCeti.unipotentCommHopfAlgProperty.expPointEquiv`: the bijection
  $`\exp : \operatorname{Lie}(G) \simeq G(k)`, with inverse the logarithm.
* {forward}`TauCeti.unipotentCommHopfAlgProperty.mapDomain_expPointEquiv` and
  {forward}`TauCeti.unipotentCommHopfAlgProperty.derivationComp_expPointEquiv_symm`: naturality of
  the exponential and of the logarithm in the group.
* {forward}`TauCeti.unipotentCommHopfAlgProperty.expPointEquiv_derivationComp_pointConjugationBialgEquiv`:
  equivariance for conjugation.
* {forward}`TauCeti.unipotentCommHopfAlgProperty.expPointEquiv_add_of_lie_eq_zero`: the exponential
  of a sum of commuting tangent vectors.
* {forward}`TauCeti.unipotentCommHopfAlgProperty.expPointEquiv_smul`: the exponential along a line
  is the polynomial one-parameter subgroup.
* {forward}`TauCeti.unipotentCommHopfAlgProperty.expPointMulEquiv`: for a unipotent group with
  abelian Lie algebra, in particular a commutative one, the exponential as an isomorphism of groups.
* {forward}`TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv`: the bijection
  $`\exp : \operatorname{Lie}(G)(A) \simeq G(A)` for a commutative $`k`-algebra $`A`, with inverse
  the logarithm.
* {forward}`TauCeti.unipotentCommHopfAlgProperty.mapValue_expValuePointEquiv` and
  {forward}`TauCeti.unipotentCommHopfAlgProperty.mapValue_expValuePointEquiv_symm`: naturality of
  the exponential and of the logarithm in the value algebra.
* {forward}`TauCeti.unipotentCommHopfAlgProperty.mapDomain_expValuePointEquiv` and
  {forward}`TauCeti.unipotentCommHopfAlgProperty.derivationComp_expValuePointEquiv_symm`: naturality
  in the group.
* {forward}`TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv_smul_apply_of_mul_self_eq_zero`:
  the exponential to first order.
* {forward}`TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv_smul_mapValue_ofId` and
  {forward}`TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv_mapValue_ofId`: comparison with
  the exponential curve and with the exponential on rational points.
* {forward}`TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv_add_of_lie_eq_zero` and
  {forward}`TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv_symm_mul_of_lie_eq_zero`: the
  exponential of a sum of commuting tangent vectors with values in $`A`, and the logarithm of a
  product of points with commuting logarithms.

## References

* J. S. Milne, _Algebraic Groups_ (2017), §14.d, Proposition 14.32.
* J. E. Humphreys, _Linear Algebraic Groups_ (1975), §15.
-/

public section

open WithConv TensorProduct

namespace TauCeti

universe u v w x

namespace unipotentCommHopfAlgProperty

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra ℚ H]
  (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

/-- *The exponential bijection of a unipotent group in characteristic zero.* For a unipotent
affine group $`G` over a field of characteristic zero, the polynomial exponential is a bijection
from the Lie algebra of $`G`, the tangent vectors at the identity, onto the rational points of $`G`.
Its inverse is the logarithm. -/
noncomputable def expPointEquiv :
    Derivation k H (Bialgebra.CounitAlgebra k H k) ≃ WithConv (H →ₐ[k] k) :=
  ((Equiv.subtypeUnivEquiv (exists_iterate_leftInvariantDerivation_eq_zero hH)).symm.trans
    HopfAlgebra.expPointEquiv).trans
      (Equiv.subtypeUnivEquiv (exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero hH))

/-- The exponential bijection sends a tangent vector to its exponential point. -/
theorem expPointEquiv_apply (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    expPointEquiv hH d =
      toConv (Bialgebra.expPoint d (exists_iterate_leftInvariantDerivation_eq_zero hH d)) := by
  simp [expPointEquiv]

/-- The inverse of the exponential bijection sends a rational point to its logarithm. -/
theorem expPointEquiv_symm_apply (g : WithConv (H →ₐ[k] k)) :
    (expPointEquiv hH).symm g =
      HopfAlgebra.logPoint g (exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero hH g) := by
  simp [expPointEquiv]

/-- The exponential of the zero tangent vector is the identity point. -/
@[simp]
theorem expPointEquiv_zero : expPointEquiv hH 0 = 1 := by
  rw [expPointEquiv_apply, Bialgebra.expPoint_zero, Bialgebra.toConv_counitAlgHom]

/-- The logarithm of the identity point is the zero tangent vector. -/
@[simp]
theorem expPointEquiv_symm_one : (expPointEquiv hH).symm 1 = 0 := by
  rw [Equiv.symm_apply_eq, expPointEquiv_zero]

/-- *The exponential along a line is the one-parameter subgroup.* The exponential of the multiple
$`t \cdot d` of a tangent vector is the point at the parameter {lean}`t` of the polynomial
exponential curve {name}`TauCeti.Bialgebra.expPointAt` of {lean}`d`. -/
theorem expPointEquiv_smul (t : k) (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    expPointEquiv hH (t • d) =
      Bialgebra.expPointAt d (exists_iterate_leftInvariantDerivation_eq_zero hH d) t := by
  rw [expPointEquiv_apply, Bialgebra.expPointAt_eq_toConv_expPoint]

/-- *The exponential of a sum of commuting tangent vectors* of a unipotent group is the product
of their exponentials. The exponential is not additive without such a hypothesis, already for the
upper unitriangular $`3 \times 3` matrices. -/
theorem expPointEquiv_add_of_lie_eq_zero {d e : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hde : ⁅d, e⁆ = 0) :
    expPointEquiv hH (d + e) = expPointEquiv hH d * expPointEquiv hH e := by
  rw [expPointEquiv_apply, expPointEquiv_apply, expPointEquiv_apply]
  exact Bialgebra.toConv_expPoint_add_of_commute _ _
    (Bialgebra.commute_leftInvariantDerivation_iff.mpr hde)

/-- The exponential of the opposite tangent vector is the inverse point. -/
@[simp]
theorem expPointEquiv_neg (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    expPointEquiv hH (-d) = (expPointEquiv hH d)⁻¹ := by
  have hd : ⁅-d, d⁆ = 0 := by rw [neg_lie, lie_self, neg_zero]
  rw [eq_inv_iff_mul_eq_one, ← expPointEquiv_add_of_lie_eq_zero hH hd, neg_add_cancel,
    expPointEquiv_zero]

/-- The logarithm of the inverse point is the opposite tangent vector. -/
@[simp]
theorem expPointEquiv_symm_inv (g : WithConv (H →ₐ[k] k)) :
    (expPointEquiv hH).symm g⁻¹ = -(expPointEquiv hH).symm g := by
  rw [Equiv.symm_apply_eq, expPointEquiv_neg, Equiv.apply_symm_apply]

section Naturality

variable {K : Type w} [CommRing K] [HopfAlgebra k K] [Algebra ℚ K]
  (hK : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k K)) (f : H →ₐc[k] K)

/-- *Naturality of the exponential.* A homomorphism of unipotent groups in characteristic zero
carries the exponential of a tangent vector to the exponential of its image under the
differential: $`f \circ \exp = \exp \circ df`. -/
theorem mapDomain_expPointEquiv (d : Derivation k K (Bialgebra.CounitAlgebra k K k)) :
    BialgHom.mapDomain f (expPointEquiv hK d) = expPointEquiv hH (derivationComp f d) := by
  rw [expPointEquiv_apply, expPointEquiv_apply, BialgHom.mapDomain_apply, ofConv_toConv,
    f.expPoint_comp d _ (exists_iterate_leftInvariantDerivation_eq_zero hH _)]

/-- *Naturality of the logarithm.* The differential of a homomorphism of unipotent groups in
characteristic zero carries the logarithm of a rational point to the logarithm of its image:
$`df \circ \log = \log \circ f`. -/
theorem derivationComp_expPointEquiv_symm (g : WithConv (K →ₐ[k] k)) :
    derivationComp f ((expPointEquiv hK).symm g) =
      (expPointEquiv hH).symm (BialgHom.mapDomain f g) := by
  rw [Equiv.eq_symm_apply, ← mapDomain_expPointEquiv hH hK, Equiv.apply_symm_apply]

end Naturality

/-- *The exponential is equivariant for conjugation*: the exponential of the adjoint action of
a rational point {lean}`g` on a tangent vector {lean}`d` is the conjugate $`g \exp(d) g^{-1}`. -/
theorem expPointEquiv_derivationComp_pointConjugationBialgEquiv (g : WithConv (H →ₐ[k] k))
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    expPointEquiv hH
        (derivationComp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom d) =
      g * expPointEquiv hH d * g⁻¹ := by
  rw [← mapDomain_expPointEquiv hH hH, HopfAlgebra.mapDomain_pointConjugationBialgEquiv]
  simp

section Abelian

variable [IsLieAbelian (Derivation k H (Bialgebra.CounitAlgebra k H k))]

/-- *The exponential isomorphism of a commutative unipotent group in characteristic zero.* For
a unipotent affine group $`G` over a field of characteristic zero whose Lie algebra is abelian, as
it is when $`G` is commutative, the exponential is an isomorphism from the additive group of the
Lie algebra of $`G` onto the group of rational points of $`G`. -/
noncomputable def expPointMulEquiv :
    Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H k)) ≃* WithConv (H →ₐ[k] k) where
  toEquiv := Multiplicative.toAdd.trans (expPointEquiv hH)
  map_mul' d e := expPointEquiv_add_of_lie_eq_zero hH (trivial_lie_zero _ _ d.toAdd e.toAdd)

/-- The exponential isomorphism sends a tangent vector to its exponential point. -/
@[simp]
theorem expPointMulEquiv_apply
    (d : Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H k))) :
    expPointMulEquiv hH d = expPointEquiv hH d.toAdd :=
  (rfl)

/-- The inverse of the exponential isomorphism sends a rational point to its logarithm. -/
@[simp]
theorem expPointMulEquiv_symm_apply (g : WithConv (H →ₐ[k] k)) :
    (expPointMulEquiv hH).symm g = Multiplicative.ofAdd ((expPointEquiv hH).symm g) :=
  (rfl)

/-- The exponential isomorphism of a unipotent group with abelian Lie algebra is the exponential
homomorphism {name}`TauCeti.Bialgebra.expPointMonoidHom` of an abelian tangent space. -/
theorem toMonoidHom_expPointMulEquiv :
    (expPointMulEquiv hH).toMonoidHom =
      Bialgebra.expPointMonoidHom (exists_iterate_leftInvariantDerivation_eq_zero hH) :=
  MonoidHom.ext fun d ↦ by
    rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, expPointMulEquiv_apply,
      expPointEquiv_apply, Bialgebra.expPointMonoidHom_apply]

end Abelian

end unipotentCommHopfAlgProperty

namespace unipotentCommHopfAlgProperty

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

section ValueAlgebra

variable (A : Type w) [CommRing A] [Algebra k A] [Algebra ℚ (A ⊗[k] H)]

/-- *The exponential bijection of a unipotent group on points in an algebra.* For a unipotent affine
group $`G` over a field {lean}`k` and a commutative {lean}`k`-algebra {lean}`A` such that
$`A \otimes_{k} H` is a $`\mathbb{Q}`-algebra, as it is when {lean}`k` has characteristic zero, the
polynomial exponential of the base change $`G_A` is a bijection from the {lean}`A`-valued tangent
vectors of $`G` at the identity onto the {lean}`A`-points of $`G`. Its inverse is the logarithm. -/
noncomputable def expValuePointEquiv :
    Derivation k H (Bialgebra.CounitAlgebra k H A) ≃ WithConv (H →ₐ[k] A) :=
  (((tangentBaseChangeLieEquiv (R := k) (K := A) (H := H)).toLinearEquiv.toEquiv.trans
    (Equiv.subtypeUnivEquiv
      (exists_iterate_leftInvariantDerivation_baseChange_eq_zero hH A)).symm).trans
        HopfAlgebra.expPointEquiv).trans
    ((Equiv.subtypeUnivEquiv
      (exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero hH A)).trans
        (AlgHom.baseChangePointsMulEquiv (k := k) (K := A) (A := H) (R := A)).symm.toEquiv)

variable {A}

/-- The point of the base change $`G_A` attached to the exponential of an {lean}`A`-valued tangent
vector {lean}`d` is the exponential of the extension of {lean}`d` to a tangent vector of $`G_A`. -/
theorem baseChangePointsMulEquiv_expValuePointEquiv
    (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) :
    AlgHom.baseChangePointsMulEquiv (expValuePointEquiv hH A d) =
      toConv (Bialgebra.expPoint (tangentBaseChangeLieEquiv d)
        (exists_iterate_leftInvariantDerivation_baseChange_eq_zero hH A _)) := by
  simp only [expValuePointEquiv, MulEquiv.toEquiv_eq_coe, MulEquiv.toEquiv_symm,
    Equiv.trans_apply, LinearEquiv.coe_toEquiv, LieEquiv.coe_toLinearEquiv,
    Equiv.subtypeUnivEquiv_symm_apply, Equiv.subtypeUnivEquiv_apply,
    HopfAlgebra.coe_expPointEquiv_apply, MulEquiv.coe_toEquiv_symm, MulEquiv.apply_symm_apply]

/-- The exponential of an {lean}`A`-valued tangent vector {lean}`d` takes at {lean}`h` the value at
$`1 \otimes h` of the exponential of the extension of {lean}`d` to a tangent vector of the base
change $`G_A`. -/
theorem expValuePointEquiv_apply (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) (h : H) :
    (expValuePointEquiv hH A d).ofConv h =
      Bialgebra.expPoint (tangentBaseChangeLieEquiv d)
        (exists_iterate_leftInvariantDerivation_baseChange_eq_zero hH A _) (1 ⊗ₜ[k] h) := by
  rw [← AlgHom.baseChangePointsMulEquiv_symm_apply, ← baseChangePointsMulEquiv_expValuePointEquiv,
    MulEquiv.symm_apply_apply]

/-- The inverse of the exponential bijection sends an {lean}`A`-point to the restriction to
{lean}`H` of the logarithm of the corresponding point of the base change $`G_A`. -/
theorem expValuePointEquiv_symm_apply (g : WithConv (H →ₐ[k] A)) :
    (expValuePointEquiv hH A).symm g =
      tangentBaseChangeLieEquiv.symm (HopfAlgebra.logPoint (AlgHom.baseChangePointsMulEquiv g)
        (exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero hH A _)) := by
  simp only [expValuePointEquiv, MulEquiv.toEquiv_eq_coe, MulEquiv.toEquiv_symm,
    Equiv.symm_trans, Equiv.symm_symm, Equiv.trans_apply, EquivLike.coe_coe,
    Equiv.subtypeUnivEquiv_symm_apply, Equiv.subtypeUnivEquiv_apply,
    HopfAlgebra.coe_expPointEquiv_symm_apply, LinearEquiv.coe_symm_toEquiv,
    LinearEquiv.symm_apply_eq, LieEquiv.coe_toLinearEquiv, LieEquiv.apply_symm_apply]

/-- The exponential of the zero {lean}`A`-valued tangent vector is the identity point. -/
@[simp]
theorem expValuePointEquiv_zero : expValuePointEquiv hH A 0 = 1 := by
  rw [← MulEquiv.map_eq_one_iff (AlgHom.baseChangePointsMulEquiv (k := k) (K := A) (A := H)
    (R := A)), baseChangePointsMulEquiv_expValuePointEquiv]
  simp only [map_zero, Bialgebra.expPoint_zero, Bialgebra.toConv_counitAlgHom]

/-- The logarithm of the identity {lean}`A`-point is the zero tangent vector. -/
@[simp]
theorem expValuePointEquiv_symm_one : (expValuePointEquiv hH A).symm 1 = 0 := by
  rw [Equiv.symm_apply_eq, expValuePointEquiv_zero]

/-- *The exponential of a sum of commuting {lean}`A`-valued tangent vectors* of a unipotent group is
the product of their exponentials. -/
theorem expValuePointEquiv_add_of_lie_eq_zero
    {d e : Derivation k H (Bialgebra.CounitAlgebra k H A)} (hde : ⁅d, e⁆ = 0) :
    expValuePointEquiv hH A (d + e) = expValuePointEquiv hH A d * expValuePointEquiv hH A e := by
  have hc : ⁅tangentBaseChangeLieEquiv (R := k) (K := A) (H := H) d,
      tangentBaseChangeLieEquiv (R := k) (K := A) (H := H) e⁆ = 0 := by
    rw [← LieEquiv.map_lie, hde, map_zero]
  apply (AlgHom.baseChangePointsMulEquiv (k := k) (K := A) (A := H) (R := A)).injective
  rw [map_mul, baseChangePointsMulEquiv_expValuePointEquiv,
    baseChangePointsMulEquiv_expValuePointEquiv, baseChangePointsMulEquiv_expValuePointEquiv]
  simp only [map_add]
  exact Bialgebra.toConv_expPoint_add_of_commute _ _
    (Bialgebra.commute_leftInvariantDerivation_iff.mpr hc)

/-- *The logarithm of a product of {lean}`A`-points with commuting logarithms* is the sum of their
logarithms. -/
theorem expValuePointEquiv_symm_mul_of_lie_eq_zero {g g' : WithConv (H →ₐ[k] A)}
    (hg : ⁅(expValuePointEquiv hH A).symm g, (expValuePointEquiv hH A).symm g'⁆ = 0) :
    (expValuePointEquiv hH A).symm (g * g') =
      (expValuePointEquiv hH A).symm g + (expValuePointEquiv hH A).symm g' := by
  rw [Equiv.symm_apply_eq, expValuePointEquiv_add_of_lie_eq_zero hH hg, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The exponential of the opposite {lean}`A`-valued tangent vector is the inverse point. -/
@[simp]
theorem expValuePointEquiv_neg (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) :
    expValuePointEquiv hH A (-d) = (expValuePointEquiv hH A d)⁻¹ := by
  have hd : ⁅-d, d⁆ = 0 := by rw [neg_lie, lie_self, neg_zero]
  rw [eq_inv_iff_mul_eq_one, ← expValuePointEquiv_add_of_lie_eq_zero hH hd, neg_add_cancel,
    expValuePointEquiv_zero]

/-- The logarithm of the inverse of an {lean}`A`-point is the opposite tangent vector. -/
@[simp]
theorem expValuePointEquiv_symm_inv (g : WithConv (H →ₐ[k] A)) :
    (expValuePointEquiv hH A).symm g⁻¹ = -(expValuePointEquiv hH A).symm g := by
  rw [Equiv.symm_apply_eq, expValuePointEquiv_neg, Equiv.apply_symm_apply]

/-- *The exponential to first order.* For {lean}`s` in {lean}`A` with $`s \cdot s = 0`, the
exponential of $`s \cdot d` is the point $`\varepsilon + s d`: the derivative of the exponential at
the origin is the identity. -/
theorem expValuePointEquiv_smul_apply_of_mul_self_eq_zero {s : A} (hs : s * s = 0)
    (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) (h : H) :
    (expValuePointEquiv hH A (s • d)).ofConv h =
      algebraMap k A (Coalgebra.counit (R := k) h) +
        s * Bialgebra.CounitAlgebra.algEquivSelf k H A (d h) := by
  have hsd : tangentBaseChangeLieEquiv (R := k) (K := A) (H := H) (s • d) =
      s • tangentBaseChangeLieEquiv d := map_smul _ s d
  rw [expValuePointEquiv_apply]
  simp only [hsd]
  rw [Bialgebra.expPoint_smul_apply_of_mul_self_eq_zero hs, tangentBaseChangeLieEquiv_tmul,
    AlgEquiv.apply_symm_apply, one_mul]
  simp [Algebra.algebraMap_eq_smul_one]

section Naturality

/-- *The exponential is natural in the value algebra.* A homomorphism {lean}`φ : A →ₐ[k] B` of
commutative {lean}`k`-algebras carries the exponential of an {lean}`A`-valued tangent vector
{lean}`d` to the exponential of the {lean}`B`-valued tangent vector $`\varphi \circ d`. -/
theorem mapValue_expValuePointEquiv {B : Type x} [CommRing B] [Algebra k B]
    [Algebra ℚ (B ⊗[k] H)] (φ : A →ₐ[k] B) (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) :
    AlgHom.mapValue φ (expValuePointEquiv hH A d) =
      expValuePointEquiv hH B (Derivation.mapValue φ d) := by
  apply WithConv.ext
  ext h
  rw [expValuePointEquiv_apply, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    expValuePointEquiv_apply,
    ← φ.expPoint_tangentBaseChangeLieEquiv_mapValue_map d
      (exists_iterate_leftInvariantDerivation_baseChange_eq_zero hH A _),
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.coe_id, id_eq]

/-- *The logarithm is natural in the value algebra.* A homomorphism {lean}`φ : A →ₐ[k] B` of
commutative {lean}`k`-algebras carries the logarithm of an {lean}`A`-point {lean}`g` to the
logarithm of the {lean}`B`-point $`\varphi \circ g`. -/
theorem mapValue_expValuePointEquiv_symm {B : Type x} [CommRing B] [Algebra k B]
    [Algebra ℚ (B ⊗[k] H)] (φ : A →ₐ[k] B) (g : WithConv (H →ₐ[k] A)) :
    Derivation.mapValue φ ((expValuePointEquiv hH A).symm g) =
      (expValuePointEquiv hH B).symm (AlgHom.mapValue φ g) := by
  rw [Equiv.eq_symm_apply, ← mapValue_expValuePointEquiv, Equiv.apply_symm_apply]

variable {K : Type x} [CommRing K] [HopfAlgebra k K] [Algebra ℚ (A ⊗[k] K)]
  (hK : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k K)) (f : H →ₐc[k] K)

/-- *Naturality of the exponential on points in an algebra.* A homomorphism of unipotent groups
carries the exponential of an {lean}`A`-valued tangent vector to the exponential of its image under
the differential: $`f \circ \exp = \exp \circ df`. -/
theorem mapDomain_expValuePointEquiv (d : Derivation k K (Bialgebra.CounitAlgebra k K A)) :
    BialgHom.mapDomain f (expValuePointEquiv hK A d) =
      expValuePointEquiv hH A (derivationComp f d) := by
  apply WithConv.ext
  ext h
  rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, expValuePointEquiv_apply,
    expValuePointEquiv_apply]
  simp only [f.tangentBaseChangeLieEquiv_derivationComp]
  rw [← (Bialgebra.TensorProduct.map (BialgHom.id A A) f).expPoint_comp
    (tangentBaseChangeLieEquiv d)
    (exists_iterate_leftInvariantDerivation_baseChange_eq_zero hK A _)]
  simp

/-- *Naturality of the logarithm on points in an algebra.* The differential of a homomorphism
of unipotent groups carries the logarithm of an {lean}`A`-point to the logarithm of its image:
$`df \circ \log = \log \circ f`. -/
theorem derivationComp_expValuePointEquiv_symm (g : WithConv (K →ₐ[k] A)) :
    derivationComp f ((expValuePointEquiv hK A).symm g) =
      (expValuePointEquiv hH A).symm (BialgHom.mapDomain f g) := by
  rw [Equiv.eq_symm_apply, ← mapDomain_expValuePointEquiv hH hK, Equiv.apply_symm_apply]

end Naturality

section Rational

variable [Algebra ℚ H]

/-- *The exponential along a line over the base field is the exponential curve.* For a tangent
vector {lean}`d` of a unipotent group over {lean}`k` and {lean}`a` in a commutative
{lean}`k`-algebra {lean}`A`, the exponential of the {lean}`A`-valued tangent vector $`a \cdot d` is
the point at the parameter {lean}`a` of the polynomial exponential curve
{name}`TauCeti.Bialgebra.expPointAt` of {lean}`d`. -/
theorem expValuePointEquiv_smul_mapValue_ofId (a : A)
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    expValuePointEquiv hH A (a • Derivation.mapValue (Algebra.ofId k A) d) =
      Bialgebra.expPointAt d (exists_iterate_leftInvariantDerivation_eq_zero hH d) a := by
  have had : tangentBaseChangeLieEquiv (R := k) (K := A) (H := H)
      (a • Derivation.mapValue (Algebra.ofId k A) d) =
        a • tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId k A) d) :=
    map_smul _ a _
  apply (AlgHom.baseChangePointsMulEquiv (k := k) (K := A) (A := H) (R := A)).injective
  rw [baseChangePointsMulEquiv_expValuePointEquiv,
    ← Bialgebra.expPointAt_tangentBaseChangeLieEquiv_mapValue d _
      (exists_iterate_leftInvariantDerivation_baseChange_eq_zero hH A _) a,
    Bialgebra.expPointAt_eq_toConv_expPoint]
  simp only [had]

/-- *The exponential on points in an algebra extends the exponential on rational points*: the
exponential of a tangent vector over {lean}`k`, read with values in a commutative {lean}`k`-algebra
{lean}`A`, is the image in $`G(A)` of its exponential in $`G(k)`. -/
theorem expValuePointEquiv_mapValue_ofId (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    expValuePointEquiv hH A (Derivation.mapValue (Algebra.ofId k A) d) =
      AlgHom.mapValue (Algebra.ofId k A) (expPointEquiv hH d) := by
  rw [← one_smul A (Derivation.mapValue (Algebra.ofId k A) d),
    expValuePointEquiv_smul_mapValue_ofId, expPointEquiv_apply, ← Bialgebra.expPointAt_one,
    Bialgebra.mapValue_expPointAt, Algebra.ofId_apply, map_one]

end Rational

end ValueAlgebra

end unipotentCommHopfAlgProperty

end TauCeti
