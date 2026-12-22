/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Congruence
public import TauCeti.Algebra.Coalgebra.Convolution.Scalar
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.RingTheory.Bialgebra.GroupLike
import TauCeti.Algebra.Coalgebra.Convolution.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponentials of tangent vectors with values in a nilpotent ideal

Let $`H` be a commutative bialgebra over $`k`, the coordinate ring of an affine monoid $`G`, and let
$`B` be a commutative $`k`-algebra which is a $`\mathbb{Q}`-algebra. A tangent vector $`d` at the
identity with values in $`B` is a linear map $`\delta : H \to B` satisfying the Leibniz rule at the
counit, and a point $`g \in G(B)` is an algebra map $`H \to B`. Both live in the convolution algebra
of linear maps $`H \to B`, in which the Leibniz rule reads
$`\delta \circ \operatorname{mul} = 1 \boxtimes \delta + \delta \boxtimes 1` and multiplicativity
reads $`g \circ \operatorname{mul} = g \boxtimes g` ({name}`WithConv.mulTensor`).

If $`\delta` is nilpotent for convolution, its exponential $`\exp \delta = \sum \delta^n / n!` is
again multiplicative and unital, so it is a point; if $`g - 1` is nilpotent, the logarithm $`\log g`
satisfies the Leibniz rule, so it is a tangent vector
({forward}`TauCeti.Bialgebra.toConv_exp_comp_mul'`,
{forward}`TauCeti.Bialgebra.toConv_log_comp_mul'`). Precomposition with the multiplication of $`H`
is a homomorphism of convolution algebras ({name}`TauCeti.Bialgebra.convolutionDelta`), and it takes
$`\delta` to the sum of the two commuting elements $`1 \boxtimes \delta` and $`\delta \boxtimes 1`,
images of $`\delta` under the homomorphisms {name}`WithConv.tensorCounitLeft` and
{name}`WithConv.tensorCounitRight`; the exponential turns this sum into the product
$`\exp \delta \boxtimes \exp \delta`, and the logarithm turns
$`g \boxtimes g = (g \boxtimes 1) (1 \boxtimes g)` into a sum.

For an ideal $`I` of $`B`, consider the congruence tangent vectors of level $`I`, those with values
in $`I` ({name}`TauCeti.Bialgebra.congruenceTangent`). When $`I` is nilpotent and $`H` is a Hopf
algebra, exponential and logarithm are mutually inverse bijections between them and the congruence
subgroup $`G(B)_I` of points congruent to $`1` modulo $`I`
({forward}`TauCeti.HopfAlgebra.congruenceExpEquiv`). This is not a group isomorphism: the group law
of $`G(B)_I` corresponds to the Baker–Campbell–Hausdorff law on tangent vectors. For
$`B = R[t] / (t^M)` and $`I = (t^N)` with $`0 < N`, it is the exponential of the congruence subgroup
$`K_N \subseteq G(R[t] / (t^M))` of the jet group, and the formal loop group version is obtained by
gluing these levels.

## Main definitions

* {forward}`TauCeti.HopfAlgebra.congruenceExpEquiv`: for a nilpotent ideal $`I`, the exponential
  bijection from the congruence tangent vectors of level $`I` onto the congruence subgroup of level
  $`I`.

## Main results

* {forward}`TauCeti.Bialgebra.toConv_exp_comp_mul'`: the exponential of a nilpotent convolution
  element satisfying the Leibniz rule is multiplicative.
* {forward}`TauCeti.Bialgebra.toConv_log_comp_mul'`: the logarithm of a multiplicative convolution
  element $`g` with $`g - 1` nilpotent satisfies the Leibniz rule.
* {forward}`TauCeti.HopfAlgebra.toConv_congruenceExpEquiv_apply` and
  {forward}`TauCeti.HopfAlgebra.toConv_algEquivSelf_comp_congruenceExpEquiv_symm_apply`: the
  bijection is the exponential series, and its inverse is the logarithm series, in the convolution
  algebra.
* {forward}`TauCeti.HopfAlgebra.congruenceExpEquiv_add_of_commute`: on commuting tangent vectors,
  the exponential takes sums to products.

## References

* M. Demazure and P. Gabriel, _Groupes algébriques_, Tome I, North-Holland (1970), Chapitre II,
  §6, no. 3 (exponentials of nilpotent elements of Lie algebras of affine groups).
* E. Frenkel, _Langlands correspondence for loop groups_, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.1.
-/

public section

open WithConv TensorProduct

namespace TauCeti

namespace Bialgebra

section ConvolutionHoms

variable {k H B : Type*} [CommRing k] [CommRing H] [_root_.Bialgebra k H] [CommRing B]
  [Algebra k B] [Algebra ℚ B]

/-- *The exponential of a nilpotent tangent vector is multiplicative.* If a nilpotent element
{lean}`δ` of the convolution algebra satisfies the Leibniz rule
$`\delta \circ \operatorname{mul} = 1 \boxtimes \delta + \delta \boxtimes 1`, then its exponential
satisfies $`\exp \delta \circ \operatorname{mul} = \exp \delta \boxtimes \exp \delta`. -/
theorem toConv_exp_comp_mul' {δ : WithConv (H →ₗ[k] B)} (hδ : IsNilpotent δ)
    (hmul : toConv (δ.ofConv ∘ₗ LinearMap.mul' k H) = mulTensor 1 δ + mulTensor δ 1) :
    toConv ((IsNilpotent.exp δ).ofConv ∘ₗ LinearMap.mul' k H) =
      mulTensor (IsNilpotent.exp δ) (IsNilpotent.exp δ) := by
  -- `1 ⊠ -` and `- ⊠ 1` are algebra maps, so they commute with the exponential.
  have hL : IsNilpotent.exp (mulTensor (1 : WithConv (H →ₗ[k] B)) δ) =
      mulTensor 1 (IsNilpotent.exp δ) := by
    simpa using (IsNilpotent.map_exp hδ (tensorCounitLeft k B H H)).symm
  have hR : IsNilpotent.exp (mulTensor δ (1 : WithConv (H →ₗ[k] B))) =
      mulTensor (IsNilpotent.exp δ) 1 := by
    simpa using (IsNilpotent.map_exp hδ (tensorCounitRight k B H H)).symm
  rw [← convolutionDelta_apply, IsNilpotent.map_exp hδ, convolutionDelta_apply, hmul,
    IsNilpotent.exp_add_of_commute (commute_mulTensor_one_mulTensor_one δ δ)
      (by simpa using hδ.map (tensorCounitLeft k B H H))
      (by simpa using hδ.map (tensorCounitRight k B H H)),
    hL, hR, mulTensor_convMul, one_mul, mul_one]

/-- The exponential of a nilpotent tangent vector is unital. -/
theorem ofConv_exp_apply_one {δ : WithConv (H →ₗ[k] B)} (hδ : IsNilpotent δ)
    (hmul : toConv (δ.ofConv ∘ₗ LinearMap.mul' k H) = mulTensor 1 δ + mulTensor δ 1) :
    (IsNilpotent.exp δ).ofConv 1 = 1 := by
  have h1 : IsGroupLikeElem k (1 : H) := .one
  rw [← h1.evalConv_apply (C := B), IsNilpotent.map_exp hδ, h1.evalConv_apply,
    ofConv_apply_one_eq_zero_of_comp_mul' hmul, IsNilpotent.exp_zero]

/-- *The logarithm of a unipotent point satisfies the Leibniz rule.* If an element {lean}`g` of the
convolution algebra is multiplicative, $`g \circ \operatorname{mul} = g \boxtimes g`, and $`g - 1`
is nilpotent, then $`\log g \circ \operatorname{mul} = 1 \boxtimes \log g + \log g \boxtimes 1`. -/
theorem toConv_log_comp_mul' {g : WithConv (H →ₗ[k] B)} (hg : IsNilpotent (g - 1))
    (hmul : toConv (g.ofConv ∘ₗ LinearMap.mul' k H) = mulTensor g g) :
    toConv ((IsNilpotent.log g).ofConv ∘ₗ LinearMap.mul' k H) =
      mulTensor 1 (IsNilpotent.log g) + mulTensor (IsNilpotent.log g) 1 := by
  have hgg : mulTensor g g = mulTensor 1 g * mulTensor g 1 := by
    rw [mulTensor_convMul, one_mul, mul_one]
  have hL : IsNilpotent (mulTensor (1 : WithConv (H →ₗ[k] B)) g - 1) := by
    simpa only [map_sub, map_one, tensorCounitLeft_apply] using hg.map (tensorCounitLeft k B H H)
  have hR : IsNilpotent (mulTensor g (1 : WithConv (H →ₗ[k] B)) - 1) := by
    simpa only [map_sub, map_one, tensorCounitRight_apply] using
      hg.map (tensorCounitRight k B H H)
  rw [← convolutionDelta_apply, IsNilpotent.map_log hg, convolutionDelta_apply, hmul, hgg,
    IsNilpotent.log_mul_of_commute (commute_mulTensor_one_mulTensor_one g g) hL hR]
  -- The two summands are the images of `log g` under the algebra maps `1 ⊠ -` and `- ⊠ 1`.
  exact congrArg₂ (· + ·) (by simpa using (IsNilpotent.map_log hg (tensorCounitLeft k B H H)).symm)
    (by simpa using (IsNilpotent.map_log hg (tensorCounitRight k B H H)).symm)

end ConvolutionHoms

end Bialgebra

namespace HopfAlgebra

open _root_.TauCeti.Bialgebra

section Exp

variable {k H B : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] [CommRing B]
  [Algebra k B] [Algebra ℚ B]

/-- The point $`\exp \delta` of a tangent vector {lean}`d` whose convolution element $`\delta` is
nilpotent. -/
private noncomputable def expPointOfNilpotent (d : Derivation k H (CounitAlgebra k H B))
    (hd : IsNilpotent (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
      (d : H →ₗ[k] CounitAlgebra k H B)))) :
    WithConv (H →ₐ[k] B) :=
  toConv (AlgHom.ofConvMul _ (ofConv_exp_apply_one hd d.toConv_algEquivSelf_comp_comp_mul')
    (toConv_exp_comp_mul' hd d.toConv_algEquivSelf_comp_comp_mul'))

private theorem toConv_expPointOfNilpotent (d : Derivation k H (CounitAlgebra k H B))
    (hd : IsNilpotent (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
      (d : H →ₗ[k] CounitAlgebra k H B)))) :
    toConv (expPointOfNilpotent d hd).ofConv.toLinearMap =
      IsNilpotent.exp (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        (d : H →ₗ[k] CounitAlgebra k H B))) :=
  AlgHom.toConv_toLinearMap_ofConvMul _ _ _

/-- The tangent vector $`\log g` of a point {lean}`g` with $`g - 1` nilpotent. -/
private noncomputable def logDerivationOfNilpotent (g : WithConv (H →ₐ[k] B))
    (hg : IsNilpotent (toConv g.ofConv.toLinearMap - 1)) :
    Derivation k H (CounitAlgebra k H B) :=
  Derivation.ofConvLeibniz _
    (toConv_log_comp_mul' hg (AlgHom.toConv_toLinearMap_comp_mul' g.ofConv))

private theorem toConv_logDerivationOfNilpotent (g : WithConv (H →ₐ[k] B))
    (hg : IsNilpotent (toConv g.ofConv.toLinearMap - 1)) :
    toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        (logDerivationOfNilpotent g hg : H →ₗ[k] CounitAlgebra k H B)) =
      IsNilpotent.log (toConv g.ofConv.toLinearMap) :=
  Derivation.toConv_algEquivSelf_comp_ofConvLeibniz _ _

variable {I : Ideal B}

omit [Algebra ℚ B] in
/-- The convolution element of a congruence tangent vector of nilpotent level is nilpotent. -/
private theorem isNilpotent_of_mem_congruenceTangent (hI : IsNilpotent I)
    {d : Derivation k H (CounitAlgebra k H B)} (hd : d ∈ congruenceTangent k H I) :
    IsNilpotent (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
      (d : H →ₗ[k] CounitAlgebra k H B))) :=
  isNilpotent_of_forall_mem hI (mem_congruenceTangent_iff_toConv.1 hd)

omit [Algebra ℚ B] in
/-- For a point {lean}`g` congruent to $`1` modulo a nilpotent ideal, $`g - 1` is nilpotent. -/
private theorem isNilpotent_of_mem_congruenceSubgroup (hI : IsNilpotent I)
    {g : WithConv (H →ₐ[k] B)} (hg : g ∈ congruenceSubgroup k H I) :
    IsNilpotent (toConv g.ofConv.toLinearMap - 1) :=
  isNilpotent_of_forall_mem hI (mem_congruenceSubgroup_iff_toLinearMap_sub_one.1 hg)

/-- The exponential of a congruence tangent vector of nilpotent level {lean}`I` is congruent to $`1`
modulo {lean}`I`: modulo {lean}`I` the tangent vector vanishes, so its exponential is $`1`. -/
private theorem expPointOfNilpotent_mem (hI : IsNilpotent I)
    {d : Derivation k H (CounitAlgebra k H B)} (hd : d ∈ congruenceTangent k H I) :
    expPointOfNilpotent d (isNilpotent_of_mem_congruenceTangent hI hd) ∈
      congruenceSubgroup k H I := by
  have h0 := Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff.2 (mem_congruenceTangent_iff_toConv.1 hd)
  refine mem_congruenceSubgroup_iff_toLinearMap_sub_one.2
    (Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff.1 ?_)
  rw [map_sub, map_one, toConv_expPointOfNilpotent,
    IsNilpotent.map_exp (isNilpotent_of_mem_congruenceTangent hI hd), h0, IsNilpotent.exp_zero,
    sub_self]

/-- The logarithm of a point congruent to $`1` modulo a nilpotent ideal {lean}`I` has values in
{lean}`I`: modulo {lean}`I` the point is $`1`, so its logarithm vanishes. -/
private theorem logDerivationOfNilpotent_mem (hI : IsNilpotent I) {g : WithConv (H →ₐ[k] B)}
    (hg : g ∈ congruenceSubgroup k H I) :
    logDerivationOfNilpotent g (isNilpotent_of_mem_congruenceSubgroup hI hg) ∈
      congruenceTangent k H I := by
  have h1 := Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff.2
    (mem_congruenceSubgroup_iff_toLinearMap_sub_one.1 hg)
  rw [map_sub, map_one, sub_eq_zero] at h1
  refine mem_congruenceTangent_iff_toConv.2 (Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff.1 ?_)
  rw [toConv_logDerivationOfNilpotent,
    IsNilpotent.map_log (isNilpotent_of_mem_congruenceSubgroup hI hg), h1, IsNilpotent.log_one]

variable (k H) in
/-- *The exponential of congruence tangent vectors* of nilpotent level. For a nilpotent ideal
{lean}`I` of a commutative $`\mathbb{Q}`-algebra {lean}`B`, the exponential
$`d \mapsto \exp \delta = \sum \delta^n / n!`, computed in the convolution algebra of linear maps
$`H \to B`, is a bijection from the tangent vectors with values in {lean}`I` onto the points of
$`G(B)` congruent to $`1` modulo {lean}`I`; its inverse is the logarithm
$`g \mapsto \log g = \sum (-1)^{n+1} (g - 1)^n / n`. -/
noncomputable def congruenceExpEquiv (hI : IsNilpotent I) :
    congruenceTangent k H I ≃ congruenceSubgroup k H I where
  toFun d := ⟨_, expPointOfNilpotent_mem hI d.property⟩
  invFun g := ⟨_, logDerivationOfNilpotent_mem hI g.property⟩
  left_inv d := Subtype.ext <| Derivation.toConv_algEquivSelf_comp_injective <| by
    dsimp only
    rw [toConv_logDerivationOfNilpotent, toConv_expPointOfNilpotent,
      IsNilpotent.log_exp (isNilpotent_of_mem_congruenceTangent hI d.property)]
  right_inv g := Subtype.ext <| toConv_toLinearMap_injective <| by
    dsimp only
    rw [toConv_expPointOfNilpotent, toConv_logDerivationOfNilpotent,
      IsNilpotent.exp_log (isNilpotent_of_mem_congruenceSubgroup hI g.property)]

/-- *The exponential series.* In the convolution algebra, the exponential of a congruence tangent
vector {lean}`d` of nilpotent level is $`\exp \delta`, for $`\delta` the convolution element of
{lean}`d`. -/
theorem toConv_congruenceExpEquiv_apply (hI : IsNilpotent I) (d : congruenceTangent k H I) :
    toConv (congruenceExpEquiv k H hI d : WithConv (H →ₐ[k] B)).ofConv.toLinearMap =
      IsNilpotent.exp (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        ((d : Derivation k H (CounitAlgebra k H B)) : H →ₗ[k] CounitAlgebra k H B))) :=
  toConv_expPointOfNilpotent _ (isNilpotent_of_mem_congruenceTangent hI d.property)

/-- *The logarithm series.* In the convolution algebra, the inverse of the exponential takes a
point {lean}`g` congruent to $`1` modulo a nilpotent ideal to $`\log g`. -/
theorem toConv_algEquivSelf_comp_congruenceExpEquiv_symm_apply (hI : IsNilpotent I)
    (g : congruenceSubgroup k H I) :
    toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        (((congruenceExpEquiv k H hI).symm g : Derivation k H (CounitAlgebra k H B)) :
          H →ₗ[k] CounitAlgebra k H B)) =
      IsNilpotent.log (toConv (g : WithConv (H →ₐ[k] B)).ofConv.toLinearMap) :=
  toConv_logDerivationOfNilpotent _ (isNilpotent_of_mem_congruenceSubgroup hI g.property)

/-- The exponential of the zero tangent vector is the identity point. -/
@[simp]
theorem congruenceExpEquiv_zero (hI : IsNilpotent I) :
    (congruenceExpEquiv k H hI 0 : WithConv (H →ₐ[k] B)) = 1 := by
  refine toConv_toLinearMap_injective ?_
  simp [toConv_congruenceExpEquiv_apply, AlgHom.toLinearMap_convOne]

/-- The logarithm of the identity point is the zero tangent vector. -/
@[simp]
theorem congruenceExpEquiv_symm_one (hI : IsNilpotent I) :
    (congruenceExpEquiv k H hI).symm 1 = 0 :=
  (Equiv.symm_apply_eq _).2 (Subtype.ext (congruenceExpEquiv_zero hI).symm)

/-- *The exponential takes commuting sums to products.* If the convolution elements of two
congruence tangent vectors of nilpotent level commute, the exponential of their sum is the
product of their exponentials. This holds in particular for a commutative group, and for two
multiples of one tangent vector. -/
theorem congruenceExpEquiv_add_of_commute (hI : IsNilpotent I) {d d' : congruenceTangent k H I}
    (hdd' : Commute (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        ((d : Derivation k H (CounitAlgebra k H B)) : H →ₗ[k] CounitAlgebra k H B)))
      (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        ((d' : Derivation k H (CounitAlgebra k H B)) : H →ₗ[k] CounitAlgebra k H B)))) :
    (congruenceExpEquiv k H hI (d + d') : WithConv (H →ₐ[k] B)) =
      congruenceExpEquiv k H hI d * congruenceExpEquiv k H hI d' := by
  refine toConv_toLinearMap_injective ?_
  simp only [AlgHom.toLinearMap_convMul, toConv_congruenceExpEquiv_apply]
  rw [← IsNilpotent.exp_add_of_commute hdd' (isNilpotent_of_mem_congruenceTangent hI d.property)
    (isNilpotent_of_mem_congruenceTangent hI d'.property)]
  simp [LinearMap.comp_add]

end Exp

end HopfAlgebra

end TauCeti
